/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Pi
-- Private: used only inside the proof of `TauCeti.Module.dual_finrank_eq`: vanishing of `finrank`
-- in infinite rank, and the strong rank condition for commutative rings.
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Basis.Basic
-- Private: used only inside the proof of `Module.Basis.finite_of_surjective_dual`.
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Duals of modules with a basis

For a left module `M` over a possibly noncommutative semiring `R`, the dual
`Hom_R(M, R)` is a left `Rᵐᵒᵖ`-module, with scalars acting on the values on the right.
A basis of `M` indexed by `ι` identifies this dual with the coordinate module `ι → Rᵐᵒᵖ`,
by evaluating a functional at the basis vectors. No finiteness is assumed.

Over a commutative semiring, the dual basis of the dual basis of a finite basis is the image of
the basis under evaluation in the double dual, and sending a basis `e` of `N` to the dual basis
of a basis `c` of `M` identifies `N` with the dual of `M` through the dot product of
coordinates. If a linear map `g` kills the first block of a basis `c = (c', c'')` and sends `c''`
to the first block of a basis `e`, its dual map sends that block of the dual basis of `e` to the
second block of the dual basis of `c`.

The linear dual of a free module over a commutative ring has the same `finrank` as the module: for a
finite basis it is identified with its dual (`Module.Basis.toDualEquiv`), and otherwise both
`finrank`s are `0`. Over a field this is Mathlib's `Subspace.dual_finrank_eq`.

A free module over a nontrivial commutative semiring which surjects onto its dual has finite rank.
Over a field this is a consequence of the Erdős–Kaplansky theorem, and the case of a ring is reduced
to it modulo a maximal ideal. If the semiring is not a ring, a prime ideal which contains the
summands of its elements reduces the claim to Cantor's theorem, that `ι` has more subsets than
finite subsets.

## Main definitions

* `Module.Basis.oppositeDualEquiv`: a basis indexed by `ι` identifies the dual, as a module over
  the opposite semiring, with `ι → Rᵐᵒᵖ`.
* `Module.Basis.dualBasisInt`: a finite integral basis of `N` induces a dual basis of `N →+ ℤ`.

## Main results

* `Module.Basis.sum_repr_mul_apply`: a functional is the sum of the coordinates times its values
  at the basis vectors.
* `Module.Basis.sum_apply_mul_apply_coord`: expanding a functional `ν` in the dual basis,
  `Σ i, ν (b i) * D (K (b.coord i)) = D (K ν)` for a linear map `K` from the dual to the module.
* `Module.Basis.sum_dual_apply_smul_coord_of_forall_notMem`: a functional which vanishes on almost
  all basis vectors is a combination of coordinates.
* `Module.Basis.preimage_singleton_eq_preimage_apply`: a level of a map to the dual is the level of
  its values at the basis vectors.
* `Module.Basis.dualBasis_dualBasis`: the double dual basis is the evaluation image of the basis.
* `Module.Basis.equiv_dualBasis_apply_apply`: identifying a module with the dual by sending a basis
  to a dual basis pairs vectors by the dot product of their coordinates.
* `Module.Basis.finite_of_surjective_dual`: a free module which surjects onto its dual has finite
  rank.
* `LinearMap.dualMap_dualBasis_castAdd_eq_natAdd`: a dual map sends blocks of dual bases of
  adapted bases to blocks of dual bases.
* `TauCeti.Module.dual_finrank_eq`: `finrank R (Dual R M) = finrank R M` for a free module
  `M`.
* `TauCeti.Module.natCard_dual`: a finite free module and its dual have the same number of
  elements.
-/

public section

namespace Module.Basis

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

-- The construction is Mathlib's `Module.Basis.constr` with values in `R`, viewed as an
-- `Rᵐᵒᵖ`-linear map, followed by `MulOpposite.opLinearEquiv` in each coordinate.

/-- A basis `b` of `M` identifies the dual `Hom_R(M, R)`, as a left `Rᵐᵒᵖ`-module, with the
coordinate module `ι → Rᵐᵒᵖ`, by evaluating a functional at the basis vectors. -/
noncomputable def oppositeDualEquiv (b : Basis ι R M) :
    Module.Dual R M ≃ₗ[Rᵐᵒᵖ] (ι → Rᵐᵒᵖ) :=
  (b.constr Rᵐᵒᵖ (M' := R)).symm ≪≫ₗ .piCongrRight fun _ => MulOpposite.opLinearEquiv Rᵐᵒᵖ

/-- The coordinates of a functional are its values at the basis vectors. -/
@[simp]
theorem oppositeDualEquiv_apply (b : Basis ι R M) (φ : Module.Dual R M) (i : ι) :
    b.oppositeDualEquiv φ i = MulOpposite.op (φ (b i)) := (rfl)

/-- The functional with given coordinates takes those values at the basis vectors. -/
@[simp]
theorem oppositeDualEquiv_symm_apply_self (b : Basis ι R M) (v : ι → Rᵐᵒᵖ) (i : ι) :
    b.oppositeDualEquiv.symm v (b i) = (v i).unop := by
  simp [oppositeDualEquiv]

/-- The value of a functional at `x` is the sum of the coordinates of `x` in a finite basis times
the values of the functional at the basis vectors. -/
theorem sum_repr_mul_apply [Fintype ι] (b : Basis ι R M) (f : M →ₗ[R] R) (x : M) :
    ∑ i, b.repr x i * f (b i) = f x := by
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]

section DualBasis

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Finite ι]
  [DecidableEq ι]

/-- The dual basis of the dual basis of a finite basis is its image in the double dual. -/
@[simp]
theorem dualBasis_dualBasis (b : Basis ι R M) (i : ι) :
    b.dualBasis.dualBasis i = Module.Dual.eval R M (b i) :=
  b.dualBasis.ext fun j ↦ by simp

/-- Identifying `N` with the dual of `M` by sending a basis `e` of `N` to the dual basis of a basis
`c` of `M`, reindexed along `σ`, pairs `x` with `y` by the dot product of their coordinates. -/
theorem equiv_dualBasis_apply_apply {κ N : Type*} [Fintype κ] [AddCommMonoid N] [Module R N]
    (e : Basis κ R N) (c : Basis ι R M) (σ : κ ≃ ι) (x : N) (y : M) :
    e.equiv c.dualBasis σ x y = e.equivFun x ⬝ᵥ (c.equivFun y ∘ σ) := by
  have hx : e.equiv c.dualBasis σ x = ∑ k, e.repr x k • c.dualBasis (σ k) := by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, Basis.equiv_apply]
  simp [hx, dotProduct]

end DualBasis

section Comm

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Expanding `ν` in the dual basis of a finite basis `b`, for a linear map `K` from the dual
back to the module: `Σ i, ν (b i) * D (K (b.coord i)) = D (K ν)`. -/
theorem sum_apply_mul_apply_coord [Fintype ι] (b : Basis ι R M) (K : Module.Dual R M →ₗ[R] M)
    (ν D : Module.Dual R M) :
    ∑ i, ν (b i) * D (K (b.coord i)) = D (K ν) := by
  conv_rhs => rw [← b.sum_dual_apply_smul_coord ν]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- A functional which vanishes on the basis vectors outside a finite set `s` is the sum of its
values on the basis vectors in `s` times the coordinates. This is
`Module.Basis.sum_dual_apply_smul_coord` without finiteness of the basis. -/
theorem sum_dual_apply_smul_coord_of_forall_notMem (b : Basis ι R M) (f : Module.Dual R M)
    {s : Finset ι} (h : ∀ i ∉ s, f (b i) = 0) : ∑ i ∈ s, f (b i) • b.coord i = f := by
  classical
  refine b.ext fun i ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, coord_apply, repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  exact ite_eq_left_iff.2 fun hi ↦ (h i hi).symm

/-- A level `μ⁻¹(c)` of a map `μ` to the dual of a module, such as a moment map, is the level of `μ`
read in a basis `b` of the module. -/
theorem preimage_singleton_eq_preimage_apply {X : Type*} (b : Basis ι R M)
    (μ : X → Module.Dual R M) (c : Module.Dual R M) :
    μ ⁻¹' {c} = (fun x i ↦ μ x (b i)) ⁻¹' {fun i ↦ c (b i)} := by
  ext x
  simpa only [Set.mem_preimage, Set.mem_singleton_iff] using
    ⟨fun hx ↦ hx ▸ rfl, fun hx ↦ b.ext fun i ↦ congrFun hx i⟩

end Comm

open Cardinal in
/-- The case of `Module.Basis.finite_of_surjective_dual` in which the scalars form a ring. -/
private theorem finite_of_surjective_dual_of_commRing {ι R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] (b : Basis ι R M) {f : M →ₗ[R] Dual R M}
    (hf : Function.Surjective f) : Finite ι := by
  by_contra hι
  rw [not_finite_iff_infinite] at hι
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  -- Modulo `m` the map `f` is a surjection from the finitely supported functions onto all
  -- functions.
  let g : (ι →₀ R ⧸ m) →ₗ[R ⧸ m] ι → R ⧸ m :=
    Finsupp.linearCombination _ fun i j ↦ Ideal.Quotient.mk m (f (b i) (b j))
  have hg : Function.Surjective g := fun y ↦ by
    choose z hz using fun j ↦ Ideal.Quotient.mk_surjective (I := m) (y j)
    obtain ⟨x, hx⟩ := hf (b.constr R z)
    refine ⟨(b.repr x).mapRange (Ideal.Quotient.mk m) (map_zero _), funext fun j ↦ ?_⟩
    -- Evaluate `f x` at `b j` by expanding `x` in the basis.
    have h : (b.repr x).sum (fun i r ↦ r * f (b i) (b j)) = z j := by
      simpa [hx, Basis.constr_apply] using LinearMap.congr_fun (b.constr_self R (f.flip (b j))) x
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum, ← hz, ← h]
  have h := g.rank_le_of_surjective hg
  rw [rank_fun_infinite, rank_finsupp_self, mk_arrow] at h
  exact h.not_gt (cantor' _ (one_lt_lift_iff.2 (one_lt_iff_nontrivial.2 inferInstance)))

/-- A commutative semiring in which `1` has no additive inverse has a prime ideal `P` which contains
`x` whenever it contains a sum `x + y`. -/
private theorem exists_isPrime_forall_mem_of_add_mem {R : Type*} [CommSemiring R]
    (h : ∀ z : R, 1 + z ≠ 0) : ∃ P : Ideal R, P.IsPrime ∧ ∀ x y, x + y ∈ P → x ∈ P := by
  -- Take an ideal `P` which is maximal among those disjoint from the elements `1 + z`.
  let S : Submonoid R :=
    { carrier := {s | ∃ z, s = 1 + z}
      one_mem' := ⟨0, (add_zero 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y + x * y, by ring⟩ }
  obtain ⟨P, -, hP⟩ := zorn_le_nonempty₀ {p : Ideal R | Disjoint (p : Set R) S}
    (fun c hc hc' x hx ↦ ⟨sSup c, Set.disjoint_left.2 fun a ha ↦ by
      obtain ⟨p, hp, hap⟩ := (Submodule.mem_sSup_of_directed ⟨x, hx⟩ hc'.directedOn).1 ha
      exact Set.disjoint_left.1 (hc hp) hap, fun _ ↦ le_sSup⟩) ⊥
    (Set.disjoint_left.2 fun a ha ⟨z, hz⟩ ↦ h z (hz.symm.trans ha))
  refine ⟨P, Ideal.isPrime_of_maximally_disjoint P S hP.1 fun _ ↦ hP.not_prop_of_gt,
    fun x y hxy ↦ ?_⟩
  -- The summands of the elements of `P` form an ideal with the same property.
  let J : Ideal R :=
    { carrier := {x | ∃ y, x + y ∈ P}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨a', ha⟩ ⟨b', hb⟩
        exact ⟨a' + b', by simpa only [add_add_add_comm] using add_mem ha hb⟩
      smul_mem' := by
        rintro r a ⟨a', ha⟩
        exact ⟨r * a', by simpa only [smul_eq_mul, mul_add] using P.mul_mem_left r ha⟩ }
  have hJ : Disjoint (J : Set R) S := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy⟩ ⟨z, rfl⟩
    exact Set.disjoint_left.1 hP.1 hy ⟨z + y, add_assoc ..⟩
  exact hP.le_of_ge hJ (fun a ha ↦ ⟨0, by simpa using ha⟩) ⟨y, hxy⟩

/-- The case of `Module.Basis.finite_of_surjective_dual` in which `1` has no additive inverse. -/
private theorem finite_of_surjective_dual_of_one_add_ne_zero {ι R M : Type*} [CommSemiring R]
    (h1 : ∀ z : R, 1 + z ≠ 0) [AddCommMonoid M] [Module R M] (b : Basis ι R M)
    {f : M →ₗ[R] Dual R M} (hf : Function.Surjective f) : Finite ι := by
  classical
  by_contra hι
  rw [not_finite_iff_infinite] at hι
  obtain ⟨P, hP, hadd⟩ := exists_isPrime_forall_mem_of_add_mem h1
  -- Every subset `A` of `ι` is determined by a finite one.
  let g (F : Finset ι) : Set ι := {j | ∃ i ∈ F, f (b i) (b j) ∉ P}
  have hg : Function.Surjective g := fun A ↦ by
    obtain ⟨x, hx⟩ := hf (b.constr R (A.indicator 1))
    refine ⟨{i ∈ (b.repr x).support | b.repr x i ∉ P}, Set.ext fun j ↦ ?_⟩
    -- Evaluate `f x` at `b j` by expanding `x` in the basis.
    have h : ∑ i ∈ (b.repr x).support, b.repr x i * f (b i) (b j) = A.indicator 1 j := by
      rw [← b.constr_basis R (A.indicator 1) j, ← hx]
      simpa [Basis.constr_apply, Finsupp.sum] using
        LinearMap.congr_fun (b.constr_self R (f.flip (b j))) x
    have hA : j ∈ A ↔ ∑ i ∈ (b.repr x).support, b.repr x i * f (b i) (b j) ∉ P := by
      by_cases hj : j ∈ A <;> simp [h, hj, ← Ideal.eq_top_iff_one, hP.ne_top]
    rw [hA]
    refine ⟨fun ⟨i, hi, hij⟩ hs ↦ ?_, fun hs ↦ ?_⟩
    · rw [Finset.mem_filter] at hi
      rw [← Finset.add_sum_erase _ _ hi.1] at hs
      exact (hP.mem_or_mem (hadd _ _ hs)).elim hi.2 hij
    · obtain ⟨i, hi, hij⟩ := not_forall₂.1 (mt (P.sum_mem (t := (b.repr x).support)) hs)
      exact ⟨i, Finset.mem_filter.2 ⟨hi, fun h ↦ hij (P.mul_mem_right _ h)⟩,
        fun h ↦ hij (P.mul_mem_left _ h)⟩
  have h := Cardinal.mk_le_of_surjective hg
  rw [Cardinal.mk_finset_of_infinite, Cardinal.mk_set] at h
  exact h.not_gt (Cardinal.cantor _)

/-- A free module over a nontrivial commutative semiring with a surjective linear map onto its dual,
for instance one given by a bilinear form, has finite rank. -/
theorem finite_of_surjective_dual {ι R M : Type*} [CommSemiring R] [Nontrivial R]
    [AddCommMonoid M] [Module R M] (b : Basis ι R M) {f : M →ₗ[R] Dual R M}
    (hf : Function.Surjective f) : Finite ι := by
  by_cases h1 : ∃ z : R, 1 + z = 0
  · obtain ⟨z, hz⟩ := h1
    let _ : Neg R := ⟨(z * ·)⟩
    let _ : CommRing R :=
      { ‹CommSemiring R› with
        zsmul := zsmulRec
        neg_add_cancel := fun x ↦ by
          change z * x + x = 0
          rw [← add_one_mul, add_comm z, hz, zero_mul] }
    let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
    exact b.finite_of_surjective_dual_of_commRing hf
  · exact b.finite_of_surjective_dual_of_one_add_ne_zero (not_exists.1 h1) hf

end Module.Basis

namespace LinearMap

open Module

variable {R B C : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B] [AddCommMonoid C]
  [Module R C] (g : B →ₗ[R] C)

/-- For bases `c = (c', c'')` of `B` and `e = (e', e'')` of `C` with `g` killing `c'` and sending
`c''` to `e'`, the dual map `g^*` sends the first block of the dual basis of `e` to the second
block of that of `c`. With `k = 0` the basis `e` is `e'`, and with `m = 0` (after renumbering
along `Fin.cast`) the basis `c` is `c''`. -/
theorem dualMap_dualBasis_castAdd_eq_natAdd {m n k : ℕ} (c : Basis (Fin (m + n)) R B)
    (e : Basis (Fin (n + k)) R C) (hl : ∀ i, g (c (Fin.castAdd n i)) = 0)
    (hr : ∀ i, g (c (Fin.natAdd m i)) = e (Fin.castAdd k i)) (j : Fin n) :
    g.dualMap (e.dualBasis (Fin.castAdd k j)) = c.dualBasis (Fin.natAdd m j) := by
  refine c.ext fun i ↦ ?_
  rw [Basis.dualBasis_apply_self]
  induction i using Fin.addCases with
  | left i => simp [hl, Fin.castAdd_ne_natAdd]
  | right i => simp [Finsupp.single_apply, hr, eq_comm]

end LinearMap

namespace TauCeti.Module

/-- A free module and its linear dual have the same `finrank`. If the module is not finite, both
`finrank`s are `0` by convention. Over a field this is `Subspace.dual_finrank_eq`. -/
@[simp]
theorem dual_finrank_eq (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] :
    Module.finrank R (Module.Dual R M) = Module.finrank R M := by
  classical
  by_cases hM : Module.Finite R M
  · exact (Module.Free.chooseBasis R M).toDualEquiv.finrank_eq.symm
  · rcases subsingleton_or_nontrivial R with hR | hR
    · have := Module.subsingleton R M
      exact absurd (Module.Finite.of_finite (R := R) (M := M)) hM
    · have : Infinite (Module.Free.ChooseBasisIndex R M) :=
        not_finite_iff_infinite.1 fun _ ↦ hM (Module.Finite.of_basis (Module.Free.chooseBasis R M))
      rw [(Module.Free.chooseBasis R M).linearIndependent_coord.finrank_eq_zero_of_infinite,
        _root_.Module.finrank_of_not_finite hM]

/-- A finite free module and its linear dual have the same number of elements. -/
theorem natCard_dual (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    Nat.card (Module.Dual R M) = Nat.card M :=
  Nat.card_congr (Module.Free.chooseBasis R M).toDualEquiv.toEquiv.symm

end TauCeti.Module

namespace Module.Basis

variable {N : Type*} [AddCommGroup N]

/-- The basis of integer-valued additive characters dual to a lattice basis. -/
noncomputable def dualBasisInt {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) : Module.Basis ι ℤ (N →+ ℤ) :=
  b.dualBasis.map (addMonoidHomLequivInt ℤ).symm

@[simp]
theorem dualBasisInt_apply {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) (k : ι) :
    dualBasisInt b k = (b.coord k).toAddMonoidHom := by
  ext m
  simp only [dualBasisInt, Module.Basis.map_apply, addMonoidHomLequivInt_symm_apply,
    LinearMap.toAddMonoidHom_coe, Module.Basis.dualBasis_apply, Module.Basis.coord_apply]

/-- The coordinate of an integral character in the dual basis is its value on the primal basis. -/
@[simp] theorem dualBasisInt_repr_apply {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) (m : N →+ ℤ) (i : ι) :
    b.dualBasisInt.repr m i = m (b i) := by
  simp [dualBasisInt]

theorem dualBasisInt_reindex_coord {ι κ : Type*} [Finite κ] [DecidableEq κ]
    (b : Module.Basis ι ℤ N) (e : ι ≃ κ) (k : κ) :
    dualBasisInt (b.reindex e) k = (b.coord (e.symm k)).toAddMonoidHom := by
  rw [dualBasisInt_apply, coord_reindex]

end Module.Basis
