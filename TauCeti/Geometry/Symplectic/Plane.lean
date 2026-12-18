/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.EngelSubalgebra
public import Mathlib.Algebra.Lie.SkewAdjoint
public import TauCeti.Geometry.Symplectic.Orientation
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import Mathlib.LinearAlgebra.Center
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.End.SquareZero

/-!
# The symplectic Lie algebra of a symplectic plane

Let `(V, ω)` be a two-dimensional real symplectic vector space. This file records the linear
algebra of `V` and of its symplectic Lie algebra `sp(V, ω)`, Mathlib's
`skewAdjointLieSubalgebra ω`, viewed as a Lie subalgebra of `Module.End ℝ V` for the commutator
bracket.

## Main results

* `TauCeti.SymplecticForm.not_linearIndependent_of_apply_eq_zero`: two vectors pairing trivially
  under `ω` are linearly dependent.
* `TauCeti.SymplecticForm.basis_orientation_eq_orientation_iff`: a basis `(e₀, e₁)` is positive for
  the symplectic orientation exactly when `ω(e₀, e₁) > 0`.
* `TauCeti.SymplecticForm.exists_basis_coe_eq_of_apply_eq_one`,
  `TauCeti.SymplecticForm.exists_eq_smul_add_smul`: a pair `(q, p)` with `ω(q, p) = 1` is a basis.
* `TauCeti.SymplecticForm.apply_eq_of_apply_apply_eq_one`: for an almost complex structure `J`,
  a positively oriented pair `(v₁, v₂)`, orthonormal for `ω(·, J ·)`, has `v₂ = J v₁`.
* `TauCeti.SymplecticForm.exists_isSymplectomorphism_forall_apply_eq_of_pair`: endomorphisms acting
  by the same matrix on such pairs are conjugate by a linear symplectomorphism.
* `TauCeti.SymplecticForm.exists_apply_eq_smul_of_apply_eq_zero`: a nonzero `v` with
  `ω(A v, v) = 0` is an eigenvector of `A`.
* `TauCeti.SymplecticForm.exists_eq_smul_one_of_apply_left`: an endomorphism self-adjoint for `ω`
  is a homothety.
* `TauCeti.SymplecticForm.eq_zero_of_smul_one_mem`: the only homothety in `sp(V, ω)` is `0`.
* `TauCeti.SymplecticForm.exists_mul_self_eq_smul_one`: the square of an element of `sp(V, ω)` is
  a homothety.
* `TauCeti.SymplecticForm.exists_eq_smul_of_commute`: the centralizer in `sp(V, ω)` of a nonzero
  element `A` is the line spanned by `A`.
* `TauCeti.SymplecticForm.lie_eq_zero_of_lie_lie_eq_zero`: if `A² ≠ 0`, then `ad A` has no Jordan
  block of size two at the eigenvalue `0`.
* `TauCeti.SymplecticForm.engel_le_lieSpan_singleton`: if `A² ≠ 0`, the Engel subalgebra of `A`
  is contained in the line spanned by `A`.
* `TauCeti.SymplecticForm.not_isCartanSubalgebra_lieSpan_singleton`: if `A² = 0`, the line spanned
  by `A` is not a Cartan subalgebra.
-/

public section

open LieSubalgebra Module

-- `sp(V, ω)` is a Lie subalgebra of `Module.End ℝ V` for the commutator bracket, as in Mathlib's
-- `Mathlib.Algebra.Lie.SkewAdjoint`.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V}

/-- In dimension two, two vectors pairing trivially under `ω` are linearly dependent. -/
theorem not_linearIndependent_of_apply_eq_zero (hV : finrank ℝ V = 2) {v w : V}
    (h : ω v w = 0) : ¬LinearIndependent ℝ ![v, w] := by
  intro hli
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV])
  have hb : ∀ i, ω.toBilinForm v (b i) = 0 := by
    intro i
    fin_cases i
    · simp [b]
    · simpa [b] using h
  have hv : ω.toBilinForm v = 0 := b.ext fun i ↦ by simpa using hb i
  have : v = 0 := ω.nondegenerate.1 v fun w ↦ by simp [hv]
  exact hli.ne_zero 0 (by simpa using this)

/-- In dimension two, a basis `(e₀, e₁)` is positively oriented for the symplectic orientation of
`ω` exactly when `ω(e₀, e₁) > 0`. -/
theorem basis_orientation_eq_orientation_iff [FiniteDimensional ℝ V] (hV : finrank ℝ V = 2)
    (b : Basis (Fin 2) ℝ V) : b.orientation = ω.orientation hV ↔ 0 < ω (b 0) (b 1) := by
  -- If `ω(e₀, e₁) > 0`, rescaling `e₁` by `ω(e₀, e₁)⁻¹` gives a Darboux basis `(q₁, p₁)`.
  have hpos (b : Basis (Fin 2) ℝ V) (hb : 0 < ω (b 0) (b 1)) :
      b.orientation = ω.orientation hV := by
    let w : Fin 2 → ℝˣ := ![1, Units.mk0 (ω (b 0) (b 1))⁻¹ (inv_ne_zero hb.ne')]
    let e : Fin 1 × Fin 2 ≃ Fin 2 := finProdFinEquiv.trans (finCongr (one_mul 2))
    have he₀ : e (0, 0) = 0 := rfl
    have he₁ : e (0, 1) = 1 := rfl
    have hd : ω.IsDarbouxBasis ((b.unitsSMul w).reindex e.symm) := by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
        simp [Subsingleton.elim i 0, Subsingleton.elim j 0, he₀, he₁, w,
          Basis.unitsSMul_apply, Units.smul_def, hb.ne']
    have hr : ((b.unitsSMul w).reindex e.symm).reindex
        (finProdFinEquiv.trans (finCongr (one_mul 2))) = b.unitsSMul w :=
      Basis.eq_of_apply_eq fun i ↦ by
        simp only [Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply, e]
    have h := hd.orientation_reindex hV (one_mul 2)
    rwa [hr, Basis.orientation_unitsSMul, Module.Ray.units_smul_of_pos _ (by simp [w, hb])] at h
  refine ⟨fun h ↦ ?_, hpos b⟩
  -- Otherwise `ω(e₀, e₁) < 0`, and `(-e₀, e₁)` is positively oriented, which reverses `b`.
  by_contra hb
  have hne : ω (b 0) (b 1) ≠ 0 := fun h₀ ↦ not_linearIndependent_of_apply_eq_zero hV h₀ <|
    FinVec.etaExpand_eq (⇑b) ▸ b.linearIndependent
  have h' := hpos (b.unitsSMul ![-1, 1]) (by
    simpa [Basis.unitsSMul_apply, Units.smul_def] using lt_of_le_of_ne (not_lt.mp hb) hne)
  rw [Basis.orientation_unitsSMul, Module.Ray.units_smul_of_neg _ (by simp), h] at h'
  exact Module.Ray.ne_neg_self _ h'.symm

/-- In dimension two, an endomorphism self-adjoint for `ω` is a homothety. -/
theorem exists_eq_smul_one_of_apply_left (hV : finrank ℝ V = 2) {S : Module.End ℝ V}
    (hS : ∀ v w, ω (S v) w = ω v (S w)) : ∃ c : ℝ, S = c • 1 := by
  refine LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent fun v ↦ ?_
  refine not_linearIndependent_of_apply_eq_zero (ω := ω) hV ?_
  have h₂ := ω.neg_eq v (S v)
  have h₃ := hS v v
  linarith

/-- A homothety is skew-adjoint for `ω` only when it vanishes. -/
theorem eq_zero_of_smul_one_mem [Nontrivial V] {c : ℝ}
    (hc : c • (1 : Module.End ℝ V) ∈ skewAdjointLieSubalgebra ω.toBilinForm) : c = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ : ∃ w, ω v w ≠ 0 := by
    by_contra! h
    exact hv (ω.nondegenerate.1 v h)
  have h := skewAdjointLieSubalgebra.apply_left ⟨_, hc⟩ v w
  beta_reduce at h
  simp only [LinearMap.smul_apply, one_apply_eq_self, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at h
  have : 2 * c * ω v w = 0 := by linarith
  simpa [hw] using this

/-- In dimension two, the square of an element of `sp(V, ω)` is a homothety. -/
theorem exists_mul_self_eq_smul_one (hV : finrank ℝ V = 2)
    (A : skewAdjointLieSubalgebra ω.toBilinForm) :
    ∃ c : ℝ, (A : Module.End ℝ V) * A = c • 1 := by
  refine exists_eq_smul_one_of_apply_left (ω := ω) hV fun v w ↦ ?_
  have h₁ := skewAdjointLieSubalgebra.apply_left A ((A : Module.End ℝ V) v) w
  have h₂ := skewAdjointLieSubalgebra.apply_left A v ((A : Module.End ℝ V) w)
  simp only [mul_apply_eq_comp]
  beta_reduce at h₁ h₂ ⊢
  rw [h₁, h₂, neg_neg]

/-- In dimension two, an element of `sp(V, ω)` commuting with a nonzero element `A` of `sp(V, ω)`
is a multiple of `A`. -/
theorem exists_eq_smul_of_commute (hV : finrank ℝ V = 2)
    {A B : skewAdjointLieSubalgebra ω.toBilinForm} (hA : A ≠ 0)
    (hAB : Commute (A : Module.End ℝ V) B) : ∃ t : ℝ, B = t • A := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- `A` is not a homothety, so some `v` is not an eigenvector of `A`.
  obtain ⟨v, hv⟩ : ∃ v, LinearIndependent ℝ ![v, (A : Module.End ℝ V) v] := by
    by_contra! h
    obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent h
    have hc0 : c = 0 := eq_zero_of_smul_one_mem (hc ▸ A.property)
    exact hA (Subtype.ext (by simpa [hc0] using hc))
  let b := basisOfLinearIndependentOfCardEqFinrank hv (by simp [hV])
  have hb0 : b 0 = v := by simp [b]
  have hb1 : b 1 = (A : Module.End ℝ V) v := by simp [b]
  -- Write `B v = a v + t A v`; then `B = a + t A` on the basis `v, A v`.
  have hBv := b.sum_repr ((B : Module.End ℝ V) v)
  rw [Fin.sum_univ_two, hb0, hb1] at hBv
  set a := b.repr ((B : Module.End ℝ V) v) 0
  set t := b.repr ((B : Module.End ℝ V) v) 1
  have hBeq : (B : Module.End ℝ V) - t • (A : Module.End ℝ V) = a • 1 := by
    refine b.ext fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, hb0, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self]
      rw [← hBv]
      abel
    · simp only [Fin.mk_one, hb1, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self]
      rw [← hAB.apply_apply, ← hBv]
      simp only [map_add, map_smul]
      abel
  have ha : a = 0 := eq_zero_of_smul_one_mem (by
    rw [← hBeq]
    exact sub_mem B.property (Submodule.smul_mem _ t A.property))
  refine ⟨t, Subtype.ext ?_⟩
  rw [ha, zero_smul, sub_eq_zero] at hBeq
  simpa using hBeq

/-- In dimension two, if `A ∈ sp(V, ω)` squares to a nonzero homothety `c`, then `ad A` has no
Jordan block of size two at the eigenvalue `0`: `⁅A, ⁅A, B⁆⁆ = 0` implies `⁅A, B⁆ = 0`. -/
theorem lie_eq_zero_of_lie_lie_eq_zero (hV : finrank ℝ V = 2)
    {A B : skewAdjointLieSubalgebra ω.toBilinForm} {c : ℝ} (hc : c ≠ 0)
    (hA : (A : Module.End ℝ V) * A = c • 1) (hB : ⁅A, ⁅A, B⁆⁆ = 0) : ⁅A, B⁆ = 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hA0 : A ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hA.symm)
  -- `C = ⁅A, B⁆` commutes with `A`, so `C = t A`; and `A C + C A = A² B - B A² = 0` while
  -- `A C + C A = 2 t c`.
  obtain ⟨t, ht⟩ := exists_eq_smul_of_commute hV hA0 (commute_coe_iff.2 hB)
  have hsum : (A : Module.End ℝ V) * (⁅A, B⁆ : skewAdjointLieSubalgebra ω.toBilinForm) +
      ((⁅A, B⁆ : skewAdjointLieSubalgebra ω.toBilinForm) : Module.End ℝ V) * A = 0 := by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    have : (A : Module.End ℝ V) * (A * B - B * A) + (A * B - B * A) * A =
        (A * A) * B - B * (A * A) := by noncomm_ring
    rw [this, hA, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
  rw [ht, SetLike.val_smul, mul_smul_comm, smul_mul_assoc, hA, smul_smul, ← add_smul] at hsum
  have ht0 : t = 0 := by
    have : t * c = 0 := by linarith [(smul_eq_zero.1 hsum).resolve_right one_ne_zero]
    exact (mul_eq_zero.1 this).resolve_right hc
  rw [ht, ht0, zero_smul]

/-- In dimension two, if `A ∈ sp(V, ω)` squares to a nonzero homothety, then its Engel subalgebra
is contained in the line spanned by `A`. -/
theorem engel_le_lieSpan_singleton (hV : finrank ℝ V = 2)
    {A : skewAdjointLieSubalgebra ω.toBilinForm} {c : ℝ} (hc : c ≠ 0)
    (hA : (A : Module.End ℝ V) * A = c • 1) :
    engel ℝ A ≤ lieSpan ℝ (skewAdjointLieSubalgebra ω.toBilinForm) {A} := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hA0 : A ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hA.symm)
  have hpow : ∀ n B, ((LieAlgebra.ad ℝ _ A) ^ (n + 1)) B = 0 → ⁅A, B⁆ = 0 := by
    intro n
    induction n with
    | zero => intro B hB; simpa using hB
    | succ n ih =>
      intro B hB
      rw [pow_succ, mul_apply_eq_comp] at hB
      exact lie_eq_zero_of_lie_lie_eq_zero hV hc hA (by simpa using ih _ hB)
  intro B hB
  obtain ⟨n, hn⟩ := (mem_engel_iff ℝ A B).1 hB
  rw [← LieSubalgebra.mem_toSubmodule, coe_lieSpan_eq_span_of_forall_lie_eq_zero (by simp)]
  cases n with
  | zero => simp only [pow_zero, one_apply_eq_self] at hn; simp [hn]
  | succ n =>
    obtain ⟨t, rfl⟩ := exists_eq_smul_of_commute hV hA0 (commute_coe_iff.2 (hpow n B hn))
    exact Submodule.smul_mem _ t (Submodule.subset_span rfl)

/-- In dimension two, the line spanned by an element `A ∈ sp(V, ω)` with `A² = 0` is not a Cartan
subalgebra: it is properly contained in its normalizer. -/
theorem not_isCartanSubalgebra_lieSpan_singleton (hV : finrank ℝ V = 2)
    {A : skewAdjointLieSubalgebra ω.toBilinForm} (hA : (A : Module.End ℝ V) * A = 0) :
    ¬(lieSpan ℝ (skewAdjointLieSubalgebra ω.toBilinForm) {A}).IsCartanSubalgebra := by
  intro hcartan
  obtain ⟨v, u, hli, hu, s, hv⟩ := Module.End.exists_linearIndependent_of_mul_self_eq_zero _ hV hA
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV])
  have hb0 : b 0 = v := by simp [b]
  have hb1 : b 1 = u := by simp [b]
  -- The endomorphism `B` with `B v = -v`, `B u = u` lies in `sp(V, ω)` and `⁅B, A⁆ = 2 A`.
  let B : Module.End ℝ V := b.constr ℝ ![-v, u]
  have hBv : B v = -v := by simpa [hb0, B] using b.constr_basis ℝ ![-v, u] 0
  have hBu : B u = u := by simpa [hb1, B] using b.constr_basis ℝ ![-v, u] 1
  have hBmem : B ∈ skewAdjointLieSubalgebra ω.toBilinForm := by
    refine (LinearMap.mem_skewAdjointSubmodule B).2 fun x y ↦ ?_
    have : ω.toBilinForm.compl₁₂ B LinearMap.id =
        -ω.toBilinForm.compl₁₂ LinearMap.id B := by
      refine LinearMap.ext_basis b b fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [hb0, hb1, hBv, hBu, ← ω.neg_eq u v]
    simpa using LinearMap.congr_fun₂ this x y
  let B' : skewAdjointLieSubalgebra ω.toBilinForm := ⟨B, hBmem⟩
  have hBA : ⁅B', A⁆ = (2 : ℝ) • A := by
    refine Subtype.ext (b.ext fun i ↦ ?_)
    fin_cases i
    · simp [B', LieRing.of_associative_ring_bracket, hb0, hv, hBv, hBu, two_smul]
    · simp [B', LieRing.of_associative_ring_bracket, hb1, hu, hBu]
  have hspan : ((lieSpan ℝ (skewAdjointLieSubalgebra ω.toBilinForm) {A}) :
      Submodule ℝ (skewAdjointLieSubalgebra ω.toBilinForm)) = Submodule.span ℝ {A} :=
    coe_lieSpan_eq_span_of_forall_lie_eq_zero (by simp)
  have hnorm : B' ∈ (lieSpan ℝ (skewAdjointLieSubalgebra ω.toBilinForm) {A}).normalizer := by
    refine (mem_normalizer_iff _ _).2 fun y hy ↦ ?_
    rw [← LieSubalgebra.mem_toSubmodule, hspan] at hy ⊢
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [lie_smul, hBA, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self A)
  rw [hcartan.self_normalizing, ← LieSubalgebra.mem_toSubmodule, hspan] at hnorm
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hnorm
  have := congrArg (fun C : skewAdjointLieSubalgebra ω.toBilinForm ↦ (C : Module.End ℝ V) u) ht
  simp [B', hu, hBu] at this
  exact hli.ne_zero 1 (by simpa using this.symm)

/-! ### Pairs with `ω(q, p) = 1` -/

section Pair

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {ω' : SymplecticForm W}

/-- In a symplectic plane, a pair `(q, p)` with `ω(q, p) = 1` is a basis. -/
theorem exists_basis_coe_eq_of_apply_eq_one (hV : finrank ℝ V = 2) {q p : V} (h : ω q p = 1) :
    ∃ b : Basis (Fin 2) ℝ V, ⇑b = ![q, p] :=
  ⟨basisOfLinearIndependentOfCardEqFinrank
    (LinearIndependent.pair_symm_iff.1 (ω.isAlt.linearIndependent_pair_of_apply_eq_one h))
    (by simp [hV]), coe_basisOfLinearIndependentOfCardEqFinrank _ _⟩

/-- In a symplectic plane, a pair `(q, p)` with `ω(q, p) = 1` is a basis: every vector is
`x q + y p`. -/
theorem exists_eq_smul_add_smul (hV : finrank ℝ V = 2) {q p : V} (h : ω q p = 1) (v : V) :
    ∃ x y : ℝ, v = x • q + y • p := by
  obtain ⟨b, hb⟩ := exists_basis_coe_eq_of_apply_eq_one hV h
  refine ⟨b.repr v 0, b.repr v 1, ?_⟩
  have hv := b.sum_repr v
  rw [Fin.sum_univ_two, hb] at hv
  simpa using hv.symm

/-- In a symplectic plane, two linear maps agreeing on a pair `(q, p)` with `ω(q, p) = 1` are
equal. -/
theorem linearMap_ext_of_apply_eq_one (hV : finrank ℝ V = 2) {q p : V} (h : ω q p = 1)
    {f g : V →ₗ[ℝ] W} (hq : f q = g q) (hp : f p = g p) : f = g := by
  ext v
  obtain ⟨x, y, rfl⟩ := exists_eq_smul_add_smul hV h v
  simp [hq, hp]

/-- In a symplectic plane with an almost complex structure `J`, let `v₁` satisfy
`ω(v₁, J v₁) = 1`. A vector `v₂` with `ω(v₁, J v₂) = 0`, `ω(v₂, J v₂) = 1` and `ω(v₁, v₂) > 0` is
`J v₁`. When `ω(·, J ·)` is an inner product, this says that a positively oriented orthonormal basis
`(v₁, v₂)` for the symplectic orientation is `(v₁, J v₁)`. -/
theorem apply_eq_of_apply_apply_eq_one (hV : finrank ℝ V = 2) {J : AlmostComplexStructure V}
    {v₁ v₂ : V} (h₁ : ω v₁ (J v₁) = 1) (h₁₂ : ω v₁ (J v₂) = 0) (h₂ : ω v₂ (J v₂) = 1)
    (hpos : 0 < ω v₁ v₂) : J v₁ = v₂ := by
  -- Write `v₂ = a v₁ + b J v₁` in the basis `(v₁, J v₁)`; then `J v₂ = -b v₁ + a J v₁`.
  obtain ⟨a, b, rfl⟩ := exists_eq_smul_add_smul hV h₁ v₂
  have hJ : J (a • v₁ + b • J v₁) = (-b) • v₁ + a • J v₁ := by
    rw [map_add, map_smul, map_smul, J.apply_apply, smul_neg, neg_smul, add_comm]
  have e (c d : ℝ) : ω v₁ (c • v₁ + d • J v₁) = d := by
    have h := ω.apply_smul_add_smul v₁ (J v₁) 1 0 c d
    rwa [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, h₁, mul_one] at h
  -- The three pairings are `a`, `a ^ 2 + b ^ 2` and `b`.
  rw [hJ, e] at h₁₂
  rw [hJ, ω.apply_smul_add_smul, h₁] at h₂
  rw [e] at hpos
  have ha : a = 0 := by linarith
  have hb : b = 1 := by nlinarith
  rw [ha, hb]
  simp

/-- On a symplectic plane, a nonzero vector `v` with `ω(A v, v) = 0` is an eigenvector of `A`. -/
theorem exists_apply_eq_smul_of_apply_eq_zero (hV : finrank ℝ V = 2) {A : Module.End ℝ V}
    {v : V} (hv : v ≠ 0) (h : ω (A v) v = 0) : ∃ t : ℝ, A v = t • v := by
  have h' : ω v (A v) = 0 := by rw [← ω.neg_eq, h, neg_zero]
  have := not_linearIndependent_of_apply_eq_zero hV h'
  rw [LinearIndependent.pair_iff' hv] at this
  simp only [not_forall, not_not] at this
  obtain ⟨t, ht⟩ := this
  exact ⟨t, ht.symm⟩

/-- On a symplectic plane, if `A² = κ` with `κ < 0`, then `ω(A v, v) ≠ 0` for every `v ≠ 0`. -/
theorem apply_ne_zero_of_neg_of_mul_self_eq_smul_one (hV : finrank ℝ V = 2) {A : Module.End ℝ V}
    {κ : ℝ} (hκ : κ < 0) (hAA : A * A = κ • 1) {v : V} (hv : v ≠ 0) : ω (A v) v ≠ 0 := by
  intro h
  obtain ⟨t, ht⟩ := exists_apply_eq_smul_of_apply_eq_zero hV hv h
  have hAAv : A (A v) = κ • v := by simpa using LinearMap.congr_fun hAA v
  rw [ht, map_smul, ht, smul_smul] at hAAv
  have : t * t = κ := smul_left_injective ℝ hv hAAv
  nlinarith

/-- On a symplectic plane, if `A² = 0`, then `ω(A v, v) ≠ 0` whenever `A v ≠ 0`. -/
theorem apply_ne_zero_of_mul_self_eq_zero (hV : finrank ℝ V = 2) {A : Module.End ℝ V}
    (hAA : A * A = 0) {v : V} (hv : A v ≠ 0) : ω (A v) v ≠ 0 := by
  intro h
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨t, ht⟩ := exists_apply_eq_smul_of_apply_eq_zero hV hv0 h
  have hAAv : A (A v) = 0 := by simpa using LinearMap.congr_fun hAA v
  rw [ht, map_smul, ht, smul_smul] at hAAv
  have ht0 : t = 0 := by simpa [hv0] using hAAv
  exact hv (by rw [ht, ht0, zero_smul])

/-- Two endomorphisms of symplectic planes acting by the same matrix on pairs `(q, p)` and
`(q', p')` with `ω(q, p) = 1 = ω'(q', p')` are conjugate by a linear symplectomorphism. -/
theorem exists_isSymplectomorphism_forall_apply_eq_of_pair (hV : finrank ℝ V = 2)
    (hW : finrank ℝ W = 2) {A : Module.End ℝ V} {B : Module.End ℝ W} {q p : V} {q' p' : W}
    (h : ω q p = 1) (h' : ω' q' p' = 1) {x₁ y₁ x₂ y₂ : ℝ} (hAq : A q = x₁ • q + y₁ • p)
    (hAp : A p = x₂ • q + y₂ • p) (hBq : B q' = x₁ • q' + y₁ • p')
    (hBp : B p' = x₂ • q' + y₂ • p') :
    ∃ e : V ≃ₗ[ℝ] W, IsSymplectomorphism ω ω' e ∧ ∀ v, e (A v) = B (e v) := by
  have := Module.finite_of_finrank_eq_succ hV
  have := Module.finite_of_finrank_eq_succ hW
  obtain ⟨e, he, heq, hep⟩ := exists_isSymplectomorphism_apply_eq (hV.trans hW.symm) h h'
  refine ⟨e, he, fun v ↦ ?_⟩
  have := linearMap_ext_of_apply_eq_one hV h (f := e.toLinearMap ∘ₗ A)
    (g := B ∘ₗ e.toLinearMap)
    (by simp [hAq, heq, hep, hBq]) (by simp [hAp, heq, hep, hBp])
  exact LinearMap.congr_fun this v

end Pair

end TauCeti.SymplecticForm
