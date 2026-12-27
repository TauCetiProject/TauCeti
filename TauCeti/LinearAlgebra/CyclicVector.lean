/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.LinearIndependent.Iterate

/-!
# Cyclic vectors for additive endomorphisms

A vector is cyclic of rank `n` if its first `n` iterates under an additive endomorphism
form a basis. In a finite free module this is equivalent to the determinant of those
iterates, taken in any basis indexed by `Fin n`, being a unit.

A forward-invariant submodule containing a cyclic vector is the entire module.
Thus if every nonzero vector is cyclic, the only forward-invariant submodules are
zero and the whole module. Over a finite-dimensional vector space the converse
holds for semilinear maps.

If `f` is a linear endomorphism with a cyclic vector `v` of rank `n > 0` and `fⁿ v = ε v`, then the
cokernel and the kernel of `1 - f` are those of the multiplication by `1 - ε` on the ring, with
generators `v` and `∑_{i < n} fⁱ v`.
-/

public noncomputable section

open Module

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable {D : AddMonoid.End M} {n : ℕ} {v : M}

variable (R) in
/-- A *cyclic vector* of rank `n` for an additive endomorphism `D` of an `R`-module `M`: a vector
`v` such that `v, D v, …, D^(n-1) v` form a basis of `M`. -/
def IsCyclicVector (D : AddMonoid.End M) (n : ℕ) (v : M) : Prop :=
  LinearIndependent R (fun i : Fin n ↦ (D ^ (i : ℕ)) v) ∧
    Submodule.span R (Set.range fun i : Fin n ↦ (D ^ (i : ℕ)) v) = ⊤

/-- Unfolds `IsCyclicVector`: the first `n` iterates are linearly independent and span `M`. -/
theorem isCyclicVector_iff : IsCyclicVector R D n v ↔
    LinearIndependent R (fun i : Fin n ↦ (D ^ (i : ℕ)) v) ∧
      Submodule.span R (Set.range fun i : Fin n ↦ (D ^ (i : ℕ)) v) = ⊤ :=
  Iff.rfl

/-- `IsCyclicVector` in terms of the function iterates `(⇑D)^[i]` rather than the powers `D ^ i` in
`AddMonoid.End M`. -/
theorem isCyclicVector_iff_iterate : IsCyclicVector R D n v ↔
    LinearIndependent R (fun i : Fin n ↦ (⇑D)^[i] v) ∧
      Submodule.span R (Set.range fun i : Fin n ↦ (⇑D)^[i] v) = ⊤ := by
  simp only [isCyclicVector_iff, AddMonoid.End.coe_pow]

/-- A vector whose first `n` iterates form a basis is cyclic of rank `n`. -/
theorem IsCyclicVector.of_basis (b : Basis (Fin n) R M) (hb : ∀ i, b i = (D ^ (i : ℕ)) v) :
    IsCyclicVector R D n v := by
  have : ⇑b = fun i : Fin n ↦ (D ^ (i : ℕ)) v := funext hb
  exact ⟨this ▸ b.linearIndependent, this ▸ b.span_eq⟩

/-- A vector is cyclic of rank `n` if and only if the determinant of its first `n` iterates in a
basis indexed by `Fin n` is a unit. -/
theorem isCyclicVector_iff_isUnit_det (b : Basis (Fin n) R M) :
    IsCyclicVector R D n v ↔ IsUnit (b.det fun i ↦ (D ^ (i : ℕ)) v) :=
  b.is_basis_iff_det

/-- The basis `v, D v, …, D^(n-1) v` given by a cyclic vector `v`. -/
def IsCyclicVector.basis (h : IsCyclicVector R D n v) : Basis (Fin n) R M :=
  Basis.mk h.1 h.2.ge

@[simp]
theorem IsCyclicVector.coe_basis (h : IsCyclicVector R D n v) :
    ⇑h.basis = fun i : Fin n ↦ (D ^ (i : ℕ)) v :=
  Basis.coe_mk _ _

/-- The `i`-th cyclic basis vector is the `i`-th iterate of the endomorphism on `v`. -/
theorem IsCyclicVector.basis_apply (h : IsCyclicVector R D n v) (i : Fin n) :
    h.basis i = (D^[i.val]) v := by
  simpa only [AddMonoid.End.coe_pow] using congrFun h.coe_basis i

/-- Summing the iterates of a cyclic vector with the cyclic coordinates of `x` recovers `x`. -/
theorem IsCyclicVector.sum_repr_iterate (h : IsCyclicVector R D n v) (x : M) :
    ∑ i : Fin n, h.basis.repr x i • (D^[i.val]) v = x := by
  simpa only [h.basis_apply] using h.basis.sum_repr x

/-- The basis given by a cyclic vector consists of the function iterates `(⇑D)^[i] v`. -/
theorem IsCyclicVector.coe_basis_eq_iterate (h : IsCyclicVector R D n v) :
    ⇑h.basis = fun i : Fin n ↦ (⇑D)^[i] v := by
  simp only [h.coe_basis, AddMonoid.End.coe_pow]

/-- A forward-invariant submodule containing a cyclic vector is the entire module. -/
theorem IsCyclicVector.eq_top_of_mem (h : IsCyclicVector R D n v) {W : Submodule R M}
    (hv : v ∈ W) (hW : ∀ x ∈ W, D x ∈ W) : W = ⊤ := by
  refine (Submodule.eq_top_iff_forall_basis_mem h.basis).mpr fun i ↦ ?_
  rw [h.basis_apply]
  exact Set.MapsTo.iterate (show Set.MapsTo D W W from fun {y} hy => hW y hy) i.val hv

/-- If all nonzero vectors are cyclic, every forward-invariant submodule is trivial. -/
theorem eq_bot_or_eq_top_of_forall_isCyclicVector
    (h : ∀ x : M, x ≠ 0 → ∃ n, IsCyclicVector R D n x)
    (W : Submodule R M) (hW : ∀ x ∈ W, D x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hw : W = ⊥
  · exact Or.inl hw
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨_, hc⟩ := h x hn
  exact Or.inr (hc.eq_top_of_mem hx hW)

/-! ### Endomorphisms with a power scaling a cyclic vector

Let `v` be a cyclic vector of rank `n > 0` for a linear endomorphism `f` with `fⁿ v = ε v`. Then the
complex `1 - f : M ⟶ M` is equivalent to `1 - ε : R ⟶ R`: the cokernel of `1 - f` is generated by
`v` and is `R / (1 - ε)`, and its kernel consists of the multiples `a • ∑_{i < n} fⁱ v` with
`(1 - ε) a = 0`. -/

section PowSmul

/-- If `fⁿ v = ε v`, then `1 - f` sends the sum `∑_{i < n} fⁱ v` to `(1 - ε) v`. -/
theorem _root_.Module.End.one_sub_apply_sum_pow_apply {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {f : Module.End R M} {ε : R} {v : M} {n : ℕ} (hε : (f ^ n) v = ε • v) :
    (1 - f) (∑ i ∈ Finset.range n, (f ^ i) v) = (1 - ε) • v := by
  rw [← LinearMap.sum_apply, ← mul_apply_eq_comp, mul_neg_geom_sum, LinearMap.sub_apply, hε,
    one_apply_eq_self, sub_smul, one_smul]

/-- If `fⁿ v = ε v`, then `∑_{i < n q} fⁱ v = (∑_{j < q} εʲ) • ∑_{i < n} fⁱ v`. -/
theorem _root_.Module.End.sum_range_mul_pow_apply {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {f : Module.End R M} {ε : R} {v : M} {n : ℕ} (hε : (f ^ n) v = ε • v) (q : ℕ) :
    ∑ i ∈ Finset.range (n * q), (f ^ i) v =
      (∑ j ∈ Finset.range q, ε ^ j) • ∑ i ∈ Finset.range n, (f ^ i) v := by
  have hq (j : ℕ) : (f ^ (n * j)) v = ε ^ j • v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [mul_add_one, pow_add, mul_apply_eq_comp, hε, map_smul, ih, smul_smul, pow_succ']
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add_one, Finset.sum_range_add, ih, Finset.sum_range_succ, add_smul,
      Finset.smul_sum (r := ε ^ q)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm (n * q) i, pow_add, mul_apply_eq_comp, hq, map_smul]

variable {f : Module.End R M} {ε : R}

private theorem IsCyclicVector.basis_eq_pow_apply (h : IsCyclicVector R f.toAddMonoidHom n v)
    (i : Fin n) : h.basis i = (f ^ (i : ℕ)) v := by
  rw [h.basis_apply, pow_apply_eq_iterate]
  -- `f.toAddMonoidHom` has the underlying function of `f` by definition.
  rfl

/-- Modulo the image of `1 - f`, every vector is a multiple of a cyclic vector of `f`. -/
theorem IsCyclicVector.exists_sub_smul_mem_range_one_sub
    (h : IsCyclicVector R f.toAddMonoidHom n v) (x : M) :
    ∃ a : R, x - a • v ∈ LinearMap.range (1 - f) := by
  refine ⟨∑ i, h.basis.repr x i, ?_⟩
  nth_rw 1 [← h.basis.sum_repr x]
  rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ ↦ ?_
  rw [← smul_sub, h.basis_eq_pow_apply]
  refine Submodule.smul_mem _ _ ⟨-∑ l ∈ Finset.range i, (f ^ l) v, ?_⟩
  rw [map_neg, ← LinearMap.sum_apply, ← mul_apply_eq_comp, mul_neg_geom_sum, LinearMap.sub_apply,
    one_apply_eq_self, neg_sub]

/-- If `v` is a cyclic vector of positive rank `n`, then only the zero multiple of
`∑_{i < n} fⁱ v` vanishes. -/
theorem IsCyclicVector.smul_sum_pow_apply_eq_zero_iff (h : IsCyclicVector R f.toAddMonoidHom n v)
    (hn : n ≠ 0) {a : R} : a • ∑ i ∈ Finset.range n, (f ^ i) v = 0 ↔ a = 0 := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ by rw [ha, zero_smul]⟩
  rw [← Fin.sum_univ_eq_sum_range fun i ↦ (f ^ i) v] at ha
  simp only [← h.basis_eq_pow_apply] at ha
  simpa [Finsupp.single_apply] using congr(h.basis.coord ⟨0, Nat.pos_of_ne_zero hn⟩ $ha)

/-- The complex `1 - f : M ⟶ M` retracts onto `1 - ε : R ⟶ R` by the maps `r₀`, the sum of the
coordinates, and `r₁`, the last coordinate. The map `s` sends `fⁱ v` to `∑_{l < i} fˡ v` and is the
part of the homotopy which computes the kernel of `1 - f`. -/
private theorem IsCyclicVector.exists_retraction (h : IsCyclicVector R f.toAddMonoidHom n v)
    (hn : n ≠ 0) (hε : (f ^ n) v = ε • v) :
    ∃ (r₀ r₁ : M →ₗ[R] R) (s : M →ₗ[R] M),
      r₀ v = 1 ∧ (∀ x, r₀ ((1 - f) x) = (1 - ε) * r₁ x) ∧
      ∀ x, s ((1 - f) x) = r₁ x • ∑ i ∈ Finset.range n, (f ^ i) v - x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hb := h.basis_eq_pow_apply
  have hv : h.basis 0 = v := by simpa using hb 0
  have hf (i : Fin n) : f (h.basis i.castSucc) = h.basis i.succ := by
    rw [hb, hb, ← mul_apply_eq_comp, ← pow_succ', Fin.val_castSucc, Fin.val_succ]
  have hl : f (h.basis (Fin.last n)) = ε • h.basis 0 := by
    rw [hb, ← mul_apply_eq_comp, ← pow_succ', Fin.val_last, hv, ← hε]
  let r₀ := h.basis.constr R fun _ ↦ (1 : R)
  let r₁ := h.basis.coord (Fin.last n)
  let s := h.basis.constr R fun i ↦ ∑ l ∈ Finset.range i, (f ^ l) v
  have hr₀ (i) : r₀ (h.basis i) = 1 := h.basis.constr_basis R _ i
  have hs (i) : s (h.basis i) = ∑ l ∈ Finset.range i, (f ^ l) v := h.basis.constr_basis R _ i
  refine ⟨r₀, r₁, s, hv ▸ hr₀ 0, fun x ↦ ?_, fun x ↦ ?_⟩
  · suffices r₀ ∘ₗ (1 - f) = (1 - ε) • r₁ from congr($this x)
    refine h.basis.ext fun i ↦ ?_
    cases i using Fin.lastCases with
    | last => simp [hl, hr₀, r₁]
    | cast i => simp [hf, hr₀, r₁, (Fin.castSucc_lt_last i).ne]
  · suffices s ∘ₗ (1 - f) = r₁.smulRight (∑ i ∈ Finset.range (n + 1), (f ^ i) v) - .id from
      congr($this x)
    have hs' (i) : s (h.basis i) + h.basis i = ∑ l ∈ Finset.range (i + 1), (f ^ l) v := by
      rw [hs, hb, Finset.sum_range_succ]
    have hs₀ : s (h.basis 0) = 0 := by simp [hs]
    refine h.basis.ext fun i ↦ ?_
    cases i using Fin.lastCases with
    | last => simp [hl, hs₀, r₁, eq_sub_iff_add_eq.2 (hs' (Fin.last n))]
    | cast i =>
      simp [hf, hs i.succ, r₁, (Fin.castSucc_lt_last i).ne, eq_sub_iff_add_eq.2 (hs' i.castSucc)]

/-- If `v` is a cyclic vector of positive rank `n` and `fⁿ v = ε v`, then `a v` lies in the image of
`1 - f` exactly when `1 - ε` divides `a`. -/
theorem IsCyclicVector.smul_mem_range_one_sub_iff (h : IsCyclicVector R f.toAddMonoidHom n v)
    (hn : n ≠ 0) (hε : (f ^ n) v = ε • v) {a : R} :
    a • v ∈ LinearMap.range (1 - f) ↔ 1 - ε ∣ a := by
  obtain ⟨r₀, r₁, -, hv, hr, -⟩ := h.exists_retraction hn hε
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨r₁ y, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c • ∑ i ∈ Finset.range n, (f ^ i) v, ?_⟩⟩
  · rw [← hr, hy, map_smul, hv, smul_eq_mul, mul_one]
  · rw [map_smul, Module.End.one_sub_apply_sum_pow_apply hε, smul_smul, hc, mul_comm]

/-- If `v` is a cyclic vector of rank `n` and `fⁿ v = ε v`, then the fixed vectors of `f` are the
multiples `a • ∑_{i < n} fⁱ v` with `(1 - ε) a = 0`. -/
theorem IsCyclicVector.mem_ker_one_sub_iff (h : IsCyclicVector R f.toAddMonoidHom n v)
    (hε : (f ^ n) v = ε • v) {x : M} :
    x ∈ LinearMap.ker (1 - f) ↔
      ∃ a : R, (1 - ε) * a = 0 ∧ a • ∑ i ∈ Finset.range n, (f ^ i) v = x := by
  constructor
  · intro hx
    obtain rfl | hn := eq_or_ne n 0
    · have : Subsingleton M := h.basis.repr.toEquiv.subsingleton
      exact ⟨0, mul_zero _, Subsingleton.elim _ _⟩
    obtain ⟨r₀, r₁, s, -, hr, hs⟩ := h.exists_retraction hn hε
    rw [LinearMap.mem_ker] at hx
    exact ⟨r₁ x, by rw [← hr, hx, map_zero], by rw [← sub_eq_zero, ← hs, hx, map_zero]⟩
  · rintro ⟨a, ha, rfl⟩
    rw [LinearMap.mem_ker, map_smul, Module.End.one_sub_apply_sum_pow_apply hε, smul_smul,
      mul_comm, ha, zero_smul]

end PowSmul

section Field

variable {K : Type*} [Field K] [Module K M] [FiniteDimensional K M]

/-- In a finite-dimensional vector space, a vector whose first `finrank K M` iterates are linearly
independent is cyclic of rank `finrank K M`. -/
theorem IsCyclicVector.of_linearIndependent_iterate
    (h : LinearIndependent K fun i : Fin (finrank K M) ↦ (⇑D)^[i] v) :
    IsCyclicVector K D (finrank K M) v :=
  isCyclicVector_iff_iterate.mpr ⟨h, h.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)⟩

omit [FiniteDimensional K M] in
/-- If the only nonzero forward-invariant subspace is the whole space, every nonzero
vector generates a basis under iteration of the semilinear map. -/
theorem _root_.LinearMap.isCyclicVector_of_eq_top_of_mapsTo {σ : K →+* K} (D : M →ₛₗ[σ] M)
    (hs : ∀ W : Submodule K M, Set.MapsTo D W W → W ≠ ⊥ → W = ⊤)
    (x : M) (hx : x ≠ 0) : IsCyclicVector K D.toAddMonoidHom (finrank K M) x := by
  have hd : ¬ LinearIndependent K (fun i : ℕ => D^[i] x) := by
    intro hi
    let s := (fun i : ℕ => D^[i] x) '' (Set.univ \ {0})
    have he : Submodule.span K s = ⊤ := by
      refine hs _ (Set.mapsTo_iff_image_subset.mpr ((Submodule.image_span_subset D _ _).mpr ?_)) ?_
      · rintro _ ⟨i, _, rfl⟩
        exact Submodule.subset_span ⟨i + 1, by simp, Function.iterate_succ_apply' D i x⟩
      · exact (Submodule.ne_bot_iff _).mpr
          ⟨_, Submodule.subset_span ⟨1, by simp, rfl⟩, hi.ne_zero 1⟩
    exact linearIndependent_iff_notMem_span.mp hi 0 (he.symm ▸ Submodule.mem_top)
  obtain ⟨n, hi, hn⟩ :=
    Function.exists_linearIndependent_iterate_mem_span_of_not_linearIndependent D hx hd
  let W := Submodule.span K (Set.range fun i : Fin (n + 1) => D^[i.val] x)
  have he : x ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have ht : W = ⊤ := by
    refine hs W ?_ (W.ne_bot_iff.mpr ⟨x, he, hx⟩)
    refine Set.mapsTo_iff_image_subset.mpr ((Submodule.image_span_subset D _ W).mpr ?_)
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [← Function.iterate_succ_apply' D]
    by_cases h : i.val = n
    · rw [h]; exact hn
    · exact Submodule.subset_span ⟨⟨i.val + 1, by omega⟩, rfl⟩
  have hc : finrank K M = n + 1 :=
    (finrank_eq_card_basis (Module.Basis.mk hi ht.ge)).trans (Fintype.card_fin _)
  rw [hc]
  exact isCyclicVector_iff_iterate.mpr ⟨hi, ht⟩

end Field

end TauCeti
