/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Form.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Form.Equiv
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.QuadraticForm.FppfNormalForm

/-!
# Clifford elements commuting with every vector, over a commutative ring

Let `Q` be a quadratic form on a module `M` over a commutative ring `R`, with polar form `b_Q`, and
let `α = CliffordAlgebra.involute`. For `v ∈ M` and `x ∈ C(Q)`,
`ι(v) x - α(x) ι(v)` is the contraction of `x` by the linear form `b_Q(v, ·)`
(`CliffordAlgebra.contractLeft_polarBilin`). So `x` satisfies `α(x) ι(v) = ι(v) x` for every `v`
exactly when it is annihilated by these contractions.

If `Q` is nondegenerate (`QuadraticForm.IsDiscrNondegenerate`: the discriminant is a unit in even
rank, the half-discriminant in odd rank), this makes `x` a scalar in two cases, with no assumption
on `2` in the first:

* `x` is even, in which case the hypothesis is that `x` commutes with every vector
  (`QuadraticForm.IsDiscrNondegenerate.exists_eq_algebraMap_of_mem_even`);
* the rank is even or `2` is invertible
  (`QuadraticForm.IsDiscrNondegenerate.exists_eq_algebraMap_of_involute_mul_ι`).

Neither condition can be dropped: for `Q = z²` over `𝔽₂`, the odd element `ι(1)` of the commutative
algebra `C(Q)` satisfies the hypothesis and is not a scalar.

`TauCeti.LinearAlgebra.CliffordAlgebra.Basic` proves the case of a finite-dimensional space over a
field in which `2` is invertible directly, without the reduction to the split form.

## Proof

Over a faithfully flat algebra `Q` becomes the split form `Σ x_i x_{l-1-i}`
(`QuadraticForm.IsDiscrNondegenerate.isFlatLocallySplit`), whose polar form represents every
coordinate form except the middle one in odd rank. If `x` is annihilated by the contractions with
the other coordinate forms, its contraction `y` with the middle one is annihilated by every
contraction, so `y` is a scalar (`CliffordAlgebra.exists_eq_algebraMap_of_contractLeft_eq_zero`).
When `x` is even, `y` is odd, hence zero. Being a scalar descends along faithfully flat algebras.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.4, for Clifford algebras and
  Clifford groups of quadratic spaces over a ring.
-/

public section

open scoped TensorProduct

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Contraction by the polar form is the twisted commutator with a vector**:
`b_Q(v, ·) ⌋ x = ι(v) x - α(x) ι(v)`, with no assumption on `2`. -/
theorem contractLeft_polarBilin (Q : QuadraticForm R M) (v : M) (x : CliffordAlgebra Q) :
    contractLeft (Q.polarBilin v) x = ι Q v * x - involute x * ι Q v := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [contractLeft_algebraMap, AlgHom.commutes, Algebra.commutes, sub_self]
  | add x y hx hy => rw [map_add, hx, hy, map_add, mul_add, add_mul]; abel
  | ι_mul x m hx =>
    rw [contractLeft_ι_mul, hx, map_mul, involute_ι, QuadraticMap.polarBilin_apply_apply,
      Algebra.smul_def, ← ι_mul_ι_add_swap]
    noncomm_ring

/-- An element `x` satisfies `α(x) ι(v) = ι(v) x` exactly when it is annihilated by the contraction
with `b_Q(v, ·)`. -/
theorem contractLeft_polarBilin_eq_zero_iff {Q : QuadraticForm R M} {v : M}
    {x : CliffordAlgebra Q} :
    contractLeft (Q.polarBilin v) x = 0 ↔ involute x * ι Q v = ι Q v * x := by
  rw [contractLeft_polarBilin, sub_eq_zero, eq_comm]

/-- An odd scalar is zero. -/
private theorem algebraMap_eq_zero_of_mem_evenOdd_one {Q : QuadraticForm R M} {r : R}
    (h : algebraMap R (CliffordAlgebra Q) r ∈ evenOdd Q 1) :
    algebraMap R (CliffordAlgebra Q) r = 0 :=
  Submodule.disjoint_def.mp (evenOdd_isCompl (Q := Q)).disjoint _
    (SetLike.algebraMap_mem_graded _ _) h

/-! ### The split form -/

section Split

open TauCeti.QuadraticForm (splitForm)

variable {l : ℕ}

private theorem contractLeft_proj_eq_zero {x : CliffordAlgebra (splitForm R l)}
    (hx : ∀ v : Fin l → R, involute x * ι (splitForm R l) v = ι (splitForm R l) v * x) {i : Fin l}
    (hi : i ≠ i.rev) : contractLeft (LinearMap.proj i : (Fin l → R) →ₗ[R] R) x = 0 := by
  have h : (splitForm R l).polarBilin (Pi.single i.rev 1) = LinearMap.proj i := by
    refine LinearMap.pi_ext fun j c ↦ ?_
    rw [QuadraticMap.polarBilin_apply_apply, TauCeti.QuadraticForm.polar_splitForm_single,
      LinearMap.proj_apply]
    by_cases hj : j = i
    · subst hj
      simp [hi]
    · have hj' : j.rev ≠ i.rev := fun h ↦ hj (Fin.rev_injective h)
      split_ifs with h
      · rw [← h] at hj'
        simp [hj', Ne.symm hj]
      · simp [hj', Ne.symm hj]
  rw [← h, contractLeft_polarBilin_eq_zero_iff.mpr (hx _)]

private theorem two_smul_contractLeft_proj_eq_zero {x : CliffordAlgebra (splitForm R l)}
    (hx : ∀ v : Fin l → R, involute x * ι (splitForm R l) v = ι (splitForm R l) v * x) (i : Fin l) :
    (2 : R) • contractLeft (LinearMap.proj i : (Fin l → R) →ₗ[R] R) x = 0 := by
  by_cases hi : i = i.rev
  · have h : (splitForm R l).polarBilin (Pi.single i 1) = (2 : R) • LinearMap.proj i := by
      refine LinearMap.pi_ext fun j c ↦ ?_
      rw [QuadraticMap.polarBilin_apply_apply, TauCeti.QuadraticForm.polar_splitForm_single,
        LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst hj
        simp [← hi]
      · have hj' : j.rev ≠ i := fun h ↦ hj (Fin.rev_injective (h.trans hi))
        simp [hj, hj', Ne.symm hj]
    rw [← LinearMap.smul_apply, ← map_smul, ← h, contractLeft_polarBilin_eq_zero_iff.mpr (hx _)]
  · rw [contractLeft_proj_eq_zero hx hi, smul_zero]

/-- An element is a scalar when it is annihilated by the contractions with the coordinate forms. -/
private theorem exists_eq_algebraMap_of_contractLeft_proj {Q : QuadraticForm R (Fin l → R)}
    {y : CliffordAlgebra Q}
    (hy : ∀ i, contractLeft (LinearMap.proj i : (Fin l → R) →ₗ[R] R) y = 0) :
    ∃ r, y = algebraMap R (CliffordAlgebra Q) r := by
  refine exists_eq_algebraMap_of_contractLeft_eq_zero Q y fun d ↦ ?_
  have hd : d = ∑ i, d (Pi.single i 1) • (LinearMap.proj i : (Fin l → R) →ₗ[R] R) := by
    refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_
    simp [Pi.single_apply]
  rw [hd, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, LinearMap.smul_apply, hy, smul_zero]

private theorem exists_eq_algebraMap_of_splitForm {x : CliffordAlgebra (splitForm R l)}
    (h : x ∈ evenOdd (splitForm R l) 0 ∨ Even l ∨ IsUnit (2 : R))
    (hx : ∀ v : Fin l → R, involute x * ι (splitForm R l) v = ι (splitForm R l) v * x) :
    ∃ r, x = algebraMap R _ r := by
  refine exists_eq_algebraMap_of_contractLeft_proj fun i ↦ ?_
  by_cases hi : i = i.rev
  · obtain h | h | h := h
    · -- the contraction `y` with the middle coordinate form is a scalar, and it is odd
      obtain ⟨r, hr⟩ : ∃ r, contractLeft (LinearMap.proj i : (Fin l → R) →ₗ[R] R) x =
          algebraMap R _ r := by
        refine exists_eq_algebraMap_of_contractLeft_proj fun j ↦ ?_
        by_cases hj : j = i
        · rw [hj, contractLeft_contractLeft]
        · have hj' : j ≠ j.rev := fun h' ↦ hj (Fin.ext (by
            have h1 := congrArg Fin.val h'
            have h2 := congrArg Fin.val hi
            rw [Fin.val_rev] at h1 h2
            omega))
          rw [contractLeft_comm, contractLeft_proj_eq_zero hx hj', map_zero, neg_zero]
      have hodd := contractLeft_mem_evenOdd (LinearMap.proj i : (Fin l → R) →ₗ[R] R) h
      rw [hr] at hodd ⊢
      exact algebraMap_eq_zero_of_mem_evenOdd_one hodd
    · have h2 := congrArg Fin.val hi
      rw [Fin.val_rev] at h2
      obtain ⟨k, hk⟩ := h
      omega
    · exact h.smul_eq_zero.mp (two_smul_contractLeft_proj_eq_zero hx i)
  · exact contractLeft_proj_eq_zero hx hi

end Split

/-! ### Descent and transport -/

/-- Being a scalar of the Clifford algebra descends along a faithfully flat algebra. -/
theorem exists_eq_algebraMap_of_baseChangeHom {n : Type*} [Fintype n] [LinearOrder n]
    {q : QuadraticForm R (n → R)} (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {x : CliffordAlgebra q}
    (h : ∃ s, baseChangeHom q S x = algebraMap S _ s) :
    ∃ r, x = algebraMap R (CliffordAlgebra q) r := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨f, hf⟩ := exists_leftInverse_algebraMap_of_projective q
  have h1 : (1 : S) ⊗ₜ[R] x = s ⊗ₜ[R] (1 : CliffordAlgebra q) := by
    rw [← baseChangeFormEquiv_symm_baseChangeHom, hs, AlgEquiv.commutes,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  -- the linear retraction `f` of the scalars recovers `s` as the image of `f x`
  have h2 : algebraMap R S (f x) = s := by
    have := congrArg (TensorProduct.rid R S ∘ f.lTensor S) h1
    have h1' : f 1 = 1 := by simpa using hf 1
    simpa [h1', Algebra.smul_def] using this
  refine ⟨f x, Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) _ ?_⟩
  rw [TensorProduct.mk_apply, TensorProduct.mk_apply, h1, Algebra.algebraMap_eq_smul_one,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, h2, mul_one]

/-- The hypothesis `α(x) ι(v) = ι(v) x` for the coordinate vectors passes to scalar extensions. -/
private theorem involute_mul_ι_baseChangeHom {n : Type*} [Fintype n] [LinearOrder n]
    {q : QuadraticForm R (n → R)} (S : Type*) [CommRing S] [Algebra R S] {x : CliffordAlgebra q}
    (hx : ∀ v, involute x * ι q v = ι q v * x) (v : n → S) :
    involute (baseChangeHom q S x) * ι (QuadraticForm.baseChangeForm q S) v =
      ι (QuadraticForm.baseChangeForm q S) v * baseChangeHom q S x := by
  simp only [ι_eq_sum_smul_baseChangeHom v, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, ← baseChangeHom_involute, ← map_mul, hx]

/-- The hypothesis `α(x) ι(v) = ι(v) x` is transported by isometries. -/
private theorem involute_mul_ι_equivOfIsometry {N : Type*} [AddCommGroup N] [Module R N]
    {Q : QuadraticForm R M} {Q' : QuadraticForm R N} (e : Q.IsometryEquiv Q')
    {x : CliffordAlgebra Q} (hx : ∀ v, involute x * ι Q v = ι Q v * x) (v : N) :
    involute (equivOfIsometry e x) * ι Q' v = ι Q' v * equivOfIsometry e x := by
  have hι : ι Q' v = equivOfIsometry e (ι Q (e.symm v)) := by simp
  have hα : involute (equivOfIsometry e x) = equivOfIsometry e (involute x) := by
    rw [equivOfIsometry_apply, equivOfIsometry_apply, map_involute]
  rw [hι, hα, ← map_mul, ← map_mul, hx]

end CliffordAlgebra

namespace QuadraticForm.IsDiscrNondegenerate

open CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

private theorem exists_eq_algebraMap (hQ : IsDiscrNondegenerate Q) {x : CliffordAlgebra Q}
    (h : x ∈ evenOdd Q 0 ∨ Even (Module.finrank R M) ∨ IsUnit (2 : R))
    (hx : ∀ v, involute x * ι Q v = ι Q v * x) : ∃ r, x = algebraMap R _ r := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (CliffordAlgebra Q)
    exact ⟨0, Subsingleton.elim _ _⟩
  have := hQ.free
  have := hQ.finite
  let b := Module.finBasis R M
  let e : Q.IsometryEquiv (Q.comp (b.equivFun.symm : (Fin _ → R) →ₗ[R] M)) :=
    { b.equivFun with map_app' := fun m ↦ by simp }
  obtain ⟨S, _, _, P, _, hP⟩ := isFlatLocallySplit_iff.mp (hQ.of_equivalent ⟨e⟩).isFlatLocallySplit
  have hS : ∃ s, baseChangeHom _ S (equivOfIsometry e x) = algebraMap S _ s := by
    have h' : equivOfIsometry hP.isometryEquiv (baseChangeHom _ S (equivOfIsometry e x)) ∈
        evenOdd _ 0 ∨ Even (Module.finrank R M) ∨ IsUnit (2 : S) := by
      refine h.imp (fun h ↦ ?_) (Or.imp id fun h ↦ ?_)
      · rw [equivOfIsometry_apply, equivOfIsometry_apply]
        exact map_mem_evenOdd _ (baseChangeHom_mem_evenOdd (map_mem_evenOdd _ h))
      · simpa only [map_ofNat] using h.map (algebraMap R S)
    obtain ⟨s, hs⟩ := exists_eq_algebraMap_of_splitForm h'
      (involute_mul_ι_equivOfIsometry _ (involute_mul_ι_baseChangeHom S
        (involute_mul_ι_equivOfIsometry e hx)))
    exact ⟨s, (equivOfIsometry hP.isometryEquiv).injective (by rw [hs, AlgEquiv.commutes])⟩
  obtain ⟨r, hr⟩ := exists_eq_algebraMap_of_baseChangeHom S hS
  exact ⟨r, (equivOfIsometry e).injective (by rw [hr, AlgEquiv.commutes])⟩

/-- **An even Clifford element commuting with every vector is a scalar**, for a nondegenerate form
of any rank over any commutative ring. Nothing is assumed of `2`. -/
theorem exists_eq_algebraMap_of_mem_even (hQ : IsDiscrNondegenerate Q) {x : CliffordAlgebra Q}
    (h : x ∈ even Q) (hx : ∀ v, Commute x (ι Q v)) : ∃ r, x = algebraMap R _ r := by
  refine hQ.exists_eq_algebraMap (.inl ?_) fun v ↦ ?_
  · rwa [← even_toSubmodule, Subalgebra.mem_toSubmodule]
  · rw [involute_eq_of_mem_even h, (hx v).eq]

/-- **A Clifford element with `α(x) ι(v) = ι(v) x` for every vector `v` is a scalar**, for a
nondegenerate form, when the rank is even or `2` is invertible. -/
theorem exists_eq_algebraMap_of_involute_mul_ι (hQ : IsDiscrNondegenerate Q)
    (h2 : Even (Module.finrank R M) ∨ IsUnit (2 : R)) {x : CliffordAlgebra Q}
    (hx : ∀ v, involute x * ι Q v = ι Q v * x) : ∃ r, x = algebraMap R _ r :=
  hQ.exists_eq_algebraMap (.inr h2) hx

end QuadraticForm.IsDiscrNondegenerate
