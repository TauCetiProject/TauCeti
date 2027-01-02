/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Involution.OddOrder
public import TauCeti.RepresentationTheory.Compact.LocallyConvex.Integrated.CyclicAverage
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Operator.Compact.CollectivelyCompact
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.RepresentationTheory.Continuous.Subrepresentation

/-!
# Canonical orientations of circle-invariant operators

Let the circle `ℝ ⧸ T ℤ` act strongly continuously on real Banach spaces `E` and `F`, commuting
with continuous almost complex structures `J` and `J'`. Let `A : E →L F` be a Fredholm operator
intertwining `J` and `J'`, and `B` a compact perturbation of `A`, both commuting with the circle.
Examples are the operators on sections over `S¹ × Y` whose coefficients do not depend on the circle
coordinate `s`, with the circle acting by translation in `s`. This file shows that the canonical
orientation of the determinant line of `B`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`) is determined by the circle-invariant
vectors: the nonzero Fourier modes contribute the orientation given by bijectivity, once `A` and
`B` are bijective on them.

* **High modes.** Suppose there are no nonzero invariant vectors and `A` is bijective. The averages
  `e_n` over the cyclic subgroups of order `n` converge strongly to `0`
  (`ContRepresentation.tendsto_aeval_cyclicAveragePoly`), so `e_n (B - A) → 0` in operator norm by
  compactness. On the vectors fixed by the subgroup of order `n`, the sum of the Fourier modes
  divisible by `n`, the operator `A + t (B - A)` agrees with `A + t e_n (B - A)`, so for large `n`
  it is bijective there for all `t ∈ [0, 1]` at once
  (`TauCeti.eventually_bijective_restrictEigenspace_cyclicReflectionPoly`).
* **Finitely many paired modes.** For odd `n` the remaining modes, those not divisible by `n`, are
  paired by `k ↦ -k`, and a polynomial in the rotation by `T / n` is a complex structure on their
  sum commuting with `A` and `B`. They contribute the sign `1`
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one`). So the
  sign of `B` is `1` when there are no invariant vectors
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_one_of_circle`). No
  infinite product of signs occurs.
* **The invariant block.** In general the Haar reflection (`ContRepresentation.haarReflection`) is
  an involution splitting `B` into its restriction `B₀` to the invariant vectors and its
  restriction to the vectors of average zero, to which the previous step applies. The canonical
  orientation of `B` is that of `B₀` tensored with the orientation given by bijectivity
  (`IsComplexLinearMap.canonicalDetLineOrientation_eq_rayOfNeZero_of_circle`). Here `B₀` need not
  be bijective. The determinant sign of `B` is that of `B₀`
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_circle`).

The reference `A` can be exchanged for any other complex-linear operator differing from it by a
compact one without changing the canonical orientation of `B`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`). So its bijectivity on the nonzero
modes is a condition on the choice of reference. The model case is `∂_s + D`, with `D` a
self-adjoint elliptic operator on `Y` commuting with the almost complex structure: after
complexification it acts on the mode `e^{2πiks/T}` as `2πik/T + D`, which is invertible for `k ≠ 0`
as the spectrum of `D` is real.

In the comparison of the canonical homology orientation of `S¹ × Y` with the product orientation,
this is the step that removes the nonzero Fourier modes in `s`.

## Main results

* `TauCeti.eventually_bijective_restrictEigenspace_cyclicReflectionPoly`: uniform bijectivity on
  high modes.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_one_of_circle`: without
  invariant vectors the determinant sign is `1`.
* `IsComplexLinearMap.canonicalDetLineOrientation_eq_rayOfNeZero_of_circle`: the canonical
  orientation through the invariant vectors.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_circle`: the
  determinant sign is that of the restriction to the invariant vectors.
* `IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_circle_of_injective`: the same
  with the invariant vectors given as the image of another space, as by pullback from `Y`.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. **52** (1999),
  453–609 (the canonical homology orientation through a complex-linear deformation operator).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (orientations of determinant lines through
  the complex-linear part).
-/

public section

noncomputable section

open Module Module.End ContinuousLinearMap ContRepresentation Set Filter TensorProduct
open Polynomial (aeval)
open scoped Topology

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F} {A B : E →L[ℝ] F}
  {π : ContRepresentation ℝ (Multiplicative (AddCircle T)) E}
  {ρ : ContRepresentation ℝ (Multiplicative (AddCircle T)) F}
  (hπ : Continuous fun p : Multiplicative (AddCircle T) × E ↦ π p.1 p.2)
  (hρ : Continuous fun p : Multiplicative (AddCircle T) × F ↦ ρ p.1 p.2)

/-! ### High modes -/

omit [CompleteSpace E] [CompleteSpace F] in
/-- On the vectors fixed by a cyclic subgroup, composing with the average over the subgroup does
not change an intertwining operator. -/
private theorem aeval_cyclicAveragePoly_apply_of_mem {σE : E →L[ℝ] E} {σF : F →L[ℝ] F} {n : ℕ}
    (hn : n ≠ 0) (hσE : σE ^ n = 1) (hσF : σF ^ n = 1) {C : E →L[ℝ] F}
    (hC : C.comp σE = σF.comp C) {x : E}
    (hx : x ∈ eigenspace ((aeval σE (cyclicReflectionPoly n) : E →L[ℝ] E) : End ℝ E) 1) :
    aeval σF (cyclicAveragePoly n) (C x) = C x := by
  rw [eigenspace_aeval_cyclicReflectionPoly_one_eq_eigenspace hn hσE, mem_eigenspace_iff,
    one_smul, ContinuousLinearMap.coe_coe] at hx
  have hCx : σF (C x) = C x := by rw [← ContinuousLinearMap.comp_apply, ← hC, comp_apply, hx]
  have hσF' : (σF : End ℝ F) ^ n = 1 := by
    rw [← ContinuousLinearMap.toLinearMap_pow, hσF, ContinuousLinearMap.toLinearMap_one]
  rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_aeval]
  exact (aeval_cyclicAveragePoly_apply_eq_self_iff hn hσF').2 hCx

include hρ in
/-- **Uniform bijectivity on high modes.** Let `A` be a bijective operator and `B` a compact
perturbation of it, both intertwining strongly continuous actions of the circle on Banach spaces,
and suppose that the target has no nonzero invariant vectors. For large `n` every operator
`A + t (B - A)`, `0 ≤ t ≤ 1`, is bijective between the vectors fixed by the cyclic subgroup of
order `n + 1`, the `1`-eigenspaces of the cyclic reflections (`TauCeti.cyclicReflectionPoly`). For
sections over a circle these are the sums of the Fourier modes divisible by `n + 1`. -/
theorem eventually_bijective_restrictEigenspace_cyclicReflectionPoly
    (hρ₀ : ρ.invariants = ⊥) (hA : Function.Bijective A) (hK : IsCompactOperator ⇑(B - A))
    (hAπ : ∀ g, A.comp (π g) = (ρ g).comp A) (hBπ : ∀ g, B.comp (π g) = (ρ g).comp B) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ hσ : (A + t • (B - A)).comp (aeval (π (cyclicRotation T (n + 1)))
          (cyclicReflectionPoly (n + 1))) =
        (aeval (ρ (cyclicRotation T (n + 1))) (cyclicReflectionPoly (n + 1))).comp
          (A + t • (B - A)),
      Function.Bijective ((A + t • (B - A)).restrictEigenspace hσ 1) := by
  have hCπ (g) : (B - A).comp (π g) = (ρ g).comp (B - A) := by
    rw [sub_comp, comp_sub, hAπ, hBπ]
  -- The averages over the cyclic subgroups converge strongly to `0`, so they converge to `0` in
  -- operator norm after composition with the compact operator `B - A`.
  have hlim (y : F) : Tendsto (fun n : ℕ ↦ aeval (ρ (cyclicRotation T (n + 1)))
      (cyclicAveragePoly (n + 1)) y) atTop (𝓝 ((0 : F →L[ℝ] F) y)) := by
    have hy : locallyConvexHaarAverageMap ρ hρ y = 0 := by
      simpa [hρ₀] using locallyConvexHaarAverageMap_mem_invariants ρ hρ y
    simpa [hy] using tendsto_aeval_cyclicAveragePoly ρ hρ y
  have hnorm := hK.tendsto_norm_sub_comp hlim
  simp only [sub_zero] at hnorm
  have hAi : A.IsInvertible :=
    ⟨.ofBijective A (LinearMap.ker_eq_bot.2 hA.1) (LinearMap.range_eq_top.2 hA.2),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  have hsmall := (hnorm.const_mul ‖A.inverse‖).eventually_lt_const (by simp : _ < (1 : ℝ))
  filter_upwards [hsmall] with n hn t ht hσ
  set σE := π (cyclicRotation T (n + 1))
  set σF := ρ (cyclicRotation T (n + 1))
  set e := aeval σF (cyclicAveragePoly (n + 1))
  -- The operator `A + t e (B - A)` is bijective, and agrees with `A + t (B - A)` on the vectors
  -- fixed by the subgroup.
  have hinv : (A + t • e.comp (B - A)).IsInvertible := by
    refine hAi.of_mul_norm_sub_lt le_rfl (lt_of_le_of_lt ?_ hn)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have heσ : e.comp σF = σF.comp e :=
    (comp_aeval_eq_aeval_comp (A := σF) rfl (cyclicAveragePoly (n + 1))).symm
  have hσ' : (A + t • e.comp (B - A)).comp σE = σF.comp (A + t • e.comp (B - A)) := by
    rw [add_comp, smul_comp, comp_add, comp_smul, hAπ, comp_assoc, hCπ, ← comp_assoc, heσ,
      comp_assoc]
  have hbij := restrictEigenspace_bijective hinv.bijective
    (comp_aeval_eq_aeval_comp hσ' (cyclicReflectionPoly (n + 1))) 1
  convert hbij using 2
  refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
  have hx := aeval_cyclicAveragePoly_apply_of_mem n.succ_ne_zero (apply_cyclicRotation_pow π _)
    (apply_cyclicRotation_pow ρ _) (hCπ (cyclicRotation T (n + 1))) x.property
  simp only [coe_restrictEigenspace_apply, add_apply, smul_apply, comp_apply]
  rw [hx]

/-! ### The determinant sign without invariant vectors -/

include hρ in
/-- **Nonzero Fourier modes have determinant sign `1`.** Let the circle act strongly continuously
on Banach spaces `E` and `F`, commuting with almost complex structures `J` and `J'`, and suppose
that `F` has no nonzero invariant vectors. Let `A` be a bijective operator intertwining `J` and
`J'`, and `B` a bijective operator with `B - A` compact, both intertwining the actions. Then the
canonical orientation of `B` built from `A` has determinant sign `1`: it is the orientation given by
bijectivity (`Module.Ray.detLineSign_eq_one_iff`). -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_one_of_circle
    (hρ₀ : ρ.invariants = ⊥) (hJE : ∀ g x, π g (J x) = J (π g x))
    (hJF : ∀ g y, ρ g (J' y) = J' (ρ g y)) (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F))
    (hAF : A.IsFredholm) (hK : IsCompactOperator ⇑(B - A))
    (hAπ : ∀ g, A.comp (π g) = (ρ g).comp A) (hBπ : ∀ g, B.comp (π g) = (ρ g).comp B)
    (hAb : Function.Bijective A) (hBb : Function.Bijective B) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign = 1 := by
  -- Choose a cyclic subgroup of odd order `2 m + 1` on whose fixed vectors the whole segment from
  -- `A` to `B` is bijective.
  obtain ⟨m, hm⟩ := ((tendsto_id.const_mul_atTop' (r := 2) two_pos).eventually
    (eventually_bijective_restrictEigenspace_cyclicReflectionPoly hρ hρ₀ hAb hK hAπ hBπ)).exists
  simp only [id_eq] at hm
  have hσE := apply_cyclicRotation_pow π (2 * m + 1)
  have hσF := apply_cyclicRotation_pow ρ (2 * m + 1)
  have hAσ := hAπ (cyclicRotation T (2 * m + 1))
  have hBσ := hBπ (cyclicRotation T (2 * m + 1))
  have hAτ := comp_aeval_eq_aeval_comp hAσ (cyclicReflectionPoly (2 * m + 1))
  have hBτ := comp_aeval_eq_aeval_comp hBσ (cyclicReflectionPoly (2 * m + 1))
  -- The modes not divisible by `2 m + 1` contribute the sign `1`.
  rw [hA.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one (odd_two_mul_add_one m) hσE hσF
    (hJE _) (hJF _) hAF hK hAσ hBσ (restrictEigenspace_bijective hAb hAτ (-1))
    (restrictEigenspace_bijective hBb hBτ (-1))]
  -- On the others the segment from `A` to `B` is bijective.
  refine IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective _ _ _
    fun t ht ↦ ?_
  have hσ : (A + t • (B - A)).comp (aeval (π (cyclicRotation T (2 * m + 1)))
      (cyclicReflectionPoly (2 * m + 1))) = (aeval (ρ (cyclicRotation T (2 * m + 1)))
      (cyclicReflectionPoly (2 * m + 1))).comp (A + t • (B - A)) := by
    rw [add_comp, smul_comp, sub_comp, comp_add, comp_smul, comp_sub, hAτ, hBτ]
  convert hm t ht hσ using 2
  exact ContinuousLinearMap.ext fun x ↦ Subtype.ext (by simp)

/-! ### Reduction to the invariant vectors -/

/-- A continuous almost complex structure commuting with a strongly continuous action of the circle
commutes with the Haar reflection. -/
theorem AlmostComplexStructure.haarReflection_apply_comm (hJ : Continuous J)
    (hJE : ∀ g x, π g (J x) = J (π g x)) (x : E) :
    haarReflection π hπ (J x) = J (haarReflection π hπ x) :=
  (DFunLike.congr_fun (comp_haarReflection hπ hπ (B := ⟨J.toLinearMap, hJ⟩)
    fun g ↦ ContinuousLinearMap.ext fun x ↦ (hJE g x).symm) x).symm

section Reduction

variable (hJ : Continuous J) (hJ' : Continuous J') (hJE : ∀ g x, π g (J x) = J (π g x))
  (hJF : ∀ g y, ρ g (J' y) = J' (ρ g y)) (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F))
  (hAF : A.IsFredholm) (hK : IsCompactOperator ⇑(B - A))
  (hAπ : ∀ g, A.comp (π g) = (ρ g).comp A) (hBπ : ∀ g, B.comp (π g) = (ρ g).comp B)
  (hAc : Function.Bijective (A.restrictEigenspace (comp_haarReflection hπ hρ hAπ) (-1)))
  (hBc : Function.Bijective (B.restrictEigenspace (comp_haarReflection hπ hρ hBπ) (-1)))

include hAc hBc in
/-- The determinant sign of the restriction of a circle-invariant operator to the vectors of average
zero is `1`, when it and its complex-linear reference are bijective there. -/
private theorem detLineSign_restrictEigenspace_haarReflection_neg_one :
    ((hA.restrictEigenspace (J.haarReflection_apply_comm hπ hJ hJE)
        (J'.haarReflection_apply_comm hρ hJ' hJF) (comp_haarReflection hπ hρ hAπ)
        (-1)).canonicalDetLineOrientation
      (hAF.restrictEigenspace_neg_one (involutive_haarReflection π hπ)
        (involutive_haarReflection ρ hρ) (comp_haarReflection hπ hρ hAπ))
      (hK.restrictEigenspace_sub (comp_haarReflection hπ hρ hAπ)
        (comp_haarReflection hπ hρ hBπ) (-1))).detLineSign = 1 := by
  -- The circle acts on the vectors of average zero, without nonzero invariant vectors.
  have hE (g) (x) (hx : x ∈ eigenspace (haarReflection π hπ : End ℝ E) (-1)) :
      π g x ∈ eigenspace (haarReflection π hπ : End ℝ E) (-1) := by
    rw [mem_eigenspace_haarReflection_neg_one_iff] at hx ⊢
    rw [locallyConvexHaarAverageMap_apply_apply, hx]
  have hF (g) (y) (hy : y ∈ eigenspace (haarReflection ρ hρ : End ℝ F) (-1)) :
      ρ g y ∈ eigenspace (haarReflection ρ hρ : End ℝ F) (-1) := by
    rw [mem_eigenspace_haarReflection_neg_one_iff] at hy ⊢
    rw [locallyConvexHaarAverageMap_apply_apply, hy]
  have hρc : Continuous fun p : Multiplicative (AddCircle T) ×
      eigenspace (haarReflection ρ hρ : End ℝ F) (-1) ↦ ρ.subrepresentation _ hF p.1 p.2 :=
    continuous_apply_prod (continuous_subrepresentation_apply
      (continuous_apply_of_continuous_apply_prod hρ))
  have hinv : (ρ.subrepresentation _ hF).invariants = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun y hy ↦ Subtype.ext ?_
    have hy' : (y : F) ∈ ρ.invariants := fun g ↦ by simpa using congr(($(hy g) : F))
    rw [← (locallyConvexHaarAverageMap_apply_eq_self_iff ρ hρ).2 hy',
      (mem_eigenspace_haarReflection_neg_one_iff ρ hρ).1 y.property, ZeroMemClass.coe_zero]
  exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_one_of_circle
    (π := π.subrepresentation _ hE) hρc hinv
    (fun g x ↦ Subtype.ext (by simp [hJE])) (fun g y ↦ Subtype.ext (by simp [hJF])) _ _ _
    (fun g ↦ ContinuousLinearMap.ext fun x ↦ Subtype.ext (by simpa using congr($(hAπ g) x)))
    (fun g ↦ ContinuousLinearMap.ext fun x ↦ Subtype.ext (by simpa using congr($(hBπ g) x)))
    hAc hBc

include hAc in
/-- **The canonical orientation through the circle-invariant vectors.** Let the circle act strongly
continuously on Banach spaces `E` and `F`, commuting with continuous almost complex structures `J`
and `J'`. Let `A` be a Fredholm operator intertwining `J` and `J'`, and `B` an operator with `B - A`
compact, both intertwining the actions and bijective between the vectors of average zero
(`ContRepresentation.bijective_restrictEigenspace_haarReflection_neg_one_iff`). If `u` lies in the
canonical orientation of the restriction `B₀` of `B` to the invariant vectors, the canonical
orientation of `B` is that of the element of `det B` corresponding to `u ⊗ 1`, where `1` is the
generator given by bijectivity on the vectors of average zero. The restriction `B₀` may have a
kernel and a cokernel. -/
theorem IsComplexLinearMap.canonicalDetLineOrientation_eq_rayOfNeZero_of_circle
    [FiniteDimensional ℝ (B.restrictEigenspace (comp_haarReflection hπ hρ hBπ) 1).ker]
    [FiniteDimensional ℝ (B.restrictEigenspace (comp_haarReflection hπ hρ hBπ) (-1)).ker]
    [FiniteDimensional ℝ (eigenspace (haarReflection ρ hρ : End ℝ F) 1 ⧸
      (B.restrictEigenspace (comp_haarReflection hπ hρ hBπ) 1).range)]
    [FiniteDimensional ℝ (eigenspace (haarReflection ρ hρ : End ℝ F) (-1) ⧸
      (B.restrictEigenspace (comp_haarReflection hπ hρ hBπ) (-1)).range)]
    {u : (B.restrictEigenspace (comp_haarReflection hπ hρ hBπ) 1 :
      eigenspace (haarReflection π hπ : End ℝ E) 1 →ₗ[ℝ]
        eigenspace (haarReflection ρ hρ : End ℝ F) 1).detLine} (hu : u ≠ 0)
    (hou : rayOfNeZero ℝ u hu =
      (hA.restrictEigenspace (J.haarReflection_apply_comm hπ hJ hJE)
        (J'.haarReflection_apply_comm hρ hJ' hJF) (comp_haarReflection hπ hρ hAπ)
        1).canonicalDetLineOrientation
      (hAF.restrictEigenspace_one (involutive_haarReflection π hπ)
        (involutive_haarReflection ρ hρ) (comp_haarReflection hπ hρ hAπ))
      (hK.restrictEigenspace_sub (comp_haarReflection hπ hρ hAπ)
        (comp_haarReflection hπ hρ hBπ) 1)) :
    hA.canonicalDetLineOrientation hAF hK =
      rayOfNeZero ℝ ((detLineEigenspaceEquiv B (involutive_haarReflection π hπ)
          (involutive_haarReflection ρ hρ) (comp_haarReflection hπ hρ hBπ)).symm
        (u ⊗ₜ (LinearMap.detLineEquivOfBijective hBc).symm 1))
        ((LinearEquiv.map_ne_zero_iff _).2
          (tmul_ne_zero hu ((LinearEquiv.map_ne_zero_iff _).2 one_ne_zero))) :=
  hA.canonicalDetLineOrientation_eq_rayOfNeZero_detLineEigenspaceEquiv_symm _ _ _ _ hAF hK _ _ hu
    ((LinearEquiv.map_ne_zero_iff _).2 one_ne_zero) hou ((Module.Ray.detLineSign_eq_one_iff hBc _).1
      (detLineSign_restrictEigenspace_haarReflection_neg_one hπ hρ hJ hJ' hJE hJF hA hAF hK hAπ hBπ
        hAc hBc)).symm

include hAc hBc in
/-- **The determinant sign through the circle-invariant vectors.** In the situation of
`IsComplexLinearMap.canonicalDetLineOrientation_eq_rayOfNeZero_of_circle`, the determinant sign of
the canonical orientation of `B` is that of its restriction to the invariant vectors, the
`1`-eigenspaces of the Haar reflections (`ContRepresentation.eigenspace_haarReflection_one`), built
from the restriction of `A`. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_circle :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign =
      ((hA.restrictEigenspace (J.haarReflection_apply_comm hπ hJ hJE)
          (J'.haarReflection_apply_comm hρ hJ' hJF) (comp_haarReflection hπ hρ hAπ)
          1).canonicalDetLineOrientation
        (hAF.restrictEigenspace_one (involutive_haarReflection π hπ)
          (involutive_haarReflection ρ hρ) (comp_haarReflection hπ hρ hAπ))
        (hK.restrictEigenspace_sub (comp_haarReflection hπ hρ hAπ)
          (comp_haarReflection hπ hρ hBπ) 1)).detLineSign := by
  rw [hA.detLineSign_canonicalDetLineOrientation_eq_mul (involutive_haarReflection π hπ)
      (involutive_haarReflection ρ hρ) (J.haarReflection_apply_comm hπ hJ hJE)
      (J'.haarReflection_apply_comm hρ hJ' hJF) hAF hK (comp_haarReflection hπ hρ hAπ)
      (comp_haarReflection hπ hρ hBπ),
    detLineSign_restrictEigenspace_haarReflection_neg_one hπ hρ hJ hJ' hJE hJF hA hAF hK hAπ hBπ
      hAc hBc, mul_one]

include hπ hρ hJ hJ' hJE hJF hAc hBc in
/-- **The determinant sign as the sign of an operator on the quotient.** In the situation of
`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_circle`, let `P` and `Q`
be injective operators from Banach spaces `E₀` and `F₀` onto the invariant vectors, commuting with
the almost complex structures and conjugating `A₀` to `A` and `B₀` to `B`. Then the determinant sign
of the canonical orientation of `B` is that of `B₀`, built from `A₀`.

For operators on sections over `S¹ × Y` with coefficients independent of the circle coordinate,
`P` and `Q` are the pullbacks of sections over `Y`, and `A₀` and `B₀` the operators on `Y`. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_circle_of_injective
    {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] {J₀ : AlmostComplexStructure E₀}
    {J₀' : AlmostComplexStructure F₀} {A₀ B₀ : E₀ →L[ℝ] F₀}
    (hA₀ : IsComplexLinearMap J₀ J₀' (A₀ : E₀ →ₗ[ℝ] F₀)) (hA₀F : A₀.IsFredholm)
    (hK₀ : IsCompactOperator ⇑(B₀ - A₀)) {P : E₀ →L[ℝ] E} {Q : F₀ →L[ℝ] F}
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPr : LinearMap.range (P : E₀ →ₗ[ℝ] E) = π.invariants)
    (hQr : LinearMap.range (Q : F₀ →ₗ[ℝ] F) = ρ.invariants) (hPJ : ∀ x, P (J₀ x) = J (P x))
    (hQJ : ∀ y, Q (J₀' y) = J' (Q y)) (hAP : A.comp P = Q.comp A₀) (hBP : B.comp P = Q.comp B₀) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign =
      (hA₀.canonicalDetLineOrientation hA₀F hK₀).detLineSign := by
  rw [hA.detLineSign_canonicalDetLineOrientation_eq_of_circle hπ hρ hJ hJ' hJE hJF hAF hK hAπ hBπ
    hAc hBc]
  exact hA.detLineSign_canonicalDetLineOrientation_restrictEigenspace_one_eq
    (involutive_haarReflection π hπ) (involutive_haarReflection ρ hρ) _ _ hAF hK _ _ hA₀ hA₀F
    hK₀ hP hQ (hPr.trans (eigenspace_haarReflection_one π hπ).symm)
    (hQr.trans (eigenspace_haarReflection_one ρ hρ).symm) hPJ hQJ hAP hBP

end Reduction

end TauCeti
