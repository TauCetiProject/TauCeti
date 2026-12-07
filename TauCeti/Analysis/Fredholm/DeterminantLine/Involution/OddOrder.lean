/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Involution.Complex
public import TauCeti.RingTheory.RootsOfUnity.OddOrder
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Canonical orientations of operators commuting with a symmetry of odd order

Let `σE` and `σF` be continuous linear endomorphisms of real Banach spaces `E` and `F` with
`σ ^ n = 1` for an odd `n`, commuting with almost complex structures `J` of `E` and `J'` of `F`, and
let `B` be a compact perturbation of a Fredholm operator `A` intertwining `J` and `J'`, both
intertwining `σE` and `σF`. On a cyclic cover of odd degree of a torus, `σ` is a generator of the
deck group and `B` the normal operator of the cover. This file shows that the determinant sign of
the canonical orientation of `B` (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`) is
that of its restriction to the vectors fixed by `σ`, once `A` and `B` are bijective on the
complement
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one`).

For double covers the deck transformation is an involution, and the determinant sign of `B` is
the product of the signs of its restrictions to the two eigenspaces
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`). For odd `n` the
cyclic reflection `τ = 2 e(σ) - 1` (`TauCeti.cyclicReflectionPoly`), with `e(σ)` the average of
the powers of `σ`, is an involution commuting with everything that commutes with `σ`. Its
`1`-eigenspace consists of the vectors fixed by `σ`, and on its `-1`-eigenspace the polynomial
`K = f(σ)` of `TauCeti.cyclicComplexStructurePoly` is an almost complex structure
(`TauCeti.aeval_cyclicComplexStructurePoly_sq`). The restriction `B₋` of `B` to the
`-1`-eigenspaces is complex linear for `K`, and so is the whole segment from `A₋` to `B₋`.

* **The general statement.** Let `τE`, `τF` be involutions commuting with the almost complex
  structures and with `A`, `B`, and `KE`, `KF` continuous linear maps commuting with `τ`, `A` and
  `B` and squaring to `-1` on the `-1`-eigenspaces of `τ`. If `A₋` and `B₋` are bijective, the
  determinant sign of the canonical orientation of `B` is that of its restriction `B₊` to the
  `1`-eigenspaces
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_restrictEigenspace_one`).
  The sign of `B` is the product of the signs of `B₊` and `B₋`. The complex orientations of the
  bijective `A₋` for `J` and for `K` are both the orientation given by bijectivity
  (`TauCeti.IsComplexLinearMap.complexDetLineOrientation_of_bijective`), so the canonical
  orientations of `B₋` built from `A₋` for `J` and for `K` agree. For `K` the reference can be
  moved to `B₋` itself (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`), where
  the canonical orientation of the bijective `B₋` has sign `1`.
* **Symmetries of odd order.** With `τ = 2 e(σ) - 1` and `K = f(σ)` this gives the statement for
  `σ ^ n = 1`, `n` odd
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one`).
  Polynomials in intertwined operators are intertwined (`Function.Semiconj.aeval`,
  `ContinuousLinearMap.comp_aeval_eq_aeval_comp`), so `τ` and `K` commute with `A`, `B` and the
  almost complex structures.

The hypothesis that `A` is bijective on the complement of the fixed vectors concerns only the
complex-linear reference, which can be changed without changing the canonical orientation of `B`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`). For the normal operator
`∂bar + ν + μ conj` on a cover of a torus, the natural reference is `∂bar`, whose kernel and
cokernel consist of constants, which the deck transformation fixes.

## Main results

* `TauCeti.involutive_aeval_cyclicReflectionPoly`,
  `TauCeti.aeval_cyclicComplexStructurePoly_apply_apply`: `τ` is an involution, and `K` squares
  to `-1` on its `-1`-eigenspace.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_restrictEigenspace_one`:
  the general statement, for an involution and a complex structure on its `-1`-eigenspace.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one`: for a
  symmetry of odd order, the determinant sign of `B` is that of its restriction to the fixed
  vectors.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893 (the determinant signs of multiply covered tori).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (orientations of determinant lines through
  the complex-linear part).
-/

public section

noncomputable section

open Module Module.End Polynomial ContinuousLinearMap Set

namespace TauCeti

/-! ### The cyclic reflection and the complex structure of a symmetry of odd order -/

section Cyclic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : E →L[ℝ] E} {n : ℕ}

/-- The cyclic reflection `τ = 2 e - 1` (`TauCeti.cyclicReflectionPoly`) of `σ` with
`σ ^ n = 1` is an involution. -/
theorem involutive_aeval_cyclicReflectionPoly (hσ : σ ^ n = 1) :
    Function.Involutive (aeval σ (cyclicReflectionPoly n)) := fun x ↦ by
  rw [← mul_apply_eq_comp, aeval_cyclicReflectionPoly_mul_self hσ, one_apply_eq_self]

/-- On the vectors negated by the cyclic reflection of `σ`, with `σ ^ n = 1` for an odd `n`, the
complex structure polynomial `K = f(σ)` (`TauCeti.cyclicComplexStructurePoly`) squares to `-1`. -/
theorem aeval_cyclicComplexStructurePoly_apply_apply (hn : Odd n) (hσ : σ ^ n = 1) {x : E}
    (hx : aeval σ (cyclicReflectionPoly n) x = -x) :
    aeval σ (cyclicComplexStructurePoly n) (aeval σ (cyclicComplexStructurePoly n) x) = -x := by
  -- `τ x = -x` says `e(σ) x = 0`.
  have he : aeval σ (cyclicAveragePoly n) x = 0 := by
    rw [← coe_coe, toLinearMap_aeval] at hx ⊢
    exact aeval_cyclicReflectionPoly_apply_eq_neg_iff.1 hx
  rw [← mul_apply_eq_comp, ← sq, aeval_cyclicComplexStructurePoly_sq hn hσ, sub_apply, he,
    one_apply_eq_self, zero_sub]

end Cyclic


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F} {A B : E →L[ℝ] F}

/-- The almost complex structure on the `-1`-eigenspace of an involution `τ` induced by a
continuous linear map `K` commuting with `τ` and squaring to `-1` there. -/
private def negOneEigenspaceAlmostComplexStructure {τ K : E →L[ℝ] E} (hKτ : K.comp τ = τ.comp K)
    (hK : ∀ x, τ x = -x → K (K x) = -x) :
    AlmostComplexStructure (eigenspace (τ : End ℝ E) (-1)) where
  toLinearMap := (K.restrictEigenspace hKτ (-1) : eigenspace (τ : End ℝ E) (-1) →ₗ[ℝ] _)
  square_neg := by
    ext x
    have hx : τ x = -x := by simpa using mem_eigenspace_iff.1 x.property
    simpa using hK x hx

omit [CompleteSpace E] in
/-- The almost complex structure induced by `K` on the `-1`-eigenspace of `τ` acts as `K`. -/
private theorem coe_negOneEigenspaceAlmostComplexStructure_apply {τ K : E →L[ℝ] E}
    (hKτ : K.comp τ = τ.comp K) (hK : ∀ x, τ x = -x → K (K x) = -x)
    (x : eigenspace (τ : End ℝ E) (-1)) :
    (negOneEigenspaceAlmostComplexStructure hKτ hK x : E) = K x :=
  K.coe_restrictEigenspace_apply hKτ (-1) x

omit [CompleteSpace E] [CompleteSpace F] in
/-- A map intertwining `τE`, `τF` and `KE`, `KF` restricts to a complex-linear map between the
`-1`-eigenspaces, for the almost complex structures induced there by `KE` and `KF`. -/
private theorem isComplexLinearMap_restrictEigenspace_neg_one {τE KE : E →L[ℝ] E}
    {τF KF : F →L[ℝ] F} (hKτE : KE.comp τE = τE.comp KE) (hKτF : KF.comp τF = τF.comp KF)
    (hKE : ∀ x, τE x = -x → KE (KE x) = -x) (hKF : ∀ y, τF y = -y → KF (KF y) = -y)
    {C : E →L[ℝ] F} (hCτ : C.comp τE = τF.comp C) (hCK : C.comp KE = KF.comp C) :
    IsComplexLinearMap (negOneEigenspaceAlmostComplexStructure hKτE hKE)
      (negOneEigenspaceAlmostComplexStructure hKτF hKF)
      (C.restrictEigenspace hCτ (-1) : _ →ₗ[ℝ] _) :=
  (isComplexLinearMap_iff_apply _ _ _).2 fun x ↦ Subtype.ext <| by
    simpa only [coe_negOneEigenspaceAlmostComplexStructure_apply, coe_restrictEigenspace_apply,
      ContinuousLinearMap.coe_coe, comp_apply] using DFunLike.congr_fun hCK (x : E)

/-- **The determinant sign on the fixed part of an involution with a complex complement.** Let
`A` be a Fredholm operator intertwining the almost complex structures `J` and `J'`, and `B` an
operator with `B - A` compact, both intertwining the involutions `τE` and `τF`, which commute with
`J` and `J'`. Let `KE`, `KF` be continuous linear maps commuting with `τE`, `τF`, with
`A ∘ KE = KF ∘ A` and `B ∘ KE = KF ∘ B`, which square to `-1` on the `-1`-eigenspaces of `τE` and
`τF`. If the restrictions of `A` and `B` to the `-1`-eigenspaces are bijective, for instance if
`A` and `B` are bijective (`ContinuousLinearMap.restrictEigenspace_bijective`), the determinant
sign of the canonical orientation of `B` is that of its restriction to the `1`-eigenspaces, built
from the restriction of `A`. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_restrictEigenspace_one
    {τE KE : E →L[ℝ] E} {τF KF : F →L[ℝ] F} (hτE : Function.Involutive τE)
    (hτF : Function.Involutive τF) (hJE : ∀ x, τE (J x) = J (τE x))
    (hJF : ∀ y, τF (J' y) = J' (τF y)) (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F))
    (hAF : A.IsFredholm) (hK : IsCompactOperator ⇑(B - A)) (hAτ : A.comp τE = τF.comp A)
    (hBτ : B.comp τE = τF.comp B) (hKτE : KE.comp τE = τE.comp KE)
    (hKτF : KF.comp τF = τF.comp KF) (hKE : ∀ x, τE x = -x → KE (KE x) = -x)
    (hKF : ∀ y, τF y = -y → KF (KF y) = -y) (hAK : A.comp KE = KF.comp A)
    (hBK : B.comp KE = KF.comp B) (hAc : Function.Bijective (A.restrictEigenspace hAτ (-1)))
    (hBc : Function.Bijective (B.restrictEigenspace hBτ (-1))) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign =
      ((hA.restrictEigenspace hJE hJF hAτ 1).canonicalDetLineOrientation
        (hAF.restrictEigenspace_one hτE hτF hAτ)
        (hK.restrictEigenspace_sub hAτ hBτ 1)).detLineSign := by
  rw [hA.detLineSign_canonicalDetLineOrientation_eq_mul hτE hτF hJE hJF hAF hK hAτ hBτ]
  suffices h : ((hA.restrictEigenspace hJE hJF hAτ (-1)).canonicalDetLineOrientation
      (hAF.restrictEigenspace_neg_one hτE hτF hAτ)
      (hK.restrictEigenspace_sub hAτ hBτ (-1))).detLineSign = 1 by
    rw [h, mul_one]
  -- The restrictions `A₋`, `B₋` to the `-1`-eigenspaces are complex linear for the structures
  -- `K₁`, `K₂` induced by `KE`, `KF`.
  let K₁ := negOneEigenspaceAlmostComplexStructure hKτE hKE
  let K₂ := negOneEigenspaceAlmostComplexStructure hKτF hKF
  have hAm : IsComplexLinearMap K₁ K₂ (A.restrictEigenspace hAτ (-1) : _ →ₗ[ℝ] _) :=
    isComplexLinearMap_restrictEigenspace_neg_one hKτE hKτF hKE hKF hAτ hAK
  have hBm : IsComplexLinearMap K₁ K₂ (B.restrictEigenspace hBτ (-1) : _ →ₗ[ℝ] _) :=
    isComplexLinearMap_restrictEigenspace_neg_one hKτE hKτF hKE hKF hBτ hBK
  have hAFm := hAF.restrictEigenspace_neg_one hτE hτF hAτ
  have hKm := hK.restrictEigenspace_sub hAτ hBτ (-1)
  have hBFm : (B.restrictEigenspace hBτ (-1)).IsFredholm := by
    simpa using hAFm.add_of_isCompactOperator hKm
  have := hAFm.finite_ker
  have := hAFm.finite_coker
  -- The complex orientations of the bijective `A₋` for `J` and for `K` are both the orientation
  -- given by bijectivity, so the canonical orientations of `B₋` built from them agree.
  have hcan : (hA.restrictEigenspace hJE hJF hAτ (-1)).canonicalDetLineOrientation hAFm hKm =
      hAm.canonicalDetLineOrientation hAFm hKm := by
    rw [canonicalDetLineOrientation_def, canonicalDetLineOrientation_def,
      complexDetLineOrientation_of_bijective _ hAc, complexDetLineOrientation_of_bijective _ hAc]
  -- For `K`, the reference can be moved from `A₋` to `B₋`, along which the segment is constant
  -- and bijective.
  have hK₁ : Continuous K₁ := (KE.restrictEigenspace hKτE (-1)).continuous
  have hK₀ :
      IsCompactOperator ⇑(B.restrictEigenspace hBτ (-1) - B.restrictEigenspace hBτ (-1)) := by
    rw [sub_self]
    exact isCompactOperator_zero
  rw [hcan, canonicalDetLineOrientation_congr hK₁ hAm hAFm hKm hBm hBFm hK₀]
  exact hBm.detLineSign_canonicalDetLineOrientation_of_forall_bijective hBFm hK₀ fun t _ ↦ by
    rwa [sub_self, smul_zero, add_zero]

/-- **The determinant sign under a symmetry of odd order.** Let `σE`, `σF` be continuous linear
endomorphisms with `σ ^ n = 1` for an odd `n`, commuting with the almost complex structures `J` and
`J'`, let `A` be a Fredholm operator intertwining `J` and `J'`, and `B` an operator with `B - A`
compact, both intertwining `σE` and `σF`. Let `τ = 2 e(σ) - 1` be the cyclic reflection
(`TauCeti.cyclicReflectionPoly`), whose `1`-eigenvectors are the vectors fixed by `σ`
(`TauCeti.eigenspace_aeval_cyclicReflectionPoly_one`). If `A` and `B` are bijective on the
`-1`-eigenspaces of `τ`, the determinant sign of the canonical orientation of `B` is that of its
restriction to the `1`-eigenspaces of `τ`, built from the restriction of `A`. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one {n : ℕ}
    (hn : Odd n) {σE : E →L[ℝ] E} {σF : F →L[ℝ] F} (hσE : σE ^ n = 1) (hσF : σF ^ n = 1)
    (hJE : ∀ x, σE (J x) = J (σE x)) (hJF : ∀ y, σF (J' y) = J' (σF y))
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hAσ : A.comp σE = σF.comp A)
    (hBσ : B.comp σE = σF.comp B)
    (hAc : Function.Bijective
      (A.restrictEigenspace (comp_aeval_eq_aeval_comp hAσ (cyclicReflectionPoly n)) (-1)))
    (hBc : Function.Bijective
      (B.restrictEigenspace (comp_aeval_eq_aeval_comp hBσ (cyclicReflectionPoly n)) (-1))) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign =
      ((hA.restrictEigenspace
          (fun x ↦ ((Function.Semiconj.aeval (f := J.toLinearMap) (fun y ↦ (hJE y).symm)
            (cyclicReflectionPoly n)) x).symm)
          (fun y ↦ ((Function.Semiconj.aeval (f := J'.toLinearMap) (fun z ↦ (hJF z).symm)
            (cyclicReflectionPoly n)) y).symm)
          (comp_aeval_eq_aeval_comp hAσ (cyclicReflectionPoly n)) 1).canonicalDetLineOrientation
        (hAF.restrictEigenspace_one (involutive_aeval_cyclicReflectionPoly hσE)
          (involutive_aeval_cyclicReflectionPoly hσF)
          (comp_aeval_eq_aeval_comp hAσ (cyclicReflectionPoly n)))
        (hK.restrictEigenspace_sub (comp_aeval_eq_aeval_comp hAσ (cyclicReflectionPoly n))
          (comp_aeval_eq_aeval_comp hBσ (cyclicReflectionPoly n)) 1)).detLineSign := by
  -- Polynomials in `σ` commute with each other.
  exact hA.detLineSign_canonicalDetLineOrientation_eq_restrictEigenspace_one
    (involutive_aeval_cyclicReflectionPoly hσE)
    (involutive_aeval_cyclicReflectionPoly hσF) _ _ hAF hK _
    (comp_aeval_eq_aeval_comp hBσ (cyclicReflectionPoly n))
    ((Commute.all (cyclicComplexStructurePoly n) (cyclicReflectionPoly n)).map (aeval σE)).eq
    ((Commute.all (cyclicComplexStructurePoly n) (cyclicReflectionPoly n)).map (aeval σF)).eq
    (fun _ hx ↦ aeval_cyclicComplexStructurePoly_apply_apply hn hσE hx)
    (fun _ hy ↦ aeval_cyclicComplexStructurePoly_apply_apply hn hσF hy)
    (comp_aeval_eq_aeval_comp hAσ (cyclicComplexStructurePoly n))
    (comp_aeval_eq_aeval_comp hBσ (cyclicComplexStructurePoly n)) hAc hBc

end TauCeti
