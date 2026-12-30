/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.AlmostComplex
public import TauCeti.Analysis.PDE.SeibergWitten.ConjugationSign.Orientation

/-!
# The orientation from the split end and the canonical orientation

Let `T : M → N` be a real Fredholm operator, let `D : P → Q` be a complex-linear Fredholm operator,
and let `L : M × P → N × Q` be a Fredholm deformation of `T ⊕ D`
(`TauCeti.SeibergWitten.IsSplitDeformation`), such as the gauge-fixed linearization of the
Seiberg–Witten equations, for which `T` is the abelian deformation operator and `D` the Dirac
operator. The determinant line of `L` has two kinds of orientations.

* An element `x ≠ 0` of `det T` and the complex orientation of `det D` orient `det (T ⊕ D)`, and
  transport along the deformation orients `det L`
  (`TauCeti.SeibergWitten.splitDetLineOrientation`). This is the orientation of the Seiberg–Witten
  moduli spaces given by a homology orientation.
* If `T` is a compact perturbation of a complex-linear operator `T₁`, as on an almost complex
  four-manifold, and `L` is one of `T₁ ⊕ D`, then the complex orientation of `T₁ ⊕ D` orients `det
  L` (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). This is the orientation which is
  compared with the count of pseudo-holomorphic curves.

The operator `T₁` also orients `det T` canonically. This file proves that **the two orientations of
`det L` agree when `x` is in the canonical orientation of `det T`**
(`TauCeti.SeibergWitten.splitDetLineOrientation_eq_canonicalDetLineOrientation`). At the split end
`T ⊕ D` the comparison is the multiplicativity of canonical orientations; the sign
`(-1) ^ (dim coker T * dim coker D)` of that rule is `1`, since the cokernel of the complex-linear
operator `D` has even dimension. Along the deformation, both orientations are transported.

The canonical orientation is often known for an operator `B : E → F` which corresponds to `L`
through isomorphisms `E ≃ M × P` and `F ≃ N × Q`, such as those between the sections of a direct sum
of bundles and the pairs of sections. The comparison is therefore also stated for such an operator,
for orientations and for determinant signs.

## Main results

* `TauCeti.SeibergWitten.splitDetLineOrientation_eq_canonicalDetLineOrientation`: the comparison.
* `TauCeti.SeibergWitten.map_detLineCongr_canonicalDetLineOrientation_eq_splitDetLineOrientation`:
  the comparison through isomorphisms of the domains and codomains.
* `TauCeti.SeibergWitten.detLineSign_canonicalDetLineOrientation_eq_splitDetLineOrientation`: the
  determinant signs of the two orientations agree.

## References

* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2, for the orientation of determinant lines by
  complex-linear operators.
-/

public section

noncomputable section

open Set Module TensorProduct LinearMap

namespace TauCeti.SeibergWitten

variable {M N P Q : Type*}
  [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  {T T₁ : M →L[ℝ] N} {D : P →L[ℝ] Q} {L : M × P →L[ℝ] N × Q}
  {JM : AlmostComplexStructure M} {JN : AlmostComplexStructure N}
  {J : AlmostComplexStructure P} {JQ : AlmostComplexStructure Q}

/-- At the split end the orientation of `det (T ⊕ D)` given by a vector `x` of the canonical
orientation of `det T` and a complex positive element `z` of `det D` is the canonical orientation of
`T ⊕ D`. The Koszul sign of the direct sum is `1`, since the cokernel of `D` has even dimension. -/
private theorem map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap_right
    (hT₁ : IsComplexLinearMap JM JN (T₁ : M →ₗ[ℝ] N)) (hT₁F : T₁.IsFredholm)
    (hT : IsCompactOperator ⇑(T - T₁)) (hD : IsComplexLinearMap J JQ (D : P →ₗ[ℝ] Q))
    (hDF : D.IsFredholm) (hTD : IsCompactOperator ⇑(T.prodMap D - T₁.prodMap D))
    [FiniteDimensional ℝ (LinearMap.ker (T : M →ₗ[ℝ] N))]
    [FiniteDimensional ℝ (N ⧸ LinearMap.range (T : M →ₗ[ℝ] N))]
    [FiniteDimensional ℝ (LinearMap.ker (D : P →ₗ[ℝ] Q))]
    [FiniteDimensional ℝ (Q ⧸ LinearMap.range (D : P →ₗ[ℝ] Q))]
    {x : T.detLine} (hx : x ≠ 0)
    (hox : rayOfNeZero ℝ x hx = hT₁.canonicalDetLineOrientation hT₁F hT)
    {z : (D : P →ₗ[ℝ] Q).detLine} (hz : hD.IsComplexPositiveDetLine z) (hz₀ : z ≠ 0) :
    Module.Ray.map (detLineCongrOfEq (ContinuousLinearMap.coe_prodMap T D))
        ((hT₁.prodMap hD).canonicalDetLineOrientation (hT₁F.prodMap hDF) hTD) =
      rayOfNeZero ℝ ((detLineProdMapEquiv (T : M →ₗ[ℝ] N) (D : P →ₗ[ℝ] Q)).symm (x ⊗ₜ z))
        (detLineProdMapEquiv_symm_tmul_ne_zero _ _ hx hz₀) := by
  have hDD : IsCompactOperator ⇑(D - D) := by
    rw [sub_self]
    exact isCompactOperator_zero
  have h := hT₁.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap hT₁F hT hD hDF hDD hx hz₀
    hox (by rw [hD.canonicalDetLineOrientation_self hDF, hD.complexDetLineOrientation_eq hz hz₀])
  simpa only [(hD.even_finrank_quotient_range.mul_left _).neg_one_pow, one_smul] using h

/-- **The orientation from the split end is the canonical orientation.** Let `L` be a Fredholm
deformation of `T ⊕ D` with `D` complex linear, let `T` be a compact perturbation of a
complex-linear Fredholm operator `T₁`, and let `L` be a compact perturbation of `T₁ ⊕ D`. If `x ≠ 0`
lies in the canonical orientation of `det T`, then the orientation of `det L` given by `x` and by
the complex orientation of `det D` is the canonical orientation of `det L`, given by the complex
orientation of `T₁ ⊕ D`. -/
theorem splitDetLineOrientation_eq_canonicalDetLineOrientation
    (H : IsSplitDeformation T D J JQ L) (hJM : Continuous JM) (hJ : Continuous J)
    (hT₁ : IsComplexLinearMap JM JN (T₁ : M →ₗ[ℝ] N)) (hT₁F : T₁.IsFredholm)
    (hT : IsCompactOperator ⇑(T - T₁)) (hL : IsCompactOperator ⇑(L - T₁.prodMap D))
    {x : T.detLine} (hx : x ≠ 0)
    (hox : rayOfNeZero ℝ x hx = hT₁.canonicalDetLineOrientation hT₁F hT) :
    splitDetLineOrientation H hx =
      (hT₁.prodMap H.isComplexLinearMap).canonicalDetLineOrientation
        (hT₁F.prodMap H.isFredholm_right) hL := by
  obtain ⟨_, _⟩ := And.intro H.isFredholm_left.finite_ker H.isFredholm_left.finite_coker
  obtain ⟨_, _⟩ := And.intro H.isFredholm_right.finite_ker H.isFredholm_right.finite_coker
  obtain ⟨z, hz, hz₀⟩ := H.isComplexLinearMap.exists_isComplexPositiveDetLine
  have hAF := hT₁F.prodMap H.isFredholm_right
  have hTD : IsCompactOperator ⇑(T.prodMap D - T₁.prodMap D) :=
    hT.prodMap_sub_prodMap (by rw [sub_self]; exact isCompactOperator_zero)
  -- Every operator of the segment from `T ⊕ D` to `L` is a compact perturbation of `T₁ ⊕ D`.
  have hK (c : ℝ) :
      IsCompactOperator ⇑(T.prodMap D + c • (L - T.prodMap D) - T₁.prodMap D) := by
    have h : T.prodMap D + c • (L - T.prodMap D) - T₁.prodMap D =
        (T.prodMap D - T₁.prodMap D) +
          c • ((L - T₁.prodMap D) - (T.prodMap D - T₁.prodMap D)) := by
      module
    rw [h]
    exact hTD.add ((hL.sub hTD).smul c)
  have key := IsComplexLinearMap.detLineOrientationTransport_canonicalDetLineOrientation
    (J := JM.prod J) (J' := JN.prod JQ) (A := fun _ ↦ T₁.prodMap D)
    (B := fun c : ℝ ↦ T.prodMap D + c • (L - T.prodMap D)) (a := 0) (b := 1)
    ((hJM.comp continuous_fst).prodMk (hJ.comp continuous_snd))
    continuousOn_const (Continuous.continuousOn (by fun_prop))
    (fun _ _ ↦ hT₁.prodMap H.isComplexLinearMap) (fun _ _ ↦ hAF) (fun c _ ↦ hK c)
  rw [splitDetLineOrientation_eq H hx hz hz₀,
    ← map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap_right hT₁ hT₁F hT
      H.isComplexLinearMap H.isFredholm_right hTD hx hox hz hz₀,
    map_detLineCongrOfEq_map_detLineCongrOfEq,
    (hT₁.prodMap H.isComplexLinearMap).map_detLineCongrOfEq_canonicalDetLineOrientation hAF hTD
      (hK 0) (by rw [zero_smul, add_zero]), key,
    (hT₁.prodMap H.isComplexLinearMap).map_detLineCongrOfEq_canonicalDetLineOrientation hAF (hK 1)
      hL (by rw [one_smul, add_sub_cancel])]

/-- **The canonical orientation of a conjugate operator is the orientation from the split end.** Let
`L` be a Fredholm deformation of `T ⊕ D` with `D` complex linear, let `T` be a compact perturbation
of a complex-linear Fredholm operator `T₁`, and let `x ≠ 0` lie in the canonical orientation of
`det T`. Let `B : E → F` be a compact perturbation of a complex-linear Fredholm operator `A`, and
let complex-linear isomorphisms `e₁ : E ≃ M × P` and `e₂ : F ≃ N × Q` conjugate `A` to `T₁ ⊕ D` and
`B` to `L`. Then they carry the canonical orientation of `det B` to the orientation of `det L` given
by `x` and by the complex orientation of `det D`. -/
theorem map_detLineCongr_canonicalDetLineOrientation_eq_splitDetLineOrientation
    (H : IsSplitDeformation T D J JQ L) (hJM : Continuous JM) (hJ : Continuous J)
    (hT₁ : IsComplexLinearMap JM JN (T₁ : M →ₗ[ℝ] N)) (hT₁F : T₁.IsFredholm)
    (hT : IsCompactOperator ⇑(T - T₁)) {x : T.detLine} (hx : x ≠ 0)
    (hox : rayOfNeZero ℝ x hx = hT₁.canonicalDetLineOrientation hT₁F hT)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {JE : AlmostComplexStructure E} {JF : AlmostComplexStructure F} {A B : E →L[ℝ] F}
    (hA : IsComplexLinearMap JE JF (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hB : IsCompactOperator ⇑(B - A)) (e₁ : E ≃L[ℝ] M × P) (e₂ : F ≃L[ℝ] N × Q)
    (he₁ : ∀ v, e₁ (JE v) = JM.prod J (e₁ v)) (he₂ : ∀ w, e₂ (JF w) = JN.prod JQ (e₂ w))
    (hAe : T₁.prodMap D ∘L (e₁ : E →L[ℝ] M × P) = (e₂ : F →L[ℝ] N × Q) ∘L A)
    (hBe : L ∘L (e₁ : E →L[ℝ] M × P) = (e₂ : F →L[ℝ] N × Q) ∘L B) :
    Module.Ray.map (B.detLineCongr e₁ e₂ hBe) (hA.canonicalDetLineOrientation hAF hB) =
      splitDetLineOrientation H hx := by
  -- `L - T₁ ⊕ D` is conjugate to `B - A`.
  have hL : IsCompactOperator ⇑(L - T₁.prodMap D) := by
    have h : L - T₁.prodMap D = (e₂ : F →L[ℝ] N × Q) ∘L (B - A) ∘L (e₁.symm : M × P →L[ℝ] E) := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      obtain ⟨v, rfl⟩ := e₁.surjective p
      have h₁ := DFunLike.congr_fun hAe v
      have h₂ := DFunLike.congr_fun hBe v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h₁ h₂
      simp [h₁, h₂]
    rw [h]
    exact (hB.comp_clm _).clm_comp _
  rw [splitDetLineOrientation_eq_canonicalDetLineOrientation H hJM hJ hT₁ hT₁F hT hL hx hox,
    ContinuousLinearMap.detLineCongr_def]
  exact hA.map_detLineCongr_canonicalDetLineOrientation hAF hB
    (hT₁.prodMap H.isComplexLinearMap) (hT₁F.prodMap H.isFredholm_right) hL e₁ e₂ he₁ he₂ hAe hBe

/-- **The determinant signs of the canonical orientation and of the orientation from the split end
agree**, in the situation of
`TauCeti.SeibergWitten.map_detLineCongr_canonicalDetLineOrientation_eq_splitDetLineOrientation`. -/
theorem detLineSign_canonicalDetLineOrientation_eq_splitDetLineOrientation
    (H : IsSplitDeformation T D J JQ L) (hJM : Continuous JM) (hJ : Continuous J)
    (hT₁ : IsComplexLinearMap JM JN (T₁ : M →ₗ[ℝ] N)) (hT₁F : T₁.IsFredholm)
    (hT : IsCompactOperator ⇑(T - T₁)) {x : T.detLine} (hx : x ≠ 0)
    (hox : rayOfNeZero ℝ x hx = hT₁.canonicalDetLineOrientation hT₁F hT)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {JE : AlmostComplexStructure E} {JF : AlmostComplexStructure F} {A B : E →L[ℝ] F}
    (hA : IsComplexLinearMap JE JF (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hB : IsCompactOperator ⇑(B - A)) (e₁ : E ≃L[ℝ] M × P) (e₂ : F ≃L[ℝ] N × Q)
    (he₁ : ∀ v, e₁ (JE v) = JM.prod J (e₁ v)) (he₂ : ∀ w, e₂ (JF w) = JN.prod JQ (e₂ w))
    (hAe : T₁.prodMap D ∘L (e₁ : E →L[ℝ] M × P) = (e₂ : F →L[ℝ] N × Q) ∘L A)
    (hBe : L ∘L (e₁ : E →L[ℝ] M × P) = (e₂ : F →L[ℝ] N × Q) ∘L B) :
    (hA.canonicalDetLineOrientation hAF hB).detLineSign =
      (splitDetLineOrientation H hx).detLineSign := by
  rw [← map_detLineCongr_canonicalDetLineOrientation_eq_splitDetLineOrientation H hJM hJ hT₁ hT₁F hT
    hx hox hA hAF hB e₁ e₂ he₁ he₂ hAe hBe, ContinuousLinearMap.detLineCongr_def,
    Module.Ray.detLineSign_map_detLineCongr]

end TauCeti.SeibergWitten
