/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity

/-!
# The canonical orientation of an operator on regular elements

Let `T : E → F` be a Fredholm operator and `T' : E' → F'` the same operator on more regular
elements, related by a *regularity square* `T (i x) = j (T' x)`: `i` and `j` are injective, `j`
has dense range, and `T x = j y` only when `x = i x'` for some `x'`. The model is an elliptic
operator acting on smooth sections, `T'`, and its realization between Sobolev spaces, `T`. The
square identifies the determinant lines of `T'` and `T`
(`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`), although `E'` and `F'` carry no
topology.

This file composes such identifications and uses them to orient the determinant line of `T'`.

* **Composition.** If the square of `T'` and `T` factors through an intermediate level `T₂`, as
  smooth sections factor through a Sobolev space of higher regularity, then its identification
  is the composite of the identifications of the two squares
  (`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_comp`).
* **The canonical orientation of `T'`.** Let `B` be a compact perturbation of a Fredholm operator
  `A` intertwining almost complex structures, and `B (i x) = j (T' x)` a regularity square. The
  canonical orientation of `B` (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`), the
  complex orientation of `A` transported along the segment from `A` to `B`, is read on the
  determinant line of `T'` through the square
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`). It is the unique
  orientation of `det T'` that the identification carries to the canonical orientation of `B`
  (`TauCeti.IsComplexLinearMap.`
  `map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity`,
  `TauCeti.IsComplexLinearMap.eq_canonicalDetLineOrientationOfRegularity_iff`).
* **Independence of the level.** If the squares at two levels are related by a regularity square
  between the levels which intertwines the almost complex structures, as for the inclusion of a
  Sobolev space of higher regularity into one of lower regularity, the two readings of the
  canonical orientation on `det T'` agree
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity_eq_of_comp`). This rests
  on the independence of the canonical orientation itself from the level
  (`TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientation`).

For an elliptic operator on a closed manifold this orients the determinant line
`det (ker T') ⊗ (det (coker T'))^*` of the operator on smooth sections, which involves no Sobolev
space: Taubes's canonical orientation of the deformation operator of the Seiberg–Witten equations
on a symplectic four-manifold is read this way.

## Main definitions

* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`: the canonical orientation
  of `B`, read on the determinant line of `T'`.

## Main results

* `ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_comp`: identifications of regularity
  squares compose.
* `ContinuousLinearMap.IsFredholm.of_isCompactOperator_sub`: a compact perturbation of a Fredholm
  operator is Fredholm.
* `TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity`:
  the identification carries it to the canonical orientation of `B`.
* `TauCeti.IsComplexLinearMap.eq_canonicalDetLineOrientationOfRegularity_iff`: and it is the only
  orientation of `det T'` that does.
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity_eq_of_comp`: it does not
  depend on the regularity level.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles) and Theorem C.1.10
  (regularity of kernel and cokernel).
* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the canonical orientation through the complex-linear part.
-/

public section

noncomputable section

open Set Module

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E E₂ E' F F₂ F' : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [IsTopologicalAddGroup F₂]
  [ContinuousSMul 𝕜 F₂] [AddCommGroup E'] [Module 𝕜 E'] [AddCommGroup F'] [Module 𝕜 F']
  {T : E →L[𝕜] F} {T₂ : E₂ →L[𝕜] F₂} {T' : E' →ₗ[𝕜] F'}
  {i₂ : E' →ₗ[𝕜] E₂} {j₂ : F' →ₗ[𝕜] F₂} {i₂₁ : E₂ →ₗ[𝕜] E} {j₂₁ : F₂ →ₗ[𝕜] F}

/-- **Identifications of regularity squares compose.** Let `T₂ (i₂ x) = j₂ (T' x)` and
`T (i₂₁ x) = j₂₁ (T₂ x)` be regularity squares, so that `T'`, `T₂` and `T` are the same operator at
three levels of regularity, and let the composite square `T (i₂₁ (i₂ x)) = j₂₁ (j₂ (T' x))` be a
regularity square too. Then the identification of the determinant lines of `T'` and `T` by the
composite square is the composite of the identifications by the two squares. -/
theorem IsFredholm.detLineEquivOfRegularity_comp (hT : IsFredholm T) (hT₂ : IsFredholm T₂)
    (hcomm₂ : ∀ x, T₂ (i₂ x) = j₂ (T' x)) (hi₂ : Function.Injective i₂)
    (hj₂ : Function.Injective j₂) (hjd₂ : DenseRange j₂)
    (hreg₂ : ∀ x y, T₂ x = j₂ y → ∃ x', i₂ x' = x)
    (hcomm₂₁ : ∀ x, T (i₂₁ x) = j₂₁ (T₂ x)) (hi₂₁ : Function.Injective i₂₁)
    (hj₂₁ : Function.Injective j₂₁) (hjd₂₁ : DenseRange j₂₁)
    (hreg₂₁ : ∀ x y, T x = j₂₁ y → ∃ x', i₂₁ x' = x)
    (hcomm : ∀ x, T ((i₂₁ ∘ₗ i₂) x) = (j₂₁ ∘ₗ j₂) (T' x))
    (hi : Function.Injective (i₂₁ ∘ₗ i₂)) (hj : Function.Injective (j₂₁ ∘ₗ j₂))
    (hjd : DenseRange (j₂₁ ∘ₗ j₂)) (hreg : ∀ x y, T x = (j₂₁ ∘ₗ j₂) y → ∃ x', (i₂₁ ∘ₗ i₂) x' = x) :
    hT.detLineEquivOfRegularity hcomm hi hj hjd hreg =
      (hT₂.detLineEquivOfRegularity hcomm₂ hi₂ hj₂ hjd₂ hreg₂).trans
        (hT.detLineEquivOfRegularity (T' := (T₂ : E₂ →ₗ[𝕜] F₂)) hcomm₂₁ hi₂₁ hj₂₁ hjd₂₁
          hreg₂₁) := by
  simp only [IsFredholm.detLineEquivOfRegularity_def, ← LinearMap.detLineCongrKerCoker_trans]
  congr 1
  · -- On kernels both identifications are given by `i₂₁ ∘ i₂`.
    ext x
    simp only [LinearMap.coe_kerEquivOfRegularity_apply, LinearEquiv.trans_apply,
      LinearMap.coe_comp, Function.comp_apply]
  · -- On cokernels both identifications are given by `j₂₁ ∘ j₂`.
    refine LinearEquiv.toLinearMap_injective (Submodule.linearMap_qext _ (LinearMap.ext fun y ↦ ?_))
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      Submodule.mkQ_apply, LinearMap.cokerEquivOfRegularity_mk, LinearEquiv.trans_apply]

end ContinuousLinearMap

namespace TauCeti

variable {E F E₂ F₂ E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [AddCommGroup E'] [Module ℝ E'] [AddCommGroup F'] [Module ℝ F']
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F}
  {J₂ : AlmostComplexStructure E₂} {J₂' : AlmostComplexStructure F₂}
  {A B : E →L[ℝ] F} {A₂ B₂ : E₂ →L[ℝ] F₂} {T' : E' →ₗ[ℝ] F'} {i : E' →ₗ[ℝ] E} {j : F' →ₗ[ℝ] F}

namespace IsComplexLinearMap

/-- A compact perturbation `B` of a Fredholm operator `A` is Fredholm. -/
theorem _root_.ContinuousLinearMap.IsFredholm.of_isCompactOperator_sub (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) : B.IsFredholm := by
  simpa using hAF.add_of_isCompactOperator hK

/-- **The canonical orientation of an operator on regular elements.** Let `B` differ by a
compact operator from a Fredholm operator `A` intertwining almost complex structures `J` and
`J'`, and let `B (i x) = j (T' x)` be a regularity square: `i` and `j` injective, `j` of dense
range, and `B x = j y` only when `x` is in the range of `i`. The canonical orientation of `B`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`) read on the determinant line of `T'`
through the identification of the square
(`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`). For an elliptic operator `T'` on
smooth sections and its Sobolev realization `B`, this orients
`det (ker T') ⊗ (det (coker T'))^*`, which involves no Sobolev space. -/
def canonicalDetLineOrientationOfRegularity (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F))
    (hAF : A.IsFredholm) (hK : IsCompactOperator ⇑(B - A)) (hcomm : ∀ x, B (i x) = j (T' x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, B x = j y → ∃ x', i x' = x) : Module.Ray ℝ T'.detLine :=
  Module.Ray.map ((hAF.of_isCompactOperator_sub hK).detLineEquivOfRegularity hcomm hi
    hj hjd hreg).symm (hA.canonicalDetLineOrientation hAF hK)

/-- **The identification of the square carries the canonical orientation of `T'` to that of
`B`.** -/
theorem map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hBF : B.IsFredholm) (hcomm : ∀ x, B (i x) = j (T' x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, B x = j y → ∃ x', i x' = x) :
    Module.Ray.map (hBF.detLineEquivOfRegularity hcomm hi hj hjd hreg)
        (hA.canonicalDetLineOrientationOfRegularity hAF hK hcomm hi hj hjd hreg) =
      hA.canonicalDetLineOrientation hAF hK := by
  rw [canonicalDetLineOrientationOfRegularity, ← Module.Ray.map_trans, LinearEquiv.symm_trans_self,
    Module.Ray.map_refl, Equiv.refl_apply]

/-- **Characterization of the canonical orientation of `T'`.** An orientation of the determinant
line of `T'` is the canonical orientation read through the regularity square exactly when the
identification of the square carries it to the canonical orientation of `B`. -/
theorem eq_canonicalDetLineOrientationOfRegularity_iff
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hBF : B.IsFredholm) (hcomm : ∀ x, B (i x) = j (T' x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, B x = j y → ∃ x', i x' = x) (o : Module.Ray ℝ T'.detLine) :
    o = hA.canonicalDetLineOrientationOfRegularity hAF hK hcomm hi hj hjd hreg ↔
      Module.Ray.map (hBF.detLineEquivOfRegularity hcomm hi hj hjd hreg) o =
        hA.canonicalDetLineOrientation hAF hK := by
  rw [← hA.map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity hAF hK hBF hcomm
    hi hj hjd hreg]
  exact (Module.Ray.map _).injective.eq_iff.symm

/-- **The canonical orientation of `T'` does not depend on the regularity level.** Let `A`, `B` and
`A₂`, `B₂` be the data of the canonical orientation at two levels of regularity, related by a
regularity square `A (i₂₁ u) = j₂₁ (A₂ u)`, `B (i₂₁ u) = j₂₁ (B₂ u)` whose maps intertwine the
almost complex structures and which has the regularity property along the whole segment from `A`
to `B`, as for the inclusions of Sobolev spaces of higher into lower regularity. Let `T'` be the
operator on regular elements, with a regularity square `B₂ (i₂ x) = j₂ (T' x)` into the higher
level, and `i = i₂₁ ∘ i₂`, `j = j₂₁ ∘ j₂` the composite square into the lower level. Then reading
the canonical orientations of `B` and of `B₂` on the determinant line of `T'` gives the same
orientation. -/
theorem canonicalDetLineOrientationOfRegularity_eq_of_comp
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA₂ : IsComplexLinearMap J₂ J₂' (A₂ : E₂ →ₗ[ℝ] F₂))
    (hA₂F : A₂.IsFredholm) (hK₂ : IsCompactOperator ⇑(B₂ - A₂))
    {i₂₁ : E₂ →L[ℝ] E} {j₂₁ : F₂ →ₗ[ℝ] F} (hcommA : ∀ u, A (i₂₁ u) = j₂₁ (A₂ u))
    (hcommB : ∀ u, B (i₂₁ u) = j₂₁ (B₂ u)) (hi₂₁ : Function.Injective i₂₁)
    (hj₂₁ : Function.Injective j₂₁) (hjd₂₁ : DenseRange j₂₁)
    (hreg₂₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u y, (A + t • (B - A)) u = j₂₁ y → ∃ u', i₂₁ u' = u)
    (hiJ : ∀ u, i₂₁ (J₂ u) = J (i₂₁ u)) (hjJ : ∀ y, j₂₁ (J₂' y) = J' (j₂₁ y))
    {i₂ : E' →ₗ[ℝ] E₂} {j₂ : F' →ₗ[ℝ] F₂} (hcomm₂ : ∀ x, B₂ (i₂ x) = j₂ (T' x))
    (hi₂ : Function.Injective i₂) (hj₂ : Function.Injective j₂) (hjd₂ : DenseRange j₂)
    (hreg₂ : ∀ x y, B₂ x = j₂ y → ∃ x', i₂ x' = x)
    (hi : i = (i₂₁ : E₂ →ₗ[ℝ] E) ∘ₗ i₂) (hj : j = j₂₁ ∘ₗ j₂)
    (hcomm : ∀ x, B (i x) = j (T' x)) (hiinj : Function.Injective i)
    (hjinj : Function.Injective j) (hjd : DenseRange j) (hreg : ∀ x y, B x = j y → ∃ x', i x' = x) :
    hA.canonicalDetLineOrientationOfRegularity hAF hK hcomm hiinj hjinj hjd hreg =
      hA₂.canonicalDetLineOrientationOfRegularity hA₂F hK₂ hcomm₂ hi₂ hj₂ hjd₂ hreg₂ := by
  subst hi hj
  have hBF := hAF.of_isCompactOperator_sub hK
  have hB₂F := hA₂F.of_isCompactOperator_sub hK₂
  have hreg₁ (u : E) (y : F₂) (h : B u = j₂₁ y) : ∃ u', i₂₁ u' = u :=
    hreg₂₁ 1 (right_mem_Icc.2 zero_le_one) u y (by rwa [one_smul, add_sub_cancel])
  -- The identification at the lower level is the composite of those of the two squares, and the
  -- square between the levels carries the canonical orientation of `B₂` to that of `B`.
  symm
  rw [hA.eq_canonicalDetLineOrientationOfRegularity_iff hAF hK hBF,
    hBF.detLineEquivOfRegularity_comp hB₂F hcomm₂ hi₂ hj₂ hjd₂ hreg₂ hcommB hi₂₁ hj₂₁ hjd₂₁ hreg₁,
    Module.Ray.map_trans,
    hA₂.map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity hA₂F hK₂ hB₂F]
  exact hA.map_detLineEquivOfRegularity_canonicalDetLineOrientation hAF hK hA₂ hA₂F hK₂ hBF hcommA
    hcommB hi₂₁ hj₂₁ hjd₂₁ hreg₂₁ hiJ hjJ

end IsComplexLinearMap

end TauCeti
