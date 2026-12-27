/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence
import TauCeti.Topology.VectorBundle.FiniteDimensional

/-!
# The incidence sign of a configuration, and its permutation law

Let `D j` be a finite family of smooth real Cauchy–Riemann operators on complex vector bundles
`V j` over closed Riemann surfaces `M j`, and let `x i`, for `i` in a finite set `P`, be points of
the disjoint union `Σ j, M j`. A section over the disjoint union is a family of sections over the
`M j`, so the operator over the disjoint union is the direct sum of the `D j`, and evaluation at
the point `x i = (j, z)` reads the `j`-th section at `z`. The **configuration incidence sign**
(`TauCeti.IsRealCauchyRiemannOperator.configurationIncidenceSign`) is the complex sign
(`Module.Ray.complexAugmentationSign`) of the canonical orientation of the direct sum of the
realizations `W^{1,p} → Lᵖ` relative to the evaluation at all the points, in the order in which
they are given. The points are not divided among the components in advance: which component meets
which point is part of the data `x`.

This is the sign with which a disconnected curve through fixed points is counted. For the count to
make sense the sign must not depend on an order of the components or of the points, and it must be
the product of the signs of the components. In general, permuting the summands of a direct sum of
Fredholm operators, or the conditions imposed on their kernels, changes orientations of
determinant lines by Koszul signs. Here every condition takes values in a complex vector space,
which has even real dimension, and no sign appears:

* **Product law**
  (`TauCeti.IsRealCauchyRiemannOperator.configurationIncidenceSign_eq_prod`): for every way `σ` of
  distributing the points among the components, however it interleaves them, the sign is the product
  over `j` of the incidence signs of `D j` at the points on `M j`.
* **Permuting the points**
  (`TauCeti.IsRealCauchyRiemannOperator.configurationIncidenceSign_comp_equiv`) does not change the
  sign, even if points on different components are exchanged.
* **Permuting the components**
  (`TauCeti.IsRealCauchyRiemannOperator.configurationIncidenceSign_sigmaCongrLeft`) does not change
  the sign.

Like the sign of a single operator, the sign depends neither on the exponent `p` nor on the bundle
atlases of the realizations
(`TauCeti.IsRealCauchyRiemannOperator.configurationIncidenceSign_eq_of_atlas_of_exponent`).

The product law reduces to the case in which the points are grouped by components, proved in
`TauCeti.IsRealCauchyRiemannOperator.complexAugmentationSign_canonicalDetLineOrientation_piMap`:
regrouping the fibres `V j z` at the points is a complex linear isomorphism, and those preserve
complex orientations.

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.configurationIncidenceSign`: the incidence sign of a finite
  family of operators at finitely many points of the disjoint union of the surfaces.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (signs of disconnected curves through points).
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.4 (evaluation maps) and Appendix A.2 (determinant
  lines).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Function
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

variable {κ : Type*} {M : κ → Type*} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace ℂ (M j)]
  [∀ j, IsManifold 𝓘(ℂ) ∞ (M j)] [∀ j, T2Space (M j)] {F : κ → Type*}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, NormedSpace ℂ (F j)]
  [∀ j, IsScalarTower ℝ ℂ (F j)] [∀ j, FiniteDimensional ℝ (F j)] {V : ∀ j, M j → Type*}
  [∀ j, TopologicalSpace (TotalSpace (F j) (V j))] [∀ j x, AddCommGroup (V j x)]
  [∀ j x, Module ℝ (V j x)] [∀ j x, Module ℂ (V j x)] [∀ j x, IsScalarTower ℝ ℂ (V j x)]
  [∀ j x, TopologicalSpace (V j x)] [∀ j x, IsTopologicalAddGroup (V j x)]
  [∀ j x, ContinuousSMul ℝ (V j x)] [∀ j x, ContinuousSMul ℂ (V j x)]
  [∀ j, FiberBundle (F j) (V j)] [∀ j, VectorBundle ℂ (F j) (V j)]

local instance instVectorBundleRealConfiguration (j : κ) : VectorBundle ℝ (F j) (V j) :=
  VectorBundle.restrictScalars ℝ ℂ (F j) (V j)

variable [∀ j, ContMDiffVectorBundle ∞ (F j) (V j) 𝓘(ℝ, ℂ)]
  (A : ∀ j, FiniteBundleAtlas ℂ (M j) (F j) (V j))
  {D : ∀ j, (Π x : M j, V j x) → Π x : M j, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V j x}
  (hD : ∀ j, IsRealCauchyRiemannOperator (F j) (ofComplexManifold ℂ (M j)) (D j))
  (hDs : ∀ j, ContMDiffCovariantDerivativeOn (F j) ∞ (D j) univ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The additive group of `Lᵖ(M j, Λ^{0,1} ⊗ V j)`, declared for each `j` so that the direct sums
below find the whole family directly: searched for through `Submodule.addCommGroup` under the
binder `j`, it exceeds the default instance budget. -/
local instance instAddCommGroupZeroOneSobolevSectionsConfiguration (j : κ) :
    AddCommGroup (zeroOneSobolevSections (A j) volume p 0) :=
  inferInstance

variable (F) in
omit [∀ j, ChartedSpace ℂ (M j)] [∀ j, IsManifold 𝓘(ℂ) ∞ (M j)] [∀ j, T2Space (M j)]
  [∀ j x, IsTopologicalAddGroup (V j x)] [∀ j x, ContinuousSMul ℝ (V j x)]
  [∀ j x, ContinuousSMul ℂ (V j x)] [∀ j, ContMDiffVectorBundle ∞ (F j) (V j) 𝓘(ℝ, ℂ)] in
include F in
/-- The sum of the fibres at finitely many points of the surfaces is finite dimensional. -/
private theorem finiteDimensional_pi_fiber {P : Type*} [Finite P] (x : P → Σ j, M j) :
    FiniteDimensional ℝ (Π i, V (x i).1 (x i).2) :=
  have (i : P) : FiniteDimensional ℝ (V (x i).1 (x i).2) :=
    VectorBundle.finiteDimensional ℝ (F (x i).1) (V (x i).1) (x i).2
  inferInstance

variable [Fintype κ]

/-- The **incidence sign of a configuration**: for a finite family of smooth real Cauchy–Riemann
operators `D j` on complex vector bundles `V j → M j` and finitely many points `x i` of the
disjoint union of the surfaces, the complex sign of the canonical orientation of the direct sum of
the realizations `W^{1,p}(M j, V j) → Lᵖ` relative to the evaluation at all the points `x i`. It is
`0` when the direct sum augmented by the evaluation is not bijective
(`TauCeti.IsRealCauchyRiemannOperator.configurationIncidenceSign_eq_zero_iff`). -/
def configurationIncidenceSign (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : ∀ j, SobolevSection.HasContinuousRepresentatives (A j) volume p 1)
    {P : Type*} [Finite P] (x : P → Σ j, M j) : SignType :=
  have := finiteDimensional_pi_fiber F (V := V) x
  Module.Ray.complexAugmentationSign
    (IsComplexLinearMap.canonicalDetLineOrientation
      (AlmostComplexStructure.isComplexLinearMap_piMap fun j ↦
        (hD j).isComplexLinearMap_complexLinearPartSobolevL (A j) (hDs j) p)
      (A := ContinuousLinearMap.piMap fun j ↦ (hD j).complexLinearPartSobolevL (A j) (hDs j) p)
      (B := ContinuousLinearMap.piMap fun j ↦ (hD j).sobolevL (A j) (hDs j) volume p)
      (ContinuousLinearMap.IsFredholm.piMap fun j ↦
        (hD j).isFredholm_complexLinearPartSobolevL (A j) (hDs j) hp hp_top)
      (IsCompactOperator.piMap_sub_piMap fun j ↦
        (hD j).isCompactOperator_sobolevL_sub_complexLinearPartSobolevL (A j) (hDs j) hp_top))
    (LinearMap.pi fun i ↦
      (SobolevSection.evalL (hc (x i).1) (x i).2 :
        SobolevSection (A (x i).1) volume p 1 →ₗ[ℝ] V (x i).1 (x i).2) ∘ₗ
          LinearMap.proj (x i).1)

/-- The incidence sign of a configuration, unfolded. -/
theorem configurationIncidenceSign_def (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : ∀ j, SobolevSection.HasContinuousRepresentatives (A j) volume p 1)
    {P : Type*} [Finite P] (x : P → Σ j, M j) [FiniteDimensional ℝ (Π i, V (x i).1 (x i).2)] :
    configurationIncidenceSign A hD hDs hp hp_top hc x =
      Module.Ray.complexAugmentationSign
        (IsComplexLinearMap.canonicalDetLineOrientation
          (AlmostComplexStructure.isComplexLinearMap_piMap fun j ↦
            (hD j).isComplexLinearMap_complexLinearPartSobolevL (A j) (hDs j) p)
          (A := ContinuousLinearMap.piMap fun j ↦ (hD j).complexLinearPartSobolevL (A j) (hDs j) p)
          (B := ContinuousLinearMap.piMap fun j ↦ (hD j).sobolevL (A j) (hDs j) volume p)
          (ContinuousLinearMap.IsFredholm.piMap fun j ↦
            (hD j).isFredholm_complexLinearPartSobolevL (A j) (hDs j) hp hp_top)
          (IsCompactOperator.piMap_sub_piMap fun j ↦
            (hD j).isCompactOperator_sobolevL_sub_complexLinearPartSobolevL (A j) (hDs j) hp_top))
        (LinearMap.pi fun i ↦
          (SobolevSection.evalL (hc (x i).1) (x i).2 :
            SobolevSection (A (x i).1) volume p 1 →ₗ[ℝ] V (x i).1 (x i).2) ∘ₗ
              LinearMap.proj (x i).1) :=
  (rfl)

/-- **The product law for configurations.** Let `σ` distribute the points `x i` among the
components: `x (σ (j, i))` is the point `z j i` of `M j`. Then the incidence sign of the
configuration is the product over the components of the incidence signs of `D j` at the points
`z j`. The order of the points `x i` may interleave the components in any way: no Koszul sign
appears, because the fibres at the points are complex. -/
theorem configurationIncidenceSign_eq_prod (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : ∀ j, SobolevSection.HasContinuousRepresentatives (A j) volume p 1)
    {P : Type*} [Finite P] {ι : κ → Type*} [∀ j, Finite (ι j)] {x : P → Σ j, M j}
    (z : ∀ j, ι j → M j) (σ : (Σ j, ι j) ≃ P) (hx : ∀ j i, x (σ ⟨j, i⟩) = ⟨j, z j i⟩) :
    configurationIncidenceSign A hD hDs hp hp_top hc x =
      ∏ j, (hD j).incidenceSign (A j) (hDs j) hp hp_top (hc j) (z j) := by
  obtain rfl : x = fun i ↦ ⟨(σ.symm i).1, z _ (σ.symm i).2⟩ := by
    ext1 i
    simpa using hx (σ.symm i).1 (σ.symm i).2
  have (j : κ) : FiniteDimensional ℝ (Π i, V j (z j i)) :=
    VectorBundle.finiteDimensional_pi ℝ (F j) (V j) (z j)
  have := finiteDimensional_pi_fiber F (V := V) fun i : P ↦ ⟨(σ.symm i).1, z _ (σ.symm i).2⟩
  -- Regrouping the fibres by components is complex linear, so it does not change the sign.
  let ψ : (Π j, Π i, V j (z j i)) ≃ₗ[ℂ] Π i, V (σ.symm i).1 (z _ (σ.symm i).2) :=
    (LinearEquiv.piCurry ℂ fun j i ↦ V j (z j i)).symm ≪≫ₗ
      LinearEquiv.piCongrLeft' ℂ (fun s : Σ j, ι j ↦ V s.1 (z s.1 s.2)) σ
  rw [← complexAugmentationSign_canonicalDetLineOrientation_piMap A hD hDs hp hp_top hc z,
    configurationIncidenceSign_def]
  refine Eq.trans ?_ (Module.Ray.complexAugmentationSign_restrictScalars_comp ψ _)
  rfl

/-- **The product law for configurations, over the fibres.** The incidence sign of a configuration
is the product over the components of the incidence signs of `D j` at those of the points `x i`
which lie on `M j`. -/
theorem configurationIncidenceSign_eq_prod_fiber (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : ∀ j, SobolevSection.HasContinuousRepresentatives (A j) volume p 1)
    {P : Type*} [Finite P] (x : P → Σ j, M j) :
    configurationIncidenceSign A hD hDs hp hp_top hc x =
      ∏ j, (hD j).incidenceSign (A j) (hDs j) hp hp_top (hc j)
        fun i : {i // (x i).1 = j} ↦ i.property ▸ (x i).2 :=
  configurationIncidenceSign_eq_prod A hD hDs hp hp_top hc _
    (Equiv.sigmaFiberEquiv fun i ↦ (x i).1) (by rintro _ ⟨i, rfl⟩; rfl)

/-- **The permutation law for the points of a configuration.** Relabelling the points does not
change the incidence sign, even if points on different components are exchanged. -/
@[simp]
theorem configurationIncidenceSign_comp_equiv (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : ∀ j, SobolevSection.HasContinuousRepresentatives (A j) volume p 1)
    {P P' : Type*} [Finite P] [Finite P'] (x : P → Σ j, M j) (τ : P' ≃ P) :
    configurationIncidenceSign A hD hDs hp hp_top hc (x ∘ τ) =
      configurationIncidenceSign A hD hDs hp hp_top hc x := by
  rw [configurationIncidenceSign_eq_prod_fiber A hD hDs hp hp_top hc x]
  exact configurationIncidenceSign_eq_prod A hD hDs hp hp_top hc _
    ((Equiv.sigmaFiberEquiv fun i ↦ (x i).1).trans τ.symm) (by rintro _ ⟨i, rfl⟩; simp)

/-- **The permutation law for the components of a configuration.** Reindexing the components along
an equivalence `e`, and the points with them, does not change the incidence sign. -/
theorem configurationIncidenceSign_sigmaCongrLeft (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : ∀ j, SobolevSection.HasContinuousRepresentatives (A j) volume p 1)
    {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ) {P : Type*} [Finite P] (x : P → Σ j, M (e j)) :
    configurationIncidenceSign A hD hDs hp hp_top hc (fun i ↦ ⟨e (x i).1, (x i).2⟩) =
      configurationIncidenceSign (fun j ↦ A (e j)) (fun j ↦ hD (e j)) (fun j ↦ hDs (e j))
        hp hp_top (fun j ↦ hc (e j)) x := by
  rw [configurationIncidenceSign_eq_prod_fiber, ← e.prod_comp]
  exact (configurationIncidenceSign_eq_prod _ _ _ hp hp_top _ _
    ((Equiv.sigmaCongrLeft (β := fun j ↦ {i // e (x i).1 = j}) e).trans
      (Equiv.sigmaFiberEquiv fun i ↦ e (x i).1)) fun j ⟨i, hi⟩ ↦ by
        obtain rfl := e.injective hi
        rfl).symm

/-- **The incidence sign of a configuration does not depend on the realization.** Two families of
finite bundle atlases of the `V j`, and two exponents, for which the Sobolev sections have
continuous representatives, give the same incidence sign. -/
theorem configurationIncidenceSign_eq_of_atlas_of_exponent
    (A' : ∀ j, FiniteBundleAtlas ℂ (M j) (F j) (V j)) {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hp' : 1 < p') (hp'_top : p' ≠ ⊤)
    (hc : ∀ j, SobolevSection.HasContinuousRepresentatives (A j) volume p 1)
    (hc' : ∀ j, SobolevSection.HasContinuousRepresentatives (A' j) volume p' 1)
    {P : Type*} [Finite P] (x : P → Σ j, M j) :
    configurationIncidenceSign A hD hDs hp hp_top hc x =
      configurationIncidenceSign A' hD hDs hp' hp'_top hc' x := by
  rw [configurationIncidenceSign_eq_prod_fiber, configurationIncidenceSign_eq_prod_fiber]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  -- Continuous representatives at an exponent give them at every larger one, so change the atlas at
  -- the larger of the two exponents.
  rcases le_total p p' with h | h
  · exact ((hD j).incidenceSign_eq_of_exponent (A j) (hDs j) hp hp_top hp' hp'_top (hc j)
      ((hc j).mono h le_rfl) _).trans
        ((hD j).incidenceSign_eq_of_atlas (A' j) (hDs j) (A j) hp' hp'_top (hc' j) _ _)
  · exact ((hD j).incidenceSign_eq_of_atlas (A' j) (hDs j) (A j) hp hp_top
      ((hc' j).mono h le_rfl) (hc j) _).trans
        ((hD j).incidenceSign_eq_of_exponent (A' j) (hDs j) hp hp_top hp' hp'_top _ (hc' j) _)

/-- **The incidence sign of a configuration vanishes exactly at degenerate configurations**: it is
`0` if and only if the direct sum of the realizations, augmented by the evaluation at the points,
is not bijective. -/
theorem configurationIncidenceSign_eq_zero_iff (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : ∀ j, SobolevSection.HasContinuousRepresentatives (A j) volume p 1)
    {P : Type*} [Finite P] (x : P → Σ j, M j) :
    configurationIncidenceSign A hD hDs hp hp_top hc x = 0 ↔
      ¬ Function.Bijective fun s : Π j, SobolevSection (A j) volume p 1 ↦
        ((fun j ↦ (hD j).sobolevL (A j) (hDs j) volume p (s j),
          fun i ↦ SobolevSection.evalL (hc (x i).1) (x i).2 (s (x i).1)) :
          (Π j, zeroOneSobolevSections (A j) volume p 0) × Π i, V (x i).1 (x i).2) := by
  have := finiteDimensional_pi_fiber F (V := V) x
  exact Module.Ray.complexAugmentationSign_eq_zero_iff ..

end IsRealCauchyRiemannOperator

end TauCeti
