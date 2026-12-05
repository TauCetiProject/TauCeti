/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ComassBound
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Topology.Perfect

/-!
# Embedded pseudoholomorphic curves have positive symplectic area

Let `X` be a manifold with a smooth almost complex structure `J`, tamed by a closed two-form `σ`.
The class `[C] = u_*[Σ] ∈ H₂(X; ℤ)` of an embedded pseudoholomorphic curve `u : Σ → X`
(`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass`) is the image of the fundamental class of
the Riemann surface `Σ` for its complex orientation. This file shows that these classes have
symplectic area of one sign, the same for all curves, and draws the consequences for Taubes's
weighted count of configurations of embedded curves (`TauCeti.embeddedCurveConfigurations`).

**The sign of the area.** The parametrization `u` is smooth by elliptic regularity
(`TauCeti.EmbeddedPseudoholomorphicCurve.contMDiff`), and the frames `(e, i e)` of `Σ` are positive
for its complex orientation
(`TauCeti.SmoothAlmostComplexStructure.orientation_ofComplexManifold_complex`).
Periods on the image of the fundamental class of a closed oriented surface are integrals up to a
sign `ε = ±1` which is the same for all surfaces
(`TauCeti.exists_forall_closedFormHomologyPeriod_intFundamentalClass_eq_mul_integralTopForm`), so
`⟨[β], [C]⟩ = ε ∫_Σ u^* β` for every closed two-form `β` and every curve `C`. Hence `ε [C]` is a
curve class of `J` (`TauCeti.EmbeddedPseudoholomorphicCurve.exists_forall_isCurveClass_zsmul`),
and its `σ`-area is positive: `0 < ε ⟨[σ], [C]⟩` for every embedded pseudoholomorphic image
(`TauCeti.exists_forall_pos_mul_closedFormHomologyPeriod_embeddedCurveClass`). The candidate
images of the count therefore have positive area for the homomorphism `ε ⟨[σ], ·⟩` on `H₂(X; ℤ)`
(`TauCeti.exists_addMonoidHom_forall_pos_embeddedCurveClass`), which is the hypothesis of the
area statements about abstract counts in
`TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount`.

**The count in class zero and in torsion classes.** Consequently, for every compatibility relation
and every set of candidate embedded images:

* the empty configuration is the only one in class `0`
  (`TauCeti.compatibleConfigurations_embeddedCurveClass_zero`), so the weighted count in class `0`
  is `1` (`TauCeti.configurationCount_embeddedCurveClass_zero`); in particular
  `TauCeti.embeddedCurveConfigurations J 0 = {0}`
  (`TauCeti.embeddedCurveConfigurations_zero`);
* a nonzero torsion class has no configuration at all
  (`TauCeti.compatibleConfigurations_embeddedCurveClass_eq_empty_of_isOfFinAddOrder`), so its
  count vanishes (`TauCeti.configurationCount_embeddedCurveClass_eq_zero_of_isOfFinAddOrder`;
  for the configurations of all embedded curves,
  `TauCeti.embeddedCurveConfigurations_eq_empty_of_isOfFinAddOrder`), although all its real
  periods vanish and it is not the class `0` of the empty configuration.

The value of `ε` is not needed for these statements.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (the energy identity).
-/

public section

open CategoryTheory AlgebraicTopology Module Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}

namespace EmbeddedPseudoholomorphicCurve

variable (C : EmbeddedPseudoholomorphicCurve J)

/-- The parametrization of an embedded pseudoholomorphic curve is smooth, by elliptic regularity of
`C¹` pseudoholomorphic maps. -/
theorem contMDiff : ContMDiff 𝓘(ℝ, ℂ) I ∞ C.toFun :=
  C.isPseudoholomorphic.contMDiff C.isImmersion.contMDiff

/-- **Embedded curve classes are curve classes, up to a universal sign.** There is a sign
`ε = ±1` such that for every embedded pseudoholomorphic curve `C`, the class `ε [C]`, read with
integer coefficients, is a curve class of `J`: the period of every closed two-form `β` on it is
`∫_Σ u^* β` over the parametrizing surface with its complex orientation. -/
theorem exists_forall_isCurveClass_zsmul [T2Space X] [SigmaCompactSpace X] :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ C : EmbeddedPseudoholomorphicCurve J,
      J.IsCurveClass 𝓘(ℝ, ℂ)
        (ε • (uliftIntHomologyIso (TopCat.of X) 2).hom.hom C.homologyClass) := by
  obtain ⟨ε, hε, -, hper⟩ :=
    exists_forall_closedFormHomologyPeriod_intFundamentalClass_eq_mul_integralTopForm
  refine ⟨ε, hε, fun C ↦ ?_⟩
  have h : 2 * finrank ℂ ℂ = 2 := by simp
  -- The frames `(e, i e)` are positive for the complex orientation of the parametrizing surface.
  have ho (c : C.carrier) (b : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) c))
      (hb : b 1 = ofComplexManifold ℂ C.carrier c (b 0)) :
      b.orientation = ((complexManifoldOrientation ℂ C.carrier).reindex (finCongr h)).orientationAt
        c := by
    rw [← orientation_ofComplexManifold_complex h]
    exact orientation_eq_orientationAt_of_apply_one_eq _ Complex.finrank_real_complex hb
  -- An injective map out of a Riemann surface, which has two points, is not constant.
  have hnc : ∃ c c', C.toFun c ≠ C.toFun c' := by
    have := ChartedSpace.perfectSpace (H := ℂ) (X := C.carrier)
    have := PerfectSpace.nontrivial C.carrier
    obtain ⟨c, c', hcc'⟩ := exists_pair_ne C.carrier
    exact ⟨c, c', C.injective.ne hcc'⟩
  have hu : C.toContinuousMap = ⟨C.toFun, C.contMDiff.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ by rw [coe_toContinuousMap, ContinuousMap.coe_mk]
  rw [uliftIntHomologyIso_homologyClass, hu, complexHomologicalOrientation_def]
  exact isCurveClass_zsmul_singularHomologyMap C.contMDiff ho
    (fun c ↦ isPseudoholomorphic_iff.1 C.isPseudoholomorphic c) hnc
    (HomologicalOrientation.isFundamentalClass_intFundamentalClass _ _) hε
    (hper Complex.finrank_real_complex _ C.contMDiff)

end EmbeddedPseudoholomorphicCurve

variable [T2Space X] [SigmaCompactSpace X] {σ : closedForms I X 2}

/-- **Embedded pseudoholomorphic images have positive area, up to a universal sign.** If the
closed two-form `σ` tames `J`, there is a sign `ε = ±1` such that `0 < ε ⟨[σ], [S]⟩` for every
embedded pseudoholomorphic image `S`, its class read with integer coefficients. -/
theorem exists_forall_pos_mul_closedFormHomologyPeriod_embeddedCurveClass
    (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ S, IsEmbeddedPseudoholomorphicImage J S →
      0 < ε * closedFormHomologyPeriod σ
        ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S)) := by
  obtain ⟨ε, hε, hC⟩ := EmbeddedPseudoholomorphicCurve.exists_forall_isCurveClass_zsmul (J := J)
  refine ⟨ε, hε, ?_⟩
  intro S hS
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  simpa only [embeddedCurveClass_range] using ((hC C).closedFormHomologyPeriod_pos hσ).trans_eq
    ((map_zsmul _ ε _).trans (zsmul_eq_mul _ _))

/-- **A positive area for the candidates of the count.** If a closed two-form tames `J`, there is
an additive map `area : H₂(X; ℤ) → ℝ`, a signed symplectic area, which is positive on the class of
every embedded pseudoholomorphic image. This is the positivity hypothesis of the area statements
about the weighted counts of configurations, such as `TauCeti.configurationCount_zero`. -/
theorem exists_addMonoidHom_forall_pos_embeddedCurveClass (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ area : secondHomology X →+ ℝ, ∀ S, IsEmbeddedPseudoholomorphicImage J S →
      0 < area (embeddedCurveClass J S) := by
  obtain ⟨ε, -, h⟩ := exists_forall_pos_mul_closedFormHomologyPeriod_embeddedCurveClass hσ
  exact ⟨(AddMonoidHom.mulLeft (ε : ℝ)).comp ((closedFormHomologyPeriod σ).comp
    (uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom), h⟩

variable {r : Set X → Set X → Prop} {s : Set (Set X)}

/-- **The empty configuration is the only one in class zero.** If a closed two-form tames `J`, a
configuration of embedded pseudoholomorphic images, for any compatibility relation, in class `0`
is empty. -/
theorem compatibleConfigurations_embeddedCurveClass_zero (hσ : SmoothTwoForm.Tames σ.val J)
    (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S) :
    compatibleConfigurations r (embeddedCurveClass J) s 0 = {0} := by
  obtain ⟨area, harea⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact compatibleConfigurations_zero fun S hS ↦ harea S (hs S hS)

/-- **Nonzero torsion classes carry no configuration.** If a closed two-form tames `J`, there is
no configuration of embedded pseudoholomorphic images, for any compatibility relation, in a
nonzero torsion class of `H₂(X; ℤ)`. -/
theorem compatibleConfigurations_embeddedCurveClass_eq_empty_of_isOfFinAddOrder
    (hσ : SmoothTwoForm.Tames σ.val J) (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    {A : secondHomology X} (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    compatibleConfigurations r (embeddedCurveClass J) s A = ∅ := by
  obtain ⟨area, harea⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact compatibleConfigurations_eq_empty_of_area_nonpos (fun S hS ↦ harea S (hs S hS))
    (area.isOfFinAddOrder hA).eq_zero'.le hA₀

/-- If a closed two-form tames `J`, the configurations of embedded pseudoholomorphic curves in
class `0` consist of the empty configuration alone. -/
theorem embeddedCurveConfigurations_zero (hσ : SmoothTwoForm.Tames σ.val J) :
    embeddedCurveConfigurations J 0 = {0} := by
  rw [embeddedCurveConfigurations_def]
  exact compatibleConfigurations_embeddedCurveClass_zero hσ fun _ hS ↦ hS

/-- If a closed two-form tames `J`, there is no configuration of embedded pseudoholomorphic curves
in a nonzero torsion class of `H₂(X; ℤ)`. -/
theorem embeddedCurveConfigurations_eq_empty_of_isOfFinAddOrder (hσ : SmoothTwoForm.Tames σ.val J)
    {A : secondHomology X} (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    embeddedCurveConfigurations J A = ∅ := by
  rw [embeddedCurveConfigurations_def]
  exact compatibleConfigurations_embeddedCurveClass_eq_empty_of_isOfFinAddOrder hσ
    (fun _ hS ↦ hS) hA hA₀

variable {R : Type*} [CommSemiring R] {w : Set X → ℕ → R}

/-- **The count in class zero is one.** If a closed two-form tames `J`, the weighted count of
configurations of embedded pseudoholomorphic images in class `0` is `1`, the weight of the empty
configuration. -/
theorem configurationCount_embeddedCurveClass_zero (hσ : SmoothTwoForm.Tames σ.val J)
    (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S) :
    configurationCount r (embeddedCurveClass J) w s 0 = 1 := by
  obtain ⟨area, harea⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact configurationCount_zero fun S hS ↦ harea S (hs S hS)

/-- **The count vanishes in nonzero torsion classes.** If a closed two-form tames `J`, the weighted
count of configurations of embedded pseudoholomorphic images in a nonzero torsion class of
`H₂(X; ℤ)` is `0`. -/
theorem configurationCount_embeddedCurveClass_eq_zero_of_isOfFinAddOrder
    (hσ : SmoothTwoForm.Tames σ.val J) (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    {A : secondHomology X} (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    configurationCount r (embeddedCurveClass J) w s A = 0 := by
  obtain ⟨area, harea⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact configurationCount_eq_zero_of_isOfFinAddOrder (fun S hS ↦ harea S (hs S hS)) hA hA₀

end TauCeti
