/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass
public import TauCeti.Geometry.Symplectic.Manifold.ComassBound
public import TauCeti.Geometry.Symplectic.Manifold.CurvePairing
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Topology.Perfect

/-!
# The symplectic area of embedded pseudoholomorphic curves

Let `X` be a manifold with a smooth almost complex structure `J`, tamed by a closed two-form `σ`:
`σ(v, J v) > 0` for every nonzero tangent vector `v`. Taubes's count of embedded `J`-holomorphic
curves runs over the configurations of `TauCeti.embeddedCurveConfigurations`, whose components are
the images of embedded pseudoholomorphic curves `u : Σ → X`, with classes `u_*[Σ] ∈ H₂(X; ℤ)` for
the complex orientation of `Σ` (`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass`). The
abstract weighted counts (`TauCeti.configurationCount`) satisfy `Gr(0) = 1` and vanish in nonzero
torsion classes as soon as the classes of all candidates have positive area for one additive area
function. This file supplies that area for the actual embedded curves.

* **Regularity.** The parametrization of an embedded pseudoholomorphic curve is only assumed to be
  a `C¹` immersion; by elliptic regularity it is smooth
  (`TauCeti.EmbeddedPseudoholomorphicCurve.contMDiff`).
* **The area integral is positive.** Since the frames `(e, i e)` of `Σ` are positive for its
  complex orientation, and `u^* σ(e, i e) = σ(du e, J du e) > 0` because `u` is a
  `J`-holomorphic immersion, the integral `∫_Σ u^* σ` over the complex-oriented surface is
  positive (`TauCeti.EmbeddedPseudoholomorphicCurve.integralTopForm_mpullback_pos`). Here `σ` need
  not be closed.
* **Periods are integrals, up to one sign.** The period of a closed two-form `β` on the class of
  the curve, read with integer chain coefficients (`TauCeti.uliftIntHomologyIso`), is
  `⟨[β], u_*[Σ]⟩ = ε ∫_Σ u^* β` with a sign `ε = ±1` that depends neither on the curve nor on `β`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `exists_forall_closedFormHomologyPeriod_homologyClass_eq_mul_integralTopForm`).
  This is the universal sign of
  `TauCeti.exists_forall_closedFormHomologyPeriod_intFundamentalClass_eq_mul_integralTopForm`,
  which compares fundamental classes of homological orientations with integration; its value is
  fixed by the orientation conventions of singular homology and is not determined here.
* **Classes of embedded curves have positive area.** Hence `ε ⟨[σ], [C]⟩ > 0` for every embedded
  pseudoholomorphic image `C`, with one sign `ε` for all images
  (`TauCeti.exists_forall_mul_closedFormHomologyPeriod_embeddedCurveClass_pos`). Equivalently,
  `ε [C]` is a curve class of `J`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.exists_forall_isCurveClass_zsmul`).

With the additive area `A ↦ ε ⟨[σ], A⟩`
(`TauCeti.exists_addMonoidHom_forall_pos_embeddedCurveClass`), the general statements about
configurations of candidates of positive area apply to embedded curves, for every compatibility
relation and every set of candidate embedded images
(`TauCeti.compatibleConfigurations_embeddedCurveClass_zero`,
`TauCeti.compatibleConfigurations_embeddedCurveClass_eq_empty_of_isOfFinAddOrder`):

* the only configuration in class `0` is the empty one (`TauCeti.embeddedCurveConfigurations_zero`),
  so the weighted count in class `0` is `1`
  (`TauCeti.configurationCount_embeddedCurveClass_zero`), whatever the weights;
* a nonzero class on which `σ` has period zero, in particular a nonzero torsion class, has no
  configuration at all
  (`TauCeti.embeddedCurveConfigurations_eq_empty_of_closedFormHomologyPeriod_eq_zero`,
  `TauCeti.embeddedCurveConfigurations_eq_empty_of_isOfFinAddOrder`), so its count vanishes
  (`TauCeti.configurationCount_embeddedCurveClass_eq_zero_of_isOfFinAddOrder`). A torsion class is
  not identified with the zero class here: its real periods vanish, but the empty configuration
  lies only in class `0`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893, §1 and §2.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 2.2 (the energy of a closed curve is its symplectic
  area).
-/

public section

noncomputable section

open Set Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X}

namespace EmbeddedPseudoholomorphicCurve

variable (C : EmbeddedPseudoholomorphicCurve J)

/-- **Embedded pseudoholomorphic curves are smooth.** The parametrization of an embedded
pseudoholomorphic curve, a `C¹` immersion which is holomorphic for the smooth almost complex
structure `J`, is smooth, by elliptic regularity. -/
theorem contMDiff : ContMDiff 𝓘(ℝ, ℂ) I ∞ C.toFun :=
  C.isPseudoholomorphic.contMDiff C.isImmersion.contMDiff

/-- **The area integral of an embedded curve is positive.** If the two-form `σ` tames `J`, the
integral `∫_Σ u^* σ` of its pullback along an embedded pseudoholomorphic curve `u : Σ → X`, over
`Σ` with its complex orientation, is positive. -/
theorem integralTopForm_mpullback_pos {σ : SmoothTwoForm I X} (hσ : SmoothTwoForm.Tames σ J) :
    0 < integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (mpullback 𝓘(ℝ, ℂ) I C.toFun σ.val) := by
  have ho := orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold (N := C.carrier)
    ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)
  have hhol := isPseudoholomorphic_iff.1 C.isPseudoholomorphic
  rw [← SmoothForm.coe_mpullback C.toFun C.contMDiff]
  refine (integralTopForm_mpullback_nonneg C.contMDiff ho hhol fun c v ↦
    SmoothTwoForm.Tames.eval₂_nonneg hσ _ _).lt_of_ne fun h ↦ ?_
  -- A vanishing integral would force the differential to vanish, but `u` is an immersion.
  obtain ⟨c⟩ := (inferInstance : Nonempty C.carrier)
  have h0 := mfderiv_eq_zero_of_integralTopForm_mpullback_eq_zero C.contMDiff ho hhol
    (fun c v hv ↦ SmoothTwoForm.tames_iff.1 hσ _ v hv) h.symm c
  have h1 : mfderiv 𝓘(ℝ, ℂ) I C.toFun c (1 : ℂ) = mfderiv 𝓘(ℝ, ℂ) I C.toFun c 0 := by
    -- The zero map sends `1` to `0`; the tangent space is `ℂ` only by definition, so
    -- `ContinuousLinearMap.zero_apply` does not match the application syntactically.
    rw [h0, map_zero]
    rfl
  exact one_ne_zero (α := ℂ) (C.isImmersion.mfderiv_injective one_ne_zero c h1)

variable [T2Space X] [SigmaCompactSpace X]

/-- **Periods on the class of an embedded curve are integrals, up to one sign.** There is a sign
`ε = ±1` such that for every embedded pseudoholomorphic curve `u : Σ → X` and every closed two-form
`β` on `X`, the period of `β` on the class `u_*[Σ]`, read with integer chain coefficients, is
`ε ∫_Σ u^* β` over `Σ` with its complex orientation. -/
theorem exists_forall_closedFormHomologyPeriod_homologyClass_eq_mul_integralTopForm :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (C : EmbeddedPseudoholomorphicCurve J)
      (β : closedForms I X 2),
      closedFormHomologyPeriod β ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom C.homologyClass) =
        ε * integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (mpullback 𝓘(ℝ, ℂ) I C.toFun β.val.val) := by
  obtain ⟨ε, hε, -, hmap⟩ :=
    exists_forall_closedFormHomologyPeriod_intFundamentalClass_eq_mul_integralTopForm
  refine ⟨ε, hε, fun C β ↦ ?_⟩
  have hc : (⟨C.toFun, C.contMDiff.continuous⟩ : C(C.carrier, X)) = C.toContinuousMap := by
    ext; simp
  rw [← hmap Complex.finrank_real_complex _ C.contMDiff β, homologyClass_def,
    uliftIntHomologyIso_hom, complexHomologicalOrientation_def,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map, hc]
  exact congrArg _ (HomologicalOrientation.map_uliftIntIso_mapFundamentalClass _ _ _)

/-- **Embedded curves have positive area, up to one sign.** If the closed two-form `σ` tames `J`,
there is a sign `ε = ±1` such that `ε ⟨[σ], u_*[Σ]⟩ > 0` for every embedded pseudoholomorphic
curve `u : Σ → X`. -/
theorem exists_forall_mul_closedFormHomologyPeriod_homologyClass_pos {σ : closedForms I X 2}
    (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ C : EmbeddedPseudoholomorphicCurve J,
      0 < ε * closedFormHomologyPeriod σ
        ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom C.homologyClass) := by
  obtain ⟨ε, hε, hper⟩ :=
    exists_forall_closedFormHomologyPeriod_homologyClass_eq_mul_integralTopForm (J := J)
  refine ⟨ε, hε, fun C ↦ ?_⟩
  have hεε : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [hper C σ, ← mul_assoc, hεε, one_mul]
  exact C.integralTopForm_mpullback_pos hσ

/-- **Embedded curve classes are curve classes, up to a universal sign.** There is a sign
`ε = ±1` such that for every embedded pseudoholomorphic curve `C`, the class `ε [C]`, read with
integer coefficients, is a curve class of `J`: the image of an integral fundamental class under a
nonconstant `J`-holomorphic map, on which periods of closed two-forms are integrals. -/
theorem exists_forall_isCurveClass_zsmul :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ C : EmbeddedPseudoholomorphicCurve J,
      J.IsCurveClass 𝓘(ℝ, ℂ)
        (ε • (uliftIntHomologyIso (TopCat.of X) 2).hom.hom C.homologyClass) := by
  obtain ⟨ε, hε, -, hper⟩ :=
    exists_forall_closedFormHomologyPeriod_intFundamentalClass_eq_mul_integralTopForm
  refine ⟨ε, hε, fun C ↦ ?_⟩
  have h : 2 * finrank ℂ ℂ = 2 := by simp
  -- An injective map out of a Riemann surface, which has two points, is not constant.
  have hnc : ∃ c c', C.toFun c ≠ C.toFun c' := by
    have := ChartedSpace.perfectSpace (H := ℂ) (X := C.carrier)
    have := PerfectSpace.nontrivial C.carrier
    obtain ⟨c, c', hcc'⟩ := exists_pair_ne C.carrier
    exact ⟨c, c', C.injective.ne hcc'⟩
  have hu : C.toContinuousMap = ⟨C.toFun, C.contMDiff.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ by rw [coe_toContinuousMap, ContinuousMap.coe_mk]
  rw [uliftIntHomologyIso_homologyClass, hu, complexHomologicalOrientation_def]
  -- The frames `(e, i e)` are positive for the complex orientation of the parametrizing surface.
  exact isCurveClass_zsmul_singularHomologyMap C.contMDiff
    (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold h)
    (fun c ↦ isPseudoholomorphic_iff.1 C.isPseudoholomorphic c) hnc
    (HomologicalOrientation.isFundamentalClass_intFundamentalClass _ _) hε
    (hper Complex.finrank_real_complex _ C.contMDiff)

end EmbeddedPseudoholomorphicCurve

variable [T2Space X] [SigmaCompactSpace X] {σ : closedForms I X 2} {A : secondHomology X}

/-- **Embedded images have positive area, up to one sign.** If the closed two-form `σ` tames `J`,
there is a sign `ε = ±1` such that `ε ⟨[σ], [C]⟩ > 0` for every embedded pseudoholomorphic image
`C`. -/
theorem exists_forall_mul_closedFormHomologyPeriod_embeddedCurveClass_pos
    (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ S : Set X, IsEmbeddedPseudoholomorphicImage J S →
      0 < ε * closedFormHomologyPeriod σ
        ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S)) := by
  obtain ⟨ε, hε, hpos⟩ :=
    EmbeddedPseudoholomorphicCurve.exists_forall_mul_closedFormHomologyPeriod_homologyClass_pos hσ
  refine ⟨ε, hε, fun S hS ↦ ?_⟩
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  rw [embeddedCurveClass_range]
  exact hpos C

/-- An additive area on `H₂(X; ℤ)`, vanishing where the period of `σ` does, which is positive on
the classes of embedded pseudoholomorphic images. -/
private theorem exists_addMonoidHom_pos (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ area : secondHomology X →+ ℝ,
      (∀ A : secondHomology X,
        closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom A) = 0 →
        area A = 0) ∧
      ∀ S : Set X, IsEmbeddedPseudoholomorphicImage J S → 0 < area (embeddedCurveClass J S) := by
  obtain ⟨ε, -, hpos⟩ := exists_forall_mul_closedFormHomologyPeriod_embeddedCurveClass_pos hσ
  let φ : secondHomology X →+ ((singularChains ℤ).obj (TopCat.of X)).homology 2 :=
    (uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom
  let area : secondHomology X →+ ℝ := (ε : ℝ) • (closedFormHomologyPeriod σ).comp φ
  -- The codomain of `uliftIntHomologyIso` is `((singularChains ℤ).obj X).homology 2` only up to
  -- unfolding, so `AddMonoidHom.comp_apply` does not fire; the value of `area` is unfolded here,
  -- once, by definition of the scalar multiple and the composite.
  have harea (A : secondHomology X) :
      area A = ε * closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom A) :=
    rfl
  refine ⟨area, fun A hA ↦ ?_, fun S hS ↦ ?_⟩
  · rw [harea, hA, mul_zero]
  · rw [harea]
    exact hpos S hS

/-- **A positive area for the candidates of the count.** If a closed two-form tames `J`, there is
an additive map `area : H₂(X; ℤ) → ℝ`, a signed symplectic area, which is positive on the class of
every embedded pseudoholomorphic image. This is the positivity hypothesis of the area statements
about the weighted counts of configurations, such as `TauCeti.configurationCount_zero`. -/
theorem exists_addMonoidHom_forall_pos_embeddedCurveClass (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ area : secondHomology X →+ ℝ, ∀ S, IsEmbeddedPseudoholomorphicImage J S →
      0 < area (embeddedCurveClass J S) := by
  obtain ⟨area, -, hpos⟩ := exists_addMonoidHom_pos hσ
  exact ⟨area, hpos⟩

section Compatible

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
    (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    compatibleConfigurations r (embeddedCurveClass J) s A = ∅ := by
  obtain ⟨area, harea⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact compatibleConfigurations_eq_empty_of_area_nonpos (fun S hS ↦ harea S (hs S hS))
    (area.isOfFinAddOrder hA).eq_zero'.le hA₀

end Compatible

/-- **The only configuration in class zero is the empty one.** If a closed two-form tames `J`,
the empty configuration is the only configuration of embedded pseudoholomorphic curves in the
class `0`. -/
theorem embeddedCurveConfigurations_zero (hσ : SmoothTwoForm.Tames σ.val J) :
    embeddedCurveConfigurations J 0 = {0} := by
  obtain ⟨area, -, hpos⟩ := exists_addMonoidHom_pos hσ
  rw [embeddedCurveConfigurations_def]
  exact compatibleConfigurations_zero (s := {S | IsEmbeddedPseudoholomorphicImage J S})
    fun S hS ↦ hpos S hS

/-- **Nonzero classes of zero area have no configurations.** If the closed two-form `σ` tames `J`
and has period zero on a nonzero class `A`, there is no configuration of embedded
pseudoholomorphic curves in class `A`. -/
theorem embeddedCurveConfigurations_eq_empty_of_closedFormHomologyPeriod_eq_zero
    (hσ : SmoothTwoForm.Tames σ.val J)
    (hA : closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom A) = 0)
    (hA₀ : A ≠ 0) : embeddedCurveConfigurations J A = ∅ := by
  obtain ⟨area, harea, hpos⟩ := exists_addMonoidHom_pos hσ
  rw [embeddedCurveConfigurations_def]
  exact compatibleConfigurations_eq_empty_of_area_nonpos
    (s := {S | IsEmbeddedPseudoholomorphicImage J S}) (fun S hS ↦ hpos S hS) (harea A hA).le hA₀

/-- **Nonzero torsion classes have no configurations.** If a closed two-form tames `J`, there is
no configuration of embedded pseudoholomorphic curves in a nonzero class of finite order. -/
theorem embeddedCurveConfigurations_eq_empty_of_isOfFinAddOrder
    (hσ : SmoothTwoForm.Tames σ.val J) (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    embeddedCurveConfigurations J A = ∅ := by
  have h := (closedFormHomologyPeriod σ).isOfFinAddOrder
    ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom.isOfFinAddOrder hA) |>.eq_zero'
  rw [LinearMap.toAddMonoidHom_coe] at h
  exact embeddedCurveConfigurations_eq_empty_of_closedFormHomologyPeriod_eq_zero hσ h hA₀

section Count

variable {R : Type*} [CommSemiring R] {r : Set X → Set X → Prop} {w : Set X → ℕ → R}
  {s : Set (Set X)}

/-- **The count of embedded curves in class zero is `1`.** If a closed two-form tames `J` and the
candidates are embedded pseudoholomorphic images, the weighted count of their configurations in
class `0` is `1`, the weight of the empty configuration, for any compatibility relation and any
weights. -/
theorem configurationCount_embeddedCurveClass_zero (hσ : SmoothTwoForm.Tames σ.val J)
    (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S) :
    configurationCount r (embeddedCurveClass J) w s 0 = 1 := by
  obtain ⟨area, -, hpos⟩ := exists_addMonoidHom_pos hσ
  exact configurationCount_zero fun S hS ↦ hpos S (hs S hS)

/-- **The count of embedded curves vanishes in nonzero torsion classes.** If a closed two-form
tames `J` and the candidates are embedded pseudoholomorphic images, the weighted count of their
configurations in a nonzero class of finite order is `0`. -/
theorem configurationCount_embeddedCurveClass_eq_zero_of_isOfFinAddOrder
    (hσ : SmoothTwoForm.Tames σ.val J) (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    configurationCount r (embeddedCurveClass J) w s A = 0 := by
  obtain ⟨area, -, hpos⟩ := exists_addMonoidHom_pos hσ
  exact configurationCount_eq_zero_of_isOfFinAddOrder (fun S hS ↦ hpos S (hs S hS)) hA hA₀

end Count

end TauCeti
