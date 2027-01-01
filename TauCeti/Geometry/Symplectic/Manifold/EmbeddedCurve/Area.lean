/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Area
public import TauCeti.Geometry.Symplectic.Manifold.ComassBound
public import TauCeti.Geometry.Symplectic.Manifold.CurvePairing
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Immersion.Differential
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
  (`TauCeti.EmbeddedPseudoholomorphicCurve.contMDiff`), so it is a smooth embedding
  (`TauCeti.EmbeddedPseudoholomorphicCurve.toSmoothEmbedding`). Conversely, a smooth
  pseudoholomorphic embedding of a compact connected Riemann surface is an embedded curve
  (`TauCeti.EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding`).
* **The area integral is positive.** Since the frames `(e, i e)` of `Σ` are positive for its
  complex orientation, and `u^* σ(e, i e) = σ(du e, J du e) > 0` because `u` is a
  `J`-holomorphic immersion, the integral `∫_Σ u^* σ` over the complex-oriented surface is
  positive (`TauCeti.EmbeddedPseudoholomorphicCurve.integralTopForm_mpullback_pos`). Here `σ` need
  not be closed.
* **Periods are integrals.** The area of the curve class for a closed two-form `β` is
  `∫_Σ u^* β` (`TauCeti.EmbeddedPseudoholomorphicCurve.areaHom_homologyClass`). It is its period,
  read with integer chain coefficients (`TauCeti.uliftIntHomologyIso`):
  `⟨[β], u_*[Σ]⟩ = ∫_Σ u^* β` (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `closedFormHomologyPeriod_homologyClass_eq_integralTopForm`).
* **Classes of embedded curves are curve classes.** The class `u_*[Σ]` is a curve class of `J`
  (`TauCeti.SmoothAlmostComplexStructure.IsCurveClass`) for every embedded curve
  (`TauCeti.EmbeddedPseudoholomorphicCurve.isCurveClass_homologyClass`).
* **Classes of embedded curves have positive period.** Hence `0 < ⟨[σ], [C]⟩` for every embedded
  pseudoholomorphic image `C` (`TauCeti.closedFormHomologyPeriod_embeddedCurveClass_pos`).

With the additive area `A ↦ ⟨[σ], A⟩`
(`TauCeti.exists_addMonoidHom_forall_pos_embeddedCurveClass`), the general statements about
configurations of candidates of positive area apply to embedded curves, for every compatibility
relation and every set of candidate embedded images:

* the only configuration in class `0` is the empty one
  (`TauCeti.compatibleConfigurations_embeddedCurveClass_zero`,
  `TauCeti.embeddedCurveConfigurations_zero`), so the weighted count in class `0` is `1`
  (`TauCeti.configurationCount_embeddedCurveClass_zero`), whatever the weights;
* a nonzero class of nonpositive area has no configuration at all
  (`TauCeti.compatibleConfigurations_embeddedCurveClass_eq_empty_of_areaHom_nonpos`,
  `TauCeti.embeddedCurveConfigurations_eq_empty_of_areaHom_nonpos`), so its count vanishes
  (`TauCeti.configurationCount_embeddedCurveClass_eq_zero_of_areaHom_nonpos`);
* in particular a nonzero torsion class, which has area zero, has no configuration
  (`TauCeti.compatibleConfigurations_embeddedCurveClass_eq_empty_of_isOfFinAddOrder`,
  `TauCeti.embeddedCurveConfigurations_eq_empty_of_isOfFinAddOrder`), and its count vanishes
  (`TauCeti.configurationCount_embeddedCurveClass_eq_zero_of_isOfFinAddOrder`). A torsion class is
  not identified with the zero class here: its real periods vanish, but the empty configuration
  lies only in class `0`;
* a class `A` with a multiple `m • A`, `m : ℤ`, that is the class of an embedded image is not
  torsion: the multiples `n • A`, `n : ℕ`, are pairwise distinct
  (`TauCeti.SmoothTwoForm.Tames.injective_nsmul_of_embeddedCurveClass_eq_zsmul`).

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

section SmoothEmbedding

section OfSmoothEmbedding

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [ConnectedSpace S] (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X)
  (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)

omit [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **A smooth pseudoholomorphic embedding of a compact connected Riemann surface** is an embedded
pseudoholomorphic curve. -/
@[expose] def ofSmoothEmbedding : EmbeddedPseudoholomorphicCurve J where
  carrier := S
  toFun := f
  isImmersion := f.isImmersion.of_le (by simp)
  injective := f.isEmbedding.injective
  isPseudoholomorphic := hf

@[simp]
theorem toFun_ofSmoothEmbedding : (ofSmoothEmbedding f hf).toFun = f := (rfl)

end OfSmoothEmbedding

variable [T2Space X]

/-- **An embedded pseudoholomorphic curve is a smooth embedding.** Its parametrization, a `C¹`
embedding which is smooth by elliptic regularity, as a smooth embedding of the underlying real
surface. -/
def toSmoothEmbedding : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ C.carrier X where
  toContMDiffMap := ⟨C.toFun, C.contMDiff⟩
  isSmoothEmbedding_toFun :=
    -- The parametrizing Riemann surface, as a real smooth surface.
    haveI := IsManifold.restrictScalars ℝ C.isManifold
    ⟨C.contMDiff.isImmersion_of_injective_mfderiv (by simp)
      (C.isImmersion.mfderiv_injective one_ne_zero), C.isSmoothEmbedding.isEmbedding⟩

@[simp]
theorem coe_toSmoothEmbedding : ⇑C.toSmoothEmbedding = C.toFun := (rfl)

/-- The smooth embedding of an embedded pseudoholomorphic curve is pseudoholomorphic for the
complex structure of its Riemann surface. -/
theorem isPseudoholomorphic_toSmoothEmbedding :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ C.carrier) J
      C.toSmoothEmbedding :=
  C.isPseudoholomorphic

/-- The smooth embedding underlying the curve of a smooth embedding `f` is `f`. -/
@[simp]
theorem toSmoothEmbedding_ofSmoothEmbedding {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [ConnectedSpace S]
    (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X) (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) :
    (ofSmoothEmbedding f hf).toSmoothEmbedding = f :=
  DFunLike.coe_injective (coe_toSmoothEmbedding _)

/-- The curve of the smooth embedding underlying an embedded curve `C` is `C`. -/
@[simp]
theorem ofSmoothEmbedding_toSmoothEmbedding :
    ofSmoothEmbedding C.toSmoothEmbedding C.isPseudoholomorphic_toSmoothEmbedding = C :=
  (rfl)

end SmoothEmbedding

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
  obtain ⟨c⟩ := (inferInstance : Nonempty C.carrier)
  exact TauCeti.integralTopForm_mpullback_pos C.contMDiff ho hhol
    (fun c v hv ↦ SmoothTwoForm.tames_iff.1 hσ _ v hv) (C.mfderiv_ne_zero c)

variable [T2Space X] [SigmaCompactSpace X]

/-- The area of an embedded curve class is the integral of the pulled-back form over the
parametrizing surface with its complex orientation. -/
theorem areaHom_homologyClass (β : closedForms I X 2) :
    areaHom β C.homologyClass =
      integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (mpullback 𝓘(ℝ, ℂ) I C.toFun β.val.val) := by
  have hc : C.toContinuousMap = ⟨C.toFun, C.contMDiff.continuous⟩ := by
    ext; simp
  rw [homologyClass_def, complexHomologicalOrientation_def, hc]
  exact areaHom_mapFundamentalClass Complex.finrank_real_complex _ C.contMDiff β

/-- **Periods on the class of an embedded curve are integrals.** For every embedded
pseudoholomorphic curve `u : Σ → X` and every closed two-form `β` on `X`, the period of `β` on the
class `u_*[Σ]`, read with integer chain coefficients, is `∫_Σ u^* β` over `Σ` with its complex
orientation. -/
theorem closedFormHomologyPeriod_homologyClass_eq_integralTopForm
    (β : closedForms I X 2) :
    closedFormHomologyPeriod β ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom C.homologyClass) =
      integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (mpullback 𝓘(ℝ, ℂ) I C.toFun β.val.val) := by
  rw [← areaHom_apply, areaHom_homologyClass]

/-- **Embedded curve classes are curve classes.** For every embedded pseudoholomorphic curve `C`,
its class `[C]`, read with integer coefficients, is a curve class of `J`: the image of an integral
fundamental class under a nonconstant `J`-holomorphic map, on which periods of closed two-forms are
integrals. -/
theorem isCurveClass_homologyClass :
    J.IsCurveClass 𝓘(ℝ, ℂ) ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom C.homologyClass) := by
  -- An injective map out of a Riemann surface, which has two points, is not constant.
  have hnc : ∃ c c', C.toFun c ≠ C.toFun c' := by
    have := ChartedSpace.perfectSpace (H := ℂ) (X := C.carrier)
    have := PerfectSpace.nontrivial C.carrier
    obtain ⟨c, c', hcc'⟩ := exists_pair_ne C.carrier
    exact ⟨c, c', C.injective.ne hcc'⟩
  have hu : C.toContinuousMap = ⟨C.toFun, C.contMDiff.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ by rw [coe_toContinuousMap, ContinuousMap.coe_mk]
  rw [homologyClass_def, hu]
  exact isCurveClass_mapFundamentalClass C.contMDiff C.isPseudoholomorphic hnc

end EmbeddedPseudoholomorphicCurve

variable [T2Space X] [SigmaCompactSpace X] {σ : closedForms I X 2} {A : secondHomology X}
  {r : Set X → Set X → Prop} {s : Set (Set X)}

/-- **Embedded images have positive period.** If the closed two-form `σ` tames `J`, then
`0 < ⟨[σ], [C]⟩` for every embedded pseudoholomorphic image `C`. -/
theorem closedFormHomologyPeriod_embeddedCurveClass_pos (hσ : SmoothTwoForm.Tames σ.val J)
    {S : Set X} (hS : IsEmbeddedPseudoholomorphicImage J S) :
    0 < closedFormHomologyPeriod σ
      ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S)) := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  rw [embeddedCurveClass_range]
  exact C.isCurveClass_homologyClass.closedFormHomologyPeriod_pos hσ

/-- **A positive area for the candidates of the count.** If a closed two-form `σ` tames `J`,
there is an additive map `area : H₂(X; ℤ) → ℝ`, the signed symplectic area, vanishing where the
period of `σ` does, which is positive on the class of every embedded pseudoholomorphic image.
This is the positivity hypothesis of the area statements about the weighted counts of
configurations, such as `TauCeti.configurationCount_zero`. -/
theorem exists_addMonoidHom_forall_pos_embeddedCurveClass (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ area : secondHomology X →+ ℝ,
      (∀ A : secondHomology X,
        closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom A) = 0 →
        area A = 0) ∧
      ∀ S : Set X, IsEmbeddedPseudoholomorphicImage J S → 0 < area (embeddedCurveClass J S) := by
  refine ⟨areaHom σ, fun A hA ↦ ?_, fun S hS ↦ ?_⟩
  · rw [areaHom_apply, hA]
  · rw [areaHom_apply]
    exact closedFormHomologyPeriod_embeddedCurveClass_pos hσ hS

/-- **A class with a multiple carrying an embedded curve is not torsion.** If a closed two-form
`σ` tames `J` and `m • A`, `m : ℤ`, is the class of an embedded pseudoholomorphic image, then the
multiples `n • A`, `n : ℕ`, are pairwise distinct. -/
theorem SmoothTwoForm.Tames.injective_nsmul_of_embeddedCurveClass_eq_zsmul
    (hσ : SmoothTwoForm.Tames σ.val J) {S : Set X} (hS : IsEmbeddedPseudoholomorphicImage J S)
    {m : ℤ} (hcls : embeddedCurveClass J S = m • A) :
    Function.Injective fun n : ℕ ↦ n • A := by
  obtain ⟨area, -, hpos⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  -- A torsion class has area zero, while the class of `S` has positive area.
  refine injective_nsmul_iff_not_isOfFinAddOrder.2 fun h ↦ (hpos S hS).ne' ?_
  rw [hcls, map_zsmul, (area.isOfFinAddOrder h).eq_zero', smul_zero]

/-- **The empty configuration is the only one in class zero.** If a closed two-form tames `J`, a
configuration of embedded pseudoholomorphic images, for any compatibility relation, in class `0`
is empty. -/
theorem compatibleConfigurations_embeddedCurveClass_zero (hσ : SmoothTwoForm.Tames σ.val J)
    (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S) :
    compatibleConfigurations r (embeddedCurveClass J) s 0 = {0} := by
  obtain ⟨area, -, harea⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact compatibleConfigurations_zero fun S hS ↦ harea S (hs S hS)

/-- **Nonzero classes of nonpositive area carry no configuration.** If the closed two-form `σ` tames
`J`, there is no configuration of embedded pseudoholomorphic images, for any compatibility relation,
in a nonzero class of `H₂(X; ℤ)` whose area for `σ` is not positive. -/
theorem compatibleConfigurations_embeddedCurveClass_eq_empty_of_areaHom_nonpos
    (hσ : SmoothTwoForm.Tames σ.val J) (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    (hA : areaHom σ A ≤ 0) (hA₀ : A ≠ 0) :
    compatibleConfigurations r (embeddedCurveClass J) s A = ∅ := by
  have hpos (S : Set X) (hS : S ∈ s) : 0 < areaHom σ (embeddedCurveClass J S) := by
    rw [areaHom_apply]
    exact closedFormHomologyPeriod_embeddedCurveClass_pos hσ (hs S hS)
  exact compatibleConfigurations_eq_empty_of_area_nonpos hpos hA hA₀

/-- **Nonzero torsion classes carry no configuration.** If a closed two-form tames `J`, there is
no configuration of embedded pseudoholomorphic images, for any compatibility relation, in a
nonzero torsion class of `H₂(X; ℤ)`. -/
theorem compatibleConfigurations_embeddedCurveClass_eq_empty_of_isOfFinAddOrder
    (hσ : SmoothTwoForm.Tames σ.val J) (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    compatibleConfigurations r (embeddedCurveClass J) s A = ∅ :=
  compatibleConfigurations_embeddedCurveClass_eq_empty_of_areaHom_nonpos hσ hs
    ((areaHom σ).isOfFinAddOrder hA).eq_zero'.le hA₀

/-- **The only configuration in class zero is the empty one.** If a closed two-form tames `J`,
the empty configuration is the only configuration of embedded pseudoholomorphic curves in the
class `0`. -/
theorem embeddedCurveConfigurations_zero (hσ : SmoothTwoForm.Tames σ.val J) :
    embeddedCurveConfigurations J 0 = {0} := by
  rw [embeddedCurveConfigurations_def]
  exact compatibleConfigurations_embeddedCurveClass_zero hσ fun _ hS ↦ hS

/-- **Nonzero classes of nonpositive area have no configurations.** If the closed two-form `σ` tames
`J`, there is no configuration of embedded pseudoholomorphic curves in a nonzero class whose area
for `σ` is not positive. -/
theorem embeddedCurveConfigurations_eq_empty_of_areaHom_nonpos
    (hσ : SmoothTwoForm.Tames σ.val J) (hA : areaHom σ A ≤ 0) (hA₀ : A ≠ 0) :
    embeddedCurveConfigurations J A = ∅ := by
  rw [embeddedCurveConfigurations_def]
  exact compatibleConfigurations_embeddedCurveClass_eq_empty_of_areaHom_nonpos hσ (fun _ hS ↦ hS)
    hA hA₀

/-- **Nonzero torsion classes have no configurations.** If a closed two-form tames `J`, there is
no configuration of embedded pseudoholomorphic curves in a nonzero class of finite order. -/
theorem embeddedCurveConfigurations_eq_empty_of_isOfFinAddOrder
    (hσ : SmoothTwoForm.Tames σ.val J) (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    embeddedCurveConfigurations J A = ∅ :=
  embeddedCurveConfigurations_eq_empty_of_areaHom_nonpos hσ
    ((areaHom σ).isOfFinAddOrder hA).eq_zero'.le hA₀

section Count

variable {R : Type*} [CommSemiring R] {w : Set X → ℕ → R}

/-- **The count of embedded curves in class zero is `1`.** If a closed two-form tames `J` and the
candidates are embedded pseudoholomorphic images, the weighted count of their configurations in
class `0` is `1`, the weight of the empty configuration, for any compatibility relation and any
weights. -/
theorem configurationCount_embeddedCurveClass_zero (hσ : SmoothTwoForm.Tames σ.val J)
    (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S) :
    configurationCount r (embeddedCurveClass J) w s 0 = 1 := by
  obtain ⟨area, -, hpos⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact configurationCount_zero fun S hS ↦ hpos S (hs S hS)

/-- **The count of embedded curves vanishes in nonzero classes of nonpositive area.** If the closed
two-form `σ` tames `J` and the candidates are embedded pseudoholomorphic images, the weighted count
of their configurations in a nonzero class whose area for `σ` is not positive is `0`. -/
theorem configurationCount_embeddedCurveClass_eq_zero_of_areaHom_nonpos
    (hσ : SmoothTwoForm.Tames σ.val J) (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    (hA : areaHom σ A ≤ 0) (hA₀ : A ≠ 0) :
    configurationCount r (embeddedCurveClass J) w s A = 0 := by
  rw [configurationCount_def,
    compatibleConfigurations_embeddedCurveClass_eq_empty_of_areaHom_nonpos hσ hs hA hA₀,
    finsum_mem_empty]

/-- **The count of embedded curves vanishes in nonzero torsion classes.** If a closed two-form
tames `J` and the candidates are embedded pseudoholomorphic images, the weighted count of their
configurations in a nonzero class of finite order is `0`. -/
theorem configurationCount_embeddedCurveClass_eq_zero_of_isOfFinAddOrder
    (hσ : SmoothTwoForm.Tames σ.val J) (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) :
    configurationCount r (embeddedCurveClass J) w s A = 0 :=
  configurationCount_embeddedCurveClass_eq_zero_of_areaHom_nonpos hσ hs
    ((areaHom σ).isOfFinAddOrder hA).eq_zero'.le hA₀

end Count

end TauCeti
