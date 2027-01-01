/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.StabilizerAction.Invariants
public import TauCeti.Geometry.Symplectic.AtiyahBott.Kuranishi.Symplectic
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi.Equivariant
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.StabilizerAction
import TauCeti.Geometry.Symplectic.AtiyahBott.Harmonic
import TauCeti.Geometry.Symplectic.Invariants
import TauCeti.Geometry.Symplectic.Manifold.SubspaceChart.Restrict

/-!
# The symplectic local model of an orbit-type stratum

Let `P` be a principal `G`-bundle over a closed connected oriented surface `Σ` with a Riemannian
metric, `κ` a symmetric nondegenerate `Ad`-invariant bilinear form on the Lie algebra, and `Θ` a
connection form on `P` with central curvature, for instance a flat one. Its stabilizer `Z_Θ` in the
gauge group acts on Kuranishi's thickening at `Θ` and on the harmonic one-forms `ℋ¹_Θ`, its tangent
space at `0`. The points of the thickening which `Z_Θ` fixes are the connections near `Θ`, in this
gauge, whose stabilizer is not smaller than that of `Θ`.

This file shows that near `0` the fixed points form a symplectic submanifold of the space
`H^s(T^*Σ ⊗ ad P)`, `s > 1`, with tangent space the invariant harmonic one-forms `(ℋ¹_Θ)^{Z_Θ}` at
`0`. By Hodge theory this is the space `H¹_Θ(Σ; ad P)^{Z_Θ}` of invariant cohomology classes. For a
flat connection, the submanifold is the local model of the stratum of the moduli space of flat
connections through the class of `Θ`, as the module
`TauCeti.Geometry.Symplectic.AtiyahBott.ZeroLevelQuotient.Stratum` shows.

The fixed points are a submanifold because Kuranishi's chart, which straightens the thickening onto
`ℋ¹_Θ`, commutes with `Z_Θ` on an invariant neighbourhood of `0`. The Atiyah–Bott form `Ω` is
nondegenerate on `(ℋ¹_Θ)^{Z_Θ}` because `Z_Θ` acts on `ℋ¹_Θ` by a bounded group of maps which
preserve `Ω`; no topology on `Z_Θ` is needed.

## Main definitions

* `TauCeti.AssociatedBundle.sobolevInvariantHarmonicOneForms`: the harmonic one-forms fixed by the
  stabilizer of `Θ`, as a subspace of `H^s`.
* `TauCeti.AssociatedBundle.invariantsEquivSobolevInvariantHarmonicOneForms`: its identification
  with the invariants of `H¹_Θ(ad P)`.
* `TauCeti.AssociatedBundle.KuranishiStratumChart`: the symplectic charts of the fixed points of the
  stabilizer in Kuranishi's thickening.

## Main results

* `eq_zero_of_forall_sobolevInvariantHarmonicOneForms_sobolevAtiyahBottForm_eq_zero`, in the
  namespace `TauCeti.AssociatedBundle`: the Atiyah–Bott form is nondegenerate on the invariant
  harmonic one-forms.
* `sobolevAtiyahBottForm_invariantsEquivSobolevInvariantHarmonicOneForms`, in the namespace
  `TauCeti.AssociatedBundle`: on the invariant classes it is the cup product pairing.
* `TauCeti.AssociatedBundle.nonempty_kuranishiStratumChart`: existence of symplectic charts.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. 134 (1991),
  375–422, §2 (the strata of a reduced space are modelled on the fixed vectors of the isotropy
  group).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  {ι : Type*} [Fintype ι]
  (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (s) in
/-- **The invariant harmonic one-forms** `(ℋ¹_Θ)^{Z_Θ}`: the harmonic `ad(P)`-valued one-forms fixed
by the stabilizer of `Θ` in the gauge group, as a subspace of `H^s(T^*M ⊗ ad P)`. -/
def sobolevInvariantHarmonicOneForms : Submodule ℝ (B.sobolevSpace s) :=
  sobolevHarmonicOneForms hΘ B s ⊓ sobolevStabilizerInvariants hΘ B s

omit [IG.Boundaryless] in
/-- A one-form of class `H^s` is an invariant harmonic one-form if and only if it is harmonic and
fixed by the stabilizer of `Θ`. -/
theorem mem_sobolevInvariantHarmonicOneForms {a : B.sobolevSpace s} :
    a ∈ sobolevInvariantHarmonicOneForms hΘ B s ↔
      a ∈ sobolevHarmonicOneForms hΘ B s ∧ a ∈ sobolevStabilizerInvariants hΘ B s :=
  .rfl

instance : FiniteDimensional ℝ (sobolevInvariantHarmonicOneForms hΘ B s) :=
  Submodule.finiteDimensional_inf_left _ _

/-- The norm of `H^s`; instance search is slow to find it. -/
local instance : NormedAddCommGroup (sobolevHarmonicOneForms hΘ B s) :=
  Submodule.normedAddCommGroup _

/-- The companion for scalar multiplication. -/
local instance : NormedSpace ℝ (sobolevHarmonicOneForms hΘ B s) :=
  Submodule.normedSpace _

/-- The norm of `H^s`; instance search is slow to find it. -/
local instance : NormedAddCommGroup (sobolevInvariantHarmonicOneForms hΘ B s) :=
  Submodule.normedAddCommGroup _

/-- The companion for scalar multiplication. -/
local instance : NormedSpace ℝ (sobolevInvariantHarmonicOneForms hΘ B s) :=
  Submodule.normedSpace _

variable {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

/-- A **symplectic chart of the fixed points of the stabilizer of `Θ` in Kuranishi's thickening**: a
smooth embedding of an open neighbourhood of `0` in the invariant harmonic one-forms in the space
`H^s(T^*Σ ⊗ ad P)`, tangent to the inclusion at `0`, whose range near `0` is the set of points of
the thickening fixed by the stabilizer, together with the symplectic form that is the restriction of
the Atiyah–Bott form. -/
abbrev KuranishiStratumChart (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :=
  SymplecticSubspaceChart (sobolevAtiyahBottForm (P := P) hκ o B hs)
    (sobolevInvariantHarmonicOneForms hΘ B s)
    (sobolevKuranishiThickening hΘ B s ∩ sobolevStabilizerInvariants hΘ B s)

/-! ### The invariant classes in `H¹_Θ(ad P)` -/

section Cohomology

variable [IsIsometricSMul G (AdjointModule IG G)]
  (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)

/-- A class in `H¹_Θ(ad P)` is invariant under the stabilizer of `Θ` if and only if its harmonic
representative is fixed by the stabilizer of `Θ` in `H^s`. -/
theorem ofContMDiffSection_adHarmonicOneFormsEquiv_symm_mem_sobolevStabilizerInvariants_iff
    {c : adCohomologyOne hβ hΘ} :
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection
        ((adHarmonicOneFormsEquiv hβ hΘ hF).symm c : adTensorialForms G P I₀ IG 1)) ∈
      sobolevStabilizerInvariants hΘ B s ↔
        c ∈ (adCohomologyOne.stabilizerRep hβ hΘ).invariants := by
  rw [ofContMDiffSection_mem_sobolevStabilizerInvariants_iff]
  refine ⟨fun h ↦ ?_, fun hc u hu ↦
    gaugePullback_adHarmonicOneFormsEquiv_symm_of_mem_invariants hβ hΘ hF hc hu⟩
  rw [← mk_adHarmonicOneFormsEquiv_symm hβ hΘ hF c,
    adCohomologyOne.mk_mem_invariants_stabilizerRep_iff]
  exact fun u hu ↦ congrArg (adCohomologyOne.mk hβ hΘ) (Subtype.ext (h u hu))

variable (s) in
/-- The map from `H¹_Θ(ad P)` to `H^s` which sends a class to its harmonic representative. -/
private def harmonicRepresentative : adCohomologyOne hβ hΘ →ₗ[ℝ] B.sobolevSpace s :=
  B.ofContMDiffSection s ∘ₗ adTensorialOneFormsEquivSection.toLinearMap ∘ₗ
    Submodule.subtype _ ∘ₗ (adHarmonicOneFormsEquiv hβ hΘ hF).symm.toLinearMap

/-- A class is determined by its harmonic representative in `H^s`. -/
private theorem harmonicRepresentative_injective :
    Injective (harmonicRepresentative hΘ B s hβ hF) :=
  (B.ofContMDiffSection_injective s).comp <| adTensorialOneFormsEquivSection.injective.comp <|
    Subtype.val_injective.comp (adHarmonicOneFormsEquiv hβ hΘ hF).symm.injective

/-- The harmonic representatives of the invariant classes are the invariant harmonic one-forms. -/
private theorem map_harmonicRepresentative_invariants :
    (adCohomologyOne.stabilizerRep hβ hΘ).invariants.map (harmonicRepresentative hΘ B s hβ hF) =
      sobolevInvariantHarmonicOneForms hΘ B s := by
  have hiff (c : adCohomologyOne hβ hΘ) :=
    ofContMDiffSection_adHarmonicOneFormsEquiv_symm_mem_sobolevStabilizerInvariants_iff
      (s := s) hΘ B hβ hF (c := c)
  ext a
  rw [Submodule.mem_map, mem_sobolevInvariantHarmonicOneForms, mem_sobolevHarmonicOneForms]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨_, ((adHarmonicOneFormsEquiv hβ hΘ hF).symm c).property, rfl⟩, (hiff c).2 hc⟩
  · rintro ⟨⟨η, hη, rfl⟩, h⟩
    obtain ⟨c, hc⟩ := (adHarmonicOneFormsEquiv hβ hΘ hF).symm.surjective ⟨η, hη⟩
    obtain rfl : ((adHarmonicOneFormsEquiv hβ hΘ hF).symm c).val = η := congrArg Subtype.val hc
    exact ⟨c, (hiff c).1 h, rfl⟩

variable (s) in
/-- **The invariant classes are the invariant harmonic one-forms.** If `Θ` has central curvature,
taking the harmonic representative identifies the classes in `H¹_Θ(ad P)` which the stabilizer of
`Θ` fixes with the harmonic one-forms which it fixes. -/
def invariantsEquivSobolevInvariantHarmonicOneForms :
    (adCohomologyOne.stabilizerRep hβ hΘ).invariants ≃ₗ[ℝ]
      sobolevInvariantHarmonicOneForms hΘ B s :=
  (Submodule.equivMapOfInjective _ (harmonicRepresentative_injective hΘ B hβ hF) _).trans
    (.ofEq _ _ (map_harmonicRepresentative_invariants hΘ B hβ hF))

/-- The identification sends a class to its harmonic representative. -/
@[simp]
theorem coe_invariantsEquivSobolevInvariantHarmonicOneForms
    (c : (adCohomologyOne.stabilizerRep hβ hΘ).invariants) :
    (invariantsEquivSobolevInvariantHarmonicOneForms hΘ B s hβ hF c : B.sobolevSpace s) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection
        ((adHarmonicOneFormsEquiv hβ hΘ hF).symm c.val : adTensorialForms G P I₀ IG 1)) :=
  (rfl)

/-- Under this identification, the Atiyah–Bott form on the invariant harmonic one-forms is the
pairing `([a], [b]) ↦ ∫_Σ κ(a ∧ b)` on the invariant classes. -/
theorem sobolevAtiyahBottForm_invariantsEquivSobolevInvariantHarmonicOneForms
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (c c' : (adCohomologyOne.stabilizerRep hβ hΘ).invariants) :
    sobolevAtiyahBottForm hκ o B hs
        (invariantsEquivSobolevInvariantHarmonicOneForms hΘ B s hβ hF c)
        (invariantsEquivSobolevInvariantHarmonicOneForms hΘ B s hβ hF c') =
      adCohomologyOne.atiyahBottForm hκ o hβ hκs hΘ c.val c'.val := by
  rw [coe_invariantsEquivSobolevInvariantHarmonicOneForms,
    coe_invariantsEquivSobolevInvariantHarmonicOneForms, sobolevAtiyahBottForm_ofContMDiffSection,
    ← atiyahBottForm_adHarmonicOneFormsEquiv o hΘ hκ hκs hβ hF, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end Cohomology

/-! ### The Atiyah–Bott form on the invariant harmonic one-forms -/

variable [IsIsometricSMul G (AdjointModule IG G)] [PreconnectedSpace M]

include hβ hκs in
/-- **The Atiyah–Bott form is nondegenerate on the invariant harmonic one-forms.** Here `Θ` is a
connection form with central curvature over a closed connected oriented surface, `κ` is symmetric
and nondegenerate, and the inner product of the Lie algebra, which defines harmonic forms, is
`Ad`-invariant. -/
theorem eq_zero_of_forall_sobolevInvariantHarmonicOneForms_sobolevAtiyahBottForm_eq_zero
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (v : sobolevInvariantHarmonicOneForms hΘ B s)
    (hv : ∀ w : sobolevInvariantHarmonicOneForms hΘ B s, sobolevAtiyahBottForm hκ o B hs v w = 0) :
    v = 0 := by
  obtain ⟨D⟩ := nonempty_kuranishiSymplecticChart hΘ B hβ hκ o hκs hs hκ' hF
  obtain ⟨C, hC⟩ := exists_forall_norm_sobolevGaugeTransform_le hΘ B s
  have hlin {u : gaugeGroup G P I₀ IG} (hu : u ∈ gaugeStabilizer Θ) :=
    sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s hu
  have hsm {u : gaugeGroup G P I₀ IG} (hu : u ∈ gaugeStabilizer Θ) :=
    sobolevGaugeTransform_ofContMDiffSection_of_mem_gaugeStabilizer hΘ B s hu
  -- The linear action of the stabilizer of `Θ` on `H^s`.
  let ρ : Representation ℝ (gaugeStabilizer Θ) (B.sobolevSpace s) :=
    { toFun u :=
        { toFun := sobolevGaugeTransform hΘ B s u
          map_add' a b := by simp only [hlin u.property, ContinuousLinearMap.map_add]
          map_smul' c a := by
            simp only [hlin u.property, ContinuousLinearMap.map_smul, RingHom.id_apply] }
      map_one' := LinearMap.ext (sobolevGaugeTransform_one hΘ B s)
      map_mul' u v := LinearMap.ext (sobolevGaugeTransform_mul hΘ B s u v) }
  refine Subtype.ext <| SymplecticForm.eq_zero_of_forall_mem_invariants_apply_eq_zero
    (ρ := ρ) (C := C) (sobolevAtiyahBottForm_self hκ o B hs hκs)
    (fun _ ↦ D.eq_zero_of_forall_apply_eq_zero) (fun u a ha ↦ ?_) (fun u a ha b hb ↦ ?_)
    (fun u a _ ↦ hC u u.property a) v.property.1
    (fun u ↦ (mem_sobolevStabilizerInvariants hΘ B).1 v.property.2 u u.property)
    fun w hw hwρ ↦ hv ⟨w, hw, (mem_sobolevStabilizerInvariants hΘ B).2 fun u hu ↦ hwρ ⟨u, hu⟩⟩
  · obtain ⟨η, hη, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 ha
    exact (mem_sobolevHarmonicOneForms hΘ B).2 ⟨_,
      (gaugePullback_mem_adHarmonicOneForms_iff_of_mem_gaugeStabilizer hΘ _
        (inv_mem u.property)).2 hη, (hsm u.property η).symm⟩
  · obtain ⟨η, -, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 ha
    obtain ⟨ζ, -, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 hb
    refine (congrArg₂ (fun a b ↦ sobolevAtiyahBottForm hκ o B hs a b) (hsm u.property η)
      (hsm u.property ζ)).trans ?_
    rw [sobolevAtiyahBottForm_ofContMDiffSection, atiyahBottForm_gaugePullback]
    exact (sobolevAtiyahBottForm_ofContMDiffSection hκ o B hs η ζ).symm

/-! ### Charts -/

include hβ hκs in
/-- **The fixed points of the stabilizer of `Θ` in Kuranishi's thickening are symplectic near `Θ`.**
Let `Θ` be a connection form with central curvature, for instance a flat one, on a principal bundle
over a closed connected oriented surface, `κ` a symmetric nondegenerate `Ad`-invariant bilinear form
on the Lie algebra, and let the inner product of the Lie algebra be `Ad`-invariant. Then the fixed
points have a chart by invariant harmonic one-forms on which the Atiyah–Bott form is symplectic. -/
theorem nonempty_kuranishiStratumChart (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) :
    Nonempty (KuranishiStratumChart hΘ B hκ o hs) := by
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hsource, -, hequiv, hpre⟩ :=
    exists_openPartialHomeomorph_forall_sobolevGaugeTransform_mem_source hβ hΘ B hF hs
  rw [← sobolevHarmonicOneForms_eq_map_harmonicOneForms hΘ B] at hpre
  obtain ⟨D⟩ := SymplecticSubspaceChart.nonempty_of_openPartialHomeomorph
    (sobolevInvariantHarmonicOneForms hΘ B s) φ (sobolevAtiyahBottForm_self hκ o B hs hκs)
    (eq_zero_of_forall_sobolevInvariantHarmonicOneForms_sobolevAtiyahBottForm_eq_zero hΘ B hβ hκ o
      hκs hs hκ' hF) h0 hφ0 hφ'.hasFDerivAt (hφ.of_le le_top).contDiffOn (hφs.of_le le_top)
  refine ⟨D.restrict φ.open_source h0 (Set.ext fun a ↦ and_congr_right fun ha ↦ ?_)⟩
  have hth : a ∈ sobolevKuranishiThickening hΘ B s ↔ φ a ∈ sobolevHarmonicOneForms hΘ B s :=
    (Set.ext_iff.1 (hpre.trans (Set.ext fun _ ↦ (mem_sobolevKuranishiThickening hΘ B).symm)) a).symm
  rw [Set.mem_preimage, SetLike.mem_coe, mem_sobolevInvariantHarmonicOneForms, Set.mem_inter_iff,
    hth, SetLike.mem_coe, mem_sobolevStabilizerInvariants, mem_sobolevStabilizerInvariants]
  refine and_congr_right fun _ ↦ forall₂_congr fun u hu ↦ ?_
  rw [← hequiv u hu]
  exact φ.injOn.eq_iff (hsource u hu a ha) ha

end TauCeti.AssociatedBundle
