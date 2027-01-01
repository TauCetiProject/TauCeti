/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi.Invariants
public import TauCeti.Geometry.Symplectic.AtiyahBott.Kuranishi.Symplectic
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi.Equivariant
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.StabilizerAction
import TauCeti.Geometry.Symplectic.AtiyahBott.Harmonic
import TauCeti.Geometry.Symplectic.Invariants
import TauCeti.Geometry.Symplectic.Manifold.SubspaceChart.Restrict
import TauCeti.RepresentationTheory.Continuous.Basic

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
`0`. By Hodge theory this is the space `H¹_Θ(Σ; ad P)^{Z_Θ}` of invariant cohomology classes
(`TauCeti.AssociatedBundle.invariantsEquivSobolevInvariantHarmonicOneForms`). For a flat connection,
the submanifold is the local model of the stratum of the moduli space of flat connections through
the class of `Θ`, as the module
`TauCeti.Geometry.Symplectic.AtiyahBott.ZeroLevelQuotient.Stratum` shows.

The fixed points are a submanifold because Kuranishi's chart, which straightens the thickening onto
`ℋ¹_Θ`, commutes with `Z_Θ` on an invariant neighbourhood of `0`. The Atiyah–Bott form `Ω` is
nondegenerate on `(ℋ¹_Θ)^{Z_Θ}` because `Z_Θ` acts on `ℋ¹_Θ` by a bounded group of maps which
preserve `Ω`; no topology on `Z_Θ` is needed.

## Main definitions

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

/-! ### The Atiyah–Bott form on the invariant classes in `H¹_Θ(ad P)` -/

section Cohomology

variable [IsIsometricSMul G (AdjointModule IG G)]
  (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)

/-- Under the identification of the invariant classes in `H¹_Θ(ad P)` with their harmonic
representatives, the Atiyah–Bott form on the invariant harmonic one-forms is the pairing
`([a], [b]) ↦ ∫_Σ κ(a ∧ b)` on the invariant classes. -/
theorem sobolevAtiyahBottForm_invariantsEquivSobolevInvariantHarmonicOneForms
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (c c' : (adCohomologyOne.stabilizerRep hβ hΘ).invariants) :
    sobolevAtiyahBottForm hκ o B hs
        (invariantsEquivSobolevInvariantHarmonicOneForms hΘ B s hβ hF c)
        (invariantsEquivSobolevInvariantHarmonicOneForms hΘ B s hβ hF c') =
      adCohomologyOne.atiyahBottForm hκ o hβ hκs hΘ c.val c'.val := by
  rw [coe_invariantsEquivSobolevInvariantHarmonicOneForms_apply,
    coe_invariantsEquivSobolevInvariantHarmonicOneForms_apply,
    sobolevAtiyahBottForm_ofContMDiffSection,
    ← atiyahBottForm_adHarmonicOneFormsEquiv o hΘ hκ hκs hβ hF, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end Cohomology

/-! ### The Atiyah–Bott form on the invariant harmonic one-forms -/

variable [IsIsometricSMul G (AdjointModule IG G)] [PreconnectedSpace M]

/-- Let `Ω` be a bilinear form on `H^s` which is alternating and nondegenerate on the harmonic
one-forms and whose restriction to the smooth one-forms the stabilizer of `Θ` preserves. Then `Ω`
is nondegenerate on the invariant harmonic one-forms, since the stabilizer acts on the harmonic
one-forms by uniformly bounded operators. -/
private theorem eq_zero_of_forall_mem_sobolevInvariantHarmonicOneForms_apply_eq_zero
    {Ω : LinearMap.BilinForm ℝ (B.sobolevSpace s)}
    (hΩ : ∀ a ∈ sobolevHarmonicOneForms hΘ B s, Ω a a = 0)
    (hnd : ∀ a ∈ sobolevHarmonicOneForms hΘ B s,
      (∀ b ∈ sobolevHarmonicOneForms hΘ B s, Ω a b = 0) → a = 0)
    (hinv : ∀ u ∈ gaugeStabilizer Θ, ∀ η ζ : adTensorialForms G P I₀ IG 1,
      Ω (B.ofContMDiffSection s (adTensorialOneFormsEquivSection (gaugePullback u η)))
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection (gaugePullback u ζ))) =
        Ω (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ)))
    {a : B.sobolevSpace s} (ha : a ∈ sobolevInvariantHarmonicOneForms hΘ B s)
    (h : ∀ b ∈ sobolevInvariantHarmonicOneForms hΘ B s, Ω a b = 0) : a = 0 := by
  obtain ⟨ha₁, ha₂⟩ := (mem_sobolevInvariantHarmonicOneForms hΘ B).1 ha
  obtain ⟨C, hC⟩ := exists_forall_norm_sobolevGaugeTransform_le hΘ B s
  have hρ (u : gaugeStabilizer Θ) (b : B.sobolevSpace s) :
      ((sobolevStabilizerRepresentation hΘ B s).toRepresentation :
          Representation ℝ (gaugeStabilizer Θ) (B.sobolevSpace s)) u b =
        sobolevGaugeTransform hΘ B s u b := by
    rw [ContRepresentation.toRepresentation_apply, sobolevStabilizerRepresentation_apply]
  have hsm (u : gaugeStabilizer Θ) (η : adTensorialForms G P I₀ IG 1) :=
    (hρ u _).trans
      (sobolevGaugeTransform_ofContMDiffSection_of_mem_gaugeStabilizer hΘ B s u.property η)
  refine SymplecticForm.eq_zero_of_forall_mem_invariants_apply_eq_zero (C := C)
    (ρ := (sobolevStabilizerRepresentation hΘ B s).toRepresentation) hΩ hnd
    (fun u b hb ↦ ?_) (fun u b hb c hc ↦ ?_)
    (fun u b _ ↦ (congrArg norm (hρ u b)).trans_le (hC u u.property b)) ha₁
    ((Representation.mem_invariants _ a).2 fun u ↦
      (hρ u a).trans ((mem_sobolevStabilizerInvariants hΘ B).1 ha₂ u u.property))
    fun b hb hbρ ↦ h b ((mem_sobolevInvariantHarmonicOneForms hΘ B).2
      ⟨hb, (mem_sobolevStabilizerInvariants hΘ B).2 fun u hu ↦
        (hρ ⟨u, hu⟩ b).symm.trans ((Representation.mem_invariants _ b).1 hbρ ⟨u, hu⟩)⟩)
  · obtain ⟨η, hη, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 hb
    exact (mem_sobolevHarmonicOneForms hΘ B).2 ⟨_,
      (gaugePullback_mem_adHarmonicOneForms_iff_of_mem_gaugeStabilizer hΘ _
        (inv_mem u.property)).2 hη, (hsm u η).symm⟩
  · obtain ⟨η, -, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 hb
    obtain ⟨ζ, -, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 hc
    exact (congrArg₂ (fun a b ↦ Ω a b) (hsm u η) (hsm u ζ)).trans
      (hinv _ (inv_mem u.property) η ζ)

include hκs in
/-- **The Atiyah–Bott form is nondegenerate on the invariant harmonic one-forms.** Here `Θ` is a
connection form on a principal bundle over a closed connected oriented surface, `κ` is symmetric
and nondegenerate, and the inner product of the Lie algebra, which defines harmonic forms, is
`Ad`-invariant. -/
theorem eq_zero_of_forall_sobolevInvariantHarmonicOneForms_sobolevAtiyahBottForm_eq_zero
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (v : sobolevInvariantHarmonicOneForms hΘ B s)
    (hv : ∀ w : sobolevInvariantHarmonicOneForms hΘ B s, sobolevAtiyahBottForm hκ o B hs v w = 0) :
    v = 0 := by
  -- The bilinear form `toBilinForm` of the continuous form evaluates as it, by
  -- `ContinuousLinearMap.toBilinForm_apply`, which holds by `rfl`.
  refine Subtype.ext <| eq_zero_of_forall_mem_sobolevInvariantHarmonicOneForms_apply_eq_zero hΘ B
    (Ω := (sobolevAtiyahBottForm hκ o B hs).toBilinForm)
    (fun a _ ↦ sobolevAtiyahBottForm_self hκ o B hs hκs a) (fun a ha h ↦ congrArg Subtype.val <|
      eq_zero_of_forall_sobolevHarmonicOneForms_sobolevAtiyahBottForm_eq_zero hΘ B hκ o hκs hs hκ'
        ⟨a, ha⟩ fun w ↦ h w w.property) (fun u _ η ζ ↦ ?_) v.property fun w hw ↦ hv ⟨w, hw⟩
  exact (sobolevAtiyahBottForm_ofContMDiffSection hκ o B hs _ _).trans <|
    (atiyahBottForm_gaugePullback ..).trans
      (sobolevAtiyahBottForm_ofContMDiffSection hκ o B hs η ζ).symm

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
    (eq_zero_of_forall_sobolevInvariantHarmonicOneForms_sobolevAtiyahBottForm_eq_zero hΘ B hκ o
      hκs hs hκ') h0 hφ0 hφ'.hasFDerivAt (hφ.of_le le_top).contDiffOn (hφs.of_le le_top)
  refine ⟨D.restrict φ.open_source h0 (Set.ext fun a ↦ and_congr_right fun ha ↦ ?_)⟩
  have hth : a ∈ sobolevKuranishiThickening hΘ B s ↔ φ a ∈ sobolevHarmonicOneForms hΘ B s :=
    (Set.ext_iff.1 (hpre.trans (Set.ext fun _ ↦ (mem_sobolevKuranishiThickening hΘ B).symm)) a).symm
  rw [Set.mem_preimage, SetLike.mem_coe, mem_sobolevInvariantHarmonicOneForms, Set.mem_inter_iff,
    hth, SetLike.mem_coe, mem_sobolevStabilizerInvariants, mem_sobolevStabilizerInvariants]
  refine and_congr_right fun _ ↦ forall₂_congr fun u hu ↦ ?_
  rw [← hequiv u hu]
  exact φ.injOn.eq_iff (hsource u hu a ha) ha

end TauCeti.AssociatedBundle
