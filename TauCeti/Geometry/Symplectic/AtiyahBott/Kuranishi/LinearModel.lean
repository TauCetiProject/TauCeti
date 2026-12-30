/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi.Equivariant
public import TauCeti.Geometry.Symplectic.AtiyahBott.Kuranishi.Symplectic
public import TauCeti.Geometry.Symplectic.Manifold.SubspaceChart.EquivariantDarboux
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel
import TauCeti.Geometry.Symplectic.AtiyahBott.ZeroLevelQuotient

/-!
# The linear Hamiltonian model of the connections near a central connection

Let `P` be a principal `G`-bundle over a connected closed oriented surface `Σ` with a Riemannian
metric, `κ` a symmetric nondegenerate `Ad`-invariant bilinear form on the Lie algebra `𝔤`, which
also carries an `Ad`-invariant inner product, and `Θ` a connection form on `P` with central
curvature, for instance a flat one. The stabilizer `Z_Θ` of `Θ` in the gauge group acts linearly on
the finite-dimensional space `ℋ¹_Θ` of harmonic one-forms and preserves the Atiyah–Bott form `Ω`,
which is a symplectic form on `ℋ¹_Θ`. This linear action has the quadratic moment map
`⟨m, ξ⟩(a) = ½ Ω(-[a, ξ], a)`, for `ξ` in the Lie algebra of `Z_Θ`, the parallel sections of
`ad(P)`.

This file shows that Kuranishi's thickening at `Θ` is isomorphic near `0` to this linear model, as a
symplectic manifold with an action of `Z_Θ` and a moment map: it has a chart by a convex
`Z_Θ`-invariant neighbourhood of `0` in `ℋ¹_Θ` in which `Z_Θ` acts linearly, the symplectic form is
the constant form `Ω`, and the moment map is the quadratic function above, without terms of higher
order. If moreover the structure group `G` is compact, the smooth connections with the curvature of
`Θ`, near `Θ` and up to gauge equivalence, are the quotient by `Z_Θ` of the cone in `ℋ¹_Θ` defined
by the quadratic equations `m = 0`.

The chart is Kuranishi's chart in equivariant Darboux coordinates. The group `Z_Θ` carries no
topology here: the operators by which it acts on one-forms are uniformly bounded, which is what the
equivariant Darboux theorem needs.

## Main definitions

* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.IsLinearModel`: the charts of the thickening in
  which the action of the stabilizer is linear and the symplectic form is constant.
* `TauCeti.AssociatedBundle.sobolevHarmonicZeroLevel`: the cone in `ℋ¹_Θ` of the zeros of the
  quadratic moment map.

## Main results

* `TauCeti.AssociatedBundle.exists_kuranishiSymplecticChart_isLinearModel`: existence of these
  charts.
* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.IsLinearModel.stabilizerMoment_oneForm_eq`: the
  moment map is exactly quadratic in such a chart.
* `KuranishiSymplecticChart.IsLinearModel.gaugeCurvature_add_oneForm_eq_iff`, in the namespace
  `TauCeti.AssociatedBundle`: the connections with the curvature of `Θ` form a quadratic cone.
* `exists_mem_nhds_forall_isLinearModel_mem_gaugeStabilizer_add_oneForm_iff_and_mem_orbit_iff`, in
  the namespace `TauCeti.AssociatedBundle`: for a compact structure group, in a small linear model,
  stabilizers agree, and gauge equivalence is the orbit relation of the linear action of the
  stabilizer on the cone.
* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.eventually_exists_add_oneForm_mem_orbit`: every
  connection near `Θ` with the curvature of `Θ` is gauge equivalent to one in the chart.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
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

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The norm of `H^s` on the harmonic one-forms; instance search is slow to find it. -/
local instance : NormedAddCommGroup (sobolevHarmonicOneForms hΘ B s) :=
  Submodule.normedAddCommGroup _

/-- The companion for scalar multiplication. -/
local instance : NormedSpace ℝ (sobolevHarmonicOneForms hΘ B s) :=
  Submodule.normedSpace _

variable {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

/-- The **zero level of the quadratic moment map** on the harmonic one-forms: the cone of the
`a ∈ ℋ¹_Θ` with `½ Ω(-[a, ξ], a) = 0` for every parallel section `ξ` of `ad(P)`, that is, for every
element `ξ` of the Lie algebra of the stabilizer of `Θ`. -/
def sobolevHarmonicZeroLevel (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    Set (sobolevHarmonicOneForms hΘ B s) :=
  {a | ∀ ξ : LinearMap.ker (adCovariantDeriv (G := G) (P := P) (IB := I₀) hβ hΘ),
    sobolevStabilizerMoment hκ o B hs ξ a = 0}

-- Not `@[simp]`: the `simpNF` linter cannot simplify the left-hand side, as instance search for
-- `Nonempty` of the kernel of `adCovariantDeriv hβ hΘ`, which `simp` tries on the right-hand side,
-- times out.
/-- Membership in the zero level of the quadratic moment map. -/
theorem mem_sobolevHarmonicZeroLevel {hs : finrank ℝ (CoordinateSpace n) < 2 * s}
    {a : sobolevHarmonicOneForms hΘ B s} : a ∈ sobolevHarmonicZeroLevel hΘ B hβ hκ o hs ↔
      ∀ ξ : LinearMap.ker (adCovariantDeriv (G := G) (P := P) (IB := I₀) hβ hΘ),
        sobolevStabilizerMoment hκ o B hs ξ a = 0 :=
  .rfl

/-- The zero level of the quadratic moment map is a cone. -/
theorem smul_mem_sobolevHarmonicZeroLevel {hs : finrank ℝ (CoordinateSpace n) < 2 * s}
    {a : sobolevHarmonicOneForms hΘ B s} (ha : a ∈ sobolevHarmonicZeroLevel hΘ B hβ hκ o hs)
    (c : ℝ) : c • a ∈ sobolevHarmonicZeroLevel hΘ B hβ hκ o hs := by
  rw [mem_sobolevHarmonicZeroLevel] at ha ⊢
  intro ξ
  rw [Submodule.coe_smul, sobolevStabilizerMoment_smul_right, ha ξ, mul_zero]

/-- Zero is in the zero level of the quadratic moment map. -/
@[simp]
theorem zero_mem_sobolevHarmonicZeroLevel {hs : finrank ℝ (CoordinateSpace n) < 2 * s} :
    0 ∈ sobolevHarmonicZeroLevel hΘ B hβ hκ o hs := by
  rw [mem_sobolevHarmonicZeroLevel]
  intro ξ
  rw [ZeroMemClass.coe_zero, sobolevStabilizerMoment_zero_right]

include hκs in
/-- The linear action of the stabilizer of `Θ` on `ℋ¹_Θ` preserves the zero level of the quadratic
moment map. -/
theorem subrepresentation_apply_mem_sobolevHarmonicZeroLevel
    {hs : finrank ℝ (CoordinateSpace n) < 2 * s} (u : gaugeStabilizer Θ)
    {a : sobolevHarmonicOneForms hΘ B s} (ha : a ∈ sobolevHarmonicZeroLevel hΘ B hβ hκ o hs) :
    (sobolevStabilizerRepresentation hΘ B s).subrepresentation (sobolevHarmonicOneForms hΘ B s)
        (sobolevStabilizerRepresentation_mem_sobolevHarmonicOneForms hΘ B) u a ∈
      sobolevHarmonicZeroLevel hΘ B hβ hκ o hs := by
  rw [mem_sobolevHarmonicZeroLevel] at ha ⊢
  intro ξ
  obtain ⟨η, -, hη⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 a.property
  -- The moment map is equivariant, and `ξ` is the transform of `ξ'` by `u`.
  let ξ' : LinearMap.ker (adCovariantDeriv (G := G) (P := P) (IB := I₀) hβ hΘ) :=
    ⟨_, gaugePullback_mem_ker_adCovariantDeriv_of_mem_gaugeStabilizer hβ hΘ u.property ξ.property⟩
  have hξ : gaugePullback (u : gaugeGroup G P I₀ IG)⁻¹ ξ'.val = ξ.val := by
    rw [← LinearMap.comp_apply, ← gaugePullback_mul, mul_inv_cancel, gaugePullback_one,
      LinearMap.id_apply]
  have h := stabilizerMoment_gaugePullback_of_mem_gaugeStabilizer hβ hΘ hκ o hκs
    (inv_mem u.property) η ξ'
  rw [← sobolevStabilizerMoment_ofContMDiffSection hκ o B hs hβ hΘ hκs ξ' η, hη, ha ξ'] at h
  rw [ContRepresentation.coe_subrepresentation_apply, sobolevStabilizerRepresentation_apply, ← hη,
    sobolevGaugeTransform_ofContMDiffSection,
    gaugeTransform_eq_gaugePullback_inv_of_mem_gaugeStabilizer hΘ u.property,
    sobolevStabilizerMoment_ofContMDiffSection hκ o B hs hβ hΘ hκs, ← h]
  exact congrArg _ (Subtype.ext hξ.symm)

namespace KuranishiSymplecticChart

variable {hΘ B hκ o} {hs : finrank ℝ (CoordinateSpace n) < 2 * s}

/-- A symplectic chart of Kuranishi's thickening at `Θ` by harmonic one-forms is a **linear model**
if its domain is a convex neighbourhood of `0` in `ℋ¹_Θ` invariant under the stabilizer `Z_Θ` of
`Θ`, the chart is equivariant for the linear action of `Z_Θ` on `ℋ¹_Θ`, and its symplectic form is
the constant form on `ℋ¹_Θ` given by the Atiyah–Bott form. -/
abbrev IsLinearModel (D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs) : Prop :=
  SymplecticSubspaceChart.IsEquivariantDarboux D (sobolevStabilizerRepresentation hΘ B s)
    (sobolevStabilizerRepresentation_mem_sobolevHarmonicOneForms hΘ B)

end KuranishiSymplecticChart

include hβ in
/-- Kuranishi's chart on an invariant neighbourhood, for the representation of the stabilizer. -/
private theorem exists_openPartialHomeomorph_sobolevStabilizerRepresentation [PreconnectedSpace M]
    [IsIsometricSMul G (AdjointModule IG G)] (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) :
    ∃ φ : OpenPartialHomeomorph (B.sobolevSpace s) (B.sobolevSpace s),
      φ ⁻¹' sobolevHarmonicOneForms hΘ B s = sobolevKuranishiThickening hΘ B s ∧
      0 ∈ φ.source ∧ φ 0 = 0 ∧ HasFDerivAt φ (.id ℝ (B.sobolevSpace s)) 0 ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ u, ∀ a ∈ φ.source, sobolevStabilizerRepresentation hΘ B s u a ∈ φ.source) ∧
      ∀ u, ∀ a ∈ φ.source, φ (sobolevStabilizerRepresentation hΘ B s u a) =
        sobolevStabilizerRepresentation hΘ B s u (φ a) := by
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hsource, -, hφu, hpre⟩ :=
    exists_openPartialHomeomorph_forall_sobolevGaugeTransform_mem_source hβ hΘ B hF hs
  rw [← sobolevHarmonicOneForms_eq_map_harmonicOneForms hΘ B] at hpre
  simp only [sobolevStabilizerRepresentation_apply]
  exact ⟨φ, hpre.trans (Set.ext fun _ ↦ (mem_sobolevKuranishiThickening hΘ B).symm), h0, hφ0,
    hφ'.hasFDerivAt, (hφ.of_le le_top).contDiffOn, hφs.of_le le_top,
    fun u ↦ hsource u u.property, fun u a _ ↦ hφu u u.property a⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- The representation of the stabilizer on `H^s` preserves the Atiyah–Bott form. -/
private theorem sobolevAtiyahBottForm_sobolevStabilizerRepresentation
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (u : gaugeStabilizer Θ) (a b : B.sobolevSpace s) :
    sobolevAtiyahBottForm hκ o B hs (sobolevStabilizerRepresentation hΘ B s u a)
      (sobolevStabilizerRepresentation hΘ B s u b) = sobolevAtiyahBottForm hκ o B hs a b := by
  rw [sobolevStabilizerRepresentation_apply, sobolevStabilizerRepresentation_apply]
  exact sobolevAtiyahBottForm_sobolevGaugeTransform hκ o B hs hΘ u.property a b

include hβ hκs in
/-- **The linear Hamiltonian model of Kuranishi's thickening.** Let `Θ` be a connection form with
central curvature on a principal bundle over a connected closed oriented surface, `κ` a symmetric
nondegenerate `Ad`-invariant bilinear form on the Lie algebra, and let the inner product of the Lie
algebra be `Ad`-invariant. Then the thickening at `Θ` has a chart, with range in a given
neighbourhood `N` of `0`, that is a linear model: the stabilizer of `Θ` acts by linear symplectic
maps of the harmonic one-forms and the symplectic form is constant. -/
theorem exists_kuranishiSymplecticChart_isLinearModel [PreconnectedSpace M]
    [IsIsometricSMul G (AdjointModule IG G)] (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    {N : Set (B.sobolevSpace s)} (hN : N ∈ 𝓝 0) :
    ∃ D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs, D.IsLinearModel ∧ range D ⊆ N := by
  obtain ⟨φ, hS, h0, hφ0, hφ', hφ, hφs, hsource, hφu⟩ :=
    exists_openPartialHomeomorph_sobolevStabilizerRepresentation hΘ B hβ hs hF
  have hnd := eq_zero_of_forall_sobolevAtiyahBottForm_eq_zero hΘ B hκ o hκs hs hκ'
  exact SymplecticSubspaceChart.exists_isEquivariantDarboux_of_openPartialHomeomorph
    (Ω := sobolevAtiyahBottForm hκ o B hs) (ℋ := sobolevHarmonicOneForms hΘ B s)
    (ρ := sobolevStabilizerRepresentation hΘ B s) φ hS
    (sobolevAtiyahBottForm_self hκ o B hs hκs) hnd h0 hφ0 hφ' hφ hφs
    (sobolevStabilizerRepresentation_mem_sobolevHarmonicOneForms hΘ B)
    (ContRepresentation.isBounded_range_subrepresentation
      (isBounded_range_sobolevStabilizerRepresentation hΘ B s))
    (sobolevAtiyahBottForm_sobolevStabilizerRepresentation hΘ B hκ o hs) hsource hφu hN

namespace KuranishiSymplecticChart.IsLinearModel

variable {hΘ B hκ o} {hs : finrank ℝ (CoordinateSpace n) < 2 * s}
  {D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs}

/-- **The moment map is quadratic in a linear model.** For a parallel section `ξ`, the component
`⟨m, ξ⟩` of the moment map of the stabilizer of `Θ`, at the point of the chart with the coordinate
`y ∈ ℋ¹_Θ`, is `½ Ω(-[y, ξ], y)`. -/
theorem stabilizerMoment_oneForm_eq (hD : D.IsLinearModel) (y : D.source)
    (ξ : LinearMap.ker (adCovariantDeriv (G := G) (P := P) (IB := I₀) hβ hΘ)) :
    stabilizerMoment hβ hΘ hκ o hκs (D.oneForm y) ξ = sobolevStabilizerMoment hκ o B hs ξ y := by
  rw [stabilizerMoment_oneForm]
  obtain ⟨c, hc0, hc⟩ := exists_hasDerivAt_sobolevStabilizerRepresentation hΘ B hβ hs
    (LinearMap.mem_ker.1 ξ.property)
  refine hD.comp_apply_eq (hasFDerivAt_sobolevStabilizerMoment hκ o B hs ξ) hc0 (fun a ha ↦ ?_) y
  -- The points of the thickening and the harmonic one-forms are smooth.
  obtain ⟨η, rfl⟩ : ∃ η : adTensorialForms G P I₀ IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a := by
    rcases ha with ha | ha
    · obtain ⟨τ, -, rfl⟩ := (mem_sobolevKuranishiThickening hΘ B).1 ha
      exact ⟨adTensorialOneFormsEquivSection.symm τ, by rw [LinearEquiv.apply_symm_apply]⟩
    · obtain ⟨η, -, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 ha
      exact ⟨η, rfl⟩
  exact hc η

include hκs in
/-- **The connections with the curvature of `Θ` form a quadratic cone in a linear model.** Let `Θ`
have central curvature, and let `κ` be symmetric and nondegenerate. The connection at the point of
the chart with the coordinate `y ∈ ℋ¹_Θ` has the curvature of `Θ` if and only if `y` is in the zero
level of the quadratic moment map: `½ Ω(-[y, ξ], y) = 0` for every parallel section `ξ`. -/
theorem gaugeCurvature_add_oneForm_eq_iff [IsIsometricSMul G (AdjointModule IG G)]
    (hD : D.IsLinearModel) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) (y : D.source) :
    gaugeCurvature β (Θ + (D.oneForm y).val) = gaugeCurvature β Θ ↔
      (y : sobolevHarmonicOneForms hΘ B s) ∈ sobolevHarmonicZeroLevel hΘ B hβ hκ o hs := by
  rw [mem_sobolevHarmonicZeroLevel, ← stabilizerMoment_oneForm_eq_zero_iff hβ hκs D hκ' hF y,
    LinearMap.ext_iff]
  simp only [hD.stabilizerMoment_oneForm_eq hβ hκs, LinearMap.zero_apply]

/-- **The gauge action of the stabilizer in a linear model.** An element `u` of the stabilizer of
`Θ` carries the connection at the point with the coordinate `y ∈ ℋ¹_Θ` to that at the point with the
coordinate `y'` if and only if the linear action of `u` on `ℋ¹_Θ` carries `y` to `y'`. -/
theorem smul_add_oneForm_eq_iff (hD : D.IsLinearModel) {u : gaugeGroup G P I₀ IG}
    (hu : u ∈ gaugeStabilizer Θ) (y y' : D.source) :
    u • (Θ + (D.oneForm y).val) = Θ + (D.oneForm y').val ↔
      sobolevGaugeTransform hΘ B s u y = y' := by
  let z : D.source := ⟨_, hD.apply_mem_source ⟨u, hu⟩ y.property⟩
  have hz : ((z : sobolevHarmonicOneForms hΘ B s) : B.sobolevSpace s) =
      sobolevGaugeTransform hΘ B s u y :=
    (ContRepresentation.coe_subrepresentation_apply _ _).trans
      (sobolevStabilizerRepresentation_apply hΘ B s _ _)
  have h : D.oneForm z = gaugeTransform hΘ u (D.oneForm y) := by
    rw [oneForm_eq_iff, ← sobolevGaugeTransform_ofContMDiffSection, ofContMDiffSection_oneForm]
    exact (hD.map_apply ⟨u, hu⟩ y.property).trans
      (sobolevStabilizerRepresentation_apply hΘ B s _ _)
  rw [← add_coe_gaugeTransform hΘ, ← h, add_right_inj, ← Subtype.ext_iff,
    D.oneForm_injective.eq_iff, ← hz, ← Subtype.ext_iff, ← Subtype.ext_iff]

/-- The stabilizer of the connection at a point of a linear model, if it is contained in the
stabilizer of `Θ`. -/
private theorem mem_gaugeStabilizer_add_oneForm_iff (hD : D.IsLinearModel) {y : D.source}
    (h : gaugeStabilizer (Θ + (D.oneForm y).val) ≤ gaugeStabilizer Θ) (u : gaugeGroup G P I₀ IG) :
    u ∈ gaugeStabilizer (Θ + (D.oneForm y).val) ↔
      u ∈ gaugeStabilizer Θ ∧ sobolevGaugeTransform hΘ B s u y = y := by
  have key (hu : u ∈ gaugeStabilizer Θ) : u ∈ gaugeStabilizer (Θ + (D.oneForm y).val) ↔
      sobolevGaugeTransform hΘ B s u y = y := by
    rw [← hD.smul_add_oneForm_eq_iff hu y y, ← stabilizer_eq_gaugeStabilizer,
      MulAction.mem_stabilizer_iff]
  exact ⟨fun hu ↦ ⟨h hu, (key (h hu)).1 hu⟩, fun hu ↦ (key hu.1).2 hu.2⟩

/-- The orbits of the stabilizer of `Θ` on the one-forms at the points of a linear model are its
orbits for the linear action. -/
private theorem oneForm_mem_orbit_gaugeStabilizer_iff (hD : D.IsLinearModel) (y y' : D.source) :
    (D.oneForm y').val ∈ MulAction.orbit (gaugeStabilizer Θ) (D.oneForm y).val ↔
      ∃ u ∈ gaugeStabilizer Θ, sobolevGaugeTransform hΘ B s u y = y' := by
  rw [MulAction.mem_orbit_iff, Subtype.exists]
  simp only [← exists_prop]
  refine exists_congr fun u ↦ exists_congr fun hu ↦ ?_
  have hu' : u • Θ = Θ := by
    rwa [← MulAction.mem_stabilizer_iff, stabilizer_eq_gaugeStabilizer]
  rw [← hD.smul_add_oneForm_eq_iff hu y y', smul_add, hu', add_right_inj, Subgroup.mk_smul]

end KuranishiSymplecticChart.IsLinearModel

include hβ hκs in
/-- **The charts of the thickening are complete up to gauge transformations.** Let `Θ` have central
curvature and `κ` be symmetric and nondegenerate. Every smooth connection `Θ + ζ` with the curvature
of `Θ`, and `ζ` small in `H^s`, is gauge equivalent to the connection at a point of the chart, which
has the curvature of `Θ`. -/
theorem KuranishiSymplecticChart.eventually_exists_add_oneForm_mem_orbit
    [IsIsometricSMul G (AdjointModule IG G)] {hs : finrank ℝ (CoordinateSpace n) < 2 * s}
    (D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) :
    ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms G P I₀ IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
      gaugeCurvature β (Θ + ζ.val) = gaugeCurvature β Θ →
      ∃ y : D.source, gaugeCurvature β (Θ + (D.oneForm y).val) = gaugeCurvature β Θ ∧
        Θ + (D.oneForm y).val ∈ MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + ζ.val) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨V, hV, hDV⟩ := D.exists_range_eq
  filter_upwards [eventually_exists_mem_orbit_gaugeGroup_and_smoothFormalAdjoint_eq_zero hβ hΘ hF
    B hs hV] with a ha ζ hζa hζ
  obtain ⟨η, hηV, hη, hηF, horb⟩ := ha ζ hζa hζ
  have hηK := ((smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff_stabilizerMoment hβ hΘ
    hκ o hκs hκ' hF η).1 ⟨hη, hηF⟩).1
  obtain ⟨y, hy⟩ :=
    hDV.ge ⟨hηV, (ofContMDiffSection_mem_sobolevKuranishiThickening_iff hΘ B).2 hηK⟩
  obtain rfl : D.oneForm y = η := (D.oneForm_eq_iff y η).2 hy
  exact ⟨y, hηF, horb⟩

include hβ hκs in
/-- **Gauge equivalence in a small linear model.** Let `Θ` be a connection form with central
curvature on a principal bundle with compact structure group over a closed oriented surface, and let
`κ` be symmetric and nondegenerate. There is a neighbourhood `U` of `0` in `H^s` such that, for
every linear model `D` with range in `U` and all `y`, `y'` in its domain and in the zero level of
the quadratic moment map of the stabilizer `Z_Θ` of `Θ`,

* the stabilizer in the gauge group of the connection at `y` is the stabilizer of `y` for the linear
  action of `Z_Θ` on `ℋ¹_Θ`;
* the connections at `y` and `y'` are gauge equivalent if and only if `y` and `y'` are in the same
  orbit of `Z_Θ`. -/
theorem exists_mem_nhds_forall_isLinearModel_mem_gaugeStabilizer_add_oneForm_iff_and_mem_orbit_iff
    [CompactSpace G] [IsIsometricSMul G (AdjointModule IG G)]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) :
    ∃ U ∈ 𝓝 (0 : B.sobolevSpace s), ∀ D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs,
      D.IsLinearModel → range D ⊆ U →
      ∀ y : D.source, (y : sobolevHarmonicOneForms hΘ B s) ∈
        sobolevHarmonicZeroLevel hΘ B hβ hκ o hs →
      (∀ u : gaugeGroup G P I₀ IG, u ∈ gaugeStabilizer (Θ + (D.oneForm y).val) ↔
        u ∈ gaugeStabilizer Θ ∧ sobolevGaugeTransform hΘ B s u y = y) ∧
      ∀ y' : D.source, (y' : sobolevHarmonicOneForms hΘ B s) ∈
          sobolevHarmonicZeroLevel hΘ B hβ hκ o hs →
        (Θ + (D.oneForm y').val ∈
            MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + (D.oneForm y).val) ↔
          ∃ u ∈ gaugeStabilizer Θ, sobolevGaugeTransform hΘ B s u y = y') := by
  obtain ⟨U, hU, hstab, horb, -, -⟩ :=
    exists_mem_nhds_gaugeStabilizer_add_eq_and_mem_orbit_iff_of_stabilizerMoment_eq_zero hβ hΘ hκ o
      hκs hκ' hF B hs
  refine ⟨U, hU, fun D hD hDU y hy ↦ ?_⟩
  -- The one-forms at the points of the zero level satisfy the conditions of the general comparison.
  have hZ (y : D.source) (hy : (y : sobolevHarmonicOneForms hΘ B s) ∈
      sobolevHarmonicZeroLevel hΘ B hβ hκ o hs) := And.intro
    ((D.ofContMDiffSection_oneForm y).symm ▸ hDU ⟨y, rfl⟩ :
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection (D.oneForm y)) ∈ U)
    (And.intro (D.oneForm_mem_kuranishiThickening y)
      ((D.stabilizerMoment_oneForm_eq_zero_iff hβ hκs hκ' hF y).2
        ((hD.gaugeCurvature_add_oneForm_eq_iff hβ hκs hκ' hF y).2 hy)))
  exact ⟨hD.mem_gaugeStabilizer_add_oneForm_iff ((hstab _ (hZ y hy)).le.trans inf_le_left),
    fun y' hy' ↦ (horb _ (hZ y hy) _ (hZ y' hy')).trans
      (hD.oneForm_mem_orbit_gaugeStabilizer_iff y y')⟩

end TauCeti.AssociatedBundle
