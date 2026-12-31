/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AtiyahBott.Kuranishi
public import TauCeti.Geometry.Symplectic.AtiyahBott.Sobolev
public import TauCeti.Geometry.Symplectic.Manifold.SubspaceChart
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel
import TauCeti.Geometry.Symplectic.AtiyahBott.Harmonic

/-!
# The symplectic structure and the moment map on Kuranishi's thickening

Let `P` be a principal `G`-bundle over a closed oriented surface `Σ` with a Riemannian metric, `κ` a
symmetric nondegenerate `Ad`-invariant bilinear form on the Lie algebra `𝔤`, and `Θ` a connection
form on `P` with central curvature, for instance a flat one. Let `𝔤` also carry an `Ad`-invariant
inner product. It is auxiliary and need not be related to `κ`: with the metric of `Σ`, it defines
the adjoint `d_Θ^*`. Kuranishi's thickening is the set of one-forms `η` with `d_Θ^* η = 0` and
`d_Θ^* (F_{Θ + η} - F_Θ) = 0`. Near `0` it is a submanifold of the space `H^s(T^*Σ ⊗ ad P)`, for
`s > 1`, with tangent space the harmonic one-forms `ℋ¹_Θ` at `0`. This file constructs the
finite-dimensional symplectic local model of the space of connections near `Θ`:

* the Atiyah–Bott form `Ω(a, b) = ∫_Σ κ(a ∧ b)` restricts to a symplectic form on the thickening
  near `0`, which at `0` is the pairing of harmonic one-forms;
* the infinitesimal action `η ↦ -d_{Θ + η} ξ` of a parallel section `ξ` of `ad(P)`, an element of
  the Lie algebra of the stabilizer of `Θ`, is tangent to the thickening, and there it is the
  Hamiltonian vector field of the component `⟨m, ξ⟩` of the moment map of the stabilizer;
* the zero level of the moment map consists of the connections with the curvature of `Θ`.

The symplectic form is closed since `Ω` does not depend on the connection, and it is nondegenerate
near `0` since it is nondegenerate on `ℋ¹_Θ`, by Hodge theory and Poincaré duality. The
infinitesimal action is tangent to the thickening since the stabilizer preserves it: the orbits of
its one-parameter groups are differentiable curves in `H^s`.

## Main definitions

* `TauCeti.AssociatedBundle.KuranishiSymplecticChart`: the symplectic charts of the thickening.
* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.oneForm`: the one-form at a point of a chart.

## Main results

* `TauCeti.AssociatedBundle.nonempty_kuranishiSymplecticChart`: existence of symplectic charts.
* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.hamiltonianVelocity_stabilizerMoment_oneForm`:
  the moment map equation on the thickening.
* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.stabilizerMoment_oneForm_eq_zero_iff`: the zero
  level of the moment map.
* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.eventually_exists_add_oneForm_mem_orbit`: every
  smooth connection near `Θ` with the curvature of `Θ` is gauge equivalent to one in the chart.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §9.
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
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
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

/- The quadratic term `(a, b) ↦ ½ [a ∧ b]` of the curvature, on `ad(P)`-valued one-forms. -/
local notation "Q₀" => wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀)

/-- The norm of `H^s` on the harmonic one-forms; instance search is slow to find it. -/
local instance : NormedAddCommGroup (sobolevHarmonicOneForms hΘ B s) :=
  Submodule.normedAddCommGroup _

/-- The companion for scalar multiplication. -/
local instance : NormedSpace ℝ (sobolevHarmonicOneForms hΘ B s) :=
  Submodule.normedSpace _

variable [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

include hκs in
/-- **The Atiyah–Bott form is nondegenerate on the harmonic one-forms** `ℋ¹_Θ` in `H^s`, for a
symmetric nondegenerate `κ`. -/
theorem eq_zero_of_forall_sobolevHarmonicOneForms_sobolevAtiyahBottForm_eq_zero
    [IsIsometricSMul G (AdjointModule IG G)] (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (v : sobolevHarmonicOneForms hΘ B s)
    (hv : ∀ w : sobolevHarmonicOneForms hΘ B s, sobolevAtiyahBottForm hκ o B hs v w = 0) :
    v = 0 := by
  obtain ⟨v, hv'⟩ := v
  obtain ⟨η, hη, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 hv'
  have h := (nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms (P := P) o hΘ hκ hκs
    hκ').1 ⟨η, hη⟩ fun η' ↦ by
      simpa using hv ⟨_, (mem_sobolevHarmonicOneForms hΘ B).2 ⟨η', η'.property, rfl⟩⟩
  have h0 : η = 0 := congrArg Subtype.val h
  exact Subtype.ext (by simp only [h0, LinearEquiv.map_zero, LinearMap.map_zero,
    ZeroMemClass.coe_zero])

/-- A **symplectic chart of Kuranishi's thickening** at a connection form `Θ`: a smooth embedding of
an open neighbourhood of `0` in the harmonic one-forms `ℋ¹_Θ` in the space `H^s(T^*Σ ⊗ ad P)`,
tangent to the inclusion at `0`, whose range is the thickening near `0`, together with the
symplectic form that is the restriction of the Atiyah–Bott form. -/
abbrev KuranishiSymplecticChart (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :=
  SymplecticSubspaceChart (sobolevAtiyahBottForm (P := P) hκ o B hs)
    (sobolevHarmonicOneForms hΘ B s) (sobolevKuranishiThickening hΘ B s)

include hβ hκs in
/-- **Kuranishi's thickening is symplectic near `Θ`.** Let `Θ` be a connection form with central
curvature, for instance a flat one, on a principal bundle over a closed oriented surface, and let
`κ` be a symmetric nondegenerate `Ad`-invariant bilinear form on the Lie algebra `𝔤`. Suppose that
the inner product of `𝔤`, which defines the adjoint `d_Θ^*` in the equations of the thickening, is
`Ad`-invariant; it need not be related to `κ`. Then the thickening at `Θ` has a chart by harmonic
one-forms on which the Atiyah–Bott form is symplectic. At `0` it is the Atiyah–Bott form on harmonic
one-forms (`TauCeti.SymplecticSubspaceChart.eval₂_form_zero`). -/
theorem nonempty_kuranishiSymplecticChart [IsIsometricSMul G (AdjointModule IG G)]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) :
    Nonempty (KuranishiSymplecticChart hΘ B hκ o hs) := by
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, -, hpre, -⟩ :=
    exists_openPartialHomeomorph_preimage_harmonicOneForms hβ hΘ hF B hs
  rw [← sobolevHarmonicOneForms_eq_map_harmonicOneForms hΘ B] at hpre
  rw [KuranishiSymplecticChart,
    ← hpre.trans (Set.ext fun _ ↦ (mem_sobolevKuranishiThickening hΘ B).symm)]
  exact (SymplecticSubspaceChart.exists_of_openPartialHomeomorph _ φ
    (sobolevAtiyahBottForm_self hκ o B hs hκs)
    (eq_zero_of_forall_sobolevHarmonicOneForms_sobolevAtiyahBottForm_eq_zero hΘ B hκ o hκs hs hκ')
    h0 hφ0 hφ'.hasFDerivAt (hφ.of_le le_top).contDiffOn (hφs.of_le le_top)).nonempty

namespace KuranishiSymplecticChart

variable {hΘ B hκ o} {hs : finrank ℝ (CoordinateSpace n) < 2 * s}
  (D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs)

private theorem exists_ofContMDiffSection_eq (y : D.source) : ∃ η : adTensorialForms G P I₀ IG 1,
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = D y := by
  obtain ⟨τ, -, h⟩ := (mem_sobolevKuranishiThickening hΘ B).1 (D.apply_mem y)
  exact ⟨adTensorialOneFormsEquivSection.symm τ, by rw [LinearEquiv.apply_symm_apply, h]⟩

/-- The smooth tensorial one-form `η` at a point of the chart; the point represents the connection
`Θ + η`. -/
def oneForm (y : D.source) : adTensorialForms G P I₀ IG 1 :=
  (exists_ofContMDiffSection_eq D y).choose

/-- The chart is given by the one-forms `D.oneForm`. -/
@[simp]
theorem ofContMDiffSection_oneForm (y : D.source) :
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection (D.oneForm y)) = D y :=
  (exists_ofContMDiffSection_eq D y).choose_spec

/-- The one-forms of the chart lie in Kuranishi's thickening. -/
theorem oneForm_mem_kuranishiThickening (y : D.source) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    adTensorialOneFormsEquivSection (D.oneForm y) ∈ (covariantDerivative (F := AdjointModule IG G)
      Θ).kuranishiThickening Q₀ (leviCivitaConnection I₀ M) := by
  rw [← ofContMDiffSection_mem_sobolevKuranishiThickening_iff hΘ B, ofContMDiffSection_oneForm]
  exact D.apply_mem y

/-- The one-form at a point of the chart is the one-form whose class in `H^s` is the point. -/
theorem oneForm_eq_iff (y : D.source) (η : adTensorialForms G P I₀ IG 1) :
    D.oneForm y = η ↔ D y = B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) :=
  ⟨fun h ↦ h ▸ (D.ofContMDiffSection_oneForm y).symm, fun h ↦
    adTensorialOneFormsEquivSection.injective
      (B.ofContMDiffSection_injective s ((D.ofContMDiffSection_oneForm y).trans h))⟩

/-- Distinct points of the chart have distinct one-forms. -/
theorem oneForm_injective : Injective D.oneForm := fun y y' h ↦
  D.isEmbedding_toFun.injective <| by
    rw [← ofContMDiffSection_oneForm, h, ofContMDiffSection_oneForm]

/-- The chart sends `0` to the zero form, the connection `Θ`. -/
@[simp]
theorem oneForm_zero : D.oneForm ⟨0, D.zero_mem_source⟩ = 0 :=
  (D.oneForm_eq_iff _ 0).2 (by rw [D.map_zero, LinearEquiv.map_zero, LinearMap.map_zero])

/-- **The zero level of the moment map in the chart.** If `Θ` has central curvature, `κ` is
symmetric and nondegenerate, and the inner product of the Lie algebra that defines `d_Θ^*` is
`Ad`-invariant, then the moment map of the stabilizer of `Θ` vanishes at a point `η` of the chart if
and only if the connection `Θ + η` has the curvature of `Θ`. -/
theorem stabilizerMoment_oneForm_eq_zero_iff [IsIsometricSMul G (AdjointModule IG G)]
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) (y : D.source) :
    stabilizerMoment hβ hΘ hκ o hκs (D.oneForm y) = 0 ↔
      gaugeCurvature β (Θ + (D.oneForm y).val) = gaugeCurvature β Θ := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have h := smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff_stabilizerMoment hβ hΘ hκ o
    hκs hκ' hF (D.oneForm y)
  have hD := oneForm_mem_kuranishiThickening D y
  exact ⟨fun h0 ↦ (h.2 ⟨hD, h0⟩).2, fun h0 ↦
    (h.1 ⟨(CovariantDerivative.mem_kuranishiThickening.1 hD).1, h0⟩).2⟩

include hβ hκs in
/-- **The charts of the thickening are complete up to gauge transformations.** Let `Θ` have central
curvature and `κ` be symmetric and nondegenerate. Every smooth connection `Θ + ζ` with the curvature
of `Θ`, and `ζ` small in `H^s`, is gauge equivalent to the connection at a point of the chart, which
has the curvature of `Θ`. -/
theorem eventually_exists_add_oneForm_mem_orbit [IsIsometricSMul G (AdjointModule IG G)]
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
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

/-- The moment map of the stabilizer of `Θ` in the chart is the restriction of the quadratic
function `½ Ω(-[a, ξ], a)` on `H^s`. -/
theorem stabilizerMoment_oneForm (y : D.source)
    (ξ : LinearMap.ker (adCovariantDeriv (G := G) (P := P) (IB := I₀) hβ hΘ)) :
    stabilizerMoment hβ hΘ hκ o hκs (D.oneForm y) ξ =
      sobolevStabilizerMoment hκ o B hs ξ (D y) := by
  rw [← sobolevStabilizerMoment_ofContMDiffSection hκ o B hs hβ hΘ hκs, ofContMDiffSection_oneForm]

/-- The components of the moment map of the stabilizer of `Θ` are smooth on the chart. -/
theorem contMDiff_stabilizerMoment_oneForm
    (ξ : LinearMap.ker (adCovariantDeriv (G := G) (P := P) (IB := I₀) hβ hΘ)) :
    ContMDiff 𝓘(ℝ, sobolevHarmonicOneForms hΘ B s) 𝓘(ℝ) ∞
      fun y ↦ stabilizerMoment hβ hΘ hκ o hκs (D.oneForm y) ξ := by
  simp only [stabilizerMoment_oneForm]
  exact D.contMDiff_comp ((contDiff_sobolevStabilizerMoment hκ o B hs ξ.val).of_le le_top)

/-- **The moment map equation on the thickening.** For a parallel section `ξ`, an element of the Lie
algebra of the stabilizer of `Θ`, the Hamiltonian vector field of the component `⟨m, ξ⟩` of the
moment map on the chart is the infinitesimal action `η ↦ -d_{Θ + η} ξ` of `ξ` on connections, which
is tangent to the thickening. -/
theorem hamiltonianVelocity_stabilizerMoment_oneForm
    (ξ : LinearMap.ker (adCovariantDeriv (G := G) (P := P) (IB := I₀) hβ hΘ)) (y : D.source) :
    D.hamiltonianVelocity (fun y ↦ stabilizerMoment hβ hΘ hκ o hκs (D.oneForm y) ξ) y =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection (-adCovariantDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 (D.oneForm y).property)) ξ)) := by
  have hξ := LinearMap.mem_ker.1 ξ.property
  have hT (y : D.source) :=
    sobolevInfinitesimalAction_ofContMDiffSection_of_parallel hβ hΘ B hs hξ (D.oneForm y)
  rw [← hT, ofContMDiffSection_oneForm,
    funext fun y ↦ stabilizerMoment_oneForm hβ hκs D y ξ]
  refine D.hamiltonianVelocity_comp
    (fun y ↦ hasFDerivAt_sobolevStabilizerMoment hκ o B hs ξ (D y)) (fun y ↦ ?_) y
  -- The orbit of `Θ + η` under the one-parameter group of gauge transformations generated by `-ξ`.
  have hξ' : adCovariantDeriv hβ hΘ (-ξ.val) = 0 := by rw [LinearMap.map_neg, hξ, neg_zero]
  refine ⟨fun t ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection
    (expGaugeTransform hΘ (t • -ξ.val) (D.oneForm y))), ?_, ?_, fun t ↦ ?_⟩
  · rw [← ofContMDiffSection_oneForm D y, hT, ← LinearMap.map_neg]
    exact hasDerivAt_ofContMDiffSection_expGaugeTransform_smul hβ hΘ B hs (-ξ.val) (D.oneForm y)
  · beta_reduce
    rw [zero_smul, expGaugeTransform_zero_left, ofContMDiffSection_oneForm]
  · exact ofContMDiffSection_expGaugeTransform_smul_mem_sobolevKuranishiThickening hΘ B hβ hξ' t
      ((ofContMDiffSection_oneForm D y).symm ▸ D.apply_mem y)

end KuranishiSymplecticChart

end TauCeti.AssociatedBundle
