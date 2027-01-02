/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi.Residual
public import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology
public import TauCeti.Geometry.Symplectic.AtiyahBott.Kuranishi.Symplectic
public import TauCeti.Geometry.Symplectic.Manifold.SubspaceChart.Equivariant
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi.Equivariant
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.StabilizerAction
import TauCeti.Geometry.Symplectic.AtiyahBott.Harmonic

/-!
# Symplectic charts of Kuranishi's thickening and the residual stabilizer

Let `P` be a principal `G`-bundle over a closed connected oriented surface with a Riemannian metric,
where the Lie algebra `𝔤` of `G` has an `Ad`-invariant inner product, and let `κ` be a symmetric
nondegenerate `Ad`-invariant bilinear form on `𝔤`. Let `Θ` be a connection form on `P` with central
curvature, for instance a flat one. The symplectic charts of Kuranishi's thickening at `Θ`
(`TauCeti.AssociatedBundle.KuranishiSymplecticChart`) are embeddings of open subsets of the space
`ℋ¹_Θ` of harmonic one-forms. The quotient of the stabilizer `Z_Θ` of `Θ` by the ineffective kernel
`I_P` of the gauge action acts linearly on `ℋ¹_Θ`, and by gauge transformations on the thickening.
This file shows that there are arbitrarily small charts that commute with these actions. On such a
chart the residual group `Z_Θ / I_P` acts by symplectic maps. Under the isomorphism
`ℋ¹_Θ ≃ H¹_Θ(Σ; ad P)` the symplectic form at `0` is the pairing `([a], [b]) ↦ ∫_Σ κ(a ∧ b)`.

## Main definitions

* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.IsResidualEquivariant`: the symplectic charts
  that commute with the residual group.

## Main results

* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.exists_isResidualEquivariant`: existence of
  small equivariant symplectic charts.
* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.IsResidualEquivariant.isSymplecticSelfMap`:
  the residual group acts on an equivariant chart by symplectic maps. Its domain is invariant by
  `IsResidualEquivariant.residualHarmonicRepresentation_apply_mem_source`.
* `sobolevAtiyahBottForm_eq_atiyahBottForm_sobolevHarmonicOneFormsEquiv`, in the namespace
  `TauCeti.AssociatedBundle`: the symplectic form at `0` is the pairing on `H¹_Θ`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Module Set TauCeti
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
  {hΘ : IsConnectionForm Θ}
  {ι : Type*} [Fintype ι]
  {B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)} {s : ℝ}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  {hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v}
  {o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)} (hκs : ∀ u v, κ u v = κ v u)
  {hs : finrank ℝ (CoordinateSpace n) < 2 * s}

namespace KuranishiSymplecticChart

/-- A symplectic chart of Kuranishi's thickening is **equivariant for the residual group** if its
domain is invariant under the linear action of `Z_Θ / I_P` on harmonic one-forms
(`TauCeti.AssociatedBundle.residualHarmonicRepresentation`), in which the class of `u ∈ Z_Θ` acts by
`TauCeti.AssociatedBundle.stabilizerHarmonicOperator`, and the chart carries this action to the
gauge action of `Z_Θ` on the thickening. -/
abbrev IsResidualEquivariant (D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs) : Prop :=
  SymplecticSubspaceChart.IsEquivariant (X := B.sobolevSpace s)
    (ℋ := sobolevHarmonicOneForms hΘ B s) (K := gaugeStabilizer Θ) D
    (stabilizerHarmonicOperator hΘ B s)
    fun u ↦ sobolevGaugeTransform hΘ B s u

include hβ in
/-- Kuranishi's chart is an equivariant straightening of the thickening. -/
private theorem exists_isEquivariantStraightening
    [PreconnectedSpace M] [IsIsometricSMul G (AdjointModule IG G)]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) :
    ∃ φ, SymplecticSubspaceChart.IsEquivariantStraightening φ (sobolevHarmonicOneForms hΘ B s)
      (sobolevKuranishiThickening hΘ B s)
      fun u : gaugeStabilizer Θ ↦ sobolevGaugeTransform hΘ B s u := by
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hφsource, -, hφu, hpre⟩ :=
    exists_openPartialHomeomorph_forall_sobolevGaugeTransform_mem_source hβ hΘ B hF hs
  rw [← sobolevHarmonicOneForms_eq_map_harmonicOneForms hΘ B] at hpre
  exact ⟨φ, h0, hφ0, hφ'.hasFDerivAt, (hφ.of_le le_top).contDiffOn, hφs.of_le le_top,
    hpre.trans (Set.ext fun _ ↦ (mem_sobolevKuranishiThickening hΘ B).symm),
    fun u a ha ↦ hφsource u u.property a ha, fun u a _ ↦ hφu u u.property a⟩

include hβ hκs in
/-- **Existence of equivariant symplectic charts.** Let `Θ` be a connection form with central
curvature, for instance a flat one, on a principal bundle over a closed connected oriented surface,
with an `Ad`-invariant inner product on the Lie algebra, and let `κ` be a symmetric nondegenerate
`Ad`-invariant bilinear form. Every neighbourhood `N` of `0` in `H^s` contains the range of a
symplectic chart of Kuranishi's thickening that is equivariant for the residual group and whose
range is open in the thickening. -/
theorem exists_isResidualEquivariant [PreconnectedSpace M] [IsIsometricSMul G (AdjointModule IG G)]
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    {N : Set (B.sobolevSpace s)} (hN : N ∈ 𝓝 0) :
    ∃ D : KuranishiSymplecticChart hΘ B hκ o hs, IsResidualEquivariant D ∧ range D ⊆ N ∧
      ∃ O, IsOpen O ∧ range D = O ∩ sobolevKuranishiThickening hΘ B s := by
  obtain ⟨φ, hφ⟩ := exists_isEquivariantStraightening (hΘ := hΘ) (B := B) hβ hs hF
  exact SymplecticSubspaceChart.exists_isEquivariant_of_isEquivariantStraightening
    (sobolevAtiyahBottForm_self hκ o B hs hκs)
    (eq_zero_of_forall_sobolevHarmonicOneForms_sobolevAtiyahBottForm_eq_zero hΘ B hκ o hκs hs hκ')
    (coe_stabilizerHarmonicOperator_apply hΘ B s) hφ
    (fun V hV ↦ by
      simpa only [SetLike.forall] using
        exists_isOpen_forall_sobolevGaugeTransform_mem_subset hΘ B s hV) hN

/-- On an equivariant chart an element `u` of the stabilizer of `Θ` carries the connection
`Θ + η(y)` to `Θ + η(y')` if and only if its linear action on harmonic one-forms carries `y` to
`y'`. -/
theorem IsResidualEquivariant.smul_add_oneForm_eq_iff
    {D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs} (hD : IsResidualEquivariant D)
    (u : gaugeStabilizer Θ) (y y' : D.source) :
    (u : gaugeGroup G P I₀ IG) • (Θ + (D.oneForm y).val) = Θ + (D.oneForm y').val ↔
      stabilizerHarmonicOperator hΘ B s u y = y' := by
  rw [← hD.map_eq_iff u y y', ← ofContMDiffSection_oneForm,
    sobolevGaugeTransform_ofContMDiffSection, eq_comm (b := D y'), ← oneForm_eq_iff,
    ← add_coe_gaugeTransform hΘ, add_right_inj, Subtype.coe_inj, eq_comm]

/-- The domain of an equivariant chart is invariant under the residual group. -/
theorem IsResidualEquivariant.residualHarmonicRepresentation_apply_mem_source
    {D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs} (hD : IsResidualEquivariant D)
    (q : gaugeStabilizer Θ ⧸ (gaugeIneffectiveKernel G P I₀ IG).subgroupOf (gaugeStabilizer Θ))
    {y : sobolevHarmonicOneForms hΘ B s} (hy : y ∈ D.source) :
    residualHarmonicRepresentation hΘ B s q y ∈ D.source := by
  induction q using QuotientGroup.induction_on with
  | H u => simpa only [residualHarmonicRepresentation_mk] using hD.apply_mem_source u hy

/-- An element of the stabilizer of `Θ` acts on an equivariant chart by a symplectic map. -/
private theorem IsResidualEquivariant.isSymplecticSelfMap_stabilizerHarmonicOperator
    {D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs} (hD : IsResidualEquivariant D)
    (u : gaugeStabilizer Θ) :
    SymplecticSubspaceChart.IsSymplecticSelfMap D fun y ↦
      ⟨stabilizerHarmonicOperator hΘ B s u y, hD.apply_mem_source u y.property⟩ := by
  -- This is separate from the statement for the residual group, since a single proof times out.
  -- Elaborate the general statement first: unifying it directly with the goal times out.
  have h := SymplecticSubspaceChart.IsEquivariant.isSymplecticSelfMap hD u
    ⟨_, fun a ↦ (sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s
      u.property a).symm⟩
    (sobolevAtiyahBottForm_sobolevGaugeTransform hκ o B hs hΘ u.property)
  exact h

/-- **The residual group acts on an equivariant chart by symplectic maps.** -/
theorem IsResidualEquivariant.isSymplecticSelfMap
    {D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs} (hD : IsResidualEquivariant D)
    (q : gaugeStabilizer Θ ⧸ (gaugeIneffectiveKernel G P I₀ IG).subgroupOf (gaugeStabilizer Θ)) :
    SymplecticSubspaceChart.IsSymplecticSelfMap D fun y ↦
      ⟨residualHarmonicRepresentation hΘ B s q y,
        hD.residualHarmonicRepresentation_apply_mem_source q y.property⟩ := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  simpa only [residualHarmonicRepresentation_mk] using
    hD.isSymplecticSelfMap_stabilizerHarmonicOperator u

end KuranishiSymplecticChart

/-- **The Atiyah–Bott form on harmonic one-forms in `H^s` is the pairing on `H¹_Θ`.** Let `Θ` have
central curvature, and let the inner product on the Lie algebra be `Ad`-invariant. Under the Hodge
isomorphism `ℋ¹_Θ ≃ H¹_Θ(Σ; ad P)` the Atiyah–Bott form of a symmetric `Ad`-invariant `κ` is the
pairing `([a], [b]) ↦ ∫_Σ κ(a ∧ b)`, given by the cup product, `κ` and integration. By
`TauCeti.SymplecticSubspaceChart.eval₂_form_zero` this is the symplectic form at `0` of every chart
of Kuranishi's thickening. -/
theorem sobolevAtiyahBottForm_eq_atiyahBottForm_sobolevHarmonicOneFormsEquiv
    [IsIsometricSMul G (AdjointModule IG G)]
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (v w : sobolevHarmonicOneForms hΘ B s) :
    sobolevAtiyahBottForm hκ o B hs v w =
      adCohomologyOne.atiyahBottForm hκ o hβ hκs hΘ (sobolevHarmonicOneFormsEquiv hΘ B s hβ hF v)
        (sobolevHarmonicOneFormsEquiv hΘ B s hβ hF w) := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, hw⟩ := w
  obtain ⟨η, hη, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 hv
  obtain ⟨η', hη', rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 hw
  rw [sobolevHarmonicOneFormsEquiv_ofContMDiffSection hΘ B s hβ hF ⟨η, hη⟩,
    sobolevHarmonicOneFormsEquiv_ofContMDiffSection hΘ B s hβ hF ⟨η', hη'⟩,
    atiyahBottForm_adHarmonicOneFormsEquiv, sobolevAtiyahBottForm_ofContMDiffSection]

end TauCeti.AssociatedBundle
