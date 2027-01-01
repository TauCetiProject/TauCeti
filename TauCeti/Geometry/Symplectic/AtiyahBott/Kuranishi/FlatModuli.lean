/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.RegularSemisimple
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SliceQuotient.FlatModuli
public import TauCeti.Geometry.Symplectic.AtiyahBott.Kuranishi.Residual
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SliceQuotient
import TauCeti.Geometry.Symplectic.AtiyahBott.LocalModel
import TauCeti.Geometry.Symplectic.AtiyahBott.RegularLevel

/-!
# Symplectic orbifold charts of the moduli space of flat connections

Let `P` be a principal bundle with compact structure group `G` over a closed connected oriented
surface `Σ`, and `κ` a symmetric nondegenerate `Ad`-invariant bilinear form on the Lie algebra `𝔤`.
Let `Θ` be a flat connection form on `P` with `H⁰_Θ([𝔤, 𝔤], P) = 0`: there are no parallel sections
of `ad(P)` with values in the derived algebra. Then the quotient `Γ = Z_Θ / I_P` of the stabilizer
of `Θ` by the ineffective kernel of the gauge action is finite, and every connection in Kuranishi's
thickening at `Θ` is flat. So a symplectic chart of the thickening that is equivariant for `Γ` is an
orbifold chart of the moduli space of flat connections at the class of `Θ`. It consists of

* an open neighbourhood `U` of `0` in the harmonic one-forms `ℋ¹_Θ ≃ H¹_Θ(Σ; ad P)`, invariant under
  the linear action of `Γ`;
* a symplectic form on `U`, invariant under `Γ`, the restriction of the Atiyah–Bott form
  `∫_Σ κ(a ∧ b)`, whose value at `0` is the pairing on `H¹_Θ`;
* the map `y ↦ [Θ + η(y)]` from `U` to the moduli space, which is continuous and open and whose
  fibres are the orbits of `Γ`.

If `Γ` acts trivially on `ℋ¹_Θ`, this map is an open embedding, and the moduli space is a symplectic
manifold near the class of `Θ`. If `Σ` has genus `g`, the dimension of the chart is
`(2g - 2) dim 𝔤 + 2 dim H⁰(Σ; 𝔷_P)`, for the bundle `𝔷_P` of centres of the fibres of `ad(P)`.

## Main definitions

* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.toFlatModuli`: the map from a symplectic chart
  of the thickening to the moduli space of flat connections.

## Main results

* `TauCeti.AssociatedBundle.KuranishiSymplecticChart.gaugeCurvature_add_oneForm_eq`: if
  `H⁰_Θ([𝔤, 𝔤], P) = 0`, the connections of a chart have the curvature of `Θ`.
* `TauCeti.AssociatedBundle.exists_symplecticOrbifoldChart_flatModuli`: symplectic orbifold charts
  of the moduli space of flat connections.
* `TauCeti.AssociatedBundle.exists_symplecticChart_flatModuli`: symplectic manifold charts, where
  the residual group acts trivially.
* `TauCeti.AssociatedBundle.finrank_sobolevHarmonicOneForms_add_eq`: the dimension of the charts.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §9.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- An embedding `f` in `X` with image in a subset `Z`, open in a set `T ⊇ Z`, followed by a
continuous open map from `Z`, is a continuous open map. -/
private theorem continuous_and_isOpenMap_of_range_eq {X Y W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] {Z T : Set X} {ψ : Z → Y} (hψ : Continuous ψ)
    (hψo : IsOpenMap ψ) {f : W → X} (hf : IsEmbedding f) (hfZ : ∀ w, f w ∈ Z) (hZT : Z ⊆ T)
    (hfT : ∃ O, IsOpen O ∧ range f = O ∩ T) {g : W → Y} (hg : ∀ w, g w = ψ ⟨f w, hfZ w⟩) :
    Continuous g ∧ IsOpenMap g := by
  obtain ⟨O, hO, hfO⟩ := hfT
  let j : W → Z := fun w ↦ ⟨f w, hfZ w⟩
  have hr : range j = Subtype.val ⁻¹' O := by
    ext ⟨z, hz⟩
    refine ⟨fun ⟨w, hw⟩ ↦ (hfO.le ⟨w, congrArg Subtype.val hw⟩).1, fun h ↦ ?_⟩
    obtain ⟨w, hw⟩ := hfO.ge ⟨h, hZT hz⟩
    exact ⟨w, Subtype.ext hw⟩
  have hj : IsOpenEmbedding j :=
    ⟨hf.codRestrict _ hfZ, hr ▸ hO.preimage continuous_subtypeVal⟩
  rw [show g = ψ ∘ j from funext hg]
  exact ⟨hψ.comp hj.continuous, hψo.comp hj.isOpenMap⟩

/-- An open embedding of an orbit space, as a map on the space itself, is continuous and open. The
action is an implicit argument, since instance search is slow for actions on Sobolev spaces. -/
private theorem continuous_and_isOpenMap_comp_mk {H X Y : Type*} [Group H] [TopologicalSpace X]
    [TopologicalSpace Y] {_ : MulAction H X} (ha : ∀ g : H, Continuous fun x : X ↦ g • x)
    {φ : MulAction.orbitRel.Quotient H X → Y} (hφ : IsOpenEmbedding φ) :
    Continuous (fun x ↦ φ (Quotient.mk'' x)) ∧ IsOpenMap fun x ↦ φ (Quotient.mk'' x) :=
  have : ContinuousConstSMul H X := ⟨ha⟩
  ⟨hφ.continuous.comp continuous_quotient_mk', hφ.isOpenMap.comp isOpenMap_quotient_mk'_mul⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [CompactSpace G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  {hΘ : IsConnectionForm Θ}
  {ι : Type*} [Fintype ι]
  {B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)} {s : ℝ}
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  {hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v}
  {o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)}
  {hs : finrank ℝ (CoordinateSpace n) < 2 * s}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The flat connections `Θ + η` with `η` small and in Coulomb gauge map to the moduli space of flat
connections by a continuous open map, for the topology of `H^s`. -/
private theorem exists_isOpenMap_flatModuli [PathConnectedSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hF : gaugeCurvature β Θ = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U ∈ 𝓝 (0 : B.sobolevSpace s), ∃ Z : Set (B.sobolevSpace s),
      Z = U ∩ (fun η : adTensorialForms G P I₀ IG 1 ↦
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
          {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
              (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
            gaugeCurvature β (Θ + η.val) = 0} ∧
      ∃ ψ : Z → flatModuli G P I₀ IG hβ, Continuous ψ ∧ IsOpenMap ψ ∧
        ∀ (a : Z) (α : flatConnectionForms G P I₀ IG hβ) (η : adTensorialForms G P I₀ IG 1),
          α.val = Θ + η.val → B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a →
          ψ a = Quotient.mk'' α := by
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := I₀) (F := AdjointModule IG G →L[ℝ] ℝ)
    (V := fun x : M ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle I₀ M x)
  obtain ⟨U, hU, h0U, Z, hZ, -, φ, hφ, hφZ⟩ :=
    exists_isOpenEmbedding_flatModuli_smoothFormalAdjoint_eq_zero hβ hΘ A B hs hF
  obtain ⟨hc, ho⟩ := continuous_and_isOpenMap_comp_mk
    (fun g ↦ (g.val.val.continuous.comp continuous_subtypeVal).subtype_mk _) hφ
  exact ⟨U, hU.mem_nhds h0U, Z, hZ, _, hc, ho, hφZ⟩

include o in
/-- At a flat connection `Θ` with `H⁰_Θ([𝔤, 𝔤], P) = 0`, the thickening consists of the `η` in
Coulomb gauge for which `Θ + η` is flat. -/
private theorem ofContMDiffSection_mem_sobolevKuranishiThickening_iff_flat
    (hF : gaugeCurvature β Θ = 0) (hss : adDerivedCohomologyZero hβ hΘ = ⊥)
    (η : adTensorialForms G P I₀ IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
        sobolevKuranishiThickening hΘ B s ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + η.val) = 0 := by
  have hc : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0 := fun x v z ↦ by simp [hF]
  rw [ofContMDiffSection_mem_sobolevKuranishiThickening_iff,
    adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff_of_range_adCovariantExtDeriv_eq
      hβ hΘ ((range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff hβ o hΘ hc).2 hss), hF]

namespace KuranishiSymplecticChart

/-- **At a regular connection the thickening consists of connections with the same curvature.** Let
`Θ` have central curvature and `H⁰_Θ([𝔤, 𝔤], P) = 0`, over a closed oriented surface. Then every
connection `Θ + η` of a symplectic chart of Kuranishi's thickening has the curvature of `Θ`. -/
theorem gaugeCurvature_add_oneForm_eq (D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs)
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥) (y : D.source) :
    gaugeCurvature β (Θ + (D.oneForm y).val) = gaugeCurvature β Θ :=
  ((adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff_of_range_adCovariantExtDeriv_eq
    hβ hΘ ((range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff hβ o hΘ hF).2 hss) _).1
      (D.oneForm_mem_kuranishiThickening y)).2

/-- **The map from a symplectic chart to the moduli space of flat connections**, at a flat
connection `Θ` with `H⁰_Θ([𝔤, 𝔤], P) = 0`: it sends the point with the one-form `η` to the class
of the flat connection `Θ + η`. -/
def toFlatModuli (D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs)
    (hF : gaugeCurvature β Θ = 0) (hss : adDerivedCohomologyZero hβ hΘ = ⊥) (y : D.source) :
    flatModuli G P I₀ IG hβ :=
  Quotient.mk'' ⟨Θ + (D.oneForm y).val, (mem_flatConnectionForms_iff hβ).2
    ⟨hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 (D.oneForm y).property),
      (D.gaugeCurvature_add_oneForm_eq hβ (fun x v z ↦ by simp [hF]) hss y).trans hF⟩⟩

variable (D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs) (hF : gaugeCurvature β Θ = 0)
  (hss : adDerivedCohomologyZero hβ hΘ = ⊥)

/-- The value of the chart at `y` is the class of a flat connection `α` if `α = Θ + η`, for the
one-form `η` at `y`. -/
theorem toFlatModuli_eq_mk {y : D.source} {α : flatConnectionForms G P I₀ IG hβ}
    (h : α.val = Θ + (D.oneForm y).val) : D.toFlatModuli hβ hF hss y = Quotient.mk'' α :=
  congrArg (Quotient.mk'' : _ → flatModuli G P I₀ IG hβ) (Subtype.ext h.symm)

/-- The chart is centred at the class of `Θ`. -/
@[simp]
theorem toFlatModuli_zero : D.toFlatModuli hβ hF hss ⟨0, D.zero_mem_source⟩ =
    Quotient.mk'' ⟨Θ, (mem_flatConnectionForms_iff hβ).2 ⟨hΘ, hF⟩⟩ :=
  D.toFlatModuli_eq_mk hβ hF hss (by rw [D.oneForm_zero, ZeroMemClass.coe_zero, add_zero])

/-- Two points of a chart have the same image in the moduli space if and only if a gauge
transformation carries the connection of the first to that of the second. -/
theorem toFlatModuli_eq_iff (y y' : D.source) :
    D.toFlatModuli hβ hF hss y = D.toFlatModuli hβ hF hss y' ↔
      ∃ u : gaugeGroup G P I₀ IG, u • (Θ + (D.oneForm y).val) = Θ + (D.oneForm y').val := by
  rw [eq_comm, toFlatModuli, toFlatModuli, Quotient.eq'', MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  exact exists_congr fun u ↦ Subtype.ext_iff

/-- **The chart is open and continuous.** Near `Θ` the map from a small symplectic chart to the
moduli space factors through the local model of the moduli space by the Coulomb slice. -/
private theorem continuous_and_isOpenMap_toFlatModuli [PathConnectedSpace M] :
    ∃ N ∈ 𝓝 (0 : B.sobolevSpace s), ∀ D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs,
      range D ⊆ N → (∃ O, IsOpen O ∧ range D = O ∩ sobolevKuranishiThickening hΘ B s) →
      Continuous (D.toFlatModuli hβ hF hss) ∧ IsOpenMap (D.toFlatModuli hβ hF hss) := by
  obtain ⟨U, hU, Z, hZ, ψ, hψ, hψo, hψZ⟩ :=
    exists_isOpenMap_flatModuli (hΘ := hΘ) (B := B) hβ hs hF
  have hT := ofContMDiffSection_mem_sobolevKuranishiThickening_iff_flat (B := B) (s := s) (o := o)
    hβ hF hss
  refine ⟨U, hU, fun D hDU hDO ↦ ?_⟩
  have hDZ (y : D.source) : D y ∈ Z := by
    refine hZ.ge ⟨hDU ⟨y, rfl⟩, D.oneForm y, (hT _).1 ?_, D.ofContMDiffSection_oneForm y⟩
    exact (D.ofContMDiffSection_oneForm y).symm ▸ D.apply_mem y
  have hZT : Z ⊆ sobolevKuranishiThickening hΘ B s := by
    intro z hz
    obtain ⟨-, η, hη, rfl⟩ := hZ.le hz
    exact (hT η).2 hη
  exact continuous_and_isOpenMap_of_range_eq hψ hψo D.isEmbedding_toFun hDZ hZT hDO fun y ↦
    (hψZ ⟨D y, hDZ y⟩ _ (D.oneForm y) rfl (D.ofContMDiffSection_oneForm y)).symm

/-- Gauge transformations between the connections of a small chart fix `Θ`, since the thickening
lies in the Coulomb slice. -/
private theorem exists_mem_nhds_forall_mem_gaugeStabilizer :
    ∃ N ∈ 𝓝 (0 : B.sobolevSpace s), ∀ D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs,
      range D ⊆ N → ∀ (u : gaugeGroup G P I₀ IG) (y y' : D.source),
        u • (Θ + (D.oneForm y).val) = Θ + (D.oneForm y').val → u ∈ gaugeStabilizer Θ := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨N, hN, h, -⟩ :=
    exists_mem_nhds_forall_gaugeStabilizer_add_eq_and_mem_orbit_iff hΘ B hs
  refine ⟨N, hN, fun D hD u y y' ↦ ?_⟩
  have hmem (y : D.source) :
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection (D.oneForm y)) ∈ N :=
    (D.ofContMDiffSection_oneForm y).symm ▸ hD ⟨y, rfl⟩
  have hadj (y : D.source) := (CovariantDerivative.mem_kuranishiThickening.1
    (D.oneForm_mem_kuranishiThickening y)).1
  exact ((h _ (hmem y) (hadj y)).2 _ (hmem y') (hadj y')).2 u

/-- **Gauge equivalence on a small equivariant chart is the action of the stabilizer of `Θ`.** Over
a compact Riemannian manifold there is a neighbourhood `N` of `0` in `H^s` such that, for every
equivariant chart with range in `N`, a gauge transformation `u` carries the connection of `y` to the
connection of `y'` if and only if `u` fixes `Θ` and its linear action on harmonic one-forms carries
`y` to `y'`. -/
theorem exists_mem_nhds_forall_smul_add_oneForm_eq_iff :
    ∃ N ∈ 𝓝 (0 : B.sobolevSpace s), ∀ D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs,
      IsResidualEquivariant D → range D ⊆ N → ∀ (u : gaugeGroup G P I₀ IG) (y y' : D.source),
        u • (Θ + (D.oneForm y).val) = Θ + (D.oneForm y').val ↔
          ∃ v : gaugeStabilizer Θ, v = u ∧ harmonicOperator hΘ B s v y = y' := by
  obtain ⟨N, hN, h⟩ := exists_mem_nhds_forall_mem_gaugeStabilizer
    (hΘ := hΘ) (B := B) (hκ := hκ) (o := o) (hs := hs)
  refine ⟨N, hN, fun D hD hDN u y y' ↦ ⟨fun hu ↦ ?_, ?_⟩⟩
  · obtain ⟨v, rfl⟩ : ∃ v : gaugeStabilizer Θ, v = u := ⟨⟨u, h D hDN u y y' hu⟩, rfl⟩
    exact ⟨v, rfl, (hD.smul_add_oneForm_eq_iff v y y').1 hu⟩
  · rintro ⟨v, rfl, hv⟩
    exact (hD.smul_add_oneForm_eq_iff v y y').2 hv

/-- If gauge equivalence between the connections of `y` and `y'` is the action of the stabilizer of
`Θ`, then `y` and `y'` have the same image in the moduli space if and only if they are in the same
orbit of the residual group. -/
private theorem toFlatModuli_eq_iff_exists_residual (y y' : D.source)
    (h : ∀ u : gaugeGroup G P I₀ IG, u • (Θ + (D.oneForm y).val) = Θ + (D.oneForm y').val ↔
      ∃ v : gaugeStabilizer Θ, v = u ∧ harmonicOperator hΘ B s v y = y') :
    D.toFlatModuli hβ hF hss y = D.toFlatModuli hβ hF hss y' ↔
      ∃ q, residualHarmonicRepresentation hΘ B s q y = y' :=
  (D.toFlatModuli_eq_iff hβ hF hss y y').trans <| (exists_congr h).trans <| exists_comm.trans <|
    (exists_congr fun _ ↦ exists_eq_left').trans
      (exists_residualHarmonicRepresentation_eq_iff hΘ B s).symm

/-- **Small equivariant charts are orbifold charts of the moduli space.** At a flat connection `Θ`
with `H⁰_Θ([𝔤, 𝔤], P) = 0` there is a neighbourhood `N` of `0` in `H^s` such that the conclusions of
`TauCeti.AssociatedBundle.exists_symplecticOrbifoldChart_flatModuli` hold for every equivariant
symplectic chart whose range is in `N` and open in the thickening. -/
theorem exists_mem_nhds_forall_isOpenMap_toFlatModuli [PathConnectedSpace M] :
    ∃ N ∈ 𝓝 (0 : B.sobolevSpace s), ∀ D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs,
      IsResidualEquivariant D → range D ⊆ N →
      (∃ O, IsOpen O ∧ range D = O ∩ sobolevKuranishiThickening hΘ B s) →
      (∀ (u : gaugeGroup G P I₀ IG) (y y' : D.source),
        u • (Θ + (D.oneForm y).val) = Θ + (D.oneForm y').val ↔
          ∃ v : gaugeStabilizer Θ, v = u ∧ harmonicOperator hΘ B s v y = y') ∧
      Continuous (D.toFlatModuli hβ hF hss) ∧ IsOpenMap (D.toFlatModuli hβ hF hss) ∧
      ∀ y y', D.toFlatModuli hβ hF hss y = D.toFlatModuli hβ hF hss y' ↔
        ∃ q, residualHarmonicRepresentation hΘ B s q y = y' := by
  obtain ⟨N, hN, h⟩ := continuous_and_isOpenMap_toFlatModuli
    (B := B) (hκ := hκ) (o := o) (hs := hs) hβ hF hss
  obtain ⟨N', hN', h'⟩ := exists_mem_nhds_forall_smul_add_oneForm_eq_iff
    (hΘ := hΘ) (B := B) (hκ := hκ) (o := o) (hs := hs)
  refine ⟨N ∩ N', inter_mem hN hN', fun D hD hDN hDO ↦ ?_⟩
  have hu := h' D hD (hDN.trans inter_subset_right)
  have hD' := h D (hDN.trans inter_subset_left) hDO
  exact ⟨hu, hD'.1, hD'.2, fun y y' ↦
    D.toFlatModuli_eq_iff_exists_residual hβ hF hss y y' fun u ↦ hu u y y'⟩

end KuranishiSymplecticChart

section Main

variable [PathConnectedSpace M] (hF : gaugeCurvature β Θ = 0)
  (hss : adDerivedCohomologyZero hβ hΘ = ⊥)

variable (B hκ o hs) in
/-- **Symplectic orbifold charts of the moduli space of flat connections.** Let `Θ` be a flat
connection form on a principal bundle with compact structure group over a closed connected oriented
surface, with `H⁰_Θ([𝔤, 𝔤], P) = 0`, and let `κ` be a symmetric nondegenerate `Ad`-invariant
bilinear form on `𝔤`. The quotient `Γ` of the stabilizer of `Θ` by the ineffective kernel of the
gauge action is finite, and there is a symplectic chart `D` of Kuranishi's thickening such that:

* `D` is equivariant for `Γ`, which acts linearly on the harmonic one-forms; so `Γ` acts on the
  domain of `D` by symplectic maps
  (`TauCeti.AssociatedBundle.KuranishiSymplecticChart.IsResidualEquivariant.preservesForm`);
* a gauge transformation `u` carries the connection of `y` to the connection of `y'` exactly when
  `u` fixes `Θ` and its class in `Γ` carries `y` to `y'`; in particular the stabilizer of the
  connection of `y` is the stabilizer of `y` in the stabilizer of `Θ`;
* the map `y ↦ [Θ + η(y)]` from the domain of `D` to the moduli space of flat connections is
  continuous and open, and two points have the same image exactly when they are in the same orbit of
  `Γ`.

So `D` induces a homeomorphism of its domain modulo the finite group `Γ` onto an open neighbourhood
of the class of `Θ`. The symplectic form of `D` is the restriction of the Atiyah–Bott form, and at
`0` it is the pairing on `H¹_Θ(Σ; ad P)`
(`TauCeti.AssociatedBundle.sobolevAtiyahBottForm_eq_atiyahBottForm_sobolevHarmonicOneFormsEquiv`).
-/
theorem exists_symplecticOrbifoldChart_flatModuli (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) :
    Finite (gaugeStabilizer Θ ⧸
      (gaugeIneffectiveKernel G P I₀ IG).subgroupOf (gaugeStabilizer Θ)) ∧
    ∃ D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs,
      KuranishiSymplecticChart.IsResidualEquivariant D ∧
      (∀ (u : gaugeGroup G P I₀ IG) (y y' : D.source),
        u • (Θ + (D.oneForm y).val) = Θ + (D.oneForm y').val ↔
          ∃ v : gaugeStabilizer Θ, v = u ∧ harmonicOperator hΘ B s v y = y') ∧
      Continuous (D.toFlatModuli hβ hF hss) ∧ IsOpenMap (D.toFlatModuli hβ hF hss) ∧
      ∀ y y', D.toFlatModuli hβ hF hss y = D.toFlatModuli hβ hF hss y' ↔
        ∃ q, residualHarmonicRepresentation hΘ B s q y = y' := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : Nontrivial (CoordinateSpace n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [← o.card_eq]; simp)
  have := finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer hβ hΘ hss
  refine ⟨inferInstance, ?_⟩
  have hc : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0 := fun x v z ↦ by simp [hF]
  obtain ⟨N, hN, h⟩ := KuranishiSymplecticChart.exists_mem_nhds_forall_isOpenMap_toFlatModuli
    (B := B) (hκ := hκ) (o := o) (hs := hs) hβ hF hss
  obtain ⟨D, hD, hDN, hDO⟩ := KuranishiSymplecticChart.exists_isResidualEquivariant (hΘ := hΘ)
    (B := B) (hκ := hκ) (o := o) (hs := hs) hβ hκs hκ' hc hN
  exact ⟨D, hD, h D hD hDN hDO⟩

variable (B hκ o hs) in
/-- **Symplectic manifold charts of the moduli space of flat connections.** In the setting of
`TauCeti.AssociatedBundle.exists_symplecticOrbifoldChart_flatModuli`, suppose that the quotient of
the stabilizer of `Θ` by the ineffective kernel acts trivially on the harmonic one-forms, for
instance that the stabilizer of `Θ` is the ineffective kernel. Then there is a symplectic chart of
Kuranishi's thickening whose map to the moduli space of flat connections is an open embedding. So
the moduli space is near the class of `Θ` a manifold of dimension `dim H¹_Θ(Σ; ad P)`, with the
symplectic form given by the Atiyah–Bott form. -/
theorem exists_symplecticChart_flatModuli (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (htriv : ∀ q, residualHarmonicRepresentation hΘ B s q = .id ℝ _) :
    ∃ D : KuranishiSymplecticChart (P := P) hΘ B hκ o hs,
      IsOpenEmbedding (D.toFlatModuli hβ hF hss) := by
  obtain ⟨-, D, -, -, hcont, hopen, hfib⟩ :=
    exists_symplecticOrbifoldChart_flatModuli hβ B hκ o hs hF hss hκs hκ'
  refine ⟨D, .of_continuous_injective_isOpenMap hcont (fun y y' h ↦ ?_) hopen⟩
  obtain ⟨q, hq⟩ := (hfib y y').1 h
  rw [htriv, ContinuousLinearMap.id_apply] at hq
  exact Subtype.ext hq

end Main

section Dimension

/-- **The dimension of the symplectic charts.** Let `Θ` be a connection form with central curvature
and `H⁰_Θ([𝔤, 𝔤], P) = 0`, for instance a flat one, over a closed connected oriented surface of
genus `g`. The space of harmonic one-forms in `H^s`, on which the symplectic charts of Kuranishi's
thickening are modelled, has dimension `(2g - 2) dim 𝔤 + 2 dim H⁰(Σ; 𝔷_P)`, stated here without
subtraction. The surface enters through an isomorphism of its fundamental group with the surface
group of genus `g`. -/
theorem finrank_sobolevHarmonicOneForms_add_eq {ι : Type*} [Fintype ι]
    {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
    [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [PathConnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    {EG : Type} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [CompactSpace G]
    {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
    [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
    [IsIsometricSMul G (AdjointModule IG G)]
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
    (hΘ : IsConnectionForm Θ)
    (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) (s : ℝ)
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥) {b₀ : M} {g : ℕ}
    (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup M b₀) :
    finrank ℝ (sobolevHarmonicOneForms hΘ B s) + 2 * finrank ℝ EG =
      2 * g * finrank ℝ EG +
        2 * finrank ℝ (adCenterClosedForms G P 𝓘(ℝ, CoordinateSpace n) IG 0) := by
  rw [(sobolevHarmonicOneFormsEquiv hΘ B s hβ hF).finrank_eq,
    ← finrank_harmonicOneForms_eq_finrank_adCohomologyOne hβ hΘ hF]
  exact finrank_harmonicOneForms_add_two_mul_finrank_of_adDerivedCohomologyZero_eq_bot hβ hΘ hF
    hss e

end Dimension

end TauCeti.AssociatedBundle
