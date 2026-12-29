/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Basis
public import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Geometry.Manifold.ContMDiff.Chart.Cutoff

/-!
# Basis-adapted Euclidean coordinates for extended charts

The equivalence `Module.Basis.euclideanEquivL` identifies a finite-dimensional real model
space with Euclidean space. In these coordinates `TauCeti.Manifold.chartInvMap` reads a point
back on the manifold and `TauCeti.Manifold.chartSet` is the part of the chart source over an open
set of coordinates. A compactly supported smooth function supported there determines a test
function on that open set (`TauCeti.Manifold.exists_testFunction_eq_chartInvMap`), and every test
function on the open set arises in this way
(`TauCeti.Manifold.exists_contMDiff_eq_testFunction_chartInvMap`).

The coordinate construction is adapted from
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open Bundle Module Set TopologicalSpace
open scoped ContDiff Distributions Manifold

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inverse chart map `(extChartAt I p).symm ∘ (finBasis ℝ E).euclideanEquivL.symm`. -/
def chartInvMap (p : M) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) : M :=
  (extChartAt I p).symm ((finBasis ℝ E).euclideanEquivL.symm y)

/-- Unfolding lemma for `chartInvMap`. -/
@[simp]
theorem chartInvMap_apply (p : M) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    chartInvMap (I := I) p y = (extChartAt I p).symm ((finBasis ℝ E).euclideanEquivL.symm y) :=
  (rfl)

/-- The open subset of `(extChartAt I p).source` corresponding to an open coordinate set `Ω`. It
is an open neighbourhood of `p` whenever `(finBasis ℝ E).euclideanEquivL (extChartAt I p p) ∈ Ω`
(`mem_chartSet_self`). -/
def chartSet (p : M) (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))) : Set M :=
  (extChartAt I p).source ∩ extChartAt I p ⁻¹' ((finBasis ℝ E).euclideanEquivL.symm '' (Ω : Set _))

/-- A point `x` lies in `chartSet p Ω` if and only if it belongs to `(extChartAt I p).source`
and its coordinate image `(finBasis ℝ E).euclideanEquivL (extChartAt I p x)` lies in `Ω`. -/
@[simp]
theorem mem_chartSet_iff {p : M} {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))} {x : M} :
    x ∈ chartSet (I := I) p Ω ↔
      x ∈ (extChartAt I p).source ∧ (finBasis ℝ E).euclideanEquivL (extChartAt I p x) ∈ Ω := by
  constructor
  · rintro ⟨hxs, y, hyΩ, hyx⟩
    exact ⟨hxs, by rwa [← hyx, (finBasis ℝ E).euclideanEquivL.apply_symm_apply]⟩
  · rintro ⟨hxs, hxΩ⟩
    exact ⟨hxs, _, hxΩ, (finBasis ℝ E).euclideanEquivL.symm_apply_apply _⟩

/-- The extended chart sends an inverse chart point to its coordinate vector in the model space. -/
theorem extChartAt_chartInvMap {p : M} {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (finBasis ℝ E).euclideanEquivL.symm y ∈ (extChartAt I p).target) :
    extChartAt I p (chartInvMap (I := I) p y) = (finBasis ℝ E).euclideanEquivL.symm y :=
  (extChartAt I p).right_inv hy

/-- Reading an inverse chart point in coordinates returns the original point of the chart target. -/
theorem euclideanEquivL_extChartAt_chartInvMap {p : M} {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (finBasis ℝ E).euclideanEquivL.symm y ∈ (extChartAt I p).target) :
    (finBasis ℝ E).euclideanEquivL (extChartAt I p (chartInvMap (I := I) p y)) = y := by
  rw [extChartAt_chartInvMap hy, (finBasis ℝ E).euclideanEquivL.apply_symm_apply]

/-- The inverse chart returns a point of the chart source from its Euclidean coordinates. -/
theorem chartInvMap_euclideanEquivL_extChartAt {p x : M} (hx : x ∈ (extChartAt I p).source) :
    chartInvMap (I := I) p ((finBasis ℝ E).euclideanEquivL (extChartAt I p x)) = x := by
  rw [chartInvMap_apply, (finBasis ℝ E).euclideanEquivL.symm_apply_apply,
    (extChartAt I p).left_inv hx]

/-- The inverse chart carries each point of an open coordinate set into its chart set. -/
theorem chartInvMap_mem_chartSet {p : M} {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩ : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target) {y} (hy : y ∈ Ω) :
    chartInvMap (I := I) p y ∈ chartSet (I := I) p Ω :=
  mem_chartSet_iff.2 ⟨(extChartAt I p).map_target (hΩ hy), by
    rwa [euclideanEquivL_extChartAt_chartInvMap (hΩ hy)]⟩

/-- The open chart set corresponding to an open coordinate set `Ω` is open in `M`. -/
theorem isOpen_chartSet (p : M) (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))) :
    IsOpen (chartSet (I := I) p Ω) :=
  isOpen_extChartAt_preimage' p
    ((finBasis ℝ E).euclideanEquivL.symm.toHomeomorph.isOpenMap _ Ω.isOpen)

/-- If the coordinate image of `p` lies in `Ω`, then `p` belongs to `chartSet p Ω`. -/
theorem mem_chartSet_self (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hpΩ : (finBasis ℝ E).euclideanEquivL (extChartAt I p p) ∈ Ω) :
    p ∈ chartSet (I := I) p Ω :=
  mem_chartSet_iff.2 ⟨mem_extChartAt_source p, hpΩ⟩

/-- Every point `p` has a coordinate neighbourhood `Ω` contained in a compact set `K` of coordinates
that is mapped into the chart target. -/
theorem exists_opens_subset_isCompact_mapsTo_extChartAt_target [I.Boundaryless] (p : M) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))),
      (finBasis ℝ E).euclideanEquivL (extChartAt I p p) ∈ Ω ∧
        ∃ K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))), IsCompact K ∧ (Ω : Set _) ⊆ K ∧
          MapsTo (finBasis ℝ E).euclideanEquivL.symm K (extChartAt I p).target := by
  let e := (finBasis ℝ E).euclideanEquivL
  have hopen : IsOpen (e.symm ⁻¹' (extChartAt I p).target) :=
    (isOpen_extChartAt_target p).preimage e.symm.continuous
  obtain ⟨K, hK, hpK, hKt⟩ := exists_compact_subset hopen
    (show e (extChartAt I p p) ∈ _ by simp [e])
  exact ⟨⟨interior K, isOpen_interior⟩, hpK, K, hK, interior_subset, hKt⟩

/-- Every open chart set `chartSet p Ω` is contained in the chart source at `p`. -/
theorem chartSet_subset_source (p : M) (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))) :
    chartSet (I := I) p Ω ⊆ (extChartAt I p).source :=
  inter_subset_left

/-- The basis-adapted chart coordinates map `chartSet p Ω` into `Ω`. -/
theorem mapsTo_euclideanEquivL_extChartAt_chartSet (p : M)
    (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))) :
    MapsTo (fun x ↦ (finBasis ℝ E).euclideanEquivL (extChartAt I p x)) (chartSet (I := I) p Ω) Ω :=
  fun _ hx ↦ (mem_chartSet_iff.1 hx).2

/-- The inverse chart `chartInvMap p` maps coordinates in the chart target into the base set of
the tangent trivialization at `p`. -/
theorem mapsTo_chartInvMap_baseSet [IsManifold I 1 M] (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (finBasis ℝ E).euclideanEquivL.symm s (extChartAt I p).target) :
    MapsTo (chartInvMap (I := I) p) s (trivializationAt E (TangentSpace I) p).baseSet :=
  fun y hy ↦ by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target (hs hy)

/-- The inverse chart is continuous on any set of coordinates mapped into the chart target. -/
theorem continuousOn_chartInvMap (p : M) {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (finBasis ℝ E).euclideanEquivL.symm s (extChartAt I p).target) :
    ContinuousOn (chartInvMap (I := I) p) s :=
  (continuousOn_extChartAt_symm p).comp
    (finBasis ℝ E).euclideanEquivL.symm.continuous.continuousOn hs

/-- On a `Cᵏ` manifold, the inverse chart map `chartInvMap p` is `Cᵏ` on any set mapped into the
chart target. -/
theorem contMDiffOn_chartInvMap {k : ℕ∞ω} [IsManifold I k M] (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (finBasis ℝ E).euclideanEquivL.symm s (extChartAt I p).target) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I k (chartInvMap (I := I) p) s :=
  (contMDiffOn_extChartAt_symm p).comp
    (finBasis ℝ E).euclideanEquivL.symm.contDiff.contMDiff.contMDiffOn hs

/-- A `Cᵏ` function of the coordinates on `Ω`, read on `M` through the chart at `p`, is `Cᵏ` on
`chartSet p Ω`. -/
theorem contMDiffOn_comp_euclideanEquivL_extChartAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ∞ω} [IsManifold I k M] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {G : EuclideanSpace ℝ (Fin (finrank ℝ E)) → F} (hG : ContDiffOn ℝ k G Ω) :
    ContMDiffOn I 𝓘(ℝ, F) k (fun x ↦ G ((finBasis ℝ E).euclideanEquivL (extChartAt I p x)))
      (chartSet (I := I) p Ω) :=
  hG.contMDiffOn.comp ((finBasis ℝ E).euclideanEquivL.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_extChartAt (I := I) (n := k) (x := p)).mono
      (extChartAt_source I p ▸ chartSet_subset_source p Ω)))
    (mapsTo_euclideanEquivL_extChartAt_chartSet p Ω)

/-- A test function on an open set `Ω` of Euclidean coordinates in the chart at `p` is the
coordinate reading of a smooth function on `M` with compact support in `chartSet p Ω`. -/
theorem exists_contMDiff_eq_testFunction_chartInvMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [T2Space M] [IsManifold I ∞ M]
    (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target) (φ : 𝓓(Ω, F)) :
    ∃ Φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ Φ ∧ HasCompactSupport Φ ∧
      tsupport Φ ⊆ chartSet (I := I) p Ω ∧ ∀ y ∈ Ω, Φ (chartInvMap (I := I) p y) = φ y := by
  have hφΩ : tsupport (φ : _ → F) ⊆ (Ω : Set _) := φ.tsupport_subset
  obtain ⟨Φ, hΦ, hΦc, hΦs, hΦφ⟩ := exists_contMDiff_comp_extChartAt_symm_comp_symm_eq (I := I)
    (n := ∞) (c := p) (finBasis ℝ E).euclideanEquivL φ.contDiff φ.hasCompactSupport
    fun y hy ↦ hΩt (hφΩ hy)
  refine ⟨Φ, hΦ, hΦc, hΦs.trans ?_, fun y hy ↦ by rw [chartInvMap_apply, hΦφ _ (hΩt hy)]⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  simpa only [chartInvMap_apply] using chartInvMap_mem_chartSet hΩt (hφΩ hy)

/-- A compactly supported smooth function supported in `chartSet p U` is read in coordinates as a
test function on `U`. -/
theorem exists_testFunction_eq_chartInvMap [IsManifold I ∞ M]
    (p : M) {U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hUt : MapsTo (finBasis ℝ E).euclideanEquivL.symm U (extChartAt I p).target) {Φ : C^∞⟮I, M; ℝ⟯}
    (hΦc : HasCompactSupport (Φ : M → ℝ))
    (hΦ : tsupport (Φ : M → ℝ) ⊆ chartSet (I := I) p U) :
    ∃ φ : 𝓓(U, ℝ), ∀ y ∈ U, φ y = Φ (chartInvMap (I := I) p y) := by
  let e := (finBasis ℝ E).euclideanEquivL
  let UE : Set E := e.symm '' (U : Set _)
  have hUEo : IsOpen UE := e.symm.toHomeomorph.isOpenMap _ U.isOpen
  have hUEt : UE ⊆ (extChartAt I p).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hUt hy
  let c : OpenPartialHomeomorph M E :=
    { toFun := extChartAt I p
      invFun := (extChartAt I p).symm
      source := chartSet (I := I) p U
      target := UE
      map_source' := fun x hx ↦ ⟨_, mapsTo_euclideanEquivL_extChartAt_chartSet p U hx,
        e.symm_apply_apply _⟩
      map_target' := fun z hz ↦ by
        rcases hz with ⟨y, hy, rfl⟩
        exact chartInvMap_mem_chartSet hUt hy
      left_inv' := fun x hx ↦ (extChartAt I p).left_inv (chartSet_subset_source p U hx)
      right_inv' := fun z hz ↦ (extChartAt I p).right_inv (hUEt hz)
      open_source := isOpen_chartSet p U
      open_target := hUEo
      continuousOn_toFun := (continuousOn_extChartAt p).mono (chartSet_subset_source p U)
      continuousOn_invFun := (continuousOn_extChartAt_symm p).mono hUEt }
  obtain ⟨ψ, -, hψ⟩ := c.exists_testFunction_apply_eq
    ((contMDiffOn_extChartAt_symm p).mono hUEt) hΦc hΦ
  have hmaps : MapsTo e (⟨c.target, c.open_target⟩ : Opens E) U := by
    rintro _ ⟨y, hy, rfl⟩
    simpa [e] using hy
  refine ⟨e.transportTestFunction ℝ hmaps ψ, fun y hy ↦ ?_⟩
  rw [ContinuousLinearEquiv.transportTestFunction_apply]
  have hy_mem : chartInvMap (I := I) p y ∈ c.source := c.map_target ⟨y, hy, rfl⟩
  have hcy : c (chartInvMap (I := I) p y) = e.symm y := extChartAt_chartInvMap (hUt hy)
  rw [← hcy, hψ _ hy_mem]

end TauCeti.Manifold
