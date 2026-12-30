/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.PassingFilter
public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Perturbation
public import TauCeti.Topology.Constructions.AdjoinPoints
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Index
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Sobolev.Reflection
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# The compactified moduli space of Floer planes with an output end

Let `(V, ω)` be a finite-dimensional symplectic vector space. On the plane `ℂ`, let `K` be a
Hamiltonian perturbation and `J` a family of almost complex structures which far out on the end of
the negative PSS plane are `H(t) dt` and `J_e(t)`. The Floer planes in a compact set `B` whose
output is an orbit `x` of `H` form the space `ω.floerPlaneSpace K J B fun t ↦ x (-t)`. A sequence of
them can break: on compact sets it converges to a plane with another output `y`, while its
translates along the end converge to a connecting trajectory from `x` to `y`. This file adds these
limits, the once-broken planes of `TauCeti.SymplecticForm.BrokenPlaneSpace`, to the space.

* `TauCeti.SymplecticForm.planeBreakingFilter` is the filter of the planes that converge to a
  once-broken plane `b`. It does not depend on the representative of the trajectory of `b`
  (`TauCeti.SymplecticForm.planeBreakingFilter_mk`).
* `TauCeti.SymplecticForm.CompactifiedPlaneSpace` is the space of planes with output `x` with a
  point adjoined for each once-broken plane `b`, to which `planeBreakingFilter b` converges. The
  space of planes is an open subspace (`TauCeti.AdjoinPoints.isOpenEmbedding_of`).
* **Hausdorff.** The compactified space is Hausdorff
  (`TauCeti.SymplecticForm.t2Space_compactifiedPlaneSpace`): the limit on compact sets determines
  the plane of `b` and its output, and the trajectory is then determined up to translation, because
  the action increases along it.
* **Compact.** For `V = F` a complex inner product space of dimension `n`, regular data and an orbit
  `x` of degree `n - 1`, the compactified space is compact
  (`TauCeti.SymplecticForm.compactSpace_compactifiedPlaneSpace`), since planes of index one break at
  most once.

That each once-broken plane is the limit of exactly one end of the space of planes, so that the
compactified space is a manifold with boundary, is a matter of gluing; see
`TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Gluing`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes and their compactness up to breaking at the end.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on convergence to broken trajectories.
-/

public section

open Filter Function Set Topology
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Filter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {x : ω.periodicOrbitsIn H B}

/-- The filter of the Floer planes with output `x` that **break into the once-broken plane** `b`.
Let `u` be the plane of `b` and `g` a representative of its trajectory. The filter describes the
planes that are close to `u` on compact sets and whose reading in the end lift of the negative PSS
plane has a translate close to `g` there, by a shift near `-∞`. The choice of `g` does not matter,
by `TauCeti.SymplecticForm.planeBreakingFilter_mk`. -/
noncomputable def planeBreakingFilter (b : ω.BrokenPlaneSpace K J Je x) :
    Filter (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) :=
  comap Subtype.val (𝓝 b.2.2.val ⊓ comap (fun w ↦ w.comp negative.realEndLift)
    ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atBot b.2.1.out.val))

/-- The filter of a once-broken plane, in terms of any representative `g` of the class of its
connecting trajectory. -/
theorem planeBreakingFilter_mk (y : {y : ω.periodicOrbitsIn H B // y ≠ x})
    (g : ω.connectingTrajectorySpace H Je B x y.val)
    (u : ω.floerPlaneSpace K J B fun t ↦ y.val.val (-t)) :
    planeBreakingFilter (⟨y, Quotient.mk _ g, u⟩ : ω.BrokenPlaneSpace K J Je x) =
      comap Subtype.val (𝓝 u.val ⊓ comap (fun w ↦ w.comp negative.realEndLift)
        ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atBot g.val)) := by
  obtain ⟨c, hc⟩ := ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.1
    (Quotient.out_eq (Quotient.mk _ g : ω.ConnectingModuliSpace H Je B x y.val))
  rw [planeBreakingFilter, ← hc,
    Flow.passingFilter_apply fun e ↦ tendsto_atBot_add_const_left _ e tendsto_id]

/-- **The planes close to breaking.** A set of Floer planes with output `x` belongs to the filter of
the once-broken plane with trajectory `g` and plane `u` if and only if, for some neighbourhoods `U`
of `u` and `W` of `g` in the compact-open topology and some `ρ`, it contains every plane in `U`
whose reading in the end lift of the negative plane has a translate in `W` by a shift `σ ≤ ρ`. -/
theorem mem_planeBreakingFilter_mk_iff {y : {y : ω.periodicOrbitsIn H B // y ≠ x}}
    {g : ω.connectingTrajectorySpace H Je B x y.val}
    {u : ω.floerPlaneSpace K J B fun t ↦ y.val.val (-t)}
    {S : Set (ω.floerPlaneSpace K J B fun t ↦ x.val (-t))} :
    S ∈ planeBreakingFilter (⟨y, Quotient.mk _ g, u⟩ : ω.BrokenPlaneSpace K J Je x) ↔
      ∃ U ∈ 𝓝 u.val, ∃ W ∈ 𝓝 g.val, ∃ ρ,
        ∀ w : ω.floerPlaneSpace K J B fun t ↦ x.val (-t), w.val ∈ U → ∀ σ ≤ ρ,
          translationFlow ((1, 0) : ℝ × ℝ) σ (w.val.comp negative.realEndLift) ∈ W → w ∈ S := by
  rw [planeBreakingFilter_mk]
  constructor
  · rintro ⟨T, hT, hTS⟩
    obtain ⟨U, hU, W', ⟨W'', hW'', hW'⟩, rfl⟩ := mem_inf_iff.1 hT
    obtain ⟨W, hW, A, hA, h⟩ := Flow.mem_passingFilter_iff.1 hW''
    obtain ⟨ρ, hρ⟩ := mem_atBot_sets.1 hA
    exact ⟨U, hU, W, hW, ρ, fun w hw σ hσ hσw ↦ hTS ⟨hw, hW' (h _ σ (hρ σ hσ) hσw)⟩⟩
  · rintro ⟨U, hU, W, hW, ρ, h⟩
    refine ⟨_, inter_mem_inf hU (preimage_mem_comap (Flow.mem_passingFilter_iff.2
      ⟨W, hW, Iic ρ, Iic_mem_atBot ρ, fun v σ hσ hσv ↦ ⟨σ, hσ, hσv⟩⟩ :
        {v | ∃ σ ∈ Iic ρ, translationFlow ((1, 0) : ℝ × ℝ) σ v ∈ W} ∈ _)), ?_⟩
    rintro w ⟨hw, σ, hσ, hσw⟩
    exact h w hw σ hσ hσw

/-- **Convergence to a once-broken plane.** Let `y ≠ x` be an orbit of `H`, let `g` be a connecting
trajectory from `x` to `y` and `u` a Floer plane with output `y`. If Floer planes `w_i` with output
`x` converge to `u`, and their readings in the end lift of the negative plane, translated by shifts
`σ_i → -∞`, to `g`, on compact sets, then the `w_i` break into `(g, u)`. -/
theorem tendsto_planeBreakingFilter_mk {ι : Type*} {l : Filter ι}
    {w : ι → ω.floerPlaneSpace K J B fun t ↦ x.val (-t)} {σ : ι → ℝ}
    (y : {y : ω.periodicOrbitsIn H B // y ≠ x}) (g : ω.connectingTrajectorySpace H Je B x y.val)
    (u : ω.floerPlaneSpace K J B fun t ↦ y.val.val (-t)) (hσ : Tendsto σ l atBot)
    (hu : Tendsto (fun i ↦ (w i).val) l (𝓝 u.val))
    (hg : Tendsto (fun i ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ i)
      ((w i).val.comp negative.realEndLift)) l (𝓝 g.val)) :
    Tendsto w l
      (planeBreakingFilter (⟨y, Quotient.mk _ g, u⟩ : ω.BrokenPlaneSpace K J Je x)) := by
  rw [planeBreakingFilter_mk]
  exact tendsto_comap_iff.2
    (tendsto_inf.2 ⟨hu, tendsto_comap_iff.2 (Flow.tendsto_passingFilter hσ hg)⟩)

/-- The breaking filters are generated by open sets. -/
theorem interior_mem_planeBreakingFilter {b : ω.BrokenPlaneSpace K J Je x}
    {S : Set (ω.floerPlaneSpace K J B fun t ↦ x.val (-t))} (hS : S ∈ planeBreakingFilter b) :
    interior S ∈ planeBreakingFilter b := by
  obtain ⟨T, hT, hTS⟩ := hS
  obtain ⟨U, hU, W', ⟨W, hW, hW'⟩, rfl⟩ := mem_inf_iff.1 hT
  refine ⟨_, inter_mem_inf (interior_mem_nhds.2 hU)
    (preimage_mem_comap (Flow.interior_mem_passingFilter hW)), interior_maximal ?_ ?_⟩
  · exact (preimage_mono (inter_subset_inter interior_subset
      ((preimage_mono interior_subset).trans hW'))).trans hTS
  · exact (isOpen_interior.inter (isOpen_interior.preimage
      (ContinuousMap.continuous_precomp _))).preimage continuous_subtypeVal

/-- **Breaking planes leave the moduli space.** Floer planes that break into a once-broken plane
have no limit among the planes with the same output, since the limit on compact sets has a different
output. -/
theorem disjoint_planeBreakingFilter_nhds (b : ω.BrokenPlaneSpace K J Je x)
    (w : ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) :
    Disjoint (planeBreakingFilter b) (𝓝 w) := by
  rw [nhds_subtype_eq_comap]
  refine (disjoint_comap (disjoint_nhds_nhds.2 fun h ↦ b.1.property ?_)).mono_left
    (comap_mono inf_le_left)
  have hx := (isFloerPlane_val b.2.2).asymptotic_unique (h ▸ isFloerPlane_val w)
  exact Subtype.ext (funext fun t ↦ by simpa using congrFun hx (-t))

/-- If maps `w_i`, read in the end lift of the negative plane and translated by `σ_i`, converge to
`f` on compact sets, then, read in the end lift of the positive plane and translated by `-σ_i`, they
converge to `z ↦ f(-z)`. -/
private theorem tendstoLocallyUniformly_comp_realChart_positive {X ι : Type*} [UniformSpace X]
    {l : Filter ι} {w : ι → C(ℝ × ℝ, X)} {σ : ι → ℝ} {f : C(ℝ × ℝ, X)}
    (h : Tendsto (fun i ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ i)
      ((w i).comp negative.realEndLift)) l (𝓝 f)) :
    TendstoLocallyUniformly
      (fun i z ↦ (w i ∘ realChart positive.cylindricalEndLift) (z + (-σ i, 0)))
      (fun z ↦ f (-z)) l :=
  ((ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 h).comp _ continuous_neg).congr
    fun i z ↦ by simp [translationFlow_comp_realEndLift_negative]

/-- **Breaking, read on the positive plane.** Let Floer planes `w_i` with output `x` converge on
compact sets to a plane `v` asymptotic, along the end lift of the positive plane, to an orbit
`y ≠ x(-·)` of the reversed Hamiltonian, and let their readings in that end lift, translated by
`σ_i → ∞`, converge in `C¹` to a connecting trajectory of the reversed data from `y` to `x(-·)`.
Then the `w_i` break into a once-broken plane. -/
private theorem exists_tendsto_planeBreakingFilter_of_positive (hH : Periodic H 1)
    (hB : IsClosed B) {ι : Type*} {l : Filter ι}
    {w : ι → ω.floerPlaneSpace K J B fun t ↦ x.val (-t)} {v : C(ℝ × ℝ, V)} {y : ℝ → V}
    (hv : v ∈ ω.floerPlaneSpace K J B y) (hyx : y ≠ fun t ↦ x.val (-t))
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (fun v ↦ -H (-t) v) (y t)) t)
    {g : ℝ × ℝ → V} (hg : ω.IsConnectingTrajectory (fun t v ↦ -H (-t) v) (fun t ↦ Je (-t)) B y
      (fun t ↦ x.val (-t)) g)
    {σ : ι → ℝ} (hσ : Tendsto σ l atTop) (hlim : Tendsto (fun i ↦ (w i).val) l (𝓝 v))
    (hconv : TendstoLocallyUniformly
      (fun i z ↦ ((w i).val ∘ realChart positive.cylindricalEndLift) (z + (σ i, 0))) g l)
    (hdconv : TendstoLocallyUniformly (fun i z ↦
      fderiv ℝ ((w i).val ∘ realChart positive.cylindricalEndLift) (z + (σ i, 0)))
      (fderiv ℝ g) l) :
    ∃ b : ω.BrokenPlaneSpace K J Je x, Tendsto w l (planeBreakingFilter b) := by
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  -- Reflect the trajectory to one from `x` to the reversed orbit `t ↦ y(-t)`.
  have hg' : ω.IsConnectingTrajectory H Je B x.val (fun t ↦ y (-t)) fun z ↦ g (-z) := by
    simpa only [neg_neg] using hg.comp_neg hH'
  have hy' (t : ℝ) : HasDerivAt (fun t ↦ y (-t))
      (ω.hamiltonianVectorField (H t) (y (-t))) t := by
    simpa only [neg_neg] using
      ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hy t
  let y' : ω.periodicOrbitsIn H B :=
    ⟨fun t ↦ y (-t), mem_periodicOrbitsIn.2 ⟨hg'.right_periodic, hy', hg'.right_mem hB⟩⟩
  have hne : y' ≠ x := fun h ↦
    hyx (funext fun t ↦ by simpa [y'] using congrFun (congrArg Subtype.val h) (-t))
  have hv' : v ∈ ω.floerPlaneSpace K J B fun t ↦ y'.val (-t) := by simpa only [y', neg_neg] using hv
  exact ⟨_, tendsto_planeBreakingFilter_mk (σ := fun i ↦ -σ i) ⟨y', hne⟩
    ⟨⟨_, hg'.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hg'⟩ ⟨v, hv'⟩
    (tendsto_neg_atTop_atBot.comp hσ) hlim (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2
      (by simpa using (tendstoLocallyUniformly_comp_realChart_negative_add hconv hdconv).1))⟩

/-- The **compactified moduli space of Floer planes** in `B` with output `x`: the space of these
planes together with the once-broken planes, where the planes close to a once-broken plane `b`, in
the sense of `TauCeti.SymplecticForm.planeBreakingFilter`, form the punctured neighbourhoods of `b`.
Only planes broken once are added, so the space is compact only when planes with output `x` break at
most once; see `TauCeti.SymplecticForm.compactSpace_compactifiedPlaneSpace`. -/
abbrev CompactifiedPlaneSpace (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (Je : ℝ → V → AlmostComplexStructure V)
    {H : ℝ → V → ℝ} {B : Set V} (x : ω.periodicOrbitsIn H B) : Type _ :=
  AdjoinPoints (planeBreakingFilter : ω.BrokenPlaneSpace K J Je x → _)

end Filter

section Hausdorff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {x : ω.periodicOrbitsIn H B}
  (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
    K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
  (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
  (hKt : ContDiff ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
include hKH hH hB hJt hJeq hKs hKt hJ

/-- Connecting trajectories `g` and `g'` from `x` to `y ≠ x` that both break off along a filter of
Floer planes with output `x` are translates of each other. -/
private theorem mk_eq_mk_of_tendsto_passingFilter {y : ω.periodicOrbitsIn H B} (hy : y ≠ x)
    {g g' : ω.connectingTrajectorySpace H Je B x y}
    {l : Filter (ω.floerPlaneSpace K J B fun t ↦ x.val (-t))} [l.NeBot]
    (hg : Tendsto (fun w ↦ w.val.comp negative.realEndLift) l
      ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atBot g.val))
    (hg' : Tendsto (fun w ↦ w.val.comp negative.realEndLift) l
      ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atBot g'.val)) :
    (Quotient.mk _ g' : ω.ConnectingModuliSpace H Je B x y) = Quotient.mk _ g := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  -- Read the negative end as a positive end for the reversed data.
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hKH' := eq_smul_endAngularForm_positive_of_negative hKH
  have hJeq' (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :
      J (realChart positive.cylindricalEndLift ζ) = Je (-ζ.2) :=
    apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ
  obtain ⟨hHs', hJe', -⟩ :=
    contDiff_and_periodic_endData (Je := fun t ↦ Je (-t)) hKH' hH' hJeq' hKs hKt hJ
  have hJet (t : ℝ) (v : V) (hv : v ∈ B) : ω.Tames (Je (-t) v) :=
    ω.tames_endStructure_of_eq (Je := fun t ↦ Je (-t)) (fun z ↦ hJt z v hv) hJeq' t
  obtain ⟨E, hE⟩ := IsFloerPlane.exists_forall_mem_floerPlanes (ω := ω)
    (H := fun t x ↦ -H (-t) x) (Je := fun t ↦ Je (-t)) hKH' hH' hB hJt hJeq'
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))
  -- Choose the two families of shifts.
  obtain ⟨l₁, _, hl₁, hσ, hg₁⟩ := Flow.exists_neBot_of_tendsto_passingFilter hg
  obtain ⟨l₂, _, hl₂, hτ, hg₂⟩ := Flow.exists_neBot_of_tendsto_passingFilter (hg'.comp hl₁)
  have hne : (fun t ↦ y.val (-t)) ≠ fun t ↦ x.val (-t) := fun h ↦
    hy (Subtype.ext (funext fun t ↦ by simpa using congrFun h (-t)))
  obtain ⟨e, he⟩ := exists_eq_comp_add_of_tendstoLocallyUniformly_comp_add hHs' hH' hJe' hB hJet
    (l := l₂) (u := fun p ↦ p.1.1.val ∘ realChart positive.cylindricalEndLift)
    (.of_forall fun p ↦ isFloerHalfCylinder_comp_realChart_of_mem_floerPlanes hKH' hH'
      (Je := fun t ↦ Je (-t)) hJeq' hKs hKt hJ (hE _ _ (isFloerPlane_val p.1.1))
      (isFloerPlane_val p.1.1).tendstoUniformly)
    (tendsto_neg_atBot_atTop.comp (hσ.comp hl₂)) (tendsto_neg_atBot_atTop.comp hτ)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField
      (periodicOrbitsIn.hasDerivAt y))
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField
      (periodicOrbitsIn.hasDerivAt x)) hne
    ((isConnectingTrajectory_val g).comp_neg hH) ((isConnectingTrajectory_val g').comp_neg hH)
    (tendstoLocallyUniformly_comp_realChart_positive (hg₁.comp hl₂))
    (tendstoLocallyUniformly_comp_realChart_positive hg₂)
  refine ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.2 ⟨-e, ContinuousMap.ext fun z ↦ ?_⟩
  have h := he (-z)
  rw [neg_neg] at h
  rw [h, translationFlow_apply]
  congr 1
  ext <;> simp [add_comm]

/-- **The broken limit is unique.** Let `K` and `J` be smooth and equal to `H(t) dt` and `J_e(t)` on
the part `s ≤ -T₀` of the end of the negative plane, for a one-periodic `H`, and let `ω` tame `J` on
the compact set `B`. Then no family of Floer planes in `B` with output `x` breaks into two different
once-broken planes. -/
theorem disjoint_planeBreakingFilter {b b' : ω.BrokenPlaneSpace K J Je x} (hb : b ≠ b') :
    Disjoint (planeBreakingFilter b) (planeBreakingFilter b') := by
  by_contra hdisj
  obtain ⟨l, _, h, h'⟩ : ∃ l, NeBot l ∧ l ≤ planeBreakingFilter b ∧ l ≤ planeBreakingFilter b' :=
    ⟨_, ⟨fun hbot ↦ hdisj (disjoint_iff.2 hbot)⟩, inf_le_left, inf_le_right⟩
  obtain ⟨y, g, u⟩ := b
  obtain ⟨y', g', u'⟩ := b'
  obtain ⟨g, rfl⟩ := Quotient.exists_rep g
  obtain ⟨g', rfl⟩ := Quotient.exists_rep g'
  rw [planeBreakingFilter_mk] at h h'
  obtain ⟨hu, hg⟩ := tendsto_inf.1 (map_le_iff_le_comap.2 h)
  obtain ⟨hu', hg'⟩ := tendsto_inf.1 (map_le_iff_le_comap.2 h')
  -- The planes agree, since limits on compact sets are unique, and hence so do their outputs.
  have huu : u.val = u'.val := tendsto_nhds_unique hu hu'
  have hyy := (isFloerPlane_val u).asymptotic_unique (huu ▸ isFloerPlane_val u')
  obtain rfl : y = y' :=
    Subtype.ext (Subtype.ext (funext fun t ↦ by simpa using congrFun hyy (-t)))
  obtain rfl : u = u' := Subtype.ext huu
  exact hb (by rw [mk_eq_mk_of_tendsto_passingFilter hKH hH hB hJt hJeq hKs hKt hJ y.property
    (tendsto_comap_iff.1 hg') (tendsto_comap_iff.1 hg)])

/-- **The compactified moduli space of Floer planes is Hausdorff**, for data as in
`TauCeti.SymplecticForm.disjoint_planeBreakingFilter`. The orbits of `H` may be degenerate. -/
theorem t2Space_compactifiedPlaneSpace : T2Space (ω.CompactifiedPlaneSpace K J Je x) :=
  AdjoinPoints.t2Space (fun _ _ ↦ interior_mem_planeBreakingFilter)
    (fun _ _ ↦ disjoint_planeBreakingFilter hKH hH hB hJt hJeq hKs hKt hJ)
    disjoint_planeBreakingFilter_nhds

end Hausdorff

section Compactness

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {B : Set F}
  {L : ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
    K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
  (hH : Periodic H 1) (hB : IsCompact B)
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
  (hKt : ContDiff ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJc : ∀ z x, ω.Compatible (J z x))
  {hHs : ContDiff ℝ 2 (uncurry H)}
  (hreg : ∀ y u, ω.IsFloerPlane K J B y u → Surjective
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
  (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc hreg hregEnd

/-- **Floer planes of index one are compact up to once-broken planes.** For regular data as in
`TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`, if `deg x + 1 = dim_ℂ F`, then
every sequence of Floer planes in `B` with output `x` has a subsequence that converges in the moduli
space or breaks into a once-broken plane. -/
theorem exists_subseq_tendsto_nhds_or_planeBreakingFilter {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x + 1 = Module.finrank ℂ F)
    (w : ℕ → ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ((∃ v, Tendsto (w ∘ φ) atTop (𝓝 v)) ∨
      ∃ b : ω.BrokenPlaneSpace K J Je x, Tendsto (w ∘ φ) atTop (planeBreakingFilter b)) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH
    hnd
  have hKH' := eq_smul_endAngularForm_positive_of_negative hKH
  have hJeq' (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :
      J (realChart positive.cylindricalEndLift ζ) = Je (-ζ.2) :=
    apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ
  have hJt (z x) (_ : x ∈ B) := (hJc z x).tames
  have hJeper := (contDiff_and_periodic_and_compatible_endData_negative hKH hH hJeq hKs hKt hJ
    hJc).2.2.1
  obtain ⟨E, hE⟩ := IsFloerPlane.exists_forall_mem_floerPlanes (ω := ω)
    (H := fun t x ↦ -H (-t) x) (Je := fun t ↦ Je (-t)) hKH' hH' hB hJt hJeq'
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))
  have hCZ := orbitConleyZehnderIndex_comp_neg_eq_neg_floerDegree hHs hH hL x (hnd _
    (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x))
  obtain ⟨φ, v, hφ, hlim, -, h⟩ := exists_subseq_tendsto_floerPlanes_or_broken hω hKH' hH'
    hHs.uncurry_neg_comp_neg hB (Je := fun t ↦ Je (-t)) hJeq' hL' hnd' hKs hKt hJ hJc (E := E)
    (fun b u hu ↦ by
      -- A plane of finite energy is asymptotic to an orbit, so its operator is onto.
      obtain ⟨y, -, hy, -⟩ := exists_isFloerPlane_and_tendsto_hamiltonianAction hKH' hH' hB hJt
        (Je := fun t ↦ Je (-t)) hJeq' hL' hnd' hKs hKt hJ (contDiff_one_of_mem_floerPlanes hu)
        (apply_mem_of_mem_floerPlanes hu) (isComplexLinearMap_of_mem_floerPlanes hu)
      exact hreg y u hy)
    (fun _ _ _ hv hns ↦ hv.surjective_floerSobolevOperator_of_neg_comp_neg hns hH hJeper hregEnd)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField
      (periodicOrbitsIn.hasDerivAt x))
    (hCZ.trans (by
      have : (floerDegree hHs x : ℝ) + 1 = Module.finrank ℂ F := by exact_mod_cast hx
      linarith))
    (fun n ↦ hE _ _ (isFloerPlane_val (w n))) fun n ↦ (isFloerPlane_val (w n)).tendstoUniformly
  have hvc : Continuous v := hlim.continuous (.of_forall fun n ↦ (w (φ n)).val.continuous)
  have hlim' : Tendsto (fun n ↦ (w (φ n)).val) atTop (𝓝 ⟨v, hvc⟩) :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 hlim
  -- The limit is a Floer plane for each loop to which its end converges.
  have hmem {a : ℝ} {y : ℝ → F}
      (hv : v ∈ ω.floerPlanes K J (fun t x ↦ -H (-t) x) B E a)
      (hy : TendstoUniformly (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) y
        atTop) : (⟨v, hvc⟩ : C(ℝ × ℝ, F)) ∈ ω.floerPlaneSpace K J B y :=
    mem_floerPlaneSpace.2 ⟨contDiff_one_of_mem_floerPlanes hv, apply_mem_of_mem_floerPlanes hv,
      isComplexLinearMap_of_mem_floerPlanes hv, hy⟩
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨hv, hvx⟩ | ⟨y, hy, g, σ, hCZy, hv, hvy, -, hg, -, -, hσ, hconv, hdconv⟩ := h
  · exact .inl ⟨⟨_, hmem hv hvx⟩, tendsto_subtype_rng.2 hlim'⟩
  · refine .inr (exists_tendsto_planeBreakingFilter_of_positive hH hB.isClosed (hmem hv hvy) ?_ hy
      hg hσ hlim' hconv hdconv)
    rintro rfl
    linarith

/-- **The compactified moduli space of Floer planes of index one is compact.** For regular data as
in `TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`, if `deg x + 1 = dim_ℂ F`, then
the space of Floer planes and once-broken Floer planes in `B` with output `x` is compact. -/
theorem compactSpace_compactifiedPlaneSpace {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x + 1 = Module.finrank ℂ F) :
    CompactSpace (ω.CompactifiedPlaneSpace K J Je x) := by
  have := finite_brokenPlaneSpace hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg hregEnd hx
  refine AdjoinPoints.compactSpace fun U hUo hU ↦ IsSeqCompact.isCompact fun w hw ↦ ?_
  -- A sequence outside a member of each breaking filter cannot break.
  obtain ⟨φ, hφ, ⟨v, hv⟩ | ⟨b, hb⟩⟩ := exists_subseq_tendsto_nhds_or_planeBreakingFilter hω hKH hH
    hB hJeq hL hnd hKs hKt hJ hJc hreg hregEnd hx w
  · exact ⟨v, (isOpen_iUnion hUo).isClosed_compl.mem_of_tendsto hv (.of_forall fun n ↦ hw (φ n)),
      φ, hφ, hv⟩
  · obtain ⟨n, hn⟩ := (hb.eventually (hU b)).exists
    exact (hw (φ n) (mem_iUnion.2 ⟨b, hn⟩)).elim

end Compactness

end TauCeti.SymplecticForm
