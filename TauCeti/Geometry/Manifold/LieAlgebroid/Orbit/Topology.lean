/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.WithTopology
public import TauCeti.Geometry.Manifold.LieAlgebroid.Orbit.Chart
import Mathlib.Topology.DiscreteQuotient
import TauCeti.Geometry.Manifold.ConstantRank.Image
import TauCeti.Geometry.Manifold.Flow.SpanningFamily
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# The orbit topology of a Lie algebroid

Let `A` be a smooth Lie algebroid of finite rank over a finite-dimensional Hausdorff manifold `M`
without boundary, with anchor `ρ`. Its **orbit topology** `TauCeti.LieAlgebroid.orbitTopology` is
Sussmann's topology on `M`: the finest topology in which every composite flow

`t ↦ φ^ρ(a 0)_(t 0) ∘ ⋯ ∘ φ^ρ(a (k-1))_(t (k-1)) x`

of complete anchors of smooth sections is continuous. It is finer than the topology of `M`, so it
is Hausdorff, and every orbit is open in it. On each orbit it is meant as the orbit's intrinsic
(leaf) topology, which is in general not the subspace topology: for the irrational flow on the
torus the orbits are dense lines, which should carry the topology of `ℝ`.

The orbit charts `φ` of `TauCeti.Geometry.Manifold.LieAlgebroid.Orbit.Chart`, restricted to an
open set on which they are injective immersions, are open embeddings into the orbit topology
(`TauCeti.LieAlgebroid.isOpenEmbedding_orderedFlowOf_anchorField`); the restriction is needed, as
the full composite flow may be periodic. Every point has such a restricted chart on a neighbourhood
of `0` (`TauCeti.LieAlgebroid.exists_isOpenEmbedding_orbitChart`). The key step is that a
composite flow `ψ` of complete anchors through a point `φ t₀` of a chart `φ`, say `ψ_{s₀} y = φ t₀`,
stays in the chart image near that time
(`TauCeti.LieAlgebroid.eventually_orderedFlowOf_mem_image_orderedFlowOf`). The map
`F (s, t) = ψ_s (ψ_{s₀}⁻¹ (φ t))` has derivative with values in the anchor distribution, of
dimension `k` along the orbit, and restricts to `φ` on the slice `s = s₀`. By the constant rank
theorem, near `(s₀, t₀)` its image is that of the slice
(`ContMDiffOn.eventually_apply_mem_image_comp`).

## Main definitions

* `TauCeti.LieAlgebroid.orbitTopology`: the orbit topology on the base of a Lie algebroid.

## Main results

* `TauCeti.LieAlgebroid.isOpen_orbitTopology_iff`: a set is open in the orbit topology exactly
  when its preimages under all composite flows of complete anchors are open.
* `TauCeti.LieAlgebroid.continuous_orbitTopology_iff`: its universal property, a map out of it is
  continuous exactly when its composites with these flows are.
* `TauCeti.LieAlgebroid.orbitTopology_le`: the orbit topology is finer than the topology of `M`.
* `TauCeti.LieAlgebroid.t2Space_orbitTopology`: it is Hausdorff.
* `TauCeti.LieAlgebroid.isOpen_orbit_orbitTopology`: orbits are open in it.
* `TauCeti.LieAlgebroid.preimage_ofTopology_orbit_eq_connectedComponent` and
  `TauCeti.LieAlgebroid.isConnected_preimage_ofTopology_orbit`: orbits are the connected components
  for the orbit topology.
* `TauCeti.LieAlgebroid.mem_nhds_of_isOpen_orbitTopology`: where the anchor is onto, it agrees with
  the topology of `M`.
* `TauCeti.LieAlgebroid.orbitTopology_eq_bot_of_anchor_eq_zero` and
  `TauCeti.LieAlgebroid.orbitTopology_tangent`: for zero anchor it is discrete, and for the tangent
  algebroid it is the topology of `M`.
* `TauCeti.LieAlgebroid.eventually_orderedFlowOf_mem_image_orderedFlowOf`: composite flows through
  a chart stay in it.
* `TauCeti.LieAlgebroid.isOpenEmbedding_orderedFlowOf_anchorField`: orbit charts restricted to an
  open set on which they are injective immersions are open embeddings into the orbit topology.
* `TauCeti.LieAlgebroid.exists_isOpenEmbedding_orbitChart`: every point has such a chart.

## References

* H. J. Sussmann, *Orbits of families of vector fields and integrability of distributions*,
  Trans. Amer. Math. Soc. 180 (1973), 171–188.
* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Theorem 4.1 and Lemma 4.2 (for Poisson
  manifolds).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set Filter TopologicalSpace Topology
open scoped ContDiff Topology

namespace TauCeti

namespace LieAlgebroid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [tM : TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : LieAlgebroid I F V)

/-- The **orbit topology** of a Lie algebroid: the finest topology on its base in which every
composite flow `t ↦ φ^ρ(a 0)_(t 0) ∘ ⋯ ∘ φ^ρ(a (k-1))_(t (k-1)) x` of complete anchors of smooth
sections is continuous. -/
@[instance_reducible]
def orbitTopology : TopologicalSpace M :=
  ⨆ (k : ℕ) (a : Fin k → Cₛ^∞⟮I; F, V⟯) (_ : ∀ i, IsCompleteVectorField (A.anchorField (a i)))
    (x : M), coinduced (fun t : Fin k → ℝ ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x)
      inferInstance

/-- A set is open in the orbit topology exactly when its preimages under all composite flows of
complete anchors are open. -/
theorem isOpen_orbitTopology_iff {U : Set M} :
    IsOpen[A.orbitTopology] U ↔ ∀ (k : ℕ) (a : Fin k → Cₛ^∞⟮I; F, V⟯),
      (∀ i, IsCompleteVectorField (A.anchorField (a i))) → ∀ x : M,
        IsOpen ((fun t : Fin k → ℝ ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- Composite flows of complete anchors are continuous for the orbit topology. -/
theorem continuous_orderedFlowOf_orbitTopology {k : ℕ} {a : Fin k → Cₛ^∞⟮I; F, V⟯}
    (hc : ∀ i, IsCompleteVectorField (A.anchorField (a i))) (x : M) :
    Continuous[_, A.orbitTopology]
      (fun t : Fin k → ℝ ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) :=
  continuous_iff_coinduced_le.2 <| le_iSup_of_le k <| le_iSup_of_le a <| le_iSup_of_le hc <|
    le_iSup_of_le x le_rfl

/-- **The universal property of the orbit topology.** A map out of `M` with the orbit topology is
continuous exactly when its composites with all composite flows of complete anchors are
continuous. -/
theorem continuous_orbitTopology_iff {Y : Type*} [TopologicalSpace Y] {f : M → Y} :
    Continuous[A.orbitTopology, _] f ↔ ∀ (k : ℕ) (a : Fin k → Cₛ^∞⟮I; F, V⟯),
      (∀ i, IsCompleteVectorField (A.anchorField (a i))) → ∀ x : M,
        Continuous fun t : Fin k → ℝ ↦ f (orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom, comp_def]

/-- **The orbit topology is finer than the topology of the base.** -/
theorem orbitTopology_le [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] :
    A.orbitTopology ≤ tM :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hc ↦ iSup_le fun x ↦
    continuous_iff_coinduced_le.1 (A.contMDiff_orderedFlowOf_anchorField hc x).continuous

/-- **The orbit topology is Hausdorff.** -/
theorem t2Space_orbitTopology [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] :
    T2Space (WithTopology M A.orbitTopology) :=
  T2Space.of_injective_continuous (WithTopology.ofTopology_injective _)
    (continuous_le_rng A.orbitTopology_le (WithTopology.continuous_ofTopology A.orbitTopology))

/-- **Orbits are open in the orbit topology.** A composite flow of anchors from `y` stays in the
orbit of `y`, which is either the orbit of `x` or disjoint from it. -/
theorem isOpen_orbit_orbitTopology (x : M) : IsOpen[A.orbitTopology] (A.orbit x) := by
  refine A.isOpen_orbitTopology_iff.2 fun k a _ y ↦ ?_
  rcases A.orbit_eq_or_disjoint x y with h | h
  · have hU : (fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t y) ⁻¹' A.orbit x = univ :=
      eq_univ_of_forall fun t ↦ by rw [mem_preimage, h]; exact A.orderedFlowOf_mem_orbit a t y
    rw [hU]
    exact isOpen_univ
  · have hU : (fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t y) ⁻¹' A.orbit x = ∅ :=
      eq_empty_of_forall_notMem fun t ht ↦ h.notMem_of_mem_left ht (A.orderedFlowOf_mem_orbit a t y)
    rw [hU]
    exact isOpen_empty

/-- **Orbits are the connected components for the orbit topology**: the orbit of `x`, as a subset of
`M` with the orbit topology, is the connected component of `x`. -/
theorem preimage_ofTopology_orbit_eq_connectedComponent [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] (x : M) :
    WithTopology.ofTopology ⁻¹' A.orbit x =
      connectedComponent (WithTopology.toTopology A.orbitTopology x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · -- Each step of the orbit relation stays in one component, as the flow of a compactly supported
    -- section is continuous in time for the orbit topology.
    have h : A.orbitRel ≤
        Setoid.ker fun z ↦ connectedComponent (WithTopology.toTopology A.orbitTopology z) :=
      A.orbitRel_le_iff.2 fun a t z ht ↦ Setoid.ker_def.2 <| connectedComponent_eq <| by
        obtain ⟨b, hb, hbt⟩ := A.exists_isCompact_tsupport_flowOf_anchorField_eq a ht
        have hcont : Continuous fun s : ℝ ↦
            WithTopology.toTopology A.orbitTopology (flowOf (A.anchorField b) s z) := by
          -- The middle space is `M` with the orbit topology, not with its own topology.
          have := @Continuous.comp _ _ _ _ A.orbitTopology _ _ _
            (WithTopology.continuous_toTopology A.orbitTopology)
            (A.continuous_orderedFlowOf_orbitTopology (k := 1) (a := fun _ ↦ b)
              (fun _ ↦ A.isCompleteVectorField_anchorField hb) z)
          refine (this.comp (continuous_pi fun _ ↦ continuous_id)).congr fun s ↦ ?_
          simp [orderedFlowOf_succ]
        rw [← hbt t right_mem_uIcc]
        refine (isPreconnected_range hcont).subset_connectedComponent ⟨0, ?_⟩ (mem_range_self t)
        simp
    have hxy := Setoid.ker_def.1 (Setoid.le_def.1 h (A.mem_orbit_iff.1 hy))
    rw [WithTopology.toTopology_ofTopology] at hxy
    exact hxy ▸ mem_connectedComponent
  · -- The orbits are the classes of a discrete quotient, hence closed.
    have hrel (z : WithTopology M A.orbitTopology) :
        {y | A.orbitRel.comap WithTopology.ofTopology z y} =
          WithTopology.ofTopology ⁻¹' A.orbit (WithTopology.ofTopology z) :=
      Set.ext fun _ ↦ A.mem_orbit_iff.symm
    let S : DiscreteQuotient (WithTopology M A.orbitTopology) :=
      ⟨A.orbitRel.comap WithTopology.ofTopology, fun z ↦ (congrArg IsOpen (hrel z)).mpr <|
        (WithTopology.isOpen_iff _).2 (A.isOpen_orbit_orbitTopology (WithTopology.ofTopology z))⟩
    exact ((S.isClopen_setOfPred_rel (WithTopology.toTopology A.orbitTopology x)
      ).connectedComponent_subset (S.refl _)).trans (hrel _).subset

/-- **Orbits are connected in the orbit topology.** This is stronger than
`TauCeti.LieAlgebroid.isConnected_orbit`, as the orbit topology is finer than that of `M`. -/
theorem isConnected_preimage_ofTopology_orbit [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] (x : M) :
    IsConnected (WithTopology.ofTopology ⁻¹' A.orbit x : Set (WithTopology M A.orbitTopology)) :=
  A.preimage_ofTopology_orbit_eq_connectedComponent x ▸ isConnected_connectedComponent

/-- **For zero anchor the orbit topology is discrete**: every orbit is a point. -/
theorem orbitTopology_eq_bot_of_anchor_eq_zero {A : LieAlgebroid I F V} (hA : A.anchor = 0) :
    A.orbitTopology = ⊥ :=
  eq_bot_of_singletons_open fun x ↦
    A.orbit_eq_singleton_of_anchor_eq_zero hA x ▸ A.isOpen_orbit_orbitTopology x

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F V I] [I.Boundaryless]

/-- **Where the anchor is onto, the orbit topology is the topology of the base.** If the anchor is
onto the tangent space at `y`, every set containing `y` and open in the orbit topology is a
neighbourhood of `y` in `M`: a composite flow of anchors spanning at `y` is a submersion at the
times zero, hence open there. -/
theorem mem_nhds_of_isOpen_orbitTopology {y : M} (hy : A.anchorDistribution y = ⊤) {U : Set M}
    (hU : IsOpen[A.orbitTopology] U) (hyU : y ∈ U) : U ∈ 𝓝 y := by
  obtain ⟨a, hac, -, hspan⟩ := A.exists_linearIndependent_anchorField_span_eq y
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hc (i) := A.isCompleteVectorField_anchorField (hac i)
  let φ : (Fin (finrank ℝ (A.anchorDistribution y)) → ℝ) → M :=
    fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t y
  have hsurj := surjective_mfderiv_orderedFlowOf_zero
    (fun i ↦ (A.anchorField (a i)).contMDiff.of_le (by simp)) hc (hspan.trans hy)
  have hsub : IsSubmersionAt 𝓘(ℝ, Fin (finrank ℝ (A.anchorDistribution y)) → ℝ) I ∞ φ 0 :=
    ((A.contMDiff_orderedFlowOf_anchorField hc y).contMDiffOn
      |>.isSubmersionAtOfComplement_of_surjective_mfderiv isOpen_univ (mem_univ _) (by simp)
        hsurj).isSubmersionAt
  obtain ⟨O, hO, hO0, hOimage⟩ := hsub.exists_isOpen_forall_isOpen_image
  have hφ0 : φ 0 = y := congrFun (orderedFlowOf_zero _) y
  have hpre : IsOpen (φ ⁻¹' U) := A.isOpen_orbitTopology_iff.1 hU _ a hc y
  refine Filter.mem_of_superset ((hOimage _ inter_subset_left (hO.inter hpre)).mem_nhds
    ⟨0, ⟨hO0, by rwa [mem_preimage, hφ0]⟩, hφ0⟩) ?_
  rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
  exact ht

/-- **The orbit topology of the tangent algebroid is the topology of the base.** -/
@[simp]
theorem orbitTopology_tangent : (tangent I M).orbitTopology = tM := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine le_antisymm (tangent I M).orbitTopology_le
    (TopologicalSpace.le_def.2 fun U hU ↦ isOpen_iff_mem_nhds.2 fun y hy ↦ ?_)
  exact (tangent I M).mem_nhds_of_isOpen_orbitTopology
    (anchorDistribution_tangent y) hU hy

variable [FiniteDimensional ℝ F]

variable {k m : ℕ} {a : Fin k → Cₛ^∞⟮I; F, V⟯} {b : Fin m → Cₛ^∞⟮I; F, V⟯}

/-- **Composite flows through a chart stay in it.** Let `a i` be `k` smooth sections with complete
anchors, `k` being at least the rank of the anchor at `x`, whose composite flow
`φ t = φ^ρ(a 0)_(t 0) ∘ ⋯ ∘ φ^ρ(a (k-1))_(t (k-1)) x` has an injective derivative at `t₀`. If a
composite flow `ψ` of complete anchors from `y` passes through `φ t₀` at the times `s₀`, then for
every neighbourhood `W` of `t₀`, `ψ s` lies in `φ W` for all `s` near `s₀`. -/
theorem eventually_orderedFlowOf_mem_image_orderedFlowOf
    (hca : ∀ i, IsCompleteVectorField (A.anchorField (a i))) {x : M}
    (hk : finrank ℝ (A.anchorDistribution x) ≤ k) {t₀ : Fin k → ℝ}
    (hinj : Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) I
      (fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) t₀))
    (hcb : ∀ i, IsCompleteVectorField (A.anchorField (b i))) {y : M} {s₀ : Fin m → ℝ}
    (hy : orderedFlowOf (fun i ↦ A.anchorField (b i)) s₀ y =
      orderedFlowOf (fun i ↦ A.anchorField (a i)) t₀ x)
    {W : Set (Fin k → ℝ)} (hW : W ∈ 𝓝 t₀) :
    ∀ᶠ s in 𝓝 s₀, orderedFlowOf (fun i ↦ A.anchorField (b i)) s y ∈
      (fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) '' W := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let φ : (Fin k → ℝ) → M := fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x
  -- The reversed flow of `b` for the times `s₀`, which takes `φ t₀` back to `y`.
  let Θ : M → M := orderedFlowOf (fun i ↦ A.anchorField (b i.rev)) (fun i ↦ -s₀ i.rev)
  -- Running the flow of `b` from `Θ (φ t)` instead of from `y`.
  let G : (Fin m → ℝ) × (Fin k → ℝ) → M :=
    fun p ↦ orderedFlowOf (fun i ↦ A.anchorField (b i)) p.1 (Θ (φ p.2))
  have hvb (i : Fin m) := (A.anchorField (b i)).contMDiff.of_le (m := 1) (by simp)
  have hslice : G ∘ (fun t ↦ (s₀, t)) = φ :=
    funext fun t ↦ orderedFlowOf_orderedFlowOf_rev_neg hvb hcb s₀ _
  have hφ : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ φ := A.contMDiff_orderedFlowOf_anchorField hca x
  have hΘ : ContMDiff I I ∞ Θ :=
    (contMDiff_orderedFlowOf_uncurry (n := (⊤ : ℕ∞)) (by simp)
      (fun i ↦ (A.anchorField (b i.rev)).contMDiff) fun i ↦ hcb i.rev).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hG : ContMDiff (𝓘(ℝ, Fin m → ℝ).prod 𝓘(ℝ, Fin k → ℝ)) I ∞ G :=
    (contMDiff_orderedFlowOf_uncurry (n := (⊤ : ℕ∞)) (by simp)
      (fun i ↦ (A.anchorField (b i)).contMDiff) hcb).comp
      (contMDiff_fst.prodMk (hΘ.comp (hφ.comp contMDiff_snd)))
  -- The derivative of `G` takes values in the anchor distribution, which has dimension at most `k`
  -- along the orbit of `x`.
  have hrank (p : (Fin m → ℝ) × (Fin k → ℝ)) :
      mfderivRank (𝓘(ℝ, Fin m → ℝ).prod 𝓘(ℝ, Fin k → ℝ)) I G p ≤ finrank ℝ (Fin k → ℝ) := by
    have hfin : finrank ℝ (A.anchorDistribution (G p)) = finrank ℝ (A.anchorDistribution x) :=
      (A.finrank_anchorDistribution_of_mem_orbit (A.orderedFlowOf_mem_orbit b p.1 _)).trans <|
        (A.finrank_anchorDistribution_of_mem_orbit
          (A.orderedFlowOf_mem_orbit (fun i ↦ b i.rev) _ _)).trans
          (A.finrank_anchorDistribution_of_mem_orbit (A.orderedFlowOf_mem_orbit a p.2 x))
    rw [Module.finrank_fin_fun]
    refine (A.mfderivRank_le_finrank_anchorDistribution fun w ↦ ?_).trans (hfin.le.trans hk)
    refine A.mfderiv_orderedFlowOf_anchorField_comp_apply_mem hcb (g := Prod.fst)
      (f := fun p ↦ Θ (φ p.2)) mdifferentiableAt_fst (fun w ↦ ?_) w
    refine A.mfderiv_orderedFlowOf_anchorField_comp_apply_mem (a := fun i ↦ b i.rev)
      (fun i ↦ hcb i.rev) (g := fun _ i ↦ -s₀ i.rev) (f := φ ∘ Prod.snd)
      mdifferentiableAt_const (fun w ↦ ?_) w
    rw [mfderiv_comp p (hφ.mdifferentiableAt (by simp)) mdifferentiableAt_snd]
    exact A.mfderiv_orderedFlowOf_anchorField_apply_mem hca x p.2 _
  have himage := (hG.contMDiffOn (s := univ)).eventually_apply_mem_image_comp isOpen_univ
    (by simp) (g := fun t ↦ (s₀, t)) (contMDiff_const.prodMk contMDiff_id).contMDiffAt (mem_univ _)
    (fun p _ ↦ hrank p) (by rwa [hslice]) hW
  rw [hslice] at himage
  filter_upwards [((Continuous.prodMk_left t₀).tendsto s₀).eventually himage]
    with s hs
  have hGs : G (s, t₀) = orderedFlowOf (fun i ↦ A.anchorField (b i)) s y := by
    simp only [G, Θ, φ]
    rw [← hy, orderedFlowOf_rev_neg_orderedFlowOf hvb hcb]
  rwa [hGs] at hs

/-- **Orbit charts are open embeddings into the orbit topology.** Let `a i` be `k` smooth sections
with complete anchors, `k` being at least the rank of the anchor at `x`. On an open set `U` on which
the composite flow `t ↦ φ^ρ(a 0)_(t 0) ∘ ⋯ ∘ φ^ρ(a (k-1))_(t (k-1)) x` is injective with injective
derivative, it is an open embedding into the orbit topology. -/
theorem isOpenEmbedding_orderedFlowOf_anchorField
    (hca : ∀ i, IsCompleteVectorField (A.anchorField (a i))) {x : M}
    (hk : finrank ℝ (A.anchorDistribution x) ≤ k) {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    (hinj : ∀ t ∈ U, Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) I
      (fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) t))
    (hinjOn : InjOn (fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) U) :
    IsOpenEmbedding fun t : U ↦ WithTopology.toTopology A.orbitTopology
      (orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) := by
  set φ : (Fin k → ℝ) → M := fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x
  have hcomp : (fun t : U ↦ WithTopology.toTopology A.orbitTopology (φ t)) =
      WithTopology.toTopology A.orbitTopology ∘ φ ∘ Subtype.val := by
    funext t
    rw [comp_apply, comp_apply]
  rw [hcomp]
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · -- The middle space is `M` with the orbit topology, not with its own topology.
    exact (@Continuous.comp _ _ _ _ A.orbitTopology _ _ _
      (WithTopology.continuous_toTopology A.orbitTopology)
      (A.continuous_orderedFlowOf_orbitTopology hca x)).comp continuous_subtypeVal
  · exact (WithTopology.toTopology_injective _).comp (hinjOn.injective)
  -- The image of an open set `W ⊆ U` has open preimages under all composite flows `ψ`: near a time
  -- `s₀` at which `ψ` meets `φ W`, it stays in `φ W`.
  intro W hW
  obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
  rw [WithTopology.isOpen_iff, image_comp, image_comp, Subtype.image_preimage_val,
    preimage_image_eq _ (WithTopology.toTopology_injective _)]
  refine A.isOpen_orbitTopology_iff.2 fun m b hcb y ↦ isOpen_iff_mem_nhds.2 fun s₀ hs₀ ↦ ?_
  obtain ⟨t₀, ⟨ht₀U, ht₀W⟩, ht₀⟩ := hs₀
  exact A.eventually_orderedFlowOf_mem_image_orderedFlowOf hca hk (hinj t₀ ht₀U) hcb ht₀.symm
    (inter_mem (hU.mem_nhds ht₀U) (hW'.mem_nhds ht₀W))

/-- **Every point has an orbit chart that is an open embedding into the orbit topology.** At every
point `x` there are `r = finrank ℝ (ρ(A_x))` compactly supported smooth sections and an open
neighbourhood `U` of `0` in `ℝʳ` on which the composite flow `φ` of their anchors from `x` is an
injective immersion and an open embedding into the orbit topology. -/
theorem exists_isOpenEmbedding_orbitChart (x : M) :
    ∃ (a : Fin (finrank ℝ (A.anchorDistribution x)) → Cₛ^∞⟮I; F, V⟯)
      (U : Set (Fin (finrank ℝ (A.anchorDistribution x)) → ℝ)),
      (∀ i, IsCompact (a i).tsupport) ∧ IsOpen U ∧ 0 ∈ U ∧
      (∀ t ∈ U, IsImmersionAt 𝓘(ℝ, Fin (finrank ℝ (A.anchorDistribution x)) → ℝ) I ∞
        (fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) t) ∧
      InjOn (fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) U ∧
      IsOpenEmbedding fun t : U ↦ WithTopology.toTopology A.orbitTopology
        (orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) := by
  obtain ⟨a, hac, hli, -⟩ := A.exists_linearIndependent_anchorField_span_eq x
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc (i) := A.isCompleteVectorField_anchorField (hac i)
  let φ : (Fin (finrank ℝ (A.anchorDistribution x)) → ℝ) → M :=
    fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x
  have himm := eventually_isImmersionAt_orderedFlowOf le_top
    (fun i ↦ (A.anchorField (a i)).contMDiff) hc hli
  obtain ⟨S, hS, hSinj⟩ := ((A.contMDiff_orderedFlowOf_anchorField hc x).contMDiffAt
    (x := 0)).exists_mem_nhds_injOn (by simp) (himm.self_of_nhds.mfderiv_injective (by simp))
  obtain ⟨U, hUS, hU, hU0⟩ := mem_nhds_iff.1 (inter_mem hS himm)
  have hUimm (t : _) (ht : t ∈ U) := (hUS ht).2
  have hUinj : InjOn φ U := hSinj.mono fun t ht ↦ (hUS ht).1
  exact ⟨a, U, hac, hU, hU0, hUimm, hUinj, A.isOpenEmbedding_orderedFlowOf_anchorField hc le_rfl hU
    (fun t ht ↦ (hUimm t ht).mfderiv_injective (by simp)) hUinj⟩

end LieAlgebroid

end TauCeti
