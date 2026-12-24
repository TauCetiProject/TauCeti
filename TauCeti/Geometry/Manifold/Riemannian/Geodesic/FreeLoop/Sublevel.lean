/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Colimit
public import TauCeti.Topology.MetricSpace.DiscreteEnergy.Cyclic

/-!
# The free loop space as the colimit of the energy sublevels of broken geodesics

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and let `r` be a
radius such that the tangent ball of radius `r` at every point is a normal domain. A closed broken
geodesic with `n + 1` breaks is recorded by its vertices `q ∈ Mⁿ⁺¹`, and for unit time steps its
energy is `E(q) = ½ ∑ᵢ d(qᵢ, qᵢ₋₁)²`. For a cut-off `c` with `√(2c) < r` the edges of the tuples in
the energy carrier

`𝓔ⁿM = {q ∈ Mⁿ⁺¹ | E(q) < c}`

are shorter than `r`, so the closed broken geodesic through such a tuple is defined. Repeating the
first vertex keeps the energy, so the carriers form a sequence `𝓔⁰M → 𝓔¹M → ⋯`
(`TauCeti.cyclicDiscreteEnergyFunctor`), and the broken geodesics form a cocone over it with apex
the free loop space `𝓛M` (`TauCeti.Manifold.cyclicDiscreteEnergyCocone`). For loops of period `1`
with `n + 1` equal steps the carrier is the set of closed broken geodesics of energy less than
`(n + 1) c` (`TauCeti.cyclicDiscreteEnergyStrictSublevel_const`), so the energy bound grows with
the number of breaks.

This file shows that the carriers approximate the free loop space as Abouzaid's distance cuts
`{q | d(qᵢ, qᵢ₋₁) ≤ δᵢ}` do: for `c > 0`, the map `colimₙ 𝓔ⁿM → 𝓛M` is a weak homotopy equivalence
(`TauCeti.Manifold.isWeakHomotopyEquivalence_desc_cyclicDiscreteEnergyCocone`), and
`Hₘ(𝓛M; V) = colimₙ Hₘ(𝓔ⁿM; V)`
(`TauCeti.Manifold.isColimitMapCoconeSingularHomologyCyclicDiscreteEnergyCocone`). The same holds
over a union of path components of `𝓛M`, such as the contractible loops. A distance cut is a closed
set given by one inequality for each edge, while the carrier `𝓔ⁿM` is an open sublevel of a single
function which is smooth on it (`TauCeti.Manifold.contMDiffOn_cyclicDiscreteEnergy_strictSublevel`),
as Morse theory asks for.

## The argument

The carriers lie in the distance cuts with the constant cut-off `√(2c)`
(`TauCeti.cyclicDiscreteEnergyToDistanceCut`), and the distance cuts deform back into them.

* **Sampling lowers the energy.** The broken geodesic through a tuple of the `n`-th distance cut has
  length at most `(n + 1) √(2c)`, so `N + 1` equally spaced samples of it have energy at most
  `(n + 1)² c / (N + 1)`, which is less than `c` once `(n + 1)² < N + 1`.
* **Sliding does not raise the energy.** The vertices of `q` slide along the broken geodesic
  through `q` to its equally spaced samples
  (`TauCeti.Manifold.cyclicDistanceCutSampleBrokenGeodesicHomotopy`). At the time `s` of the slide
  each edge is at most `(1 - s) d(qᵢ, qᵢ₋₁) + s L / (n + 1)`, for `L` the length, so convexity of
  the square and the Cauchy–Schwarz inequality `L² ≤ 2 (n + 1) E(q)` bound the energy by `E(q)`
  (`TauCeti.Manifold.cyclicDiscreteEnergy_cyclicDistanceCutSampleBrokenGeodesicHomotopy_le`).

So the slide of the later stage deforms the map of the sequence of distance cuts into the carrier,
and keeps the carrier in itself. The coherent approximation of `𝓛M` by the distance cuts
(`TauCeti.Manifold.isCoherentCompactApprox_cyclicDistanceCutCocone`) therefore passes to the
carriers (`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.precompose`).

## Main definitions

* `TauCeti.Manifold.cyclicDiscreteEnergyCocone`: the closed broken geodesics as a cocone over the
  sequence of energy carriers.
* `TauCeti.Manifold.isColimitMapCoconeSingularHomologyCyclicDiscreteEnergyCocone`,
  `TauCeti.Manifold.isColimitMapCoconeSingularHomologyRestrictPreimageCyclicDiscreteEnergyCocone`:
  the singular homology of the free loop space, or of a union of its path components, is the colimit
  of the singular homology of the energy carriers.

## Main results

* `TauCeti.Manifold.cyclicDiscreteEnergy_cyclicDistanceCutSampleBrokenGeodesicHomotopy_le`: the
  energy does not increase along the slide.
* `TauCeti.Manifold.isCoherentCompactApprox_cyclicDiscreteEnergyCocone`: the energy carriers
  approximate the free loop space coherently on compact sets.
* `TauCeti.Manifold.isWeakHomotopyEquivalence_desc_cyclicDiscreteEnergyCocone`,
  `TauCeti.Manifold.isWeakHomotopyEquivalence_desc_restrictPreimage_cyclicDiscreteEnergyCocone`:
  the map from the colimit of the energy carriers to the free loop space, or to a union of its path
  components, is a weak homotopy equivalence.

## References

* J. Milnor, *Morse theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, arXiv:2308.06104, §13.2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

open AlgebraicTopology Bundle CategoryTheory Limits Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

universe u

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))

/-! ### The energy along the slide and of the samples -/

/-- **The edges along the slide.** While the vertices of a tuple `q` of a distance cut slide along
the closed broken geodesic through `q` to its `n + 1` equally spaced samples, the edge `i` at the
time `s` is at most `(1 - s) d(qᵢ, qᵢ₋₁) + s L / (n + 1)`, for `L` the total length of the edges. -/
theorem cyclicDistanceCutSampleBrokenGeodesicHomotopy_mem_cyclicDistanceCut {n : ℕ}
    {δ : Fin (n + 1) → ℝ} {δ' : Fin (n + 0 + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (hδδ' : ∀ j : Fin (n + 0 + 1), δ ⟨j - 0, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((n + 0 + 1 : ℕ) : ℝ) * δ' j) (s : unitInterval)
    (q : cyclicDistanceCut (X := M) δ) :
    (cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (k := 0) hδ hδδ' hm (s, q) :
        Fin (n + 0 + 1) → M) ∈
      cyclicDistanceCut fun i ↦ (1 - (s : ℝ)) * dist (q.val i) (q.val (i - 1)) +
        s * ((∑ j, dist (q.val j) (q.val (j - 1))) / (n + 1)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlen : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) =
      ∑ j, dist (q.val j) (q.val (j - 1)) := by
    rw [cyclicDistanceCutBrokenGeodesic_apply, length_brokenGeodesicLoop, NNReal.coe_sum]
    simp only [coe_nnDist]
  -- The vertex times have the edges of `q` as gaps, the equally spaced times have the gap
  -- `L / (n + 1)`, and the geodesic is `1`-Lipschitz.
  have hvertex : (fun j : Fin (n + 0 + 1) ↦
      Fin.partialSum (fun i ↦ nnDist (q.val i) (q.val (i + 1)))
        (Fin.castSucc ⟨j - 0, by omega⟩)) ∈
        cyclicDistanceCutTimes (cyclicDistanceCutBrokenGeodesic hr hδ q).length
          fun i ↦ dist (q.val i) (q.val (i - 1)) := by
    rw [cyclicDistanceCutBrokenGeodesic_apply, length_brokenGeodesicLoop_eq_partialSum]
    exact partialSum_mem_cyclicDistanceCutTimes (k := 0)
      (δ := fun i ↦ dist (q.val i) (q.val (i - 1))) (δ' := fun i ↦ dist (q.val i) (q.val (i - 1)))
      (q := q.val) (fun _ ↦ le_rfl) (mem_cyclicDistanceCut.2 fun _ ↦ le_rfl)
  have hequal := mul_div_mem_cyclicDistanceCutTimes (m := n + 0)
    (δ := fun _ ↦ (∑ j, dist (q.val j) (q.val (j - 1))) / (n + 1))
    (L := (cyclicDistanceCutBrokenGeodesic hr hδ q).length) fun _ ↦ by
      rw [hlen]
      push_cast
      rw [add_zero, mul_div_cancel₀ _ hn.ne']
  have hLip : LipschitzWith 1 (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath := by
    rw [cyclicDistanceCutBrokenGeodesic_apply]
    exact lipschitzWith_brokenGeodesicLoop hr _ _ _
  have hmem := MooreFreeLoopSpace.apply_mem_cyclicDistanceCut hLip
    (combo_mem_cyclicDistanceCutTimes hvertex hequal s)
  convert hmem using 2 with j
  rw [coe_cyclicDistanceCutSampleBrokenGeodesicHomotopy_apply, slideTimes_def]

/-- **The energy does not increase along the slide.** While the vertices of a tuple `q` of a
distance cut with cut-offs `δ i < r` slide along the closed broken geodesic through `q` to its
`n + 1` equally spaced samples, the energy for unit steps stays at most `E(q)`. -/
theorem cyclicDiscreteEnergy_cyclicDistanceCutSampleBrokenGeodesicHomotopy_le {n : ℕ}
    {δ : Fin (n + 1) → ℝ} {δ' : Fin (n + 0 + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (hδδ' : ∀ j : Fin (n + 0 + 1), δ ⟨j - 0, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((n + 0 + 1 : ℕ) : ℝ) * δ' j)
    (p : unitInterval × cyclicDistanceCut (X := M) δ) :
    cyclicDiscreteEnergy 1 (cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (k := 0) hδ hδδ' hm
      p : Fin (n + 0 + 1) → M) ≤ cyclicDiscreteEnergy 1 p.2.val := by
  obtain ⟨s, q⟩ := p
  have hslide := cyclicDistanceCutSampleBrokenGeodesicHomotopy_mem_cyclicDistanceCut hr hδ hδδ' hm
    s q
  set d : Fin (n + 1) → ℝ := fun i ↦ dist (q.val i) (q.val (i - 1)) with hd
  set L : ℝ := ∑ i, d i
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs0 := s.property.1
  have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 s.property.2
  have hE : cyclicDiscreteEnergy 1 q.val = 1 / 2 * ∑ i, d i ^ 2 := by
    simp [cyclicDiscreteEnergy_def, hd]
  -- Cauchy–Schwarz bounds the energy of a tuple with equal edges `L / (n + 1)`.
  have hCS : L ^ 2 / (n + 1) ≤ ∑ i, d i ^ 2 := by
    have h := sq_sum_dist_le_cyclicDiscreteEnergy (τ := 1) (fun _ ↦ one_pos) q.val
    rw [hE] at h
    rw [div_le_iff₀ hn]
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h
    push_cast at h
    linarith
  calc _ ≤ 1 / 2 * ∑ i, ((1 - (s : ℝ)) * d i + s * (L / (n + 1))) ^ 2 / (1 : Fin (n + 1) → ℝ) i :=
        cyclicDiscreteEnergy_le_of_mem_cyclicDistanceCut (fun _ ↦ zero_le_one) hslide
    _ ≤ 1 / 2 * ∑ i, ((1 - (s : ℝ)) * d i ^ 2 + s * (L / (n + 1)) ^ 2) := by
        gcongr with i
        rw [Pi.one_apply, div_one]
        -- The square is convex.
        nlinarith [mul_nonneg (mul_nonneg hs0 hs1) (sq_nonneg (d i - L / (n + 1)))]
    _ = 1 / 2 * ((1 - s) * ∑ i, d i ^ 2 + s * (L ^ 2 / (n + 1))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
    _ ≤ 1 / 2 * ((1 - s) * ∑ i, d i ^ 2 + s * ∑ i, d i ^ 2) := by gcongr
    _ = cyclicDiscreteEnergy 1 q.val := by rw [hE]; ring

variable {c : ℝ}

/-- **Fine samples have small energy.** For `(n + 1)² < m + 1`, the `m + 1` equally spaced samples
of the closed broken geodesic through a tuple with `n + 1` edges of length at most `√(2c) < r` have
energy less than `c`. -/
theorem sample_cyclicDistanceCutBrokenGeodesic_mem_cyclicDiscreteEnergyStrictSublevel
    (hc : √(2 * c) < r) (hpos : 0 < c) {n m : ℕ} (hnm : (n + 1) ^ 2 < m + 1)
    (q : cyclicDistanceCut (X := M) fun _ : Fin (n + 1) ↦ √(2 * c)) :
    (cyclicDistanceCutBrokenGeodesic hr (fun _ ↦ hc) q).toMoorePath.sample (m + 1) ∈
      cyclicDiscreteEnergyStrictSublevel 1 c := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hnm' : ((n : ℝ) + 1) ^ 2 < (m : ℝ) + 1 := by exact_mod_cast hnm
  have hmem := sample_cyclicDistanceCutBrokenGeodesic_mem_cyclicDistanceCut hr (fun _ ↦ hc)
    (δ' := fun _ : Fin (m + 1) ↦ ((n : ℝ) + 1) * √(2 * c) / (m + 1)) (fun _ ↦ by
      push_cast
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hm.ne']
      push_cast
      exact le_rfl) q
  rw [mem_cyclicDiscreteEnergyStrictSublevel]
  refine (cyclicDiscreteEnergy_le_of_mem_cyclicDistanceCut (fun _ ↦ zero_le_one) hmem).trans_lt ?_
  simp only [div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_pow, mul_pow, Real.sq_sqrt (show 0 ≤ 2 * c by positivity)]
  push_cast
  calc _ = ((n : ℝ) + 1) ^ 2 * c / (m + 1) := by field_simp
    _ < c := by rw [div_lt_iff₀ hm, mul_comm c]; gcongr

/-! ### The cocone of broken geodesics over the energy carriers -/

/-- The constant cut-off `√(2c)` is admissible for `TauCeti.cyclicDiscreteEnergyToDistanceCut`. -/
private theorem two_mul_le_sqrt_sq (c : ℝ) : 2 * c ≤ √(2 * c) ^ 2 :=
  (le_max_left _ _).trans_eq (Real.sq_sqrt' (x := 2 * c)).symm

/-- **The broken geodesics as a cocone over the energy carriers.** For a cut-off `c` with
`√(2c) < r`, the closed broken geodesics through the tuples of energy less than `c`, for unit steps,
form a cocone with apex the free Moore loop space over the sequence of energy carriers
(`TauCeti.cyclicDiscreteEnergyFunctor`): the restriction of the cocone of broken geodesics
(`TauCeti.Manifold.cyclicDistanceCutCocone`) over the distance cuts with the constant cut-off
`√(2c)`. -/
@[expose, simps! pt]
def cyclicDiscreteEnergyCocone (hc : √(2 * c) < r) : Cocone (cyclicDiscreteEnergyFunctor M c) :=
  (Cocone.precompose (cyclicDiscreteEnergyToDistanceCut M (δ := fun _ _ ↦ √(2 * c))
    (Real.sqrt_nonneg _) (fun _ _ _ ↦ le_rfl) fun _ _ ↦ by exact two_mul_le_sqrt_sq c)).obj
    (cyclicDistanceCutCocone hr (fun _ _ ↦ hc) (Real.sqrt_nonneg _) fun _ _ _ ↦ le_rfl)

/-- The leg of the cocone at the stage `n` sends a tuple to the closed broken geodesic through it
(`TauCeti.Manifold.brokenGeodesicLoop`). -/
theorem cyclicDiscreteEnergyCocone_ι_app_hom_apply (hc : √(2 * c) < r) (n : ℕ)
    (q : cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c)
    (h : ∀ i, dist (q.val i) (q.val (i - 1)) < r) :
    ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom q = brokenGeodesicLoop hr n q.val h :=
  cyclicDistanceCutBrokenGeodesic_apply hr (δ := fun _ ↦ √(2 * c)) (fun _ ↦ hc)
    ⟨q.val, _⟩

/-- The sampling map from the distance cut with `n + 1` edges at most `√(2c)` to a late enough
energy carrier. -/
private def sampleToCarrier (hc : √(2 * c) < r) (hpos : 0 < c) {n m : ℕ}
    (hnm : (n + 1) ^ 2 < m + 1) :
    C(cyclicDistanceCut (X := M) fun _ : Fin (n + 1) ↦ √(2 * c),
      cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (m + 1) → ℝ) c) :=
  ⟨fun q ↦ ⟨_, sample_cyclicDistanceCutBrokenGeodesic_mem_cyclicDiscreteEnergyStrictSublevel hr
    hc hpos hnm q⟩, ((MoorePath.continuous_sample _).comp
      (MooreFreeLoopSpace.continuous_toMoorePath.comp (map_continuous _))).subtype_mk _⟩

/-- The slide with the constant cut-off `√(2c)` keeps the energy carrier in itself. -/
private theorem slide_mem_cyclicDiscreteEnergyStrictSublevel (hc : √(2 * c) < r) {m : ℕ}
    (t : unitInterval) {y : cyclicDistanceCut (X := M) fun _ : Fin (m + 1) ↦ √(2 * c)}
    (hy : y.val ∈ cyclicDiscreteEnergyStrictSublevel 1 c) :
    (cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (n := m) (k := 0) (δ := fun _ ↦ √(2 * c))
      (δ' := fun _ ↦ √(2 * c)) (fun _ ↦ hc) (fun _ ↦ le_rfl) (fun _ ↦ by simp) (t, y)).val ∈
        cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (m + 1) → ℝ) c :=
  mem_cyclicDiscreteEnergyStrictSublevel.2
    ((cyclicDiscreteEnergy_cyclicDistanceCutSampleBrokenGeodesicHomotopy_le hr _ _ _ _).trans_lt
      (mem_cyclicDiscreteEnergyStrictSublevel.1 hy))

/-- **The energy carriers approximate the free loop space coherently.** For a cut-off `c > 0` with
`√(2c) < r`, compact families of free loops are deformed into closed broken geodesics of energy less
than `c`, for unit steps, compatibly with the maps of the sequence of energy carriers. -/
theorem isCoherentCompactApprox_cyclicDiscreteEnergyCocone (hc : √(2 * c) < r) (hpos : 0 < c) :
    (cyclicDiscreteEnergyCocone hr hc).IsCoherentCompactApprox := by
  have hC : 0 < √(2 * c) := Real.sqrt_pos.2 (by positivity)
  refine (isCoherentCompactApprox_cyclicDistanceCutCocone hr hC (fun _ _ ↦ hc)
    fun _ _ _ ↦ le_rfl).precompose _ fun n ↦ ?_
  let ι := cyclicDiscreteEnergyToDistanceCut M (δ := fun _ _ ↦ √(2 * c)) hC.le
    (fun _ _ _ ↦ le_rfl) fun _ _ ↦ two_mul_le_sqrt_sq c
  -- At the stage `m = n + (n + 1)²`, the samples of the broken geodesics through the tuples of the
  -- `n`-th distance cut have energy less than `c`.
  let m := n + (n + 1) ^ 2
  let f : n ⟶ m := homOfLE (Nat.le_add_right n _)
  let F := ((cyclicDistanceCutFunctor M (δ := fun _ _ ↦ √(2 * c)) hC.le
    fun _ _ _ ↦ le_rfl).map f).hom
  let s := sampleToCarrier hr hc hpos (show (n + 1) ^ 2 < m + 1 by omega)
  -- The slide at the stage `m`, run backwards from the samples to the image of the tuple.
  let slide := (cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (n := m) (k := 0)
    (δ := fun _ ↦ √(2 * c)) (δ' := fun _ ↦ √(2 * c)) (fun _ ↦ hc) (fun _ ↦ le_rfl)
    fun _ ↦ by simp).compContinuousMap F
  let S : ((ι.app m).hom.comp s).Homotopy F := slide.symm.cast
    (ContinuousMap.ext fun q ↦ Subtype.ext <|
      (coe_cyclicDistanceCutSampleBrokenGeodesic_apply hr _ m _ (F q)).trans
        (congrArg (fun γ : MooreFreeLoopSpace M ↦ γ.toMoorePath.sample (m + 1))
          (cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutFunctor_map hr (fun _ _ ↦ hc) hC.le
            (fun _ _ _ ↦ le_rfl) f q)))
    (ContinuousMap.ext fun q ↦ Subtype.ext <|
      coe_cyclicDistanceCutRepeatFirstIterate_zero_apply (fun _ ↦ le_rfl) (F q))
  -- The map of the sequence of distance cuts restricts to that of the sequence of carriers.
  have hF (x : cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c) :
      F (ι.app n x) = ι.app m ((cyclicDiscreteEnergyFunctor M c).map f x) :=
    (ConcreteCategory.congr_hom (ι.naturality f) x).symm
  -- The slide does not raise the energy, so it keeps the carrier in itself.
  have hS (p : unitInterval × cyclicDiscreteEnergyStrictSublevel (X := M)
      (1 : Fin (n + 1) → ℝ) c) :
      (S (p.1, ι.app n p.2)).val ∈ cyclicDiscreteEnergyStrictSublevel (X := M)
        (1 : Fin (m + 1) → ℝ) c := by
    refine slide_mem_cyclicDiscreteEnergyStrictSublevel hr hc (unitInterval.symm p.1)
      (y := F (ι.app n p.2)) ?_
    rw [hF]
    exact ((cyclicDiscreteEnergyFunctor M c).map f p.2).property
  refine ⟨m, f, s, S, ⟨⟨fun p ↦ ⟨_, hS p⟩, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩, fun p ↦ ?_⟩
  · exact (continuous_subtypeVal.comp (S.continuous.comp
      (continuous_id.prodMap (ι.app n).hom.continuous))).subtype_mk _
  · have h := congrArg Subtype.val (S.apply_zero (ι.app n x))
    exact Subtype.ext h
  · have h := congrArg Subtype.val ((S.apply_one (ι.app n x)).trans (hF x))
    exact Subtype.ext h
  · rfl

/-! ### The weak homotopy equivalence and singular homology -/

/-- **The colimit of the energy carriers is weakly equivalent to the free loop space.** Let `c > 0`
be a cut-off with `√(2c) < r`. For every colimit `K` in `TopCat` of the sequence `𝓔⁰M → 𝓔¹M → ⋯`
of the energy carriers `{E < c}` for unit steps, the map `K → 𝓛M` induced by the broken geodesics is
a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_desc_cyclicDiscreteEnergyCocone (hc : √(2 * c) < r)
    (hpos : 0 < c) {K : Cocone (cyclicDiscreteEnergyFunctor M c)} (hK : IsColimit K) :
    (hK.desc (cyclicDiscreteEnergyCocone hr hc)).hom.IsWeakHomotopyEquivalence :=
  -- The stages are `TopCat.of` bundles assembled by `Functor.ofSequence`, whose carriers instance
  -- search does not unfold; the `T1` instance of the underlying carrier is supplied by hand.
  have (n : ℕ) : T1Space ((cyclicDiscreteEnergyFunctor M c).obj n) :=
    inferInstanceAs (T1Space (cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c))
  TauCeti.TopCat.isWeakHomotopyEquivalence_desc_of_isColimit hK
    (fun n ↦ (TauCeti.TopCat.isClosedEmbedding_ι_of_isColimit_of_succ
      (isClosedEmbedding_cyclicDiscreteEnergyFunctor_map_succ c) hK n).isEmbedding)
    (isCoherentCompactApprox_cyclicDiscreteEnergyCocone hr hc hpos)

/-- **The singular homology of the free loop space is the colimit of the singular homology of the
energy carriers.** For a cut-off `c > 0` with `√(2c) < r`, the closed broken geodesics induce an
isomorphism `colimₙ Hₘ({E < c} ⊆ Mⁿ⁺¹; V) ≅ Hₘ(𝓛M; V)`, with coefficients in any module `V`. -/
def isColimitMapCoconeSingularHomologyCyclicDiscreteEnergyCocone {A : Type u} [Ring A]
    (V : ModuleCat.{u} A) (m : ℕ) (hc : √(2 * c) < r) (hpos : 0 < c) :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) m).obj V).mapCocone
      (cyclicDiscreteEnergyCocone hr hc)) :=
  have h := isCoherentCompactApprox_cyclicDiscreteEnergyCocone hr hc hpos
  isColimitMapCoconeSingularHomologyOfCompactApprox V m _
    (fun K hK ↦ h.exists_ι_app_comp_homotopic K hK)
    fun j K L hK hL hKL ↦ h.exists_comp_ι_app_homotopic_map j K L hK hL hKL

/-! ### Unions of path components of the free loop space -/

section Component

variable {S : Set (MooreFreeLoopSpace M)}

/-- **The colimit of the energy carriers over a union of path components is weakly equivalent to
it.** Let `c > 0` be a cut-off with `√(2c) < r`, and let `S` be a union of path components of the
free loop space, such as the contractible loops. For every colimit `K` in `TopCat` of the sequence
of the parts of the energy carriers whose broken geodesics lie in `S`, the map `K → S` induced by
the broken geodesics is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_desc_restrictPreimage_cyclicDiscreteEnergyCocone
    (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) (hc : √(2 * c) < r) (hpos : 0 < c)
    {K : Cocone ((cyclicDiscreteEnergyCocone hr hc).preimageFunctor S)} (hK : IsColimit K) :
    ContinuousMap.IsWeakHomotopyEquivalence
      (hK.desc ((cyclicDiscreteEnergyCocone hr hc).restrictPreimage S)).hom :=
  -- The stages are `TopCat.of` bundles assembled by `preimageFunctor`, whose carriers instance
  -- search does not unfold; the `T1` instance of the underlying preimage is supplied by hand.
  have (n : ℕ) : T1Space (((cyclicDiscreteEnergyCocone hr hc).preimageFunctor S).obj n) :=
    inferInstanceAs (T1Space {q : cyclicDiscreteEnergyStrictSublevel (X := M)
      (1 : Fin (n + 1) → ℝ) c | ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom q ∈ S})
  TauCeti.TopCat.isWeakHomotopyEquivalence_desc_of_isColimit hK
    (fun n ↦ (TauCeti.TopCat.isClosedEmbedding_ι_of_isColimit_of_succ
      (fun k ↦ (cyclicDiscreteEnergyCocone hr hc).isClosedEmbedding_preimageFunctor_map S
        (isClosedEmbedding_cyclicDiscreteEnergyFunctor_map_succ c k)) hK n).isEmbedding)
    ((isCoherentCompactApprox_cyclicDiscreteEnergyCocone hr hc hpos).restrictPreimage hS)

/-- **The singular homology of a union of path components of the free loop space is the colimit of
the singular homology of its parts of the energy carriers.** Let `c > 0` be a cut-off with
`√(2c) < r`, and let `S` be a union of path components of the free loop space. The closed broken
geodesics induce an isomorphism from the colimit of the homology of the parts of the energy carriers
whose broken geodesics lie in `S` to `Hₘ(S; V)`, with coefficients in any module `V`. -/
def isColimitMapCoconeSingularHomologyRestrictPreimageCyclicDiscreteEnergyCocone {A : Type u}
    [Ring A] (V : ModuleCat.{u} A) (m : ℕ) (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    (hc : √(2 * c) < r) (hpos : 0 < c) :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) m).obj V).mapCocone
      ((cyclicDiscreteEnergyCocone hr hc).restrictPreimage S)) :=
  have h := (isCoherentCompactApprox_cyclicDiscreteEnergyCocone hr hc hpos).restrictPreimage hS
  isColimitMapCoconeSingularHomologyOfCompactApprox V m _
    (fun K hK ↦ h.exists_ι_app_comp_homotopic K hK)
    fun j K L hK hL hKL ↦ h.exists_comp_ι_app_homotopic_map j K L hK hL hKL

end Component

end TauCeti.Manifold
