/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Colimit
public import TauCeti.Topology.MetricSpace.DiscreteEnergy.Cyclic

/-!
# The colimit of energy sublevels of broken geodesics is weakly equivalent to the free loop space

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
  each edge is at most `(1 - s) d(qᵢ, qᵢ₋₁) + s L / (n + 1)`, for `L` the length
  (`TauCeti.Manifold.apply_slideTimes_mem_cyclicDistanceCut`), so convexity of the square and the
  Cauchy–Schwarz inequality `L² ≤ 2 (n + 1) E(q)` bound the energy by `E(q)`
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
* `TauCeti.Manifold.succ_mul_cyclicDiscreteEnergy_sample_brokenGeodesicLoop_le`: sampling a broken
  geodesic does not raise the product of the number of unit steps and the energy.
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
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- Each edge is at most `(1 - s) d(qᵢ, qᵢ₋₁) + s L / (n + 1)`.
  have hslide : (cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (k := 0) hδ hδδ' hm (s, q) :
      Fin (n + 0 + 1) → M) ∈
        cyclicDistanceCut fun i ↦ (1 - (s : ℝ)) * dist (q.val i) (q.val (i - 1)) +
          s * ((∑ j, dist (q.val j) (q.val (j - 1))) / (n + 1)) := by
    convert apply_slideTimes_mem_cyclicDistanceCut hr (k := 0)
      (δᵥ := fun i ↦ dist (q.val i) (q.val (i - 1))) hδ s q (fun _ ↦ le_rfl) (fun _ ↦ by
        push_cast
        rw [add_zero, mul_div_cancel₀ _ hn.ne']) using 2 with j
    exact coe_cyclicDistanceCutSampleBrokenGeodesicHomotopy_apply hr (k := 0) hδ hδδ' hm (s, q) j
  set d : Fin (n + 1) → ℝ := fun i ↦ dist (q.val i) (q.val (i - 1)) with hd
  set L : ℝ := ∑ i, d i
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

/-- **Sampling a broken geodesic does not raise the product of the number of unit steps and the
energy**, which is the energy after rescaling to period one. In other words, the energy for unit
steps of the `m + 1` equally spaced samples of the closed broken geodesic through a tuple `q` with
`n + 1` edges shorter than `r` is at most `(n + 1) / (m + 1)` times the energy of `q`. -/
theorem succ_mul_cyclicDiscreteEnergy_sample_brokenGeodesicLoop_le {n : ℕ} (q : Fin (n + 1) → M)
    (h : ∀ i, dist (q i) (q (i - 1)) < r) (m : ℕ) :
    ((m : ℝ) + 1) *
        cyclicDiscreteEnergy 1 ((brokenGeodesicLoop hr n q h).toMoorePath.sample (m + 1)) ≤
      ((n : ℝ) + 1) * cyclicDiscreteEnergy 1 q := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set L : ℝ := ∑ i, dist (q i) (q (i - 1))
  -- The tuple lies in the distance cut whose cut-offs are its own edges.
  have hmem := sample_cyclicDistanceCutBrokenGeodesic_mem_cyclicDistanceCut hr h
    (δ' := fun _ : Fin (m + 1) ↦ L / (m + 1)) (fun _ ↦ by
      push_cast
      rw [mul_div_cancel₀ _ hm.ne']) ⟨q, mem_cyclicDistanceCut.2 fun _ ↦ le_rfl⟩
  rw [cyclicDistanceCutBrokenGeodesic_apply] at hmem
  have hE := cyclicDiscreteEnergy_le_of_mem_cyclicDistanceCut (τ := 1) (fun _ ↦ zero_le_one) hmem
  have hCS := sq_sum_dist_le_cyclicDiscreteEnergy (τ := 1) (fun _ ↦ one_pos) q
  simp only [Pi.one_apply, div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hE hCS
  push_cast at hE hCS
  calc _ ≤ ((m : ℝ) + 1) * (1 / 2 * (((m : ℝ) + 1) * (L / (m + 1)) ^ 2)) := by gcongr
    _ = L ^ 2 / 2 := by field_simp
    _ ≤ _ := by linarith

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
  have hq := cyclicDiscreteEnergy_le_of_mem_cyclicDistanceCut (τ := 1) (fun _ ↦ zero_le_one)
    q.property
  simp only [Pi.one_apply, div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Real.sq_sqrt (show 0 ≤ 2 * c by positivity)] at hq
  push_cast at hq
  rw [mem_cyclicDiscreteEnergyStrictSublevel, cyclicDistanceCutBrokenGeodesic_apply,
    ← mul_lt_mul_iff_right₀ hm]
  calc _ ≤ ((n : ℝ) + 1) * cyclicDiscreteEnergy 1 q.val :=
        succ_mul_cyclicDiscreteEnergy_sample_brokenGeodesicLoop_le hr _ _ m
    _ ≤ ((n : ℝ) + 1) * (1 / 2 * (((n : ℝ) + 1) * (2 * c))) := by gcongr
    _ = ((n : ℝ) + 1) ^ 2 * c := by ring
    _ < _ := by gcongr

/-! ### The cocone of broken geodesics over the energy carriers -/

/-- **The broken geodesics as a cocone over the energy carriers.** For a cut-off `c` with
`√(2c) < r`, the closed broken geodesics through the tuples of energy less than `c`, for unit steps,
form a cocone with apex the free Moore loop space over the sequence of energy carriers
(`TauCeti.cyclicDiscreteEnergyFunctor`): the restriction of the cocone of broken geodesics
(`TauCeti.Manifold.cyclicDistanceCutCocone`) over the distance cuts with the constant cut-off
`√(2c)`. -/
@[expose, simps! pt]
def cyclicDiscreteEnergyCocone (hc : √(2 * c) < r) : Cocone (cyclicDiscreteEnergyFunctor M c) :=
  (Cocone.precompose (cyclicDiscreteEnergyToDistanceCut M (δ := fun _ _ ↦ √(2 * c))
    (Real.sqrt_nonneg _) (fun _ _ _ ↦ le_rfl) fun _ _ ↦ (le_max_left _ _).trans_eq
      Real.sq_sqrt'.symm)).obj
    (cyclicDistanceCutCocone hr (fun _ _ ↦ hc) (Real.sqrt_nonneg _) fun _ _ _ ↦ le_rfl)

/-- The leg of the cocone at the stage `n` sends a tuple to the closed broken geodesic through it
(`TauCeti.Manifold.brokenGeodesicLoop`). -/
theorem cyclicDiscreteEnergyCocone_ι_app_hom_apply (hc : √(2 * c) < r) (n : ℕ)
    (q : cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c)
    (h : ∀ i, dist (q.val i) (q.val (i - 1)) < r) :
    ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom q = brokenGeodesicLoop hr n q.val h :=
  (cyclicDistanceCutBrokenGeodesic_apply hr (δ := fun _ ↦ √(2 * c)) (fun _ ↦ hc) _).trans <| by
    congr 1
    exact coe_cyclicDiscreteEnergyToDistanceCut_app_apply _ _ _ _ _

/-- **The cocones of broken geodesics for different radii and cut-offs agree**: a tuple which lies
in the energy carriers of both cut-offs has the same closed broken geodesic for both. -/
theorem cyclicDiscreteEnergyCocone_ι_app_hom_eq (hc : √(2 * c) < r) {r' : ℝ}
    (hr' : ∀ q : M, IsNormalDomain I M q (ball 0 r')) {c' : ℝ} (hc' : √(2 * c') < r') {n : ℕ}
    {q : Fin (n + 1) → M} (h : q ∈ cyclicDiscreteEnergyStrictSublevel 1 c)
    (h' : q ∈ cyclicDiscreteEnergyStrictSublevel 1 c') :
    ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom ⟨q, h⟩ =
      ((cyclicDiscreteEnergyCocone hr' hc').ι.app n).hom ⟨q, h'⟩ := by
  have hd {b : ℝ} (hb : q ∈ cyclicDiscreteEnergyStrictSublevel 1 b) (i : Fin (n + 1)) :
      dist (q i) (q (i - 1)) ≤ √(2 * b) :=
    mem_cyclicDistanceCut.1
      (cyclicDiscreteEnergyStrictSublevel_one_subset_cyclicDistanceCut b hb) i
  rw [cyclicDiscreteEnergyCocone_ι_app_hom_apply hr hc n ⟨q, h⟩ fun i ↦ (hd h i).trans_lt hc,
    cyclicDiscreteEnergyCocone_ι_app_hom_apply hr' hc' n ⟨q, h'⟩ fun i ↦ (hd h' i).trans_lt hc']
  exact brokenGeodesicLoop_eq_brokenGeodesicLoop hr hr' n q _ _

/-- **Repeating the base vertex does not change the broken geodesic**: the leg of the cocone at the
stage `n + 1` at `(q₀, q₀, q₁, …, qₙ)` is the leg at the stage `n` at `(q₀, …, qₙ)`. -/
theorem cyclicDiscreteEnergyCocone_ι_app_succ_hom_cons (hc : √(2 * c) < r) (n : ℕ)
    (q : cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c)
    (h : (Fin.cons (q.val 0) q.val : Fin (n + 2) → M) ∈ cyclicDiscreteEnergyStrictSublevel 1 c) :
    ((cyclicDiscreteEnergyCocone hr hc).ι.app (n + 1)).hom ⟨_, h⟩ =
      ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom q := by
  rw [← (cyclicDiscreteEnergyCocone hr hc).w (homOfLE (Nat.le_add_right n 1))]
  exact congrArg ((cyclicDiscreteEnergyCocone hr hc).ι.app (n + 1)).hom <| Subtype.ext
    (coe_cyclicDiscreteEnergyFunctor_map_succ_apply c n q).symm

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
    (fun _ _ _ ↦ le_rfl) fun _ _ ↦ (le_max_left _ _).trans_eq Real.sq_sqrt'.symm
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
            (fun _ _ _ ↦ le_rfl) f q)) |>.trans
        (coe_cyclicDiscreteEnergyToDistanceCut_app_apply _ _ _ m (s q)).symm)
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
    -- The homotopy `S` is the slide, run backwards, at the image under `F`.
    simp only [S, slide, ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.symm_apply,
      ContinuousMap.Homotopy.compContinuousMap_apply]
    refine slide_mem_cyclicDiscreteEnergyStrictSublevel hr hc (unitInterval.symm p.1)
      (y := F (ι.app n p.2)) ?_
    rw [hF, coe_cyclicDiscreteEnergyToDistanceCut_app_apply]
    exact ((cyclicDiscreteEnergyFunctor M c).map f p.2).property
  refine ⟨m, f, s, S, ⟨⟨fun p ↦ ⟨_, hS p⟩, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩, fun p ↦ ?_⟩
  · exact (continuous_subtypeVal.comp (S.continuous.comp
      (continuous_id.prodMap (ι.app n).hom.continuous))).subtype_mk _
  · exact Subtype.ext ((congrArg Subtype.val (S.apply_zero (ι.app n x))).trans
      (coe_cyclicDiscreteEnergyToDistanceCut_app_apply _ _ _ _ _))
  · exact Subtype.ext ((congrArg Subtype.val ((S.apply_one (ι.app n x)).trans (hF x))).trans
      (coe_cyclicDiscreteEnergyToDistanceCut_app_apply _ _ _ _ _))
  · exact Subtype.ext (coe_cyclicDiscreteEnergyToDistanceCut_app_apply _ _ _ _ _)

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
