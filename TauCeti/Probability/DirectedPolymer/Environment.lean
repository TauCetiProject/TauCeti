/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.DirectedPolymer.Consistency
public import TauCeti.Topology.MetricSpace.DirectedMetric.ForwardPair
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Order.Fin.Basic

/-!
# Point-to-point polymer densities in a fixed environment

An environment on a space `X` assigns to every pair of space-time points `(x, s)`, `(y, t)` with
`s < t` a partition function `z(x, s; y, t)`, a positive real number. The directed polymer in this
environment from `p = (x₀, s₀)` to `q = (xₖ₊₁, sₖ₊₁)` is the random path whose positions at the
times `s₀ < s₁ < ⋯ < sₖ < sₖ₊₁` have the joint density

`∏_{i ≤ k + 1} z(xᵢ₋₁, sᵢ₋₁; xᵢ, sᵢ) / z(p; q)`.

This file defines these densities and proves that they are the densities of a consistent family of
probability measures if `z` is positive, measurable and satisfies the Chapman–Kolmogorov identity
`∫ z(x, s; a, r) z(a, r; y, t) μ(da) = z(x, s; y, t)`.

## Main definitions

* `TauCeti.DirectedPolymer.vertices p q τ u`: the space-time points `p, (u₁, τ₁), …, (uₖ, τₖ), q`.
* `TauCeti.DirectedPolymer.pointToPointDensity z p q τ u`: the density of the positions `u` at the
  times `τ`.
* `TauCeti.DirectedPolymer.IsChapmanKolmogorov μ z`: the Chapman–Kolmogorov identity.

## Main results

* `TauCeti.DirectedPolymer.coe_pointToPointDensity`: the density as a quotient of partition
  functions.
* `TauCeti.DirectedPolymer.pointToPointDensity_snoc`: the density after appending a last
  intermediate time.
* `TauCeti.DirectedPolymer.IsChapmanKolmogorov.map_removeNth_withDensity_pointToPointDensity`:
  forgetting the position at one time gives the density at the other times.
* `TauCeti.DirectedPolymer.IsChapmanKolmogorov.lintegral_pointToPointDensity_eq_one`: the densities
  have total mass `1`.
* `TauCeti.DirectedPolymer.IsChapmanKolmogorov.sigmaFinite`: the identity for a positive environment
  forces the reference measure to be σ-finite.

## References

* T. Alberts, K. Khanin, J. Quastel, *The continuum directed random polymer*, J. Stat. Phys. 154
  (2014), arXiv:1202.4403, §5.1.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti.DirectedPolymer

variable {X Ω : Type*} {k : ℕ} {z : ForwardPair X → ℝ} {p q : X × ℝ} {τ : Fin k → ℝ}
  {u : Fin k → X}

/-! ### The vertices of a discretized path -/

/-- The space-time points `p, (u₁, τ₁), …, (uₖ, τₖ), q` visited by a path from `p` to `q` that is at
the positions `u` at the times `τ`. -/
def vertices (p q : X × ℝ) (τ : Fin k → ℝ) (u : Fin k → X) : Fin (k + 2) → X × ℝ :=
  Fin.cons p (Fin.snoc (fun i ↦ (u i, τ i)) q)

theorem vertices_def (p q : X × ℝ) (τ : Fin k → ℝ) (u : Fin k → X) :
    vertices p q τ u = Fin.cons p (Fin.snoc (fun i ↦ (u i, τ i)) q) := (rfl)

@[simp]
theorem vertices_zero : vertices p q τ u 0 = p := by
  simp [vertices]

@[simp]
theorem vertices_last : vertices p q τ u (Fin.last (k + 1)) = q := by
  simp [vertices, ← Fin.succ_last]

@[simp]
theorem vertices_castSucc_succ (i : Fin k) : vertices p q τ u i.castSucc.succ = (u i, τ i) := by
  simp [vertices]

/-- The times of the vertices are the two end times and the times in between. -/
theorem snd_vertices (j : Fin (k + 2)) :
    (vertices p q τ u j).2 = (Fin.cons p.2 (Fin.snoc τ q.2) : Fin (k + 2) → ℝ) j := by
  cases j using Fin.cases with
  | zero => simp
  | succ j => cases j using Fin.lastCases <;> simp [vertices]

/-- The positions of the vertices are the two end positions and the positions in between. -/
theorem fst_vertices (j : Fin (k + 2)) :
    (vertices p q τ u j).1 = (Fin.cons p.1 (Fin.snoc u q.1) : Fin (k + 2) → X) j := by
  cases j using Fin.cases with
  | zero => simp
  | succ j => cases j using Fin.lastCases <;> simp [vertices]

/-- The times of the vertices increase if the intermediate times increase and lie strictly between
the end times. -/
theorem strictMono_snd_vertices (hpq : p.2 < q.2) (hτ : StrictMono τ)
    (hmem : ∀ i, τ i ∈ Ioo p.2 q.2) : StrictMono fun j ↦ (vertices p q τ u j).2 := by
  simp only [snd_vertices]
  refine Fin.strictMono_cons.2 ⟨fun j ↦ ?_, Fin.strictMono_snoc hτ fun i ↦ (hmem i).2⟩
  cases j using Fin.lastCases <;> simp [hpq, (hmem _).1]

/-- Inserting a position at the time `τ i` inserts a vertex. -/
theorem vertices_insertNth {τ : Fin (k + 1) → ℝ} (i : Fin (k + 1)) (a : X) :
    vertices p q τ (i.insertNth a u) =
      i.castSucc.succ.insertNth (a, τ i) (vertices p q (i.removeNth τ) u) := by
  refine Fin.eq_insertNth_iff.2 ⟨by simp, ?_⟩
  simp only [vertices, Fin.removeNth_succ_cons, Fin.removeNth_castSucc_snoc]
  congr 2
  ext j <;> simp [Fin.removeNth_apply]

/-! ### Partition functions along a path -/

/-- The partition function `z(p; q)` as a weight on all pairs of space-time points: it is zero if
the time does not increase from `p` to `q`, and also if the given value is negative. -/
noncomputable def forwardWeight (z : ForwardPair X → ℝ) (p q : X × ℝ) : ℝ≥0 :=
  if h : p.2 < q.2 then (z ⟨(p, q), h⟩).toNNReal else 0

@[simp]
theorem forwardWeight_of_lt (z : ForwardPair X → ℝ) (h : p.2 < q.2) :
    forwardWeight z p q = (z ⟨(p, q), h⟩).toNNReal :=
  dite_eq_left h

@[simp]
theorem forwardWeight_of_not_lt (z : ForwardPair X → ℝ) (h : ¬ p.2 < q.2) :
    forwardWeight z p q = 0 :=
  dite_eq_right h

/-- **The point-to-point polymer density** in the environment `z`: the product of the partition
functions `z` along the space-time points `p, (u₁, τ₁), …, (uₖ, τₖ), q`, divided by `z(p; q)`. For a
positive measurable environment satisfying the Chapman–Kolmogorov identity and increasing times `τ`
strictly between those of `p` and `q`, it is the density of the positions `u` at the times `τ` of
the polymer from `p` to `q`. -/
noncomputable def pointToPointDensity (z : ForwardPair X → ℝ) (p q : X × ℝ) (τ : Fin k → ℝ)
    (u : Fin k → X) : ℝ≥0 :=
  density (forwardWeight z) (vertices p q τ u)

theorem pointToPointDensity_def (z : ForwardPair X → ℝ) (p q : X × ℝ) (τ : Fin k → ℝ)
    (u : Fin k → X) :
    pointToPointDensity z p q τ u = density (forwardWeight z) (vertices p q τ u) := (rfl)

/-- For a nonnegative environment and increasing times the density is
`∏ⱼ z(vⱼ; vⱼ₊₁) / z(p; q)`, the product being over the consecutive vertices `v` of the path. -/
theorem coe_pointToPointDensity (hz : ∀ q, 0 ≤ z q) (hpq : p.2 < q.2) (hτ : StrictMono τ)
    (hmem : ∀ i, τ i ∈ Ioo p.2 q.2) (u : Fin k → X) :
    (pointToPointDensity z p q τ u : ℝ) =
      (∏ j : Fin (k + 1), z ⟨(vertices p q τ u j.castSucc, vertices p q τ u j.succ),
        strictMono_snd_vertices hpq hτ hmem j.castSucc_lt_succ⟩) / z ⟨(p, q), hpq⟩ := by
  have h (j : Fin (k + 1)) := strictMono_snd_vertices (u := u) hpq hτ hmem j.castSucc_lt_succ
  simp [pointToPointDensity, density_def, hpq, fun j ↦ forwardWeight_of_lt z (h j), hz]

/-- The density at no intermediate time is `1`. -/
theorem pointToPointDensity_fin_zero (hpq : p.2 < q.2) (hz : 0 < z ⟨(p, q), hpq⟩)
    (τ : Fin 0 → ℝ) (u : Fin 0 → X) : pointToPointDensity z p q τ u = 1 := by
  have h : vertices p q τ u 1 = q := vertices_last (k := 0)
  simp [pointToPointDensity, density_def, h, hpq, div_self (Real.toNNReal_pos.2 hz).ne']

/-- **Appending a last intermediate time.** Let `w` be the last vertex before `q`. If going from `w`
to `q` through `(v, t)` multiplies the weight `z(w; q)` by `c`, then appending the position `v` at
the time `t` multiplies the density by `c`. If `z(w; q)` is not zero, `c` is the quotient
`z(w; v, t) z(v, t; q) / z(w; q)`. -/
theorem pointToPointDensity_snoc {t : ℝ} {v : X} {c : ℝ≥0}
    (h : forwardWeight z (vertices p q τ u (Fin.last k).castSucc) (v, t) *
        forwardWeight z (v, t) q =
      forwardWeight z (vertices p q τ u (Fin.last k).castSucc) q * c) :
    pointToPointDensity z p q (Fin.snoc τ t : Fin (k + 1) → ℝ) (Fin.snoc u v : Fin (k + 1) → X) =
      pointToPointDensity z p q τ u * c := by
  have hv : vertices p q (Fin.snoc τ t : Fin (k + 1) → ℝ) (Fin.snoc u v : Fin (k + 1) → X) =
      (Fin.last k).castSucc.succ.insertNth (v, t) (vertices p q τ u) := by
    simpa using vertices_insertNth (p := p) (q := q) (u := u)
      (τ := (Fin.snoc τ t : Fin (k + 1) → ℝ)) (Fin.last k) v
  -- The new vertex splits the last edge, so the other factors of the density do not change.
  rw [pointToPointDensity_def, hv, density_insertNth, pointToPointDensity_def, density_def,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.last k))]
  simp only [Fin.succ_last, vertices_last, h]
  ring

section Measurability

variable [MeasurableSpace X] [MeasurableSpace Ω]

/-- The vertices of a path are measurable in the intermediate positions. -/
@[fun_prop]
theorem measurable_vertices (p q : X × ℝ) (τ : Fin k → ℝ) : Measurable (vertices p q τ) := by
  refine .of_eval fun j ↦ ?_
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    cases j using Fin.lastCases with
    | last => simp [vertices]
    | cast j =>
      simp only [vertices_castSucc_succ]
      fun_prop

/-- The weights of a jointly measurable random environment are jointly measurable. -/
theorem measurable_forwardWeight_uncurry {Z : ForwardPair X → Ω → ℝ}
    (hZ : Measurable (uncurry Z)) :
    Measurable fun x : ((X × ℝ) × (X × ℝ)) × Ω ↦ forwardWeight (Z · x.2) x.1.1 x.1.2 :=
  Measurable.dite (s := {x : ((X × ℝ) × (X × ℝ)) × Ω | x.1.1.2 < x.1.2.2})
    (f := fun x ↦ (Z ⟨x.val.1, x.property⟩ x.val.2).toNNReal)
    (hZ.comp ((Measurable.subtype_mk (by fun_prop)).prodMk (by fun_prop))).real_toNNReal
    measurable_const (measurableSet_lt (by fun_prop) (by fun_prop))

/-- The weights of a measurable environment are jointly measurable in the two space-time points. -/
@[fun_prop]
theorem measurable_forwardWeight (hz : Measurable z) : Measurable (uncurry (forwardWeight z)) :=
  (measurable_forwardWeight_uncurry (Ω := Unit) (Z := fun q _ ↦ z q)
    (hz.comp measurable_fst)).comp (measurable_id.prodMk (measurable_const (a := ())))

/-- The densities of a jointly measurable random environment are jointly measurable. -/
theorem measurable_pointToPointDensity_uncurry {Z : ForwardPair X → Ω → ℝ}
    (hZ : Measurable (uncurry Z)) (p q : X × ℝ) (τ : Fin k → ℝ) :
    Measurable fun x : Ω × (Fin k → X) ↦ pointToPointDensity (Z · x.1) p q τ x.2 := by
  have hw := measurable_forwardWeight_uncurry hZ
  have hv (j : Fin (k + 2)) : Measurable fun x : Ω × (Fin k → X) ↦ vertices p q τ x.2 j := by
    fun_prop
  simp only [pointToPointDensity, density_def]
  exact (Finset.measurable_prod _ fun j _ ↦
    hw.comp (((hv _).prodMk (hv _)).prodMk measurable_fst)).div
      (hw.comp (((hv _).prodMk (hv _)).prodMk measurable_fst))

/-- The density in a measurable environment is measurable in the positions. -/
@[fun_prop]
theorem measurable_pointToPointDensity (hz : Measurable z) (p q : X × ℝ) (τ : Fin k → ℝ) :
    Measurable (pointToPointDensity z p q τ) :=
  (measurable_pointToPointDensity_uncurry (Ω := Unit) (Z := fun q _ ↦ z q)
    (hz.comp measurable_fst) p q τ).comp (measurable_const (a := ()).prodMk measurable_id)

end Measurability

/-! ### Consistency -/

variable [MeasurableSpace X] {μ : Measure X}

/-- **The Chapman–Kolmogorov identity** `∫ z(x, s; a, r) z(a, r; y, t) μ(da) = z(x, s; y, t)`, for
all points `x`, `y` and all times `s < r < t`. -/
def IsChapmanKolmogorov (μ : Measure X) (z : ForwardPair X → ℝ) : Prop :=
  ∀ (p : ForwardPair X) (r : ℝ) (h₁ : p.val.1.2 < r) (h₂ : r < p.val.2.2),
    ∫ a, z ⟨(p.val.1, (a, r)), h₁⟩ * z ⟨((a, r), p.val.2), h₂⟩ ∂μ = z p

theorem isChapmanKolmogorov_iff : IsChapmanKolmogorov μ z ↔
    ∀ (p : ForwardPair X) (r : ℝ) (h₁ : p.val.1.2 < r) (h₂ : r < p.val.2.2),
      ∫ a, z ⟨(p.val.1, (a, r)), h₁⟩ * z ⟨((a, r), p.val.2), h₂⟩ ∂μ = z p := Iff.rfl

namespace IsChapmanKolmogorov

/-- The Chapman–Kolmogorov identity for the weights of a positive environment. -/
theorem lintegral_forwardWeight_mul (h : IsChapmanKolmogorov μ z) (hz : ∀ q, 0 < z q) {r : ℝ}
    (hp : p.2 < r) (hq : r < q.2) :
    ∫⁻ a, ↑(forwardWeight z p (a, r) * forwardWeight z (a, r) q) ∂μ =
      (forwardWeight z p q : ℝ≥0∞) := by
  have hCK := h ⟨(p, q), hp.trans hq⟩ r hp hq
  simp only [hp, hq, hp.trans hq, forwardWeight_of_lt, ← Real.toNNReal_mul (hz _).le]
  rw [← hCK]
  exact (ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (hCK.trans_ne (hz _).ne'))
    (.of_forall fun a ↦ (mul_pos (hz _) (hz _)).le)).symm

/-- **Integrating out the position at one time** gives the density at the other times, in a positive
environment satisfying the Chapman–Kolmogorov identity. -/
theorem lintegral_pointToPointDensity_insertNth (h : IsChapmanKolmogorov μ z)
    (hz : ∀ q, 0 < z q) {τ : Fin (k + 1) → ℝ} (hτ : StrictMono τ)
    (hmem : ∀ i, τ i ∈ Ioo p.2 q.2) (i : Fin (k + 1)) (u : Fin k → X) :
    ∫⁻ a, pointToPointDensity z p q τ (i.insertNth a u) ∂μ =
      pointToPointDensity z p q (i.removeNth τ) u := by
  -- The new vertex lies between its two neighbours, whatever its position is.
  have hmono := strictMono_snd_vertices (u := i.insertNth p.1 u)
    ((hmem i).1.trans (hmem i).2) hτ hmem
  have hp := hmono (Fin.succAbove_lt_iff_castSucc_lt _ _ |>.2 i.castSucc.castSucc_lt_succ)
  have hq := hmono (Fin.lt_succAbove_iff_le_castSucc _ _ |>.2 (Fin.succ_castSucc i).le)
  simp only [vertices_insertNth, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hp hq
  simp only [pointToPointDensity, vertices_insertNth]
  exact lintegral_density_insertNth _ i (fun a ↦ (a, τ i)) (h.lintegral_forwardWeight_mul hz hp hq)

/-- A measure for which a positive environment satisfies the Chapman–Kolmogorov identity is
σ-finite, because it has a positive integrable function. -/
theorem sigmaFinite (h : IsChapmanKolmogorov μ z) (hz : ∀ q, 0 < z q) : SigmaFinite μ := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · rw [Measure.eq_zero_of_isEmpty μ]
    infer_instance
  -- The product in the identity from `(x, 0)` to `(x, 1)` is integrable and positive.
  have hCK := h ⟨((x, 0), (x, 1)), zero_lt_one⟩ 2⁻¹ (by norm_num) (by norm_num)
  exact Measure.sigmaFinite_of_integrable_exp <|
    (Integrable.of_integral_ne_zero (hCK.trans_ne (hz _).ne')).congr <|
      .of_forall fun _ ↦ (Real.exp_log (mul_pos (hz _) (hz _))).symm

/-- **Consistency of the polymer densities** in a positive measurable environment satisfying the
Chapman–Kolmogorov identity: the measure on `k + 1` positions with the point-to-point density at the
times `τ` projects, when the position at the time `τ i` is forgotten, to the measure with the
density at the other times. -/
theorem map_removeNth_withDensity_pointToPointDensity (h : IsChapmanKolmogorov μ z)
    (hz : ∀ q, 0 < z q) (hzm : Measurable z) {τ : Fin (k + 1) → ℝ} (hτ : StrictMono τ)
    (hmem : ∀ i, τ i ∈ Ioo p.2 q.2) (i : Fin (k + 1)) :
    ((Measure.pi fun _ ↦ μ).withDensity fun u ↦ (pointToPointDensity z p q τ u : ℝ≥0∞)).map
        i.removeNth =
      (Measure.pi fun _ ↦ μ).withDensity
        fun u ↦ (pointToPointDensity z p q (i.removeNth τ) u : ℝ≥0∞) := by
  have := h.sigmaFinite hz
  rw [Measure.map_removeNth_withDensity_pi _ _ (by fun_prop)]
  simp only [h.lintegral_pointToPointDensity_insertNth hz hτ hmem]

/-- **The point-to-point densities are probability densities**, in a positive measurable environment
satisfying the Chapman–Kolmogorov identity. -/
theorem lintegral_pointToPointDensity_eq_one (h : IsChapmanKolmogorov μ z) (hz : ∀ q, 0 < z q)
    (hzm : Measurable z) (hpq : p.2 < q.2) (hτ : StrictMono τ) (hmem : ∀ i, τ i ∈ Ioo p.2 q.2) :
    ∫⁻ u, pointToPointDensity z p q τ u ∂(Measure.pi fun _ : Fin k ↦ μ) = 1 := by
  induction k with
  | zero => simp [pointToPointDensity_fin_zero hpq (hz _)]
  | succ k ih =>
    -- Forget the first position: the projection preserves the total mass.
    have h0 := congrArg (· univ)
      (h.map_removeNth_withDensity_pointToPointDensity hz hzm hτ hmem 0)
    simp only [Measure.map_apply (Fin.measurable_removeNth _) .univ, preimage_univ,
      withDensity_apply _ .univ, Measure.restrict_univ] at h0
    rw [h0]
    exact ih (hτ.removeNth 0) fun i ↦ hmem _

end IsChapmanKolmogorov

end TauCeti.DirectedPolymer
