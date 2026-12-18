/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Closed
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Neck
import TauCeti.Analysis.MarkCollision
import TauCeti.Topology.MetricSpace.Annulus

/-!
# A bubble is attached at its bubbling point

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, taming a smooth almost complex structure `J₀`, and let `uₙ` be
`J₀`-holomorphic maps on open sets of `ℝ × ℝ`, read in the complex coordinate `w`
(`Complex.equivRealProdCLM`). In Gromov compactness, energy concentrates at a point `z₀`; away
from `z₀` the maps converge to a limit `f`, and the maps rescaled at centres `sₙ → z₀` by scales
`εₙ → 0⁺`, `w ↦ uₙ(sₙ + εₙ w)`, converge to a bubble `g`. Between the two lies the *neck*, the
annulus `R εₙ ≤ |w - sₙ| ≤ r` of the domain, which for large `R` and small `r` is a very long
cylinder. This file shows that the neck carries no energy in the limit and maps close to the
limit `p` of `f` at `z₀`, that the bubble is attached there: its limit `q` at infinity is `p`,
and that marked points in the neck lie at this node.

The hypotheses are those of a soft rescaling at `z₀`, as in McDuff and Salamon, Section 4.7:

* **Small energy around the bubble.** The energy of `uₙ` on the annulus
  `εₙ / 4 ≤ |w - sₙ| ≤ 2ρ` is eventually below a threshold `δ` depending only on `ω`, `J₀` and the
  size function `e : M → F` (an injective differentiable map, such as a Whitney embedding, with
  respect to which `J₀` is uniformly tame). The threshold is that of the collar control of
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le`.
* **The bubble captures the energy near infinity.** For every `η > 0`, for all large `R`, the
  energy of `uₙ` on the inner collar `R εₙ / 2 ≤ |w - sₙ| ≤ 3 R εₙ / 2` is eventually below `η`.
  This is the energy of the rescaled maps on `R / 2 ≤ |w| ≤ 3R / 2`, which converges to that of
  the bubble when the rescaled maps converge in `C¹` there, and is small for large `R` because the
  bubble has finite area.
* **The limit captures the energy away from `z₀`.** For every `η > 0`, for all small `r > 0`, the
  energy of `uₙ` on the outer collar `r / 2 ≤ |w - sₙ| ≤ 3r / 2` is eventually below `η`. This
  holds when `uₙ` converges in `C¹` off `z₀` to a map of finite area.

Under these hypotheses:

* **No energy is lost in the neck**
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt`).
  For every `η > 0`, for all large `R` and then all small `r > 0`, the energy of `uₙ` on the neck
  `R εₙ ≤ |w - sₙ| ≤ r` is eventually below `η`. The collar control bounds the energy of the neck
  by a fixed multiple of the energies of its two collars, whatever its length.
* **The neck maps close to the bubbling point of the limit**
  (`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE`). If
  moreover `uₙ(z) → f(z)` for `z ≠ z₀` near `z₀` and `f(z) → p` as `z → z₀`, then for every
  `ε > 0`, for all large `R` and then all small `r > 0`, the middle `2 R εₙ ≤ |w - sₙ| ≤ 3r / 4` of
  the neck is eventually mapped into the `ε`-neighbourhood of `p`, measured through `e`. A neck of
  small energy has a middle of small image
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_dist_lt_annulus`), and its outer end
  contains the point `z₀ + r / 2`, whose images converge to `f(z₀ + r / 2)`, close to `p`.
* **The bubble is attached**
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale`). If moreover
  the rescaled maps converge pointwise near infinity to `g` and `g(w) → q` as `w → ∞`, then
  `q = p`: the inner end of the neck contains the points `sₙ + εₙ · 2R`, whose images converge to
  `g(2R)`, close to `q`.
* **Marks in the neck lie at the node**
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_of_tendsto_cobounded`). Under
  the hypotheses of the second statement, marks `zₙ → z₀` that leave the bubble through its point
  at infinity, `εₙ⁻¹ • (zₙ - sₙ) → ∞`, have images `uₙ(zₙ) → p`. Along a sequence, finitely many
  such marks sit on a constant ghost component in the neck: along a subsequence, rescaled at `sₙ`
  by scales `τₙ` with `τₙ / εₙ → ∞` and `τₙ → 0`, they converge to points of the closed unit
  ball, one of them on the unit sphere, while the maps rescaled in the same way converge through
  `e` to the constant map at `p`, locally uniformly off `0`
  (`IsNondegenerate.exists_pos_forall_exists_strictMono_tendstoLocallyUniformlyOn` in the namespace
  `TauCeti.SmoothTwoForm`).
  These are the general facts on marks in a neck of `TauCeti.Analysis.MarkCollision` applied to
  the neck estimate.

Removing the singularity of `g` at infinity
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`)
makes `g` a sphere with `g(∞) = q`, so these are the statements that join a bubble and the limit
off its bubbling point into a nodal map whose node is `z₀` on one side and `∞` on the other, with
no energy lost between them. They apply where the
maps are `J₀`-holomorphic for a fixed `J₀`: at the bubbling points of a sequence of
pseudoholomorphic spheres, and near infinity on domains such as the three-pole sphere, whose data
there carry no Hamiltonian perturbation.

## Floer solutions

The same statements hold for solutions `uₙ` of the Floer equation `(du - X_K)^{0,1} = 0`
for a perturbation `K = K_s ds + K_t dt` and almost complex structures `J(z, x)` tamed by `ω`,
both depending on the domain point `z`, as at a bubbling point in the interior of a pair of pants
or of a continuation cylinder. The data are `C²` in charts over an open set `V` containing a
compact domain window `D`, in which the maps are defined, with `J` uniformly tame with respect to
`e` on `D` and the pushforwards through `e` of the Hamiltonian vector fields of `K_s` and `K_t`
bounded there; the threshold `δ` depends only on these data. The neck estimates are then those of
`TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Closed`, whose collar control has an extra
term `r²` in the outer radius `r` of the neck, which is harmless since `r` is taken small:

* `IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer`: no energy is lost
  in the neck;
* `IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer`: the
  neck maps close to the limit `p` at the bubbling point;
* `IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer`: the bubble is attached, its
  limit at infinity is `p`.
* `IsNondegenerate.exists_pos_forall_tendsto_of_tendsto_cobounded_of_floer` and
  `IsNondegenerate.exists_pos_forall_exists_strictMono_tendstoLocallyUniformlyOn_of_floer`: marks in
  the neck lie at the node, on a constant ghost component.

In both settings the passage from the neck estimates to the attachment statements is the same
point-set argument, at the points `z₀ + r / 2` and `sₙ + εₙ · 2R` of the two ends of the neck.

## A bubble inside an outer rescaling

For Floer solutions the first three statements are proved more generally, for a bubble formed
inside an outer rescaling `z ↦ uₙ(c'ₙ + κₙ z)` of the solutions, at centres `sₙ` with
`κₙ⁻¹ (sₙ - c'ₙ) → z₀` and scales with `εₙ / κₙ → 0⁺`, the outer rescalings converging off `z₀`
through `e` to a map `f` with `f(z) → p` as `z → z₀`. The neck is then `R εₙ ≤ |w - sₙ| ≤ r κₙ`,
and the conclusions are the same:

* `IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`: no energy
  is lost in the neck;
* `IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested`: the neck maps
  close to `p`;
* `IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested`: the bubble is attached
  at `p`.

The bubble of the solutions themselves is the case `c'ₙ = 0`, `κₙ = 1`. The general case is the
configuration of two consecutive levels of a bubble tree, which are therefore attached to each
other (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel`, in
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree.Attachment`). The statements are made for the
solutions in their own domain, where the data are fixed, since the rescaled maps solve Floer
equations whose data change with `n`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (bubbles connect: the energy and the image of
  the necks in the soft rescaling), Section 5.3 and the proof of Theorem 5.3.1 (marked points in the
  limit of a bubble tree and their ghost components) and Section 8.1 (the inhomogeneous
  Cauchy–Riemann equation).
* T. H. Parker and J. G. Wolfson, *Pseudo-holomorphic maps and bubble trees*, J. Geom. Anal. **3**
  (1993), 63–98 (no energy is lost in the necks of a bubble tree).
-/

public section

open Bornology Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open SmoothAlmostComplexStructure

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} [I.Boundaryless]

/-- If the scales `εₙ` tend to `0` from above, then `K εₙ` is eventually at most any given
`r > 0`. -/
private theorem eventually_mul_le_of_tendsto_nhdsGT {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : Tendsto ε l (𝓝[>] 0)) (K : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ n in l, K * ε n ≤ r :=
  ((tendsto_nhds_of_tendsto_nhdsWithin hε).const_mul K).eventually_le_const (by rwa [mul_zero])

/-- The points `z₀ + r / 2` tend to `z₀` from outside as `r → 0⁺`. -/
private theorem tendsto_add_ofReal_div_two_nhdsNE (z₀ : ℂ) :
    Tendsto (fun r : ℝ ↦ z₀ + ((r / 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] z₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Continuous fun r : ℝ ↦ z₀ + ((r / 2 : ℝ) : ℂ) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'

/-- For small `r > 0`, `r ^ 2` is less than any given `a > 0`. -/
private theorem eventually_sq_lt_nhdsGT {a : ℝ} (ha : 0 < a) : ∀ᶠ r in 𝓝[>] 0, r ^ 2 < a :=
  (((continuous_pow 2).tendsto' 0 0 (zero_pow two_ne_zero)).mono_left
    nhdsWithin_le_nhds).eventually (gt_mem_nhds ha)

/-- If the centre `s` is within `r / 4` of `z₀` and `2a ≤ r / 4`, the point `z₀ + r / 2` lies in
the annulus `2a ≤ |w - s| ≤ 3r / 4`. -/
private theorem le_norm_add_ofReal_div_two_sub_and_le {z₀ s : ℂ} {r a : ℝ} (hr : 0 ≤ r)
    (hs : ‖s - z₀‖ < r / 4) (ha : 2 * a ≤ r / 4) :
    2 * a ≤ ‖z₀ + ((r / 2 : ℝ) : ℂ) - s‖ ∧ ‖z₀ + ((r / 2 : ℝ) : ℂ) - s‖ ≤ 3 * r / 4 := by
  have hr2 : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have heq : z₀ + ((r / 2 : ℝ) : ℂ) - s = ((r / 2 : ℝ) : ℂ) - (s - z₀) := by ring
  have h1 := norm_sub_norm_le ((r / 2 : ℝ) : ℂ) (s - z₀)
  have h2 := norm_sub_le ((r / 2 : ℝ) : ℂ) (s - z₀)
  rw [heq]
  constructor <;> linarith

/-- **The middles of the necks map close to the bubbling point, from their diameters.** Let the
scales `εₙ` tend to `0` from above and the centres `sₙ` to `z₀`, let `uₙ(z) → f(z)` for every
`z ≠ z₀` near `z₀`, and let `f(z) → p` as `z → z₀`. If for every `ε > 0`, for all large `R` and then
all small `r > 0`, the middles `2 R εₙ ≤ |w - sₙ| ≤ 3r / 4` eventually have images of diameter less
than `ε` through `e`, then they are eventually mapped into the `ε`-neighbourhood of `p`: their
outer ends contain the points `z₀ + r / 2`, whose images converge to `f(z₀ + r / 2)`, close to
`p`. -/
private theorem forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt
    [MetricSpace F] {e : M → F} (he : Continuous e) {ι : Type*} {l : Filter ι}
    {u : ι → ℝ × ℝ → M} {s : ι → ℂ} {ε : ι → ℝ} {z₀ : ℂ} {f : ℂ → M} {p : M}
    (hε : Tendsto ε l (𝓝[>] 0)) (hs : Tendsto s l (𝓝 z₀))
    (hf : ∀ᶠ z in 𝓝[≠] z₀, Tendsto (fun n ↦ u n (equivRealProdCLM z)) l (𝓝 (f z)))
    (hp : Tendsto f (𝓝[≠] z₀) (𝓝 p))
    (hdiam : ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w₁ ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 4},
      ∀ w₂ ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 4},
        dist (e (u n (equivRealProdCLM w₁))) (e (u n (equivRealProdCLM w₂))) < ε') :
    ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 4},
        dist (e (u n (equivRealProdCLM w))) (e p) < ε' := by
  intro ε' hε'
  -- For small `r`, the point `z = z₀ + r / 2` has `f z` close to `p`, and `uₙ z → f z`.
  have hfp := (tendsto_add_ofReal_div_two_nhdsNE z₀).eventually
    ((((he.tendsto p).comp hp).eventually
      (ball_mem_nhds (e p) (by positivity : 0 < ε' / 3))).and hf)
  filter_upwards [hdiam (ε' / 3) (by positivity)] with R hR
  filter_upwards [hR, hfp, self_mem_nhdsWithin] with r hr ⟨hfr, hlim⟩ (hr0 : 0 < r)
  set z := z₀ + ((r / 2 : ℝ) : ℂ)
  have hzn := ((he.tendsto (f z)).comp hlim).eventually
    (ball_mem_nhds (e (f z)) (by positivity : 0 < ε' / 3))
  have hsz : ∀ᶠ n in l, ‖s n - z₀‖ < r / 4 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hs).eventually (gt_mem_nhds (by positivity))
  have hRε : ∀ᶠ n in l, 2 * (R * ε n) ≤ r / 4 :=
    (eventually_mul_le_of_tendsto_nhdsGT hε (2 * R) (by positivity : 0 < r / 4)).mono fun n hn ↦ by
      rwa [← mul_assoc]
  filter_upwards [hr, hzn, hsz, hRε] with n hn hzn hszn hRεn w hw
  -- The point `z` lies in the middle of the neck, whose image has diameter less than `ε' / 3`.
  have hwz := hn w hw z (le_norm_add_ofReal_div_two_sub_and_le hr0.le hszn hRεn)
  have hzn' : dist (e (u n (equivRealProdCLM z))) (e (f z)) < ε' / 3 := mem_ball.1 hzn
  have hfr' : dist (e (f z)) (e p) < ε' / 3 := mem_ball.1 hfr
  linarith [dist_triangle4 (e (u n (equivRealProdCLM w))) (e (u n (equivRealProdCLM z)))
    (e (f z)) (e p)]

/-- **A bubble is attached where the middles of the necks accumulate.** Let the scales `εₙ` tend to
`0` from above along a nontrivial filter, and suppose that for every `ε > 0`, for all large `R` and
then all small `r > 0`, the middles `2 R εₙ ≤ |w - sₙ| ≤ 3r / 4` are eventually mapped into the
`ε`-neighbourhood of `p` through an injective continuous `e`. If the rescaled maps
`w ↦ uₙ(sₙ + εₙ w)` converge pointwise near infinity to `g` and `g(w) → q` as `w → ∞`, then
`p = q`: the inner ends of the middles contain the points `sₙ + εₙ · 2R`, whose images converge to
`g(2R)`, close to `q`. -/
private theorem eq_of_forall_eventually_dist_lt_annulus [MetricSpace F] {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ℝ × ℝ → M} {s : ι → ℂ} {ε : ι → ℝ} {p : M} {g : ℂ → M} {q : M}
    (hε : Tendsto ε l (𝓝[>] 0))
    (hneck : ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 4},
        dist (e (u n (equivRealProdCLM w))) (e p) < ε')
    (hg : ∀ᶠ w in cocompact ℂ,
      Tendsto (fun n ↦ u n (equivRealProdCLM (s n + ε n • w))) l (𝓝 (g w)))
    (hq : Tendsto g (cocompact ℂ) (𝓝 q)) : p = q := by
  by_contra hpq
  set d := dist (e p) (e q)
  have hd : 0 < d := dist_pos.2 (he_inj.ne hpq)
  -- The points `2R` of the rescaled plane tend to infinity.
  have hray : Tendsto (fun R : ℝ ↦ ((2 * R : ℝ) : ℂ)) atTop (cocompact ℂ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have hgq := ((he.tendsto q).comp hq).eventually (ball_mem_nhds (e q) (by positivity : 0 < d / 3))
  obtain ⟨R, hRneck, ⟨hRg, hRq⟩, hR0⟩ :=
    ((hneck (d / 3) (by positivity)).and
      ((hray.eventually (hg.and hgq)).and (eventually_gt_atTop 0))).exists
  obtain ⟨r, hr, hr0 : 0 < r⟩ := (hRneck.and self_mem_nhdsWithin).exists
  have hconv := ((he.tendsto _).comp hRg).eventually (ball_mem_nhds _ (by positivity : 0 < d / 3))
  obtain ⟨n, hn, hcn, hεn, hεpos : 0 < ε n⟩ :=
    (hr.and (hconv.and ((eventually_mul_le_of_tendsto_nhdsGT hε (2 * R)
      (by positivity : 0 < 3 * r / 4)).and (hε self_mem_nhdsWithin)))).exists
  -- The point `sₙ + εₙ · 2R` lies at the inner end of the middle of the neck.
  have hw : ‖s n + ε n • ((2 * R : ℝ) : ℂ) - s n‖ = 2 * R * ε n := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hεpos.le,
      Real.norm_of_nonneg (by positivity), mul_comm]
  have h1 := hn (s n + ε n • ((2 * R : ℝ) : ℂ)) ⟨by rw [hw]; linarith, by rw [hw]; exact hεn⟩
  have h2 : dist (e (u n (equivRealProdCLM (s n + ε n • ((2 * R : ℝ) : ℂ)))))
      (e (g ((2 * R : ℝ) : ℂ))) < d / 3 := mem_ball.1 hcn
  have h3 : dist (e (g ((2 * R : ℝ) : ℂ))) (e q) < d / 3 := mem_ball.1 hRq
  have h4 := dist_triangle4 (e p) (e (u n (equivRealProdCLM (s n + ε n • ((2 * R : ℝ) : ℂ)))))
    (e (g ((2 * R : ℝ) : ℂ))) (e q)
  rw [dist_comm (e p) (e (u n _))] at h4
  linarith

/-- If `εₙ / κₙ` tends to `0` from above and `κₙ` is eventually positive, then `K εₙ` is
eventually at most `r κₙ`, for any given `r > 0`. -/
private theorem eventually_mul_le_mul_of_tendsto_div {ι : Type*} {l : Filter ι} {ε κ : ι → ℝ}
    (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0)) (hκ : ∀ᶠ n in l, 0 < κ n) (K : ℝ) {r : ℝ}
    (hr : 0 < r) : ∀ᶠ n in l, K * ε n ≤ r * κ n := by
  filter_upwards [eventually_mul_le_of_tendsto_nhdsGT hεκ K hr, hκ] with n hn hκn
  calc K * ε n = K * (ε n / κ n) * κ n := by field_simp
    _ ≤ r * κ n := mul_le_mul_of_nonneg_right hn hκn.le

/-- For small `r > 0`, `(r K) ^ 2` is less than any given `a > 0`. -/
private theorem eventually_mul_sq_lt_nhdsGT (K : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] 0, (r * K) ^ 2 < a :=
  (((by fun_prop : Continuous fun r : ℝ ↦ (r * K) ^ 2).tendsto 0).mono_left
    nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using ha))

/-- If the annuli `εₙ / 4 ≤ |w - sₙ| ≤ 2ρ κₙ`, `ρ > 0`, eventually lie in a bounded set `D`,
with `κₙ > 0` and `εₙ / κₙ → 0⁺`, then the outer scales `κₙ` are eventually bounded above: the
annuli contain the points `sₙ ± 2ρ κₙ`, at distance `4ρ κₙ` from each other. -/
private theorem exists_eventually_le_of_annulus_subset {ι : Type*} {l : Filter ι}
    {Ω : ι → Set (ℝ × ℝ)} {D : Set (ℝ × ℝ)} (hD : IsBounded D) {s : ι → ℂ} {ε κ : ι → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0))
    (hκ : ∀ᶠ n in l, 0 < κ n) (hΩD : ∀ᶠ n in l, Ω n ⊆ D)
    (hAΩ : ∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
      equivRealProdCLM w ∈ Ω n) :
    ∃ K, ∀ᶠ n in l, κ n ≤ K := by
  obtain ⟨C, hC⟩ := hD.subset_closedBall 0
  refine ⟨C / (2 * ρ), ?_⟩
  filter_upwards [hκ, hΩD, hAΩ, eventually_mul_le_mul_of_tendsto_div hεκ hκ 1
    (by positivity : 0 < 8 * ρ)] with n hκn hΩDn hAΩn hεn
  -- The points `sₙ ± 2ρ κₙ` of the annulus lie in `D`, so their real parts are at most `C`.
  have hre (x : ℝ) (hx : |x| = 2 * (ρ * κ n)) : |(s n + x).re| ≤ C := by
    have hx' : ‖s n + x - s n‖ = 2 * (ρ * κ n) := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, hx]
    have hmem := hC (hΩDn (hAΩn (s n + x) ⟨by rw [hx']; linarith, hx'.le⟩))
    rw [mem_closedBall_zero_iff] at hmem
    exact (norm_fst_le _).trans hmem
  have h₁ := hre (2 * (ρ * κ n)) (abs_of_pos (by positivity))
  have h₂ := hre (-(2 * (ρ * κ n))) (by rw [abs_neg, abs_of_pos (by positivity)])
  simp only [Complex.add_re, Complex.ofReal_re] at h₁ h₂
  rw [le_div_iff₀ (by positivity)]
  have := abs_le.1 h₁
  have := abs_le.1 h₂
  nlinarith

/-- **The middles of the necks map close to the bubbling point of an outer rescaling.** This is
`forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt` with the limit `f` taken of the
maps rescaled at centres `c'ₙ` by scales `κₙ > 0`, `z ↦ uₙ(c'ₙ + κₙ z)`, converging through `e` to
`f(z)` for `z ≠ z₀` near `z₀`, and with the outer ends of the necks at `r κₙ`. The centres `sₙ`,
read in the outer rescaling, tend to `z₀`, and `εₙ / κₙ → 0⁺`. The outer ends of the middles then
contain the points `c'ₙ + κₙ (z₀ + r / 2)`. -/
private theorem forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_nested
    [MetricSpace F] {e : M → F} (he : Continuous e) {ι : Type*} {l : Filter ι}
    {u : ι → ℝ × ℝ → M} {s c' : ι → ℂ} {ε κ : ι → ℝ} {z₀ : ℂ} {f : ℂ → M} {p : M}
    (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0)) (hκ : ∀ᶠ n in l, 0 < κ n)
    (hs : Tendsto (fun n ↦ (κ n)⁻¹ • (s n - c' n)) l (𝓝 z₀))
    (hf : ∀ᶠ z in 𝓝[≠] z₀,
      Tendsto (fun n ↦ e (u n (equivRealProdCLM (c' n + κ n • z)))) l (𝓝 (e (f z))))
    (hp : Tendsto f (𝓝[≠] z₀) (𝓝 p))
    (hdiam : ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w₁ ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
      ∀ w₂ ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
        dist (e (u n (equivRealProdCLM w₁))) (e (u n (equivRealProdCLM w₂))) < ε') :
    ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
        dist (e (u n (equivRealProdCLM w))) (e p) < ε' := by
  intro ε' hε'
  -- For small `r`, the point `z = z₀ + r / 2` has `f z` close to `p`, and `uₙ(c'ₙ + κₙ z) → f z`
  -- through `e`.
  have hfp := (tendsto_add_ofReal_div_two_nhdsNE z₀).eventually
    ((((he.tendsto p).comp hp).eventually
      (ball_mem_nhds (e p) (by positivity : 0 < ε' / 3))).and hf)
  filter_upwards [hdiam (ε' / 3) (by positivity)] with R hR
  filter_upwards [hR, hfp, self_mem_nhdsWithin] with r hr ⟨hfr, hlim⟩ (hr0 : 0 < r)
  set z := z₀ + ((r / 2 : ℝ) : ℂ)
  have hzn := hlim.eventually (ball_mem_nhds (e (f z)) (by positivity : 0 < ε' / 3))
  have hsz : ∀ᶠ n in l, ‖(κ n)⁻¹ • (s n - c' n) - z₀‖ < r / 4 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hs).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hr, hzn, hsz, hκ,
    eventually_mul_le_mul_of_tendsto_div hεκ hκ (2 * R) (by positivity : 0 < r / 4)]
    with n hn hzn hszn hκn hRεn w hw
  -- The point `c'ₙ + κₙ z` lies in the middle of the neck, whose image has diameter less than
  -- `ε' / 3`.
  obtain ⟨h₁, h₂⟩ : 2 * (r / 8) ≤ ‖z - (κ n)⁻¹ • (s n - c' n)‖ ∧
      ‖z - (κ n)⁻¹ • (s n - c' n)‖ ≤ 3 * r / 4 :=
    le_norm_add_ofReal_div_two_sub_and_le hr0.le hszn (by linarith)
  have hnorm : ‖c' n + κ n • z - s n‖ = κ n * ‖z - (κ n)⁻¹ • (s n - c' n)‖ := by
    have hcz : c' n + κ n • z - s n = κ n • (z - (κ n)⁻¹ • (s n - c' n)) := by
      rw [smul_sub, smul_inv_smul₀ hκn.ne']
      abel
    rw [hcz, norm_smul, Real.norm_of_nonneg hκn.le]
  have hmem : 2 * (R * ε n) ≤ ‖c' n + κ n • z - s n‖ ∧
      ‖c' n + κ n • z - s n‖ ≤ 3 * (r * κ n) / 4 := by
    rw [hnorm]
    constructor <;> nlinarith
  have hwz := hn w hw (c' n + κ n • z) hmem
  have hfr' : dist (e (f z)) (e p) < ε' / 3 := mem_ball.1 hfr
  linarith [dist_triangle4 (e (u n (equivRealProdCLM w)))
    (e (u n (equivRealProdCLM (c' n + κ n • z)))) (e (f z)) (e p), mem_ball.1 hzn]

/-- **A bubble is attached where the middles of the necks of an outer rescaling accumulate.** This
is `eq_of_forall_eventually_dist_lt_annulus` with the outer ends of the necks at `r κₙ`, for
`κₙ > 0` and `εₙ / κₙ → 0⁺`, and with the rescaled maps `w ↦ uₙ(sₙ + εₙ w)` converging to `g`
through `e`. -/
private theorem eq_of_forall_eventually_dist_lt_annulus_nested [MetricSpace F] {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ℝ × ℝ → M} {s : ι → ℂ} {ε κ : ι → ℝ} {p : M} {g : ℂ → M} {q : M}
    (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0)) (hκ : ∀ᶠ n in l, 0 < κ n)
    (hneck : ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
        dist (e (u n (equivRealProdCLM w))) (e p) < ε')
    (hg : ∀ᶠ w in cocompact ℂ,
      Tendsto (fun n ↦ e (u n (equivRealProdCLM (s n + ε n • w)))) l (𝓝 (e (g w))))
    (hq : Tendsto g (cocompact ℂ) (𝓝 q)) : p = q := by
  by_contra hpq
  set d := dist (e p) (e q)
  have hd : 0 < d := dist_pos.2 (he_inj.ne hpq)
  -- The points `2R` of the rescaled plane tend to infinity.
  have hray : Tendsto (fun R : ℝ ↦ ((2 * R : ℝ) : ℂ)) atTop (cocompact ℂ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have hgq := ((he.tendsto q).comp hq).eventually (ball_mem_nhds (e q) (by positivity : 0 < d / 3))
  obtain ⟨R, hRneck, ⟨hRg, hRq⟩, hR0⟩ :=
    ((hneck (d / 3) (by positivity)).and
      ((hray.eventually (hg.and hgq)).and (eventually_gt_atTop 0))).exists
  obtain ⟨r, hr, hr0 : 0 < r⟩ := (hRneck.and self_mem_nhdsWithin).exists
  have hconv := hRg.eventually (ball_mem_nhds _ (by positivity : 0 < d / 3))
  have hεκ' : ∀ᶠ n in l, 0 < ε n / κ n := hεκ self_mem_nhdsWithin
  obtain ⟨n, hn, hcn, hεn, hεκn, hκn⟩ :=
    (hr.and (hconv.and ((eventually_mul_le_mul_of_tendsto_div hεκ hκ (2 * R)
      (by positivity : 0 < 3 * r / 4)).and (hεκ'.and hκ)))).exists
  have hεpos : 0 < ε n := (div_pos_iff_of_pos_right hκn).1 hεκn
  -- The point `sₙ + εₙ · 2R` lies at the inner end of the middle of the neck.
  have hw : ‖s n + ε n • ((2 * R : ℝ) : ℂ) - s n‖ = 2 * R * ε n := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hεpos.le,
      Real.norm_of_nonneg (by positivity), mul_comm]
  have h1 := hn (s n + ε n • ((2 * R : ℝ) : ℂ))
    ⟨by rw [hw]; linarith, by rw [hw]; linarith⟩
  have h3 : dist (e (g ((2 * R : ℝ) : ℂ))) (e q) < d / 3 := mem_ball.1 hRq
  have h4 := dist_triangle4 (e p) (e (u n (equivRealProdCLM (s n + ε n • ((2 * R : ℝ) : ℂ)))))
    (e (g ((2 * R : ℝ) : ℂ))) (e q)
  rw [dist_comm (e p) (e (u n _))] at h4
  linarith [mem_ball.1 hcn]

omit [TopologicalSpace M] in
/-- The neck estimate in the form of
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE`, for large `R` and
then small `r`, gives the neck hypothesis of `TauCeti.eventually_forall_dist_lt_of_neck` for the
maps `w ↦ e (uₙ w)`: for every `η > 0` some neck `K εₙ ≤ |w - sₙ| ≤ r` is eventually mapped into
the `η`-neighbourhood of `e p`. -/
private theorem forall_exists_eventually_dist_lt_of_forall_eventually_dist_lt_annulus
    [MetricSpace F] {e : M → F} {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {s : ι → ℂ}
    {ε : ι → ℝ} {p : M}
    (hneck : ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 4},
        dist (e (u n (equivRealProdCLM w))) (e p) < ε') :
    ∀ η > 0, ∃ K r, 0 < r ∧ ∀ᶠ n in l, ∀ w : ℂ, K * ε n ≤ ‖w - s n‖ → ‖w - s n‖ ≤ r →
      dist (e (u n (equivRealProdCLM w))) (e p) < η := by
  intro η hη
  obtain ⟨R, hR⟩ := (hneck η hη).exists
  obtain ⟨r, hr, hr0 : 0 < r⟩ := (hR.and self_mem_nhdsWithin).exists
  exact ⟨2 * R, 3 * r / 4, by positivity, hr.mono fun n hn w h₁ h₂ ↦
    hn w ⟨by rwa [mul_assoc] at h₁, h₂⟩⟩

variable [FiniteDimensional ℝ E] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **No energy is lost in the neck between a bubble and its bubbling point.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, taming a smooth almost complex
structure `J₀`, and let `e : M → F` be an injective differentiable map with `J₀` uniformly tame
with respect to `e`. There is `δ > 0` with the following property. Let `uₙ`, indexed along a
filter `l`, be eventually `C¹` and `J₀`-holomorphic on open sets `Uₙ ⊆ ℝ × ℝ`, read in the complex
coordinate `w`, let `sₙ` be centres and `εₙ → 0⁺` scales along `l`, and let `ρ > 0`. Suppose
that the annulus `εₙ / 4 ≤ |w - sₙ| ≤ 2ρ` eventually lies in `Uₙ` and carries energy less than
`δ`, that for every `η > 0` and all large `R` the inner collars `R εₙ / 2 ≤ |w - sₙ| ≤ 3 R εₙ / 2`
eventually carry energy less than `η`, and that for every `η > 0` and all small `r > 0` the outer
collars `r / 2 ≤ |w - sₙ| ≤ 3r / 2` eventually carry energy less than `η`. Then for every
`η > 0`, for all large `R` and then all small `r > 0`, the necks `R εₙ ≤ |w - sₙ| ≤ r` eventually
carry energy less than `η`. -/
theorem IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃u : ι → ℝ × ℝ → M⦄ ⦃U : ι → Set (ℝ × ℝ)⦄ ⦃s : ι → ℂ⦄
      ⦃ε : ι → ℝ⦄ ⦃ρ : ℝ⦄,
      Tendsto ε l (𝓝[>] 0) → 0 < ρ → (∀ᶠ n in l, IsOpen (U n)) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (U n)) →
      (∀ᶠ n in l, ∀ z ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u n z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) z).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ U n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ r},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η := by
  obtain ⟨δ, hδ, C, hC⟩ :=
    hω.exists_pos_exists_forall_setIntegral_annulus_le J₀ hJ₀ he he_inj hc hJc
  refine ⟨δ, hδ, fun ι l u U s ε ρ hε hρ hU hu hhol hAU hE hin hout η hη ↦ ?_⟩
  -- Collars of energy less than `η'` give a neck of energy at most `2 |C| η' < η`.
  set η' := η / (2 * (|C| + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  have hCη : |C| * (2 * η') < η := by
    have h1 : |C| + 1 ≠ 0 := by positivity
    have h2 : 2 * η' * (|C| + 1) = η := by
      rw [hη']
      field_simp
    nlinarith
  filter_upwards [hin η' hη'0, eventually_ge_atTop 1] with R hR hR1
  filter_upwards [hout η' hη'0, Ioo_mem_nhdsGT hρ] with r hr hrρ
  filter_upwards [hR, hr, hU, hu, hhol, hAU, hE, hε self_mem_nhdsWithin,
    eventually_mul_le_of_tendsto_nhdsGT hε R hrρ.1]
    with n hRn hrn hUn hun hholn hAUn hEn (hεn : 0 < ε n) hRrn
  have hRε : ε n ≤ R * ε n := le_mul_of_one_le_left hεn.le hR1
  -- The annulus `R εₙ / 4 ≤ |w - sₙ| ≤ 2r` around the neck lies in the soft rescaling annulus.
  have hAU' : ∀ w ∈ {w : ℂ | R * ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * r},
      equivRealProdCLM w ∈ U n :=
    fun w hw ↦ hAUn w ⟨by linarith [hw.1], by linarith [hw.2, hrρ.2]⟩
  have hi := integrableOn_floerEnergyDensity_annulus
    (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α (n := 0)).continuousOn)
    (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α (n := 0)).continuousOn)
    hUn subset_rfl hun hAUn
  have hneck := hC (by positivity) hRrn hUn hun hholn hAU'
    ((hω.setIntegral_annulus_le_setIntegral_annulus hholn (fun _ _ ↦ hJ₀ _) hAUn hi
      (setOf_le_norm_sub_le_subset (by linarith) (by linarith [hrρ.2]))).trans_lt hEn)
  have hin0 := setIntegral_nonneg_of_ae_restrict (hω.ae_nonneg_floerEnergyDensity_annulus
    hholn (fun _ _ ↦ hJ₀ _)
    (w₀ := s n) (r₁ := R * ε n / 2) (r₂ := 3 * (R * ε n) / 2)
    fun w hw ↦ hAU' w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hout0 := setIntegral_nonneg_of_ae_restrict (hω.ae_nonneg_floerEnergyDensity_annulus
    hholn (fun _ _ ↦ hJ₀ _)
    (w₀ := s n) (r₁ := r / 2) (r₂ := 3 * r / 2)
    fun w hw ↦ hAU' w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  refine hneck.trans_lt (lt_of_le_of_lt ?_ hCη)
  nlinarith [le_abs_self C, abs_nonneg C]

/-- **The neck maps close to the bubbling point of the limit.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt`, with the same threshold
`δ`, suppose moreover that the centres `sₙ` tend to `z₀`, that `uₙ(z) → f(z)` for every `z ≠ z₀`
near `z₀`, and that `f(z) → p` as `z → z₀`. Then for every `ε > 0`, for all large `R` and then
all small `r > 0`, the middles `2 R εₙ ≤ |w - sₙ| ≤ 3r / 4` of the necks are eventually mapped
into the `ε`-neighbourhood of `p`, measured through `e`. -/
theorem IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃u : ι → ℝ × ℝ → M⦄ ⦃U : ι → Set (ℝ × ℝ)⦄ ⦃s : ι → ℂ⦄
      ⦃ε : ι → ℝ⦄ ⦃ρ : ℝ⦄ ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄,
      Tendsto ε l (𝓝[>] 0) → 0 < ρ → (∀ᶠ n in l, IsOpen (U n)) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (U n)) →
      (∀ᶠ n in l, ∀ z ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u n z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) z).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ U n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      Tendsto s l (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀, Tendsto (fun n ↦ u n (equivRealProdCLM z)) l (𝓝 (f z))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 4},
          dist (e (u n (equivRealProdCLM w))) (e p) < ε' := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_setIntegral_annulus_lt J₀ hJ₀ he he_inj hc hJc
  refine ⟨δ, hδ, fun ι l u U s ε ρ z₀ f p hε hρ hU hu hhol hAU hE hin hout hs hf hp ↦
    forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt
      (MDifferentiable.continuous he) hε hs hf hp fun ε' hε' ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hsmall⟩ := hω.exists_pos_forall_dist_lt_annulus J₀ hJ₀ he he_inj hc hJc hε'
  filter_upwards [hneck hε hρ hU hu hhol hAU hE hin hout δ₁ hδ₁, eventually_ge_atTop 1]
    with R hR hR1
  filter_upwards [hR, Ioo_mem_nhdsGT hρ] with r hr hrρ
  filter_upwards [hr, hU, hu, hhol, hAU, hε self_mem_nhdsWithin]
    with n hn hUn hun hholn hAUn (hεn : 0 < ε n) w₁ hw₁ w₂ hw₂
  have hRε1 : ε n ≤ R * ε n := le_mul_of_one_le_left hεn.le hR1
  -- The neck `R εₙ ≤ |w - sₙ| ≤ r` is the annulus `a / 4 ≤ |w - sₙ| ≤ 2b` for `a = 4 R εₙ` and
  -- `b = r / 2`, whose middle `a / 2 ≤ |w - sₙ| ≤ 3b / 2` has image of diameter less than `ε'`.
  have h4 : 4 * (R * ε n) / 4 = R * ε n := by ring
  have h2 : 2 * (r / 2) = r := by ring
  exact hsmall (w₀ := s n) (a := 4 * (R * ε n)) (b := r / 2) (by positivity) hUn hun hholn
    (fun w hw ↦ hAUn w ⟨by linarith [hw.1], by linarith [hw.2, hrρ.2]⟩) (by rwa [h4, h2]) w₁
    ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩ w₂ ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩

/-- **A bubble is attached at its bubbling point.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE`, with the same
threshold `δ` and a nontrivial filter `l`, suppose moreover that the rescaled maps
`w ↦ uₙ(sₙ + εₙ w)` converge pointwise near infinity to a map `g`, and that `g(w) → q` as
`w → ∞`. Then `q = p`: the limit of the bubble at infinity is the limit at the bubbling point `z₀`
of the maps off `z₀`. -/
theorem IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ [l.NeBot] ⦃u : ι → ℝ × ℝ → M⦄ ⦃U : ι → Set (ℝ × ℝ)⦄
      ⦃s : ι → ℂ⦄ ⦃ε : ι → ℝ⦄ ⦃ρ : ℝ⦄ ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄ ⦃g : ℂ → M⦄ ⦃q : M⦄,
      Tendsto ε l (𝓝[>] 0) → 0 < ρ → (∀ᶠ n in l, IsOpen (U n)) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (U n)) →
      (∀ᶠ n in l, ∀ z ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u n z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) z).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ U n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      Tendsto s l (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀, Tendsto (fun n ↦ u n (equivRealProdCLM z)) l (𝓝 (f z))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      (∀ᶠ w in cocompact ℂ,
        Tendsto (fun n ↦ u n (equivRealProdCLM (s n + ε n • w))) l (𝓝 (g w))) →
      Tendsto g (cocompact ℂ) (𝓝 q) → p = q := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE J₀ hJ₀ he he_inj hc hJc
  exact ⟨δ, hδ, fun ι l _ u U s ε ρ z₀ f p g q hε hρ hU hu hhol hAU hE hin hout hs hf hp hg hq ↦
    eq_of_forall_eventually_dist_lt_annulus
      (MDifferentiable.continuous he) he_inj hε
      (hneck hε hρ hU hu hhol hAU hE hin hout hs hf hp) hg hq⟩

/-- **A mark in the neck converges to the node.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE`, with the same
threshold `δ`, let marks `zₙ` converge to the bubbling point `z₀` while leaving the bubble through
its point at infinity, `εₙ⁻¹ • (zₙ - sₙ) → ∞`. Then their images `uₙ(zₙ)` converge to the limit `p`
at `z₀` of the maps off `z₀`: a mark in the neck between the bubble and its bubbling point lies at
the node. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_of_tendsto_cobounded
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃u : ι → ℝ × ℝ → M⦄ ⦃U : ι → Set (ℝ × ℝ)⦄ ⦃s : ι → ℂ⦄
      ⦃ε : ι → ℝ⦄ ⦃ρ : ℝ⦄ ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄ ⦃z : ι → ℂ⦄,
      Tendsto ε l (𝓝[>] 0) → 0 < ρ → (∀ᶠ n in l, IsOpen (U n)) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (U n)) →
      (∀ᶠ n in l, ∀ z ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u n z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) z).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ U n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      Tendsto s l (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀, Tendsto (fun n ↦ u n (equivRealProdCLM z)) l (𝓝 (f z))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      Tendsto (fun n ↦ (ε n)⁻¹ • (z n - s n)) l (cobounded ℂ) → Tendsto z l (𝓝 z₀) →
      Tendsto (fun n ↦ u n (equivRealProdCLM (z n))) l (𝓝 p) := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE J₀ hJ₀ he he_inj hc hJc
  refine ⟨δ, hδ, fun ι l u U s ε ρ z₀ f p z hε hρ hU hu hhol hAU hE hin hout hs hf hp hz hz₀ ↦ ?_⟩
  refine ((MDifferentiable.continuous he).isClosedEmbedding he_inj).isInducing.tendsto_nhds_iff.2
    (tendsto_comp_of_neck (v := fun n w ↦ e (u n (equivRealProdCLM w)))
      (forall_exists_eventually_dist_lt_of_forall_eventually_dist_lt_annulus
        (hneck hε hρ hU hu hhol hAU hE hin hout hs hf hp))
      (hε self_mem_nhdsWithin) hz (by simpa using hz₀.sub hs))

/-- **The marks in the neck lie on a ghost component at the node.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE`, with the same
threshold `δ`, along a sequence, let finitely many marks `z k n` converge to the bubbling point
`z₀` while leaving the bubble through its point at infinity, `εₙ⁻¹ • (z k n - sₙ) → ∞`. Then there
are a subsequence and scales `τₙ > 0` along it, tending to `0` with `τₙ / εₙ → ∞`, such that the
marks rescaled at the centres by these scales, `τₙ⁻¹ • (z k n - sₙ)`, converge to points `ζ k` of
the closed unit ball, with `‖ζ k‖ = 1` for some `k`, and the maps rescaled in the same way,
`w ↦ uₙ(sₙ + τₙ w)`, converge through `e` to the constant map at `p`, locally uniformly off `0`.
So the marks sit on a constant ghost component in the neck, with nodes at `0` towards the bubble
and at infinity towards the limit off `z₀`. -/
theorem IsNondegenerate.exists_pos_forall_exists_strictMono_tendstoLocallyUniformlyOn
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃U : ℕ → Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℂ⦄ ⦃ε : ℕ → ℝ⦄ ⦃ρ : ℝ⦄
      ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄ ⦃κ : Type*⦄ [Finite κ] [Nonempty κ] ⦃z : κ → ℕ → ℂ⦄,
      Tendsto ε atTop (𝓝[>] 0) → 0 < ρ → (∀ᶠ n in atTop, IsOpen (U n)) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (U n)) →
      (∀ᶠ n in atTop, ∀ z ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u n z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) z).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ U n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      Tendsto s atTop (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀, Tendsto (fun n ↦ u n (equivRealProdCLM z)) atTop (𝓝 (f z))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      (∀ k, Tendsto (fun n ↦ (ε n)⁻¹ • (z k n - s n)) atTop (cobounded ℂ)) →
      (∀ k, Tendsto (z k) atTop (𝓝 z₀)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
        Tendsto (fun n ↦ τ n / ε (φ n)) atTop atTop ∧
        ∃ ζ : κ → ℂ, (∀ k, ‖ζ k‖ ≤ 1) ∧ (∃ k, ‖ζ k‖ = 1) ∧
          (∀ k, Tendsto (fun n ↦ (τ n)⁻¹ • (z k (φ n) - s (φ n))) atTop (𝓝 (ζ k))) ∧
          TendstoLocallyUniformlyOn
            (fun n w ↦ e (u (φ n) (equivRealProdCLM (s (φ n) + τ n • w)))) (fun _ ↦ e p) atTop
            {0}ᶜ := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE J₀ hJ₀ he he_inj hc hJc
  refine ⟨δ, hδ, fun u U s ε ρ z₀ f p κ _ _ z hε hρ hU hu hhol hAU hE hin hout hs hf hp hz hz₀ ↦
    exists_strictMono_tendstoLocallyUniformlyOn_comp_add_smul_of_neck
      (v := fun n w ↦ e (u n (equivRealProdCLM w)))
      (forall_exists_eventually_dist_lt_of_forall_eventually_dist_lt_annulus
        (hneck hε hρ hU hu hhol hAU hE hin hout hs hf hp))
      (hε self_mem_nhdsWithin) hz fun k ↦ by simpa using (hz₀ k).sub hs⟩

/-! ### Floer solutions with domain-dependent data -/

section Floer

variable {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! #### A bubble inside an outer rescaling

The statements below allow the bubble to sit inside an outer rescaling of the solutions: the maps
`z ↦ uₙ(c'ₙ + κₙ z)` rescaled at centres `c'ₙ` by scales `κₙ > 0` converge off a
point `z₀`, and the bubble `w ↦ uₙ(sₙ + εₙ w)` is formed at centres `sₙ` with
`κₙ⁻¹ (sₙ - c'ₙ) → z₀`, at scales with `εₙ / κₙ → 0⁺`. The neck is then the annulus
`R εₙ ≤ |w - sₙ| ≤ r κₙ`, which the outer rescaling reads as
`R εₙ / κₙ ≤ |z - κₙ⁻¹ (sₙ - c'ₙ)| ≤ r`.
This is the configuration of two consecutive levels of a bubble tree
(`TauCeti.SmoothTwoForm.IsBubbleTree`), with the composed centres and scales of the parent level as
`c'ₙ` and `κₙ` and those of the child level at a bubbling point `z₀` of the parent as `sₙ` and
`εₙ`; the bubble of the solutions themselves is the case `c'ₙ = 0`, `κₙ = 1`. The rescaled maps
solve rescaled Floer equations, whose data change with `n`; the statements are therefore made for
the solutions `uₙ` themselves, in the coordinates of their common domain, where the data `K` and
`J` are fixed. The convergence of the outer rescaling and of the bubble is asked only through `e`,
as for the levels of a bubble tree. -/

/-- **No energy is lost in the neck between a bubble of Floer solutions and its bubbling point in
an outer rescaling.** Under the hypotheses on the data of
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer`, there is `δ > 0`
with the following property. Let `uₙ`, indexed along a filter `l`, be eventually `C³` solutions of
the Floer equation on open sets `Ωₙ ⊆ D`, read in the complex coordinate `w`, let `sₙ` be centres,
`κₙ` eventually positive outer scales and `εₙ` scales with
`εₙ / κₙ → 0⁺`, and let `ρ > 0`. Suppose that the annulus `εₙ / 4 ≤ |w - sₙ| ≤ 2ρ κₙ` eventually
lies in `Ωₙ` and carries energy less than `δ`, that for every `η > 0` and all large `R` the inner
collars `R εₙ / 2 ≤ |w - sₙ| ≤ 3 R εₙ / 2` eventually carry energy less than `η`, and that for every
`η > 0` and all small `r > 0` the outer collars `r κₙ / 2 ≤ |w - sₙ| ≤ 3 r κₙ / 2` eventually carry
energy less than `η`. Then for every `η > 0`, for all large `R` and then all small `r > 0`, the
necks `R εₙ ≤ |w - sₙ| ≤ r κₙ` eventually carry energy less than `η`. -/
theorem IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃u : ι → ℝ × ℝ → M⦄ ⦃Ω : ι → Set (ℝ × ℝ)⦄ ⦃s : ι → ℂ⦄
      ⦃ε κ : ι → ℝ⦄ ⦃ρ : ℝ⦄,
      Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0) → (∀ᶠ n in l, 0 < κ n) → 0 < ρ →
      (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r * κ n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ r * κ n},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η := by
  obtain ⟨δ, hδ, C, hC⟩ := hω.exists_pos_exists_forall_setIntegral_annulus_le_add_sq he he_inj
    hV hD hDV hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun ι l u Ω s ε κ ρ hεκ hκ hρ hΩ hΩD hu hfl hAΩ hE hin hout η hη ↦ ?_⟩
  obtain ⟨K, hκK⟩ := exists_eventually_le_of_annulus_subset hD.isBounded hρ hεκ hκ hΩD hAΩ
  -- Collars of energy less than `η'` and `(r κₙ)² < η'` give a neck of energy at most
  -- `3 |C| η' < η`.
  set η' := η / (3 * (|C| + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  have hCη : |C| * (3 * η') < η := by
    have h1 : |C| + 1 ≠ 0 := by positivity
    have h2 : 3 * η' * (|C| + 1) = η := by
      rw [hη']
      field_simp
    nlinarith
  filter_upwards [hin η' hη'0, eventually_ge_atTop 1] with R hR hR1
  filter_upwards [hout η' hη'0, Ioo_mem_nhdsGT hρ, eventually_mul_sq_lt_nhdsGT K (lt_min hη'0 hδ)]
    with r hr hrρ hr2
  filter_upwards [hR, hr, hΩ, hΩD, hu, hfl, hAΩ, hE, hκ, hκK, hεκ self_mem_nhdsWithin,
    eventually_mul_le_mul_of_tendsto_div hεκ hκ R hrρ.1]
    with n hRn hrn hΩn hΩDn hun hfln hAΩn hEn hκn hκKn (hεκn : 0 < ε n / κ n) hRrn
  have hεn : 0 < ε n := (div_pos_iff_of_pos_right hκn).1 hεκn
  have hR0 : 0 < R * ε n := mul_pos (by linarith) hεn
  have hRε : ε n ≤ R * ε n := le_mul_of_one_le_left hεn.le hR1
  have hrκ : r * κ n ≤ ρ * κ n := mul_le_mul_of_nonneg_right hrρ.2.le hκn.le
  -- The annulus `R εₙ / 4 ≤ |w - sₙ| ≤ 2 r κₙ` around the neck lies in the soft rescaling
  -- annulus, so its energy is at most that of the soft rescaling annulus.
  have hAΩ' : ∀ w ∈ {w : ℂ | R * ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (r * κ n)},
      equivRealProdCLM w ∈ Ω n :=
    fun w hw ↦ hAΩn w ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hi := integrableOn_floerEnergyDensity_annulus
    (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hΩn (hΩDn.trans hDV)
    (hun.of_le (by norm_num)) hAΩn
  have hJ' (y) (hy : y ∈ Ω n) := hJt y (hDV (hΩDn hy)) (u n y)
  have hb2 : (r * κ n) ^ 2 < min η' δ :=
    (pow_le_pow_left₀ (mul_nonneg hrρ.1.le hκn.le) (mul_le_mul_of_nonneg_left hκKn hrρ.1.le)
      2).trans_lt hr2
  have hneck := hC hR0 hRrn hΩn hΩDn hun hfln hAΩ'
    ((hω.setIntegral_annulus_le_setIntegral_annulus hfln hJ' hAΩn hi
      (setOf_le_norm_sub_le_subset (by linarith) (by linarith))).trans_lt hEn)
    (hb2.trans_le (min_le_right _ _))
  have hin0 := setIntegral_nonneg_of_ae_restrict (hω.ae_nonneg_floerEnergyDensity_annulus
    hfln hJ' (w₀ := s n) (r₁ := R * ε n / 2) (r₂ := 3 * (R * ε n) / 2)
    fun w hw ↦ hAΩ' w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hout0 := setIntegral_nonneg_of_ae_restrict (hω.ae_nonneg_floerEnergyDensity_annulus
    hfln hJ' (w₀ := s n) (r₁ := r * κ n / 2) (r₂ := 3 * (r * κ n) / 2)
    fun w hw ↦ hAΩ' w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hr2' : (r * κ n) ^ 2 < η' := hb2.trans_le (min_le_left _ _)
  refine hneck.trans_lt (lt_of_le_of_lt ?_ hCη)
  nlinarith [le_abs_self C, abs_nonneg C]

/-- **The neck maps close to the bubbling point of an outer rescaling of Floer solutions.** Under
the hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`, with the same
threshold `δ`, suppose moreover that the centres `sₙ`, read in the outer rescaling,
tend to `z₀`, `κₙ⁻¹ (sₙ - c'ₙ) → z₀`, that the outer rescalings converge off `z₀` through `e`,
`e (uₙ(c'ₙ + κₙ z)) → e (f(z))` for every `z ≠ z₀` near `z₀`, and that `f(z) → p` as `z → z₀`. Then
for every `ε > 0`, for all large `R` and then all small `r > 0`, the middles
`2 R εₙ ≤ |w - sₙ| ≤ 3 r κₙ / 4` of the necks are eventually mapped into the `ε`-neighbourhood of
`p`, measured through `e`. -/
theorem IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃u : ι → ℝ × ℝ → M⦄ ⦃Ω : ι → Set (ℝ × ℝ)⦄
      ⦃s c' : ι → ℂ⦄ ⦃ε κ : ι → ℝ⦄ ⦃ρ : ℝ⦄ ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄,
      Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0) → (∀ᶠ n in l, 0 < κ n) → 0 < ρ →
      (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r * κ n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      Tendsto (fun n ↦ (κ n)⁻¹ • (s n - c' n)) l (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀,
        Tendsto (fun n ↦ e (u n (equivRealProdCLM (c' n + κ n • z)))) l (𝓝 (e (f z)))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
          dist (e (u n (equivRealProdCLM w))) (e p) < ε' := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested he he_inj hV hD hDV hJ
      hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun ι l u Ω s c' ε κ ρ z₀ f p hεκ hκ hρ hΩ hΩD hu hfl hAΩ hE hin hout hs hf hp ↦
    forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_nested
      (MDifferentiable.continuous he) hεκ hκ hs hf hp fun ε' hε' ↦ ?_⟩
  obtain ⟨K, hκK⟩ := exists_eventually_le_of_annulus_subset hD.isBounded hρ hεκ hκ hΩD hAΩ
  obtain ⟨δ₁, hδ₁, hsmall⟩ := hω.exists_pos_forall_dist_lt_annulus_of_sq_lt he he_inj hV hD hDV
    hJ hXs hXt hJt hc hJc hBs hBt hε'
  filter_upwards [hneck hεκ hκ hρ hΩ hΩD hu hfl hAΩ hE hin hout δ₁ hδ₁,
    eventually_ge_atTop 1] with R hR hR1
  filter_upwards [hR, Ioo_mem_nhdsGT hρ,
    eventually_mul_sq_lt_nhdsGT K (by positivity : 0 < 4 * δ₁)] with r hr hrρ hr2
  filter_upwards [hr, hΩ, hΩD, hu, hfl, hAΩ, hκ, hκK, hεκ self_mem_nhdsWithin]
    with n hn hΩn hΩDn hun hfln hAΩn hκn hκKn (hεκn : 0 < ε n / κ n) w₁ hw₁ w₂ hw₂
  have hεn : 0 < ε n := (div_pos_iff_of_pos_right hκn).1 hεκn
  have hR0 : 0 < R * ε n := mul_pos (by linarith) hεn
  have hRε : ε n ≤ R * ε n := le_mul_of_one_le_left hεn.le hR1
  have hrκ : r * κ n ≤ ρ * κ n := mul_le_mul_of_nonneg_right hrρ.2.le hκn.le
  have hb2 : (r * κ n / 2) ^ 2 < δ₁ := by
    have h := pow_le_pow_left₀ (mul_nonneg hrρ.1.le hκn.le)
      (mul_le_mul_of_nonneg_left hκKn hrρ.1.le) 2
    nlinarith
  -- The neck `R εₙ ≤ |w - sₙ| ≤ r κₙ` is the annulus `a / 4 ≤ |w - sₙ| ≤ 2b` for `a = 4 R εₙ`
  -- and `b = r κₙ / 2`, whose middle `a / 2 ≤ |w - sₙ| ≤ 3b / 2` has image of diameter less
  -- than `ε'`.
  have h4 : 4 * (R * ε n) / 4 = R * ε n := by ring
  have h2 : 2 * (r * κ n / 2) = r * κ n := by ring
  exact hsmall (w₀ := s n) (a := 4 * (R * ε n)) (b := r * κ n / 2) (by positivity) hΩn hΩDn hun
    hfln (fun w hw ↦ hAΩn w ⟨by linarith [hw.1], by linarith [hw.2]⟩) (by rwa [h4, h2]) hb2
    w₁ ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩ w₂ ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩

/-- **A bubble of Floer solutions is attached at its bubbling point in an outer rescaling.** Under
the hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested`,
with the same threshold `δ` and a nontrivial filter `l`, suppose moreover that the rescaled maps
`w ↦ uₙ(sₙ + εₙ w)` converge through `e` near infinity to a map `g`, and that `g(w) → q` as
`w → ∞`. Then `q = p`: the limit at infinity of the bubble is the value at the bubbling point `z₀`
of the limit of the outer rescaling. For two consecutive levels of a bubble tree, the child level
is attached to its parent at the bubbling point. -/
theorem IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ [l.NeBot] ⦃u : ι → ℝ × ℝ → M⦄ ⦃Ω : ι → Set (ℝ × ℝ)⦄
      ⦃s c' : ι → ℂ⦄ ⦃ε κ : ι → ℝ⦄ ⦃ρ : ℝ⦄ ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄ ⦃g : ℂ → M⦄ ⦃q : M⦄,
      Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0) → (∀ᶠ n in l, 0 < κ n) → 0 < ρ →
      (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r * κ n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      Tendsto (fun n ↦ (κ n)⁻¹ • (s n - c' n)) l (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀,
        Tendsto (fun n ↦ e (u n (equivRealProdCLM (c' n + κ n • z)))) l (𝓝 (e (f z)))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      (∀ᶠ w in cocompact ℂ,
        Tendsto (fun n ↦ e (u n (equivRealProdCLM (s n + ε n • w)))) l (𝓝 (e (g w)))) →
      Tendsto g (cocompact ℂ) (𝓝 q) → p = q := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested he he_inj hV
      hD hDV hJ hXs hXt hJt hc hJc hBs hBt
  exact ⟨δ, hδ, fun ι l _ u Ω s c' ε κ ρ z₀ f p g q hεκ hκ hρ hΩ hΩD hu hfl hAΩ hE hin hout hs hf
    hp hg hq ↦ eq_of_forall_eventually_dist_lt_annulus_nested
      (MDifferentiable.continuous he) he_inj hεκ hκ
      (hneck hεκ hκ hρ hΩ hΩD hu hfl hAΩ hE hin hout hs hf hp) hg hq⟩

/-! #### The bubble of the solutions themselves -/

/-- **No energy is lost in the neck between a bubble of Floer solutions and its bubbling point.**
Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let `e : M → F` be an
injective differentiable map, and let `J(z, x)` be almost complex structures tamed by `ω` and
`K = K_s ds + K_t dt` a perturbation, depending on the domain point `z`, whose structures and
Hamiltonian vector fields read in every chart are `C²` on `V ×` the chart target for an open set `V`
containing a compact domain window `D`, with `J` uniformly tame with respect to `e` on `D`,
`c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards `d e (X_{K_s})`, `d e (X_{K_t})` at most
`B` there. There is `δ > 0` with the following property. Let `uₙ`, indexed along a filter `l`, be
eventually `C³` solutions of the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on open sets
`Ωₙ ⊆ D`, read in the complex coordinate `w`, let `sₙ` be centres and `εₙ → 0⁺` scales along `l`,
and let `ρ > 0`. Suppose that the annulus `εₙ / 4 ≤ |w - sₙ| ≤ 2ρ` eventually lies in `Ωₙ` and
carries energy less than `δ`, that for every `η > 0` and all large `R` the inner collars
`R εₙ / 2 ≤ |w - sₙ| ≤ 3 R εₙ / 2` eventually carry energy less than `η`, and that for every
`η > 0` and all small `r > 0` the outer collars `r / 2 ≤ |w - sₙ| ≤ 3r / 2` eventually carry energy
less than `η`. Then for every `η > 0`, for all large `R` and then all small `r > 0`, the necks
`R εₙ ≤ |w - sₙ| ≤ r` eventually carry energy less than `η`. -/
theorem IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃u : ι → ℝ × ℝ → M⦄ ⦃Ω : ι → Set (ℝ × ℝ)⦄ ⦃s : ι → ℂ⦄
      ⦃ε : ι → ℝ⦄ ⦃ρ : ℝ⦄,
      Tendsto ε l (𝓝[>] 0) → 0 < ρ → (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ r},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested he he_inj hV hD hDV hJ
      hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun ι l u Ω s ε ρ hε hρ hΩ hΩD hu hfl hAΩ hE hin hout ↦ ?_⟩
  simpa using h (κ := fun _ ↦ 1) (by simpa using hε) (by simp) hρ hΩ hΩD hu hfl
    (by simpa using hAΩ) (by simpa using hE) hin (by simpa using hout)

/-- **The neck maps close to the bubbling point of a limit of Floer solutions.** Under the
hypotheses of `IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer`, with
the same threshold `δ`, suppose moreover that the centres `sₙ` tend to `z₀`, that
`uₙ(z) → f(z)` for every `z ≠ z₀` near `z₀`, and that `f(z) → p` as `z → z₀`. Then for every
`ε > 0`, for all large `R` and then all small `r > 0`, the middles `2 R εₙ ≤ |w - sₙ| ≤ 3r / 4` of
the necks are eventually mapped into the `ε`-neighbourhood of `p`, measured through `e`. -/
theorem IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃u : ι → ℝ × ℝ → M⦄ ⦃Ω : ι → Set (ℝ × ℝ)⦄ ⦃s : ι → ℂ⦄
      ⦃ε : ι → ℝ⦄ ⦃ρ : ℝ⦄ ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄,
      Tendsto ε l (𝓝[>] 0) → 0 < ρ → (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      Tendsto s l (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀, Tendsto (fun n ↦ u n (equivRealProdCLM z)) l (𝓝 (f z))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 4},
          dist (e (u n (equivRealProdCLM w))) (e p) < ε' := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested he he_inj hV
      hD hDV hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun ι l u Ω s ε ρ z₀ f p hε hρ hΩ hΩD hu hfl hAΩ hE hin hout hs hf hp ↦ ?_⟩
  simpa using h (c' := fun _ ↦ 0) (κ := fun _ ↦ 1) (by simpa using hε) (by simp) hρ hΩ hΩD hu
    hfl (by simpa using hAΩ) (by simpa using hE) hin (by simpa using hout)
    (by simpa using hs) (hf.mono fun z hz ↦ by
      simpa [Function.comp_def] using ((MDifferentiable.continuous he).tendsto _).comp hz) hp

/-- **A bubble of Floer solutions is attached at its bubbling point.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer`, with the
same threshold `δ` and a nontrivial filter `l`, suppose moreover that the rescaled maps
`w ↦ uₙ(sₙ + εₙ w)` converge pointwise near infinity to a map `g`, and that `g(w) → q` as
`w → ∞`. Then `q = p`: the limit of the bubble at infinity is the limit at the bubbling point `z₀`
of the Floer solutions off `z₀`. -/
theorem IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ [l.NeBot] ⦃u : ι → ℝ × ℝ → M⦄ ⦃Ω : ι → Set (ℝ × ℝ)⦄
      ⦃s : ι → ℂ⦄ ⦃ε : ι → ℝ⦄ ⦃ρ : ℝ⦄ ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄ ⦃g : ℂ → M⦄ ⦃q : M⦄,
      Tendsto ε l (𝓝[>] 0) → 0 < ρ → (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      Tendsto s l (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀, Tendsto (fun n ↦ u n (equivRealProdCLM z)) l (𝓝 (f z))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      (∀ᶠ w in cocompact ℂ,
        Tendsto (fun n ↦ u n (equivRealProdCLM (s n + ε n • w))) l (𝓝 (g w))) →
      Tendsto g (cocompact ℂ) (𝓝 q) → p = q := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested he he_inj hV hD hDV hJ hXs hXt hJt
      hc hJc hBs hBt
  refine ⟨δ, hδ, fun ι l _ u Ω s ε ρ z₀ f p g q hε hρ hΩ hΩD hu hfl hAΩ hE hin hout hs hf hp hg
    hq ↦ ?_⟩
  have he' := MDifferentiable.continuous he
  exact h (c' := fun _ ↦ 0) (κ := fun _ ↦ 1) (by simpa using hε) (by simp) hρ hΩ hΩD hu hfl
    (by simpa using hAΩ) (by simpa using hE) hin (by simpa using hout)
    (by simpa using hs)
    (hf.mono fun z hz ↦ by simpa [Function.comp_def] using (he'.tendsto _).comp hz) hp
    (hg.mono fun w hw ↦ (he'.tendsto _).comp hw) hq

/-- **A mark in the neck of Floer solutions converges to the node.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer`, with the
same threshold `δ`, let marks `zₙ` converge to the bubbling point `z₀` while leaving the bubble
through its point at infinity, `εₙ⁻¹ • (zₙ - sₙ) → ∞`. Then their images `uₙ(zₙ)` converge to the
limit `p` at `z₀` of the Floer solutions off `z₀`: a mark in the neck between the bubble and its
bubbling point lies at the node. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_of_tendsto_cobounded_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃u : ι → ℝ × ℝ → M⦄ ⦃Ω : ι → Set (ℝ × ℝ)⦄ ⦃s : ι → ℂ⦄
      ⦃ε : ι → ℝ⦄ ⦃ρ : ℝ⦄ ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄ ⦃z : ι → ℂ⦄,
      Tendsto ε l (𝓝[>] 0) → 0 < ρ → (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      Tendsto s l (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀, Tendsto (fun n ↦ u n (equivRealProdCLM z)) l (𝓝 (f z))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      Tendsto (fun n ↦ (ε n)⁻¹ • (z n - s n)) l (cobounded ℂ) → Tendsto z l (𝓝 z₀) →
      Tendsto (fun n ↦ u n (equivRealProdCLM (z n))) l (𝓝 p) := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer he he_inj hV hD hDV
      hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun ι l u Ω s ε ρ z₀ f p z hε hρ hΩ hΩD hu hfl hAΩ hE hin hout hs hf hp hz hz₀ ↦
    ?_⟩
  refine ((MDifferentiable.continuous he).isClosedEmbedding he_inj).isInducing.tendsto_nhds_iff.2
    (tendsto_comp_of_neck (v := fun n w ↦ e (u n (equivRealProdCLM w)))
      (forall_exists_eventually_dist_lt_of_forall_eventually_dist_lt_annulus
        (hneck hε hρ hΩ hΩD hu hfl hAΩ hE hin hout hs hf hp))
      (hε self_mem_nhdsWithin) hz (by simpa using hz₀.sub hs))

/-- **The marks in the neck of Floer solutions lie on a ghost component at the node.** Under the
hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer`, with the
same threshold `δ`, along a sequence, let finitely many marks `z k n` converge to the bubbling
point `z₀` while leaving the bubble through its point at infinity, `εₙ⁻¹ • (z k n - sₙ) → ∞`. Then
there are a subsequence and scales `τₙ > 0` along it, tending to `0` with `τₙ / εₙ → ∞`, such that
the marks rescaled at the centres by these scales, `τₙ⁻¹ • (z k n - sₙ)`, converge to points `ζ k`
of the closed unit ball, with `‖ζ k‖ = 1` for some `k`, and the maps rescaled in the same way,
`w ↦ uₙ(sₙ + τₙ w)`, converge through `e` to the constant map at `p`, locally uniformly off `0`. -/
theorem IsNondegenerate.exists_pos_forall_exists_strictMono_tendstoLocallyUniformlyOn_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : ℕ → Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℂ⦄ ⦃ε : ℕ → ℝ⦄ ⦃ρ : ℝ⦄
      ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄ ⦃κ : Type*⦄ [Finite κ] [Nonempty κ] ⦃z : κ → ℕ → ℂ⦄,
      Tendsto ε atTop (𝓝[>] 0) → 0 < ρ → (∀ᶠ n in atTop, IsOpen (Ω n)) → (∀ᶠ n in atTop, Ω n ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      Tendsto s atTop (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀, Tendsto (fun n ↦ u n (equivRealProdCLM z)) atTop (𝓝 (f z))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      (∀ k, Tendsto (fun n ↦ (ε n)⁻¹ • (z k n - s n)) atTop (cobounded ℂ)) →
      (∀ k, Tendsto (z k) atTop (𝓝 z₀)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
        Tendsto (fun n ↦ τ n / ε (φ n)) atTop atTop ∧
        ∃ ζ : κ → ℂ, (∀ k, ‖ζ k‖ ≤ 1) ∧ (∃ k, ‖ζ k‖ = 1) ∧
          (∀ k, Tendsto (fun n ↦ (τ n)⁻¹ • (z k (φ n) - s (φ n))) atTop (𝓝 (ζ k))) ∧
          TendstoLocallyUniformlyOn
            (fun n w ↦ e (u (φ n) (equivRealProdCLM (s (φ n) + τ n • w)))) (fun _ ↦ e p) atTop
            {0}ᶜ := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer he he_inj hV hD hDV
      hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun u Ω s ε ρ z₀ f p κ _ _ z hε hρ hΩ hΩD hu hfl hAΩ hE hin hout hs hf hp hz hz₀ ↦
    exists_strictMono_tendstoLocallyUniformlyOn_comp_add_smul_of_neck
      (v := fun n w ↦ e (u n (equivRealProdCLM w)))
      (forall_exists_eventually_dist_lt_of_forall_eventually_dist_lt_annulus
        (hneck hε hρ hΩ hΩD hu hfl hAΩ hE hin hout hs hf hp))
      (hε self_mem_nhdsWithin) hz fun k ↦ by simpa using (hz₀ k).sub hs⟩

end Floer

end TauCeti.SmoothTwoForm
