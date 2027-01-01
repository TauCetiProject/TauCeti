/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FrechetSubdifferential.Limiting
public import TauCeti.Analysis.Calculus.LimitingNormalCone
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.Deriv.PositivePart

/-!
# Subgradients as normals to the epigraph

Let `E` be a real normed space, `f : E → EReal`, and `x` a point where `f x = α` is finite. The
real epigraph of `f` is the set `{p : E × ℝ | f p.1 ≤ p.2}`, and a functional on `E × ℝ` is written
`v.coprod a` for `v : StrongDual ℝ E` and `a : StrongDual ℝ ℝ`; thus `v.coprod (-1)` is the pair
`(v, -1)` and `v.coprod 0` the horizontal pair `(v, 0)`. This file shows that the regular, limiting
and horizon subgradients of `f` at `x` are read off from the normals to the epigraph at `(x, α)`
(Rockafellar–Wets, Theorem 8.9):

* `v` is a regular subgradient exactly when `(v, -1)` is a regular normal;
* `v` is a limiting subgradient exactly when `(v, -1)` is a limiting normal;
* every horizon subgradient `v` gives a limiting normal `(v, 0)`, and, in finite dimension and when
  `f` is lower semicontinuous at the points near `x`, these are all the horizontal limiting normals.

Regular normals to an epigraph point downwards
(`TauCeti.apply_zero_one_nonpos_of_mem_regularNormalCone_epigraph`), and those pointing strictly
downwards are, after normalization, regular subgradients at a point of the graph
(`TauCeti.eq_and_mem_regularSubdiff_of_mem_regularNormalCone`). The horizontal normals
are the difficulty. For them we show that, near a point of the graph where `f` is lower
semicontinuous nearby, a horizontal regular normal `(v, 0)` is the limit of regular normals pointing
strictly downwards at nearby points of the epigraph. For this we minimize over a compact part of
the epigraph the function
`(y, β) ↦ c (β - α) + K max (β - α) 0 ^ 2 + K ‖T (y - x)‖ ^ 2 - v (y - x)`, where `T` is a
linear equivalence with a Euclidean space, so that the penalty is differentiable; Fermat's rule on
sets (`IsLocalMinOn.neg_mem_regularNormalCone`) then provides a regular normal at the minimizer
whose vertical component is at most `-c < 0`, and the normality of `(v, 0)` confines the minimizer
near `(x, α)` as `c → 0`.

## Main results

* `TauCeti.mem_regularSubdiff_iff_coprod_neg_one_mem_regularNormalCone`: regular subgradients are
  the `v` with `(v, -1)` a regular normal to the epigraph.
* `TauCeti.mem_limitingSubdiff_iff_coprod_neg_one_mem_limitingNormalCone`: limiting subgradients
  are the `v` with `(v, -1)` a limiting normal to the epigraph.
* `TauCeti.coprod_zero_mem_limitingNormalCone_of_mem_horizonSubdiff`: a horizon subgradient `v`
  gives a limiting normal `(v, 0)`.
* `TauCeti.mem_horizonSubdiff_iff_coprod_zero_mem_limitingNormalCone`: in finite dimension, for
  `f` lower semicontinuous at the points near `x`, horizon subgradients are exactly the `v` with
  `(v, 0)` a limiting normal to the epigraph.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998, Theorem 8.9, pp. 304-305.
-/

public section

open Filter Set Topology ContinuousLinearMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E} {α : ℝ}
  {v : StrongDual ℝ E}

/-! ### Regular normals to the epigraph -/

/-- A regular normal to the epigraph is nonpositive on every vertical direction `(0, t)` along
which the epigraph contains a segment. -/
private theorem apply_zero_nonpos_of_mem_regularNormalCone_epigraph {p : E × ℝ}
    {ζ : StrongDual ℝ (E × ℝ)} (hζ : ζ ∈ regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} p) {t : ℝ}
    (ht : f p.1 ≤ ↑(p.2 + t)) : ζ (0, t) ≤ 0 := by
  have hp : f p.1 ≤ p.2 := mem_of_mem_regularNormalCone hζ
  have hseg : segment ℝ p (p + (0, t)) ⊆ {q : E × ℝ | f q.1 ≤ q.2} := by
    rw [segment_eq_image']
    rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp only [add_sub_cancel_left, mem_ofPred_eq, Prod.fst_add, Prod.smul_mk, smul_zero, add_zero,
      Prod.snd_add, smul_eq_mul]
    rcases le_total 0 t with h | h
    · exact hp.trans (EReal.coe_le_coe_iff.2 (by nlinarith))
    · exact ht.trans (EReal.coe_le_coe_iff.2 (by nlinarith))
  simpa using regularNormalCone_subset_polar hζ _ (sub_mem_posTangentConeAt_of_segment_subset hseg)

/-- Regular normals to the epigraph point downwards: their value on the vertical direction
`(0, 1)` is nonpositive. -/
theorem apply_zero_one_nonpos_of_mem_regularNormalCone_epigraph {p : E × ℝ}
    {ζ : StrongDual ℝ (E × ℝ)} (hζ : ζ ∈ regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} p) :
    ζ (0, 1) ≤ 0 :=
  apply_zero_nonpos_of_mem_regularNormalCone_epigraph hζ <|
    (mem_of_mem_regularNormalCone hζ).trans (EReal.coe_le_coe_iff.2 (by linarith))

/-- At a point strictly above the graph, regular normals to the epigraph are horizontal. -/
private theorem apply_zero_one_eq_zero_of_mem_regularNormalCone_epigraph_of_lt {p : E × ℝ}
    {ζ : StrongDual ℝ (E × ℝ)} (hζ : ζ ∈ regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} p)
    (hlt : f p.1 < p.2) : ζ (0, 1) = 0 := by
  obtain ⟨r, hr, hrp⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have h := apply_zero_nonpos_of_mem_regularNormalCone_epigraph hζ (t := r - p.2)
    (by simpa using hr.le)
  have hsmul : ((0 : E), r - p.2) = (r - p.2) • ((0 : E), (1 : ℝ)) := by simp
  rw [hsmul, map_smul, smul_eq_mul] at h
  have hrp' : r - p.2 < 0 := by linarith [EReal.coe_lt_coe_iff.1 hrp]
  exact le_antisymm (apply_zero_one_nonpos_of_mem_regularNormalCone_epigraph hζ)
    (nonneg_of_mul_nonpos_right h hrp')

/-- The size of the point `(h, z h - ε ‖h‖)` below the graph of a functional `z`. -/
private theorem norm_mk_sub_mul_norm_le (z : StrongDual ℝ E) (h : E) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖((h, z h - ε * ‖h‖) : E × ℝ)‖ ≤ (‖z‖ + ε + 1) * ‖h‖ := by
  have hzd : |z h| ≤ ‖z‖ * ‖h‖ := by
    rw [← Real.norm_eq_abs]; exact z.le_opNorm _
  refine norm_prod_le_iff.2 ⟨by nlinarith [norm_nonneg z, norm_nonneg h], ?_⟩
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ε * ‖h‖)]
  nlinarith [norm_nonneg h]

/-- A regular normal `ζ` to the epigraph at `p` pointing strictly downwards, `ζ (0, 1) < 0`, is
taken at a point of the graph, and `ζ` restricted to `E` and divided by `-ζ (0, 1)` is a regular
subgradient there. -/
theorem eq_and_mem_regularSubdiff_of_mem_regularNormalCone {p : E × ℝ} {ζ : StrongDual ℝ (E × ℝ)}
    (hζ : ζ ∈ regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} p) (hneg : ζ (0, 1) < 0) :
    f p.1 = p.2 ∧ (-ζ (0, 1))⁻¹ • ζ.comp (inl ℝ E ℝ) ∈ regularSubdiff f p.1 := by
  have hp : f p.1 ≤ p.2 := mem_of_mem_regularNormalCone hζ
  have hfp : f p.1 = p.2 := hp.eq_of_not_lt fun h ↦
    hneg.ne (apply_zero_one_eq_zero_of_mem_regularNormalCone_epigraph_of_lt hζ h)
  refine ⟨hfp, ?_⟩
  set c := -ζ (0, 1) with hc
  have hc0 : 0 < c := neg_pos.2 hneg
  set z := c⁻¹ • ζ.comp (inl ℝ E ℝ) with hz
  have hdecomp (q : E × ℝ) : ζ q = c * z q.1 - c * q.2 := by
    have hq : q = ((q.1, 0) : E × ℝ) + q.2 • ((0 : E), (1 : ℝ)) := by ext <;> simp
    have hz1 : c * z q.1 = ζ (q.1, 0) := by
      rw [hz, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc0.ne', comp_apply, inl_apply]
    rw [hz1]
    conv_lhs => rw [hq, map_add, map_smul, smul_eq_mul]
    rw [hc]
    ring
  refine mem_regularSubdiff_iff.2 ⟨by simp [hfp], by simp [hfp], fun ε hε ↦ ?_⟩
  set ε' := c * ε / (2 * (‖z‖ + ε + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hnormal := (mem_regularNormalCone_iff.1 hζ).2 ε' hε'0
  rw [eventually_nhdsWithin_iff] at hnormal
  set g : E → E × ℝ := fun y ↦ (y, p.2 + (z (y - p.1) - ε * ‖y - p.1‖))
  have hgc : Continuous g := by fun_prop
  have hgt : Tendsto g (𝓝 p.1) (𝓝 p) := by simpa [g] using hgc.tendsto p.1
  filter_upwards [hgt.eventually hnormal] with y hy
  rw [hfp, ← EReal.coe_add]
  by_contra hlt
  push Not at hlt
  have h1 := hy hlt.le
  set d := ‖y - p.1‖
  have hgp : g y - p = (y - p.1, z (y - p.1) - ε * d) := by ext <;> simp [g, d]
  rw [hgp, hdecomp] at h1
  simp only at h1
  have hd : 0 ≤ d := norm_nonneg _
  have hn := norm_mk_sub_mul_norm_le z (y - p.1) hε.le
  have hd0 : d = 0 := by
    have h2 : c * ε * d ≤ ε' * ((‖z‖ + ε + 1) * d) := by
      nlinarith [mul_le_mul_of_nonneg_left hn hε'0.le]
    have h3 : ε' * (‖z‖ + ε + 1) = c * ε / 2 := by
      rw [hε']; field_simp
    nlinarith [mul_pos hc0 hε]
  have hy' : y = p.1 := sub_eq_zero.1 (norm_eq_zero.1 hd0)
  simp [hd0, hy', hfp] at hlt

/-! ### Regular and limiting subgradients -/

/-- A regular subgradient `v` gives the regular normal `(v, -1)` to the epigraph. -/
private theorem coprod_neg_one_mem_regularNormalCone (hfx : f x = α) (hv : v ∈ regularSubdiff f x) :
    v.coprod (-1) ∈ regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} (x, α) := by
  refine mem_regularNormalCone_iff.2 ⟨hfx.le, fun ε hε ↦ ?_⟩
  have h := (mem_regularSubdiff_iff.1 hv).2.2 ε hε
  have hfst : Tendsto Prod.fst (𝓝[{q : E × ℝ | f q.1 ≤ q.2}] (x, α)) (𝓝 x) :=
    (continuous_fst.tendsto (x, α)).mono_left nhdsWithin_le_nhds
  filter_upwards [hfst.eventually h, self_mem_nhdsWithin] with q hq hqepi
  rw [hfx, ← EReal.coe_add] at hq
  have h1 := EReal.coe_le_coe_iff.1 (hq.trans hqepi)
  have hn : ‖q.1 - x‖ ≤ ‖q - (x, α)‖ := norm_fst_le (q - (x, α))
  simp only [coprod_apply, Prod.fst_sub, Prod.snd_sub]
  rw [show (-1 : StrongDual ℝ ℝ) (q.2 - α) = -(q.2 - α) by simp]
  nlinarith

/-- At a point where `f x = α`, `v` is a regular subgradient of `f` exactly when `(v, -1)` is a
regular normal to the epigraph of `f` at `(x, α)`. -/
theorem mem_regularSubdiff_iff_coprod_neg_one_mem_regularNormalCone (hfx : f x = α) :
    v ∈ regularSubdiff f x ↔
      v.coprod (-1) ∈ regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} (x, α) := by
  refine ⟨coprod_neg_one_mem_regularNormalCone hfx, fun h ↦ ?_⟩
  simpa using (eq_and_mem_regularSubdiff_of_mem_regularNormalCone h (by simp)).2

/-- Convergence to a real number in `EReal` is convergence of the real parts. -/
private theorem tendsto_toReal_of_tendsto {a : ℕ → EReal} {α : ℝ}
    (ha : Tendsto a atTop (𝓝 (α : EReal))) : Tendsto (fun n ↦ (a n).toReal) atTop (𝓝 α) := by
  simpa [Function.comp_def] using
    (EReal.tendsto_toReal (EReal.coe_ne_top α) (EReal.coe_ne_bot α)).comp ha

/-- A function is finite where it has a regular subgradient. -/
private theorem coe_toReal_of_mem_regularSubdiff {u : E} {w : StrongDual ℝ E}
    (hw : w ∈ regularSubdiff f u) : f u = ((f u).toReal : EReal) :=
  (EReal.coe_toReal (mem_regularSubdiff_iff.1 hw).2.1 (mem_regularSubdiff_iff.1 hw).1).symm

/-- Along functionals on `E × ℝ` converging to `ζ₀`, the values on the vertical direction `(0, 1)`
and the restrictions to `E` converge to those of `ζ₀`. -/
private theorem tendsto_apply_zero_one_and_comp_inl {ι : Type*} {l : Filter ι}
    {ζ : ι → StrongDual ℝ (E × ℝ)} {ζ₀ : StrongDual ℝ (E × ℝ)} (hζ : Tendsto ζ l (𝓝 ζ₀)) :
    Tendsto (fun n ↦ ζ n (0, 1)) l (𝓝 (ζ₀ (0, 1))) ∧
      Tendsto (fun n ↦ (ζ n).comp (inl ℝ E ℝ)) l (𝓝 (ζ₀.comp (inl ℝ E ℝ))) :=
  ⟨((continuous_eval_const ((0 : E), (1 : ℝ))).tendsto _).comp hζ,
    (((inl ℝ E ℝ).precomp ℝ).continuous.tendsto _).comp hζ⟩

omit [NormedSpace ℝ E] in
/-- Along points `p n` of `E × ℝ` converging to `p₀`, with heights read in `EReal`, the tuples
`((p n).1, (p n).2, g n)` converge to `(p₀.1, p₀.2, g₀)` when `g n` converges to `g₀`. -/
private theorem tendsto_fst_coe_snd_prodMk {ι X : Type*} [TopologicalSpace X] {l : Filter ι}
    {p : ι → E × ℝ} {p₀ : E × ℝ} {g : ι → X} {g₀ : X} (hp : Tendsto p l (𝓝 p₀))
    (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun n ↦ ((p n).1, ((p n).2 : EReal), g n)) l (𝓝 (p₀.1, (p₀.2 : EReal), g₀)) :=
  ((continuous_fst.tendsto _).comp hp).prodMk_nhds
    (((continuous_coe_real_ereal.tendsto _).comp ((continuous_snd.tendsto _).comp hp)).prodMk_nhds
      hg)

/-- `coprodEquivL` sends the pair `(a, b)` to `a.coprod b`. -/
private theorem coprodEquivL_mk (a : StrongDual ℝ E) (b : StrongDual ℝ ℝ) :
    coprodEquivL (𝕜 := ℝ) (S := ℝ) (a, b) = a.coprod b :=
  ContinuousLinearMap.ext fun q ↦ by rw [coprodEquivL_apply_apply, coprod_apply]

/-- At a point where `f x = α`, `v` is a limiting subgradient of `f` exactly when `(v, -1)` is a
limiting normal to the epigraph of `f` at `(x, α)`. -/
theorem mem_limitingSubdiff_iff_coprod_neg_one_mem_limitingNormalCone (hfx : f x = α) :
    v ∈ limitingSubdiff f x ↔
      v.coprod (-1) ∈ limitingNormalCone {q : E × ℝ | f q.1 ≤ q.2} (x, α) := by
  constructor
  · intro hv
    obtain ⟨-, -, u, w, hw, hu, hfu, hwv⟩ := mem_limitingSubdiff_iff.1 hv
    have hfin (n : ℕ) := coe_toReal_of_mem_regularSubdiff (hw n)
    exact mem_limitingNormalCone_iff.2 ⟨hfx.le, fun n ↦ (u n, (f (u n)).toReal),
      fun n ↦ (w n).coprod (-1),
      fun n ↦ ⟨(hfin n).le, coprod_neg_one_mem_regularNormalCone (hfin n).symm.symm (hw n)⟩,
      hu.prodMk_nhds (tendsto_toReal_of_tendsto (hfx ▸ hfu)),
      by simpa only [Function.comp_def, coprodEquivL_mk] using
        ((coprodEquivL (𝕜 := ℝ) (E := E) (F := ℝ) (G := ℝ) (S := ℝ)).continuous.tendsto
          (v, -1)).comp (hwv.prodMk_nhds tendsto_const_nhds)⟩
  · intro hv
    obtain ⟨-, p, ζ, hpζ, hp, hζ⟩ := mem_limitingNormalCone_iff.1 hv
    have hlam : Tendsto (fun n ↦ ζ n (0, 1)) atTop (𝓝 (-1)) := by
      simpa using (tendsto_apply_zero_one_and_comp_inl hζ).1
    have hw : Tendsto (fun n ↦ (ζ n).comp (inl ℝ E ℝ)) atTop (𝓝 v) := by
      simpa using (tendsto_apply_zero_one_and_comp_inl hζ).2
    have hneg : ∀ᶠ n in atTop, ζ n (0, 1) < 0 := hlam.eventually (eventually_lt_nhds (by norm_num))
    refine mem_limitingSubdiff_iff_mem_closure.2 ⟨by simp [hfx], by simp [hfx], ?_⟩
    refine mem_closure_of_tendsto (b := atTop) (f := fun n ↦ ((p n).1, ((p n).2 : EReal),
      (-ζ n (0, 1))⁻¹ • (ζ n).comp (inl ℝ E ℝ))) ?_ ?_
    · rw [hfx]
      exact tendsto_fst_coe_snd_prodMk hp (by simpa using (hlam.neg.inv₀ (by norm_num)).smul hw)
    · filter_upwards [hneg] with n hn
      obtain ⟨h1, h2⟩ := eq_and_mem_regularSubdiff_of_mem_regularNormalCone (hpζ n).2 hn
      exact ⟨h1.symm, h2⟩

/-! ### Horizon subgradients -/

/-- At a point where `f x = α`, every horizon subgradient `v` of `f` gives a limiting normal
`(v, 0)` to the epigraph of `f` at `(x, α)`. -/
theorem coprod_zero_mem_limitingNormalCone_of_mem_horizonSubdiff (hfx : f x = α)
    (hv : v ∈ horizonSubdiff f x) :
    v.coprod 0 ∈ limitingNormalCone {q : E × ℝ | f q.1 ≤ q.2} (x, α) := by
  obtain ⟨-, -, u, w, c, hw, hc, hu, hfu, hwv⟩ := mem_horizonSubdiff_iff.1 hv
  have hfin (n : ℕ) := coe_toReal_of_mem_regularSubdiff (hw n).2
  refine mem_limitingNormalCone_iff.2 ⟨hfx.le, fun n ↦ (u n, (f (u n)).toReal),
    fun n ↦ c n • (w n).coprod (-1), fun n ↦ ⟨(hfin n).le, smul_mem_regularNormalCone (hw n).1.le
      (coprod_neg_one_mem_regularNormalCone (hfin n) (hw n).2)⟩,
    hu.prodMk_nhds (tendsto_toReal_of_tendsto (hfx ▸ hfu)), ?_⟩
  -- `c n • (w n).coprod (-1)` is the image of `c n • (w n, -1)` under `coprodEquivL`.
  have hc' : Tendsto (fun n ↦ c n • (-1 : StrongDual ℝ ℝ)) atTop (𝓝 0) := by
    simpa only [zero_smul] using hc.smul_const (-1 : StrongDual ℝ ℝ)
  have h := (coprodEquivL (𝕜 := ℝ) (E := E) (F := ℝ) (G := ℝ) (S := ℝ)).continuous.tendsto (v, 0)
    |>.comp (hwv.prodMk_nhds hc')
  rw [coprodEquivL_mk] at h
  refine h.congr fun n ↦ ContinuousLinearMap.ext fun q ↦ ?_
  rw [Function.comp_apply, ← Prod.smul_mk, map_smul, smul_apply, smul_apply,
    coprodEquivL_apply_apply, coprod_apply]

/-! ### Horizontal normals of lower semicontinuous functions -/

/-- Since the epigraph is stable under upward translation, a regular normal at `(y, β)` is also a
regular normal at every lower point `(y, γ)` of the epigraph. -/
private theorem regularNormalCone_epigraph_subset {y : E} {β γ : ℝ} (hγ : f y ≤ γ) (hγβ : γ ≤ β) :
    regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} (y, β) ⊆
      regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} (y, γ) := by
  intro ζ hζ
  refine mem_regularNormalCone_iff.2 ⟨hγ, fun ε hε ↦ ?_⟩
  have hT : Tendsto (fun q : E × ℝ ↦ q + ((0 : E), β - γ))
      (𝓝[{q : E × ℝ | f q.1 ≤ q.2}] (y, γ)) (𝓝[{q : E × ℝ | f q.1 ≤ q.2}] (y, β)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun q : E × ℝ ↦ q + ((0 : E), β - γ) := by fun_prop
      have h := (hc.tendsto (y, γ)).mono_left
        (nhdsWithin_le_nhds (s := {q : E × ℝ | f q.1 ≤ q.2}))
      convert h using 2
      ext <;> simp
    · filter_upwards [self_mem_nhdsWithin] with q hq
      simp only [Prod.fst_add, add_zero, Prod.snd_add]
      exact hq.trans (EReal.coe_le_coe_iff.2 (by linarith))
  filter_upwards [hT.eventually ((mem_regularNormalCone_iff.1 hζ).2 ε hε)] with q hq
  have h : q + ((0 : E), β - γ) - (y, β) = q - (y, γ) :=
    Prod.ext (by simp) (by simp only [Prod.snd_sub, Prod.snd_add]; ring)
  rwa [h] at hq

/-- The real inequality behind the localization of the minimizer in
`exists_regularNormalCone_near_of_penalty`: here `a` and `b` are the horizontal and vertical
displacements of the minimizer, and `d` is the value of `v` on its horizontal displacement. -/
private theorem mul_le_of_penalty {a b c K ε m η d : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hε : 0 < ε)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hb : -η < b) (hcη : c * η ≤ ε ^ 2 / K)
    (hΨ : c * b + K * max b 0 ^ 2 + K * a ^ 2 ≤ d) (hd : d ≤ ε * max (m * a) (max b 0)) :
    K * a ≤ ε * (m + 1) ∧ K * max b 0 ≤ ε * (m + 1) := by
  rcases le_total 0 b with hb0 | hb0
  · rw [max_eq_left hb0] at hΨ hd ⊢
    rcases le_total a b with hab | hab
    · have h1 : max (m * a) b ≤ (m + 1) * b := max_le (by nlinarith) (by nlinarith)
      have h2 : K * b ^ 2 ≤ ε * (m + 1) * b := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hε.le, mul_nonneg hc hb0]
      have h3 : K * b ≤ ε * (m + 1) := by
        rcases hb0.eq_or_lt with h | h
        · rw [← h]; nlinarith
        · exact le_of_mul_le_mul_right (by nlinarith) h
      exact ⟨by nlinarith, h3⟩
    · have h1 : max (m * a) b ≤ (m + 1) * a := max_le (by nlinarith) (by nlinarith)
      have h2 : K * a ^ 2 ≤ ε * (m + 1) * a := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hε.le, mul_nonneg hc hb0]
      have h3 : K * a ≤ ε * (m + 1) := by
        rcases ha.eq_or_lt with h | h
        · rw [← h]; nlinarith
        · exact le_of_mul_le_mul_right (by nlinarith) h
      exact ⟨h3, by nlinarith⟩
  · rw [max_eq_right hb0] at hΨ hd ⊢
    rw [max_eq_left (by positivity)] at hd
    refine ⟨?_, by nlinarith⟩
    by_contra h
    push Not at h
    have ha0 : 0 < a := by
      by_contra h'
      push Not at h'
      nlinarith
    have h2 : c * η * K ≤ ε ^ 2 := by rwa [le_div_iff₀ hK] at hcη
    have h3 : ε ^ 2 < ε * (K * a) := by nlinarith
    have h4 : c * (-b) ≤ c * η := mul_le_mul_of_nonneg_left (by linarith) hc
    have h5 : K * (K * a ^ 2) ≤ K * (ε * m * a + c * η) := by
      apply mul_le_mul_of_nonneg_left _ hK.le; nlinarith
    nlinarith [mul_lt_mul_of_pos_left h ha0]

omit [NormedSpace ℝ E] in
/-- A continuous function attains its minimum on the part of the epigraph lying over a compact set
where `f` is lower semicontinuous and bounded below, and below a given height. -/
private theorem exists_isMinOn_epigraph {D : Set E} (hD : IsCompact D)
    (hf : ∀ y ∈ D, LowerSemicontinuousAt f y) {γ : ℝ} (hlow : ∀ y ∈ D, (γ : EReal) ≤ f y)
    {B : ℝ} {Ψ : E × ℝ → ℝ} (hΨ : Continuous Ψ) {p₀ : E × ℝ}
    (hp₀ : p₀ ∈ {p : E × ℝ | p.1 ∈ D ∧ f p.1 ≤ p.2 ∧ p.2 ≤ B}) :
    ∃ p ∈ {p : E × ℝ | p.1 ∈ D ∧ f p.1 ≤ p.2 ∧ p.2 ≤ B},
      IsMinOn Ψ {p : E × ℝ | p.1 ∈ D ∧ f p.1 ≤ p.2 ∧ p.2 ≤ B} p := by
  have hlsc : LowerSemicontinuousOn f D := fun y hy ↦ (hf y hy).lowerSemicontinuousWithinAt D
  have hclosed : IsClosed {p : E × ℝ | p.1 ∈ D ∧ f p.1 ≤ p.2 ∧ p.2 ≤ B} := by
    have h1 := (lowerSemicontinuousOn_iff_isClosed_epigraph hD.isClosed).1 hlsc
    have h2 : IsClosed {p : E × ℝ | p.1 ∈ D ∧ f p.1 ≤ p.2} :=
      h1.preimage (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
    have h3 : IsClosed {p : E × ℝ | p.2 ≤ B} := isClosed_le continuous_snd continuous_const
    convert h2.inter h3 using 1
    ext p
    simp [and_assoc]
  have hsub : {p : E × ℝ | p.1 ∈ D ∧ f p.1 ≤ p.2 ∧ p.2 ≤ B} ⊆ D ×ˢ Icc γ B := fun p hp ↦
    ⟨hp.1, EReal.coe_le_coe_iff.1 ((hlow _ hp.1).trans hp.2.1), hp.2.2⟩
  exact ((hD.prod isCompact_Icc).of_isClosed_subset hclosed hsub).exists_isMinOn ⟨p₀, hp₀⟩
    hΨ.continuousOn

/-- The derivative of the penalized function minimized in
`exists_regularNormalCone_near_of_penalty`. -/
private theorem hasFDerivAt_penalty {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →L[ℝ] F) (u : E) (γ c K : ℝ) (v : StrongDual ℝ E) (p : E × ℝ) :
    HasFDerivAt (fun q : E × ℝ ↦
        c * (q.2 - γ) + K * max (q.2 - γ) 0 ^ 2 + K * ‖T (q.1 - u)‖ ^ 2 - v (q.1 - u))
      ((c + K * (2 * max (p.2 - γ) 0)) • snd ℝ E ℝ +
        (K • (2 • (innerSL ℝ (T (p.1 - u))).comp T) - v).comp (fst ℝ E ℝ)) p := by
  have h2 : HasFDerivAt (fun q : E × ℝ ↦ q.2 - γ) (snd ℝ E ℝ) p := hasFDerivAt_snd.sub_const γ
  have h1 : HasFDerivAt (fun q : E × ℝ ↦ q.1 - u) (fst ℝ E ℝ) p := hasFDerivAt_fst.sub_const u
  have hmax := (hasDerivAt_max_zero_pow (n := 2) (by norm_num) (p.2 - γ)).comp_hasFDerivAt p h2
  have hT := (T.hasFDerivAt.comp p h1).norm_sq
  have hv := v.hasFDerivAt.comp p h1
  refine ((((h2.const_mul c).add (hmax.const_mul K)).add (hT.const_mul K)).sub hv).congr_fderiv ?_
  ext <;> simp

/-- The distance from the normal given by Fermat's rule to the horizontal normal `(v, 0)`. -/
private theorem norm_neg_penalty_deriv_sub_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (T : E →L[ℝ] F) (w : F) {K : ℝ} (hK : 0 ≤ K) (c' : ℝ)
    (v : StrongDual ℝ E) :
    ‖-(c' • snd ℝ E ℝ + (K • (2 • (innerSL ℝ w).comp T) - v).comp (fst ℝ E ℝ)) -
        v.comp (fst ℝ E ℝ)‖ ≤ |c'| + 2 * K * ‖w‖ * ‖T‖ := by
  have h : -(c' • snd ℝ E ℝ + (K • (2 • (innerSL ℝ w).comp T) - v).comp (fst ℝ E ℝ)) -
      v.comp (fst ℝ E ℝ) =
        -(c' • snd ℝ E ℝ) - (K • (2 • (innerSL ℝ w).comp T)).comp (fst ℝ E ℝ) := by
    ext <;> simp
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ E ℝ)
  · refine (opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E ℝ)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hK]
    have h1 := opNorm_comp_le (innerSL ℝ w) T
    rw [innerSL_apply_norm] at h1
    have h2 := (norm_nsmul_le (n := 2) (a := (innerSL ℝ w).comp T)).trans
      (mul_le_mul_of_nonneg_left h1 (by norm_num))
    have h3 := mul_le_mul_of_nonneg_left h2 hK
    push_cast at h3
    linarith

/-- The localization of the minimizer in `exists_regularNormalCone_near_of_penalty`, in terms of
its horizontal and vertical displacements `a` and `b` and the value `d` of `v` on its horizontal
displacement: the top of the compact set is not reached, and both displacements are small. -/
private theorem mul_le_and_lt_of_penalty {a b d m ε η B R K c : ℝ} (ha0 : 0 ≤ a) (haR : a ≤ R)
    (hb : -η < b) (hm0 : 0 ≤ m) (hε : 0 < ε) (hB : 0 < B) (hR : 0 < R)
    (hmR : (m + 1) * R ≤ B) (hRv : R * (‖v‖ * m + 1) ≤ ε * (m + 1) * B) (hK : 0 < K)
    (hKR : K * R = 2 * ε * (m + 1)) (hc : 0 < c) (hcη : c * η ≤ ε ^ 2 / K)
    (hΨ : c * b + K * max b 0 ^ 2 + K * a ^ 2 ≤ d) (hdv : d ≤ ‖v‖ * (m * R))
    (hd : b < B → d ≤ ε * max (m * a) (max b 0)) :
    K * a ≤ ε * (m + 1) ∧ K * max b 0 ≤ ε * (m + 1) ∧ b < B := by
  have hbB' : b < B := by
    by_contra h
    push Not at h
    have hb0 : 0 ≤ b := hB.le.trans h
    rw [max_eq_left hb0] at hΨ
    have h2 : K * B ^ 2 ≤ ‖v‖ * (m * R) := by
      nlinarith [mul_nonneg hc.le hb0, sq_nonneg a, mul_le_mul h h hB.le hb0]
    have h3 : K * B ^ 2 * R = 2 * ε * (m + 1) * B ^ 2 := by rw [mul_right_comm, hKR]
    have hRB : R ≤ B := by nlinarith
    have h4 : 2 * ε * (m + 1) * B ^ 2 ≤ ‖v‖ * m * R ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h2 hR.le]
    have h5 : ‖v‖ * m * R ^ 2 ≤ ε * (m + 1) * B * R := by
      nlinarith [mul_le_mul_of_nonneg_left hRv hR.le]
    have h6 : ε * (m + 1) * B * R ≤ ε * (m + 1) * B * B :=
      mul_le_mul_of_nonneg_left hRB (by positivity)
    nlinarith [mul_pos (mul_pos hε (by linarith : (0 : ℝ) < m + 1)) (mul_pos hB hB)]
  obtain ⟨hKa, hKb⟩ := mul_le_of_penalty ha0 hK hε hm0 hc.le hb hcη hΨ (hd hbB')
  exact ⟨hKa, hKb, hbB'⟩

/-- The normality of `(v, 0)` at `(u, γ)`, tested at the point above `p.1` at height
`γ + max (p.2 - γ) 0`. -/
private theorem apply_le_mul_max_of_normal {u : E} {γ ε r : ℝ}
    (hnormal : ∀ q : E × ℝ, f q.1 ≤ q.2 → dist q (u, γ) < r → v (q.1 - u) ≤ ε * ‖q - (u, γ)‖)
    {p : E × ℝ} (hpepi : f p.1 ≤ p.2) (hp1 : ‖p.1 - u‖ < r) (hp2 : p.2 - γ < r) (hr : 0 < r) :
    v (p.1 - u) ≤ ε * max ‖p.1 - u‖ (max (p.2 - γ) 0) := by
  have hnorm : ‖((p.1, γ + max (p.2 - γ) 0) : E × ℝ) - (u, γ)‖ =
      max ‖p.1 - u‖ (max (p.2 - γ) 0) := by
    rw [Prod.norm_def]
    simp [abs_of_nonneg (le_max_right (p.2 - γ) 0)]
  have hlt : dist ((p.1, γ + max (p.2 - γ) 0) : E × ℝ) (u, γ) < r := by
    rw [dist_eq_norm, hnorm]
    exact max_lt hp1 (max_lt hp2 hr)
  have hmem : f p.1 ≤ ((γ + max (p.2 - γ) 0 : ℝ) : EReal) :=
    hpepi.trans (EReal.coe_le_coe_iff.2 (by linarith [le_max_left (p.2 - γ) 0]))
  have h := hnormal _ hmem hlt
  rwa [hnorm] at h

omit [NormedSpace ℝ E] in
/-- A minimizer over the part `{g y ≤ R, β ≤ B}` of the epigraph at which both constraints are
inactive is a local minimizer over the whole epigraph. -/
private theorem isLocalMinOn_of_isMinOn_epigraph {g : E → ℝ} (hg : Continuous g) {R B : ℝ}
    {Ψ : E × ℝ → ℝ} {p : E × ℝ}
    (hpmin : IsMinOn Ψ {q : E × ℝ | q.1 ∈ {y : E | g y ≤ R} ∧ f q.1 ≤ q.2 ∧ q.2 ≤ B} p)
    (hR : g p.1 < R) (hB : p.2 < B) : IsLocalMinOn Ψ {q : E × ℝ | f q.1 ≤ q.2} p := by
  have hW : {q : E × ℝ | g q.1 < R ∧ q.2 < B} ∈ 𝓝 p :=
    ((isOpen_lt (hg.comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨hR, hB⟩
  filter_upwards [nhdsWithin_le_nhds hW, self_mem_nhdsWithin] with q hqW hq
  exact isMinOn_iff.1 hpmin q ⟨hqW.1.le, hq, hqW.2.le⟩

/-- The variational step behind `exists_regularNormalCone_near_of_apply_zero_one_eq_zero`, for
given parameters: the minimizer over a compact part of the epigraph of
`(y, β) ↦ c (β - γ) + K max (β - γ) 0 ^ 2 + K ‖T (y - u)‖ ^ 2 - v (y - u)` carries a regular normal
pointing strictly downwards, within `δ` of `(v, 0)`. -/
private theorem exists_regularNormalCone_near_of_penalty [ProperSpace E] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u : E} {γ : ℝ} (hfu : f u = γ)
    (T : E →L[ℝ] F) {m : ℝ} (hm0 : 0 ≤ m) (hmT : ∀ y, ‖y‖ ≤ m * ‖T y‖)
    {ε δ r ρ η B R K c : ℝ} (hε : 0 < ε) (hεδ : ε * (2 + 2 * (m + 1) * (‖T‖ + 1)) = δ)
    (hnormal : ∀ q : E × ℝ, f q.1 ≤ q.2 → dist q (u, γ) < r → v (q.1 - u) ≤ ε * ‖q - (u, γ)‖)
    (hloc : ∀ y, dist y u < ρ → LowerSemicontinuousAt f y ∧ ((γ - η : ℝ) : EReal) < f y)
    (hηδ : η ≤ δ) (hB : 0 < B) (hBρ : B ≤ ρ) (hBr : B ≤ r) (hBδ : B ≤ δ) (hR : 0 < R)
    (hmR : (m + 1) * R ≤ B) (hRv : R * (‖v‖ * m + 1) ≤ ε * (m + 1) * B) (hK : 0 < K)
    (hKR : K * R = 2 * ε * (m + 1)) (hc : 0 < c) (hcε : c ≤ ε) (hcη : c * η ≤ ε ^ 2 / K) :
    ∃ p : E × ℝ, ∃ ζ' ∈ regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} p,
      ζ' (0, 1) < 0 ∧ dist p (u, γ) < δ ∧ dist ζ' (v.comp (fst ℝ E ℝ)) < δ := by
  have hmR' : m * R < B := by nlinarith
  -- Minimize the penalized function over a compact part of the epigraph.
  have hDsub (y : E) (hy : ‖T (y - u)‖ ≤ R) : dist y u ≤ m * R := by
    rw [dist_eq_norm]
    exact (hmT _).trans (mul_le_mul_of_nonneg_left hy hm0)
  have hDloc (y : E) (hy : ‖T (y - u)‖ ≤ R) := hloc y ((hDsub y hy).trans_lt (hmR'.trans_le hBρ))
  have hD : IsCompact {y : E | ‖T (y - u)‖ ≤ R} :=
    (isCompact_closedBall u (m * R)).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const)
      fun y hy ↦ Metric.mem_closedBall.2 (hDsub y hy)
  have hu₀ : (u, γ) ∈ {p : E × ℝ | p.1 ∈ {y : E | ‖T (y - u)‖ ≤ R} ∧ f p.1 ≤ p.2 ∧ p.2 ≤ γ + B} :=
    ⟨by simp [hR.le], hfu.le, by linarith⟩
  obtain ⟨p, ⟨hpD, hpepi, -⟩, hpmin⟩ := exists_isMinOn_epigraph hD
    (fun y hy ↦ (hDloc y hy).1) (γ := γ - η) (fun y hy ↦ (hDloc y hy).2.le)
    (Ψ := fun q ↦ c * (q.2 - γ) + K * max (q.2 - γ) 0 ^ 2 + K * ‖T (q.1 - u)‖ ^ 2 - v (q.1 - u))
    (by fun_prop) hu₀
  have hpD' : ‖T (p.1 - u)‖ ≤ R := hpD
  have hΨp : c * (p.2 - γ) + K * max (p.2 - γ) 0 ^ 2 + K * ‖T (p.1 - u)‖ ^ 2 ≤ v (p.1 - u) := by
    have h := isMinOn_iff.1 hpmin _ hu₀
    simp only [sub_self, mul_zero, max_self, map_zero, norm_zero, zero_pow two_ne_zero,
      add_zero] at h
    linarith
  have hp1 : ‖p.1 - u‖ ≤ m * ‖T (p.1 - u)‖ := hmT _
  have hp1R : ‖p.1 - u‖ < B := hp1.trans_lt ((mul_le_mul_of_nonneg_left hpD' hm0).trans_lt hmR')
  have hblow : -η < p.2 - γ := by
    have h := (hDloc p.1 hpD').2.trans_le hpepi
    rw [EReal.coe_lt_coe_iff] at h
    linarith
  have hdv : v (p.1 - u) ≤ ‖v‖ * (m * R) := (le_abs_self _).trans <| (v.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hp1.trans (mul_le_mul_of_nonneg_left hpD' hm0)) (norm_nonneg _))
  obtain ⟨hKa, hKb, hbtop⟩ := mul_le_and_lt_of_penalty (norm_nonneg _) hpD' hblow hm0 hε hB hR
    hmR hRv hK hKR hc hcη hΨp hdv fun hb ↦
      (apply_le_mul_max_of_normal hnormal hpepi (hp1R.trans_le hBr) (hb.trans_le hBr)
        (hB.trans_le hBr)).trans (mul_le_mul_of_nonneg_left (max_le_max hp1 le_rfl) hε.le)
  have haR : ‖T (p.1 - u)‖ < R := by nlinarith
  -- `p` is a local minimum of the penalized function on the epigraph.
  have hmin := isLocalMinOn_of_isMinOn_epigraph (g := fun y ↦ ‖T (y - u)‖) (by fun_prop) hpmin haR
    (show p.2 < γ + B by linarith)
  refine ⟨p, _, hmin.neg_mem_regularNormalCone
    (hasFDerivAt_penalty T u γ c K v p).hasFDerivWithinAt hpepi, ?_, ?_, ?_⟩
  · simp only [map_sub, sub_comp, smul_comp, neg_add_rev, neg_sub, add_apply, sub_apply, comp_apply,
      coe_fst', map_zero, smul_apply, sub_self, nsmul_zero, smul_eq_mul, mul_zero, neg_apply,
      coe_snd', mul_one, zero_add, add_neg_lt_iff_lt_add]
    nlinarith [le_max_right (p.2 - γ) 0]
  · rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq]
    refine ⟨hp1.trans_lt ?_, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    nlinarith
  · rw [dist_eq_norm]
    refine (norm_neg_penalty_deriv_sub_le T _ hK.le _ v).trans_lt ?_
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hKa (norm_nonneg T)]

/-- In finite dimension, if `f` is lower semicontinuous at the points near a point `u` of the
graph, then a horizontal regular normal `ζ` to the epigraph at `(u, f u)` is the limit of regular
normals pointing strictly downwards at points of the epigraph converging to `(u, f u)`. -/
private theorem exists_regularNormalCone_near_of_apply_zero_one_eq_zero [FiniteDimensional ℝ E]
    {u : E} {γ : ℝ} (hfu : f u = γ) (hlsc : ∀ᶠ y in 𝓝 u, LowerSemicontinuousAt f y)
    {ζ : StrongDual ℝ (E × ℝ)} (hζ : ζ ∈ regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} (u, γ))
    (hζ0 : ζ (0, 1) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : E × ℝ, ∃ ζ' ∈ regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} p,
      ζ' (0, 1) < 0 ∧ dist p (u, γ) < δ ∧ dist ζ' ζ < δ := by
  set v := ζ.comp (inl ℝ E ℝ)
  have hζv : ζ = v.comp (fst ℝ E ℝ) := by
    ext <;> simp [v, hζ0, Prod.mk_zero_zero]
  -- A Euclidean structure on `E` makes the penalty differentiable.
  set T : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean : E ≃L[ℝ] _).toContinuousLinearMap
  obtain ⟨m, hm0, hmT⟩ : ∃ m, 0 ≤ m ∧ ∀ y, ‖y‖ ≤ m * ‖T y‖ :=
    ⟨_, norm_nonneg _, fun y ↦ by
      simpa [T] using (toEuclidean : E ≃L[ℝ] _).symm.toContinuousLinearMap.le_opNorm (T y)⟩
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε, 0 < ε ∧ ε * (2 + 2 * (m + 1) * (‖T‖ + 1)) = δ :=
    ⟨δ / (2 + 2 * (m + 1) * (‖T‖ + 1)), by positivity, by field_simp⟩
  obtain ⟨r, hr, hnormal⟩ : ∃ r > 0, ∀ q : E × ℝ, f q.1 ≤ q.2 → dist q (u, γ) < r →
      v (q.1 - u) ≤ ε * ‖q - (u, γ)‖ := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      ((mem_regularNormalCone_iff.1 hζ).2 ε hε))
    refine ⟨r, hr, fun q hq hd ↦ ?_⟩
    have h' := h hd hq
    rw [hζv] at h'
    simpa using h'
  obtain ⟨ρ, hρ, hloc⟩ : ∃ ρ > 0, ∀ y, dist y u < ρ →
      LowerSemicontinuousAt f y ∧ ((γ - δ / 2 : ℝ) : EReal) < f y := by
    refine Metric.eventually_nhds_iff.1
      (hlsc.and (hlsc.self_of_nhds ((γ - δ / 2 : ℝ) : EReal) ?_))
    change _ < f u
    rw [hfu]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨B, hB, hBρ, hBr, hBδ⟩ : ∃ B, 0 < B ∧ B ≤ ρ ∧ B ≤ r ∧ B ≤ δ :=
    ⟨min (min ρ r) δ, lt_min (lt_min hρ hr) hδ, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨R, hR, hmR, hRv⟩ : ∃ R, 0 < R ∧ (m + 1) * R ≤ B ∧
      R * (‖v‖ * m + 1) ≤ ε * (m + 1) * B := by
    refine ⟨min (B / (m + 1)) (ε * (m + 1) * B / (‖v‖ * m + 1)),
      lt_min (by positivity) (by positivity), ?_, ?_⟩
    · rw [← le_div_iff₀' (by positivity)]
      exact min_le_left _ _
    · rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
  obtain ⟨K, hK, hKR⟩ : ∃ K, 0 < K ∧ K * R = 2 * ε * (m + 1) :=
    ⟨2 * ε * (m + 1) / R, by positivity, div_mul_cancel₀ _ hR.ne'⟩
  obtain ⟨c, hc, hcε, hcη⟩ : ∃ c, 0 < c ∧ c ≤ ε ∧ c * (δ / 2) ≤ ε ^ 2 / K := by
    refine ⟨ε ^ 2 / (K * (δ / 2) + ε), by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hK hδ]
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hK]
      nlinarith [mul_pos hK hδ, sq_nonneg ε, mul_pos (pow_pos hε 3) hδ]
  rw [hζv]
  exact exists_regularNormalCone_near_of_penalty hfu T hm0 hmT hε hεδ hnormal hloc (by linarith)
    hB hBρ hBr hBδ hR hmR hRv hK hKR hc hcε hcη

/-- A regular normal `ζ` to the epigraph at `p` pointing strictly downwards gives the point
`(p.1, p.2, -ζ (0, 1), ζ.comp (inl ℝ E ℝ))` of the set of scaled regular subgradients used by
`mem_horizonSubdiff_iff_mem_closure`. -/
private theorem mem_smul_regularSubdiff_of_mem_regularNormalCone_epigraph {p : E × ℝ}
    {ζ : StrongDual ℝ (E × ℝ)} (hζ : ζ ∈ regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} p)
    (hneg : ζ (0, 1) < 0) :
    (p.1, (p.2 : EReal), -ζ (0, 1), ζ.comp (inl ℝ E ℝ)) ∈ {q : E × EReal × ℝ × StrongDual ℝ E |
      q.2.1 = f q.1 ∧ 0 < q.2.2.1 ∧ ∃ w ∈ regularSubdiff f q.1, q.2.2.2 = q.2.2.1 • w} := by
  obtain ⟨h1, h2⟩ := eq_and_mem_regularSubdiff_of_mem_regularNormalCone hζ hneg
  exact ⟨h1.symm, neg_pos.2 hneg, _, h2, (smul_inv_smul₀ (neg_ne_zero.2 hneg.ne) _).symm⟩

/-- A horizontal regular normal `ζ` to the epigraph at `p`, at a point where `f` is lower
semicontinuous nearby, gives a limit of scaled regular subgradients, in the form used by
`mem_horizonSubdiff_iff_mem_closure`. -/
private theorem mem_closure_of_mem_regularNormalCone_of_apply_zero_one_eq_zero
    [FiniteDimensional ℝ E] {p : E × ℝ} (hfp : f p.1 ≠ ⊥)
    (hlsc : ∀ᶠ y in 𝓝 p.1, LowerSemicontinuousAt f y) {ζ : StrongDual ℝ (E × ℝ)}
    (hζ : ζ ∈ regularNormalCone {q : E × ℝ | f q.1 ≤ q.2} p) (hζ0 : ζ (0, 1) = 0) :
    (p.1, f p.1, (0 : ℝ), ζ.comp (inl ℝ E ℝ)) ∈ closure {q : E × EReal × ℝ × StrongDual ℝ E |
      q.2.1 = f q.1 ∧ 0 < q.2.2.1 ∧ ∃ w ∈ regularSubdiff f q.1, q.2.2.2 = q.2.2.1 • w} := by
  have hfpβ : f p.1 ≤ p.2 := mem_of_mem_regularNormalCone hζ
  have hfpγ : f p.1 = ((f p.1).toReal : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hfpβ) hfp).symm
  have hζγ := regularNormalCone_epigraph_subset hfpγ.le
    (EReal.coe_le_coe_iff.1 (hfpγ ▸ hfpβ)) hζ
  choose q ζ' hζ' hneg hq hζ'' using fun n : ℕ ↦
    exists_regularNormalCone_near_of_apply_zero_one_eq_zero hfpγ hlsc hζγ hζ0
      (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hqt : Tendsto q atTop (𝓝 (p.1, (f p.1).toReal)) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hq n).le) hlim)
  have hζt : Tendsto ζ' atTop (𝓝 ζ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hζ'' n).le) hlim)
  refine mem_closure_of_tendsto (b := atTop) (f := fun n ↦ ((q n).1, ((q n).2 : EReal),
    -ζ' n (0, 1), (ζ' n).comp (inl ℝ E ℝ))) ?_ (Eventually.of_forall fun n ↦ ?_)
  · rw [hfpγ]
    refine tendsto_fst_coe_snd_prodMk hqt (Tendsto.prodMk_nhds ?_
      (tendsto_apply_zero_one_and_comp_inl hζt).2)
    simpa [hζ0] using (tendsto_apply_zero_one_and_comp_inl hζt).1.neg
  · exact mem_smul_regularSubdiff_of_mem_regularNormalCone_epigraph (hζ' n) (hneg n)

/-- In finite dimension, at a point where `f x = α` and `f` is lower semicontinuous at the points
near `x`, `v` is a horizon subgradient of `f` exactly when `(v, 0)` is a limiting normal to the
epigraph of `f` at `(x, α)`. -/
theorem mem_horizonSubdiff_iff_coprod_zero_mem_limitingNormalCone [FiniteDimensional ℝ E]
    (hfx : f x = α) (hf : ∀ᶠ y in 𝓝 x, LowerSemicontinuousAt f y) :
    v ∈ horizonSubdiff f x ↔ v.coprod 0 ∈ limitingNormalCone {q : E × ℝ | f q.1 ≤ q.2} (x, α) := by
  refine ⟨coprod_zero_mem_limitingNormalCone_of_mem_horizonSubdiff hfx, fun hv ↦ ?_⟩
  obtain ⟨-, p, ζ, hpζ, hp, hζ⟩ := mem_limitingNormalCone_iff.1 hv
  have hlam : Tendsto (fun n ↦ -ζ n (0, 1)) atTop (𝓝 0) := by
    simpa using (tendsto_apply_zero_one_and_comp_inl hζ).1.neg
  have hw : Tendsto (fun n ↦ (ζ n).comp (inl ℝ E ℝ)) atTop (𝓝 v) := by
    simpa using (tendsto_apply_zero_one_and_comp_inl hζ).2
  have hp1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hp
  have hp2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 α) := (continuous_snd.tendsto _).comp hp
  have hflsc : LowerSemicontinuousAt f x := hf.self_of_nhds
  -- The values converge: from below by lower semicontinuity, from above since `p n ∈ epi f`.
  have hfp : Tendsto (fun n ↦ f (p n).1) atTop (𝓝 (f x)) := by
    rw [hfx]
    refine tendsto_order.2
      ⟨fun a ha ↦ hp1.eventually (hflsc a (show a < f x by rw [hfx]; exact ha)), fun a ha ↦ ?_⟩
    obtain ⟨b, hb, hba⟩ := EReal.lt_iff_exists_real_btwn.1 ha
    filter_upwards [hp2.eventually (eventually_lt_nhds (EReal.coe_lt_coe_iff.1 hb))] with n hn
    exact (hpζ n).1.trans_lt ((EReal.coe_lt_coe_iff.2 hn).trans hba)
  refine mem_horizonSubdiff_iff_mem_closure.2 ⟨by simp [hfx], by simp [hfx], ?_⟩
  rw [← closure_closure]
  refine mem_closure_of_tendsto (b := atTop) (f := fun n ↦ ((p n).1, f (p n).1, -ζ n (0, 1),
    (ζ n).comp (inl ℝ E ℝ))) (hp1.prodMk_nhds (hfp.prodMk_nhds (hlam.prodMk_nhds hw))) ?_
  have hbot : ∀ᶠ n in atTop, f (p n).1 ≠ ⊥ :=
    (hp1.eventually (hflsc ((α - 1 : ℝ) : EReal) (show _ < f x by
      rw [hfx]; exact EReal.coe_lt_coe_iff.2 (by linarith)))).mono fun n hn ↦ ne_bot_of_gt hn
  have hlscn : ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 (p n).1, LowerSemicontinuousAt f y :=
    hp1.eventually (eventually_eventually_nhds.2 hf)
  filter_upwards [hbot, hlscn] with n hbn hln
  rcases (apply_zero_one_nonpos_of_mem_regularNormalCone_epigraph (hpζ n).2).lt_or_eq with
    hneg | hzero
  · rw [(eq_and_mem_regularSubdiff_of_mem_regularNormalCone (hpζ n).2 hneg).1]
    exact subset_closure (mem_smul_regularSubdiff_of_mem_regularNormalCone_epigraph (hpζ n).2 hneg)
  · simpa [hzero] using
      mem_closure_of_mem_regularNormalCone_of_apply_zero_one_eq_zero hbn hln (hpζ n).2 hzero

end TauCeti
