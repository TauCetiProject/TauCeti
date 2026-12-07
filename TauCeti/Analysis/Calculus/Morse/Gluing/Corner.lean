/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Gluing.TransverseDisc
import TauCeti.Analysis.Calculus.FDeriv.Smul

/-!
# Gluing a twice-broken trajectory through two split hyperbolic boxes

A trajectory broken twice runs from a critical point `p` to a critical point `q₁`, from `q₁` to a
critical point `q₂`, and from `q₂` to a critical point `q₃`. Near the twice-broken trajectory, the
compactified space of trajectories from `p` to `q₃` is expected to have a corner: two gluing
parameters, one at each break. This file constructs the local model of that corner from the model
gluing in one split hyperbolic box, applied twice
(`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_of_hasStrictFDerivAt`).

In the first box, at `q₁`, the trace of the unstable manifold of `p` on the entrance face is a
graph `y ↦ (g y, y)` with `‖g y‖ = ε`, a single disc when `ind p = ind q₁ + 1`. The orbit entering
the box at `(g (r • w), r • w)`, for `‖w‖ = ε` and gluing parameter `0 < r`, leaves it at
`(r • g (r • w), w)` (`TauCeti.splitPassage_toLp_smul`); at `r = 0` the point `(0, w)` lies on the
unstable set of `q₁`. So the exits of the glued orbits and the unstable set of `q₁` are together
the image of

`(r, w) ↦ (r • g (r • w), w)`,

and this map is strictly differentiable at `(0, w₀)`, with derivative `(r, w) ↦ (r • g 0, w)`,
although `g` is only Lipschitz (`TauCeti.hasStrictFDerivAt_toLp_smul_smul`). Its values on the exit
face determine `(r, w)` near `r = 0`, the sign of `r` included
(`TauCeti.eq_and_eq_of_toLp_smul_smul_eq`).

Carried to the second box, at `q₂`, by a transition map `Ψ` that is strictly differentiable at the
broken exit point and sends it to a point of the stable set of `q₂` on the entrance face, these
exits form a disc through that point with the gluing parameter `r` of the first box as a
coordinate, transverse to the stable set when the trace of the unstable manifold of `q₁` is. In
Morse theory `Ψ` follows the flow of the pseudo-gradient from the exit face of the first box to the
entrance face of the second, and the transversality is the Morse–Smale condition along the
trajectory from `q₁` to `q₂`. Feeding this disc and the trace of the stable manifold of `q₃` to the
model gluing in the second box gives a chart by `[0, r₀]` times a ball, whose coordinates are the
gluing parameter of the second box, the gluing parameter `r` of the first box and the parameter of
the last disc (`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`). The exit
directions `w` from the first box range over a family parametrized near the broken exit direction
`w₀`, and the chart only sees the orbits leaving the first box in these directions. Its part
`0 ≤ r` consists of those orbits from the unstable manifold of `p` through both boxes to the stable
manifold of `q₃`, together with the orbits broken at one or both critical points: the face `r = 0`
carries the orbits broken at `q₁`, and the face of second gluing parameter `0` those broken at
`q₂`. For the trajectories leaving the first box in the given exit directions, this is the local
model of the corner of the compactified space of trajectories at a twice-broken trajectory.

Only the first disc is required to be a single disc. When `ind p > ind q₁ + 1` the trace of the
unstable manifold of `p` in the first box is a family of discs, and the exits from the first box
forget the member of the family at `r = 0`, so the reading in the second box alone does not
separate the trajectories broken at `q₁`.

## Main results

* `TauCeti.hasStrictFDerivAt_toLp_smul_smul`: the map `(r, w) ↦ (r • g (r • w), w)` giving the
  exits of the glued orbits is strictly differentiable at the broken exit point.
* `TauCeti.eq_and_eq_of_toLp_smul_smul_eq`: a glued exit determines its gluing parameter and its
  exit direction.
* `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`: the glued exits, carried
  to a second box, glue to its exit disc; the orbits through both boxes near a twice-broken orbit
  that leave the first box in a parametrized family of exit directions form, with the broken ones,
  a chart by `[0, r₀]` times a ball, with coordinates the gluing parameter of the second box, the
  gluing parameter `r` of the first box and the parameter of the last disc.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories, using a pseudo-gradient that is linear near the
  critical points).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A (the compactified trajectory spaces are manifolds with
  corners).
-/

public section

open Asymptotics Filter Metric Set Topology
open scoped NNReal

namespace TauCeti

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ] {ε : ℝ} {g : Eᵤ → Eₛ}

/-! ### The exits of the orbits glued through one box -/

/-- **The glued exit map is strictly differentiable at the broken exit point.** For a map `g`
Lipschitz near `0`, the map `(r, w) ↦ (r • g (r • w), w)` is strictly differentiable at every
point `(0, w₀)`, with derivative `(r, w) ↦ (r • g 0, w)`. For `‖w‖ = ε` and `0 < r` its value is
the exit point of the orbit of the split hyperbolic flow entering the box at `(g (r • w), r • w)`
(`TauCeti.splitPassage_toLp_smul`); at `r = 0` it is the point `(0, w)` of the unstable set. When
`g 0 ≠ 0` this derivative is injective. -/
theorem hasStrictFDerivAt_toLp_smul_smul {K : ℝ≥0} {s : Set Eᵤ} (hg : LipschitzOnWith K g s)
    (hs : s ∈ 𝓝 0) (w₀ : Eᵤ) :
    HasStrictFDerivAt (fun q : ℝ × Eᵤ ↦ WithLp.toLp 2 (q.1 • g (q.1 • q.2), q.2))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ Eₛ Eᵤ).symm.toContinuousLinearMap ∘L
        (((ContinuousLinearMap.fst ℝ ℝ Eᵤ).smulRight (g 0)).prod
          (ContinuousLinearMap.snd ℝ ℝ Eᵤ))) (0, w₀) := by
  set x : ℝ × Eᵤ := (0, w₀)
  -- The argument `r • w` of `g` is a smooth function of `(r, w)`, vanishing at `x`.
  have hm := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := x)).smul
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := x))
  have hmx : Tendsto (fun q : ℝ × Eᵤ ↦ q.1 • q.2) (𝓝 x) (𝓝 0) :=
    (continuous_fst.smul continuous_snd).tendsto' x 0 (by simp [x])
  -- So `g (r • w) - g 0` satisfies the difference estimate of a strictly differentiable map.
  have hf : (fun p : (ℝ × Eᵤ) × (ℝ × Eᵤ) ↦
      (g (p.1.1 • p.1.2) - g 0) - (g (p.2.1 • p.2.2) - g 0)) =O[𝓝 (x, x)] fun p ↦ p.1 - p.2 := by
    refine (IsBigO.of_bound K ?_).trans hm.isBigO_sub
    have hs' : ∀ᶠ p : (ℝ × Eᵤ) × (ℝ × Eᵤ) in 𝓝 (x, x),
        p.1.1 • p.1.2 ∈ s ∧ p.2.1 • p.2.2 ∈ s := by
      rw [nhds_prod_eq]
      exact (hmx.comp tendsto_fst).eventually hs |>.and ((hmx.comp tendsto_snd).eventually hs)
    filter_upwards [hs'] with p hp
    rw [sub_sub_sub_cancel_right]
    exact hg.norm_sub_le hp.1 hp.2
  have h₂ := hasStrictFDerivAt_smul_of_isBigO_sub (𝕜 := ℝ) (c := fun q : ℝ × Eᵤ ↦ q.1)
    (f := fun q ↦ g (q.1 • q.2) - g 0) (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := x)).isBigO_sub hf rfl
    (by simp [x])
  -- Split `r • g (r • w)` as `r • g 0 + r • (g (r • w) - g 0)`.
  have h₁ := ((ContinuousLinearMap.fst ℝ ℝ Eᵤ).smulRight (g 0)).hasStrictFDerivAt (x := x)
  have hA := (h₁.add h₂).prodMk (ContinuousLinearMap.snd ℝ ℝ Eᵤ).hasStrictFDerivAt
  have hE := (WithLp.prodContinuousLinearEquiv 2 ℝ Eₛ Eᵤ).symm.hasStrictFDerivAt.comp x hA
  rw [add_zero] at hE
  convert hE using 1
  ext q
  simp [smul_sub]

/-- **A glued exit determines its gluing parameter and its direction.** Let `g` take values of
norm `ε` on a set `s`, within `ε` of `g 0`. If `(r • g (r • w), w) = (r' • g (r' • w'), w')` with
`r • w` and `r' • w'` in `s`, then `r = r'` and `w = w'`. The norm of `r • g (r • w)` gives `|r|`,
and its sign is read off from `g (r • w)`, which stays within `ε` of `g 0`. -/
theorem eq_and_eq_of_toLp_smul_smul_eq {s : Set Eᵤ} (hgε : ∀ y ∈ s, ‖g y‖ = ε)
    (hg₀ : ∀ y ∈ s, ‖g y - g 0‖ < ε) {r r' : ℝ} {w w' : Eᵤ} (hr : r • w ∈ s) (hr' : r' • w' ∈ s)
    (h : WithLp.toLp 2 (r • g (r • w), w) = WithLp.toLp 2 (r' • g (r' • w'), w')) :
    r = r' ∧ w = w' := by
  have h' := congrArg WithLp.ofLp h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hx, rfl⟩ := h'
  refine ⟨?_, rfl⟩
  have hε : 0 < ε := (norm_nonneg _).trans_lt (hg₀ _ hr)
  -- The norms give `|r| = |r'|`.
  have habs : |r| = |r'| := by
    have := congrArg norm hx
    rw [norm_smul, norm_smul, hgε _ hr, hgε _ hr', Real.norm_eq_abs, Real.norm_eq_abs] at this
    exact mul_right_cancel₀ hε.ne' this
  rcases abs_eq_abs.1 habs with h | h
  · exact h
  -- If `r' = -r ≠ 0`, then `g (r • w) = -g (r' • w)`, which are both within `ε` of `g 0`.
  obtain rfl : r' = -r := by linarith
  by_contra hne
  have hr0 : r ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hneg : g (r • w) = -g (-r • w) :=
    smul_right_injective Eₛ hr0
      (show r • g (r • w) = r • -g (-r • w) by rw [hx, smul_neg, neg_smul r (g (-r • w))])
  have h2 : ‖g (r • w) - g (-r • w)‖ < ε + ε := by
    calc ‖g (r • w) - g (-r • w)‖ ≤ ‖g (r • w) - g 0‖ + ‖g (-r • w) - g 0‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans_eq (by rw [norm_sub_rev (g 0)])
      _ < ε + ε := add_lt_add (hg₀ _ hr) (hg₀ _ hr')
  rw [hneg, show -g (-r • w) - g (-r • w) = (-2 : ℝ) • g (-r • w) by module, norm_smul,
    hgε _ hr'] at h2
  norm_num at h2
  linarith

/-! ### The glued exits carried to a second box -/

section Corner

variable {W Fₛ Fᵤ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Fₛ] [NormedSpace ℝ Fₛ] [NormedAddCommGroup Fᵤ] [NormedSpace ℝ Fᵤ]
  {K : ℝ≥0} {s : Set Eᵤ} {σ : W → Eᵤ} {σ' : W →L[ℝ] Eᵤ}
  {Ψ : WithLp 2 (Eₛ × Eᵤ) → WithLp 2 (Fₛ × Fᵤ)} {Ψ' : WithLp 2 (Eₛ × Eᵤ) →L[ℝ] WithLp 2 (Fₛ × Fᵤ)}

/-- The derivative at `0` of `(r, h) ↦ Ψ (r • g (r • σ h), σ h)`. -/
private noncomputable def gluedExitDeriv (g₀ : Eₛ) (σ' : W →L[ℝ] Eᵤ)
    (Ψ' : WithLp 2 (Eₛ × Eᵤ) →L[ℝ] WithLp 2 (Fₛ × Fᵤ)) : ℝ × W →L[ℝ] WithLp 2 (Fₛ × Fᵤ) :=
  Ψ' ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ Eₛ Eᵤ).symm.toContinuousLinearMap ∘L
    (((ContinuousLinearMap.fst ℝ ℝ Eᵤ).smulRight g₀).prod (ContinuousLinearMap.snd ℝ ℝ Eᵤ)) ∘L
    ((ContinuousLinearMap.fst ℝ ℝ W).prod (σ' ∘L ContinuousLinearMap.snd ℝ ℝ W))

/-- The glued exits carried by `Ψ` are strictly differentiable at `0`. -/
private theorem hasStrictFDerivAt_gluedExit (hg : LipschitzOnWith K g s) (hs : s ∈ 𝓝 0)
    (hσ : HasStrictFDerivAt σ σ' 0) (hΨ : HasStrictFDerivAt Ψ Ψ' (WithLp.toLp 2 (0, σ 0))) :
    HasStrictFDerivAt (fun z : ℝ × W ↦ Ψ (WithLp.toLp 2 (z.1 • g (z.1 • σ z.2), σ z.2)))
      (gluedExitDeriv (g 0) σ' Ψ') 0 := by
  have hin : HasStrictFDerivAt (fun z : ℝ × W ↦ (z.1, σ z.2))
      ((ContinuousLinearMap.fst ℝ ℝ W).prod (σ' ∘L ContinuousLinearMap.snd ℝ ℝ W)) 0 :=
    hasStrictFDerivAt_fst.prodMk (hσ.comp (0 : ℝ × W) hasStrictFDerivAt_snd)
  have hE := (hasStrictFDerivAt_toLp_smul_smul hg hs (σ 0)).comp (0 : ℝ × W) hin
  have hΨ'' : HasStrictFDerivAt Ψ Ψ'
      ((fun q : ℝ × Eᵤ ↦ WithLp.toLp 2 (q.1 • g (q.1 • q.2), q.2))
        ((fun z : ℝ × W ↦ (z.1, σ z.2)) 0)) := by
    simpa using hΨ
  exact hΨ''.comp (0 : ℝ × W) hE

/-- The glued exits carried by `Ψ` are transverse to the stable set, with the gluing parameter as
a coordinate, when `Ψ` carries the unstable set of the first box transversally to it. -/
private theorem isInvertible_fst_prod_gluedExitDeriv (g₀ : Eₛ)
    (hΨ' : (WithLp.sndL 2 ℝ Fₛ Fᵤ ∘L Ψ' ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ Eₛ Eᵤ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr ℝ Eₛ Eᵤ ∘L σ').IsInvertible) :
    ((ContinuousLinearMap.fst ℝ ℝ W).prod
      (WithLp.sndL 2 ℝ Fₛ Fᵤ ∘L gluedExitDeriv g₀ σ' Ψ')).IsInvertible := by
  obtain ⟨L, hL⟩ := hΨ'
  -- In the coordinates `(r, h)` the derivative is `(r, h) ↦ (r, L h + r • a)`, a shear of `L`.
  refine ⟨(ContinuousLinearEquiv.refl ℝ ℝ).skewProd L
    ((ContinuousLinearMap.id ℝ ℝ).smulRight
      ((Ψ' (WithLp.toLp 2 (g₀, 0))).snd)), ContinuousLinearMap.ext fun z ↦ Prod.ext ?_ ?_⟩
  · simp
  · have hz : WithLp.toLp 2 (z.1 • g₀, σ' z.2) =
        z.1 • WithLp.toLp 2 (g₀, (0 : Eᵤ)) + WithLp.toLp 2 ((0 : Eₛ), σ' z.2) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp
    have hLz := congrArg (fun f : W →L[ℝ] Fᵤ ↦ f z.2) hL
    simp only [ContinuousLinearEquiv.coe_coe] at hLz
    simp [gluedExitDeriv, ContinuousLinearEquiv.skewProd_apply, hLz, hz, add_comm]

omit [NormedSpace ℝ W] in
/-- Near `0`, the entry point in the second box of the orbit through a glued exit carried by `Ψ`
determines the gluing parameter of the first box, when on the exit face of the first box the
entry point of the orbit through `Ψ a` determines `a`. -/
private theorem exists_mem_nhds_fst_eq_of_splitEntryTime_eq {δ : ℝ}
    (hg : LipschitzOnWith K g s) (hs : s ∈ 𝓝 0) (hgε : ∀ y ∈ s, ‖g y‖ = ε) (hε : 0 < ε)
    (hσ : ContinuousAt σ 0) (hσε : ∀ᶠ h in 𝓝 0, ‖σ h‖ = ε)
    {A : Set (WithLp 2 (Eₛ × Eᵤ))} (hA : A ∈ 𝓝 (WithLp.toLp 2 (0, σ 0)))
    (hΨA : ∀ a ∈ A, ∀ a' ∈ A, ‖a.snd‖ = ε → ‖a'.snd‖ = ε →
      splitQuadraticFlow (splitEntryTime δ (Ψ a)) (Ψ a) =
        splitQuadraticFlow (splitEntryTime δ (Ψ a')) (Ψ a') → a = a') :
    ∃ U₀ ∈ 𝓝 (0 : ℝ × W), ∀ z ∈ U₀, ∀ z' ∈ U₀,
      splitQuadraticFlow (splitEntryTime δ (Ψ (WithLp.toLp 2 (z.1 • g (z.1 • σ z.2), σ z.2))))
          (Ψ (WithLp.toLp 2 (z.1 • g (z.1 • σ z.2), σ z.2))) =
        splitQuadraticFlow
          (splitEntryTime δ (Ψ (WithLp.toLp 2 (z'.1 • g (z'.1 • σ z'.2), σ z'.2))))
          (Ψ (WithLp.toLp 2 (z'.1 • g (z'.1 • σ z'.2), σ z'.2))) → z.1 = z'.1 := by
  -- Near `0`, `g` stays within `ε` of `g 0`.
  have hg₀ : {y | ‖g y - g 0‖ < ε} ∈ 𝓝 (0 : Eᵤ) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 (hg.continuousOn.continuousAt hs)).eventually
      (Iio_mem_nhds hε)
  have h₂ : Tendsto (fun z : ℝ × W ↦ z.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
  have hσ' : ContinuousAt (fun z : ℝ × W ↦ σ z.2) 0 := hσ.comp_of_eq continuousAt_snd rfl
  have hm : Tendsto (fun z : ℝ × W ↦ z.1 • σ z.2) (𝓝 0) (𝓝 0) := by
    convert (continuousAt_fst.smul hσ').tendsto using 2
    simp
  have hgm : ContinuousAt (fun z : ℝ × W ↦ g (z.1 • σ z.2)) 0 :=
    ContinuousAt.comp_of_eq (hg.continuousOn.continuousAt hs) (continuousAt_fst.smul hσ')
      (by simp)
  have hE : Tendsto (fun z : ℝ × W ↦ WithLp.toLp 2 (z.1 • g (z.1 • σ z.2), σ z.2)) (𝓝 0)
      (𝓝 (WithLp.toLp 2 (0, σ 0))) := by
    convert ((WithLp.prod_continuous_toLp 2 Eₛ Eᵤ).continuousAt.comp
      ((continuousAt_fst.smul hgm).prodMk hσ')).tendsto using 2 <;> simp
  refine ⟨{z | z.1 • σ z.2 ∈ s ∩ {y | ‖g y - g 0‖ < ε} ∧ ‖σ z.2‖ = ε ∧
    WithLp.toLp 2 (z.1 • g (z.1 • σ z.2), σ z.2) ∈ A},
    (hm.eventually (inter_mem hs hg₀)).and ((h₂.eventually hσε).and (hE.eventually hA)), ?_⟩
  rintro z ⟨hzs, hzε, hzA⟩ z' ⟨hzs', hzε', hzA'⟩ h
  have heq := hΨA _ hzA _ hzA' hzε hzε' h
  exact (eq_and_eq_of_toLp_smul_smul_eq (s := s ∩ {y | ‖g y - g 0‖ < ε})
    (fun y hy ↦ hgε y hy.1) (fun y hy ↦ hy.2) hzs hzs' heq).1

/-- **Gluing a twice-broken orbit through two split boxes.** In a first split box of radius `ε`,
let `y ↦ (g y, y)` be the entrance trace of a disc, with `g` Lipschitz near `0` and `‖g y‖ = ε`, and
let `σ` parametrize, near `w₀ = σ 0`, exit directions on the exit face `‖w‖ = ε`, strictly
differentiably at `0`. The glued orbits leave the first box at the points
`(r • g (r • σ h), σ h)`, `0 < r` (`TauCeti.splitPassage_toLp_smul`), and the points with `r = 0`
lie on the unstable set. Let `Ψ` carry these exits to a second split box of radius `δ`, strictly
differentiably at the broken exit point `(0, w₀)`, which it sends to the point `(x₀, 0)` of the
stable set on the entrance face, transversally: the expanding component of `Ψ` restricted to the
unstable directions `(0, σ' h)` is invertible. Suppose that on the exit face of the first box, near
`(0, w₀)`, the entry point into the second box of the orbit through `Ψ a` determines `a`. Let `χ`
with parameter `d` be the exit disc of the second box, as in
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_of_hasStrictFDerivAt`.

Then the conclusion of that theorem holds for the disc `(r, h) ↦ Ψ (r • g (r • σ h), σ h)` with
the gluing parameter `r` of the first box as its parameter. With `S` the closed ball of radius `ρ`
in `ℝ × Q`, the closure of the union over `(r, t) ∈ S` of the pairs of orbits through the second
box, from the entrance trace `g₂ (r, ·)` to the exit trace `k (t, ·)`, is homeomorphic to
`[0, r₀] × S`, with the broken pairs at second gluing parameter `0`. The broken entry point
`(g₂ (r, 0), 0)`, and the entry point of every glued pair of the member `(r, t)`, is the entry point
into the second box of the orbit through `Ψ (r • g (r • σ h), σ h)` for some `h` with
`(r, h) ∈ U`. For `0 < r` and `‖σ h‖ = ε` the point `(r • g (r • σ h), σ h)` is the exit point of an
orbit glued through the first box with gluing parameter `r`, and for `r = 0` it is a point of the
unstable set of the first box. Conversely, the orbits through the second box near the twice-broken
one, from these points to the exit disc, are pairs of the member `(r, d z)`.

So, for the trajectories whose exit from the first box is a point `(r • g (r • σ h), σ h)`, the
part `0 ≤ r` of the chart is the local model of the corner of a compactified space of trajectories
at a twice-broken trajectory: the two gluing parameters `r` and the second-box coordinate, both
nonnegative, times the parameter `t` of the last disc. Trajectories leaving the first box in exit
directions outside the image of `σ` are not covered. Its face `r = 0` consists of the orbits
broken at the first critical point, and its face of second gluing parameter `0` of the orbits broken
at the second. The part `r < 0` carries the reflected points `(r • g (r • σ h), σ h)`, which are not
glued through the first box. -/
theorem exists_homeomorph_closure_biUnion_splitGluingPairs_corner
    {G Q : Type*} [CompleteSpace W] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [ProperSpace Q]
    (hg : LipschitzOnWith K g s) (hs : s ∈ 𝓝 0) (hgε : ∀ y ∈ s, ‖g y‖ = ε) (hε : 0 < ε)
    (hσ : HasStrictFDerivAt σ σ' 0) (hσε : ∀ᶠ h in 𝓝 0, ‖σ h‖ = ε)
    (hΨ : HasStrictFDerivAt Ψ Ψ' (WithLp.toLp 2 (0, σ 0)))
    (hΨ' : (WithLp.sndL 2 ℝ Fₛ Fᵤ ∘L Ψ' ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ Eₛ Eᵤ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr ℝ Eₛ Eᵤ ∘L σ').IsInvertible)
    {δ : ℝ} {x₀ : Fₛ} (hΨ₀ : Ψ (WithLp.toLp 2 (0, σ 0)) = WithLp.toLp 2 (x₀, 0))
    (hx₀ : ‖x₀‖ = δ)
    {A : Set (WithLp 2 (Eₛ × Eᵤ))} (hA : A ∈ 𝓝 (WithLp.toLp 2 (0, σ 0)))
    (hΨA : ∀ a ∈ A, ∀ a' ∈ A, ‖a.snd‖ = ε → ‖a'.snd‖ = ε →
      splitQuadraticFlow (splitEntryTime δ (Ψ a)) (Ψ a) =
        splitQuadraticFlow (splitEntryTime δ (Ψ a')) (Ψ a') → a = a')
    {χ : G → WithLp 2 (Fₛ × Fᵤ)} {χ' : G →L[ℝ] WithLp 2 (Fₛ × Fᵤ)} {V : Set G}
    {d : G → Q} {d' : G →L[ℝ] Q} {y₀ : Fᵤ}
    (hχ : HasStrictFDerivAt χ χ' 0) (hd : HasStrictFDerivAt d d' 0)
    (hχ' : (d'.prod (WithLp.fstL 2 ℝ Fₛ Fᵤ ∘L χ')).IsInvertible)
    (hχ₀ : χ 0 = WithLp.toLp 2 (0, y₀)) (hd₀ : d 0 = 0) (hy₀ : ‖y₀‖ = δ)
    (hδ : 0 < δ) {U : Set (ℝ × W)} (hU : U ∈ 𝓝 0) (hV : V ∈ 𝓝 0)
    (hχV : ∀ z ∈ V, ∀ z' ∈ V, splitQuadraticFlow (splitExitTime δ (χ z)) (χ z) =
      splitQuadraticFlow (splitExitTime δ (χ z')) (χ z') → d z = d z') :
    ∃ (r₀ ρ : ℝ) (hr₀ : 0 < r₀) (_ : 0 < ρ) (g₂ : ℝ × Fᵤ → Fₛ) (k : Q × Fₛ → Fᵤ),
      g₂ 0 = x₀ ∧ k 0 = y₀ ∧
      (∃ e : (Icc 0 r₀ ×ˢ closedBall (0 : ℝ × Q) ρ : Set (ℝ × (ℝ × Q))) ≃ₜ
          closure (⋃ p ∈ closedBall (0 : ℝ × Q) ρ,
            splitGluingPairs δ r₀ (fun y ↦ g₂ (p.1, y)) (fun x ↦ k (p.2, x))),
        (∀ w, (e.symm w : ℝ × (ℝ × Q)).1 = ‖w.val.1.snd‖ / δ) ∧
        (∀ q : (Icc 0 r₀ ×ˢ closedBall (0 : ℝ × Q) ρ : Set (ℝ × (ℝ × Q))),
          0 < (q : ℝ × (ℝ × Q)).1 → (e q).val ∈ splitGluingPairs δ r₀
            (fun y ↦ g₂ ((q : ℝ × (ℝ × Q)).2.1, y)) (fun x ↦ k ((q : ℝ × (ℝ × Q)).2.2, x))) ∧
        ∀ p (hp : p ∈ closedBall (0 : ℝ × Q) ρ), (e ⟨(0, p), left_mem_Icc.2 hr₀.le, hp⟩).val =
          (WithLp.toLp 2 (g₂ (p.1, 0), 0), WithLp.toLp 2 (0, k (p.2, 0)))) ∧
      closure (⋃ p ∈ closedBall (0 : ℝ × Q) ρ,
          splitGluingPairs δ r₀ (fun y ↦ g₂ (p.1, y)) (fun x ↦ k (p.2, x))) =
        (⋃ p ∈ closedBall (0 : ℝ × Q) ρ,
          splitGluingPairs δ r₀ (fun y ↦ g₂ (p.1, y)) (fun x ↦ k (p.2, x))) ∪
        (fun p ↦ (WithLp.toLp 2 (g₂ (p.1, 0), 0), WithLp.toLp 2 (0, k (p.2, 0)))) ''
          closedBall (0 : ℝ × Q) ρ ∧
      (∀ p ∈ closedBall (0 : ℝ × Q) ρ,
        (∃ h, (p.1, h) ∈ U ∧
          splitQuadraticFlow
              (splitEntryTime δ (Ψ (WithLp.toLp 2 (p.1 • g (p.1 • σ h), σ h))))
              (Ψ (WithLp.toLp 2 (p.1 • g (p.1 • σ h), σ h))) =
            WithLp.toLp 2 (g₂ (p.1, 0), 0)) ∧
        ∃ z ∈ V, d z = p.2 ∧
          splitQuadraticFlow (splitExitTime δ (χ z)) (χ z) = WithLp.toLp 2 (0, k (p.2, 0))) ∧
      (∀ p ∈ closedBall (0 : ℝ × Q) ρ,
        ∀ w ∈ splitGluingPairs δ r₀ (fun y ↦ g₂ (p.1, y)) (fun x ↦ k (p.2, x)),
        (∃ h, (p.1, h) ∈ U ∧
          splitQuadraticFlow
              (splitEntryTime δ (Ψ (WithLp.toLp 2 (p.1 • g (p.1 • σ h), σ h))))
              (Ψ (WithLp.toLp 2 (p.1 • g (p.1 • σ h), σ h))) = w.1) ∧
        ∃ z ∈ V, d z = p.2 ∧ splitQuadraticFlow (splitExitTime δ (χ z)) (χ z) = w.2) ∧
      ∀ᶠ q : (ℝ × W) × G in 𝓝 (0, 0), (q.1.1, d q.2) ∈ closedBall (0 : ℝ × Q) ρ ∧
        ((splitQuadraticFlow
            (splitEntryTime δ (Ψ (WithLp.toLp 2 (q.1.1 • g (q.1.1 • σ q.1.2), σ q.1.2))))
            (Ψ (WithLp.toLp 2 (q.1.1 • g (q.1.1 • σ q.1.2), σ q.1.2)))).snd ≠ 0 →
          splitPassage δ (splitQuadraticFlow
              (splitEntryTime δ (Ψ (WithLp.toLp 2 (q.1.1 • g (q.1.1 • σ q.1.2), σ q.1.2))))
              (Ψ (WithLp.toLp 2 (q.1.1 • g (q.1.1 • σ q.1.2), σ q.1.2)))) =
            splitQuadraticFlow (splitExitTime δ (χ q.2)) (χ q.2) →
          (splitQuadraticFlow
              (splitEntryTime δ (Ψ (WithLp.toLp 2 (q.1.1 • g (q.1.1 • σ q.1.2), σ q.1.2))))
              (Ψ (WithLp.toLp 2 (q.1.1 • g (q.1.1 • σ q.1.2), σ q.1.2))),
            splitQuadraticFlow (splitExitTime δ (χ q.2)) (χ q.2)) ∈
            splitGluingPairs δ r₀ (fun y ↦ g₂ (q.1.1, y)) (fun x ↦ k (d q.2, x))) := by
  obtain ⟨U₀, hU₀, hinj⟩ := exists_mem_nhds_fst_eq_of_splitEntryTime_eq hg hs hgε hε
    hσ.continuousAt hσε hA hΨA
  have hψ₀ : Ψ (WithLp.toLp 2 ((0 : ℝ × W).1 • g ((0 : ℝ × W).1 • σ (0 : ℝ × W).2),
      σ (0 : ℝ × W).2)) = WithLp.toLp 2 (x₀, 0) := by
    simpa using hΨ₀
  obtain ⟨r₀, ρ, hr₀, hρ, g₂, k, hg₂, hk, he, hcl, hbroken, hpairs, hev⟩ :=
    exists_homeomorph_closure_biUnion_splitGluingPairs_of_hasStrictFDerivAt
      (hasStrictFDerivAt_gluedExit hg hs hσ hΨ) hasStrictFDerivAt_fst
      (isInvertible_fst_prod_gluedExitDeriv (g 0) hΨ') hψ₀ rfl hx₀ hχ hd hχ' hχ₀ hd₀ hy₀ hδ
      (inter_mem hU hU₀) hV (fun z hz z' hz' h ↦ hinj z hz.2 z' hz'.2 h) hχV
  -- The parameter `z` with `z.1 = r` of the first family is the pair `(r, h)`.
  refine ⟨r₀, ρ, hr₀, hρ, g₂, k, hg₂, hk, he, hcl, fun p hp ↦ ?_, fun p hp w hw ↦ ?_, hev⟩
  · obtain ⟨⟨⟨r, h⟩, hz, hr, hzψ⟩, hχp⟩ := hbroken p hp
    obtain rfl : r = p.1 := hr
    exact ⟨⟨h, hz.1, hzψ⟩, hχp⟩
  · obtain ⟨⟨⟨r, h⟩, hz, hr, hzψ⟩, hχp⟩ := hpairs p hp w hw
    obtain rfl : r = p.1 := hr
    exact ⟨⟨h, hz.1, hzψ⟩, hχp⟩

end Corner

end TauCeti
