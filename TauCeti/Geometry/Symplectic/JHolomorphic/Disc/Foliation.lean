/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# A tube foliated by pseudoholomorphic normal discs

Near an embedded pseudoholomorphic curve `C` in an almost complex four-manifold, Taubes reads the
Seiberg–Witten fields in normal coordinates given by a map `Φ(z, w)` from a disc bundle over `C`
whose restriction to each normal disc `w ↦ Φ(z, w)` is a `J`-holomorphic disc through `z`. This
file shows that the rotation-equivariant families of `J`-holomorphic discs of
`TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling` assemble into such a map on a tube of
uniform size, and that this map is an embedding of the tube.

The setting is a chart: a real normed space `F` with a complex structure, a real-linear map
`ι : E →L[ℝ] F` parametrizing a piece of the curve, and a direction `ξ₀ ∈ F` transverse to it, in
the sense that the linear model `L (p, w) = ι p + w ξ₀` is `K`-antilipschitz on `E × ℂ`. Let `J p`
be the structure read in coordinates centred at the point `ι p`, of class `C²` jointly in `p` and
the point, and standard at the centre. The discs `u_{p, ξ}` through the centre with first jet `ξ`
depend Lipschitz continuously on `p`, uniformly over a common disc of radius `ε`
(`TauCeti.exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_mul_add`), and
are within any prescribed `κ` of the complex lines `w ↦ w ξ` in `C¹`. Consider the tube map

`Φ (p, w) = ι p + u_{p, ξ₀}(w)`.

It differs from the linear model `L` by `g (p, w) = u_{p, ξ₀}(w) - w ξ₀`, and on the tube
`‖p - p₀‖ ≤ δ`, `|w| < ε` this difference is Lipschitz with a small constant:

* in the normal variable, `‖Dg‖ ≤ κ` by the closeness of each disc to its complex line;
* in the base point, the discs `u_{p, ξ₀}` and `u_{p', ξ₀}` agree at `0` and their derivatives
  differ by at most `C ‖p - p'‖`, so their values at `w` differ by at most `C ‖p - p'‖ |w|`, which
  is small once the tube radius `ε` is small compared with `1 / C`.

Choosing `κ = 1 / (4 K)` and `C ε ≤ 1 / (4 K)` makes `g` a `1 / (2 K)`-Lipschitz perturbation of the
`K`-antilipschitz map `L`, so `Φ` is `2 K`-antilipschitz on the tube, and Lipschitz
(`TauCeti.exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_antilipschitzWith_add`).
In particular distinct normal discs of the family are disjoint on the tube and each meets the piece
`ι (closedBall p₀ δ)` of the curve only at its centre.

When the structures are of class `C^(n+2)` with `n ≥ 1`, the space `E` of base points is finite
dimensional and `‖ξ₀‖ < 1`, the discs `u_{p, ξ}(w)` are jointly `C^n` in `(p, ξ, w)`
(`TauCeti.exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_mul_add`), so
the tube map `Φ` is `C^n` on the open tube `‖p - p₀‖ < δ`, `|w| < ε`.

For the structure `J` of the chart itself, written in coordinates centred at `ι p` by translation,
`J p x = J (ι p + x)`, the slices `w ↦ Φ (p, w)` are `J`-holomorphic discs through `ι p` with
first jet `ξ₀`, and the restriction of `Φ` to the tube is a topological embedding. When the real
dimensions of `E × ℂ` and `F` agree, as for a curve in a four-manifold with `E = ℂ` and `F = ℂ²`,
invariance of domain shows that `Φ` maps the open tube onto an open subset of `F`: the normal discs
fill a neighbourhood of the piece `ι (ball p₀ δ)` of the curve
(`TauCeti.exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_isOpen_image`).

## Main results

* `TauCeti.exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_antilipschitzWith_add`:
  for a family of structures `J p` centred at the points `ι p`, the tube map
  `(p, w) ↦ ι p + u_{p, ξ₀}(w)` built from rotation-equivariant families of `J p`-holomorphic
  discs is antilipschitz and Lipschitz on a tube of uniform size, and `C^n` on the open tube when
  the structures are `C^(n+2)`, `n ≥ 1`, the base is finite dimensional and `‖ξ₀‖ < 1`.
* `TauCeti.exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_isOpen_image`: for a
  structure `J` on `F`, standard along the image of `ι`, the tube is foliated by `J`-holomorphic
  discs through the points `ι p`, the tube map is a topological embedding, and its image is open
  when `E × ℂ` and `F` have the same real dimension; for a `C^(n+2)` structure, `n ≥ 1`, a
  finite-dimensional `E` and `‖ξ₀‖ < 1` the tube map is `C^n` on the open tube.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

open Complex Metric Set Function
open scoped NNReal Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `u` and `v` be `C¹` on the ball of radius `ε` with `u 0 = v 0 = 0`, let `Du` be within `κ`
of the derivative of `w ↦ w ξ` there and `Du - Dv` be at most `c` there. Then on that ball the
differences `u w - w ξ` and `v w' - w' ξ` differ by at most `κ |w - w'| + c |w'|`. -/
private theorem norm_sub_smul_sub_sub_sub_smul_le {u v : ℂ → F} {ξ : F} {ε κ c : ℝ}
    (hu : ContDiffOn ℝ 1 u (ball 0 ε)) (hv : ContDiffOn ℝ 1 v (ball 0 ε)) (hu0 : u 0 = 0)
    (hv0 : v 0 = 0)
    (hκ : ∀ z ∈ ball (0 : ℂ) ε, ‖fderiv ℝ u z - (ContinuousLinearMap.id ℝ ℂ).smulRight ξ‖ ≤ κ)
    (hc : ∀ z ∈ ball (0 : ℂ) ε, ‖fderiv ℝ u z - fderiv ℝ v z‖ ≤ c) {w w' : ℂ}
    (hw : w ∈ ball (0 : ℂ) ε) (hw' : w' ∈ ball (0 : ℂ) ε) :
    ‖(u w - w • ξ) - (v w' - w' • ξ)‖ ≤ κ * ‖w - w'‖ + c * ‖w'‖ := by
  have hdu : ∀ z ∈ ball (0 : ℂ) ε, DifferentiableAt ℝ u z := fun z hz ↦
    (hu.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hdv : ∀ z ∈ ball (0 : ℂ) ε, DifferentiableAt ℝ v z := fun z hz ↦
    (hv.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  -- `u` is within `κ` of the complex line `w ↦ w ξ` in `C¹`.
  have h₁ : ‖u w - u w' - (w - w') • ξ‖ ≤ κ * ‖w - w'‖ := by
    simpa using Convex.norm_image_sub_le_of_norm_fderiv_le' hdu hκ (convex_ball _ _) hw' hw
  -- `u - v` vanishes at `0` and has derivative at most `c`.
  have h₂ : ‖u w' - v w'‖ ≤ c * ‖w'‖ := by
    have hd : ∀ z ∈ ball (0 : ℂ) ε, DifferentiableAt ℝ (u - v) z := fun z hz ↦
      (hdu z hz).sub (hdv z hz)
    have hb : ∀ z ∈ ball (0 : ℂ) ε, ‖fderiv ℝ (u - v) z‖ ≤ c := fun z hz ↦ by
      rw [fderiv_sub (hdu z hz) (hdv z hz)]
      exact hc z hz
    simpa [hu0, hv0] using Convex.norm_image_sub_le_of_norm_fderiv_le hd hb (convex_ball _ _)
      (mem_ball_self (pos_of_mem_ball hw)) hw'
  calc ‖(u w - w • ξ) - (v w' - w' • ξ)‖ = ‖(u w - u w' - (w - w') • ξ) + (u w' - v w')‖ := by
        rw [sub_smul]
        congr 1
        abel
    _ ≤ κ * ‖w - w'‖ + c * ‖w'‖ := (norm_add_le _ _).trans (add_le_add h₁ h₂)

omit [NormedSpace ℝ E] in
/-- On the tube `‖p - p₀‖ ≤ δ`, `|w| < ε`, let the discs `u p` be `C¹` with `u p 0 = 0`, with
derivatives within `κ ≤ M` of the derivative of `w ↦ w ξ` and differing by at most `C ‖p - p'‖`
between base points, where `C ε ≤ M`. Then `(p, w) ↦ u p w - w ξ` is `2 M`-Lipschitz on the tube. -/
private theorem lipschitzWith_domRestrict_sub_smul {u : E → ℂ → F} {ξ : F} {p₀ : E} {δ ε κ C : ℝ}
    {M : ℝ≥0} (hu : ∀ p ∈ closedBall p₀ δ, ContDiffOn ℝ 1 (u p) (ball 0 ε) ∧ u p 0 = 0)
    (hκ : ∀ p ∈ closedBall p₀ δ, ∀ z ∈ ball (0 : ℂ) ε,
      ‖fderiv ℝ (u p) z - (ContinuousLinearMap.id ℝ ℂ).smulRight ξ‖ ≤ κ)
    (hC : ∀ p ∈ closedBall p₀ δ, ∀ p' ∈ closedBall p₀ δ, ∀ z ∈ ball (0 : ℂ) ε,
      ‖fderiv ℝ (u p) z - fderiv ℝ (u p') z‖ ≤ C * ‖p - p'‖)
    (hC0 : 0 ≤ C) (hκM : κ ≤ M) (hCM : C * ε ≤ M) :
    LipschitzWith (2 * M) ((closedBall p₀ δ ×ˢ ball (0 : ℂ) ε).domRestrict
      fun q : E × ℂ ↦ u q.1 q.2 - q.2 • ξ) := by
  refine LipschitzWith.of_dist_le_mul fun ⟨⟨p, w⟩, hp, hw⟩ ⟨⟨p', w'⟩, hp', hw'⟩ ↦ ?_
  have hest := norm_sub_smul_sub_sub_sub_smul_le (hu p hp).1 (hu p' hp').1 (hu p hp).2
    (hu p' hp').2 (hκ p hp) (hC p hp p' hp') hw hw'
  have hw'ε : ‖w'‖ ≤ ε := (mem_ball_zero_iff.1 hw').le
  have hpq : ‖p - p'‖ ≤ ‖(p, w) - (p', w')‖ := norm_fst_le ((p, w) - (p', w'))
  have hwq : ‖w - w'‖ ≤ ‖(p, w) - (p', w')‖ := norm_snd_le ((p, w) - (p', w'))
  simp only [Subtype.dist_eq, domRestrict_apply, dist_eq_norm]
  calc ‖u p w - w • ξ - (u p' w' - w' • ξ)‖ ≤ κ * ‖w - w'‖ + C * ‖p - p'‖ * ‖w'‖ := hest
    _ ≤ M * ‖(p, w) - (p', w')‖ + M * ‖(p, w) - (p', w')‖ := by
        refine add_le_add (mul_le_mul hκM hwq (norm_nonneg _) M.coe_nonneg) ?_
        calc C * ‖p - p'‖ * ‖w'‖ = C * ‖w'‖ * ‖p - p'‖ := by ring
          _ ≤ C * ε * ‖(p, w) - (p', w')‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw'ε hC0) hpq (norm_nonneg _)
              (mul_nonneg hC0 ((norm_nonneg _).trans hw'ε))
          _ ≤ M * ‖(p, w) - (p', w')‖ := by gcongr
    _ = ((2 * M : ℝ≥0) : ℝ) * ‖(p, w) - (p', w')‖ := by
        push_cast
        ring

/-- **A tube foliated by `J`-holomorphic normal discs is embedded.** Let `J p : F → (F →L[ℝ] F)`
be a family of structures depending on a parameter `p` in a real normed space `E`, jointly of class
`C^(n+2)` near `(p₀, 0)` for some `n : ℕ`, with `J p 0 v = i v` for `p` near `p₀` and
`(J p x)² = -1` near `(p₀, 0)`, as
for an almost complex structure written, at the point `ι p` of a curve, in coordinates centred
there.
Let `ξ₀ ∈ F` with `‖ξ₀‖ ≤ 1` be a direction transverse to `ι`, in the sense that the linear model
`L (p, w) = ι p + w ξ₀` is `K`-antilipschitz on `E × ℂ`. Then there are `δ, ε > 0` and
rotation-equivariant discs `u_{p, ξ}`, for `‖p - p₀‖ ≤ δ` and `‖ξ‖ ≤ 1`, all on the disc of radius
`ε`, each `C¹` there with `u_{p, ξ}(0) = 0`, `∂ₛu_{p, ξ}(0) = ξ` and
`∂ₛu_{p, ξ} + J p (u_{p, ξ}) ∂ₜu_{p, ξ} = 0`, such that on the tube `‖p - p₀‖ ≤ δ`, `|w| < ε` the
map `(p, w) ↦ ι p + u_{p, ξ₀}(w)` is `2 K`-antilipschitz, and Lipschitz with constant
`‖L‖ + 1 / (2 K)`. When `n ≥ 1`, `E` is finite dimensional and `‖ξ₀‖ < 1`, this map is moreover
`C^n` on the open tube `‖p - p₀‖ < δ`, `|w| < ε`. -/
theorem exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_antilipschitzWith_add
    [FiniteDimensional ℂ F] {J : E → F → F →L[ℝ] F} {p₀ : E} {n : ℕ}
    (hJ : ContDiffAt ℝ (n + 2) (uncurry J) (p₀, 0)) (hJ0 : ∀ᶠ p in 𝓝 p₀, ∀ v, J p 0 v = I • v)
    (hJJ : ∀ᶠ q in 𝓝 (p₀, (0 : F)), ∀ v, J q.1 q.2 (J q.1 q.2 v) = -v) (ι : E →L[ℝ] F)
    {ξ₀ : F} (hξ₀ : ‖ξ₀‖ ≤ 1) {K : ℝ≥0}
    (hK : AntilipschitzWith K (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀))) :
    ∃ δ > 0, ∃ ε > 0, ∃ u : E → F → ℂ → F,
      (∀ p ∈ closedBall p₀ δ, ∀ ξ : F, ‖ξ‖ ≤ 1 →
        ContDiffOn ℝ 1 (u p ξ) (ball 0 ε) ∧ u p ξ 0 = 0 ∧ fderiv ℝ (u p ξ) 0 1 = ξ ∧
          ∀ z ∈ ball (0 : ℂ) ε,
            fderiv ℝ (u p ξ) z 1 + J p (u p ξ z) (fderiv ℝ (u p ξ) z I) = 0) ∧
      (∀ p ∈ closedBall p₀ δ, ∀ ξ : F, ‖ξ‖ ≤ 1 → ∀ c : ℂ, ‖c‖ = 1 → ∀ w,
        u p (c • ξ) w = u p ξ (c * w)) ∧
      AntilipschitzWith (2 * K) ((closedBall p₀ δ ×ˢ ball (0 : ℂ) ε).domRestrict
        fun q : E × ℂ ↦ ι q.1 + u q.1 ξ₀ q.2) ∧
      LipschitzWith (‖ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀)‖₊ + (2 * K)⁻¹)
        ((closedBall p₀ δ ×ˢ ball (0 : ℂ) ε).domRestrict
          fun q : E × ℂ ↦ ι q.1 + u q.1 ξ₀ q.2) ∧
      (n ≠ 0 → FiniteDimensional ℝ E → ‖ξ₀‖ < 1 →
        ContDiffOn ℝ n (fun q : E × ℂ ↦ ι q.1 + u q.1 ξ₀ q.2) (ball p₀ δ ×ˢ ball (0 : ℂ) ε)) := by
  set L := ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀)
  have hK0 : 0 < K := hK.pos
  -- Discs within `1 / (4 K)` of their complex lines, Lipschitz in the base point with constant `C`.
  obtain ⟨δ, hδ, ε, hε, -, C, hC, u, hu, hrot, hlip, -, -, hsmooth⟩ :=
    exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_mul_add hJ hJ0 hJJ
      (κ := (4 * K : ℝ)⁻¹) (by positivity)
  -- Shrink the disc so that `C ε' ≤ 1 / (4 K)`.
  set ε' := min ε (4 * K * (C + 1) : ℝ)⁻¹
  have hε' : 0 < ε' := lt_min hε (by positivity)
  have hε'ε : ball (0 : ℂ) ε' ⊆ ball 0 ε := ball_subset_ball (min_le_left _ _)
  have hCε : C * ε' ≤ (4 * K : ℝ)⁻¹ := by
    calc C * ε' ≤ (C + 1) * (4 * K * (C + 1) : ℝ)⁻¹ :=
          mul_le_mul (by linarith) (min_le_right _ _) hε'.le (by linarith)
      _ = (4 * K : ℝ)⁻¹ := by field_simp
  set S := closedBall p₀ δ ×ˢ ball (0 : ℂ) ε'
  -- On the tube the map differs from `L` by `g (p, w) = u_{p, ξ₀}(w) - w ξ₀`, which is
  -- `1 / (2 K)`-Lipschitz there.
  have hg : LipschitzWith (2 * K)⁻¹ (S.domRestrict fun q : E × ℂ ↦ u q.1 ξ₀ q.2 - q.2 • ξ₀) := by
    have h := lipschitzWith_domRestrict_sub_smul (u := fun p ↦ u p ξ₀) (M := (4 * K)⁻¹)
      (fun p hp ↦ ⟨(hu p hp ξ₀ hξ₀).1.mono hε'ε, (hu p hp ξ₀ hξ₀).2.1⟩)
      (fun p hp z hz ↦ (hu p hp ξ₀ hξ₀).2.2.2.2 z (hε'ε hz))
      (fun p hp p' hp' z hz ↦ by simpa using (hlip p hp p' hp' ξ₀ ξ₀ hξ₀ hξ₀ z (hε'ε hz)).2)
      hC (by simp) (by simpa using hCε)
    rwa [show (4 : ℝ≥0) * K = 2 * (2 * K) by ring, mul_inv, mul_inv_cancel_left₀ two_ne_zero] at h
  have hsum : (S.domRestrict fun q : E × ℂ ↦ ι q.1 + u q.1 ξ₀ q.2) =
      fun q ↦ S.domRestrict L q + S.domRestrict (fun q : E × ℂ ↦ u q.1 ξ₀ q.2 - q.2 • ξ₀) q := by
    ext q
    simp only [domRestrict_apply, L, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    abel
  refine ⟨δ, hδ, ε', hε', u, fun p hp ξ hξ ↦ ?_, hrot, ?_, ?_, fun hn hE hξ₁ ↦ ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hu p hp ξ hξ
    exact ⟨h₁.mono hε'ε, h₂, h₃, fun z hz ↦ h₄ z (hε'ε hz)⟩
  · rw [hsum]
    have hlt : (2 * K)⁻¹ < K⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hK0]
      exact lt_two_mul_self hK0
    have h₂ : K⁻¹ - (2 * K)⁻¹ = (2 * K)⁻¹ := by
      have : K⁻¹ = (2 * K)⁻¹ + (2 * K)⁻¹ := by
        rw [← two_mul, mul_inv, mul_inv_cancel_left₀ two_ne_zero]
      rw [this, add_tsub_cancel_right]
    convert (hK.domRestrict S).add_lipschitzWith hg hlt using 1
    rw [h₂, inv_inv]
  · rw [hsum]
    exact (L.lipschitzWith.restrict S).add hg
  · -- The discs are jointly `C^n` in the base point, the first jet and the point.
    refine (ι.contDiff.comp contDiff_fst).contDiffOn.add <|
      (hsmooth hn hE).2.comp (contDiff_fst.prodMk contDiff_const |>.prodMk contDiff_snd).contDiffOn
        fun q hq ↦ ⟨⟨hq.1, mem_ball_zero_iff.2 hξ₁⟩, hε'ε hq.2⟩

/-- **A tube foliated by `J`-holomorphic discs through a flat curve.** Let `J : F → (F →L[ℝ] F)` be
a field of real endomorphisms of a complex normed space, of class `C^(n+2)` near `ι p₀` for some
`n : ℕ`, with `J(x)² = -1` near `ι p₀`, and standard along the image of the real-linear map
`ι : E →L[ℝ] F`: `J (ι p) v = i v` for `p` near `p₀`. Let `ξ₀ ∈ F` with `‖ξ₀‖ ≤ 1` be such that
`L (p, w) = ι p + w ξ₀` is `K`-antilipschitz. Then there are `δ, ε > 0` and a map `Φ : E → ℂ → F`
such that, for `‖p - p₀‖ ≤ δ`, the slice `w ↦ Φ p w` is a `C¹` `J`-holomorphic disc on the disc of
radius `ε`, `∂ₛΦ p + J(Φ p) ∂ₜΦ p = 0`, through `Φ p 0 = ι p` with first jet `∂ₛΦ p 0 = ξ₀`, and
on the tube `‖p - p₀‖ ≤ δ`, `|w| < ε` the map `(p, w) ↦ Φ p w` is `2 K`-antilipschitz, hence a
topological embedding. When `E × ℂ` and `F` have the same finite real dimension, it maps the open
tube `‖p - p₀‖ < δ`, `|w| < ε` onto an open subset of `F`, a neighbourhood of `ι (ball p₀ δ)`.
When `J` is of class `C^(n+2)` with `n ≥ 1`, `E` is finite dimensional and `‖ξ₀‖ < 1`, the map
`(p, w) ↦ Φ p w` is `C^n` on that open tube. -/
theorem exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_isOpen_image
    [FiniteDimensional ℂ F] {J : F → F →L[ℝ] F} {ι : E →L[ℝ] F} {p₀ : E} {n : ℕ}
    (hJ : ContDiffAt ℝ (n + 2) J (ι p₀)) (hJι : ∀ᶠ p in 𝓝 p₀, ∀ v, J (ι p) v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 (ι p₀), ∀ v, J x (J x v) = -v) {ξ₀ : F} (hξ₀ : ‖ξ₀‖ ≤ 1) {K : ℝ≥0}
    (hK : AntilipschitzWith K (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀))) :
    ∃ δ > 0, ∃ ε > 0, ∃ Φ : E → ℂ → F,
      (∀ p ∈ closedBall p₀ δ,
        ContDiffOn ℝ 1 (Φ p) (ball 0 ε) ∧ Φ p 0 = ι p ∧ fderiv ℝ (Φ p) 0 1 = ξ₀ ∧
          ∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ (Φ p) z 1 + J (Φ p z) (fderiv ℝ (Φ p) z I) = 0) ∧
      AntilipschitzWith (2 * K) ((closedBall p₀ δ ×ˢ ball (0 : ℂ) ε).domRestrict (uncurry Φ)) ∧
      Topology.IsEmbedding ((closedBall p₀ δ ×ˢ ball (0 : ℂ) ε).domRestrict (uncurry Φ)) ∧
      (Module.finrank ℝ (E × ℂ) = Module.finrank ℝ F →
        IsOpen (uncurry Φ '' ball p₀ δ ×ˢ ball (0 : ℂ) ε)) ∧
      (n ≠ 0 → FiniteDimensional ℝ E → ‖ξ₀‖ < 1 →
        ContDiffOn ℝ n (uncurry Φ) (ball p₀ δ ×ˢ ball (0 : ℂ) ε)) := by
  -- Read `J` in coordinates centred at `ι p` by translation.
  have hc : ContDiff ℝ (n + 2) fun q : E × F ↦ ι q.1 + q.2 :=
    (ι.contDiff.comp contDiff_fst).add contDiff_snd
  have hcont : Continuous fun q : E × F ↦ ι q.1 + q.2 := hc.continuous
  have hJc : ContDiffAt ℝ (n + 2) J ((fun q : E × F ↦ ι q.1 + q.2) (p₀, 0)) := by simpa using hJ
  obtain ⟨δ, hδ, ε, hε, u, hu, -, hanti, hlip, hsmooth⟩ :=
    exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_antilipschitzWith_add
      (J := fun p x ↦ J (ι p + x)) (hJc.comp (p₀, 0) hc.contDiffAt)
      (hJι.mono fun p hp v ↦ by simpa using hp v)
      ((hcont.tendsto' (p₀, 0) (ι p₀) (by simp)).eventually hJJ) ι hξ₀ hK
  refine ⟨δ, hδ, ε, hε, fun p w ↦ ι p + u p ξ₀ w, fun p hp ↦ ?_, hanti, ?_, fun hEF ↦ ?_,
    hsmooth⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hu p hp ξ₀ hξ₀
    refine ⟨contDiffOn_const.add h₁, by simp [h₂], by simpa [fderiv_const_add] using h₃,
      fun z hz ↦ ?_⟩
    simpa [fderiv_const_add] using h₄ z hz
  · exact hanti.isEmbedding hlip.continuous
  · -- Invariance of domain: a continuous injection of the open tube into `F` has open image.
    have hsub : ball p₀ δ ×ˢ ball (0 : ℂ) ε ⊆ closedBall p₀ δ ×ˢ ball (0 : ℂ) ε :=
      prod_mono ball_subset_closedBall subset_rfl
    have hcon : ContinuousOn (uncurry fun p w ↦ ι p + u p ξ₀ w)
        (closedBall p₀ δ ×ˢ ball (0 : ℂ) ε) :=
      continuousOn_iff_continuous_domRestrict.2 hlip.continuous
    have hinj : InjOn (uncurry fun p w ↦ ι p + u p ξ₀ w) (closedBall p₀ δ ×ˢ ball (0 : ℂ) ε) :=
      fun x hx y hy hxy ↦ congrArg Subtype.val (hanti.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
        hxy)
    exact (isOpen_ball.prod isOpen_ball).image_of_continuousOn_of_injOn (hcon.mono hsub)
      (hinj.mono hsub) hEF

end TauCeti
