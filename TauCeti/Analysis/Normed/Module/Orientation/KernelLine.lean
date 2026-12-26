/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Module.Orientation.LinearMapSign
import TauCeti.LinearAlgebra.Orientation.SplitLine
import TauCeti.LinearAlgebra.Prod

/-!
# Orientations of a continuous family of lines of kernels, read by a linear form

Let `L x : E → F` be continuous linear maps between finite-dimensional real normed spaces,
continuous in `x` at `x₀`, with `L x₀` onto with a one-dimensional kernel. Orientations of `E` and
`F` orient the kernels of the surjections `L x`, subspace first (`Orientation.shortExactLeft`).
A linear form `l x : E → ℝ`, depending continuously on `x` and positive on a positive vector of
`ker (L x₀)`, reads these orientations near `x₀`: a vector spanning `ker (L x)` is positive exactly
when `l x` is positive on it
(`Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos`). Indeed `(l x, L x)` is an
isomorphism `E ≃ ℝ × F` at `x₀`, so near `x₀` it is an isomorphism with the same sign, and this sign
times `l x` reads the orientation of the kernel
(`Orientation.basis_orientation_eq_shortExactLeft_ker_iff_linearMapSign_mul_pos`).

More generally the pairs `(aₙ lₙ, Gₙ)` may converge to an isomorphism `D : E ≃ ℝ × F` along any
filter, for positive factors `aₙ`. Then `ε lₙ` reads the orientations of the kernels of `Gₙ`, where
`ε` is the sign of `D`
(`Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_of_tendsto_smul`). The forms `lₙ`
themselves need not converge, as for the derivatives, near a broken orbit of a flow, of the time at
which the nearby orbits cross a level.

This is how a one-dimensional space oriented pointwise, through the kernels of a continuous family
of surjections, is oriented by local coordinates: a function whose derivative is positive along
the orientation at one point increases along the orientation near that point. The spaces of
index-two trajectories of a Morse–Smale gradient flow are oriented this way, and so are the
one-dimensional intersections of a Morse–Smale pair
(`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.OrientingCoordinates`), whose argument this lemma
generalises.

## Main results

* `Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos`: the orientations of the
  kernels of a continuous family of surjections with one-dimensional kernels are read by the sign
  of a continuous family of linear forms.
* `Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_of_tendsto_smul`: the
  orientations of the kernels of surjections which, next to rescaled linear forms, converge to an
  isomorphism `D` are read by the sign of these forms and the sign of `D`.
-/

public section

open Filter Module
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {c : ℕ}

/-- **The orientations of the kernels near an isomorphism onto `ℝ × F`, read by rescaled linear
forms.** Let `Gₙ : E → F` and `lₙ : E → ℝ` be continuous linear maps and `aₙ > 0` such that
`(aₙ lₙ, Gₙ)` converges to an isomorphism `D : E → ℝ × F`; the factors `aₙ` may tend to `0` or to
`∞`, so that the forms `lₙ` themselves need not converge. Orient the kernels of the surjections `Gₙ`
with one-dimensional kernel by orientations `oE` of `E` and `oF` of `F`, subspace first
(`Orientation.shortExactLeft`). Then eventually a vector `b 0` spanning `ker Gₙ` is positive exactly
when `ε lₙ (b 0) > 0`, where `ε` is the sign of `D` from `oE` to `[ℝ][oF]`. -/
theorem Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_of_tendsto_smul {α : Type*}
    {u : Filter α} {G : α → E →L[ℝ] F} {l : α → E →L[ℝ] ℝ} {D : E →L[ℝ] ℝ × F}
    (hD : Function.Bijective D) {a : α → ℝ} (ha : ∀ n, 0 < a n)
    (h : Tendsto (fun n ↦ (a n • l n).prod (G n)) u (𝓝 D)) (hc : finrank ℝ F = c)
    (oE : Orientation ℝ E (Fin (1 + c))) (oF : Orientation ℝ F (Fin c)) :
    ∀ᶠ n in u, ∀ (hg : Function.Surjective (G n))
      (hk : finrank ℝ (LinearMap.ker (G n).toLinearMap) = 1)
      (b : Basis (Fin 1) ℝ (LinearMap.ker (G n).toLinearMap)),
      (b.orientation = Orientation.shortExactLeft (LinearMap.ker _).subtype_injective
          (LinearMap.exact_subtype_ker_map _) hg hk hc oE oF ↔
        0 < (oE.linearMapSign
          ((Basis.singleton (Fin 1) ℝ).orientation.prod oF (finrank_self ℝ) hc)
            D.toLinearMap : ℝ) * l n (b 0)) := by
  have hE : Fintype.card (Fin (1 + c)) = finrank ℝ E := by
    rw [(LinearEquiv.ofBijective D.toLinearMap hD).finrank_eq, Fintype.card_fin, finrank_prod,
      finrank_self, hc]
  filter_upwards [Orientation.eventually_bijective_and_linearMapSign_prod_eq_of_tendsto hE oE
    ((Basis.singleton (Fin 1) ℝ).orientation.prod oF (finrank_self ℝ) hc) hD ha
    (fun _ ↦ one_pos) (by simpa only [one_smul] using h)] with n ⟨hn, hsign⟩ hg hk b
  rw [← hsign]
  exact Orientation.basis_orientation_eq_shortExactLeft_ker_iff_linearMapSign_mul_pos hn hg hk hc
    oE oF b

/-- **The orientations of a continuous family of lines of kernels are read by a linear form.** Let
`L x : E → F` and `l x : E → ℝ` be continuous linear maps, continuous in `x` at `x₀`, with `L x₀`
onto with a one-dimensional kernel. Orient the kernels of the surjections `L x` with
one-dimensional kernel by orientations `oE` of `E` and `oF` of `F`, subspace first
(`Orientation.shortExactLeft`). If `l x₀` is positive on a positive vector `b₀ 0` of `ker (L x₀)`,
then near `x₀` a vector `b 0` spanning `ker (L x)` is positive exactly when `l x` is positive on
it. -/
theorem Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos {X : Type*}
    [TopologicalSpace X] {x₀ : X} {L : X → E →L[ℝ] F} {l : X → E →L[ℝ] ℝ}
    (hL : ContinuousAt L x₀) (hl : ContinuousAt l x₀) (hL₀ : Function.Surjective (L x₀))
    (hk₀ : finrank ℝ (LinearMap.ker (L x₀).toLinearMap) = 1) (hc : finrank ℝ F = c)
    (oE : Orientation ℝ E (Fin (1 + c))) (oF : Orientation ℝ F (Fin c))
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker (L x₀).toLinearMap))
    (hb₀ : b₀.orientation = Orientation.shortExactLeft (LinearMap.ker _).subtype_injective
      (LinearMap.exact_subtype_ker_map _) hL₀ hk₀ hc oE oF)
    (hpos : 0 < l x₀ (b₀ 0)) :
    ∀ᶠ x in 𝓝 x₀, ∀ (hg : Function.Surjective (L x))
      (hk : finrank ℝ (LinearMap.ker (L x).toLinearMap) = 1)
      (b : Basis (Fin 1) ℝ (LinearMap.ker (L x).toLinearMap)),
      (b.orientation = Orientation.shortExactLeft (LinearMap.ker _).subtype_injective
          (LinearMap.exact_subtype_ker_map _) hg hk hc oE oF ↔ 0 < l x (b 0)) := by
  -- The linear form next to the surjection is an isomorphism `E ≃ ℝ × F` at `x₀`.
  have hinj : Function.Injective ((l x₀).prod (L x₀)) :=
    LinearMap.injective_prod_of_finrank_ker_eq_one (l := (l x₀).toLinearMap) hk₀ (b₀ 0).property
      hpos.ne'
  have hdim : finrank ℝ E = finrank ℝ (ℝ × F) := by
    have h := LinearMap.finrank_range_add_finrank_ker (L x₀).toLinearMap
    rw [LinearMap.range_eq_top.2 hL₀, finrank_top, hk₀] at h
    rw [finrank_prod, finrank_self]
    omega
  have hD : Function.Bijective ((l x₀).prod (L x₀)) := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((l x₀).prod (L x₀)).toLinearMap) hdim).1 hinj⟩
  have hlim : Tendsto (fun x ↦ ((1 : ℝ) • l x).prod (L x)) (𝓝 x₀) (𝓝 ((l x₀).prod (L x₀))) := by
    simp only [one_smul]
    exact ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.tendsto (l x₀, L x₀)).comp
      (hl.tendsto.prodMk_nhds hL.tendsto)
  have h := Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_of_tendsto_smul hD
    (fun _ ↦ one_pos) hlim hc oE oF
  -- Its sign is positive, since `b₀ 0` is a positive vector on which `l x₀` is positive.
  have hsign := pos_of_mul_pos_left ((h.self_of_nhds hL₀ hk₀ b₀).1 hb₀) hpos.le
  filter_upwards [h] with x hx hg hk b
  rw [hx hg hk b, mul_pos_iff_of_pos_left hsign]
