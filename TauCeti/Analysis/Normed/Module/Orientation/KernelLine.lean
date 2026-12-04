/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Orientation
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.LinearAlgebra.Orientation.Breaking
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
isomorphism `E ≃ ℝ × F` at `x₀`, so near `x₀` it transports the orientation of `E` as it does at
`x₀` (`Orientation.eventually_map_eq_map_of_continuousAt`), and the sign of `l x` on the kernel
compares the two orientations
(`Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff`).

This is how a one-dimensional space oriented pointwise, through the kernels of a continuous family
of surjections, is oriented by local coordinates: a function whose derivative is positive along
the orientation at one point increases along the orientation near that point. The spaces of
index-two trajectories of a Morse–Smale gradient flow are oriented this way. The argument
generalises the one first written for the one-dimensional intersections of a Morse–Smale pair in
`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.OrientingCoordinates`, which now uses this lemma.

## Main results

* `Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos`: the orientations of the
  kernels of a continuous family of surjections with one-dimensional kernels are read by the sign
  of a continuous family of linear forms.
-/

public section

open Filter Module
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {c : ℕ}


/-- An isomorphism `T = (l, L) : E ≃ ℝ × F`, completing a surjection `L` by a linear form `l`,
which carries `oE` to `u` times the orientation `[ℝ][oF]`, orients the line `ker L` by the sign of
`u l`. -/
private theorem basis_orientation_eq_shortExactLeft_iff_of_coe_eq {L : E →L[ℝ] F}
    {l : E →L[ℝ] ℝ} (hg : Function.Surjective L) (hk : finrank ℝ (LinearMap.ker L.toLinearMap) = 1)
    (hc : finrank ℝ F = c) (oE : Orientation ℝ E (Fin (1 + c))) (oF : Orientation ℝ F (Fin c))
    (T : E ≃L[ℝ] ℝ × F) (hT : (T : E →L[ℝ] ℝ × F) = l.prod L) (u : ℝˣ)
    (hu : Orientation.map (Fin (1 + c)) T.toLinearEquiv oE =
      u • (Basis.singleton (Fin 1) ℝ).orientation.prod oF (finrank_self ℝ) hc)
    (b : Basis (Fin 1) ℝ (LinearMap.ker L.toLinearMap)) :
    b.orientation = Orientation.shortExactLeft (LinearMap.ker _).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hg hk hc oE oF ↔ 0 < (u : ℝ) * l (b 0) := by
  have hTv (v : E) : T v = (l v, L v) := congrArg (fun S ↦ S v) hT
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff T.toLinearEquiv
    (G := L.toLinearMap) (fun v ↦ by simp [hTv]) hg hk hc oE oF hu b]
  simp [hTv]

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
  -- The linear form next to the surjection, an isomorphism `E ≃ ℝ × F` at `x₀`.
  set Λ : X → E →L[ℝ] ℝ × F := fun x ↦ (l x).prod (L x)
  have hΛc : ContinuousAt Λ x₀ :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp (hl.prodMk hL)
  have hinj : Function.Injective (Λ x₀) := LinearMap.injective_prod_of_finrank_ker_eq_one
    (l := (l x₀).toLinearMap) hk₀ (b₀ 0).property hpos.ne'
  have hE : finrank ℝ E = 1 + c := by
    have h := LinearMap.finrank_range_add_finrank_ker (L x₀).toLinearMap
    rw [LinearMap.range_eq_top.2 hL₀, finrank_top, hk₀, hc] at h
    omega
  have hdim : finrank ℝ E = finrank ℝ (ℝ × F) := by
    rw [hE, finrank_prod, finrank_self, hc]
  set F₀ : E ≃L[ℝ] ℝ × F :=
    (LinearEquiv.ofInjectiveOfFinrankEq (Λ x₀).toLinearMap hinj hdim).toContinuousLinearEquiv
  have hF₀ : (F₀ : E →L[ℝ] ℝ × F) = Λ x₀ :=
    ContinuousLinearMap.ext fun v ↦ by
      simp only [F₀, ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv',
        ← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofInjectiveOfFinrankEq,
        ContinuousLinearMap.coe_coe]
  set o := (Basis.singleton (Fin 1) ℝ).orientation.prod oF (finrank_self ℝ) hc
  -- At `x₀` the isomorphism carries `oE` to `[ℝ][oF]`, since `b₀ 0` is positive.
  have hsign : Orientation.map (Fin (1 + c)) F₀.toLinearEquiv oE = (1 : ℝˣ) • o := by
    rw [one_smul]
    have hcard : Nat.card (Fin (1 + c)) = finrank ℝ (ℝ × F) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, finrank_prod, finrank_self, hc]
    refine (Orientation.eq_or_eq_neg _ o hcard).resolve_right fun h ↦ ?_
    have hneg := (basis_orientation_eq_shortExactLeft_iff_of_coe_eq hL₀ hk₀ hc oE oF F₀ hF₀ (-1)
      (by rw [h]; exact (Module.Ray.units_smul_of_neg (-1) (by simp) o).symm) b₀).1 hb₀
    rw [Units.val_neg, Units.val_one, neg_one_mul, neg_pos] at hneg
    exact hneg.not_gt hpos
  -- Near `x₀` the maps `Λ x` are isomorphisms transporting `oE` as `Λ x₀` does.
  filter_upwards [Orientation.eventually_map_eq_map_of_continuousAt (x₀ := x₀)
      (by rw [Fintype.card_fin, hE]) oE (L := Λ) (fun _ ↦ hΛc) hF₀.symm,
    hΛc.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨F₀, hF₀⟩)] with x hx hxo hg hk b
  obtain ⟨T, hT⟩ := hxo
  have h := basis_orientation_eq_shortExactLeft_iff_of_coe_eq hg hk hc oE oF T hT 1
    (by rw [hx T hT, hsign]) b
  rwa [Units.val_one, one_mul] at h
