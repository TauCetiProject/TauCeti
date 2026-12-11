/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.GraphFlattening.Basic
public import TauCeti.Analysis.Calculus.GraphFlattening.Direction
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Bounds

/-!
# Flattening a `Cᵏ` boundary graph by a change of variables

Near a boundary point of class `Cᵏ`, a domain is the region above the graph of a `Cᵏ` function
`γ` in rigid coordinates. The shear `(t, y) ↦ (t - γ(y), y)` (`TauCeti.graphFlattening`) carries
that region to a half-space. This file shows that the shear and its inverse, conjugated back by
the rigid coordinates, are changes of variables of order `k` in the sense of
`TauCeti.Wkp.IsChangeOfVariables`, on a neighbourhood of the boundary point, with Jacobian
determinant one. For `1 ≤ p < ∞`, precomposition with them is therefore bounded between the
Sobolev spaces `W^{k,p}` of the curved boundary portion and of the flat one
(`TauCeti.Wkp.IsChangeOfVariables.compL`).

A boundary of class `C^{1,1}`, as in Gilbarg–Trudinger's `W^{2,p}` theory, has height functions
whose derivative is only Lipschitz. Their flattening charts are changes of variables of order one
whose derivatives are Lipschitz, which is what precomposition on `W^{2,p}` needs
(`TauCeti.Wkp.compOfLipschitzFDerivL`).

This is how boundary regularity is transferred from a half-space to a domain with a `Cᵏ`
boundary: a statement proved near a flat boundary, such as `H²` regularity of weak solutions
vanishing on the boundary hyperplane, is pulled back along the flattening chart, applied there,
and pushed forward again. The neighbourhood on the flat side is a product cylinder, hence convex.

The domain is described by local graphs as in `TauCeti.isLipschitzDomainWith_of_contDiffAt`,
following Evans's definition of a `Cᵏ` boundary, with a height function of class `Cᵏ` on the
whole tangential space. Its derivatives of orders `1` through `k` are bounded on a closed ball by
compactness, which bounds those of the shear.

## Main declarations

* `TauCeti.Wkp.isChangeOfVariables_graphFlattening` and
  `TauCeti.Wkp.isChangeOfVariables_graphFlattening_symm`: graph flattening by a `Cᵏ` height and
  its inverse are changes of variables of order `k`, with Jacobian determinant one.
* `TauCeti.Wkp.isChangeOfVariables_shearAlong`: the shear `y ↦ y + γ y ν` by a `C²` function `γ`
  invariant along a vector `ν` with `‖ν‖ ≤ 1`, whose first two derivatives are bounded by `G`, is
  a change of variables of order two with constant `1 + G` and Jacobian lower bound one;
  `TauCeti.Wkp.isChangeOfVariables_one_shearAlong` is the same at order one, for a `C¹` function
  whose derivative is bounded by `G`.
* `TauCeti.exists_isChangeOfVariables_of_contDiff`: a `Cᵏ` boundary graph gives a flattening
  change of variables of order `k` between a convex neighbourhood on the flat side and a
  neighbourhood of the boundary point, mapping the half-space part onto the domain.
* `TauCeti.exists_isChangeOfVariables_normalHalfSpace_of_contDiff`: for a domain in `ℝ × E` itself,
  the flattening chart `e⁻¹ ∘ G⁻¹` maps the normal half-space `{0 < x.fst}`, in standard position,
  onto the domain near the boundary point, which is the form the half-space estimates are stated
  in.
* `TauCeti.exists_isChangeOfVariables_normalHalfSpace_of_locallyLipschitz_fderiv`: for a `C^{1,1}`
  boundary graph, whose height has a locally Lipschitz derivative, the same chart is a change of
  variables of order one whose derivative and that of its inverse are Lipschitz.
* `TauCeti.exists_isChangeOfVariables_halfSpace_of_contDiff_graph`: the flattening chart fixes the
  boundary point, which lies in the closure of the flat half-space, and maps the part of a
  neighbourhood in that half-space onto the domain near the boundary point.
* `TauCeti.leftInverse_and_continuous_graphFlattening_conj`: that chart and its inverse are
  continuous and mutually inverse.
* `TauCeti.locallyLipschitz_fderiv_graphFlattening_conj`: for a `C^{1,1}` height, the inverse of
  that chart has a locally Lipschitz derivative.
* `TauCeti.mapsTo_closure_of_image_eq` and `TauCeti.mapsTo_setOf_le_inner_of_image_eq`: a
  flattening chart maps the closed half-space part of its domain into the closure of the domain,
  and its inverse maps the closure of the domain back into the closed half-space.
* `TauCeti.exists_isChangeOfVariables_inf_of_image_eq`: on an open piece `B` of the chart domain,
  a flattening chart restricts to changes of variables from `B` onto `V = U ∩ Ψ⁻¹ B` and from the
  flat part `H ∩ B` onto `Ω ∩ V`, with inverse `Ψ` back onto `H ∩ B`; the inverse laws hold on
  `B` and `V`, and `Φ '' (H ∩ B) = Ω ∩ V`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Appendix C.1 (`Cᵏ` boundaries) and
  §6.3.2 (boundary regularity by flattening the boundary).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (boundary straightening maps), and Theorems 9.13 and 9.15 (`C^{1,1}` boundaries in the
  `W^{2,p}` theory).
-/

public section

noncomputable section

namespace TauCeti

open Metric Set TopologicalSpace
open scoped NNReal
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Wkp

/-- Graph flattening by a `Cᵏ` height `γ`, `k ≥ 1`, is a change of variables of order `k` on any
open set `U` on which the derivatives of `γ` of orders `1` through `k` are bounded by `M`, with
constants `1 + M` and `1`: its Jacobian determinant is one. -/
theorem isChangeOfVariables_graphFlattening {k : ℕ} (hk : 1 ≤ k) {γ : E → ℝ}
    (hγ : ContDiff ℝ k γ) {U V : Opens (WithLp 2 (ℝ × E))}
    (hUV : MapsTo (graphFlattening γ hγ.continuous) U V) {M : ℝ}
    (hM : ∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ (U : Set (WithLp 2 (ℝ × E))),
      ‖iteratedFDeriv ℝ i γ x.snd‖ ≤ M) :
    IsChangeOfVariables k U V (graphFlattening γ hγ.continuous) (1 + M) 1 := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hγd : Differentiable ℝ γ := hγ.differentiable hk0
  exact
    { contDiffOn := (contDiff_graphFlattening hγ).contDiffOn
      differentiableOn := ((contDiff_graphFlattening hγ).differentiable hk0).differentiableOn
      injOn := (graphFlattening γ hγ.continuous).injective.injOn
      mapsTo := hUV
      norm_iteratedFDeriv_le := fun i hi hik x hx ↦ by
        rcases hi.eq_or_lt with rfl | hi2
        · rw [norm_iteratedFDeriv_one]
          refine (norm_fderiv_graphFlattening_le hγ.continuous (hγd _)).trans ?_
          simpa [norm_iteratedFDeriv_one] using hM 1 le_rfl hk x hx
        · refine (norm_iteratedFDeriv_graphFlattening_le hγ hi2 (by exact_mod_cast hik) x).trans
            ?_
          linarith [hM i hi hik x hx]
      pos := one_pos
      le_abs_det := fun x _ ↦ by
        rw [ContinuousLinearMap.det, det_fderiv_graphFlattening hγ.continuous (hγd _), abs_one] }

/-- Inverse graph flattening by a `Cᵏ` height `γ`, `k ≥ 1`, is a change of variables of order `k`
on any open set `U` on which the derivatives of `γ` of orders `1` through `k` are bounded by `M`,
with constants `1 + M` and `1`. -/
theorem isChangeOfVariables_graphFlattening_symm {k : ℕ} (hk : 1 ≤ k) {γ : E → ℝ}
    (hγ : ContDiff ℝ k γ) {U V : Opens (WithLp 2 (ℝ × E))}
    (hUV : MapsTo (graphFlattening γ hγ.continuous).symm U V) {M : ℝ}
    (hM : ∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ (U : Set (WithLp 2 (ℝ × E))),
      ‖iteratedFDeriv ℝ i γ x.snd‖ ≤ M) :
    IsChangeOfVariables k U V (graphFlattening γ hγ.continuous).symm (1 + M) 1 := by
  rw [graphFlattening_symm] at hUV ⊢
  exact isChangeOfVariables_graphFlattening (γ := -γ) hk hγ.neg hUV fun i hi hik x hx ↦ by
    simpa [iteratedFDeriv_neg] using hM i hi hik x hx

/-- **A shear is a change of variables of order two.** Let `γ` be `C²` and invariant along `ν`,
with `‖ν‖ ≤ 1`, and let `Dγ` and `D²γ` be bounded by `G` on an open set `U`. Then the shear
`shearAlong γ ν`, `y ↦ y + γ y ν`, is a change of variables of order two from `U` into every open
set `V` into which it maps `U`, with constant `1 + G` and Jacobian lower bound one
(`1 ≤ |det DΦ|`). -/
theorem isChangeOfVariables_shearAlong {γ : E → ℝ} {ν : E} {G : ℝ≥0} {U V : Opens E}
    (hν : ‖ν‖ ≤ 1) (hγ : ContDiff ℝ 2 γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hG1 : ∀ x ∈ (U : Set E), ‖fderiv ℝ γ x‖ ≤ G)
    (hG2 : ∀ x ∈ (U : Set E), ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ G)
    (hUV : MapsTo (shearAlong γ ν) U V) :
    IsChangeOfVariables 2 U V (shearAlong γ ν) (1 + G) 1 where
  contDiffOn := (contDiff_shearAlong hγ).contDiffOn
  differentiableOn := (differentiable_shearAlong (hγ.differentiable (by norm_num))).differentiableOn
  injOn := (injective_shearAlong hγν).injOn
  mapsTo := hUV
  norm_iteratedFDeriv_le i hi hi2 x hx := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · rw [norm_iteratedFDeriv_one]
      exact norm_fderiv_shearAlong_le hν (hγ.differentiable (by norm_num) x) (hG1 x hx)
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      exact (norm_fderiv_fderiv_shearAlong_le hν hγ.contDiffAt).trans
        ((hG2 x hx).trans (le_add_of_nonneg_left zero_le_one))
  pos := one_pos
  le_abs_det x _ := (abs_det_fderiv_shearAlong (hγ.differentiable (by norm_num)) hγν x).ge

/-- The shear `y ↦ y + γ y ν` by a `C¹` function `γ` invariant along a vector `ν` with
`‖ν‖ ≤ 1`, whose derivative is bounded by `G` on `U`, is a change of variables of order one on
`U`, with constant `1 + G` and Jacobian lower bound one. -/
theorem isChangeOfVariables_one_shearAlong {γ : E → ℝ} {ν : E} {G : ℝ≥0} {U V : Opens E}
    (hν : ‖ν‖ ≤ 1) (hγ : ContDiff ℝ 1 γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hG : ∀ x ∈ (U : Set E), ‖fderiv ℝ γ x‖ ≤ G) (hUV : MapsTo (shearAlong γ ν) U V) :
    IsChangeOfVariables 1 U V (shearAlong γ ν) (1 + G) 1 where
  contDiffOn := (contDiff_shearAlong hγ).contDiffOn
  differentiableOn := (differentiable_shearAlong (hγ.differentiable one_ne_zero)).differentiableOn
  injOn := (injective_shearAlong hγν).injOn
  mapsTo := hUV
  norm_iteratedFDeriv_le i hi hi1 x hx := by
    obtain rfl : i = 1 := le_antisymm hi1 hi
    rw [norm_iteratedFDeriv_one]
    exact norm_fderiv_shearAlong_le hν (hγ.differentiable one_ne_zero x) (hG x hx)
  pos := one_pos
  le_abs_det x _ := (abs_det_fderiv_shearAlong (hγ.differentiable one_ne_zero) hγν x).ge

end Wkp

/-- **Flattening a `Cᵏ` boundary graph, in flat coordinates.** Let `k ≥ 1`, and suppose that
inside the normal cylinder of radius `b` and half-height `a` the set `Ω` is the region above the
graph of a `Cᵏ` function `γ` with `γ 0 = 0`. Let `G` be graph flattening by `γ`. Then there are an
open convex neighbourhood `W` of `0`, an open set `W₁` and a constant `L` such that `G⁻¹` is a
change of variables of order `k` from `W` into `W₁` and `G` one from `W₁` into `W`, both with
Jacobian determinant one, and `G⁻¹` maps the part of `W` in the half-space `{0 < x.fst}` onto
`Ω ∩ W₁`. The tangential coordinates of the points of `W` and `W₁` stay in a ball of `E` about `0`.
The flattening theorems below transport this along rigid coordinates. -/
private theorem exists_isChangeOfVariables_graphFlattening_of_contDiff
    {Omega : Set (WithLp 2 (ℝ × E))} {γ : E → ℝ} {k : ℕ} {a b : ℝ} (hk : 1 ≤ k) (ha : 0 < a)
    (hb : 0 < b) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ k γ)
    (hgraph : ∀ z ∈ normalCylinder a b, (z ∈ Omega ↔ γ z.snd < z.fst)) :
    ∃ (W W₁ : Opens (WithLp 2 (ℝ × E))) (L ρ : ℝ), 0 ∈ W ∧
      Convex ℝ (W : Set (WithLp 2 (ℝ × E))) ∧
      Wkp.IsChangeOfVariables k W W₁ (graphFlattening γ hγ.continuous).symm L 1 ∧
      Wkp.IsChangeOfVariables k W₁ W (graphFlattening γ hγ.continuous) L 1 ∧
      (graphFlattening γ hγ.continuous).symm '' ({x | 0 < x.fst} ∩ W) = Omega ∩ W₁ ∧
      (∀ x ∈ (W : Set (WithLp 2 (ℝ × E))), x.snd ∈ ball (0 : E) ρ) ∧
      ∀ x ∈ (W₁ : Set (WithLp 2 (ℝ × E))), x.snd ∈ ball (0 : E) ρ := by
  set G := graphFlattening γ hγ.continuous
  -- A tangential radius `b' ≤ b` on which the graph stays within `a / 2` of zero.
  obtain ⟨δ, hδ, hγδ⟩ :=
    Metric.continuousAt_iff.mp (hγ.continuous.continuousAt (x := 0)) (a / 2) (half_pos ha)
  set b' := min b δ
  have hb' : 0 < b' := lt_min hb hδ
  have hγb' : ∀ y ∈ ball (0 : E) b', |γ y| < a / 2 := fun y hy ↦ by
    simpa [hγ0, Real.dist_eq] using
      hγδ (by simpa using (mem_ball_zero_iff.mp hy).trans_le (min_le_right b δ))
  -- A common bound `M` for the derivatives of `γ` of orders `1` through `k` on `closedBall 0 b'`.
  obtain ⟨M, -, hM⟩ := hγ.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
    (isCompact_closedBall (0 : E) b') (subset_univ _)
  have hMb : ∀ i, i ≤ k → ∀ y ∈ ball (0 : E) b', ‖iteratedFDeriv ℝ i γ y‖ ≤ M :=
    fun i hik y hy ↦ hM i hik y (ball_subset_closedBall hy)
  -- The flat cylinder `W` and its preimage `W₁` under flattening.
  let W : Opens (WithLp 2 (ℝ × E)) := ⟨normalCylinder (a / 2) b', isOpen_normalCylinder _ _⟩
  let W₁ : Opens (WithLp 2 (ℝ × E)) := ⟨G ⁻¹' W, W.isOpen.preimage G.continuous⟩
  have hW₁ (x : WithLp 2 (ℝ × E)) : x ∈ (W₁ : Set _) ↔ G x ∈ (W : Set _) := Iff.rfl
  have hW (w : WithLp 2 (ℝ × E)) :
      w ∈ (W : Set _) ↔ -(a / 2) < w.fst ∧ w.fst < a / 2 ∧ ‖w.snd‖ < b' :=
    mem_normalCylinder
  -- Unflattening `W` lands in the cylinder where `Ω` is described by the graph.
  have hcyl : ∀ w ∈ (W : Set (WithLp 2 (ℝ × E))), G.symm w ∈ normalCylinder a b := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := (hW w).1 hw
    have hγw := abs_lt.mp (hγb' w.snd (mem_ball_zero_iff.mpr h3))
    simp only [G, graphFlattening_symm_apply, mem_normalCylinder, WithLp.toLp_fst,
      WithLp.toLp_snd]
    exact ⟨by linarith [hγw.1], by linarith [hγw.2], h3.trans_le (min_le_left _ _)⟩
  have hWsnd : ∀ w ∈ (W : Set (WithLp 2 (ℝ × E))), w.snd ∈ ball (0 : E) b' := fun w hw ↦
    mem_ball_zero_iff.mpr ((hW w).1 hw).2.2
  have hΦG : Wkp.IsChangeOfVariables k W W₁ G.symm (1 + M) 1 :=
    Wkp.isChangeOfVariables_graphFlattening_symm hk hγ
      (fun w hw ↦ (hW₁ _).2 (by rwa [G.apply_symm_apply]))
      fun i _ hik w hw ↦ hMb i hik _ (hWsnd w hw)
  have hΨG : Wkp.IsChangeOfVariables k W₁ W G (1 + M) 1 :=
    Wkp.isChangeOfVariables_graphFlattening hk hγ (fun _ hx ↦ hx)
      fun i _ hik x hx ↦ by simpa [G] using hMb i hik _ (hWsnd _ hx)
  refine ⟨W, W₁, 1 + M, b', (hW 0).2 ?_, convex_normalCylinder _ _, hΦG, hΨG, ?_, hWsnd,
    fun x hx ↦ by simpa [G] using hWsnd _ hx⟩
  · simp [ha, hb']
  · ext y
    constructor
    · rintro ⟨x, ⟨hxH, hxW⟩, rfl⟩
      refine ⟨(hgraph _ (hcyl x hxW)).2 (by simpa [G] using hxH), (hW₁ _).2 ?_⟩
      rwa [G.apply_symm_apply]
    · rintro ⟨hyΩ, hyW₁⟩
      have hz : y ∈ normalCylinder a b := by simpa using hcyl (G y) ((hW₁ y).1 hyW₁)
      refine ⟨G y, ⟨?_, (hW₁ y).1 hyW₁⟩, G.symm_apply_apply y⟩
      simpa [G] using (hgraph _ hz).1 hyΩ

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Flattening a `Cᵏ` boundary graph.** Let `k ≥ 1`, and suppose that inside the normal
cylinder of radius `b` and half-height `a`, in rigid coordinates `e` centred at a boundary point
`e.symm 0`, the set `Ω` is the region above the graph of a `Cᵏ` function `γ` with `γ 0 = 0`. Let
`Φ = e⁻¹ ∘ G⁻¹ ∘ e` and `Ψ = e⁻¹ ∘ G ∘ e`, where `G` is graph flattening by `γ`; they are mutually
inverse. Then there are an open convex set `U'`, an open neighbourhood `U` of `e.symm 0` and a
constant `L` such that `Φ` is a change of variables of order `k` from `U'` into `U` and `Ψ` one
from `U` into `U'`, both with Jacobian determinant one, and `Φ` maps the part of `U'` in the
half-space `0 < (e x).fst` onto `Ω ∩ U`. -/
theorem exists_isChangeOfVariables_of_contDiff {Omega : Set F}
    {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {k : ℕ} {a b : ℝ} (hk : 1 ≤ k) (ha : 0 < a)
    (hb : 0 < b) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ k γ)
    (hgraph : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ γ z.snd < z.fst)) :
    ∃ (U' U : Opens F) (L : ℝ), e.symm 0 ∈ U ∧ Convex ℝ (U' : Set F) ∧
      Wkp.IsChangeOfVariables k U' U (e.symm ∘ (graphFlattening γ hγ.continuous).symm ∘ e) L 1 ∧
      Wkp.IsChangeOfVariables k U U' (e.symm ∘ graphFlattening γ hγ.continuous ∘ e) L 1 ∧
      (e.symm ∘ (graphFlattening γ hγ.continuous).symm ∘ e) ''
        ({x | 0 < (e x).fst} ∩ U') = Omega ∩ U := by
  set G := graphFlattening γ hγ.continuous
  obtain ⟨W, W₁, L, -, hW0, hWc, hΦG, hΨG, himage, -⟩ :=
    exists_isChangeOfVariables_graphFlattening_of_contDiff (Omega := e.symm ⁻¹' Omega) hk ha hb
      hγ0 hγ hgraph
  -- Pull everything back to `F` along the rigid coordinates.
  let U' : Opens F := ⟨e ⁻¹' W, W.isOpen.preimage e.continuous⟩
  let U : Opens F := ⟨e ⁻¹' W₁, W₁.isOpen.preimage e.continuous⟩
  have hU'mem (x : F) : x ∈ (U' : Set F) ↔ e x ∈ (W : Set _) := Iff.rfl
  have hUmem (x : F) : x ∈ (U : Set F) ↔ e x ∈ (W₁ : Set _) := Iff.rfl
  have hUe : MapsTo e.symm (W₁ : Set _) (U : Set F) := fun x hx ↦ by
    rwa [hUmem, e.apply_symm_apply]
  have hU'e : MapsTo e.symm (W : Set _) (U' : Set F) := fun x hx ↦ by
    rwa [hU'mem, e.apply_symm_apply]
  refine ⟨U', U, L, ?_, hWc.affine_preimage e.toAffineEquiv.toAffineMap,
    hΦG.conj e (fun _ hx ↦ hx) hUe, hΨG.conj e (fun _ hx ↦ hx) hU'e, ?_⟩
  · -- The boundary point is flattened to the origin, which lies in `W`.
    have h0 : G.symm 0 = 0 := by simp [G, hγ0]
    exact hUe (h0 ▸ hΦG.mapsTo hW0)
  · -- `e` carries the half-space part of `U'` to that of `W`, which `G⁻¹` maps onto `Ω ∩ W₁`.
    have hpre : {x | 0 < (e x).fst} ∩ (U' : Set F) = e ⁻¹' ({x | 0 < x.fst} ∩ W) := rfl
    rw [hpre, image_comp, image_comp, e.surjective.image_preimage, himage, image_preimage_inter,
      image_eq_preimage_of_inverse e.apply_symm_apply e.symm_apply_apply]
    rfl

/-- The flattening chart of `TauCeti.exists_isChangeOfVariables_normalHalfSpace_of_contDiff`,
together with a ball of `E` about `0` containing the tangential coordinates of the points of `U'`
and of the images under `e` of the points of `U`. On that ball the derivatives of `γ` control those
of the chart. -/
private theorem exists_isChangeOfVariables_normalHalfSpace_of_contDiff_of_mem_ball
    {Omega : Set (WithLp 2 (ℝ × E))} {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ}
    {k : ℕ} {a b : ℝ} (hk : 1 ≤ k) (ha : 0 < a) (hb : 0 < b) (hγ0 : γ 0 = 0)
    (hγ : ContDiff ℝ k γ)
    (hgraph : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ γ z.snd < z.fst)) :
    ∃ (U' U : Opens (WithLp 2 (ℝ × E))) (L ρ : ℝ), 0 ∈ U' ∧
      Convex ℝ (U' : Set (WithLp 2 (ℝ × E))) ∧
      Wkp.IsChangeOfVariables k U' U (e.symm ∘ (graphFlattening γ hγ.continuous).symm) L 1 ∧
      Wkp.IsChangeOfVariables k U U' (graphFlattening γ hγ.continuous ∘ e) L 1 ∧
      (e.symm ∘ (graphFlattening γ hγ.continuous).symm) ''
        ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) ∩ U') = Omega ∩ U ∧
      (∀ x ∈ (U' : Set (WithLp 2 (ℝ × E))), x.snd ∈ ball (0 : E) ρ) ∧
      ∀ x ∈ (U : Set (WithLp 2 (ℝ × E))), (e x).snd ∈ ball (0 : E) ρ := by
  set G := graphFlattening γ hγ.continuous
  obtain ⟨W, W₁, L, ρ, hW0, hWc, hΦG, hΨG, himage, hWρ, hW₁ρ⟩ :=
    exists_isChangeOfVariables_graphFlattening_of_contDiff (Omega := e.symm ⁻¹' Omega) hk ha hb
      hγ0 hγ hgraph
  -- The curved side is `U = e⁻¹(W₁)`; `W` stays in standard position.
  let U : Opens (WithLp 2 (ℝ × E)) := ⟨e ⁻¹' W₁, W₁.isOpen.preimage e.continuous⟩
  let W' : Opens (WithLp 2 (ℝ × E)) := ⟨e ⁻¹' W, W.isOpen.preimage e.continuous⟩
  have hUe : MapsTo e.symm (W₁ : Set _) (U : Set _) := fun x hx ↦ by
    simpa only [U, SetLike.mem_coe, Opens.mem_mk, mem_preimage, e.apply_symm_apply] using hx
  have hW'e : MapsTo e.symm (W : Set _) (W' : Set _) := fun x hx ↦ by
    simpa only [W', SetLike.mem_coe, Opens.mem_mk, mem_preimage, e.apply_symm_apply] using hx
  -- `G ∘ e = e ∘ (e⁻¹ ∘ G ∘ e)`, the conjugate of `G` followed by `e`.
  have hΨe : e ∘ (e.symm ∘ G ∘ e) = G ∘ e := by
    funext x
    simp
  refine ⟨W, U, L, ρ, hW0, hWc, hΦG.affineIsometryEquiv_comp e.symm hUe,
    hΨe ▸ (hΨG.conj e (fun _ hx ↦ hx) hW'e).affineIsometryEquiv_comp e fun _ hx ↦ hx, ?_, hWρ,
    fun x hx ↦ hW₁ρ (e x) hx⟩
  -- `G⁻¹` maps the half-space part of `W` onto `e⁻¹' Ω ∩ W₁`, which `e⁻¹` carries to `Ω ∩ U`.
  rw [coe_normalHalfSpace, image_comp, himage, image_preimage_inter,
    image_eq_preimage_of_inverse e.apply_symm_apply e.symm_apply_apply]
  rfl

/-- **Flattening a `Cᵏ` boundary graph onto the normal half-space.** Let `k ≥ 1`, and suppose that
inside the normal cylinder of radius `b` and half-height `a`, in rigid coordinates `e` of `ℝ × E`
centred at a boundary point `e.symm 0`, the set `Ω` is the region above the graph of a `Cᵏ`
function `γ` with `γ 0 = 0`. Let `G` be graph flattening by `γ`. Then there are an open convex
neighbourhood `U'` of `0`, an open set `U` and a constant `L` such that `e⁻¹ ∘ G⁻¹` is a change of
variables of order `k` from `U'` into `U` and its inverse `G ∘ e` one from `U` into `U'`, both with
Jacobian determinant one, and `e⁻¹ ∘ G⁻¹` maps the part of `U'` in the normal half-space
`{0 < x.fst}` onto `Ω ∩ U`. Unlike `TauCeti.exists_isChangeOfVariables_of_contDiff`, the flat side
is the half-space in standard position, not its image under `e⁻¹`. -/
theorem exists_isChangeOfVariables_normalHalfSpace_of_contDiff
    {Omega : Set (WithLp 2 (ℝ × E))} {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ}
    {k : ℕ} {a b : ℝ} (hk : 1 ≤ k) (ha : 0 < a) (hb : 0 < b) (hγ0 : γ 0 = 0)
    (hγ : ContDiff ℝ k γ)
    (hgraph : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ γ z.snd < z.fst)) :
    ∃ (U' U : Opens (WithLp 2 (ℝ × E))) (L : ℝ), 0 ∈ U' ∧
      Convex ℝ (U' : Set (WithLp 2 (ℝ × E))) ∧
      Wkp.IsChangeOfVariables k U' U (e.symm ∘ (graphFlattening γ hγ.continuous).symm) L 1 ∧
      Wkp.IsChangeOfVariables k U U' (graphFlattening γ hγ.continuous ∘ e) L 1 ∧
      (e.symm ∘ (graphFlattening γ hγ.continuous).symm) ''
        ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) ∩ U') = Omega ∩ U := by
  obtain ⟨U', U, L, -, h0, hconv, hΦ, hΨ, himage, -⟩ :=
    exists_isChangeOfVariables_normalHalfSpace_of_contDiff_of_mem_ball hk ha hb hγ0 hγ hgraph
  exact ⟨U', U, L, h0, hconv, hΦ, hΨ, himage⟩

/-- **Flattening a `C^{1,1}` boundary graph onto the normal half-space.** Let `a, b > 0`, and
suppose that inside the normal cylinder of radius `b` and half-height `a`, in rigid coordinates `e`
of `ℝ × E` centred at a boundary point `e.symm 0`, the set `Ω` is the region above the graph of a
differentiable function `γ` with `γ 0 = 0` whose derivative is locally Lipschitz. Let `G` be graph
flattening by `γ`. Then there are an open convex neighbourhood `U'` of `0`, an open set `U` and
constants `L` and `M` such that `e⁻¹ ∘ G⁻¹` is a change of variables of order one from `U'` into
`U` and its inverse `G ∘ e` one from `U` into `U'`, both with Jacobian determinant one, their
derivatives are `M`-Lipschitz on `U'` and on `U` respectively, and `e⁻¹ ∘ G⁻¹` maps the part of
`U'` in the normal half-space `{0 < x.fst}` onto `Ω ∩ U`.

A `C^{1,1}` height need not have a second derivative, so these charts need not be changes of
variables of order two. Their Lipschitz derivatives are what precomposition on `W^{2,p}` asks for
(`TauCeti.Wkp.compOfLipschitzFDerivL`). -/
theorem exists_isChangeOfVariables_normalHalfSpace_of_locallyLipschitz_fderiv
    {Omega : Set (WithLp 2 (ℝ × E))} {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ0 : γ 0 = 0) (hγ : Differentiable ℝ γ)
    (hDγ : LocallyLipschitz (fderiv ℝ γ))
    (hgraph : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ γ z.snd < z.fst)) :
    ∃ (U' U : Opens (WithLp 2 (ℝ × E))) (L : ℝ) (M : ℝ≥0), 0 ∈ U' ∧
      Convex ℝ (U' : Set (WithLp 2 (ℝ × E))) ∧
      Wkp.IsChangeOfVariables 1 U' U (e.symm ∘ (graphFlattening γ hγ.continuous).symm) L 1 ∧
      Wkp.IsChangeOfVariables 1 U U' (graphFlattening γ hγ.continuous ∘ e) L 1 ∧
      LipschitzOnWith M (fderiv ℝ (e.symm ∘ (graphFlattening γ hγ.continuous).symm)) U' ∧
      LipschitzOnWith M (fderiv ℝ (graphFlattening γ hγ.continuous ∘ e)) U ∧
      (e.symm ∘ (graphFlattening γ hγ.continuous).symm) ''
        ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) ∩ U') = Omega ∩ U := by
  have hγ1 : ContDiff ℝ 1 γ := contDiff_one_iff_fderiv.2 ⟨hγ, hDγ.continuous⟩
  obtain ⟨U', U, L, ρ, h0, hconv, hΦ, hΨ, himage, hU'ρ, hUρ⟩ :=
    exists_isChangeOfVariables_normalHalfSpace_of_contDiff_of_mem_ball le_rfl ha hb hγ0 hγ1 hgraph
  set G := graphFlattening γ hγ.continuous
  -- `Dγ` is Lipschitz on the compact ball `closedBall 0 ρ`, hence so are `DG` and `DG⁻¹` above it.
  obtain ⟨M, hM⟩ := hDγ.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) ρ)
  have hMρ := holderOnWith_one.2 (hM.mono ball_subset_closedBall)
  have hG := holderOnWith_fderiv_graphFlattening hγ.continuous (fun y _ ↦ hγ y) hMρ
  have hGs := holderOnWith_fderiv_graphFlattening_symm hγ.continuous (fun y _ ↦ hγ y) hMρ
  -- The rigid coordinates `e` do not change the Lipschitz constants.
  have hΦM := AffineIsometry.holderOnWith_fderiv_comp_comp (s := (U' : Set _))
    (t := {x | x.snd ∈ ball (0 : E) ρ}) AffineIsometry.id e.symm.toAffineIsometry
    (fun x hx ↦ hU'ρ x hx)
    (fun y _ ↦ ((contDiff_graphFlattening_symm hγ1).differentiable one_ne_zero y)) hGs
  have hΨM := AffineIsometry.holderOnWith_fderiv_comp_comp (s := (U : Set _))
    (t := {x | x.snd ∈ ball (0 : E) ρ}) e.toAffineIsometry AffineIsometry.id
    (fun x hx ↦ hUρ x hx) (fun y _ ↦ ((contDiff_graphFlattening hγ1).differentiable one_ne_zero y))
    hG
  rw [AffineIsometry.coe_id, AffineIsometryEquiv.coe_toAffineIsometry, Function.comp_id]
    at hΦM
  rw [AffineIsometry.coe_id, AffineIsometryEquiv.coe_toAffineIsometry, Function.id_comp] at hΨM
  exact ⟨U', U, L, M, h0, hconv, hΦ, hΨ, holderOnWith_one.1 hΦM, holderOnWith_one.1 hΨM, himage⟩

omit [FiniteDimensional ℝ E] in
/-- **Flattening a boundary graph.** Let `F` be finite-dimensional, and suppose that in rigid
coordinates `e : F ≃ ℝ × E` centred at `x₀ = e⁻¹ 0`, inside the normal cylinder of half-height
`h₀` and radius `r₀`, `Ω` is the region above the graph of a `Cᵏ` function `γ`, `k ≥ 1`, with
`γ 0 = 0`. Let `G` be the graph flattening of `γ`. Then `Φ = e⁻¹ ∘ G⁻¹ ∘ e` and
`Ψ = e⁻¹ ∘ G ∘ e` are mutually inverse changes of variables of order `k` between open sets
`U' ∋ x₀` and `U`, with Jacobian determinants at least one in absolute value; `Φ` fixes `x₀` and
maps the part of `U'` in a half-space `H`, whose closure contains `x₀`, onto `Ω ∩ U`. -/
theorem exists_isChangeOfVariables_halfSpace_of_contDiff_graph [FiniteDimensional ℝ F]
    {Omega : Set F} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ}
    {h₀ r₀ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hh₀ : 0 < h₀) (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0)
    (hγ : ContDiff ℝ k γ)
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst)) :
    ∃ (U' U : Opens F) (L : ℝ) (ν : F) (c₀ : ℝ),
      Wkp.IsChangeOfVariables k U' U (e.symm ∘ (graphFlattening γ hγ.continuous).symm ∘ e) L 1 ∧
      Wkp.IsChangeOfVariables k U U' (e.symm ∘ graphFlattening γ hγ.continuous ∘ e) L 1 ∧
      ν ≠ 0 ∧ (e.symm ∘ (graphFlattening γ hγ.continuous).symm ∘ e) ''
        ({x | c₀ < ⟪x, ν⟫_ℝ} ∩ U') = Omega ∩ U ∧ e.symm 0 ∈ U' ∧
      e.symm 0 ∈ closure {x | c₀ < ⟪x, ν⟫_ℝ} ∧
      (e.symm ∘ (graphFlattening γ hγ.continuous).symm ∘ e) (e.symm 0) = e.symm 0 := by
  -- `E` is finite-dimensional, being a factor of `ℝ × E ≃ F`.
  have : FiniteDimensional ℝ (WithLp 2 (ℝ × E)) :=
    e.linearIsometryEquiv.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ E := Module.Finite.of_surjective (WithLp.sndₗ 2 ℝ ℝ E)
    fun y => ⟨WithLp.toLp 2 (0, y), rfl⟩
  obtain ⟨U', U, L, hx₀U, -, hΦ, hΨ, himage⟩ :=
    exists_isChangeOfVariables_of_contDiff hk hh₀ hr₀ hγ0 hγ hgraph
  set G := graphFlattening γ hγ.continuous
  -- `Ψ` fixes `x₀`, hence so does its inverse `Φ`.
  have hΨx₀ : (e.symm ∘ G ∘ e) (e.symm 0) = e.symm 0 := by simp [G, hγ0]
  have hΦx₀ : (e.symm ∘ G.symm ∘ e) (e.symm 0) = e.symm 0 := by
    conv_lhs => rw [← hΨx₀]
    simp
  -- In rigid coordinates the flat side is the half-space `{-(e 0).fst < ⟪x, ν⟫}`.
  set ν := e.linearIsometryEquiv.symm (WithLp.toLp 2 (1, 0))
  have hHν (x : F) : 0 < (e x).fst ↔ -(e 0).fst < ⟪x, ν⟫_ℝ := by
    rw [e.fst_apply_eq_inner_add]
    constructor <;> intro h <;> linarith
  have hH : {x | 0 < (e x).fst} = {x | -(e 0).fst < ⟪x, ν⟫_ℝ} := Set.ext hHν
  refine ⟨U', U, L, ν, -(e 0).fst, hΦ, hΨ, by simp [ν], hH ▸ himage,
    hΨx₀ ▸ hΨ.mapsTo hx₀U, ?_, hΦx₀⟩
  -- `x₀` is a limit of the points `e⁻¹ (t, 0)`, `t > 0`, of the flat side.
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨e.symm (WithLp.toLp 2 (ε / 2, 0)), ?_, ?_⟩
  · exact (hHν _).1 (by simpa using half_pos hε)
  · rw [dist_comm, e.symm.dist_map, dist_zero_right]
    simpa [WithLp.prod_norm_eq_of_L2, abs_of_pos hε] using half_lt_self hε

omit [FiniteDimensional ℝ E] in
/-- **The flattening chart is a homeomorphism.** For rigid coordinates `e : F ≃ ℝ × E` and the
graph flattening `G` of a continuous `γ`, the maps `Φ = e⁻¹ ∘ G⁻¹ ∘ e` and `Ψ = e⁻¹ ∘ G ∘ e` of
`TauCeti.exists_isChangeOfVariables_halfSpace_of_contDiff_graph` are mutually inverse and
continuous. -/
theorem leftInverse_and_continuous_graphFlattening_conj (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    {γ : E → ℝ} (hγ : Continuous γ) :
    Function.LeftInverse (e.symm ∘ graphFlattening γ hγ ∘ e)
        (e.symm ∘ (graphFlattening γ hγ).symm ∘ e) ∧
      Function.RightInverse (e.symm ∘ graphFlattening γ hγ ∘ e)
        (e.symm ∘ (graphFlattening γ hγ).symm ∘ e) ∧
      Continuous (e.symm ∘ (graphFlattening γ hγ).symm ∘ e) ∧
      Continuous (e.symm ∘ graphFlattening γ hγ ∘ e) :=
  ⟨fun x => by simp only [Function.comp_apply, e.apply_symm_apply, Homeomorph.apply_symm_apply,
      e.symm_apply_apply],
    fun y => by simp only [Function.comp_apply, e.apply_symm_apply, Homeomorph.symm_apply_apply,
      e.symm_apply_apply],
    e.symm.continuous.comp ((graphFlattening γ hγ).symm.continuous.comp e.continuous),
    e.symm.continuous.comp ((graphFlattening γ hγ).continuous.comp e.continuous)⟩

omit [FiniteDimensional ℝ E] in
/-- **Flattening a `C^{1,1}` graph has a locally Lipschitz derivative.** If `γ` is differentiable
with locally Lipschitz derivative, the graph flattening `G` of `γ`, conjugated by rigid
coordinates `e : F ≃ ℝ × E`, has a locally Lipschitz derivative. This is the map
`Ψ = e⁻¹ ∘ G ∘ e` of `TauCeti.exists_isChangeOfVariables_halfSpace_of_contDiff_graph`, which
straightens the boundary of a domain above the graph of `γ`; a `C^{1,1}` height need not have a
second derivative, so `Ψ` need not be a change of variables of order two. -/
theorem locallyLipschitz_fderiv_graphFlattening_conj [FiniteDimensional ℝ F]
    {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} (hγ : Differentiable ℝ γ)
    (hDγ : LocallyLipschitz (fderiv ℝ γ)) :
    LocallyLipschitz (fderiv ℝ (e.symm ∘ graphFlattening γ hγ.continuous ∘ e)) := by
  -- `E` is finite-dimensional, being a factor of `ℝ × E ≃ F`.
  have : FiniteDimensional ℝ (WithLp 2 (ℝ × E)) :=
    e.linearIsometryEquiv.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ E := Module.Finite.of_surjective (WithLp.sndₗ 2 ℝ ℝ E)
    fun y => ⟨WithLp.toLp 2 (0, y), rfl⟩
  intro x
  -- `Dγ` is Lipschitz on the closed unit ball about the tangential coordinate of `e x`, hence so
  -- is the derivative of `G` above that ball.
  obtain ⟨M, hM⟩ := hDγ.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (e x).snd 1)
  have h := AffineIsometry.holderOnWith_fderiv_comp_comp
    (s := e ⁻¹' {z | z.snd ∈ closedBall (e x).snd 1}) e.toAffineIsometry e.symm.toAffineIsometry
    (fun _ hz ↦ hz)
    (fun y _ ↦ (hasFDerivAt_graphFlattening hγ.continuous (hγ y.snd).hasFDerivAt).differentiableAt)
    (holderOnWith_fderiv_graphFlattening hγ.continuous (fun y _ ↦ hγ y) (holderOnWith_one.2 hM))
  rw [AffineIsometryEquiv.coe_toAffineIsometry, AffineIsometryEquiv.coe_toAffineIsometry] at h
  exact ⟨M, _, e.continuous.continuousAt.preimage_mem_nhds
    ((WithLp.continuous_snd 2 ℝ E).continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ one_pos)),
    holderOnWith_one.1 h⟩

/-- **A flattening chart on the closed half-space.** If `Φ` is continuous on an open set `U'` and
maps the part of `U'` in the open half-space `{c₀ < ⟪y, ν⟫}` onto `Ω ∩ U`, then it maps the part
of `U'` in the closed half-space `{c₀ ≤ ⟪y, ν⟫}` into the closure of `Ω`. -/
theorem mapsTo_closure_of_image_eq {Omega U U' : Set F} {Φ : F → F} {ν : F} {c₀ : ℝ}
    (hν : ν ≠ 0) (hU' : IsOpen U') (hΦc : ContinuousOn Φ U')
    (himage : Φ '' ({y | c₀ < ⟪y, ν⟫_ℝ} ∩ U') = Omega ∩ U) :
    MapsTo Φ ({y | c₀ ≤ ⟪y, ν⟫_ℝ} ∩ U') (closure Omega) := fun y hy => by
  have h := mem_closure_image (hΦc.continuousAt (hU'.mem_nhds hy.2))
    (mem_closure_setOf_lt_inner_inter hν hy.1 hU' hy.2)
  rw [himage] at h
  exact closure_mono inter_subset_left h

/-- **The inverse of a flattening chart on the closure of the domain.** If `Φ` maps the part of
`U'` in the open half-space `{c₀ < ⟪y, ν⟫}` onto `Ω ∩ U`, with `U` open, and `Ψ` is continuous on
`U` and `Ψ (Φ y) = y` for `y` in the part of `U'` in the open half-space, then `Ψ` maps
`closure Ω ∩ U` into the closed half-space `{c₀ ≤ ⟪y, ν⟫}`. -/
theorem mapsTo_setOf_le_inner_of_image_eq {Omega U U' : Set F} {Φ Ψ : F → F} {ν : F} {c₀ : ℝ}
    (hU : IsOpen U) (hΨc : ContinuousOn Ψ U) (hΨΦ : LeftInvOn Ψ Φ ({y | c₀ < ⟪y, ν⟫_ℝ} ∩ U'))
    (himage : Φ '' ({y | c₀ < ⟪y, ν⟫_ℝ} ∩ U') = Omega ∩ U) :
    MapsTo Ψ (closure Omega ∩ U) {y | c₀ ≤ ⟪y, ν⟫_ℝ} := fun x hx => by
  have hx' : x ∈ closure (Omega ∩ U) := by
    rw [inter_comm]
    exact hU.inter_closure ⟨hx.2, hx.1⟩
  rw [← himage] at hx'
  have hΨim : Ψ '' (Φ '' ({y | c₀ < ⟪y, ν⟫_ℝ} ∩ U')) ⊆ {y | c₀ ≤ ⟪y, ν⟫_ℝ} := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [hΨΦ hy, mem_ofPred_eq]
    rw [mem_inter_iff, mem_ofPred_eq] at hy
    exact hy.1.le
  exact closure_minimal hΨim (isClosed_le continuous_const (continuous_id.inner continuous_const))
    (mem_closure_image (hΨc.continuousAt (hU.mem_nhds hx.2)) hx')

/-- **A flattening chart on a piece of its domain.** Let `Φ` be a change of variables of order
`k` from `U'` into `U` and `Ψ` one of order `k'` from `U` into `U'`, inverse to each other, such
that `Φ` maps the part of `U'` in an open set `H` onto `Ω ∩ U`. For an open `B ⊆ U'`, the open set
`V = U ∩ Ψ⁻¹ B` makes `Φ` a change of variables from `B` into `V` and from `H ∩ B` into `Ω ∩ V`,
and `Ψ` one from `Ω ∩ V` into `H ∩ B`, each with its own order and constants. The maps are inverse
to each other on `B` and `V`, and `Φ` maps `H ∩ B` onto `Ω ∩ V`. -/
theorem exists_isChangeOfVariables_inf_of_image_eq {k k' : ℕ} {L L' c c' : ℝ}
    {Ω U' U H B : Opens F} {Φ Ψ : F → F} (hΦ : Wkp.IsChangeOfVariables k U' U Φ L c)
    (hΨ : Wkp.IsChangeOfVariables k' U U' Ψ L' c') (hΨΦ : LeftInvOn Ψ Φ U')
    (hΦΨ : RightInvOn Ψ Φ U) (himage : Φ '' ((H : Set F) ∩ U') = (Ω : Set F) ∩ U)
    (hBU' : (B : Set F) ⊆ U') :
    ∃ V : Opens F, (V : Set F) = (U : Set F) ∩ Ψ ⁻¹' B ∧ Wkp.IsChangeOfVariables k B V Φ L c ∧
      Wkp.IsChangeOfVariables k (H ⊓ B) (Ω ⊓ V) Φ L c ∧
      Wkp.IsChangeOfVariables k' (Ω ⊓ V) (H ⊓ B) Ψ L' c' ∧ LeftInvOn Ψ Φ B ∧
      RightInvOn Ψ Φ V ∧ Φ '' ((H : Set F) ∩ B) = (Ω : Set F) ∩ V := by
  -- The half-space maps of the full chart, at the common order `0`.
  have hHU := (hΦ.mono k.zero_le).inf_of_image_eq (hΨ.mono k'.zero_le) hΨΦ himage
  let V : Opens F :=
    ⟨U ∩ Ψ ⁻¹' B, hΨ.differentiableOn.continuousOn.isOpen_inter_preimage U.isOpen B.isOpen⟩
  have hΦB : MapsTo Φ B V := fun y hy =>
    ⟨hΦ.mapsTo (hBU' hy), by rw [mem_preimage, hΨΦ (hBU' hy)]; exact hy⟩
  have hΦH : MapsTo Φ (H ⊓ B : Opens F) (Ω ⊓ V : Opens F) := fun y hy =>
    ⟨(hHU.1.mapsTo ⟨hy.1, hBU' hy.2⟩).1, hΦB hy.2⟩
  have hΨH : MapsTo Ψ (Ω ⊓ V : Opens F) (H ⊓ B : Opens F) := fun x hx =>
    ⟨(hHU.2.mapsTo ⟨hx.1, hx.2.1⟩).1, hx.2.2⟩
  have hΦΨV : RightInvOn Ψ Φ V := hΦΨ.mono fun x hx => hx.1
  exact ⟨V, rfl, hΦ.mono_set hBU' hΦB, hΦ.mono_set (fun y hy => hBU' hy.2) hΦH,
    hΨ.mono_set (fun x hx => hx.2.1) hΨH, hΨΦ.mono hBU', hΦΨV,
    hΦH.image_subset.antisymm fun x hx => ⟨Ψ x, hΨH hx, hΦΨV hx.2⟩⟩

end TauCeti
