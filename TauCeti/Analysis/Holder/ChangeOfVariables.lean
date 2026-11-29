/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Jet.Bounds
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.Normed.Operator.Bilinear

/-!
# Hölder continuous second derivatives under a smooth change of variables

Let `g` be `C²` on a bounded convex open set `t` with `α`-Hölder second derivative there, and let
`τ` and `c` be `C³` on a neighbourhood of the closure of a bounded convex open set `s`, with
`τ` mapping `s` into `t`. This file proves that the second derivative of `x ↦ c x • g (τ x)` is
`α`-Hölder on all of `s`, for `α ≤ 1`
(`TauCeti.exists_holderOnWith_iteratedFDeriv_two_smul_comp`). The Hölder bound holds on the
whole of `s`, not only on balls inside it, so it reaches the frontier of `s`: this is how a
`C^{2,α}` estimate up to a boundary is carried along a change of variables which is smooth up to
the boundary, such as an inversion in a sphere followed by a Kelvin factor.

The argument is the second-order chain rule
`D²(g ∘ τ)(x) = D²g(τ x)(Dτ x, Dτ x) + Dg(τ x) ∘ D²τ(x)` (`TauCeti.fderiv_fderiv_comp_apply`).
On the convex bounded set `t`, the Hölder second derivative of `g` is bounded, so `Dg` and `g` are
Lipschitz and bounded there. On the compact closure of `s` the derivatives of `τ` and `c` through
order three are bounded, so their derivatives through order two are Lipschitz on the convex set
`s`, and `τ` maps `s` into `t` in a Lipschitz way. Each term of the chain rule is then a bounded
bilinear expression in Hölder factors (`ContinuousLinearMap.holderOnWith_bilinearComp`,
`ContinuousLinearMap.holderOnWith_comp₂`), and the Leibniz rule
(`TauCeti.holderOnWith_iteratedFDeriv_smul`) multiplies by `c`.

## Main declarations

* `TauCeti.exists_bounds_and_holderOnWith_iteratedFDeriv_two_comp`: `g ∘ τ` and its first two
  derivatives are bounded on `s`, and its second derivative is `α`-Hölder on `s`.
* `TauCeti.exists_holderOnWith_iteratedFDeriv_two_smul_comp`: the same for `c • (g ∘ τ)`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.2, where the `C^{2,α}` norms on a domain are compared along a `C^{2,α}` change of
  variables.
-/

public section

open Set Metric
open scoped NNReal

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- On a bounded convex open set where `g` is `C²` with `α`-Hölder second derivative, `g` and its
first two derivatives are bounded by one constant. -/
private theorem exists_norm_iteratedFDeriv_le_of_holderOnWith {g : F → G} {t : Set F}
    {α K : ℝ≥0} (ht : IsOpen t) (htc : Convex ℝ t) (htb : Bornology.IsBounded t)
    (hg : ContDiffOn ℝ 2 g t) (hgH : HolderOnWith K α (iteratedFDeriv ℝ 2 g) t) :
    ∃ M : ℝ≥0, ∀ i ≤ 2, ∀ y ∈ t, ‖iteratedFDeriv ℝ i g y‖ ≤ M := by
  -- A bound for the `i`-th derivative is a bounded image.
  have hb {i : ℕ} (h : Bornology.IsBounded (iteratedFDeriv ℝ i g '' t)) :
      ∃ M : ℝ≥0, ∀ y ∈ t, ‖iteratedFDeriv ℝ i g y‖ ≤ M := by
    obtain ⟨C, hC⟩ := h.exists_norm_le
    exact ⟨C.toNNReal, fun y hy ↦ (hC _ (mem_image_of_mem _ hy)).trans (Real.le_coe_toNNReal _)⟩
  obtain ⟨M₂, hM₂⟩ := hb (hgH.isBounded_image htb)
  obtain ⟨M₁, hM₁⟩ := hb ((hg.lipschitzOnWith_iteratedFDeriv ht htc (j := 1) (by norm_num)
    hM₂).holderOnWith.isBounded_image htb)
  obtain ⟨M₀, hM₀⟩ := hb ((hg.lipschitzOnWith_iteratedFDeriv ht htc (j := 0) (by norm_num)
    hM₁).holderOnWith.isBounded_image htb)
  refine ⟨M₀ + M₁ + M₂, fun i hi y hy ↦ ?_⟩
  interval_cases i
  · exact (hM₀ y hy).trans (by push_cast; linarith [M₁.coe_nonneg, M₂.coe_nonneg])
  · exact (hM₁ y hy).trans (by push_cast; linarith [M₀.coe_nonneg, M₂.coe_nonneg])
  · exact (hM₂ y hy).trans (by push_cast; linarith [M₀.coe_nonneg, M₁.coe_nonneg])

/-- The second-order chain rule, as an identity of bilinear maps:
`D²(g ∘ τ)(x) = D²g(τ x)(Dτ x, Dτ x) + Dg(τ x) ∘ D²τ(x)`. -/
private theorem fderiv_fderiv_comp_eq {τ : E → F} {g : F → G} {x : E}
    (hg : ContDiffAt ℝ 2 g (τ x)) (hτ : ContDiffAt ℝ 2 τ x) :
    fderiv ℝ (fderiv ℝ (g ∘ τ)) x =
      (fderiv ℝ (fderiv ℝ g) (τ x)).bilinearComp (fderiv ℝ τ x) (fderiv ℝ τ x) +
        (ContinuousLinearMap.compL ℝ E F G (fderiv ℝ g (τ x))).comp (fderiv ℝ (fderiv ℝ τ) x) := by
  ext v w
  rw [fderiv_fderiv_comp_apply hg hτ]
  simp

/-- Postcomposition `b ↦ a ∘ b` with `a` has norm at most `‖a‖`. -/
private theorem norm_compL_apply_le (a : F →L[ℝ] G) :
    ‖ContinuousLinearMap.compL ℝ E F G a‖ ≤ ‖a‖ :=
  (ContinuousLinearMap.le_of_opNorm_le _ (ContinuousLinearMap.norm_compL_le ℝ E F G) a).trans
    (by rw [one_mul])

/-- The bounds on the derivatives of `g ∘ τ` through order two, from the bounds `Mg` on those of
`g` along `τ` and `Mτ` on those of `τ`. -/
private theorem norm_iteratedFDeriv_comp_le {s : Set E} {t : Set F} {τ : E → F} {g : F → G}
    {Mg Mτ : ℝ≥0} (hs : IsOpen s) (ht : IsOpen t) (hτ : ContDiffOn ℝ 3 τ s)
    (hg : ContDiffOn ℝ 2 g t) (hst : MapsTo τ s t)
    (hMg : ∀ i ≤ 2, ∀ y ∈ t, ‖iteratedFDeriv ℝ i g y‖ ≤ Mg)
    (hMτ : ∀ i ≤ 3, ∀ x ∈ s, ‖iteratedFDeriv ℝ i τ x‖ ≤ Mτ) :
    ∀ i ≤ 2, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ i (g ∘ τ) x‖ ≤ ((Mg + Mg * Mτ + (Mg * Mτ * Mτ + Mg * Mτ) : ℝ≥0) : ℝ) := by
  intro i hi x hx
  have hcdτ : ContDiffAt ℝ 2 τ x := (hτ.contDiffAt (hs.mem_nhds hx)).of_le (by norm_num)
  have hcdg : ContDiffAt ℝ 2 g (τ x) := hg.contDiffAt (ht.mem_nhds (hst hx))
  have hDτ : ‖fderiv ℝ τ x‖ ≤ Mτ := by
    rw [← norm_iteratedFDeriv_one]; exact hMτ 1 (by norm_num) x hx
  have hDg : ‖fderiv ℝ g (τ x)‖ ≤ Mg := by
    rw [← norm_iteratedFDeriv_one]; exact hMg 1 (by norm_num) _ (hst hx)
  have h3 : (0 : ℝ) ≤ Mg * Mτ * Mτ := by positivity
  have h4 : (0 : ℝ) ≤ Mg * Mτ := by positivity
  interval_cases i
  · -- The value.
    have h0 := hMg 0 (by norm_num) _ (hst hx)
    rw [norm_iteratedFDeriv_zero] at h0 ⊢
    rw [Function.comp_apply]
    push_cast
    linarith
  · -- The first derivative.
    rw [norm_iteratedFDeriv_one, fderiv_comp x (hcdg.differentiableAt (by norm_num))
      (hcdτ.differentiableAt (by norm_num))]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul hDg hDτ (norm_nonneg _) Mg.coe_nonneg
    push_cast
    linarith [Mg.coe_nonneg]
  · -- The second derivative, by the second-order chain rule.
    have hD2τ : ‖fderiv ℝ (fderiv ℝ τ) x‖ ≤ Mτ := by
      rw [norm_fderiv_fderiv]; exact hMτ 2 (by norm_num) x hx
    have hD2g : ‖fderiv ℝ (fderiv ℝ g) (τ x)‖ ≤ Mg := by
      rw [norm_fderiv_fderiv]; exact hMg 2 (by norm_num) _ (hst hx)
    rw [← norm_fderiv_fderiv, fderiv_fderiv_comp_eq hcdg hcdτ]
    refine (norm_add_le (E := E →L[ℝ] E →L[ℝ] G) _ _).trans ?_
    have h1 := (ContinuousLinearMap.norm_bilinearComp_le _ _ _).trans
      (mul_le_mul (mul_le_mul hD2g hDτ (norm_nonneg _) Mg.coe_nonneg) hDτ (norm_nonneg _)
        (by positivity))
    have h2 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((norm_compL_apply_le _).trans hDg) hD2τ (norm_nonneg _) (by positivity))
    push_cast
    linarith [Mg.coe_nonneg]

/-- The Hölder bound for the second derivative of `g ∘ τ` on a convex open set `s`, from the
bounds `Mg` on the derivatives of `g` on the convex open set `t ⊇ τ(s)` and `Mτ` on those of `τ`
on `s`. -/
private theorem exists_holderOnWith_iteratedFDeriv_two_comp_of_bounds {s : Set E} {t : Set F}
    {τ : E → F} {g : F → G} {α K Mg Mτ : ℝ≥0} (hα : α ≤ 1) (hs : IsOpen s) (hsc : Convex ℝ s)
    (ht : IsOpen t) (htc : Convex ℝ t) (hτ : ContDiffOn ℝ 3 τ s) (hg : ContDiffOn ℝ 2 g t)
    (hgH : HolderOnWith K α (iteratedFDeriv ℝ 2 g) t) (hst : MapsTo τ s t)
    (hMg : ∀ i ≤ 2, ∀ y ∈ t, ‖iteratedFDeriv ℝ i g y‖ ≤ Mg)
    (hMτ : ∀ i ≤ 3, ∀ x ∈ s, ‖iteratedFDeriv ℝ i τ x‖ ≤ Mτ) :
    ∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 (g ∘ τ)) s := by
  have hcdτ (x : E) (hx : x ∈ s) : ContDiffAt ℝ 2 τ x :=
    (hτ.contDiffAt (hs.mem_nhds hx)).of_le (by norm_num)
  have hDτ (x : E) (hx : x ∈ s) : ‖fderiv ℝ τ x‖ ≤ Mτ := by
    rw [← norm_iteratedFDeriv_one]; exact hMτ 1 (by norm_num) x hx
  have hD2τ (x : E) (hx : x ∈ s) : ‖fderiv ℝ (fderiv ℝ τ) x‖ ≤ Mτ := by
    rw [norm_fderiv_fderiv]; exact hMτ 2 (by norm_num) x hx
  have hDg (x : E) (hx : x ∈ s) : ‖fderiv ℝ g (τ x)‖ ≤ Mg := by
    rw [← norm_iteratedFDeriv_one]; exact hMg 1 (by norm_num) _ (hst hx)
  have hD2g (x : E) (hx : x ∈ s) : ‖fderiv ℝ (fderiv ℝ g) (τ x)‖ ≤ Mg := by
    rw [norm_fderiv_fderiv]; exact hMg 2 (by norm_num) _ (hst hx)
  -- The Hölder factors: `τ` is Lipschitz on `s`, and `Dτ`, `D²τ`, `Dg ∘ τ`, `D²g ∘ τ` are Hölder.
  have hτL : LipschitzOnWith Mτ τ s :=
    hsc.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hcdτ x hx).differentiableAt (by norm_num))
      fun x hx ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hDτ x hx
  have hHDτ : HolderOnWith (Mτ + 2 * Mτ) α (fderiv ℝ τ) s :=
    holderOnWith_iteratedFDeriv_one_iff.1 (hτ.holderOnWith_iteratedFDeriv_of_lt hs hsc
      (j := 1) (by norm_num) hα (hMτ 1 (by norm_num)) (hMτ 2 (by norm_num)))
  have hHD2τ : HolderOnWith (Mτ + 2 * Mτ) α (fderiv ℝ (fderiv ℝ τ)) s :=
    (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two τ).2
      (hτ.holderOnWith_iteratedFDeriv_of_lt hs hsc (j := 2) (by norm_num) hα
        (hMτ 2 (by norm_num)) (hMτ 3 le_rfl))
  have hHDg : HolderOnWith ((Mg + 2 * Mg) * Mτ ^ (α : ℝ)) α (fun x ↦ fderiv ℝ g (τ x)) s := by
    simpa only [mul_one, Function.comp_def] using (holderOnWith_iteratedFDeriv_one_iff.1
      (hg.holderOnWith_iteratedFDeriv_of_lt ht htc (j := 1) (by norm_num) hα (hMg 1 (by norm_num))
        (hMg 2 le_rfl))).comp hτL.holderOnWith hst
  have hHD2g : HolderOnWith (K * Mτ ^ (α : ℝ)) α (fun x ↦ fderiv ℝ (fderiv ℝ g) (τ x)) s := by
    simpa only [mul_one, Function.comp_def] using
      ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two g).2 hgH).comp hτL.holderOnWith hst
  -- The second term `Dg(τ x) ∘ D²τ(x)` is `A (Dg(τ x)) ∘ D²τ(x)`, where `A a = (a ∘ ·)`.
  have hHA : HolderOnWith ((Mg + 2 * Mg) * Mτ ^ (α : ℝ)) α
      (fun x ↦ ContinuousLinearMap.compL ℝ E F G (fderiv ℝ g (τ x))) s :=
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [dist_eq_norm, ← map_sub]
      exact (norm_compL_apply_le _).trans (by rw [← dist_eq_norm]; exact hHDg.dist_le hx hy)
  have hH2 := (ContinuousLinearMap.holderOnWith_bilinearComp hHD2g hHDτ hHDτ hD2g hDτ hDτ).add
    (ContinuousLinearMap.holderOnWith_comp₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
      (G := E →L[ℝ] E →L[ℝ] G) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] F) (E →L[ℝ] G)) hHA hHD2τ
      (fun x hx ↦ (norm_compL_apply_le _).trans (hDg x hx)) hD2τ)
  exact ⟨_, (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).1 (hH2.congr fun x hx ↦
    (fderiv_fderiv_comp_eq (hg.contDiffAt (ht.mem_nhds (hst hx))) (hcdτ x hx)).symm)⟩

/-- **Second derivatives after a smooth change of variables.** Let `α ≤ 1`, let `s` be a
bounded convex open set, let `τ` be `C³` on an open set containing the closure of `s` and map `s`
into a bounded convex open set `t`, and let `g` be `C²` on `t` with `α`-Hölder second derivative
there. Then `g ∘ τ` and its first two derivatives are bounded on `s`, and its second derivative
is `α`-Hölder on all of `s`. -/
theorem exists_bounds_and_holderOnWith_iteratedFDeriv_two_comp [FiniteDimensional ℝ E]
    {s O : Set E} {t : Set F} {τ : E → F} {g : F → G} {α K : ℝ≥0} (hα : α ≤ 1) (hs : IsOpen s)
    (hsc : Convex ℝ s) (hsb : Bornology.IsBounded s) (hO : IsOpen O) (hsO : closure s ⊆ O)
    (hτ : ContDiffOn ℝ 3 τ O) (ht : IsOpen t) (htc : Convex ℝ t) (htb : Bornology.IsBounded t)
    (hg : ContDiffOn ℝ 2 g t) (hgH : HolderOnWith K α (iteratedFDeriv ℝ 2 g) t)
    (hst : MapsTo τ s t) :
    ∃ M L : ℝ≥0, (∀ i ≤ 2, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (g ∘ τ) x‖ ≤ M) ∧
      HolderOnWith L α (iteratedFDeriv ℝ 2 (g ∘ τ)) s := by
  obtain ⟨Mg, hMg⟩ := exists_norm_iteratedFDeriv_le_of_holderOnWith ht htc htb hg hgH
  -- The derivatives of `τ` through order three are bounded on the compact closure of `s`.
  obtain ⟨A, hA0, hA⟩ :=
    hτ.exists_nonneg_bound_iteratedFDeriv_of_isOpen hO hsb.isCompact_closure hsO
  have hMτ (i : ℕ) (hi : i ≤ 3) (x : E) (hx : x ∈ s) :
      ‖iteratedFDeriv ℝ i τ x‖ ≤ (⟨A, hA0⟩ : ℝ≥0) :=
    hA i hi x (subset_closure hx)
  have hτs : ContDiffOn ℝ 3 τ s := hτ.mono (subset_closure.trans hsO)
  obtain ⟨L, hL⟩ := exists_holderOnWith_iteratedFDeriv_two_comp_of_bounds hα hs hsc ht htc hτs hg
    hgH hst hMg hMτ
  exact ⟨_, L, norm_iteratedFDeriv_comp_le hs ht hτs hg hst hMg hMτ, hL⟩

/-- **Second derivatives after a smooth change of variables and a smooth factor.** Let `α ≤ 1`,
let `s` be a bounded convex open set, let `τ` and `c` be `C³` on an open set containing the closure
of `s`, with `τ` mapping `s` into a bounded convex open set `t`, and let `g` be `C²` on `t` with
`α`-Hölder second derivative there. Then the second derivative of `x ↦ c x • g (τ x)` is
`α`-Hölder on all of `s`. -/
theorem exists_holderOnWith_iteratedFDeriv_two_smul_comp [FiniteDimensional ℝ E] {s O : Set E}
    {t : Set F} {τ : E → F} {c : E → ℝ} {g : F → G} {α K : ℝ≥0} (hα : α ≤ 1) (hs : IsOpen s)
    (hsc : Convex ℝ s) (hsb : Bornology.IsBounded s) (hO : IsOpen O) (hsO : closure s ⊆ O)
    (hτ : ContDiffOn ℝ 3 τ O) (hc : ContDiffOn ℝ 3 c O) (ht : IsOpen t) (htc : Convex ℝ t)
    (htb : Bornology.IsBounded t) (hg : ContDiffOn ℝ 2 g t)
    (hgH : HolderOnWith K α (iteratedFDeriv ℝ 2 g) t) (hst : MapsTo τ s t) :
    ∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 fun x ↦ c x • g (τ x)) s := by
  obtain ⟨M, L, hM, hL⟩ :=
    exists_bounds_and_holderOnWith_iteratedFDeriv_two_comp hα hs hsc hsb hO hsO hτ ht htc htb hg hgH
      hst
  obtain ⟨A, hA0, hA⟩ :=
    hc.exists_nonneg_bound_iteratedFDeriv_of_isOpen hO hsb.isCompact_closure hsO
  set Mc : ℝ≥0 := ⟨A, hA0⟩
  have hcs : ContDiffOn ℝ 3 c s := hc.mono (subset_closure.trans hsO)
  have hMcs (i : ℕ) (hi : i ≤ 3) (x : E) (hx : x ∈ s) : ‖iteratedFDeriv ℝ i c x‖ ≤ Mc :=
    hA i hi x (subset_closure hx)
  have hgτ : ContDiffOn ℝ 2 (g ∘ τ) s :=
    hg.comp (hτ.mono (subset_closure.trans hsO) |>.of_le (by norm_num)) hst
  exact ⟨_, holderOnWith_iteratedFDeriv_smul hgτ (hcs.of_le (by norm_num)) hs hM
    (fun i hi x hx ↦ hMcs i (by omega) x hx)
    (fun j hj ↦ hcs.holderOnWith_iteratedFDeriv_of_lt (k := 3) hs hsc (by omega) hα
      (hMcs j (by omega)) (hMcs (j + 1) (by omega)))
    (fun j hj ↦ hgτ.holderOnWith_iteratedFDeriv_of_le hs hsc hj hα hM hL)⟩

end TauCeti
