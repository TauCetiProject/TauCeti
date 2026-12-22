/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Jet.Bounds
public import TauCeti.Analysis.Normed.Operator.Holder
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import TauCeti.Analysis.Holder.CompLinear
import TauCeti.Analysis.Holder.MeanValue

/-!
# Higher Hölder bounds for bilinear products

Leibniz differentiation preserves Hölder bounds at every finite order. If two maps are `C^k` on
a set `s` with unique derivatives and all their derivative fields within `s` up to order `k` are
bounded and `α`-Hölder on `s`, then the `k`-th derivative within `s` of their pointwise bilinear
product is `α`-Hölder on `s`, with constant `2 ^ k ‖L‖ (M K + N H)`
(`ContinuousLinearMap.holderOnWith_iteratedFDerivWithin_comp₂`). The set need not be open, e.g.
a relative ball `Set.range I ∩ Metric.ball z r` of a model with corners. On an open set this is
`ContinuousLinearMap.holderOnWith_iteratedFDeriv_comp₂`, with derivatives `iteratedFDeriv`. On a
bounded convex set and for `α ≤ 1`, the lower-order hypotheses follow from a Hölder bound on the
top derivatives by the mean value inequality
(`ContinuousLinearMap.exists_holderOnWith_iteratedFDerivWithin_comp₂_of_convex`). Only local
bounds on the first factor are needed for a global bound when the second factor has topological
support inside that open set
(`ContinuousLinearMap.holderWith_iteratedFDeriv_of_tsupport_subset_right`).

For two local `C^{n,α}` maps, `ContinuousLinearMap.exists_holderOnWith_iteratedFDeriv_comp₂`
gives a common positive ball on which their bilinear product is `C^n` and its top derivative is
`α`-Hölder, deriving the required lower-jet bounds locally.
In particular, if a `C²` function multiplies a function that is `C¹` with `β`-Hölder derivative on
an open set, then every small enough ball around a point of that set lies in the set, and the
derivative of the product is `β`-Hölder on it (`ContDiff.eventually_holderOnWith_fderiv_smul`).
-/

public section

open Set Metric Filter
open scoped NNReal Topology

namespace ContinuousLinearMap

/-- The order-zero case of `holderWith_iteratedFDeriv_bilinear_aux`: a bilinear product whose
second factor is supported inside `s` is Hölder with constant `‖L‖ * (M * K + N * H)`. -/
private theorem holderWith_iteratedFDeriv_zero_bilinear {E A B G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : A →L[ℝ] B →L[ℝ] G) {f : E → A} {g : E → B} {s : Set E} {M N H K α : ℝ≥0}
    (hgs : tsupport g ⊆ s)
    (hfb : ∀ x ∈ s, ‖iteratedFDeriv ℝ 0 f x‖ ≤ M) (hgb : ∀ x, ‖iteratedFDeriv ℝ 0 g x‖ ≤ N)
    (hfH : HolderOnWith H α (iteratedFDeriv ℝ 0 f) s)
    (hgH : HolderWith K α (iteratedFDeriv ℝ 0 g)) :
    HolderWith (‖L‖₊ * (M * K + N * H)) α (iteratedFDeriv ℝ 0 (fun x => L (f x) (g x))) := by
  apply holderOnWith_univ.mp
  rw [TauCeti.holderOnWith_iteratedFDeriv_zero_iff]
  apply holderOnWith_univ.mpr
  simpa using L.holderWith_comp₂_of_eq_zero
    (TauCeti.holderOnWith_iteratedFDeriv_zero_iff.mp hfH)
    (holderOnWith_univ.mp (TauCeti.holderOnWith_iteratedFDeriv_zero_iff.mp
      (hgH.holderOnWith univ)))
    (by simpa only [norm_iteratedFDeriv_zero] using hfb)
    (by simpa only [norm_iteratedFDeriv_zero] using fun x _ => hgb x)
    (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hgs h))

private theorem holderWith_iteratedFDeriv_bilinear_aux {E A B G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (L : A →L[ℝ] B →L[ℝ] G) {f : E → A} {g : E → B} {s : Set E}
    {M N H K α : ℝ≥0}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiff ℝ k g) (hs : IsOpen s)
    (hgs : tsupport g ⊆ s)
    (hfb : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ ≤ M)
    (hgb : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ N)
    (hfH : ∀ j ≤ k, HolderOnWith H α (iteratedFDeriv ℝ j f) s)
    (hgH : ∀ j ≤ k, HolderWith K α (iteratedFDeriv ℝ j g)) :
    HolderWith ((2 : ℝ≥0)^k * ‖L‖₊ * (M * K + N * H)) α
      (iteratedFDeriv ℝ k (fun x => L (f x) (g x))) := by
  induction k generalizing A B G with
  | zero =>
    simpa using holderWith_iteratedFDeriv_zero_bilinear L hgs (hfb 0 le_rfl) (hgb 0 le_rfl)
      (hfH 0 le_rfl) (hgH 0 le_rfl)
  | succ k ih =>
    have hf' : ContDiffOn ℝ k (fderiv ℝ f) s := hf.fderiv_of_isOpen hs (by simp)
    have hg' : ContDiff ℝ k (fderiv ℝ g) := hg.fderiv_right (by simp)
    have hf₀ : ContDiffOn ℝ k f s := hf.of_le (by simp)
    have hg₀ : ContDiff ℝ k g := hg.of_le (by simp)
    have hgb' : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fderiv ℝ g) x‖ ≤ N := by
      intro j hj x
      rw [norm_iteratedFDeriv_fderiv]
      exact hgb (j + 1) (by omega) x
    have hfb' : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ ≤ M := by
      intro j hj x hx
      rw [norm_iteratedFDeriv_fderiv]
      exact hfb (j + 1) (by omega) x hx
    have hfH' : ∀ j ≤ k, HolderOnWith H α (iteratedFDeriv ℝ j (fderiv ℝ f)) s :=
      fun j hj => TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mp (hfH (j + 1) (by omega))
    have hgH' : ∀ j ≤ k, HolderWith K α (iteratedFDeriv ℝ j (fderiv ℝ g)) := by
      intro j hj
      exact holderOnWith_univ.mp (TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mp
        ((hgH (j + 1) (by omega)).holderOnWith univ))
    have hR := ih (L.precompR E) hf₀ hg' ((tsupport_fderiv_subset ℝ).trans hgs)
      (fun j hj => hfb j (by omega)) hgb' (fun j hj => hfH j (by omega)) hgH'
    have hL := ih (L.precompL E) hf' hg₀ hgs hfb'
      (fun j hj => hgb j (by omega)) hfH' (fun j hj => hgH j (by omega))
    have hRdiff := (L.precompR E).contDiff_of_tsupport_subset_right hf₀ hg'.contDiffOn hs
      ((tsupport_fderiv_subset ℝ).trans hgs)
    have hLdiff := (L.precompL E).contDiff_of_tsupport_subset_right hf' hg₀.contDiffOn hs hgs
    have hd : fderiv ℝ (fun x => L (f x) (g x)) =
        (fun x => L.precompR E (f x) (fderiv ℝ g x)) +
          (fun x => L.precompL E (fderiv ℝ f x) (g x)) := by
      funext x
      exact L.fderiv_of_tsupport_subset_right (hf.differentiableOn (by simp))
        (hg.differentiable (by simp)) hs hgs x
    apply holderOnWith_univ.mp
    rw [TauCeti.holderOnWith_iteratedFDeriv_succ_iff, hd,
      iteratedFDeriv_add hRdiff hLdiff]
    apply holderOnWith_univ.mpr
    apply (hR.add hL).mono
    calc
      _ ≤ (2 : ℝ≥0)^k * ‖L‖₊ * (M * K + N * H) +
          (2 : ℝ≥0)^k * ‖L‖₊ * (M * K + N * H) := by
        gcongr
        · exact_mod_cast L.norm_precompR_le E
        · exact_mod_cast L.norm_precompL_le E
      _ = _ := by ring

/-- A continuous bilinear map `L` induces a continuous bilinear map between `ULift` copies of its
spaces in a common universe, of norm at most `‖L‖`, that agrees with `L` through the lifts. -/
private theorem exists_uLift_comp₂ {A : Type uA} {B : Type uB} {G : Type uG}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : A →L[ℝ] B →L[ℝ] G) :
    ∃ Lu : ULift.{max u uB uG, uA} A →L[ℝ] ULift.{max u uA uG, uB} B →L[ℝ]
        ULift.{max u uA uB, uG} G, ‖Lu‖₊ ≤ ‖L‖₊ ∧ ∀ v w,
      Lu ((LinearIsometryEquiv.ulift ℝ A).symm v) ((LinearIsometryEquiv.ulift ℝ B).symm w) =
        (LinearIsometryEquiv.ulift ℝ G).symm (L v w) := by
  let a : ULift.{max u uB uG, uA} A ≃ₗᵢ[ℝ] A := LinearIsometryEquiv.ulift ℝ A
  let b : ULift.{max u uA uG, uB} B ≃ₗᵢ[ℝ] B := LinearIsometryEquiv.ulift ℝ B
  let c : ULift.{max u uA uB, uG} G ≃ₗᵢ[ℝ] G := LinearIsometryEquiv.ulift ℝ G
  let Lu₀ := ((L.comp (a : ULift.{max u uB uG, uA} A →L[ℝ] A)).flip.comp
    (b : ULift.{max u uA uG, uB} B →L[ℝ] B)).flip
  let Lu := compL ℝ _ (ULift.{max u uA uG, uB} B →L[ℝ] G) _
    (compL ℝ _ G _ (c.symm : G →L[ℝ] ULift.{max u uA uB, uG} G)) Lu₀
  have hnorm : ‖Lu‖ ≤ ‖L‖ := by
    refine opNorm_le_bound _ (norm_nonneg L) fun v => ?_
    refine opNorm_le_bound _ (by positivity) fun w => ?_
    simpa [Lu, Lu₀] using L.le_opNorm₂ (a v) (b w)
  exact ⟨Lu, by exact_mod_cast hnorm, fun v w => by simp [Lu, Lu₀, a, b, c]⟩

/-- Composing a factor with linear isometry equivalences on both sides transfers smoothness on `s`,
bounds on the derivative fields through order `k` and their Hölder bounds on `s` to the preimage
of `s`. This is the per-factor step of the universe reduction for Leibniz Hölder bounds. -/
private theorem contDiffOn_bounds_comp_linearIsometryEquiv
    {E E' A A' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
    [NormedSpace ℝ A'] (e : E' ≃ₗᵢ[ℝ] E) (a : A' ≃ₗᵢ[ℝ] A) {k : ℕ} {f : E → A} {s : Set E}
    {M H α : ℝ≥0} (hf : ContDiffOn ℝ k f s)
    (hfb : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ ≤ M)
    (hfH : ∀ j ≤ k, HolderOnWith H α (iteratedFDeriv ℝ j f) s) :
    ContDiffOn ℝ k (a.symm ∘ f ∘ e) (e ⁻¹' s) ∧
      (∀ j ≤ k, ∀ x ∈ e ⁻¹' s, ‖iteratedFDeriv ℝ j (a.symm ∘ f ∘ e) x‖ ≤ M) ∧
      ∀ j ≤ k, HolderOnWith H α (iteratedFDeriv ℝ j (a.symm ∘ f ∘ e)) (e ⁻¹' s) :=
  ⟨a.symm.contDiff.comp_contDiffOn (hf.comp_continuousLinearMap (e : E' →L[ℝ] E)),
    fun j hj x hx => by
      rw [a.symm.norm_iteratedFDeriv_comp_left, e.norm_iteratedFDeriv_comp_right]
      exact hfb j hj (e x) hx,
    fun j hj => e.holderOnWith_iteratedFDeriv_comp a.symm f j (hfH j hj)⟩

/-- Transfers a Hölder bound for the `k`-th derivative of a bilinear product from `ULift` copies
of the spaces in a common universe back to the original spaces. The lifted bound is required for
every bilinear map between the lifted spaces of norm at most `‖L‖`. -/
private theorem holderOnWith_iteratedFDeriv_comp₂_of_uLift
    {E : Type uE} {A : Type uA} {B : Type uB} {G : Type uG}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : A →L[ℝ] B →L[ℝ] G) {k : ℕ} {f : E → A} {g : E → B} {s : Set E} {C α : ℝ≥0}
    (h : ∀ Lu : ULift.{max uE uB uG, uA} A →L[ℝ] ULift.{max uE uA uG, uB} B →L[ℝ]
        ULift.{max uE uA uB, uG} G, ‖Lu‖₊ ≤ ‖L‖₊ →
      HolderOnWith C α (iteratedFDeriv ℝ k fun x : ULift.{max uA uB uG, uE} E =>
        Lu ((LinearIsometryEquiv.ulift ℝ A).symm (f (LinearIsometryEquiv.ulift ℝ E x)))
          ((LinearIsometryEquiv.ulift ℝ B).symm (g (LinearIsometryEquiv.ulift ℝ E x))))
        (LinearIsometryEquiv.ulift ℝ E ⁻¹' s)) :
    HolderOnWith C α (iteratedFDeriv ℝ k (fun x => L (f x) (g x))) s := by
  let Eu : Type max uE uA uB uG := ULift.{max uA uB uG, uE} E
  let e : Eu ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ulift ℝ E
  obtain ⟨Lu, hnorm, hLu₀⟩ := exists_uLift_comp₂.{uA, uB, uG, uE} L
  have hLu : (fun x => Lu ((LinearIsometryEquiv.ulift ℝ A).symm (f (e x)))
      ((LinearIsometryEquiv.ulift ℝ B).symm (g (e x)))) =
      (LinearIsometryEquiv.ulift ℝ G).symm ∘ (fun x => L (f x) (g x)) ∘ e :=
    funext fun x => hLu₀ _ _
  have hbound : HolderOnWith C α (iteratedFDeriv ℝ k fun x =>
      Lu ((LinearIsometryEquiv.ulift ℝ A).symm (f (e x)))
        ((LinearIsometryEquiv.ulift ℝ B).symm (g (e x)))) (e ⁻¹' s) :=
    h Lu hnorm
  rw [holderOnWith_iff_dist_le] at hbound ⊢
  intro x hx y hy
  have hxy := hbound (e.symm x) (by simpa using hx) (e.symm y) (by simpa using hy)
  rw [hLu, dist_eq_norm, LinearIsometryEquiv.norm_iteratedFDeriv_sub_comp, e.symm.dist_map] at hxy
  simpa only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.dist_map,
    dist_eq_norm] using hxy

/-- A supported bilinear product has a global Hölder bound for its order-`k` derivative from
uniform local bounds on all source jets and global bounds on all supported-factor jets. -/
theorem holderWith_iteratedFDeriv_of_tsupport_subset_right
    {E : Type uE} {A : Type uA} {B : Type uB} {G : Type uG}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : A →L[ℝ] B →L[ℝ] G) {k : ℕ} {f : E → A} {g : E → B} {s : Set E}
    {M N H K α : ℝ≥0}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiff ℝ k g) (hs : IsOpen s)
    (hgs : tsupport g ⊆ s)
    (hfb : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ ≤ M)
    (hgb : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ N)
    (hfH : ∀ j ≤ k, HolderOnWith H α (iteratedFDeriv ℝ j f) s)
    (hgH : ∀ j ≤ k, HolderWith K α (iteratedFDeriv ℝ j g)) :
    HolderWith ((2 : ℝ≥0)^k * ‖L‖₊ * (M * K + N * H)) α
      (iteratedFDeriv ℝ k (fun x => L (f x) (g x))) := by
  -- A common universe permits induction through continuous-linear-map-valued derivatives.
  refine holderOnWith_univ.mp (holderOnWith_iteratedFDeriv_comp₂_of_uLift L fun Lu hnorm => ?_)
  let e : ULift.{max uA uB uG, uE} E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ulift ℝ E
  let a : ULift.{max uE uB uG, uA} A ≃ₗᵢ[ℝ] A := LinearIsometryEquiv.ulift ℝ A
  let b : ULift.{max uE uA uG, uB} B ≃ₗᵢ[ℝ] B := LinearIsometryEquiv.ulift ℝ B
  obtain ⟨hfu, hfub, hfuH⟩ := contDiffOn_bounds_comp_linearIsometryEquiv e a hf hfb hfH
  have hgu : ContDiff ℝ k (b.symm ∘ g ∘ e) := b.symm.contDiff.comp (hg.comp e.contDiff)
  have hsupport : tsupport (b.symm ∘ g ∘ e) ⊆ e ⁻¹' s := by
    apply (tsupport_comp_subset (map_zero b.symm) (g ∘ e)).trans
    exact (tsupport_comp_subset_preimage g e.continuous).trans (preimage_mono hgs)
  have h := holderWith_iteratedFDeriv_bilinear_aux k Lu hfu hgu (hs.preimage e.continuous)
    hsupport hfub
    (fun j hj x => by
      rw [b.symm.norm_iteratedFDeriv_comp_left, e.norm_iteratedFDeriv_comp_right]
      exact hgb j hj (e x))
    hfuH
    (fun j hj => holderOnWith_univ.mp (by
      simpa using e.holderOnWith_iteratedFDeriv_comp b.symm g j ((hgH j hj).holderOnWith univ)))
  exact (h.mono (by gcongr)).holderOnWith _

/-- Single-universe form of `holderOnWith_iteratedFDerivWithin_comp₂`, for spaces of values in a
universe containing the source, proved by induction on the order: the derivative within `s` of
`x ↦ L (f x) (g x)` is the sum of two bilinear products of the same kind, with one factor
differentiated. -/
private theorem holderOnWith_iteratedFDerivWithin_comp₂_aux {E : Type uE}
    {A B G : Type (max uE w)} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (L : A →L[ℝ] B →L[ℝ] G) {f : E → A} {g : E → B} {s : Set E}
    {M N H K α : ℝ≥0}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) (hs : UniqueDiffOn ℝ s)
    (hfb : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ M)
    (hgb : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j g s x‖ ≤ N)
    (hfH : ∀ j ≤ k, HolderOnWith H α (iteratedFDerivWithin ℝ j f s) s)
    (hgH : ∀ j ≤ k, HolderOnWith K α (iteratedFDerivWithin ℝ j g s) s) :
    HolderOnWith ((2 : ℝ≥0)^k * ‖L‖₊ * (M * K + N * H)) α
      (iteratedFDerivWithin ℝ k (fun x => L (f x) (g x)) s) s := by
  induction k generalizing A B G with
  | zero =>
    rw [pow_zero, one_mul, TauCeti.holderOnWith_iteratedFDerivWithin_zero_iff]
    exact L.holderOnWith_comp₂
      (TauCeti.holderOnWith_iteratedFDerivWithin_zero_iff.mp (hfH 0 le_rfl))
      (TauCeti.holderOnWith_iteratedFDerivWithin_zero_iff.mp (hgH 0 le_rfl))
      (by simpa only [norm_iteratedFDerivWithin_zero] using hfb 0 le_rfl)
      (by simpa only [norm_iteratedFDerivWithin_zero] using hgb 0 le_rfl)
  | succ k ih =>
    have hk : (k : WithTop ℕ∞) + 1 ≤ (k + 1 : ℕ) := by simp
    have hf' : ContDiffOn ℝ k (fderivWithin ℝ f s) s := hf.fderivWithin hs hk
    have hg' : ContDiffOn ℝ k (fderivWithin ℝ g s) s := hg.fderivWithin hs hk
    have hf₀ : ContDiffOn ℝ k f s := hf.of_le (by simp)
    have hg₀ : ContDiffOn ℝ k g s := hg.of_le (by simp)
    -- The induction hypothesis for the two terms of the Leibniz rule for the derivative.
    have hR := ih (L.precompR E) hf₀ hg' (fun j hj => hfb j (by omega))
      (fun j hj x hx => by
        rw [norm_iteratedFDerivWithin_fderivWithin hs hx]; exact hgb (j + 1) (by omega) x hx)
      (fun j hj => hfH j (by omega))
      (fun j hj => (TauCeti.holderOnWith_iteratedFDerivWithin_succ_iff hs subset_rfl).mp
        (hgH (j + 1) (by omega)))
    have hL := ih (L.precompL E) hf' hg₀
      (fun j hj x hx => by
        rw [norm_iteratedFDerivWithin_fderivWithin hs hx]; exact hfb (j + 1) (by omega) x hx)
      (fun j hj => hgb j (by omega))
      (fun j hj => (TauCeti.holderOnWith_iteratedFDerivWithin_succ_iff hs subset_rfl).mp
        (hfH (j + 1) (by omega)))
      (fun j hj => hgH j (by omega))
    have hRdiff : ContDiffOn ℝ k (fun x => L.precompR E (f x) (fderivWithin ℝ g s x)) s :=
      (L.precompR E).isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf₀ hg'
    have hLdiff : ContDiffOn ℝ k (fun x => L.precompL E (fderivWithin ℝ f s x) (g x)) s :=
      (L.precompL E).isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf' hg₀
    have hsum := (hR.add hL).mono_const (show _ ≤ (2 : ℝ≥0)^(k + 1) * ‖L‖₊ * (M * K + N * H) by
      calc
        _ ≤ (2 : ℝ≥0)^k * ‖L‖₊ * (M * K + N * H) + (2 : ℝ≥0)^k * ‖L‖₊ * (M * K + N * H) := by
          gcongr
          · exact_mod_cast L.norm_precompR_le E
          · exact_mod_cast L.norm_precompL_le E
        _ = _ := by ring)
    -- On `s`, the derivative within `s` of the product is given by the Leibniz rule.
    rw [TauCeti.holderOnWith_iteratedFDerivWithin_succ_iff hs subset_rfl]
    refine hsum.congr fun x hx => ?_
    rw [iteratedFDerivWithin_congr (fun y hy => L.fderivWithin_of_bilinear
        (hf.differentiableOn (by simp) y hy) (hg.differentiableOn (by simp) y hy) (hs y hy)) hx,
      fun_iteratedFDerivWithin_add_apply (hRdiff x hx) (hLdiff x hx) hs hx, Pi.add_apply]

/-- **Leibniz's rule preserves Hölder bounds within a set.** If `f` and `g` are `C^k` on a set
`s` with unique derivatives, with all derivative fields within `s` through order `k` bounded by
`M` and `N` and `α`-Hölder with constants `H` and `K` on `s`, then the `k`-th derivative within
`s` of `x ↦ L (f x) (g x)` is `α`-Hölder on `s` with constant `2 ^ k * ‖L‖ * (M * K + N * H)`.
The set need not be open, e.g. a relative ball of a model with corners. -/
theorem holderOnWith_iteratedFDerivWithin_comp₂
    {E : Type uE} {A : Type uA} {B : Type uB} {G : Type uG}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : A →L[ℝ] B →L[ℝ] G) {k : ℕ} {f : E → A} {g : E → B} {s : Set E}
    {M N H K α : ℝ≥0}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) (hs : UniqueDiffOn ℝ s)
    (hfb : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ M)
    (hgb : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j g s x‖ ≤ N)
    (hfH : ∀ j ≤ k, HolderOnWith H α (iteratedFDerivWithin ℝ j f s) s)
    (hgH : ∀ j ≤ k, HolderOnWith K α (iteratedFDerivWithin ℝ j g s) s) :
    HolderOnWith ((2 : ℝ≥0)^k * ‖L‖₊ * (M * K + N * H)) α
      (iteratedFDerivWithin ℝ k (fun x => L (f x) (g x)) s) s := by
  -- Lift the spaces of values to a common universe containing `E`, where the induction runs;
  -- the lifts are linear isometries, so they keep the bounds and at most keep Hölder constants.
  let a : ULift.{max uE uB uG, uA} A ≃ₗᵢ[ℝ] A := LinearIsometryEquiv.ulift ℝ A
  let b : ULift.{max uE uA uG, uB} B ≃ₗᵢ[ℝ] B := LinearIsometryEquiv.ulift ℝ B
  let c : ULift.{max uE uA uB, uG} G ≃ₗᵢ[ℝ] G := LinearIsometryEquiv.ulift ℝ G
  obtain ⟨Lu, hnorm, hLu⟩ := exists_uLift_comp₂.{uA, uB, uG, uE} L
  have ha : ‖(a.symm : A →L[ℝ] ULift.{max uE uB uG, uA} A)‖₊ ≤ 1 := by
    exact_mod_cast a.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hb : ‖(b.symm : B →L[ℝ] ULift.{max uE uA uG, uB} B)‖₊ ≤ 1 := by
    exact_mod_cast b.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hc : ‖(c : ULift.{max uE uA uB, uG} G →L[ℝ] G)‖₊ ≤ 1 := by
    exact_mod_cast c.toLinearIsometry.norm_toContinuousLinearMap_le
  have h := holderOnWith_iteratedFDerivWithin_comp₂_aux.{uE, max uA uB uG} k Lu
    (f := fun x => a.symm (f x)) (g := fun x => b.symm (g x))
    (a.symm.contDiff.comp_contDiffOn hf) (b.symm.contDiff.comp_contDiffOn hg) hs
    (fun j hj x hx => (a.symm.norm_iteratedFDerivWithin_comp_left f hs hx j).trans_le
      (hfb j hj x hx))
    (fun j hj x hx => (b.symm.norm_iteratedFDerivWithin_comp_left g hs hx j).trans_le
      (hgb j hj x hx))
    (fun j hj => ContinuousLinearMap.holderOnWith_iteratedFDerivWithin_comp_left
      (a.symm : A →L[ℝ] ULift.{max uE uB uG, uA} A) hs (hf.of_le (by exact_mod_cast hj)) (hfH j hj))
    (fun j hj => ContinuousLinearMap.holderOnWith_iteratedFDerivWithin_comp_left
      (b.symm : B →L[ℝ] ULift.{max uE uA uG, uB} B) hs (hg.of_le (by exact_mod_cast hj)) (hgH j hj))
  rw [show (fun x => Lu (a.symm (f x)) (b.symm (g x))) = fun x => c.symm (L (f x) (g x)) from
    funext fun x => hLu _ _] at h
  have h' := (c : ULift.{max uE uA uB, uG} G →L[ℝ] G).holderOnWith_iteratedFDerivWithin_comp_left hs
    (c.symm.contDiff.comp_contDiffOn (L.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf hg)) h
  simp only [LinearIsometryEquiv.coe_coe'', Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply] at h'
  refine h'.mono_const ?_
  calc
    _ ≤ 1 * ((2 : ℝ≥0)^k * ‖L‖₊ * (M * (1 * K) + N * (1 * H))) := by gcongr
    _ = _ := by ring

/-- **Leibniz's rule preserves Hölder bounds on an open set.** If `f` and `g` are `C^k` on an open
set `s`, with all derivative fields through order `k` bounded by `M` and `N` and `α`-Hölder with
constants `H` and `K` on `s`, then the `k`-th derivative of `x ↦ L (f x) (g x)` is `α`-Hölder on
`s` with constant `2 ^ k * ‖L‖ * (M * K + N * H)`. -/
theorem holderOnWith_iteratedFDeriv_comp₂
    {E : Type uE} {A : Type uA} {B : Type uB} {G : Type uG}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : A →L[ℝ] B →L[ℝ] G) {k : ℕ} {f : E → A} {g : E → B} {s : Set E}
    {M N H K α : ℝ≥0}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) (hs : IsOpen s)
    (hfb : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ ≤ M)
    (hgb : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ j g x‖ ≤ N)
    (hfH : ∀ j ≤ k, HolderOnWith H α (iteratedFDeriv ℝ j f) s)
    (hgH : ∀ j ≤ k, HolderOnWith K α (iteratedFDeriv ℝ j g) s) :
    HolderOnWith ((2 : ℝ≥0)^k * ‖L‖₊ * (M * K + N * H)) α
      (iteratedFDeriv ℝ k (fun x => L (f x) (g x))) s :=
  -- On an open set the derivatives within the set are the derivatives.
  (L.holderOnWith_iteratedFDerivWithin_comp₂ hf hg hs.uniqueDiffOn
    (fun j hj x hx => by rw [iteratedFDerivWithin_of_isOpen j hs hx]; exact hfb j hj x hx)
    (fun j hj x hx => by rw [iteratedFDerivWithin_of_isOpen j hs hx]; exact hgb j hj x hx)
    (fun j hj => (hfH j hj).congr (iteratedFDerivWithin_of_isOpen j hs).symm)
    (fun j hj => (hgH j hj).congr (iteratedFDerivWithin_of_isOpen j hs).symm)).congr
    (iteratedFDerivWithin_of_isOpen k hs)

/-- **Leibniz's rule preserves Hölder bounds on a bounded convex set.** For `α ≤ 1`, if `f` and `g`
are `C^k` on a bounded convex set `s` with unique derivatives and their `k`-th derivatives within
`s` are `α`-Hölder on `s`, so is the `k`-th derivative within `s` of `x ↦ L (f x) (g x)`: by the
mean value inequality, the lower derivatives within `s` are bounded and `α`-Hölder on `s`. -/
theorem exists_holderOnWith_iteratedFDerivWithin_comp₂_of_convex
    {E : Type uE} {A : Type uA} {B : Type uB} {G : Type uG}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : A →L[ℝ] B →L[ℝ] G) {k : ℕ} {f : E → A} {g : E → B} {s : Set E} {H K α : ℝ≥0}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) (hs : UniqueDiffOn ℝ s)
    (hconv : Convex ℝ s) (hsb : Bornology.IsBounded s) (hα : α ≤ 1)
    (hfH : HolderOnWith H α (iteratedFDerivWithin ℝ k f s) s)
    (hgH : HolderOnWith K α (iteratedFDerivWithin ℝ k g s) s) :
    ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ k (fun x => L (f x) (g x)) s) s := by
  obtain ⟨M, hM⟩ := hf.exists_norm_iteratedFDerivWithin_le_of_holderOnWith hs hconv hsb hfH
  obtain ⟨N, hN⟩ := hg.exists_norm_iteratedFDerivWithin_le_of_holderOnWith hs hconv hsb hgH
  exact ⟨_, L.holderOnWith_iteratedFDerivWithin_comp₂ hf hg hs hM hN
    (fun j hj => hf.holderOnWith_iteratedFDerivWithin_of_le hs hconv hj hα hM hfH)
    (fun j hj => hg.holderOnWith_iteratedFDerivWithin_of_le hs hconv hj hα hN hgH)⟩

/-- Two local `C^{n,α}` maps have a local `C^{n,α}` bilinear product, without an extra
derivative or finite-dimensional parameter assumption. -/
theorem exists_holderOnWith_iteratedFDeriv_comp₂
    {P : Type uP} {A : Type uA} {B : Type uB} {G : Type uG}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : A →L[ℝ] B →L[ℝ] G) {n : ℕ} {α C D : ℝ≥0} {f : P → A} {g : P → B}
    {s : Set P} {a : P} (hs : s ∈ 𝓝 a) (hα : α ≤ 1)
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s)
    (hfH : HolderOnWith C α (iteratedFDeriv ℝ n f) s)
    (hgH : HolderOnWith D α (iteratedFDeriv ℝ n g) s) :
    ∃ r > 0, ball a r ⊆ s ∧
      ContDiffOn ℝ n (fun x ↦ L (f x) (g x)) (ball a r) ∧ ∃ K : ℝ≥0,
        HolderOnWith K α (iteratedFDeriv ℝ n (fun x ↦ L (f x) (g x))) (ball a r) := by
  obtain ⟨r, hr, hrs, M, H, hfb, hfH'⟩ :=
    hf.exists_ball_bounds_and_holderOnWith_iteratedFDeriv hs hα hfH
  obtain ⟨t, ht, _, N, K, hgb, hgH'⟩ :=
    hg.exists_ball_bounds_and_holderOnWith_iteratedFDeriv hs hα hgH
  obtain ⟨ρ, hρ, hρrt⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (ball_mem_nhds a hr) (ball_mem_nhds a ht))
  have hρr : ball a ρ ⊆ ball a r := fun x hx ↦ (hρrt x hx).1
  have hρt : ball a ρ ⊆ ball a t := fun x hx ↦ (hρrt x hx).2
  have hρs := hρr.trans hrs
  have hC : ContDiffOn ℝ n (fun x ↦ L (f x) (g x)) s :=
    L.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.prodMk hg)
  exact ⟨ρ, hρ, hρs, hC.mono hρs, _, L.holderOnWith_iteratedFDeriv_comp₂
    (hf.mono hρs) (hg.mono hρs) isOpen_ball
    (fun j hj x hx ↦ hfb j hj x (hρr hx)) (fun j hj x hx ↦ hgb j hj x (hρt hx))
    (fun j hj ↦ (hfH' j hj).mono hρr) (fun j hj ↦ (hgH' j hj).mono hρt)⟩

end ContinuousLinearMap

/-- **Leibniz rule for `C^{1,β}` functions.** The product of a `C²` function `ρ` with a function
`g` that is `C¹` on an open set `U` with `β`-Hölder derivative there, `β ≤ 1`, has `β`-Hölder
derivative near each point `x₀ ∈ U`: every small enough ball around `x₀` lies in `U`, and the
derivative of `ρ • g` is `β`-Hölder on it. -/
theorem ContDiff.eventually_holderOnWith_fderiv_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : E → ℝ}
    (hρ : ContDiff ℝ 2 ρ) {β : ℝ≥0} (hβ : β ≤ 1) {U : Set E} (hU : IsOpen U) {x₀ : E}
    (hx₀ : x₀ ∈ U) {g : E → F} (hg : ContDiffOn ℝ 1 g U)
    (hgH : ∃ C, HolderOnWith C β (fderiv ℝ g) U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ball x₀ r ⊆ U ∧
      ∃ C, HolderOnWith C β (fderiv ℝ fun x => ρ x • g x) (ball x₀ r) := by
  have hn : U ∩ ball x₀ 1 ∈ 𝓝 x₀ := inter_mem (hU.mem_nhds hx₀) (ball_mem_nhds x₀ one_pos)
  -- The derivative of `ρ` is `C¹`, hence `β`-Hölder on the compact convex closed unit ball.
  obtain ⟨Cρ, hCρ⟩ := (hρ.fderiv_right (m := 1) (by norm_num)).contDiffOn.exists_holderOnWith
    (convex_closedBall x₀ 1) (isCompact_closedBall x₀ 1) hβ
  obtain ⟨Cg, hCg⟩ := hgH
  obtain ⟨r, hr, hrs, -, K, hK⟩ :=
    (ContinuousLinearMap.lsmul ℝ ℝ).exists_holderOnWith_iteratedFDeriv_comp₂ hn hβ
      (hρ.contDiffOn.of_le (by norm_num)) (hg.mono inter_subset_left)
      (TauCeti.holderOnWith_iteratedFDeriv_one_iff.2
        (hCρ.mono (inter_subset_right.trans ball_subset_closedBall)))
      (TauCeti.holderOnWith_iteratedFDeriv_one_iff.2 (hCg.mono inter_subset_left))
  filter_upwards [Ioo_mem_nhdsGT hr] with r' hr'
  have hsub : ball x₀ r' ⊆ ball x₀ r := ball_subset_ball hr'.2.le
  exact ⟨hsub.trans (hrs.trans inter_subset_left),
    K, (TauCeti.holderOnWith_iteratedFDeriv_one_iff.1 hK).mono hsub⟩
