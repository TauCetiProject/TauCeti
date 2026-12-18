/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Convex.Cone.Caratheodory
import TauCeti.Analysis.Convex.Separation

/-!
# The Richter–Tchakaloff theorem

Let `μ` be a measure on `X` and `V` a finite-dimensional space of `μ`-integrable real functions on
`X`. The **Richter–Tchakaloff theorem** (Schmüdgen, Theorem 1.24 and Corollary 1.25) says that
for every set `Y` carrying `μ` there are at most `dim V` points `xⱼ ∈ Y` and weights `wⱼ > 0` with
`∫ f dμ = ∑ⱼ wⱼ f(xⱼ)` for every `f ∈ V`: integration on `V` is a positive cubature rule with nodes
in `Y`. No finiteness of `μ` and no measurability of `Y` is needed. If `V = 0`, or `μ = 0`, no
points are needed.

The proof is in the vector form: for an integrable `v : X → E` into a finite-dimensional real
normed space and a set `Y` carrying `μ`, the integral `∫ v dμ` lies in the convex cone spanned by
`v(Y)`. By induction on `dim E`: if `∫ v dμ` is not interior to that cone, a nonzero functional
`l` separates it from the cone (`Convex.exists_strongDual_ne_zero_forall_le_of_notMem_interior`);
then `l ∘ v ≤ 0` on `Y` while `∫ l ∘ v dμ ≥ 0`, so `l ∘ v = 0` almost everywhere, `μ` is carried
by `Y ∩ {l ∘ v = 0}`, and the induction hypothesis applies to `ker l`. Carathéodory's theorem for
cones (`TauCeti.exists_nonneg_sum_smul_eq_and_linearIndepOn`) then cuts the number of points to
`dim E`. The scalar statement takes `E = ℝⁿ` and `v(x) = (b₁(x), …, bₙ(x))` for a basis `b`
of `V`.

## Main results

* `MeasureTheory.integral_mem_hull_image`: `∫ v dμ` lies in the convex cone spanned by `v(Y)`
  for every set `Y` carrying `μ`.
* `MeasureTheory.exists_finset_integral_eq_sum_smul`: `∫ v dμ = ∑ⱼ wⱼ v(xⱼ)` with at
  most `dim E` points `xⱼ ∈ Y` and weights `wⱼ > 0`.
* `MeasureTheory.Measure.exists_finset_integral_eq_sum`: the Richter–Tchakaloff theorem.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 1.24 (p. 23) and Corollary 1.25 (p. 24).
-/

public section

open Module Set

namespace MeasureTheory

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : X → E} {Y : Set X}

/-- **Richter's theorem, conic form.** The integral of a function `v` with values in a
finite-dimensional real normed space lies in the convex cone spanned by the values of `v` on any
set `Y` carrying `μ`. (If `v` is not integrable, its Bochner integral is `0`, which lies in every
cone.) -/
theorem integral_mem_hull_image (hY : ∀ᵐ x ∂μ, x ∈ Y) :
    ∫ x, v x ∂μ ∈ PointedCone.hull ℝ (v '' Y) := by
  induction hn : finrank ℝ E using Nat.strong_induction_on generalizing E Y with
  | _ n ih =>
  by_cases hv : Integrable v μ
  swap
  · rw [integral_undef hv]
    exact zero_mem _
  set K := PointedCone.hull ℝ (v '' Y)
  set m := ∫ x, v x ∂μ
  by_cases hint : m ∈ interior (K : Set E)
  · exact interior_subset hint
  -- a nonzero functional `l` with `l ≤ 0` on the cone and `0 ≤ l m`
  obtain ⟨l, hl0, hl⟩ :=
    K.convex.exists_strongDual_ne_zero_forall_le_of_notMem_interior ⟨0, K.zero_mem⟩ hint
  have hlm : 0 ≤ l m := by simpa using hl 0 K.zero_mem
  have hlK (y : E) (hy : y ∈ K) : l y ≤ 0 := by
    by_contra! h
    have := hl ((l m / l y + 1) • y) (K.smul_mem (by positivity) hy)
    rw [map_smul, smul_eq_mul, add_mul, div_mul_cancel₀ _ h.ne'] at this
    linarith
  -- `l ∘ v ≤ 0` almost everywhere with integral `l m ≥ 0`, so `l ∘ v = 0` almost everywhere
  have hnp : 0 ≤ᵐ[μ] fun x ↦ -l (v x) :=
    hY.mono fun x hx ↦ neg_nonneg.2 (hlK _ (PointedCone.subset_hull ⟨x, hx, rfl⟩))
  have hzero : ∀ᵐ x ∂μ, l (v x) = 0 := by
    have h := (integral_eq_zero_iff_of_nonneg_ae hnp (l.integrable_comp hv).neg).1
      (le_antisymm (by rw [integral_neg, l.integral_comp_comm hv]; linarith)
        (integral_nonneg_of_ae hnp))
    exact h.mono fun x hx ↦ by simpa using hx
  -- the induction hypothesis on `H = ker l`, through a projection `P` onto `H`
  set H := LinearMap.ker (l : E →ₗ[ℝ] ℝ)
  obtain ⟨P, hP⟩ := H.subtype.exists_leftInverse_of_injective H.ker_subtype
  have hPH (y : E) (hy : y ∈ H) : (P y : E) = y := by
    simpa using congrArg Subtype.val (LinearMap.congr_fun hP ⟨y, hy⟩)
  have hlt : finrank ℝ H < n := hn ▸ Submodule.finrank_lt fun h ↦
    hl0 (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.1 h))
  have hIH := ih _ hlt (E := H) (v := fun x ↦ P (v x)) (Y := {x | x ∈ Y ∧ l (v x) = 0})
    (hY.and hzero) rfl
  -- `P`, continuous as a linear map on a finite-dimensional space, commutes with the integral
  rw [show ∫ x, P (v x) ∂μ = P m from
    (LinearMap.toContinuousLinearMap P).integral_comp_comm hv] at hIH
  have hmH : m ∈ H := by
    simp only [H, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, m, ← l.integral_comp_comm hv]
    exact integral_eq_zero_of_ae hzero
  rw [← hPH m hmH]
  have hmap := Submodule.mem_map_of_mem (f := H.subtype.restrictScalars (Nonneg ℝ)) hIH
  rw [PointedCone.hull, Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨x, ⟨hxY, hx0⟩, rfl⟩, rfl⟩
  exact ⟨x, hxY, (hPH _ hx0).symm⟩

/-- **Richter's theorem.** For a function `v` with values in a finite-dimensional real normed space
`E` and a set `Y` carrying `μ`, there are at most `dim E` points `x ∈ Y` and weights `w x > 0` with
`∫ v dμ = ∑ₓ w x • v x`. (If `v` is not integrable, both sides are `0` with no points.) -/
theorem exists_finset_integral_eq_sum_smul (hY : ∀ᵐ x ∂μ, x ∈ Y) :
    ∃ s : Finset X, (s : Set X) ⊆ Y ∧ s.card ≤ finrank ℝ E ∧
      ∃ w : X → ℝ, (∀ x ∈ s, 0 < w x) ∧ ∫ x, v x ∂μ = ∑ x ∈ s, w x • v x := by
  classical
  obtain ⟨t, htY, c, hc⟩ :=
    (Submodule.mem_span_image_iff_exists_fun (Nonneg ℝ)).1 (integral_mem_hull_image (v := v) hY)
  obtain ⟨c', hc'0, -, hsum, hli⟩ := TauCeti.exists_nonneg_sum_smul_eq_and_linearIndepOn
    (fun i : t ↦ v i) (c := fun i ↦ (c i : ℝ)) fun i ↦ (c i).val_nonneg
  let w : X → ℝ := fun x ↦ if h : x ∈ t then c' ⟨x, h⟩ else 0
  have hw (i : t) : w i = c' i := by simp [w]
  refine ⟨(Finset.univ.filter fun i ↦ c' i ≠ 0).map (Function.Embedding.subtype _), ?_, ?_, w,
    ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    exact htY i.property
  · rw [Finset.card_map, ← Fintype.card_subtype]
    convert hli.fintype_card_le_finrank
    exact Function.mem_support.symm
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply]
    rintro _ ⟨i, hi, rfl⟩
    exact (hw i).symm ▸ (hc'0 i).lt_of_ne' hi
  · rw [Finset.sum_map, Finset.sum_filter_of_ne fun i _ h ↦ by rintro hi; simp [hw, hi] at h, ← hc]
    simp only [Function.Embedding.subtype_apply, hw, ← Nonneg.coe_smul, hsum]

/-- **The Richter–Tchakaloff theorem** (Schmüdgen, Theorem 1.24 and Corollary 1.25). Let `V` be a
finite-dimensional space of `μ`-integrable real functions on `X` and `Y` a set carrying `μ`. Then
there are at most `dim V` points `x ∈ Y` and weights `w x > 0` with `∫ f dμ = ∑ₓ w x f(x)` for
every `f ∈ V`. -/
theorem Measure.exists_finset_integral_eq_sum (μ : Measure X) (V : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ V] (hV : ∀ f ∈ V, Integrable f μ) (hY : μ Yᶜ = 0) :
    ∃ s : Finset X, (s : Set X) ⊆ Y ∧ s.card ≤ finrank ℝ V ∧
      ∃ w : X → ℝ, (∀ x ∈ s, 0 < w x) ∧ ∀ f ∈ V, ∫ x, f x ∂μ = ∑ x ∈ s, w x * f x := by
  set b := Module.finBasis ℝ V
  let v : X → Fin (finrank ℝ V) → ℝ := fun x i ↦ (b i : X → ℝ) x
  have hv : Integrable v μ := integrable_pi_iff.2 fun i ↦ hV _ (b i).property
  obtain ⟨s, hsY, hcard, w, hw, heq⟩ := exists_finset_integral_eq_sum_smul (v := v) (ae_iff.2 hY)
  refine ⟨s, hsY, by simpa using hcard, w, hw, fun f hf ↦ ?_⟩
  -- `f = L ∘ v` for the coordinate functional `L` of `f` in the basis `b`
  let L : (Fin (finrank ℝ V) → ℝ) →L[ℝ] ℝ :=
    ∑ i, b.repr ⟨f, hf⟩ i • ContinuousLinearMap.proj i
  have hfL (x : X) : f x = L (v x) := by
    have h := congrArg (fun g : V ↦ (g : X → ℝ) x) (b.sum_repr ⟨f, hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [← h]
    simp [L, v]
  simp only [hfL, L.integral_comp_comm hv, heq, _root_.map_sum, map_smul, smul_eq_mul]

end MeasureTheory
