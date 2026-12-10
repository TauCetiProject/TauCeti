/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.NumericalAnalysis.ConservationLaws.ConservativeScheme
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Monotone

/-!
# Order barriers for monotone and positive schemes

**The Harten–Hyman–Lax theorem.** A conservative scheme with numerical flux `F` of stencil
`(p, q)` and mesh ratio `μ` updates `v j` from the `p + q + 2` values `v (j - p - 1), …, v (j + q)`;
`TauCeti.schemeMap p q F μ` is this update as a function of those values, with `v j` in slot
`p + 1`. Let `hᵢ` be its partial derivatives at a constant state `u`. Then `∑ hᵢ = 1` and, for a
flux consistent with `f`, `∑ (i - p - 1) hᵢ = -μ f'(u)`. The coefficient
`TauCeti.hhlBeta p q F μ f u = ∑ (i - p - 1)² hᵢ - μ² f'(u)²` of the leading term of the one-step
defect is therefore the variance of the offsets `i - p - 1` under the weights `hᵢ`. If the scheme
is monotone near `u`, the weights are nonnegative, so `β(u) ≥ 0`, with equality exactly when a
single weight is nonzero. If `β` vanishes on an interval, then `μ f'` is integer-valued there and
`f` is affine with slope `k / μ` for an integer `k`: a monotone scheme of second order is an exact
translation.

**Godunov's barrier.** A semi-discretization `w_j' = (a / h) ∑ₖ γₖ w_{j+k}` of advection with
`a γₖ ≥ 0` for `k ≠ 0` and `∑ₖ k γₖ = -1` has `|∑ₖ k² γₖ| ≥ 1`, so it is at most first-order
accurate. A nonnegative stencil with the first three moments of a translation by `ν` cells is that
translation: `ν` is an integer and the stencil is a unit mass at `ν`.

## Main definitions

* `TauCeti.schemeMap p q F μ`: the update as a function of the `p + q + 2` values of the stencil.
* `TauCeti.hhlBeta p q F μ f u`: the Harten–Hyman–Lax coefficient.

## Main results

* `TauCeti.hhlBeta_nonneg`: for a consistent flux differentiable at the constant state `u` whose
  scheme map is monotone on `I ^ (p + q + 2)`, with `u` interior to `I`, `β(u) ≥ 0`, and
  `β(u) = 0` exactly when a single partial derivative `hᵢ` is nonzero; then `μ f'(u) = p + 1 - i`.
* `TauCeti.affine_of_hhlBeta_eq_zero`: under the same hypotheses on an interval `J ⊆ I` and for
  `μ ≠ 0`, if `β` vanishes on `J`, then `f` is affine on `J` with slope `k / μ`, `k` an integer.
* `TauCeti.one_le_abs_sum_sq_mul`: Godunov's barrier for positive semi-discretizations.
* `TauCeti.exists_int_eq_of_positive_stencil_secondMoment`: Godunov's barrier for nonnegative
  stencils.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, (3.34)–(3.41), pp. 112–114, and Theorem 3.10, p. 115.
* W. Hundsdorfer and J. G. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer, 2003, Chapter I, (3.25)–(3.26), p. 59,
  (7.6), p. 118, and §I.7, p. 119.
* The fully discrete barrier is adapted from `exists_int_eq_of_positive_stencil_secondMoment` in
  `NASC/ConservationLaws/Basic.lean` of B. Braams, `lean-NASC`,
  <https://github.com/bjbraams/lean-NASC>.
-/

public section

open Filter Set Topology

namespace TauCeti

/-! ### The scheme map and the Harten–Hyman–Lax coefficient -/

section SchemeMap

variable {p q : ℕ} {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ : ℝ} {f : ℝ → ℝ}

/-- The conservative scheme with numerical flux `F` of stencil `(p, q)` and mesh ratio `μ`, as a
function of the `p + q + 2` values `v (j - p - 1), …, v (j + q)`; slot `p + 1` holds `v j`. -/
noncomputable def schemeMap (p q : ℕ) (F : (Fin (p + q + 1) → ℝ) → ℝ) (μ : ℝ)
    (α : Fin (p + q + 2) → ℝ) : ℝ :=
  α ⟨p + 1, by omega⟩ - μ * (F (fun i ↦ α i.succ) - F (fun i ↦ α i.castSucc))

/-- The defining formula of `schemeMap`. -/
theorem schemeMap_def (p q : ℕ) (F : (Fin (p + q + 1) → ℝ) → ℝ) (μ : ℝ)
    (α : Fin (p + q + 2) → ℝ) :
    schemeMap p q F μ α =
      α ⟨p + 1, by omega⟩ - μ * (F (fun i ↦ α i.succ) - F (fun i ↦ α i.castSucc)) :=
  (rfl)

/-- The scheme map is the conservative update read off at `j` from the stencil values. -/
theorem schemeMap_eq_conservativeUpdate (p q : ℕ) (F : (Fin (p + q + 1) → ℝ) → ℝ) (μ : ℝ)
    (v : ℤ → ℝ) (j : ℤ) :
    schemeMap p q F μ (fun i ↦ v (j - (p + 1) + i)) = conservativeUpdate p q F μ v j := by
  simp only [schemeMap_def, conservativeUpdate_def, numericalFlux_def, Fin.val_succ,
    Fin.val_castSucc]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 2 <;> congr 1 <;> funext i <;> congr 1 <;> push_cast <;> ring

/-- A constant state is a fixed point of the scheme map. -/
@[simp]
theorem schemeMap_const (p q : ℕ) (F : (Fin (p + q + 1) → ℝ) → ℝ) (μ u : ℝ) :
    schemeMap p q F μ (fun _ ↦ u) = u := by
  simp [schemeMap_def]

/-- The Harten–Hyman–Lax coefficient `β(u) = ∑ᵢ (i - p - 1)² ∂ᵢH(u, …, u) - μ² f'(u)²`, where `H`
is the scheme map; it is the coefficient of the leading term of the one-step defect. -/
noncomputable def hhlBeta (p q : ℕ) (F : (Fin (p + q + 1) → ℝ) → ℝ) (μ : ℝ) (f : ℝ → ℝ)
    (u : ℝ) : ℝ :=
  (∑ i : Fin (p + q + 2), ((i : ℝ) - (p + 1)) ^ 2 *
    fderiv ℝ (schemeMap p q F μ) (fun _ ↦ u) (Pi.single i 1)) - μ ^ 2 * deriv f u ^ 2

/-- The defining formula of `hhlBeta`. -/
theorem hhlBeta_def (p q : ℕ) (F : (Fin (p + q + 1) → ℝ) → ℝ) (μ : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    hhlBeta p q F μ f u = (∑ i : Fin (p + q + 2), ((i : ℝ) - (p + 1)) ^ 2 *
      fderiv ℝ (schemeMap p q F μ) (fun _ ↦ u) (Pi.single i 1)) - μ ^ 2 * deriv f u ^ 2 :=
  (rfl)

/-- The derivative of the scheme map at a state `α` at which `F` is differentiable at both
flux arguments: `v ↦ v (p + 1) - μ (D₁ (v ∘ succ) - D₂ (v ∘ castSucc))`. -/
theorem hasFDerivAt_schemeMap {α : Fin (p + q + 2) → ℝ} {D₁ D₂ : (Fin (p + q + 1) → ℝ) →L[ℝ] ℝ}
    (h₁ : HasFDerivAt F D₁ fun i ↦ α i.succ) (h₂ : HasFDerivAt F D₂ fun i ↦ α i.castSucc) :
    HasFDerivAt (schemeMap p q F μ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨p + 1, by omega⟩ - μ •
        (D₁.comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.succ) -
          D₂.comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.castSucc))) α := by
  have hs : HasFDerivAt (fun α : Fin (p + q + 2) → ℝ ↦ fun i ↦ α i.succ)
      (ContinuousLinearMap.pi fun i : Fin (p + q + 1) ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i.succ) α :=
    (ContinuousLinearMap.pi fun i : Fin (p + q + 1) ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i.succ).hasFDerivAt
  have hc : HasFDerivAt (fun α : Fin (p + q + 2) → ℝ ↦ fun i ↦ α i.castSucc)
      (ContinuousLinearMap.pi fun i : Fin (p + q + 1) ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i.castSucc) α :=
    (ContinuousLinearMap.pi fun i : Fin (p + q + 1) ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i.castSucc).hasFDerivAt
  exact (hasFDerivAt_apply _ α).sub (((h₁.comp α hs).sub (h₂.comp α hc)).const_smul μ)

/-- The derivative of the scheme map at a constant state `u` at which `F` is differentiable:
`v ↦ v (p + 1) - μ D (v ∘ succ - v ∘ castSucc)` with `D` the derivative of `F` at `(u, …, u)`. -/
theorem fderiv_schemeMap_const_apply {u : ℝ} (hF : DifferentiableAt ℝ F fun _ ↦ u)
    (v : Fin (p + q + 2) → ℝ) :
    fderiv ℝ (schemeMap p q F μ) (fun _ ↦ u) v =
      v ⟨p + 1, by omega⟩ - μ * fderiv ℝ F (fun _ ↦ u) fun i ↦ v i.succ - v i.castSucc := by
  rw [(hasFDerivAt_schemeMap (μ := μ) hF.hasFDerivAt hF.hasFDerivAt).fderiv]
  simp [← map_sub, Pi.sub_def]

/-- If a numerical flux `F` consistent with `f` is differentiable at the constant state
`(u, …, u)`, then `f` is differentiable at `u`, with derivative the derivative of `F` there in the
direction `(1, …, 1)`. -/
theorem IsConsistentFlux.hasDerivAt {ι : Type*} [Finite ι] {F : (ι → ℝ) → ℝ}
    (hcons : IsConsistentFlux F f) {u : ℝ} (hF : DifferentiableAt ℝ F fun _ ↦ u) :
    HasDerivAt f (fderiv ℝ F (fun _ ↦ u) fun _ ↦ 1) u := by
  have := Fintype.ofFinite ι
  have hdiag : HasDerivAt (fun t : ℝ ↦ fun _ : ι ↦ t) (fun _ ↦ 1) u :=
    hasDerivAt_pi.2 fun _ ↦ hasDerivAt_id u
  have h := HasFDerivAt.comp_hasDerivAt (x := u) hF.hasFDerivAt hdiag
  rwa [show (F ∘ fun t ↦ fun _ ↦ t) = f from funext (isConsistentFlux_iff.1 hcons)] at h

/-- At a constant state, the partial derivatives of the scheme map sum to `1`. -/
theorem sum_fderiv_schemeMap_const {u : ℝ} (hF : DifferentiableAt ℝ F fun _ ↦ u) :
    ∑ i, fderiv ℝ (schemeMap p q F μ) (fun _ ↦ u) (Pi.single i 1) = 1 := by
  rw [← map_sum, Finset.univ_sum_single (fun _ ↦ (1 : ℝ)), fderiv_schemeMap_const_apply hF]
  simp only [sub_self, sub_eq_self, mul_eq_zero]
  exact Or.inr (map_zero _)

/-- For a flux consistent with `f` and differentiable at the constant state `u`, the first moment
of the partial derivatives of the scheme map about slot `p + 1` is `-μ f'(u)`. -/
theorem sum_offset_mul_fderiv_schemeMap_const (hcons : IsConsistentFlux F f) {u : ℝ}
    (hF : DifferentiableAt ℝ F fun _ ↦ u) :
    ∑ i : Fin (p + q + 2), ((i : ℝ) - (p + 1)) *
      fderiv ℝ (schemeMap p q F μ) (fun _ ↦ u) (Pi.single i 1) = -(μ * deriv f u) := by
  -- The sum is the derivative applied to the vector of offsets.
  have h : ∀ i : Fin (p + q + 2), ((i : ℝ) - (p + 1)) *
      fderiv ℝ (schemeMap p q F μ) (fun _ ↦ u) (Pi.single i 1) =
        fderiv ℝ (schemeMap p q F μ) (fun _ ↦ u) (Pi.single i ((i : ℝ) - (p + 1))) := fun i ↦ by
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [Finset.sum_congr rfl fun i _ ↦ h i, ← map_sum,
    Finset.univ_sum_single (fun i : Fin (p + q + 2) ↦ (i : ℝ) - (p + 1)),
    fderiv_schemeMap_const_apply hF, (hcons.hasDerivAt hF).deriv]
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring_nf

/-- **Harten–Hyman–Lax, the coefficient.** Let `F` be a numerical flux consistent with `f`,
differentiable at the constant state `(u, …, u)`, whose scheme map is monotone on `I ^ (p + q + 2)`,
with `u` interior to `I`. Then `β(u) ≥ 0`, and `β(u) = 0` exactly when a single partial derivative
`hᵢ` of the scheme map at `(u, …, u)` is nonzero; then `μ f'(u) = p + 1 - i`. -/
theorem hhlBeta_nonneg (hcons : IsConsistentFlux F f) {I : Set ℝ}
    (hmono : MonotoneOn (schemeMap p q F μ) (Set.pi univ fun _ ↦ I)) {u : ℝ}
    (hu : u ∈ interior I) (hF : DifferentiableAt ℝ F fun _ ↦ u) :
    0 ≤ hhlBeta p q F μ f u ∧
      (hhlBeta p q F μ f u = 0 ↔ ∃ i, (∀ i', i' ≠ i →
        fderiv ℝ (schemeMap p q F μ) (fun _ ↦ u) (Pi.single i' 1) = 0) ∧
          μ * deriv f u = (p + 1 : ℝ) - i) := by
  set h : Fin (p + q + 2) → ℝ := fun i ↦ fderiv ℝ (schemeMap p q F μ) (fun _ ↦ u) (Pi.single i 1)
  set w : Fin (p + q + 2) → ℝ := fun i ↦ (i : ℝ) - (p + 1)
  set m := ∑ i, w i * h i with hmdef
  -- Monotonicity near `(u, …, u)` makes the weights `hᵢ` nonnegative.
  have h0 : ∀ i, 0 ≤ h i := fun i ↦
    (monotone_iff_map_nonneg _).1 ((hasFDerivAt_schemeMap (μ := μ) (α := fun _ ↦ u)
      hF.hasFDerivAt hF.hasFDerivAt).differentiableAt.hasFDerivAt.monotone_of_monotoneOn hmono
        (set_pi_mem_nhds finite_univ fun _ _ ↦ mem_interior_iff_mem_nhds.1 hu)) _
      (Pi.single_nonneg.2 zero_le_one)
  have h1 : ∑ i, h i = 1 := sum_fderiv_schemeMap_const hF
  have hm : μ * deriv f u = -m := by
    have h' : m = -(μ * deriv f u) := sum_offset_mul_fderiv_schemeMap_const hcons hF
    rw [h', neg_neg]
  -- `β` is the variance `∑ hᵢ (wᵢ - m)²` of the offsets `wᵢ` under the weights `hᵢ`.
  have hvar : hhlBeta p q F μ f u = ∑ i, h i * (w i - m) ^ 2 := by
    have : ∀ i, h i * (w i - m) ^ 2 = w i ^ 2 * h i - 2 * m * (w i * h i) + m ^ 2 * h i :=
      fun i ↦ by ring
    have e : hhlBeta p q F μ f u = ∑ i, w i ^ 2 * h i - (μ * deriv f u) ^ 2 := by
      rw [hhlBeta_def, mul_pow]
    rw [e, hm, Finset.sum_congr rfl fun i _ ↦ this i, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, ← hmdef]
    ring
  have hterm : ∀ i, 0 ≤ h i * (w i - m) ^ 2 := fun i ↦ mul_nonneg (h0 i) (sq_nonneg _)
  refine ⟨hvar ▸ Finset.sum_nonneg fun i _ ↦ hterm i, ?_⟩
  rw [hvar, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i]
  have hw : Function.Injective w := fun i j hij ↦ Fin.ext (by exact_mod_cast sub_left_injective hij)
  constructor
  · intro hzero
    -- A weight that is nonzero sits at an offset equal to the mean.
    have hmean : ∀ i, h i ≠ 0 → w i = m := fun i hi ↦
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 (hzero i (Finset.mem_univ i))).resolve_left hi))
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.symm ▸ one_ne_zero)
    refine ⟨i, fun i' hi' ↦ by_contra fun h' ↦ hi' (hw ((hmean i' h').trans (hmean i hi).symm)),
      ?_⟩
    rw [hm, ← hmean i hi]
    ring
  · rintro ⟨i, hi, -⟩ j -
    have hi' : ∀ i', i' ≠ i → h i' = 0 := hi
    -- With a single nonzero weight, that weight is `1` and the mean is its offset.
    have hsum : ∀ c : Fin (p + q + 2) → ℝ, ∑ k, c k * h k = c i * h i := fun c ↦
      Finset.sum_eq_single i (fun k _ hk ↦ by rw [hi' k hk, mul_zero]) (by simp)
    have hhi : h i = 1 := by simpa using (hsum fun _ ↦ 1).symm.trans (by simpa using h1)
    have hmi : m = w i := by rw [hmdef, hsum w, hhi, mul_one]
    by_cases hj : j = i
    · rw [hj, hmi, sub_self]
      ring
    · rw [hi' j hj, zero_mul]

/-- Under the hypotheses of the translation case, `μ f'` takes one integer value `k` on the interior
of the interval `J`: there it takes integer values, and it has the intermediate value property. -/
private theorem integer_mul_deriv_const_of_hhlBeta_eq_zero (hcons : IsConsistentFlux F f)
    {I J : Set ℝ} (hmono : MonotoneOn (schemeMap p q F μ) (Set.pi univ fun _ ↦ I))
    (hJ : Convex ℝ J) (hJI : J ⊆ I) (hF : ∀ u ∈ interior J, DifferentiableAt ℝ F fun _ ↦ u)
    (hβ : ∀ u ∈ interior J, hhlBeta p q F μ f u = 0) {u₁ : ℝ} (hu₁ : u₁ ∈ interior J) :
    ∃ k : ℤ, ∀ u ∈ interior J, μ * deriv f u = k := by
  have hint : ∀ u ∈ interior J, ∃ k : ℤ, μ * deriv f u = k := fun u hu ↦ by
    obtain ⟨i, -, hi⟩ := ((hhlBeta_nonneg hcons hmono (interior_mono hJI hu) (hF u hu)).2).1
      (hβ u hu)
    exact ⟨p + 1 - i, by rw [hi]; push_cast; ring⟩
  -- The image of the interior under `μ f'` is convex (Darboux) and consists of integers.
  have hconv : Convex ℝ ((fun u ↦ μ * deriv f u) '' interior J) := by
    have h := (hJ.interior.image_deriv fun u hu ↦ ((hcons.hasDerivAt (hF u hu))).differentiableAt
      ).smul μ
    rwa [← Set.image_smul, Set.image_image] at h
  obtain ⟨k, hk⟩ := hint u₁ hu₁
  refine ⟨k, fun u hu ↦ ?_⟩
  obtain ⟨m, hm⟩ := hint u hu
  rw [hm]
  -- Two distinct integers in a convex set would force a half-integer into it.
  by_contra hne
  have hne' : m ≠ k := fun h ↦ hne (by rw [h])
  have hhalf : ∀ a b : ℤ, a < b → (a : ℝ) ∈ (fun u ↦ μ * deriv f u) '' interior J →
      (b : ℝ) ∈ (fun u ↦ μ * deriv f u) '' interior J → False := fun a b hab ha hb ↦ by
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have hmem : (a : ℝ) + 2⁻¹ ∈ Icc (a : ℝ) b := ⟨by linarith, by linarith⟩
    obtain ⟨v, hv, hv'⟩ := hconv.ordConnected.out ha hb hmem
    obtain ⟨j, hj⟩ := hint v hv
    have h' : (j : ℝ) = a + 2⁻¹ := hj ▸ hv'
    have hcast : ((2 * j : ℤ) : ℝ) = ((2 * a + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [h']
    have : 2 * j = 2 * a + 1 := by exact_mod_cast hcast
    omega
  rcases lt_or_gt_of_ne hne' with h | h
  · exact hhalf m k h ⟨u, hu, hm⟩ ⟨u₁, hu₁, hk⟩
  · exact hhalf k m h ⟨u₁, hu₁, hk⟩ ⟨u, hu, hm⟩

/-- **Harten–Hyman–Lax, the translation case.** Let `F` be a numerical flux consistent with `f`,
differentiable at `(u, …, u)` for every `u` in an interval `J ⊆ I`, whose scheme map is monotone
on `I ^ (p + q + 2)`, and let `μ ≠ 0`. If `β` vanishes on `J`, then `f` is affine on `J` with
slope `k / μ` for an integer `k`. -/
theorem affine_of_hhlBeta_eq_zero (hcons : IsConsistentFlux F f) {I J : Set ℝ}
    (hmono : MonotoneOn (schemeMap p q F μ) (Set.pi univ fun _ ↦ I)) (hμ : μ ≠ 0)
    (hJc : IsPreconnected J) (hJI : J ⊆ I) (hF : ∀ u ∈ J, DifferentiableAt ℝ F fun _ ↦ u)
    (hβ : ∀ u ∈ J, hhlBeta p q F μ f u = 0) :
    ∃ (k : ℤ) (b : ℝ), ∀ u ∈ J, f u = k / μ * u + b := by
  have hJ : Convex ℝ J := hJc.ordConnected.convex
  have hdf : ∀ u ∈ J, HasDerivAt f _ u := fun u hu ↦ hcons.hasDerivAt (hF u hu)
  rcases (interior J).eq_empty_or_nonempty with hK | ⟨u₁, hu₁⟩
  · -- An interval with empty interior has at most one point.
    have hsub : J.Subsingleton := fun a ha b hb ↦ by
      by_contra hab
      rcases lt_or_gt_of_ne hab with h | h
      · exact (eq_empty_iff_forall_notMem.1 hK) ((a + b) / 2) (interior_mono
          (hJ.ordConnected.out ha hb) (by rw [interior_Icc]; constructor <;> linarith))
      · exact (eq_empty_iff_forall_notMem.1 hK) ((a + b) / 2) (interior_mono
          (hJ.ordConnected.out hb ha) (by rw [interior_Icc]; constructor <;> linarith))
    rcases J.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · exact ⟨0, 0, fun u hu ↦ hu.elim⟩
    · exact ⟨0, f u₀, fun u hu ↦ by simp [hsub hu hu₀]⟩
  obtain ⟨k, hk⟩ := integer_mul_deriv_const_of_hhlBeta_eq_zero hcons hmono hJ hJI
    (fun u hu ↦ hF u (interior_subset hu)) (fun u hu ↦ hβ u (interior_subset hu)) hu₁
  -- `f - (k / μ) id` has derivative zero on the interior of `J`, hence is constant there.
  set g : ℝ → ℝ := fun u ↦ f u - k / μ * u
  have hdg : ∀ u ∈ J, HasDerivAt g (deriv f u - k / μ) u := fun u hu ↦ by
    have h := (hdf u hu).sub ((hasDerivAt_id u).const_mul ((k : ℝ) / μ))
    rw [mul_one] at h
    rw [(hdf u hu).deriv]
    exact h
  obtain ⟨b, hb⟩ := isOpen_interior.exists_is_const_of_deriv_eq_zero
    hJ.interior.isPreconnected (fun u hu ↦ (hdg u (interior_subset hu)).differentiableAt
      |>.differentiableWithinAt) fun u hu ↦ by
        rw [(hdg u (interior_subset hu)).deriv, ← hk u hu, mul_div_cancel_left₀ _ hμ, sub_self,
          Pi.zero_apply]
  -- Every point of `J` is a limit of interior points, and `g` is continuous there.
  refine ⟨k, b, fun u hu ↦ ?_⟩
  have hcl : u ∈ closure (interior J) := by
    rw [hJ.closure_interior_eq_closure_of_nonempty_interior ⟨u₁, hu₁⟩]
    exact subset_closure hu
  have hgu := (hdg u hu).continuousAt.continuousWithinAt.mem_closure_image hcl
  have himg : g '' interior J ⊆ {b} := by
    rintro _ ⟨v, hv, rfl⟩
    exact hb v hv
  have := closure_mono himg hgu
  rw [closure_singleton, mem_singleton_iff] at this
  linarith [show g u = f u - k / μ * u from rfl]

end SchemeMap

/-! ### Godunov's barrier -/

section Godunov

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Godunov's barrier, semi-discrete.** For a semi-discretization `w_j' = (a / h) ∑ₖ γₖ w_{j+k}`
of advection with `a ≠ 0`, positivity `a γₖ ≥ 0` for `k ≠ 0` and first-order consistency
`∑ₖ k γₖ = -1`, the second moment satisfies `|∑ₖ k² γₖ| ≥ 1`; in particular the second-order
condition `∑ₖ k² γₖ = 0` fails. -/
theorem one_le_abs_sum_sq_mul (s : Finset ℤ) (γ : ℤ → R) {a : R} (ha : a ≠ 0)
    (hpos : ∀ k ∈ s, k ≠ 0 → 0 ≤ a * γ k) (h1 : ∑ k ∈ s, (k : R) * γ k = -1) :
    1 ≤ |∑ k ∈ s, (k : R) ^ 2 * γ k| := by
  -- All terms `k² γₖ` have the sign of `a`, so the absolute value of the sum is `∑ k² |γₖ|`.
  have hsign : ∀ k ∈ s, 0 ≤ a * ((k : R) ^ 2 * γ k) := fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [mul_left_comm]
      exact mul_nonneg (sq_nonneg _) (hpos k hk hk0)
  have habs : |∑ k ∈ s, (k : R) ^ 2 * γ k| = ∑ k ∈ s, (k : R) ^ 2 * |γ k| := by
    refine mul_left_cancel₀ (abs_ne_zero.2 ha) ?_
    rw [← abs_mul, Finset.mul_sum, Finset.mul_sum, abs_of_nonneg (Finset.sum_nonneg hsign)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← abs_of_nonneg (hsign k hk), abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (k : R))]
  have hle : ∀ k ∈ s, |(k : R) * γ k| ≤ (k : R) ^ 2 * |γ k| := fun k _ ↦ by
    have hk2 : |(k : R)| ≤ (k : R) ^ 2 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk1 : (1 : R) ≤ |(k : R)| := by exact_mod_cast Int.one_le_abs hk0
        nlinarith [sq_abs (k : R), abs_nonneg (k : R)]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hk2 (abs_nonneg _)
  calc (1 : R) = |∑ k ∈ s, (k : R) * γ k| := by rw [h1, abs_neg, abs_one]
    _ ≤ ∑ k ∈ s, |(k : R) * γ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ s, (k : R) ^ 2 * |γ k| := Finset.sum_le_sum hle
    _ = |∑ k ∈ s, (k : R) ^ 2 * γ k| := habs.symm

/-- **Godunov's barrier, fully discrete.** A nonnegative stencil `c` with the first three moments
of the translation by `ν` cells, `∑ₖ cₖ = 1`, `∑ₖ k cₖ = ν` and `∑ₖ k² cₖ = ν²`, is that
translation: `ν` is an integer and the stencil is a unit mass at `ν`. -/
theorem exists_int_eq_of_positive_stencil_secondMoment (s : Finset ℤ) (c : ℤ → R) (ν : R)
    (hc : ∀ k ∈ s, 0 ≤ c k) (h0 : ∑ k ∈ s, c k = 1) (h1 : ∑ k ∈ s, (k : R) * c k = ν)
    (h2 : ∑ k ∈ s, (k : R) ^ 2 * c k = ν ^ 2) :
    ∃ k ∈ s, (k : R) = ν ∧ c k = 1 ∧ ∀ k' ∈ s, k' ≠ k → c k' = 0 := by
  -- The variance `∑ₖ cₖ (k - ν)²` vanishes.
  have hvar : ∑ k ∈ s, c k * ((k : R) - ν) ^ 2 = 0 := by
    have hexp (k : ℤ) : c k * ((k : R) - ν) ^ 2 =
        (k : R) ^ 2 * c k - 2 * ν * ((k : R) * c k) + ν ^ 2 * c k := by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, h1, h0]
    ring
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    fun k hk ↦ mul_nonneg (hc k hk) (sq_nonneg ((k : R) - ν))).mp hvar
  have hsupp (k : ℤ) (hk : k ∈ s) (hck : c k ≠ 0) : (k : R) = ν :=
    sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp (hzero k hk)).resolve_left hck))
  obtain ⟨k, hk, hck⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h0.symm ▸ one_ne_zero)
  have hother (k' : ℤ) (hk' : k' ∈ s) (hne : k' ≠ k) : c k' = 0 :=
    by_contra fun h ↦ hne (Int.cast_injective ((hsupp k' hk' h).trans (hsupp k hk hck).symm))
  refine ⟨k, hk, hsupp k hk hck, ?_, hother⟩
  rwa [Finset.sum_eq_single k (fun k' hk' hne ↦ hother k' hk' hne) (absurd hk)] at h0

end Godunov

end TauCeti
