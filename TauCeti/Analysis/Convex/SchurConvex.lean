/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Algebra.Order.BigOperators.Majorization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.HardyLittlewoodPolya
import TauCeti.Analysis.Convex.Majorization

/-!
# Schur-convex functions and the Schur–Ostrowski criterion

A function `φ` on a set `s` of real tuples is *Schur-convex* on `s` (`TauCeti.SchurConvexOn s φ`)
when `φ x ≤ φ y` for all `x, y ∈ s` with `x ≺ y` (`TauCeti.Majorizes x y`). Since `x` and every
rearrangement `x ∘ σ` majorize each other, a Schur-convex function is symmetric wherever both
points lie in `s`.

For an order-connected `I ⊆ ℝ` and `φ` differentiable on `Iⁿ = Set.univ.pi fun _ ↦ I`, the
**Schur–Ostrowski criterion** says that `φ` is Schur-convex on `Iⁿ` exactly when it is symmetric
on `Iⁿ` and `(x i - x j) (∂ᵢφ (x) - ∂ⱼφ (x)) ≥ 0` for all `x ∈ Iⁿ` and all `i, j`. The partial
derivatives are those of `fderivWithin ℝ φ Iⁿ`, which is `fderiv ℝ φ` when `I` is open.

* Necessity: the segment from `x` to `x ∘ Equiv.swap i j` stays in `Iⁿ` and is majorized by `x`,
  so `φ` is maximal at `x` along it, and its derivative at `x` in the direction of the segment is
  nonpositive. This holds without any differentiability hypothesis, because `fderivWithin` is `0`
  where `φ` is not differentiable.
* Sufficiency: a Robin Hood transfer of `δ` from `x i` to `x j ≤ x i` moves along the line
  `x + t • (eⱼ - eᵢ)`. By symmetry we may take `δ ≤ (x i - x j) / 2`, and along that part of the
  line the sign condition makes `φ` nonincreasing. Every `x ≺ y` is reached from `y` by finitely
  many transfers (`TauCeti.Majorizes.mem_of_forall_robinHood_mem`).

A symmetric function that is convex on a convex set closed under rearrangements is Schur-convex
there (`ConvexOn.schurConvexOn`), by Rado's theorem
(`TauCeti.mem_convexHull_range_comp_perm_iff_majorizes`).

## Main definitions

* `TauCeti.SchurConvexOn s φ`: `φ` is Schur-convex on `s`.

## Main results

* `TauCeti.SchurConvexOn.apply_comp_perm`: Schur-convex functions are symmetric.
* `TauCeti.SchurConvexOn.mul_fderivWithin_sub_nonneg`: the sign condition is necessary.
* `TauCeti.schurConvexOn_pi_of_mul_fderivWithin_sub_nonneg`: symmetry and the sign condition are
  sufficient.
* `TauCeti.schurConvexOn_pi_iff_fderivWithin`, `TauCeti.schurConvexOn_iff_fderiv`: the
  **Schur–Ostrowski criterion**, for order-connected and for open `I`.
* `ConvexOn.schurConvexOn`: symmetric convex functions are Schur-convex.

## References

* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), 3.A.4 (p. 84) and 3.C.2 (p. 97).
* C. P. Niculescu, L.-E. Persson, *Convex Functions and Their Applications*, 2nd ed., Springer
  (2018), Theorem 4.3.3 (p. 198).
* A. M. Ostrowski, Sur quelques applications des fonctions convexes et concaves au sens de
  I. Schur, *J. Math. Pures Appl.* (9) **31** (1952), 253–292.
-/

public section

open Set Function

namespace TauCeti

variable {ι β : Type*} [Fintype ι]

/-- `φ` is *Schur-convex* on `s`: `φ x ≤ φ y` whenever `x, y ∈ s` and `x` is majorized by `y`. -/
def SchurConvexOn [Preorder β] (s : Set (ι → ℝ)) (φ : (ι → ℝ) → β) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Majorizes x y → φ x ≤ φ y

section Preorder

variable [Preorder β] {s t : Set (ι → ℝ)} {φ : (ι → ℝ) → β}

/-- Unfolding `SchurConvexOn`. -/
theorem schurConvexOn_iff :
    SchurConvexOn s φ ↔ ∀ x ∈ s, ∀ y ∈ s, Majorizes x y → φ x ≤ φ y :=
  Iff.rfl

/-- A Schur-convex function is monotone for majorization on its set. -/
theorem SchurConvexOn.apply_le (h : SchurConvexOn s φ) {x y : ι → ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : Majorizes x y) : φ x ≤ φ y :=
  h x hx y hy hxy

/-- Schur-convexity passes to subsets. -/
theorem SchurConvexOn.mono (h : SchurConvexOn t φ) (hst : s ⊆ t) : SchurConvexOn s φ :=
  fun x hx y hy hxy ↦ h x (hst hx) y (hst hy) hxy

end Preorder

/-- **Schur-convex functions are symmetric**: if `x` and its rearrangement `x ∘ σ` both lie in
`s`, then `φ (x ∘ σ) = φ x`, since each of the two majorizes the other. -/
theorem SchurConvexOn.apply_comp_perm [PartialOrder β] {s : Set (ι → ℝ)} {φ : (ι → ℝ) → β}
    (h : SchurConvexOn s φ) {x : ι → ℝ} (hx : x ∈ s) (σ : Equiv.Perm ι) (hxσ : x ∘ σ ∈ s) :
    φ (x ∘ σ) = φ x :=
  le_antisymm (h _ hxσ _ hx ((majorizes_comp_perm_left_iff σ).2 (.refl x)))
    (h _ hx _ hxσ ((majorizes_comp_perm_right_iff σ).2 (.refl x)))

/-- **Symmetric convex functions are Schur-convex.** If `s` is closed under rearrangements and
`φ` is convex on `s` and invariant under rearrangements of the points of `s`, then `φ` is
Schur-convex on `s`. -/
theorem _root_.ConvexOn.schurConvexOn [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module ℝ β] [IsStrictOrderedModule ℝ β] {s : Set (ι → ℝ)} {φ : (ι → ℝ) → β}
    (hφ : ConvexOn ℝ s φ) (hs : ∀ x ∈ s, ∀ σ : Equiv.Perm ι, x ∘ σ ∈ s)
    (hsym : ∀ x ∈ s, ∀ σ : Equiv.Perm ι, φ (x ∘ σ) = φ x) : SchurConvexOn s φ := by
  intro x _ y hy hxy
  -- By Rado's theorem `x` is a convex combination of rearrangements `y ∘ τ k` of `y`; apply
  -- Jensen's inequality.
  obtain ⟨κ, _, w, z, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1
    ((mem_convexHull_range_comp_perm_iff_majorizes x y).2 hxy)
  choose τ hτ using hz
  calc φ (∑ k, w k • z k) ≤ ∑ k, w k • φ (z k) :=
        hφ.map_sum_le (fun k _ ↦ hw₀ k) hw₁ fun k _ ↦ hτ k ▸ hs y hy (τ k)
    _ = ∑ k, w k • φ y := Finset.sum_congr rfl fun k _ ↦ by rw [← hτ k, hsym y hy]
    _ = φ y := by rw [← Finset.sum_smul, hw₁, one_smul]

private lemma comp_mem_univ_pi_const {α β γ : Type*} {s : Set γ} {x : α → γ}
    (hx : x ∈ univ.pi fun _ ↦ s) (f : β → α) : x ∘ f ∈ univ.pi fun _ ↦ s :=
  mem_univ_pi.2 fun k ↦ mem_univ_pi.1 hx (f k)

section SchurOstrowski

variable [DecidableEq ι] {I : Set ℝ} {φ : (ι → ℝ) → ℝ}

/-- **Necessity of the Schur–Ostrowski sign condition.** If `φ` is Schur-convex on `Iⁿ` for an
order-connected `I`, then `(x i - x j) (∂ᵢφ (x) - ∂ⱼφ (x)) ≥ 0` at every `x ∈ Iⁿ`, for the
derivative `fderivWithin ℝ φ Iⁿ x`; where `φ` is not differentiable within `Iⁿ` at `x`, that
derivative is `0` and the inequality is trivial. -/
theorem SchurConvexOn.mul_fderivWithin_sub_nonneg (hI : I.OrdConnected)
    (h : SchurConvexOn (univ.pi fun _ ↦ I) φ) {x : ι → ℝ} (hx : x ∈ univ.pi fun _ ↦ I)
    (i j : ι) :
    0 ≤ (x i - x j) * (fderivWithin ℝ φ (univ.pi fun _ ↦ I) x (Pi.single i 1) -
      fderivWithin ℝ φ (univ.pi fun _ ↦ I) x (Pi.single j 1)) := by
  set S := univ.pi fun _ : ι ↦ I
  by_cases hd : DifferentiableWithinAt ℝ φ S x
  swap
  · simp [fderivWithin_zero_of_not_differentiableWithinAt hd]
  -- Along the segment from `x` to `x ∘ swap i j`, inside `S` and majorized by `x`, `φ` is
  -- maximal at `x`.
  have hx' : x ∘ Equiv.swap i j ∈ S := comp_mem_univ_pi_const hx _
  have hseg : segment ℝ x (x ∘ Equiv.swap i j) ⊆ S :=
    (convex_pi fun _ _ ↦ hI.convex).segment_subset hx hx'
  have hmaj : segment ℝ x (x ∘ Equiv.swap i j) ⊆ {z | Majorizes z x} :=
    (convex_setOf_majorizes x).segment_subset (Majorizes.refl x)
      ((majorizes_comp_perm_left_iff _).2 (.refl x))
  have hmax : IsLocalMaxOn φ (segment ℝ x (x ∘ Equiv.swap i j)) x :=
    (isMaxOn_iff.2 fun z hz ↦ h z (hseg hz) x hx (hmaj hz)).isLocalMaxOn
  have hle := hmax.hasFDerivWithinAt_nonpos (hd.hasFDerivWithinAt.mono hseg)
    (sub_mem_posTangentConeAt_of_segment_subset subset_rfl)
  have hdir : x ∘ Equiv.swap i j - x = (x i - x j) • (Pi.single j 1 - Pi.single i 1) := by
    rw [← robinHood_sub_eq_comp_swap, robinHood_eq_add_smul, add_sub_cancel_left]
  rw [hdir, map_smul, map_sub, smul_eq_mul] at hle
  simpa only [← mul_neg, neg_sub] using neg_nonneg.mpr hle

omit [Fintype ι] in
/-- Under the hypotheses of the Schur–Ostrowski criterion, a Robin Hood transfer of `δ` from
`z i` to `z j ≤ z i`, with `0 ≤ δ ≤ z i - z j`, does not increase `φ`. -/
private theorem apply_robinHood_le [Finite ι] (hI : I.OrdConnected)
    (hφ : DifferentiableOn ℝ φ (univ.pi fun _ ↦ I))
    (hsym : ∀ x ∈ univ.pi (fun _ ↦ I), ∀ σ : Equiv.Perm ι, φ (x ∘ σ) = φ x)
    (hsign : ∀ x ∈ univ.pi (fun _ ↦ I), ∀ i j, 0 ≤ (x i - x j) *
      (fderivWithin ℝ φ (univ.pi fun _ ↦ I) x (Pi.single i 1) -
        fderivWithin ℝ φ (univ.pi fun _ ↦ I) x (Pi.single j 1)))
    {z : ι → ℝ} (hz : z ∈ univ.pi fun _ ↦ I) {i j : ι} {δ : ℝ} (h₀ : 0 ≤ δ)
    (h₁ : δ ≤ z i - z j) : φ (robinHood z i j δ) ≤ φ z := by
  have := Fintype.ofFinite ι
  set S := univ.pi fun _ : ι ↦ I
  rcases eq_or_ne i j with rfl | hij
  · simp
  -- By symmetry, transferring `δ` or `z i - z j - δ` gives the same value.
  wlog hδ : δ ≤ (z i - z j) / 2 generalizing δ
  · rw [robinHood_eq_robinHood_sub_comp_swap,
      hsym _ (robinHood_mem_pi hI hz (by linarith) (by linarith))]
    exact this (by linarith) (by linarith) (by linarith)
  set v : ι → ℝ := Pi.single j 1 - Pi.single i 1
  have hmaps : MapsTo (fun t : ℝ ↦ z + t • v) (Icc 0 δ) S := fun t ht ↦ by
    simpa only [v, ← robinHood_eq_add_smul] using
      robinHood_mem_pi hI hz ht.1 (by linarith [ht.2])
  -- Along the line `z + t • v`, the derivative `∂ⱼφ - ∂ᵢφ` is nonpositive for `t < δ`.
  have hanti : AntitoneOn (fun t : ℝ ↦ φ (z + t • v)) (Icc 0 δ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 δ)
      (hφ.continuousOn.comp (by fun_prop) hmaps) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (f' := fun t ↦ fderivWithin ℝ φ S (z + t • v) ((1 : ℝ) • v))
    · rw [interior_Icc] at ht
      exact HasFDerivWithinAt.comp_hasDerivWithinAt t
        (hφ _ (hmaps (Ioo_subset_Icc_self ht))).hasFDerivWithinAt
        (((hasDerivAt_id t).smul_const v).const_add z).hasDerivWithinAt
        (hmaps.mono_left interior_subset)
    · rw [interior_Icc] at ht
      have hw := hsign _ (hmaps (Ioo_subset_Icc_self ht)) i j
      have hpos : 0 < (z + t • v) i - (z + t • v) j := by
        simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, smul_eq_mul]
        linarith [ht.2]
      rw [one_smul, map_sub]
      linarith [(mul_nonneg_iff_of_pos_left hpos).1 hw]
  have h := hanti (left_mem_Icc.2 h₀) (right_mem_Icc.2 h₀) h₀
  simpa only [v, ← robinHood_eq_add_smul, robinHood_zero] using h

/-- **Sufficiency in the Schur–Ostrowski criterion.** Let `I ⊆ ℝ` be order-connected and `φ`
differentiable on `Iⁿ`. If `φ` is symmetric on `Iⁿ` and
`(x i - x j) (∂ᵢφ (x) - ∂ⱼφ (x)) ≥ 0` for all `x ∈ Iⁿ` and all `i, j`, with the derivative
`fderivWithin ℝ φ Iⁿ x`, then `φ` is Schur-convex on `Iⁿ`. -/
theorem schurConvexOn_pi_of_mul_fderivWithin_sub_nonneg (hI : I.OrdConnected)
    (hφ : DifferentiableOn ℝ φ (univ.pi fun _ ↦ I))
    (hsym : ∀ x ∈ univ.pi (fun _ ↦ I), ∀ σ : Equiv.Perm ι, φ (x ∘ σ) = φ x)
    (hsign : ∀ x ∈ univ.pi (fun _ ↦ I), ∀ i j, 0 ≤ (x i - x j) *
      (fderivWithin ℝ φ (univ.pi fun _ ↦ I) x (Pi.single i 1) -
        fderivWithin ℝ φ (univ.pi fun _ ↦ I) x (Pi.single j 1))) :
    SchurConvexOn (univ.pi fun _ ↦ I) φ := fun _ _ y hy hxy ↦
  -- The points of `Iⁿ` where `φ` is at most `φ y` are closed under transfers, so contain `x`.
  (hxy.mem_of_forall_robinHood_mem (K := {z | z ∈ univ.pi (fun _ ↦ I) ∧ φ z ≤ φ y})
    (fun _ hz _ _ _ h₀ h₁ ↦ ⟨robinHood_mem_pi hI hz.1 h₀ h₁,
      (apply_robinHood_le hI hφ hsym hsign hz.1 h₀ h₁).trans hz.2⟩) ⟨hy, le_rfl⟩).2

/-- **The Schur–Ostrowski criterion.** Let `I ⊆ ℝ` be order-connected and `φ` differentiable on
`Iⁿ`. Then `φ` is Schur-convex on `Iⁿ` exactly when it is symmetric on `Iⁿ` and
`(x i - x j) (∂ᵢφ (x) - ∂ⱼφ (x)) ≥ 0` for all `x ∈ Iⁿ` and all `i, j`, with the derivative
`fderivWithin ℝ φ Iⁿ x`. -/
theorem schurConvexOn_pi_iff_fderivWithin (hI : I.OrdConnected)
    (hφ : DifferentiableOn ℝ φ (univ.pi fun _ ↦ I)) :
    SchurConvexOn (univ.pi fun _ ↦ I) φ ↔
      (∀ x ∈ univ.pi (fun _ ↦ I), ∀ σ : Equiv.Perm ι, φ (x ∘ σ) = φ x) ∧
        ∀ x ∈ univ.pi (fun _ ↦ I), ∀ i j, 0 ≤ (x i - x j) *
          (fderivWithin ℝ φ (univ.pi fun _ ↦ I) x (Pi.single i 1) -
            fderivWithin ℝ φ (univ.pi fun _ ↦ I) x (Pi.single j 1)) :=
  ⟨fun h ↦ ⟨fun _ hx σ ↦ h.apply_comp_perm hx σ (comp_mem_univ_pi_const hx σ),
    fun _ hx i j ↦ h.mul_fderivWithin_sub_nonneg hI hx i j⟩,
    fun h ↦ schurConvexOn_pi_of_mul_fderivWithin_sub_nonneg hI hφ h.1 h.2⟩

/-- **The Schur–Ostrowski criterion for an open interval.** Let `I ⊆ ℝ` be open and
order-connected and `φ` differentiable on `Iⁿ`. Then `φ` is Schur-convex on `Iⁿ` exactly when it is
symmetric on `Iⁿ` and `(x i - x j) (∂ᵢφ (x) - ∂ⱼφ (x)) ≥ 0` for all `x ∈ Iⁿ` and all `i, j`. -/
theorem schurConvexOn_iff_fderiv (hIo : IsOpen I) (hI : I.OrdConnected)
    (hφ : DifferentiableOn ℝ φ (univ.pi fun _ ↦ I)) :
    SchurConvexOn (univ.pi fun _ ↦ I) φ ↔
      (∀ x ∈ univ.pi (fun _ ↦ I), ∀ σ : Equiv.Perm ι, φ (x ∘ σ) = φ x) ∧
        ∀ x ∈ univ.pi (fun _ ↦ I), ∀ i j, 0 ≤ (x i - x j) *
          (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)) := by
  have hS : IsOpen (univ.pi fun _ : ι ↦ I) := isOpen_set_pi finite_univ fun _ _ ↦ hIo
  rw [schurConvexOn_pi_iff_fderivWithin hI hφ]
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  rw [fderivWithin_of_isOpen hS hx]

end SchurOstrowski

end TauCeti
