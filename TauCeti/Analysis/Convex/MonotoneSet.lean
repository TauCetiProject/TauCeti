/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Order.Monotone.Monovary

import Mathlib.Algebra.Order.Monovary

/-!
# Monotone sets and the Fitzpatrick function

A set `Γ ⊆ E × F` is *monotone* for a bilinear pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` when
`0 ≤ B (x₁ - x₂) (y₁ - y₂)` for any two of its points `(x₁, y₁)` and `(x₂, y₂)`. For the inner
product of a real Hilbert space these are the graphs of monotone operators, and maximality among
monotone sets is Mathlib's `Maximal`. Maximal monotone sets are the operators whose resolvents
are defined everywhere (Minty's theorem), which drives the proximal and splitting methods.

This file develops the part of the theory that uses only the bilinearity of the pairing:

* `TauCeti.maximal_isMonotoneSet_iff_forall_mem`: a monotone set is maximal exactly when it
  contains every point monotonically related to all of its points.
* `TauCeti.isMonotoneSet_iff_monovaryOn`: for a pairing of the form `B x y = φ x * ψ y`, such as
  multiplication on `ℝ`, a set is monotone exactly when `φ x` and `ψ y` vary together on it.
* `TauCeti.maximal_isMonotoneSet_preimage_iff`: maximal monotonicity is invariant under the affine
  substitutions `(x, y) ↦ (x + a, t • y + b)` with `0 < t`, which shift and rescale an operator.
* `TauCeti.fitzpatrick`: the Fitzpatrick function `(x, u) ↦ ⨆ (y, v) ∈ Γ, B x v + B y u - B y v`.
  It has convex real epigraph (`TauCeti.convex_epigraph_fitzpatrick`), is at most the pairing on a
  monotone set (`TauCeti.IsMonotoneSet.fitzpatrick_le`), with equality on the set itself
  (`TauCeti.IsMonotoneSet.fitzpatrick_eq`), and is at least the pairing everywhere
  when the set is maximal monotone (`TauCeti.le_fitzpatrick_of_maximal`). These two inequalities
  reduce Minty's theorem to Fenchel–Rockafellar duality.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Chapter 20.
* S. Fitzpatrick, Representing monotone operators by convex functions, *Workshop/Miniconference on
  Functional Analysis and Optimization* (Canberra, 1988), Proc. Centre Math. Anal. Austral. Nat.
  Univ. 20, 1988, 59–65.
-/

public section

open Set

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {Γ Γ' : Set (E × F)}

/-- A set `Γ ⊆ E × F` is monotone for the pairing `B` when `0 ≤ B (x₁ - x₂) (y₁ - y₂)` for any
two of its points `(x₁, y₁)` and `(x₂, y₂)`. -/
def IsMonotoneSet (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Γ : Set (E × F)) : Prop :=
  ∀ p ∈ Γ, ∀ q ∈ Γ, 0 ≤ B (p.1 - q.1) (p.2 - q.2)

/-- Unfold monotonicity of a set into the pairwise inequality. -/
theorem isMonotoneSet_iff :
    IsMonotoneSet B Γ ↔ ∀ p ∈ Γ, ∀ q ∈ Γ, 0 ≤ B (p.1 - q.1) (p.2 - q.2) :=
  Iff.rfl

/-- Any two points `(x₁, y₁)` and `(x₂, y₂)` of a monotone set satisfy
`0 ≤ B (x₁ - x₂) (y₁ - y₂)`. -/
theorem IsMonotoneSet.nonneg (h : IsMonotoneSet B Γ) {p q : E × F} (hp : p ∈ Γ) (hq : q ∈ Γ) :
    0 ≤ B (p.1 - q.1) (p.2 - q.2) :=
  h p hp q hq

/-- A subset of a monotone set is monotone. -/
theorem IsMonotoneSet.mono (h : IsMonotoneSet B Γ) (h' : Γ' ⊆ Γ) : IsMonotoneSet B Γ' :=
  fun p hp q hq ↦ h p (h' hp) q (h' hq)

/-- For a pairing of the form `B x y = φ x * ψ y`, a set `Γ` is monotone exactly when `φ x` and
`ψ y` vary together on it: `ψ y₁ < ψ y₂` implies `φ x₁ ≤ φ x₂` for `(x₁, y₁), (x₂, y₂) ∈ Γ`. -/
theorem isMonotoneSet_iff_monovaryOn {φ : E → ℝ} {ψ : F → ℝ} (h : ∀ x y, B x y = φ x * ψ y) :
    IsMonotoneSet B Γ ↔ MonovaryOn (fun p : E × F ↦ φ p.1) (fun p ↦ ψ p.2) Γ := by
  have hgap (p q : E × F) :
      B (p.1 - q.1) (p.2 - q.2) = (φ p.1 - φ q.1) * (ψ p.2 - ψ q.2) := by
    simp only [map_sub, LinearMap.sub_apply, h]
    ring
  simp only [isMonotoneSet_iff, monovaryOn_iff_forall_mul_nonneg, hgap]
  exact ⟨fun h p hp q hq ↦ h q hq p hp, fun h _ hp _ hq ↦ h hq hp⟩

/-- The monotonicity gap `B (x₁ - x₂) (y₁ - y₂)` of `p = (x₁, y₁)` and `q = (x₂, y₂)` is the
pairing `B x₁ y₁` minus the affine minorant `B x₁ y₂ + B x₂ y₁ - B x₂ y₂` that `q` contributes to
the Fitzpatrick function at `p`. -/
theorem apply_fst_sub_fst_snd_sub_snd (p q : E × F) :
    B (p.1 - q.1) (p.2 - q.2) = B p.1 p.2 - (B p.1 q.2 + B q.1 p.2 - B q.1 q.2) := by
  simp only [map_sub, LinearMap.sub_apply]
  ring

/-- Adding a point `p` to a set keeps it monotone exactly when `p` is monotonically related to
every point of the set. -/
theorem isMonotoneSet_insert_iff {p : E × F} :
    IsMonotoneSet B (insert p Γ) ↔
      IsMonotoneSet B Γ ∧ ∀ q ∈ Γ, 0 ≤ B (p.1 - q.1) (p.2 - q.2) := by
  refine ⟨fun h ↦ ⟨h.mono (subset_insert p Γ), fun q hq ↦ h p (mem_insert p Γ) q
    (mem_insert_of_mem p hq)⟩, fun ⟨h, hp⟩ ↦ ?_⟩
  have hsymm (q : E × F) : B (q.1 - p.1) (q.2 - p.2) = B (p.1 - q.1) (p.2 - q.2) := by
    rw [apply_fst_sub_fst_snd_sub_snd, apply_fst_sub_fst_snd_sub_snd]
    ring
  rintro q (rfl | hq) r (rfl | hr)
  · simp
  · exact hp r hr
  · exact (hsymm q).symm ▸ hp q hq
  · exact h q hq r hr

/-- A monotone set is maximal exactly when it contains every point that is monotonically related
to all of its points. -/
theorem maximal_isMonotoneSet_iff_forall_mem :
    Maximal (IsMonotoneSet B) Γ ↔
      IsMonotoneSet B Γ ∧ ∀ p : E × F, (∀ q ∈ Γ, 0 ≤ B (p.1 - q.1) (p.2 - q.2)) → p ∈ Γ := by
  refine ⟨fun (h : Maximal _ _) ↦ ⟨h.prop, fun p hp ↦ ?_⟩,
    fun ⟨h, hmax⟩ ↦ ⟨h, fun Γ' h' hΓ' p hp ↦ ?_⟩⟩
  · exact h.mem_of_prop_insert (isMonotoneSet_insert_iff.2 ⟨h.prop, hp⟩)
  · exact hmax p fun q hq ↦ h' p hp q (hΓ' hq)

/-- Maximal monotonicity is invariant under the affine substitution
`(x, y) ↦ (x + a, t • y + b)` with `0 < t`: it shifts the domain of the operator by `-a` and
replaces the operator `A` by `t⁻¹ • (A - b)`. -/
theorem maximal_isMonotoneSet_preimage_iff (a : E) (b : F) {t : ℝ} (ht : 0 < t) :
    Maximal (IsMonotoneSet B) ((fun p : E × F ↦ (p.1 + a, t • p.2 + b)) ⁻¹' Γ) ↔
      Maximal (IsMonotoneSet B) Γ := by
  set φ : E × F → E × F := fun p ↦ (p.1 + a, t • p.2 + b)
  have hφ : Function.Surjective φ := fun q ↦
    ⟨(q.1 - a, t⁻¹ • (q.2 - b)), by simp [φ, smul_smul, ht.ne']⟩
  have h (p q : E × F) :
      0 ≤ B ((φ p).1 - (φ q).1) ((φ p).2 - (φ q).2) ↔ 0 ≤ B (p.1 - q.1) (p.2 - q.2) := by
    simp only [φ, add_sub_add_right_eq_sub, ← smul_sub, map_smul, smul_eq_mul]
    exact mul_nonneg_iff_of_pos_left ht
  simp only [maximal_isMonotoneSet_iff_forall_mem, IsMonotoneSet, mem_preimage]
  refine ⟨fun ⟨hmono, hmax⟩ ↦ ⟨fun p' hp' q' hq' ↦ ?_, fun p' hp' ↦ ?_⟩,
    fun ⟨hmono, hmax⟩ ↦ ⟨fun p hp q hq ↦ (h p q).1 (hmono _ hp _ hq), fun p hp ↦ ?_⟩⟩
  · obtain ⟨p, rfl⟩ := hφ p'
    obtain ⟨q, rfl⟩ := hφ q'
    exact (h p q).2 (hmono p hp' q hq')
  · obtain ⟨p, rfl⟩ := hφ p'
    exact hmax p fun q hq ↦ (h p q).1 (hp' _ hq)
  · refine hmax _ fun q' hq' ↦ ?_
    obtain ⟨q, rfl⟩ := hφ q'
    exact (h p q).2 (hp q hq')

/-- The Fitzpatrick function of `Γ ⊆ E × F` for the pairing `B`:
`fitzpatrick B Γ (x, u) = ⨆ (y, v) ∈ Γ, B x v + B y u - B y v`, with value `⊥` when `Γ` is
empty. -/
noncomputable def fitzpatrick (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Γ : Set (E × F)) (p : E × F) : EReal :=
  ⨆ q ∈ Γ, ((B p.1 q.2 + B q.1 p.2 - B q.1 q.2 : ℝ) : EReal)

/-- Each point `q ∈ Γ` contributes the affine minorant `B x v + B y u - B y v` of the Fitzpatrick
function, where `q = (y, v)` and `p = (x, u)`. -/
theorem le_fitzpatrick_of_mem {p q : E × F} (hq : q ∈ Γ) :
    ((B p.1 q.2 + B q.1 p.2 - B q.1 q.2 : ℝ) : EReal) ≤ fitzpatrick B Γ p :=
  le_iSup₂ (f := fun q (_ : q ∈ Γ) ↦ ((B p.1 q.2 + B q.1 p.2 - B q.1 q.2 : ℝ) : EReal)) q hq

/-- The Fitzpatrick function is at most `r` at `p = (x, u)` exactly when every affine minorant
`B x v + B y u - B y v`, for `(y, v) ∈ Γ`, is. -/
theorem fitzpatrick_le_iff {p : E × F} {r : EReal} :
    fitzpatrick B Γ p ≤ r ↔ ∀ q ∈ Γ, ((B p.1 q.2 + B q.1 p.2 - B q.1 q.2 : ℝ) : EReal) ≤ r :=
  iSup₂_le_iff

/-- The Fitzpatrick function has convex real epigraph: it is a supremum of affine functions. -/
theorem convex_epigraph_fitzpatrick :
    Convex ℝ {p : (E × F) × ℝ | fitzpatrick B Γ p.1 ≤ p.2} := by
  simp only [fitzpatrick_le_iff, EReal.coe_le_coe_iff, ofPred_forall]
  refine convex_iInter₂ fun q _ ↦ ?_
  intro z₁ h₁ z₂ h₂ c d hc hd hcd
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add,
    map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
  have hq : B q.1 q.2 = c * B q.1 q.2 + d * B q.1 q.2 := by rw [← add_mul, hcd, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₁ hc, mul_le_mul_of_nonneg_left h₂ hd]

/-- On a monotone set, the Fitzpatrick function is at most the pairing. -/
theorem IsMonotoneSet.fitzpatrick_le (h : IsMonotoneSet B Γ) {p : E × F} (hp : p ∈ Γ) :
    fitzpatrick B Γ p ≤ B p.1 p.2 := by
  refine fitzpatrick_le_iff.2 fun q hq ↦ EReal.coe_le_coe_iff.2 ?_
  linarith [apply_fst_sub_fst_snd_sub_snd (B := B) p q, h p hp q hq]

/-- On a monotone set, the Fitzpatrick function equals the pairing (Bauschke–Combettes,
Proposition 20.56(i)). -/
@[simp]
theorem IsMonotoneSet.fitzpatrick_eq (h : IsMonotoneSet B Γ) {p : E × F} (hp : p ∈ Γ) :
    fitzpatrick B Γ p = B p.1 p.2 :=
  (h.fitzpatrick_le hp).antisymm <| by simpa using le_fitzpatrick_of_mem (B := B) (p := p) hp

/-- For a maximal monotone set the Fitzpatrick function is at least the pairing everywhere. -/
theorem le_fitzpatrick_of_maximal (h : Maximal (IsMonotoneSet B) Γ) (p : E × F) :
    (B p.1 p.2 : EReal) ≤ fitzpatrick B Γ p := by
  by_contra! hlt
  have hrel : ∀ q ∈ Γ, B p.1 q.2 + B q.1 p.2 - B q.1 q.2 < B p.1 p.2 := fun q hq ↦
    EReal.coe_lt_coe_iff.1 ((le_fitzpatrick_of_mem hq).trans_lt hlt)
  have hp : p ∈ Γ := (maximal_isMonotoneSet_iff_forall_mem.1 h).2 p fun q hq ↦ by
    linarith [apply_fst_sub_fst_snd_sub_snd (B := B) p q, hrel q hq]
  linarith [hrel p hp]

end TauCeti
