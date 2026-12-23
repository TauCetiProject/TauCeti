/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.RealRoot
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.TitsCone
import Mathlib.Algebra.Group.Pointwise.Set.Card

/-!
# Real coroots and the convexity of the Tits cone

Let `R` be a realization of a generalized Cartan matrix over an ordered field `K`, with simple
roots `αᵢ`, simple coroots `hᵢ` and Weyl group `W`, acting on `H` through
`TauCeti.CartanRealization.ambientAction`. The *coroot* of a real root `β = w(αᵢ)` is
`β^∨ = w(hᵢ)`. This file shows that it depends only on `β` and not on the presentation
`β = w(αᵢ)`, so that `(w β)^∨ = w(β^∨)`, `(-β)^∨ = -β^∨` and `β(β^∨) = 2`, and that the map
`λ ↦ λ - λ(β^∨) β` is the element `w sᵢ w⁻¹` of `W`. A dominant weight is nonnegative on the
coroot of every positive real root.

With real coroots available, the Tits cone `X = ⋃_w w(C)` gets Kac's description: a weight `λ`
lies in `X` exactly when only finitely many positive real roots `β` have `λ(β^∨) < 0`; if
`w(λ)` is dominant they are among the `ℓ(w)` inversions of `w`. Since the condition is preserved
by sums and nonnegative multiples, `X` is a convex cone.

Both arguments rest on the fact that `μ - w(μ)` is a nonnegative combination of simple roots
for dominant `μ` (`TauCeti.CartanRealization.sub_smul_mem_root_hull`), applied to reflections
`w sᵢ w⁻¹` and to products of two reflections in the same root. This is why the field is
ordered; the realization need not be minimal, and neither `I` nor `H` need be finite.

## Main definitions

* `TauCeti.CartanRealization.realCoroot`: the coroot `β^∨` of a real root `β`, and `0` for
  every other functional.

## Main results

* `TauCeti.CartanRealization.realCoroot_smul_root`: `(w(αᵢ))^∨ = w(hᵢ)`.
* `TauCeti.CartanRealization.realCoroot_smul`: `(w β)^∨ = w(β^∨)`.
* `TauCeti.CartanRealization.exists_smul_eq_sub_apply_realCoroot`: the reflection in a real
  root lies in the Weyl group.
* `TauCeti.CartanRealization.apply_realCoroot_nonneg`: a dominant weight is nonnegative on the
  coroots of positive real roots.
* `TauCeti.CartanRealization.mem_titsCone_iff_finite`: Kac, Proposition 3.12(c), for real roots.
* `TauCeti.CartanRealization.convex_titsCone`: the Tits cone is convex.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Cambridge University Press, 1990,
  Proposition 3.12 and §5.1.
-/

public section

open Module Pointwise

namespace TauCeti.CartanRealization

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H]

section Definition

variable {A : Matrix I I K} (R : CartanRealization A H) (hA : ∀ i, A i i = 2)

open Classical in
/-- The coroot of a real root `β = w(αᵢ)` is `w(hᵢ)`, for a chosen such presentation. For a
generalized Cartan matrix over an ordered field it does not depend on the choice
(`TauCeti.CartanRealization.realCoroot_smul_root`). Off the real roots it is `0`. -/
noncomputable def realCoroot (β : Dual K H) : H :=
  if hβ : β ∈ R.realRoots hA then
    R.ambientAction hA (mem_realRoots_iff.mp hβ).choose
      (R.coroot (mem_realRoots_iff.mp hβ).choose_spec.choose)
  else 0

variable {R hA}

/-- A functional that is not a real root has coroot `0`. -/
theorem realCoroot_of_notMem {β : Dual K H} (hβ : β ∉ R.realRoots hA) :
    R.realCoroot hA β = 0 := by
  simp [realCoroot, hβ]

/-- The coroot of a real root is the translate of a simple coroot along some presentation. -/
theorem exists_realCoroot_eq {β : Dual K H} (hβ : β ∈ R.realRoots hA) :
    ∃ (w : R.weylGroup hA) (i : I), w • R.root i = β ∧
      R.realCoroot hA β = R.ambientAction hA w (R.coroot i) := by
  have h := mem_realRoots_iff.mp hβ
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, by simp [realCoroot, hβ]⟩

variable (R hA)

/-- The Weyl conjugate `v sᵢ v⁻¹` acts by `λ ↦ λ - λ(v hᵢ) v(αᵢ)`. -/
theorem mul_weylSimple_mul_inv_smul (v : R.weylGroup hA) (i : I) (lam : Dual K H) :
    (v * R.weylSimple hA i * v⁻¹) • lam =
      lam - lam (R.ambientAction hA v (R.coroot i)) • (v • R.root i) := by
  have h : (v⁻¹ • lam) (R.coroot i) = lam (R.ambientAction hA v (R.coroot i)) := by
    rw [weylGroup_smul_def, weylGroup_apply_apply, inv_inv]
  rw [mul_smul, mul_smul, weylSimple_smul, smul_sub, smul_inv_smul, h]
  simp only [weylGroup_smul_def, map_smul]

/-- The functional `v(αᵢ)` takes the value `2` on `v(hᵢ)`. -/
private theorem smul_root_apply_ambientAction (v : R.weylGroup hA) (i : I) :
    (v • R.root i) (R.ambientAction hA v (R.coroot i)) = 2 := by
  rw [weylGroup_smul_def, apply_ambientAction, root_coroot, hA]

end Definition

variable [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix I I ℤ}
  (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)

local notation "W" => R.weylGroup (diag_map_intCast hdiag)
local notation "Φ" => R.realRoots (diag_map_intCast hdiag)
local notation "ι" => R.ambientAction (diag_map_intCast hdiag)
local notation "Δ" => PointedCone.hull K (Set.range R.root)
local notation "ν" => R.realCoroot (diag_map_intCast hdiag)
local notation "s" => R.weylSimple (diag_map_intCast hdiag)

section RealCoroot

/-- Every functional is the difference of two dominant ones. -/
private theorem exists_isDominant_add (φ : Dual K H) :
    ∃ ψ, R.IsDominant ψ ∧ R.IsDominant (φ + ψ) := by
  let b := Basis.span R.coroot_linearIndependent
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.constr K fun k ↦ |φ (R.coroot k)|)
  have hgk (k : I) : g (R.coroot k) = |φ (R.coroot k)| := by
    have h := LinearMap.congr_fun hg (b k)
    rw [Basis.constr_basis] at h
    simpa [b, Basis.span_apply] using h
  refine ⟨g, R.isDominant_iff.mpr fun k ↦ hgk k ▸ abs_nonneg _, R.isDominant_iff.mpr fun k ↦ ?_⟩
  rw [LinearMap.add_apply, hgk k]
  exact add_abs_nonneg _

/-- A vector on which every dominant functional vanishes is zero. -/
private theorem eq_zero_of_forall_isDominant {d : H}
    (hd : ∀ μ : Dual K H, R.IsDominant μ → μ d = 0) : d = 0 := by
  refine (forall_dual_apply_eq_zero_iff K d).mp fun φ ↦ ?_
  obtain ⟨ψ, hψ, hφψ⟩ := R.exists_isDominant_add φ
  simpa [hd ψ hψ] using hd _ hφψ

/-- If `c • β` and `-(c • β)` both lie in the cone spanned by the simple roots and `β ≠ 0`,
then `c = 0`. -/
private theorem eq_zero_of_smul_mem_hull {β : Dual K H} (hβ : β ≠ 0) {c : K}
    (hpos : c • β ∈ Δ) (hneg : -(c • β) ∈ Δ) : c = 0 :=
  (smul_eq_zero.mp (R.eq_zero_of_mem_root_hull_of_neg_mem hpos hneg)).resolve_right hβ

include hoff hzero in
/-- **The coroot of a real root is well defined**: if `v(αᵢ) = u(αₖ)` then `v(hᵢ) = u(hₖ)`. The
product of the two reflections `v sᵢ v⁻¹` and `u sₖ u⁻¹` is the transvection
`λ ↦ λ + λ(u hₖ - v hᵢ) β`, and comparing it and its inverse on a dominant weight forces
`u hₖ - v hᵢ` to be killed by all dominant weights. -/
private theorem ambientAction_coroot_eq_of_smul_root_eq {v u : W} {i k : I}
    (h : v • R.root i = u • R.root k) : ι v (R.coroot i) = ι u (R.coroot k) := by
  set β := v • R.root i
  set c₁ := ι v (R.coroot i)
  set c₂ := ι u (R.coroot k)
  set r₁ := v * s i * v⁻¹
  set r₂ := u * s k * u⁻¹
  have hr₁ (φ : Dual K H) : r₁ • φ = φ - φ c₁ • β := R.mul_weylSimple_mul_inv_smul _ v i φ
  have hr₂ (φ : Dual K H) : r₂ • φ = φ - φ c₂ • β := by
    rw [R.mul_weylSimple_mul_inv_smul _ u k φ, ← h]
  have hβ₁ : β c₁ = 2 := R.smul_root_apply_ambientAction _ v i
  have hβ₂ : β c₂ = 2 := by rw [h]; exact R.smul_root_apply_ambientAction _ u k
  have hβ0 : β ≠ 0 := (smul_ne_zero_iff_ne v).mpr (R.root_linearIndependent.ne_zero i)
  clear_value β c₁ c₂ r₁ r₂
  refine (sub_eq_zero.mp (R.eq_zero_of_forall_isDominant fun μ hμ ↦ ?_)).symm
  have h₁₂ : μ - (r₁ * r₂) • μ = (μ c₁ - μ c₂) • β := by
    rw [mul_smul, hr₁, hr₂]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hβ₁, smul_eq_mul]
    module
  have h₂₁ : μ - (r₂ * r₁) • μ = -((μ c₁ - μ c₂) • β) := by
    rw [mul_smul, hr₂, hr₁]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hβ₂, smul_eq_mul]
    module
  have h0 := R.eq_zero_of_smul_mem_hull hβ0
    (h₁₂ ▸ R.sub_smul_mem_root_hull hdiag hoff hzero _ hμ)
    (h₂₁ ▸ R.sub_smul_mem_root_hull hdiag hoff hzero _ hμ)
  rw [map_sub, ← neg_sub, h0, neg_zero]

include hoff hzero in
/-- **The coroot of `w(αᵢ)` is `w(hᵢ)`**, whichever presentation of the real root is used. -/
theorem realCoroot_smul_root (w : W) (i : I) :
    ν (w • R.root i) = ι w (R.coroot i) := by
  obtain ⟨v, k, hv, hc⟩ := exists_realCoroot_eq (R.smul_mem_realRoots_iff _ w |>.mpr
    (R.root_mem_realRoots _ i))
  rw [hc]
  exact R.ambientAction_coroot_eq_of_smul_root_eq hdiag hoff hzero hv

include hoff hzero in
/-- The coroot of the simple root `αᵢ` is the simple coroot `hᵢ`. -/
@[simp]
theorem realCoroot_root (i : I) : ν (R.root i) = R.coroot i := by
  simpa using R.realCoroot_smul_root hdiag hoff hzero 1 i

include hoff hzero in
/-- **Coroots are Weyl-equivariant**: `(w β)^∨ = w(β^∨)` for every real root `β`. -/
theorem realCoroot_smul (w : W) {β : Dual K H} (hβ : β ∈ Φ) :
    ν (w • β) = ι w (ν β) := by
  obtain ⟨v, i, rfl⟩ := mem_realRoots_iff.mp hβ
  rw [← mul_smul, R.realCoroot_smul_root hdiag hoff hzero, R.realCoroot_smul_root hdiag hoff hzero,
    map_mul, mul_apply_eq_comp]

include hoff hzero in
/-- The coroot of `-β` is `-β^∨`. -/
theorem realCoroot_neg {β : Dual K H} (hβ : β ∈ Φ) :
    ν (-β) = -ν β := by
  obtain ⟨v, i, rfl⟩ := mem_realRoots_iff.mp hβ
  rw [← smul_neg, ← R.weylSimple_smul_root_self (diag_map_intCast hdiag), ← mul_smul,
    R.realCoroot_smul_root hdiag hoff hzero, R.realCoroot_smul_root hdiag hoff hzero, map_mul,
    mul_apply_eq_comp, ambientAction_weylSimple, simpleCoreflection_coroot_self, map_neg]

include hoff hzero in
/-- A real root takes the value `2` on its coroot. -/
theorem apply_realCoroot_self {β : Dual K H} (hβ : β ∈ Φ) : β (ν β) = 2 := by
  obtain ⟨v, i, rfl⟩ := mem_realRoots_iff.mp hβ
  rw [R.realCoroot_smul_root hdiag hoff hzero]
  exact R.smul_root_apply_ambientAction _ v i

include hoff hzero in
/-- **The reflection in a real root lies in the Weyl group**: for a real root `β` some `r ∈ W`
acts by `λ ↦ λ - λ(β^∨) β`. -/
theorem exists_smul_eq_sub_apply_realCoroot {β : Dual K H} (hβ : β ∈ Φ) :
    ∃ r : W, ∀ lam : Dual K H, r • lam = lam - lam (ν β) • β := by
  obtain ⟨v, i, rfl⟩ := mem_realRoots_iff.mp hβ
  refine ⟨v * s i * v⁻¹, fun lam ↦ ?_⟩
  rw [R.realCoroot_smul_root hdiag hoff hzero, R.mul_weylSimple_mul_inv_smul]

include hoff hzero in
/-- **Dominant weights are nonnegative on positive real coroots**: if `μ` is dominant and `β` is
a positive real root, then `μ(β^∨) ≥ 0`. Otherwise the reflection in `β` would move `μ` up by a
positive multiple of `β`. -/
theorem apply_realCoroot_nonneg {μ : Dual K H} (hμ : R.IsDominant μ) {β : Dual K H}
    (hβ : β ∈ Φ) (hpos : β ∈ R.posRootCone) : 0 ≤ μ (ν β) := by
  obtain ⟨r, hr⟩ := R.exists_smul_eq_sub_apply_realCoroot hdiag hoff hzero hβ
  by_contra hneg
  rw [not_le] at hneg
  have hsub : μ - r • μ = μ (ν β) • β := by rw [hr]; abel
  have hn : -(μ (ν β) • β) ∈ Δ := by
    simpa only [neg_smul] using
      PointedCone.smul_mem _ (neg_nonneg.mpr hneg.le) (R.posRootCone_le_hull hpos)
  exact hneg.ne (R.eq_zero_of_smul_mem_hull (R.ne_zero_of_mem_realRoots _ hβ)
    (hsub ▸ R.sub_smul_mem_root_hull hdiag hoff hzero r hμ) hn)

end RealCoroot

/-! ### Kac's description of the Tits cone -/

section TitsCone

include hoff hzero in
/-- If `w(λ)` is dominant, every positive real root `β` with `λ(β^∨) < 0` is an inversion of
`w`. -/
theorem setOf_apply_realCoroot_neg_subset_inversionSet {lam : Dual K H} {w : W}
    (hw : R.IsDominant (w • lam)) :
    {β | β ∈ Φ ∧ β ∈ R.posRootCone ∧ lam (ν β) < 0} ⊆ R.inversionSet _ w := by
  rintro β ⟨hβ, hpos, hneg⟩
  have hwβ' : w • β ∈ Φ := (R.smul_mem_realRoots_iff _ w).mpr hβ
  refine mem_inversionSet_iff.mpr ⟨hβ, hpos,
    (R.mem_posRootCone_or_neg_mem_posRootCone_of_mem_realRoots hdiag hoff hzero
      hwβ').resolve_left fun hwβ ↦ hneg.not_ge ?_⟩
  have h := R.apply_realCoroot_nonneg hdiag hoff hzero hw hwβ' hwβ
  rwa [R.realCoroot_smul hdiag hoff hzero w hβ, weylGroup_smul_def, apply_ambientAction] at h

include hoff hzero in
/-- A weight of the Tits cone is negative on the coroots of only finitely many positive real
roots. -/
theorem finite_setOf_apply_realCoroot_neg {lam : Dual K H}
    (hlam : lam ∈ R.titsCone (diag_map_intCast hdiag)) :
    {β | β ∈ Φ ∧ β ∈ R.posRootCone ∧ lam (ν β) < 0}.Finite := by
  obtain ⟨w, hw⟩ := (R.mem_titsCone_iff _).mp hlam
  exact (R.finite_inversionSet hdiag hoff hzero w).subset
    (R.setOf_apply_realCoroot_neg_subset_inversionSet hdiag hoff hzero hw)

include hoff hzero in
/-- If `λ(hᵢ) < 0`, the simple reflection `sᵢ` maps the positive real roots on whose coroots
`sᵢ(λ)` is negative into those, other than `αᵢ`, on whose coroots `λ` is negative. -/
private theorem setOf_apply_realCoroot_neg_weylSimple_subset {lam : Dual K H} {i : I}
    (hi : lam (R.coroot i) < 0) :
    {β | β ∈ Φ ∧ β ∈ R.posRootCone ∧ (s i • lam) (ν β) < 0} ⊆
      s i • ({β | β ∈ Φ ∧ β ∈ R.posRootCone ∧ lam (ν β) < 0} \ {R.root i}) := by
  rintro β ⟨hβ, hpos, hneg⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem, R.weylSimple_inv (diag_map_intCast hdiag)]
  have hsβ : s i • β ∈ Φ := (R.smul_mem_realRoots_iff _ _).mpr hβ
  have hval : (s i • lam) (ν β) = lam (ν (s i • β)) := by
    rw [R.realCoroot_smul hdiag hoff hzero _ hβ, weylGroup_smul_def, weylGroup_apply_apply,
      R.weylSimple_inv (diag_map_intCast hdiag)]
  -- `β ≠ αᵢ`, since `sᵢ(λ)` is positive on `hᵢ`.
  have hne : β ≠ R.root i := by
    rintro rfl
    rw [hval, R.weylSimple_smul_root_self (diag_map_intCast hdiag),
      R.realCoroot_neg hdiag hoff hzero (R.root_mem_realRoots _ i),
      R.realCoroot_root hdiag hoff hzero, map_neg] at hneg
    exact (neg_pos.mpr hi).not_gt hneg
  refine ⟨⟨hsβ, R.weylSimple_smul_mem_posRootCone_of_mem_realRoots hdiag hoff hzero hβ hpos hne,
    hval ▸ hneg⟩, fun he ↦ ?_⟩
  -- `sᵢ(β) = αᵢ` would make `β = -αᵢ` negative.
  rw [Set.mem_singleton_iff] at he
  have hβi : β = -R.root i := by
    rw [← R.weylSimple_smul_root_self (diag_map_intCast hdiag), ← he, smul_smul,
      R.weylSimple_mul_self (diag_map_intCast hdiag), one_smul]
  exact R.neg_notMem_posRootCone_of_mem_realRoots (diag_map_intCast hdiag)
    (R.root_mem_realRoots (diag_map_intCast hdiag) i)
    (R.root_mem_posRootCone i) (by rw [← hβi]; exact hpos)

include hoff hzero in
/-- **Kac's description of the Tits cone** (Kac, Proposition 3.12(c), for real roots): a weight
lies in the Tits cone exactly when it is negative on the coroots of only finitely many positive
real roots. -/
theorem mem_titsCone_iff_finite {lam : Dual K H} :
    lam ∈ R.titsCone (diag_map_intCast hdiag) ↔
      {β | β ∈ Φ ∧ β ∈ R.posRootCone ∧ lam (ν β) < 0}.Finite := by
  refine ⟨R.finite_setOf_apply_realCoroot_neg hdiag hoff hzero, fun hfin ↦ ?_⟩
  -- Induct on the number of such roots, reflecting in a simple root on which `λ` is negative.
  induction hn : Set.ncard {β | β ∈ Φ ∧ β ∈ R.posRootCone ∧ lam (ν β) < 0}
    using Nat.strong_induction_on generalizing lam with
  | ind n ih =>
    by_cases hdom : R.IsDominant lam
    · exact R.dominantChamber_subset_titsCone _ (R.mem_dominantChamber.mpr hdom)
    obtain ⟨i, hi⟩ := not_forall.mp (R.isDominant_iff.not.mp hdom)
    rw [not_le] at hi
    set N := {β | β ∈ Φ ∧ β ∈ R.posRootCone ∧ lam (ν β) < 0}
    have hsub := R.setOf_apply_realCoroot_neg_weylSimple_subset hdiag hoff hzero hi
    have hfin' := ((hfin.sdiff (t := {R.root i})).smul_set (a := s i)).subset hsub
    have hmem : R.root i ∈ N := ⟨R.root_mem_realRoots _ i, R.root_mem_posRootCone i,
      by rwa [R.realCoroot_root hdiag hoff hzero]⟩
    have hlt := (Set.ncard_le_ncard hsub ((hfin.sdiff).smul_set)).trans_lt
      (by rw [Set.ncard_smul_set]; exact Set.ncard_sdiff_singleton_lt_of_mem hmem hfin)
    exact (R.smul_mem_titsCone_iff _ _).mp (ih _ (hn ▸ hlt) hfin' rfl)

end TitsCone

/-! ### The Tits cone is a convex cone -/

section Convex

/-- Nonnegative multiples of weights in the Tits cone lie in the Tits cone. -/
theorem smul_mem_titsCone {lam : Dual K H} (hlam : lam ∈ R.titsCone (diag_map_intCast hdiag))
    {c : K} (hc : 0 ≤ c) : c • lam ∈ R.titsCone (diag_map_intCast hdiag) := by
  obtain ⟨w, hw⟩ := (R.mem_titsCone_iff _).mp hlam
  refine (R.mem_titsCone_iff _).mpr ⟨w, R.isDominant_iff.mpr fun k ↦ ?_⟩
  rw [smul_comm, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg hc (R.isDominant_iff.mp hw k)

include hoff hzero in
/-- **The Tits cone is closed under addition.** -/
theorem add_mem_titsCone {lam μ : Dual K H} (hlam : lam ∈ R.titsCone (diag_map_intCast hdiag))
    (hμ : μ ∈ R.titsCone (diag_map_intCast hdiag)) :
    lam + μ ∈ R.titsCone (diag_map_intCast hdiag) := by
  rw [R.mem_titsCone_iff_finite hdiag hoff hzero] at hlam hμ ⊢
  refine (hlam.union hμ).subset fun β ⟨hβ, hpos, hneg⟩ ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_lt] at h
  rw [LinearMap.add_apply] at hneg
  exact hneg.not_ge (add_nonneg (h.1 hβ hpos) (h.2 hβ hpos))

include hoff hzero in
/-- **The Tits cone is convex** (Kac, Proposition 3.12(c)). -/
theorem convex_titsCone : Convex K (R.titsCone (diag_map_intCast hdiag)) :=
  fun _ hlam _ hμ _ _ ha hb _ ↦ R.add_mem_titsCone hdiag hoff hzero
    (R.smul_mem_titsCone hdiag hlam ha) (R.smul_mem_titsCone hdiag hμ hb)

end Convex

end TauCeti.CartanRealization
