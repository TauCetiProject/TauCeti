/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.RealRoot
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.TitsCone
import TauCeti.LinearAlgebra.Basis.SumExtend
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

Coroot independence uses the integral root-order bound
`TauCeti.CartanRealization.rootLE_smul_of_forall_apply_coroot_eq_natCast` on coordinate
functionals of a basis extending the simple coroots. It needs only characteristic zero.
The positivity and Tits-cone arguments use the ordered-field bound
`TauCeti.CartanRealization.sub_smul_mem_root_hull`. That a weight of the Tits cone is negative on
only finitely many positive real coroots needs only a partial order on `K`. The realization need
not be minimal, and neither `I` nor `H` need be finite.

## Main definitions

* `TauCeti.CartanRealization.realCoroot`: the coroot `β^∨` of a real root `β`, and `0` for
  every other functional.
* `TauCeti.CartanRealization.realReflection`: the Weyl reflection in a real root, whose underlying
  linear equivalence is a `Module.reflection`.

## Main results

* `TauCeti.CartanRealization.realCoroot_smul_root`: `(w(αᵢ))^∨ = w(hᵢ)`.
* `TauCeti.CartanRealization.realCoroot_smul`: `(w β)^∨ = w(β^∨)`.
* `TauCeti.CartanRealization.realReflection_smul` and
  `TauCeti.CartanRealization.ambientAction_realReflection_apply`: the reflection formulas
  on the dual and ambient spaces.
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

/-- The coroot of a real root `β = w(αᵢ)` is `w(hᵢ)`, for a chosen such presentation. For a
generalized Cartan matrix in characteristic zero it does not depend on the choice
(`TauCeti.CartanRealization.realCoroot_smul_root`). Off the real roots it is `0`. -/
noncomputable def realCoroot : Dual K H → H :=
  Function.extend (fun p : R.weylGroup hA × I ↦ p.1 • R.root p.2)
    (fun p ↦ R.ambientAction hA p.1 (R.coroot p.2)) 0

variable {R hA}

/-- A functional that is not a real root has coroot `0`. -/
@[simp]
theorem realCoroot_of_notMem {β : Dual K H} (hβ : β ∉ R.realRoots hA) :
    R.realCoroot hA β = 0 := by
  apply Function.extend_apply'
  rintro ⟨⟨w, i⟩, hi⟩
  exact hβ (mem_realRoots_iff.mpr ⟨w, i, hi⟩)

/-- The coroot of a real root is the translate of a simple coroot along some presentation. -/
theorem exists_realCoroot_eq {β : Dual K H} (hβ : β ∈ R.realRoots hA) :
    ∃ (w : R.weylGroup hA) (i : I), w • R.root i = β ∧
      R.realCoroot hA β = R.ambientAction hA w (R.coroot i) := by
  classical
  have h : ∃ p : R.weylGroup hA × I, p.1 • R.root p.2 = β := by
    simpa only [Prod.exists] using mem_realRoots_iff.mp hβ
  exact ⟨h.choose.1, h.choose.2, h.choose_spec, by
    simp only [realCoroot, Function.extend_def, dite_eq_left h, Pi.zero_apply]⟩

/-- A real root takes the value `2` on its coroot. -/
@[simp]
theorem apply_realCoroot_self {β : Dual K H} (hβ : β ∈ R.realRoots hA) :
    β (R.realCoroot hA β) = 2 := by
  obtain ⟨v, i, hv, hc⟩ := exists_realCoroot_eq hβ
  rw [hc, ← hv]
  exact R.smul_root_apply_ambientAction hA v i

/-- The Weyl reflection in the real root `β`: the `Module.reflection` in `β` along evaluation at
`β^∨`, acting by `λ ↦ λ - λ(β^∨) β`. -/
noncomputable def realReflection {β : Dual K H} (hβ : β ∈ R.realRoots hA) :
    R.weylGroup hA :=
  ⟨Module.reflection (x := β) (f := Dual.eval K H (R.realCoroot hA β))
    (by rw [Dual.eval_apply, apply_realCoroot_self hβ]), by
    obtain ⟨v, i, hv, hc⟩ := exists_realCoroot_eq hβ
    convert (v * R.weylSimple hA i * v⁻¹).property
    ext1 lam
    rw [Module.reflection_apply, Dual.eval_apply, ← weylGroup_smul_def,
      hc, ← hv, R.mul_weylSimple_mul_inv_smul]⟩

/-- The reflection in a real root is the `Module.reflection` in `β` along evaluation at `β^∨`, for
any proof of the normalization `β(β^∨) = 2`. -/
theorem coe_realReflection {β : Dual K H} (hβ : β ∈ R.realRoots hA)
    (hf : Dual.eval K H (R.realCoroot hA β) β = 2) :
    (R.realReflection hβ : Dual K H ≃ₗ[K] Dual K H) = Module.reflection hf := (rfl)

/-- The action of the reflection in a real root. -/
theorem realReflection_smul {β : Dual K H} (hβ : β ∈ R.realRoots hA) (lam : Dual K H) :
    R.realReflection hβ • lam = lam - lam (R.realCoroot hA β) • β := by
  have hf : Dual.eval K H (R.realCoroot hA β) β = 2 := by
    rw [Dual.eval_apply, apply_realCoroot_self hβ]
  rw [weylGroup_smul_def, coe_realReflection hβ hf, Module.reflection_apply, Dual.eval_apply]

/-- Reflection in a real root fixes a weight exactly when its pairing with the coroot is zero. -/
@[simp]
theorem realReflection_smul_eq_self_iff {β : Dual K H} (hβ : β ∈ R.realRoots hA)
    (μ : Dual K H) :
    R.realReflection hβ • μ = μ ↔ μ (R.realCoroot hA β) = 0 := by
  rw [R.realReflection_smul hβ, sub_eq_self, smul_eq_zero]
  simp [R.ne_zero_of_mem_realRoots _ hβ]

/-- Reflection in a real root sends that root to its negative. -/
@[simp]
theorem realReflection_smul_self {β : Dual K H} (hβ : β ∈ R.realRoots hA) :
    R.realReflection hβ • β = -β := by
  have hf : Dual.eval K H (R.realCoroot hA β) β = 2 := apply_realCoroot_self hβ
  rw [weylGroup_smul_def, coe_realReflection hβ hf, Module.reflection_apply_self]

/-- A real reflection is its own inverse. -/
@[simp]
theorem realReflection_inv {β : Dual K H} (hβ : β ∈ R.realRoots hA) :
    (R.realReflection hβ)⁻¹ = R.realReflection hβ := by
  have hf : Dual.eval K H (R.realCoroot hA β) β = 2 := apply_realCoroot_self hβ
  apply Subtype.ext
  rw [Subgroup.coe_inv, coe_realReflection hβ hf, Module.reflection_inv]

/-- A real reflection squares to the identity. -/
@[simp]
theorem realReflection_mul_self {β : Dual K H} (hβ : β ∈ R.realRoots hA) :
    R.realReflection hβ * R.realReflection hβ = 1 :=
  realReflection_inv hβ ▸ inv_mul_cancel (R.realReflection hβ)

/-- The action of the reflection in a real root on the ambient space. -/
theorem ambientAction_realReflection_apply {β : Dual K H} (hβ : β ∈ R.realRoots hA) (h : H) :
    R.ambientAction hA (R.realReflection hβ) h = h - β h • R.realCoroot hA β := by
  apply Module.eval_apply_injective K
  ext lam
  rw [Dual.eval_apply, Dual.eval_apply, ← realReflection_inv hβ, ← R.weylGroup_apply_apply,
    ← weylGroup_smul_def, realReflection_smul]
  simp [smul_eq_mul, mul_comm]

/-- Reflection in a real root sends its coroot to its negative. -/
@[simp]
theorem ambientAction_realReflection_realCoroot {β : Dual K H} (hβ : β ∈ R.realRoots hA) :
    R.ambientAction hA (R.realReflection hβ) (R.realCoroot hA β) = -R.realCoroot hA β := by
  rw [ambientAction_realReflection_apply, apply_realCoroot_self hβ, two_smul,
    sub_add_eq_sub_sub, sub_self, zero_sub]

/-- A real reflection negates the pairing with its own coroot. -/
@[simp]
theorem realReflection_smul_apply_realCoroot {β : Dual K H} (hβ : β ∈ R.realRoots hA)
    (μ : Dual K H) :
    (R.realReflection hβ • μ) (R.realCoroot hA β) = -μ (R.realCoroot hA β) := by
  simpa only [realReflection_smul, Module.preReflection_apply, Dual.eval_apply] using
    Module.apply_preReflection (x := β) (f := Dual.eval K H (R.realCoroot hA β))
      (apply_realCoroot_self hβ) μ

end Definition

variable {A : Matrix I I ℤ}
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

variable [CharZero K]

include hoff hzero in
/-- **The coroot of a real root is well defined**: if `v(αᵢ) = u(αₖ)` then `v(hᵢ) = u(hₖ)`. -/
private theorem ambientAction_coroot_eq_of_smul_root_eq {v u : W} {i k : I}
    (h : v • R.root i = u • R.root k) : ι v (R.coroot i) = ι u (R.coroot k) := by
  -- The product of the two reflections is the transvection λ ↦ λ + λ(u hₖ - v hᵢ) β.
  -- Comparing it and its inverse on integral dominant coordinate functionals forces
  -- u hₖ - v hᵢ to be killed by every coordinate of a basis extending the simple coroots.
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
  classical
  let b := Basis.sumExtend R.coroot_linearIndependent
  apply b.repr.injective
  ext j
  let μ := b.coord j
  have hμ : ∀ i, ∃ n : ℕ, μ (R.coroot i) = n := by
    intro i
    have hk : b (.inl i) = R.coroot i := Basis.sumExtend_apply_inl R.coroot_linearIndependent i
    rw [← hk]
    by_cases hkj : Sum.inl i = j
    · exact ⟨1, by simp [μ, hkj]⟩
    · exact ⟨0, by simp [μ, hkj]⟩
  have h₁₂ : μ - (r₁ * r₂) • μ = (μ c₁ - μ c₂) • β := by
    rw [mul_smul, hr₁, hr₂]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hβ₁, smul_eq_mul]
    module
  have h₂₁ : μ - (r₂ * r₁) • μ = -((μ c₁ - μ c₂) • β) := by
    rw [mul_smul, hr₂, hr₁]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hβ₂, smul_eq_mul]
    module
  have hpos := R.rootLE_iff.mp
    (R.rootLE_smul_of_forall_apply_coroot_eq_natCast hdiag hoff hzero (r₁ * r₂) hμ)
  have hneg := R.rootLE_iff.mp
    (R.rootLE_smul_of_forall_apply_coroot_eq_natCast hdiag hoff hzero (r₂ * r₁) hμ)
  rw [h₁₂] at hpos
  rw [h₂₁] at hneg
  have h0 := (smul_eq_zero.mp (R.isPointed_posRootCone _ hpos hneg)).resolve_right hβ0
  exact sub_eq_zero.mp h0

include hoff hzero in
/-- **The coroot of `w(αᵢ)` is `w(hᵢ)`**, whichever presentation of the real root is used. -/
theorem realCoroot_smul_root (w : W) (i : I) :
    ν (w • R.root i) = ι w (R.coroot i) := by
  have hf : (fun p : W × I ↦ ι p.1 (R.coroot p.2)).FactorsThrough
      (fun p ↦ p.1 • R.root p.2) := fun _ _ h ↦
    R.ambientAction_coroot_eq_of_smul_root_eq hdiag hoff hzero h
  exact hf.extend_apply 0 (w, i)

include hoff hzero in
/-- The coroot of the simple root `αᵢ` is the simple coroot `hᵢ`. -/
@[simp]
theorem realCoroot_root (i : I) : ν (R.root i) = R.coroot i := by
  simpa using R.realCoroot_smul_root hdiag hoff hzero 1 i

include hoff hzero in
/-- **Coroots are Weyl-equivariant**: `(w β)^∨ = w(β^∨)` for every functional `β`. -/
@[simp]
theorem realCoroot_smul (w : W) (β : Dual K H) :
    ν (w • β) = ι w (ν β) := by
  by_cases hβ : β ∈ Φ
  · obtain ⟨v, i, rfl⟩ := mem_realRoots_iff.mp hβ
    rw [← mul_smul, R.realCoroot_smul_root hdiag hoff hzero,
      R.realCoroot_smul_root hdiag hoff hzero, map_mul, mul_apply_eq_comp]
  · rw [realCoroot_of_notMem hβ, realCoroot_of_notMem
      (mt (R.smul_mem_realRoots_iff _ w).mp hβ), map_zero]

include hoff hzero in
/-- The coroot of `-β` is `-β^∨`. -/
@[simp]
theorem realCoroot_neg (β : Dual K H) : ν (-β) = -ν β := by
  by_cases hβ : β ∈ Φ
  · obtain ⟨v, i, rfl⟩ := mem_realRoots_iff.mp hβ
    have hi : ν (-R.root i) = -R.coroot i := by
      rw [← R.weylSimple_smul_root_self (diag_map_intCast hdiag),
        R.realCoroot_smul_root hdiag hoff hzero, R.ambientAction_weylSimple,
        R.simpleCoreflection_coroot_self]
    rw [← smul_neg, R.realCoroot_smul hdiag hoff hzero, hi, map_neg,
      R.realCoroot_smul_root hdiag hoff hzero]
  · rw [realCoroot_of_notMem hβ,
      realCoroot_of_notMem (mt (R.neg_mem_realRoots_iff _).mp hβ), neg_zero]

include hoff hzero in
/-- A real root and its negative define the same reflection. -/
@[simp]
theorem realReflection_neg {β : Dual K H} (hβ : β ∈ Φ) :
    R.realReflection ((R.neg_mem_realRoots_iff _).mpr hβ) = R.realReflection hβ := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro lam
  rw [← weylGroup_smul_def, ← weylGroup_smul_def, realReflection_smul,
    realReflection_smul, R.realCoroot_neg hdiag hoff hzero, map_neg]
  simp only [smul_neg, neg_smul, neg_neg]

include hoff hzero in
/-- Reflection in a simple root is the corresponding simple reflection. -/
@[simp]
theorem realReflection_root (i : I) :
    R.realReflection (R.root_mem_realRoots (diag_map_intCast hdiag) i) = s i := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro lam
  rw [← weylGroup_smul_def, ← weylGroup_smul_def, realReflection_smul,
    R.realCoroot_root hdiag hoff hzero, weylSimple_smul]

include hoff hzero in
/-- The reflection in `w(β)` is the conjugate of the reflection in `β` by `w`. -/
theorem realReflection_conj (w : W) {β : Dual K H} (hβ : β ∈ Φ) :
    R.realReflection ((R.smul_mem_realRoots_iff _ w).mpr hβ) =
      w * R.realReflection hβ * w⁻¹ := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro lam
  have h : (w⁻¹ • lam) (ν β) = lam (ι w (ν β)) := by
    rw [weylGroup_smul_def, R.weylGroup_apply_apply, inv_inv]
  rw [← weylGroup_smul_def, ← weylGroup_smul_def]
  simp only [realReflection_smul, R.realCoroot_smul hdiag hoff hzero, mul_smul,
    smul_sub, smul_inv_smul, smul_comm w, h]

include hoff hzero in
/-- The reflection in `w(αᵢ)` is the conjugate `w sᵢ w⁻¹`. -/
theorem realReflection_eq_mul_weylSimple_mul_inv (w : W) (i : I) :
    R.realReflection ((R.smul_mem_realRoots_iff _ w).mpr (R.root_mem_realRoots _ i)) =
      w * s i * w⁻¹ := by
  rw [R.realReflection_conj hdiag hoff hzero w (R.root_mem_realRoots _ i),
    R.realReflection_root hdiag hoff hzero]

section Coxeter

variable [DecidableEq I]

local notation "cs" => R.weylCoxeterSystem hdiag hoff hzero

/-- A real root of a realization gives a reflection of its Coxeter system. -/
theorem isReflection_realReflection {β : Dual K H} (hβ : β ∈ Φ) :
    (cs).IsReflection (R.realReflection hβ) := by
  obtain ⟨v, i, rfl⟩ := mem_realRoots_iff.mp hβ
  refine ⟨v, i, ?_⟩
  rw [R.realReflection_eq_mul_weylSimple_mul_inv hdiag hoff hzero, weylCoxeterSystem_simple]

/-- Every reflection of the Weyl Coxeter system is the reflection in a positive real root. -/
theorem exists_realReflection_of_isReflection {t : W} (ht : (cs).IsReflection t) :
    ∃ β : Dual K H, ∃ hβ : β ∈ Φ, β ∈ R.posRootCone ∧ R.realReflection hβ = t := by
  obtain ⟨w, i, rfl⟩ := ht
  let γ := w • R.root i
  have hγ : γ ∈ Φ := mem_realRoots_iff.mpr ⟨w, i, rfl⟩
  have href : R.realReflection hγ = w * (cs).simple i * w⁻¹ := by
    rw [R.realReflection_eq_mul_weylSimple_mul_inv hdiag hoff hzero, weylCoxeterSystem_simple]
  rcases R.mem_posRootCone_or_neg_mem_posRootCone_of_mem_realRoots hdiag hoff hzero hγ with
    hp | hn
  · exact ⟨γ, hγ, hp, href⟩
  · exact ⟨-γ, (R.neg_mem_realRoots_iff _).mpr hγ, hn,
      (R.realReflection_neg hdiag hoff hzero hγ).trans href⟩

end Coxeter

end RealCoroot

section PartialOrder

variable [PartialOrder K] [IsOrderedRing K]

attribute [local instance] IsOrderedRing.toCharZero

include hoff hzero in
/-- A dominant weight is not negative on the coroot of a positive real root. Over a linearly
ordered field this is `TauCeti.CartanRealization.apply_realCoroot_nonneg`. -/
theorem not_apply_realCoroot_lt_zero {μ : Dual K H} (hμ : R.IsDominant μ) {β : Dual K H}
    (hpos : β ∈ R.posRootCone) : ¬ μ (ν β) < 0 := by
  intro hneg
  by_cases hβ : β ∈ Φ
  swap
  · simp [realCoroot_of_notMem hβ] at hneg
  have hsub : μ - R.realReflection hβ • μ = μ (ν β) • β := by
    rw [realReflection_smul, sub_sub_cancel]
  have hn : -(μ (ν β) • β) ∈ Δ := by
    simpa only [neg_smul] using
      PointedCone.smul_mem _ (neg_nonneg.mpr hneg.le) (R.posRootCone_le_root_hull hpos)
  exact hneg.ne (R.eq_zero_of_smul_mem_root_hull_of_neg_mem (R.ne_zero_of_mem_realRoots _ hβ)
    (hsub ▸ R.sub_smul_mem_root_hull hdiag hoff hzero _ hμ) hn)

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
      hwβ').resolve_left fun hwβ ↦ ?_⟩
  have h := R.not_apply_realCoroot_lt_zero hdiag hoff hzero hw hwβ
  rw [R.realCoroot_smul hdiag hoff hzero w β, weylGroup_smul_def, apply_ambientAction] at h
  exact h hneg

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
    rw [R.realCoroot_smul hdiag hoff hzero _ β, weylGroup_smul_def, weylGroup_apply_apply,
      R.weylSimple_inv (diag_map_intCast hdiag)]
  -- `β ≠ αᵢ`, since `sᵢ(λ)` is positive on `hᵢ`.
  have hne : β ≠ R.root i := by
    rintro rfl
    rw [hval, R.weylSimple_smul_root_self (diag_map_intCast hdiag),
      R.realCoroot_neg hdiag hoff hzero (R.root i),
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

end PartialOrder

variable [LinearOrder K] [IsStrictOrderedRing K]

include hoff hzero in
/-- **Dominant weights are nonnegative on positive real coroots**: if `μ` is dominant and `β` is
a positive real root, then `μ(β^∨) ≥ 0`. -/
theorem apply_realCoroot_nonneg {μ : Dual K H} (hμ : R.IsDominant μ) {β : Dual K H}
    (hpos : β ∈ R.posRootCone) : 0 ≤ μ (ν β) :=
  not_lt.mp (R.not_apply_realCoroot_lt_zero hdiag hoff hzero hμ hpos)

include hoff hzero in
/-- A strictly dominant weight pairs strictly positively with every positive real coroot. -/
theorem apply_realCoroot_pos {μ : Dual K H} (hμ : ∀ i, 0 < μ (R.coroot i))
    {β : Dual K H} (hβ : β ∈ Φ) (hp : β ∈ R.posRootCone) : 0 < μ (ν β) := by
  classical
  have hd := R.isDominant_iff.mpr fun i ↦ (hμ i).le
  refine (R.apply_realCoroot_nonneg hdiag hoff hzero hd hp).lt_of_ne fun he ↦ ?_
  have hs : R.realReflection hβ ∈ MulAction.stabilizer W μ :=
    MulAction.mem_stabilizer_iff.mpr ((R.realReflection_smul_eq_self_iff hβ μ).mpr he.symm)
  have hempty : {i | μ (R.coroot i) = 0} = ∅ := Set.eq_empty_of_forall_notMem fun i ↦ (hμ i).ne'
  rw [← R.parabolic_eq_stabilizer hdiag hoff hzero hd, hempty,
    CoxeterSystem.parabolic_empty, Subgroup.mem_bot] at hs
  exact R.neg_notMem_posRootCone_of_mem_realRoots _ hβ hp
    (by rw [← R.realReflection_smul_self hβ, hs, one_smul]; exact hp)

/-! ### Kac's description of the Tits cone -/

section TitsCone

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
  let C : ConvexCone K (Dual K H) :=
    { carrier := R.titsCone (diag_map_intCast hdiag)
      smul_mem' := fun _ hc _ hlam ↦ R.smul_mem_titsCone_of_nonneg _ hlam hc.le
      add_mem' := fun _ hlam _ hμ ↦ R.add_mem_titsCone hdiag hoff hzero hlam hμ }
  C.convex

end Convex

end TauCeti.CartanRealization
