/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Data.Set.Card
public import TauCeti.GroupTheory.Coxeter.Geometric.Sign
import TauCeti.GroupTheory.Coxeter.StrongExchange

/-!
# Roots and reflections of a Coxeter system

Let `cs : CoxeterSystem M W` be a Coxeter system acting on `I →₀ ℝ` through its standard
geometric representation `ρ`, with canonical form `B`. A conjugate `w sᵢ w⁻¹` of a simple
reflection acts as the orthogonal reflection

```text
v ↦ v - 2 B(β, v) β,    β = ρ(w) αᵢ,
```

in the root `β`. By Tits' theorem this reflection of the vector space determines the group
element, so the reflection `t_β = w sᵢ w⁻¹` of `W` depends only on the root `β`, and not on the
pair `(w, i)` presenting it. The roots `β` and `-β` give the same reflection, and no other root
does. Hence **`β ↦ t_β` is a bijection from the positive roots onto the reflections of `W`**.

The positive root of a reflection records the length function, extending the sign criterion
for simple roots: for a positive root `β` and any `w`,

```text
ℓ(w t_β) < ℓ(w)  ↔  ρ(w) β < 0.
```

So the right inversions of `w` correspond to the positive roots that `w` makes negative.

Conjugation by `w` permutes the reflections (`CoxeterSystem.conjReflection`), and on positive roots
it is `β ↦ ρ(w) β` whenever `ρ(w) β` stays positive. In particular a simple reflection `sᵢ`
permutes the reflections other than `sᵢ` through their positive roots other than `αᵢ`, and the
simple root `αᵢ` is not a positive combination of two other positive roots. These
are the facts on which reflection orders and the directed Bruhat graph, whose edges
`x → x t` are labelled by reflections, are built. Nothing here assumes that `W` is finite.

## Main definitions

* `CoxeterSystem.reflectionOfRoot`: the reflection `t_β` of `W` attached to a root `β`.
* `CoxeterSystem.posGeometricRoots`: the positive roots.
* `CoxeterSystem.posGeometricRootsEquiv`: the bijection from the positive roots onto the
  reflections.
* `CoxeterSystem.conjReflection`: conjugation of the reflections by an element of `W`.

## Main results

* `CoxeterSystem.geometricRepresentation_mul_simple_mul_inv`: `w sᵢ w⁻¹` acts as the reflection
  in the root `ρ(w) αᵢ`.
* `CoxeterSystem.reflectionOfRoot_geometricRepresentation_single`: `t_β = w sᵢ w⁻¹` for every
  presentation `β = ρ(w) αᵢ` of the root.
* `CoxeterSystem.reflectionOfRoot_eq_reflectionOfRoot_iff`: two roots give the same reflection
  exactly when they are equal or opposite.
* `CoxeterSystem.bijOn_reflectionOfRoot`: the positive roots correspond bijectively to the
  reflections.
* `CoxeterSystem.length_mul_reflectionOfRoot_lt_iff` and
  `CoxeterSystem.length_reflectionOfRoot_mul_lt_iff`: the sign criterion for reflections, on the
  right and on the left.
* `CoxeterSystem.length_eq_ncard_posGeometricRoots_neg`: `ℓ(w)` is the number of positive roots
  that `w` makes negative.
* `CoxeterSystem.conjReflection_posGeometricRootsEquiv`: conjugating `t_β` by `w` gives
  `t_{ρ(w) β}` when `ρ(w) β` is positive.
* `CoxeterSystem.eq_single_of_single_eq_smul_add_smul`: a simple root is not a positive
  combination of two other positive roots.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Sections 5.4 and 5.7.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 4.4.
-/

public section

namespace CoxeterSystem

variable {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)

/-! ### Conjugates of simple reflections -/

/-- **A conjugate of a simple reflection acts as a reflection in a root**: `w sᵢ w⁻¹` acts on the
geometric representation as `v ↦ v - 2 B(β, v) β` with `β = ρ(w) αᵢ`. -/
theorem geometricRepresentation_mul_simple_mul_inv (w : W) (i : I) :
    cs.geometricRepresentation (w * cs.simple i * w⁻¹) =
      Module.preReflection (cs.geometricRepresentation w (Finsupp.single i 1))
        ((2 : ℝ) • M.geometricForm (cs.geometricRepresentation w (Finsupp.single i 1))) := by
  refine LinearMap.ext fun v ↦ ?_
  have hform : M.geometricForm (Finsupp.single i 1) (cs.geometricRepresentation w⁻¹ v) =
      M.geometricForm (cs.geometricRepresentation w (Finsupp.single i 1)) v := by
    rw [← cs.geometricForm_geometricRepresentation w, Representation.self_inv_apply]
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, geometricRepresentation_simple,
    M.geometricReflection_apply, map_sub, map_smul, Representation.self_inv_apply, hform,
    Module.preReflection_apply, LinearMap.smul_apply, smul_eq_mul]

/-! ### The reflection of a root -/

/-- **The reflection of `W` attached to a root.** For a root `β = ρ(w) αᵢ` this is the reflection
`w sᵢ w⁻¹`, which depends only on `β` by
`CoxeterSystem.reflectionOfRoot_geometricRepresentation_single`. For a vector that is not a root
it is the junk value `1`. -/
noncomputable def reflectionOfRoot (β : I →₀ ℝ) : W := by
  classical
  exact if h : β ∈ cs.geometricRoots then
    let w := (cs.mem_geometricRoots.1 h).choose
    w * cs.simple (cs.mem_geometricRoots.1 h).choose_spec.choose * w⁻¹
  else 1

/-- Off the roots, `CoxeterSystem.reflectionOfRoot` takes the junk value `1`. -/
theorem reflectionOfRoot_of_notMem {β : I →₀ ℝ} (hβ : β ∉ cs.geometricRoots) :
    cs.reflectionOfRoot β = 1 := by
  simp [reflectionOfRoot, hβ]

/-- **The reflection of a root acts as the reflection in that root**, `v ↦ v - 2 B(β, v) β`. -/
theorem geometricRepresentation_reflectionOfRoot {β : I →₀ ℝ} (hβ : β ∈ cs.geometricRoots) :
    cs.geometricRepresentation (cs.reflectionOfRoot β) =
      Module.preReflection β ((2 : ℝ) • M.geometricForm β) := by
  simp only [reflectionOfRoot, hβ, dite_true]
  rw [geometricRepresentation_mul_simple_mul_inv,
    (cs.mem_geometricRoots.1 hβ).choose_spec.choose_spec]

/-- The reflection formula for the reflection of a root. -/
@[simp]
theorem geometricRepresentation_reflectionOfRoot_apply {β : I →₀ ℝ}
    (hβ : β ∈ cs.geometricRoots) (v : I →₀ ℝ) :
    cs.geometricRepresentation (cs.reflectionOfRoot β) v =
      v - (2 * M.geometricForm β v) • β := by
  rw [geometricRepresentation_reflectionOfRoot cs hβ, Module.preReflection_apply,
    LinearMap.smul_apply, smul_eq_mul]

/-- The reflection of a root negates that root. -/
theorem geometricRepresentation_reflectionOfRoot_apply_self {β : I →₀ ℝ}
    (hβ : β ∈ cs.geometricRoots) :
    cs.geometricRepresentation (cs.reflectionOfRoot β) β = -β := by
  rw [geometricRepresentation_reflectionOfRoot_apply cs hβ,
    cs.geometricForm_self_of_mem_geometricRoots hβ]
  module

/-- **The reflection of a root is characterized by its action**: by Tits' theorem, it is the only
element of `W` acting as the reflection in the root. -/
theorem reflectionOfRoot_eq_iff {β : I →₀ ℝ} (hβ : β ∈ cs.geometricRoots) {t : W} :
    cs.reflectionOfRoot β = t ↔
      cs.geometricRepresentation t = Module.preReflection β ((2 : ℝ) • M.geometricForm β) := by
  rw [← geometricRepresentation_reflectionOfRoot cs hβ,
    cs.geometricRepresentation_injective.eq_iff, eq_comm]

/-- **The reflection of a root does not depend on its presentation**: `t_β = w sᵢ w⁻¹` whenever
`β = ρ(w) αᵢ`. -/
theorem reflectionOfRoot_geometricRepresentation_single (w : W) (i : I) :
    cs.reflectionOfRoot (cs.geometricRepresentation w (Finsupp.single i 1)) =
      w * cs.simple i * w⁻¹ :=
  (cs.reflectionOfRoot_eq_iff (cs.mem_geometricRoots.2 ⟨w, i, rfl⟩)).2
    (cs.geometricRepresentation_mul_simple_mul_inv w i)

/-- The reflection of a simple root is the simple reflection. -/
@[simp]
theorem reflectionOfRoot_single (i : I) :
    cs.reflectionOfRoot (Finsupp.single i 1) = cs.simple i := by
  simpa using cs.reflectionOfRoot_geometricRepresentation_single 1 i

/-- The reflection of a root is a reflection of the Coxeter system. -/
theorem isReflection_reflectionOfRoot {β : I →₀ ℝ} (hβ : β ∈ cs.geometricRoots) :
    cs.IsReflection (cs.reflectionOfRoot β) := by
  obtain ⟨w, i, rfl⟩ := cs.mem_geometricRoots.1 hβ
  rw [reflectionOfRoot_geometricRepresentation_single]
  exact ⟨w, i, rfl⟩

/-- **Every reflection is the reflection of a root.** -/
theorem exists_reflectionOfRoot_eq {t : W} (ht : cs.IsReflection t) :
    ∃ β ∈ cs.geometricRoots, cs.reflectionOfRoot β = t := by
  obtain ⟨w, i, rfl⟩ := ht
  exact ⟨_, cs.mem_geometricRoots.2 ⟨w, i, rfl⟩,
    cs.reflectionOfRoot_geometricRepresentation_single w i⟩

/-- **The reflections of roots are equivariant**: the reflection of `ρ(w) β` is the conjugate of
the reflection of `β` by `w`. Off the roots both sides are `1`. -/
@[simp]
theorem reflectionOfRoot_geometricRepresentation (w : W) (β : I →₀ ℝ) :
    cs.reflectionOfRoot (cs.geometricRepresentation w β) = w * cs.reflectionOfRoot β * w⁻¹ := by
  by_cases hβ : β ∈ cs.geometricRoots
  · obtain ⟨u, i, rfl⟩ := cs.mem_geometricRoots.1 hβ
    rw [← mul_apply_eq_comp, ← map_mul, reflectionOfRoot_geometricRepresentation_single,
      reflectionOfRoot_geometricRepresentation_single]
    group
  · have hβ' : cs.geometricRepresentation w β ∉ cs.geometricRoots := by simpa using hβ
    simp [cs.reflectionOfRoot_of_notMem hβ, cs.reflectionOfRoot_of_notMem hβ']

/-- Opposite roots have the same reflection. Off the roots both sides are `1`. -/
@[simp]
theorem reflectionOfRoot_neg (β : I →₀ ℝ) : cs.reflectionOfRoot (-β) = cs.reflectionOfRoot β := by
  by_cases hβ : β ∈ cs.geometricRoots
  · obtain ⟨w, i, rfl⟩ := cs.mem_geometricRoots.1 hβ
    rw [← cs.geometricRepresentation_mul_simple_single,
      reflectionOfRoot_geometricRepresentation_single,
      reflectionOfRoot_geometricRepresentation_single]
    group
  · have hβ' : -β ∉ cs.geometricRoots := by simpa using hβ
    rw [cs.reflectionOfRoot_of_notMem hβ, cs.reflectionOfRoot_of_notMem hβ']

/-- **Two roots have the same reflection exactly when they are equal or opposite.** Only one of
the two vectors needs to be known to be a root: a reflection is never the junk value `1`. -/
theorem reflectionOfRoot_eq_reflectionOfRoot_iff {β β' : I →₀ ℝ} (hβ : β ∈ cs.geometricRoots) :
    cs.reflectionOfRoot β = cs.reflectionOfRoot β' ↔ β = β' ∨ β = -β' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hβ' : β' ∈ cs.geometricRoots := by
      by_contra hβ'
      rw [cs.reflectionOfRoot_of_notMem hβ'] at h
      simpa [h] using (cs.isReflection_reflectionOfRoot hβ).odd_length
    -- the reflection in `β'` negates `β`, so `β` is the multiple `B(β', β) β'` of `β'`
    have hself := cs.geometricRepresentation_reflectionOfRoot_apply_self hβ
    rw [h, cs.geometricRepresentation_reflectionOfRoot_apply hβ'] at hself
    set c := M.geometricForm β' β
    have hc : β = c • β' := by
      have : (2 : ℝ) • β = (2 * c) • β' := by linear_combination (norm := module) hself
      rw [mul_smul] at this
      exact smul_right_injective _ two_ne_zero this
    -- both roots have norm one, so `c = ±1`
    rcases cs.eq_one_or_eq_neg_one_of_smul_mem_geometricRoots hβ' (hc ▸ hβ) with hc₁ | hc₁
    · exact Or.inl (by rw [hc, hc₁, one_smul])
    · exact Or.inr (by rw [hc, hc₁, neg_one_smul])
  · rintro (rfl | rfl)
    · rfl
    · exact cs.reflectionOfRoot_neg β'

/-! ### Positive roots and reflections -/

/-- The **positive roots**: the roots that are positive vectors, that is nonzero with nonnegative
coefficients. Every root is positive or the negative of a positive root
(`CoxeterSystem.pos_or_neg_of_mem_geometricRoots`). -/
def posGeometricRoots : Set (I →₀ ℝ) :=
  {v | v ∈ cs.geometricRoots ∧ 0 < v}

theorem mem_posGeometricRoots {v : I →₀ ℝ} :
    v ∈ cs.posGeometricRoots ↔ v ∈ cs.geometricRoots ∧ 0 < v :=
  Iff.rfl

/-- The simple roots are positive roots. -/
@[simp]
theorem single_mem_posGeometricRoots (i : I) : Finsupp.single i 1 ∈ cs.posGeometricRoots :=
  ⟨cs.single_mem_geometricRoots i, lt_of_le_of_ne (Finsupp.single_nonneg.2 zero_le_one)
    (Finsupp.single_ne_zero.2 one_ne_zero).symm⟩

/-- **The positive roots correspond bijectively to the reflections** of the Coxeter system,
the positive root `β` going to its reflection `t_β`. -/
theorem bijOn_reflectionOfRoot :
    Set.BijOn cs.reflectionOfRoot cs.posGeometricRoots {t | cs.IsReflection t} := by
  refine ⟨fun β hβ ↦ cs.isReflection_reflectionOfRoot hβ.1, fun β hβ β' hβ' h ↦ ?_,
    fun t ht ↦ ?_⟩
  · refine ((cs.reflectionOfRoot_eq_reflectionOfRoot_iff hβ.1).1 h).resolve_right ?_
    rintro rfl
    exact lt_asymm hβ'.2 (neg_pos.1 hβ.2)
  · obtain ⟨β, hβ, rfl⟩ := cs.exists_reflectionOfRoot_eq ht
    rcases cs.pos_or_neg_of_mem_geometricRoots hβ with hpos | hneg
    · exact ⟨β, ⟨hβ, hpos⟩, rfl⟩
    · exact ⟨-β, ⟨(cs.neg_mem_geometricRoots_iff).2 hβ, neg_pos.2 hneg⟩,
        cs.reflectionOfRoot_neg β⟩

/-- **The bijection from the positive roots onto the reflections**, `β ↦ t_β`. -/
noncomputable def posGeometricRootsEquiv :
    cs.posGeometricRoots ≃ {t : W | cs.IsReflection t} :=
  cs.bijOn_reflectionOfRoot.equiv _

@[simp]
theorem coe_posGeometricRootsEquiv (β : cs.posGeometricRoots) :
    (cs.posGeometricRootsEquiv β : W) = cs.reflectionOfRoot β :=
  (rfl)

@[simp]
theorem reflectionOfRoot_posGeometricRootsEquiv_symm (t : {t : W | cs.IsReflection t}) :
    cs.reflectionOfRoot (cs.posGeometricRootsEquiv.symm t) = t := by
  rw [← coe_posGeometricRootsEquiv, Equiv.apply_symm_apply]

/-! ### The sign criterion for reflections -/

/-- One direction of the sign criterion: if `w` makes the positive root `β` negative, then `t_β`
is a right inversion of `w`. -/
private theorem length_mul_reflectionOfRoot_lt {β : I →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots)
    {w : W} (hw : cs.geometricRepresentation w β < 0) :
    cs.length (w * cs.reflectionOfRoot β) < cs.length w := by
  -- induction on `ℓ(w)`, writing `w = sᵢ w'` for a left descent `i` of `w`
  induction hn : cs.length w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  subst hn
  have hw₁ : w ≠ 1 := by
    rintro rfl
    exact lt_asymm hβ.2 (by simpa using hw)
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw₁
  obtain ⟨w', rfl⟩ : ∃ w', w = cs.simple i * w' := ⟨cs.simple i * w, by simp⟩
  have hi' : cs.length w' < cs.length (cs.simple i * w') := by
    simpa [IsLeftDescent, ← mul_assoc] using hi
  have hroot : cs.geometricRepresentation (cs.simple i * w') β ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff _).2 hβ.1
  have hw'β : cs.geometricRepresentation w' β =
      M.geometricReflection i (cs.geometricRepresentation (cs.simple i * w') β) := by
    rw [← cs.geometricRepresentation_simple, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc,
      simple_mul_simple_self, one_mul]
  by_cases heq : cs.geometricRepresentation (cs.simple i * w') β = -Finsupp.single i 1
  · -- `w'` sends `β` to `αᵢ`, so `w' t_β w'⁻¹ = sᵢ` and `sᵢ w' t_β = w'`
    have hw'α : cs.geometricRepresentation w' β = Finsupp.single i 1 := by
      rw [hw'β, heq, map_neg, M.geometricReflection_apply_single_self, neg_neg]
    have hconj : w' * cs.reflectionOfRoot β * w'⁻¹ = cs.simple i := by
      rw [← reflectionOfRoot_geometricRepresentation, hw'α, reflectionOfRoot_single]
    have hmul : cs.simple i * w' * cs.reflectionOfRoot β = w' := by
      calc cs.simple i * w' * cs.reflectionOfRoot β
          = cs.simple i * (w' * cs.reflectionOfRoot β * w'⁻¹) * w' := by group
        _ = w' := by rw [hconj, simple_mul_simple_self, one_mul]
    rwa [hmul]
  · -- otherwise `w'` still makes `β` negative, and induction applies to the shorter `w'`
    have hneg' : cs.geometricRepresentation w' β < 0 := by
      have hpos := cs.geometricReflection_pos_of_mem_geometricRoots (i := i)
        ((cs.neg_mem_geometricRoots_iff).2 hroot) (neg_pos.2 hw)
        (fun h ↦ heq (by rw [← h, neg_neg]))
      rwa [map_neg, ← hw'β, neg_pos] at hpos
    have hlt := ih _ hi' hneg' rfl
    have hle := cs.length_mul_le (cs.simple i) (w' * cs.reflectionOfRoot β)
    rw [length_simple, ← mul_assoc] at hle
    omega

/-- **The sign criterion for reflections**: for a positive root `β`, the reflection `t_β` is a
right inversion of `w`, that is `ℓ(w t_β) < ℓ(w)`, exactly when `w` makes `β` negative. -/
theorem length_mul_reflectionOfRoot_lt_iff {β : I →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) (w : W) :
    cs.length (w * cs.reflectionOfRoot β) < cs.length w ↔
      cs.geometricRepresentation w β < 0 := by
  refine ⟨fun h ↦ ?_, cs.length_mul_reflectionOfRoot_lt hβ⟩
  refine ((cs.pos_or_neg_of_mem_geometricRoots
    ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w).2 hβ.1)).resolve_left
    fun hpos ↦ ?_)
  -- `w t_β` makes `β` negative, so `(w t_β) t_β = w` is shorter than `w t_β`
  have hneg : cs.geometricRepresentation (w * cs.reflectionOfRoot β) β < 0 := by
    rwa [map_mul, mul_apply_eq_comp, cs.geometricRepresentation_reflectionOfRoot_apply_self hβ.1,
      map_neg, neg_lt_zero]
  have hlt := cs.length_mul_reflectionOfRoot_lt hβ hneg
  rw [mul_assoc, (cs.isReflection_reflectionOfRoot hβ.1).mul_self, mul_one] at hlt
  exact lt_asymm h hlt

/-- The sign criterion for reflections, positive form: for a positive root `β`,
`ℓ(w) < ℓ(w t_β)` exactly when `w` keeps `β` positive. -/
theorem length_lt_length_mul_reflectionOfRoot_iff {β : I →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots)
    (w : W) :
    cs.length w < cs.length (w * cs.reflectionOfRoot β) ↔
      0 < cs.geometricRepresentation w β := by
  have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff w).2 hβ.1
  refine ⟨fun h ↦ (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦
    lt_asymm h ((cs.length_mul_reflectionOfRoot_lt_iff hβ w).2 hneg), fun hpos ↦ ?_⟩
  refine lt_of_le_of_ne (not_lt.1 fun h ↦ ?_)
    ((cs.isReflection_reflectionOfRoot hβ.1).length_mul_left_ne w).symm
  exact lt_asymm hpos ((cs.length_mul_reflectionOfRoot_lt_iff hβ w).1 h)

/-- **The right inversions of `w` are the reflections of the positive roots that `w` makes
negative.** -/
theorem isRightInversion_reflectionOfRoot_iff {β : I →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots)
    (w : W) :
    cs.IsRightInversion w (cs.reflectionOfRoot β) ↔ cs.geometricRepresentation w β < 0 := by
  rw [IsRightInversion, and_iff_right (cs.isReflection_reflectionOfRoot hβ.1),
    length_mul_reflectionOfRoot_lt_iff cs hβ]

/-- **The sign criterion for reflections, on the left**: for a positive root `β`,
`ℓ(t_β w) < ℓ(w)` exactly when `w⁻¹` makes `β` negative. -/
theorem length_reflectionOfRoot_mul_lt_iff {β : I →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots)
    (w : W) :
    cs.length (cs.reflectionOfRoot β * w) < cs.length w ↔
      cs.geometricRepresentation w⁻¹ β < 0 := by
  rw [← cs.length_inv (cs.reflectionOfRoot β * w), ← cs.length_inv w, mul_inv_rev,
    (cs.isReflection_reflectionOfRoot hβ.1).inv, length_mul_reflectionOfRoot_lt_iff cs hβ]

/-- **The left inversions of `w` are the reflections of the positive roots that `w⁻¹` makes
negative.** -/
theorem isLeftInversion_reflectionOfRoot_iff {β : I →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots)
    (w : W) :
    cs.IsLeftInversion w (cs.reflectionOfRoot β) ↔ cs.geometricRepresentation w⁻¹ β < 0 := by
  rw [IsLeftInversion, and_iff_right (cs.isReflection_reflectionOfRoot hβ.1),
    length_reflectionOfRoot_mul_lt_iff cs hβ]

/-- **The right inversion set as a set of roots**: the reflections of the positive roots that `w`
makes negative are exactly the right inversions of `w`. -/
theorem image_reflectionOfRoot_eq_setOf_isRightInversion (w : W) :
    cs.reflectionOfRoot '' {β | β ∈ cs.posGeometricRoots ∧ cs.geometricRepresentation w β < 0} =
      {t | cs.IsRightInversion w t} := by
  ext t
  refine ⟨?_, fun ht ↦ ?_⟩
  · rintro ⟨β, ⟨hβ, hw⟩, rfl⟩
    exact (cs.isRightInversion_reflectionOfRoot_iff hβ w).2 hw
  · obtain ⟨β, hβ, rfl⟩ := cs.bijOn_reflectionOfRoot.surjOn ht.1
    exact ⟨β, ⟨hβ, (cs.isRightInversion_reflectionOfRoot_iff hβ w).1 ht⟩, rfl⟩

/-- **The length counts the positive roots made negative**: `ℓ(w)` is the number of positive
roots `β` with `ρ(w) β < 0`. -/
theorem length_eq_ncard_posGeometricRoots_neg (w : W) :
    cs.length w =
      {β | β ∈ cs.posGeometricRoots ∧ cs.geometricRepresentation w β < 0}.ncard := by
  classical
  -- the right inversions of `w` are the entries of the right inversion sequence of a reduced word
  have hω := cs.isReduced_reducedWord w
  have hinv : {t | cs.IsRightInversion w t} = ((cs.rightInvSeq (cs.reducedWord w)).toFinset :
      Set W) := by
    ext t
    simp [cs.mem_rightInvSeq_iff_isRightInversion hω, cs.wordProd_reducedWord]
  rw [← (cs.bijOn_reflectionOfRoot.injOn.mono (Set.sep_subset _ _)).ncard_image,
    image_reflectionOfRoot_eq_setOf_isRightInversion, hinv, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hω.nodup_rightInvSeq, length_rightInvSeq, length_reducedWord]

/-! ### Conjugating reflections and simple roots -/

/-- **Conjugation of the reflections** of a Coxeter system by an element `w` of `W`,
`t ↦ w t w⁻¹`. -/
def conjReflection (w : W) (t : {t : W | cs.IsReflection t}) : {t : W | cs.IsReflection t} :=
  ⟨w * t * w⁻¹, IsReflection.conj t.property w⟩

@[simp]
theorem coe_conjReflection (w : W) (t : {t : W | cs.IsReflection t}) :
    (cs.conjReflection w t : W) = w * t * w⁻¹ :=
  (rfl)

@[simp]
theorem conjReflection_one (t : {t : W | cs.IsReflection t}) : cs.conjReflection 1 t = t := by
  ext
  simp

@[simp]
theorem conjReflection_mul (w w' : W) (t : {t : W | cs.IsReflection t}) :
    cs.conjReflection (w * w') t = cs.conjReflection w (cs.conjReflection w' t) := by
  ext
  simp [mul_assoc]

@[simp]
theorem conjReflection_inv_conjReflection (w : W) (t : {t : W | cs.IsReflection t}) :
    cs.conjReflection w⁻¹ (cs.conjReflection w t) = t := by
  rw [← conjReflection_mul, inv_mul_cancel, conjReflection_one]

@[simp]
theorem conjReflection_conjReflection_inv (w : W) (t : {t : W | cs.IsReflection t}) :
    cs.conjReflection w (cs.conjReflection w⁻¹ t) = t := by
  rw [← conjReflection_mul, mul_inv_cancel, conjReflection_one]

/-- Conjugation by a simple reflection is an involution of the reflections. -/
@[simp]
theorem conjReflection_simple_conjReflection_simple (i : I) (t : {t : W | cs.IsReflection t}) :
    cs.conjReflection (cs.simple i) (cs.conjReflection (cs.simple i) t) = t := by
  simpa using cs.conjReflection_inv_conjReflection (cs.simple i) t

/-- Conjugation by `w` sends a reflection `t` to `w` exactly when `t = w`. -/
theorem coe_conjReflection_eq_iff (w : W) (t : {t : W | cs.IsReflection t}) :
    (cs.conjReflection w t : W) = w ↔ (t : W) = w := by
  rw [coe_conjReflection, mul_inv_eq_iff_eq_mul, mul_right_inj]

/-- **The reflection of a root is equivariant**, on the positive roots: conjugating `t_β` by `w`
gives the reflection of `ρ(w) β` whenever that root is again positive. -/
theorem conjReflection_posGeometricRootsEquiv (w : W) {β : I →₀ ℝ}
    (hβ : β ∈ cs.posGeometricRoots)
    (hwβ : cs.geometricRepresentation w β ∈ cs.posGeometricRoots) :
    cs.conjReflection w (cs.posGeometricRootsEquiv ⟨β, hβ⟩) =
      cs.posGeometricRootsEquiv ⟨cs.geometricRepresentation w β, hwβ⟩ := by
  ext
  simp

/-- The reflection of a positive root is the simple reflection `sᵢ` exactly when the root is the
simple root `αᵢ`. -/
@[simp]
theorem reflectionOfRoot_eq_simple_iff {β : I →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) (i : I) :
    cs.reflectionOfRoot β = cs.simple i ↔ β = Finsupp.single i 1 := by
  rw [← cs.reflectionOfRoot_single i]
  exact cs.bijOn_reflectionOfRoot.injOn.eq_iff hβ (cs.single_mem_posGeometricRoots i)

/-- The reflection of the simple root `αᵢ` is the simple reflection `sᵢ`. -/
@[simp]
theorem posGeometricRootsEquiv_single (i : I) :
    cs.posGeometricRootsEquiv ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩ =
      ⟨cs.simple i, cs.isReflection_simple i⟩ :=
  Subtype.ext (by simp)

/-- A simple reflection keeps every positive root other than its own simple root positive. -/
theorem geometricRepresentation_simple_mem_posGeometricRoots {β : I →₀ ℝ}
    (hβ : β ∈ cs.posGeometricRoots) {i : I} (hne : β ≠ Finsupp.single i 1) :
    cs.geometricRepresentation (cs.simple i) β ∈ cs.posGeometricRoots := by
  obtain ⟨hβr, hβp⟩ := cs.mem_posGeometricRoots.1 hβ
  have h := (cs.bijOn_geometricReflection_geometricRoots i).mapsTo ⟨hβr, hβp, hne⟩
  rw [geometricRepresentation_simple]
  exact cs.mem_posGeometricRoots.2 ⟨h.1, h.2.1⟩

/-- A simple reflection `sᵢ` sends no nonnegative vector to `αᵢ`, since `sᵢ αᵢ = -αᵢ`. -/
theorem geometricRepresentation_simple_ne_single {β : I →₀ ℝ} (hβ : 0 ≤ β) {i : I} :
    cs.geometricRepresentation (cs.simple i) β ≠ Finsupp.single i 1 := by
  rw [geometricRepresentation_simple]
  intro h
  have hinv : M.geometricReflection i (M.geometricReflection i β) = β :=
    LinearMap.congr_fun (M.geometricReflection_mul_self i) β
  rw [h, M.geometricReflection_apply_single_self] at hinv
  have hβi := hβ i
  rw [← hinv] at hβi
  norm_num at hβi

/-- **A simple root is not a positive combination of another positive root and a nonnegative
vector**: if `αᵢ = a α + b β` with `a > 0`, `b ≥ 0`, `α` a positive root and `β ≥ 0`, then
`α = αᵢ`. -/
theorem eq_single_of_single_eq_smul_add_smul {α β : I →₀ ℝ} (hα : α ∈ cs.posGeometricRoots)
    (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {i : I}
    (h : Finsupp.single i 1 = a • α + b • β) : α = Finsupp.single i 1 := by
  obtain ⟨hαr, hαp⟩ := cs.mem_posGeometricRoots.1 hα
  have hsupp (j : I) (hj : j ≠ i) : α j = 0 := by
    have hj' := congrArg (· j) h
    simp only [Finsupp.single_eq_of_ne hj, add_apply, smul_apply,
      smul_eq_mul] at hj'
    have hαj : 0 ≤ α j := hαp.le j
    have hβj : 0 ≤ β j := hβ j
    nlinarith [mul_nonneg ha.le hαj, mul_nonneg hb hβj]
  exact cs.eq_single_of_mem_geometricRoots_of_pos hαr hαp hsupp

end CoxeterSystem
