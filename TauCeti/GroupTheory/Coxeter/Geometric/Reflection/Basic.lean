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

So the right inversions of `w` correspond to the positive roots that `w` makes negative. These
are the facts on which reflection orders and the directed Bruhat graph, whose edges
`x → x t` are labelled by reflections, are built. Nothing here assumes that `W` is finite.

## Main definitions

* `CoxeterSystem.reflectionOfRoot`: the reflection `t_β` of `W` attached to a root `β`.
* `CoxeterSystem.posGeometricRoots`: the positive roots.
* `CoxeterSystem.posGeometricRootsEquiv`: the bijection from the positive roots onto the
  reflections.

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

/-- The simple root at a given index, as a positive root. -/
noncomputable def simplePositiveRoot (i : I) : cs.posGeometricRoots :=
  ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩

/-- The underlying vector of a simple positive root is the corresponding basis vector. -/
@[simp]
theorem coe_simplePositiveRoot (i : I) :
    (cs.simplePositiveRoot i).val = Finsupp.single i 1 :=
  (rfl)

/-- A combination of positive roots with a nonnegative first coefficient and a positive
second coefficient differs from a simple root whenever the second root does. -/
theorem ne_simplePositiveRoot_of_nonneg_pos_combination (i : I)
    {α β γ : cs.posGeometricRoots} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hγ : γ.val = a • α.val + b • β.val) (hβ : β ≠ cs.simplePositiveRoot i) :
    γ ≠ cs.simplePositiveRoot i := by
  obtain ⟨hroot, hpos⟩ := cs.mem_posGeometricRoots.mp β.property
  obtain ⟨j, hji, hj⟩ := cs.exists_ne_pos_of_mem_geometricRoots hroot hpos
    (fun heq ↦ hβ (Subtype.ext (heq.trans (cs.coe_simplePositiveRoot i).symm)))
  have hαj := (cs.mem_posGeometricRoots.mp α.property).2.le j
  have hγj : 0 < γ.val j := by
    simpa only [hγ, add_apply, smul_apply, smul_eq_mul] using
      add_pos_of_nonneg_of_pos (mul_nonneg ha hαj) (mul_pos hb hj)
  intro heq
  simp [heq, Finsupp.single_eq_of_ne hji] at hγj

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

variable {cs}

private theorem simpleReflection_mapsTo_compl (i : I) {β : cs.posGeometricRoots}
    (hβ : β ≠ cs.simplePositiveRoot i) :
    M.geometricReflection i β.val ∈ cs.posGeometricRoots ∧
      M.geometricReflection i β.val ≠ Finsupp.single i 1 := by
  obtain ⟨hroot, hpos⟩ := cs.mem_posGeometricRoots.mp β.property
  have h := (cs.bijOn_geometricReflection_geometricRoots i).mapsTo
    ⟨hroot, hpos, fun heq ↦ hβ (Subtype.ext (heq.trans (cs.coe_simplePositiveRoot i).symm))⟩
  exact ⟨cs.mem_posGeometricRoots.mpr ⟨h.1, h.2.1⟩, h.2.2⟩

private noncomputable def simpleConjRootCompl (i : I)
    (β : {β : cs.posGeometricRoots // β ≠ cs.simplePositiveRoot i}) :
    {β : cs.posGeometricRoots // β ≠ cs.simplePositiveRoot i} :=
  ⟨⟨M.geometricReflection i β.val.val, (simpleReflection_mapsTo_compl i β.property).1⟩,
    fun h ↦ (simpleReflection_mapsTo_compl i β.property).2 (by
      simpa using congrArg Subtype.val h)⟩

@[simp]
private theorem simpleConjRootCompl_val (i : I)
    (β : {β : cs.posGeometricRoots // β ≠ cs.simplePositiveRoot i}) :
    (simpleConjRootCompl i β).val.val = M.geometricReflection i β.val.val :=
  rfl

private noncomputable def simpleConjRootComplEquiv (i : I) :
    Equiv.Perm {β : cs.posGeometricRoots // β ≠ cs.simplePositiveRoot i} :=
  Function.Involutive.toPerm (f := simpleConjRootCompl i) fun β ↦ by
    apply Subtype.ext
    apply Subtype.ext
    simp only [simpleConjRootCompl_val, ← mul_apply_eq_comp,
      M.geometricReflection_mul_self, one_apply_eq_self]

/-- The action of a simple reflection on positive roots, with its own root fixed. Under the
root/reflection bijection this is conjugation by the simple reflection. -/
noncomputable def simpleConjRootEquiv (cs : CoxeterSystem M W) (i : I) :
    Equiv.Perm cs.posGeometricRoots := by
  classical
  exact Equiv.Perm.ofSubtype (simpleConjRootComplEquiv i)

/-- The positive-root permutation fixes the root of the conjugating simple reflection. -/
@[simp]
theorem simpleConjRootEquiv_simplePositiveRoot (i : I) :
    cs.simpleConjRootEquiv i (cs.simplePositiveRoot i) = cs.simplePositiveRoot i := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_not_mem (simpleConjRootComplEquiv i) (not_not_intro rfl)

/-- Away from the fixed simple root the permutation acts by the geometric reflection. -/
theorem coe_simpleConjRootEquiv_of_ne (i : I) {β : cs.posGeometricRoots}
    (hβ : β ≠ cs.simplePositiveRoot i) :
    (cs.simpleConjRootEquiv i β).val = M.geometricReflection i β.val := by
  classical
  exact congrArg Subtype.val
    (Equiv.Perm.ofSubtype_apply_of_mem (simpleConjRootComplEquiv i) hβ)

/-- The inverse of the simple-reflection permutation on positive roots is itself. -/
@[simp]
theorem simpleConjRootEquiv_symm (i : I) :
    (cs.simpleConjRootEquiv i).symm = cs.simpleConjRootEquiv i := by
  classical
  rw [simpleConjRootEquiv, ← Equiv.Perm.inv_def, ← map_inv, Equiv.Perm.inv_def,
    simpleConjRootComplEquiv]
  exact congrArg _ (Function.Involutive.toPerm_symm _)

/-- Conjugating twice by the same simple reflection recovers the original positive root. -/
@[simp]
theorem simpleConjRootEquiv_apply_apply (i : I) (β : cs.posGeometricRoots) :
    cs.simpleConjRootEquiv i (cs.simpleConjRootEquiv i β) = β := by
  simpa only [simpleConjRootEquiv_symm] using (cs.simpleConjRootEquiv i).symm_apply_apply β

/-- The positive-root permutation maps a root to the simple root exactly when it already is
that simple root. -/
@[simp]
theorem simpleConjRootEquiv_eq_simplePositiveRoot_iff (i : I) {β : cs.posGeometricRoots} :
    cs.simpleConjRootEquiv i β = cs.simplePositiveRoot i ↔ β = cs.simplePositiveRoot i := by
  rw [← (cs.simpleConjRootEquiv i).eq_symm_apply, simpleConjRootEquiv_symm,
    simpleConjRootEquiv_simplePositiveRoot]

/-- The permutation on positive roots corresponds to conjugation on reflections. -/
@[simp]
theorem reflectionOfRoot_simpleConjRootEquiv (i : I) (β : cs.posGeometricRoots) :
    cs.reflectionOfRoot (cs.simpleConjRootEquiv i β).val =
      cs.simple i * cs.reflectionOfRoot β.val * cs.simple i := by
  by_cases hβ : β = cs.simplePositiveRoot i
  · simp [hβ]
  · rw [coe_simpleConjRootEquiv_of_ne i hβ, ← cs.geometricRepresentation_simple,
      cs.reflectionOfRoot_geometricRepresentation, cs.inv_simple]

variable (cs)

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

end CoxeterSystem
