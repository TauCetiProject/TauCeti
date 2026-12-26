/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Sign
public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic

/-!
# Positive geometric roots and reflections of a Coxeter system

The standard geometric representation `CoxeterSystem.geometricRepresentation` sends the simple
reflection `sᵢ` to the orthogonal reflection in the hyperplane perpendicular to the simple root
`αᵢ`, for the canonical bilinear form `B`. Conjugating by `w` gives, for every root
`β = ρ(w) αᵢ`, the reflection `t = w sᵢ w⁻¹` in the hyperplane perpendicular to `β`. Tits'
faithfulness theorem makes this assignment depend only on the vector `β`, not on the chosen
representative `(w, i)`: two representatives of the same root give the same element of `W`.

Passing to the positive half of the root set, which meets every pair `{β, -β}` in exactly one
vector, gives a bijection between **positive geometric roots** and **reflections** of the Coxeter
system (`CoxeterSystem.posRootReflectionEquiv`). For a reflection written as `w sᵢ w⁻¹`, the
corresponding positive root is `ρ(w) αᵢ` or its negative according to the geometric sign
criterion. Conjugation by an arbitrary `w : W` transports both sides of the bijection by the
geometric action, and for a positive root `β` with reflection `t`,

`ℓ(w * t) < ℓ(w) ↔ ρ(w) β < 0`,

so the sign of the transported root records which way the Bruhat graph edge `w ↔ w * t` points.
This is the root labelling used to define reflection orders and increasing Bruhat paths.

## Main results

* `CoxeterMatrix.rootReflection`: the orthogonal reflection in the hyperplane perpendicular to a
  vector, generalizing `CoxeterMatrix.geometricReflection`.
* `CoxeterSystem.geometricRepresentation_conj_simple`: the conjugate `w sᵢ w⁻¹` acts as
  `rootReflection (ρ(w) αᵢ)`.
* `CoxeterSystem.posRootReflectionEquiv`: the bijection between positive geometric roots and
  reflections, with explicit forward and inverse maps.
* `CoxeterSystem.length_mul_reflectionOfRoot_lt_iff`: the length change of a Bruhat
  reflection step in terms of the sign of the rotated root.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Sections 5.3–5.4.
* M. J. Dyer, *Hecke algebras and shellings of Bruhat intervals*, Compositio Mathematica 89 (1993),
  91–115, §2, for the root indexing of reflections.
-/

public section

namespace TauCeti

/-- The positive representative of a nonzero vector in an ordered additive group: the vector
itself if it is positive, and its negative otherwise. Unlike Mathlib's positive part `v⁺`, which
is `v ⊔ 0`, this picks the positive element of the pair `{v, -v}`; it is used to choose the
positive root in the root/reflection correspondence of a Coxeter system. -/
noncomputable def posRepresentative {V : Type*} [AddCommGroup V] [Preorder V] (v : V) : V := by
  classical
  exact if 0 < v then v else -v

/-- The positive representative of a positive vector is that vector. -/
theorem posRepresentative_of_pos {V : Type*} [AddCommGroup V] [Preorder V] {v : V} (hv : 0 < v) :
    TauCeti.posRepresentative v = v := by
  classical
  simp [TauCeti.posRepresentative, hv]

/-- The positive representative of a negative vector is its negative. -/
theorem posRepresentative_of_neg {V : Type*} [AddCommGroup V] [Preorder V] {v : V} (hv : v < 0) :
    TauCeti.posRepresentative v = -v := by
  classical
  simp [TauCeti.posRepresentative, hv.not_gt]

end TauCeti

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- **Reflection in the hyperplane orthogonal to a vector** `β` of the standard geometric
representation: `v ↦ v - 2 B(β, v) β`. For `β = αᵢ` this is the simple reflection
`CoxeterMatrix.geometricReflection i`. -/
noncomputable def rootReflection (β : B →₀ ℝ) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) β).comp ((2 : ℝ) • M.geometricForm β)

/-- The reflection formula `v ↦ v - 2 B(β, v) β`. -/
@[simp]
theorem rootReflection_apply (β v : B →₀ ℝ) :
    M.rootReflection β v = v - (2 * M.geometricForm β v) • β := by
  simp [rootReflection, LinearMap.toSpanSingleton_apply]

/-- The reflection in `αᵢ` is the `i`-th simple reflection of the geometric representation. -/
theorem rootReflection_single (i : B) :
    M.rootReflection (Finsupp.single i 1) = M.geometricReflection i := by
  apply LinearMap.ext
  intro v
  simp [M.rootReflection_apply, M.geometricReflection_apply]

/-- The reflection depends only on the line spanned by its normal vector. -/
@[simp]
theorem rootReflection_neg (β : B →₀ ℝ) : M.rootReflection (-β) = M.rootReflection β := by
  apply LinearMap.ext
  intro v
  simp [M.rootReflection_apply]

/-- Taking the positive representative of a vector does not change its reflection hyperplane. -/
@[simp]
theorem rootReflection_posRepresentative {v : B →₀ ℝ} :
    M.rootReflection (TauCeti.posRepresentative v) = M.rootReflection v := by
  classical
  unfold TauCeti.posRepresentative
  split_ifs with hpos
  · rfl
  · rw [M.rootReflection_neg]

/-- A unit vector is negated by reflection in its own hyperplane. -/
theorem rootReflection_apply_self {β : B →₀ ℝ} (hβ : M.geometricForm β β = 1) :
    M.rootReflection β β = -β := by
  rw [M.rootReflection_apply, hβ]
  module

/-- The canonical form of `v - 2 B(β, v) • β` against a unit vector `β`. -/
private theorem geometricForm_rootReflection_apply (β v : B →₀ ℝ)
    (hβ : M.geometricForm β β = 1) :
    M.geometricForm β (v - (2 * M.geometricForm β v) • β) = -M.geometricForm β v := by
  simp only [map_sub, map_smul, smul_eq_mul, hβ]
  ring

/-- Reflection in the hyperplane of a unit vector is an involution. -/
theorem rootReflection_mul_self {β : B →₀ ℝ} (hβ : M.geometricForm β β = 1) :
    M.rootReflection β * M.rootReflection β = 1 := by
  apply LinearMap.ext
  intro v
  simp only [mul_apply_eq_comp, one_apply_eq_self]
  rw [M.rootReflection_apply, M.rootReflection_apply,
    M.geometricForm_rootReflection_apply β v hβ, mul_neg, neg_smul, sub_neg_eq_add,
    sub_add_cancel]

/-- Two vectors with the same reflection hyperplane, the second of unit norm, agree up to sign. -/
theorem eq_or_eq_neg_of_rootReflection_eq_unit {β γ : B →₀ ℝ}
    (hγ : M.geometricForm γ γ = 1)
    (h : M.rootReflection β = M.rootReflection γ) : β = γ ∨ β = -γ := by
  have happ : M.rootReflection β γ = M.rootReflection γ γ := LinearMap.congr_fun h γ
  rw [M.rootReflection_apply, M.rootReflection_apply_self hγ] at happ
  have hγeq' : γ = -γ + (2 * M.geometricForm β γ) • β := sub_eq_iff_eq_add.mp happ
  have htwice : (2 : ℝ) • γ = (2 : ℝ) • (M.geometricForm β γ • β) := by
    rw [two_smul]
    calc
      γ + γ = (-γ + (2 * M.geometricForm β γ) • β) + γ := by
        conv_lhs => lhs; rw [hγeq']
      _ = (2 * M.geometricForm β γ) • β := by abel
      _ = (2 : ℝ) • (M.geometricForm β γ • β) := by rw [smul_smul, mul_comm]
  have hγeq : γ = M.geometricForm β γ • β := by
    have h' := congrArg (fun x : B →₀ ℝ => (2 : ℝ)⁻¹ • x) htwice
    simpa [smul_smul] using h'
  have hsq : M.geometricForm β γ * M.geometricForm β γ = 1 := by
    have hform := congrArg (fun v => M.geometricForm γ v) hγeq
    simp only [map_smul, smul_eq_mul, M.geometricForm_comm γ β, hγ] at hform
    nlinarith
  rcases mul_self_eq_one_iff.mp hsq with h1 | h1
  · exact Or.inl (by simpa [h1] using hγeq.symm)
  · have h' : -γ = β := by simpa [h1] using congrArg Neg.neg hγeq
    exact Or.inr h'.symm

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **positive geometric roots**: the positive vectors among the orbit of the simple roots in
the standard geometric representation. Every root is positive or negative, so every pair
`{β, -β}` of opposite roots contains exactly one positive root. -/
def posGeometricRoots : Set (B →₀ ℝ) :=
  {v | v ∈ cs.geometricRoots ∧ 0 < v}

/-- Membership in the positive geometric roots unpacks to being a root and positive. -/
@[simp]
theorem mem_posGeometricRoots {v : B →₀ ℝ} :
    v ∈ cs.posGeometricRoots ↔ v ∈ cs.geometricRoots ∧ 0 < v :=
  Iff.rfl

/-- A positive geometric root is a geometric root. -/
theorem root_of_mem_posGeometricRoots {v : B →₀ ℝ} (hv : v ∈ cs.posGeometricRoots) :
    v ∈ cs.geometricRoots :=
  (cs.mem_posGeometricRoots.mp hv).1

/-- A positive geometric root is strictly positive as a finitely supported function. -/
theorem pos_of_mem_posGeometricRoots {v : B →₀ ℝ} (hv : v ∈ cs.posGeometricRoots) :
    0 < v :=
  (cs.mem_posGeometricRoots.mp hv).2

/-- The `i`-th simple root is positive. -/
theorem single_mem_posGeometricRoots (i : B) :
    Finsupp.single i 1 ∈ cs.posGeometricRoots := by
  rw [cs.mem_posGeometricRoots]
  refine ⟨cs.single_mem_geometricRoots i,
    lt_of_le_of_ne (Finsupp.single_nonneg.mpr zero_le_one)
      (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))⟩

/-- The geometric image of a simple root is a positive geometric root exactly when `i` is not a
right descent of `w`. -/
theorem geometricRepresentation_single_mem_posGeometricRoots {w : W} {i : B}
    (h : ¬cs.IsRightDescent w i) :
    cs.geometricRepresentation w (Finsupp.single i 1) ∈ cs.posGeometricRoots := by
  rw [cs.mem_posGeometricRoots]
  exact ⟨cs.mem_geometricRoots.mpr ⟨w, i, rfl⟩,
    (cs.geometricRepresentation_single_pos_iff w i).mpr h⟩

/-- No two positive roots are opposites. -/
theorem ne_neg_of_mem_posGeometricRoots {β γ : B →₀ ℝ}
    (hβ : β ∈ cs.posGeometricRoots) (hγ : γ ∈ cs.posGeometricRoots) : β ≠ -γ := by
  intro h
  have hposγ : 0 < -β := by simpa [h] using cs.pos_of_mem_posGeometricRoots hγ
  have hsum : 0 < β + (-β) := add_pos (cs.pos_of_mem_posGeometricRoots hβ) hposγ
  rw [add_neg_cancel, lt_self_iff_false] at hsum
  exact hsum

/-- The canonical form transports by the geometric representation: `B(ρ(w) β, v) =
B(β, ρ(w⁻¹) v)`. -/
theorem geometricForm_conj (w : W) (β v : B →₀ ℝ) :
    M.geometricForm (cs.geometricRepresentation w β) v =
      M.geometricForm β (cs.geometricRepresentation w⁻¹ v) := by
  have h := cs.geometricForm_geometricRepresentation w β (cs.geometricRepresentation w⁻¹ v)
  simpa using h

/-- Conjugating a simple reflection by `w` acts on the geometric representation as reflection in
the geometric image `ρ(w) αᵢ` of the corresponding simple root. -/
theorem geometricRepresentation_conj_simple (w : W) (i : B) :
    cs.geometricRepresentation (w * cs.simple i * w⁻¹) =
      M.rootReflection (cs.geometricRepresentation w (Finsupp.single i 1)) := by
  apply LinearMap.ext
  intro v
  calc
    cs.geometricRepresentation (w * cs.simple i * w⁻¹) v =
        cs.geometricRepresentation w
          (M.geometricReflection i (cs.geometricRepresentation w⁻¹ v)) := by
      rw [map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
        cs.geometricRepresentation_simple]
    _ = cs.geometricRepresentation w
          (cs.geometricRepresentation w⁻¹ v -
            (2 * M.geometricForm (Finsupp.single i 1)
              (cs.geometricRepresentation w⁻¹ v)) • Finsupp.single i 1) := by
      rw [M.geometricReflection_apply]
    _ = v - (2 * M.geometricForm (cs.geometricRepresentation w (Finsupp.single i 1)) v) •
          cs.geometricRepresentation w (Finsupp.single i 1) := by
      rw [map_sub, map_smul, cs.geometricForm_conj]
      have hcomp : cs.geometricRepresentation w (cs.geometricRepresentation w⁻¹ v) = v := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel]
        simp
      rw [hcomp]
    _ = M.rootReflection (cs.geometricRepresentation w (Finsupp.single i 1)) v := by
      rw [M.rootReflection_apply]

/-- Two conjugate simple reflections with the same geometric root vector are equal. -/
theorem conj_simple_eq_of_geometricRepresentation_eq {w w' : W} {i i' : B}
    (h : cs.geometricRepresentation w (Finsupp.single i 1) =
      cs.geometricRepresentation w' (Finsupp.single i' 1)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple i' * w'⁻¹ := by
  apply cs.geometricRepresentation_injective
  rw [cs.geometricRepresentation_conj_simple, cs.geometricRepresentation_conj_simple, h]

/-- Two conjugate simple reflections with opposite geometric root vectors are equal. -/
theorem conj_simple_eq_of_geometricRepresentation_eq_neg {w w' : W} {i i' : B}
    (h : cs.geometricRepresentation w (Finsupp.single i 1) =
      -cs.geometricRepresentation w' (Finsupp.single i' 1)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple i' * w'⁻¹ := by
  apply cs.geometricRepresentation_injective
  rw [cs.geometricRepresentation_conj_simple, cs.geometricRepresentation_conj_simple, h,
    M.rootReflection_neg]

/-- The reflection of a geometric root `β = ρ(w) αᵢ`, selected via classical choice of a
representative. -/
noncomputable def reflectionOfRoot (β : B →₀ ℝ) (hβ : β ∈ cs.geometricRoots) : W :=
  let h := cs.mem_geometricRoots.mp hβ
  let w := Classical.choose h
  let i := Classical.choose (Classical.choose_spec h)
  w * cs.simple i * w⁻¹

/-- **Well-definedness of the reflection of a root.** Any two representations of the same vector
as `ρ(w) αᵢ` yield the same reflection of `W`. -/
theorem reflectionOfRoot_eq (w : W) (i : B) (β : B →₀ ℝ)
    (hβ : β ∈ cs.geometricRoots) (h : cs.geometricRepresentation w (Finsupp.single i 1) = β) :
    cs.reflectionOfRoot β hβ = w * cs.simple i * w⁻¹ := by
  unfold reflectionOfRoot
  apply cs.conj_simple_eq_of_geometricRepresentation_eq
  exact (Classical.choose_spec (Classical.choose_spec (cs.mem_geometricRoots.mp hβ))).trans h.symm

/-- The reflection of a root is a reflection of the Coxeter system. -/
theorem isReflection_reflectionOfRoot (β : B →₀ ℝ) (hβ : β ∈ cs.geometricRoots) :
    cs.IsReflection (cs.reflectionOfRoot β hβ) := by
  obtain ⟨w, i, hi⟩ := cs.mem_geometricRoots.mp hβ
  rw [cs.reflectionOfRoot_eq w i β hβ hi]
  exact ⟨w, i, rfl⟩

/-- The geometric action of the reflection of a root is the reflection in the hyperplane orthogonal
to that root. -/
theorem geometricRepresentation_reflectionOfRoot (β : B →₀ ℝ)
    (hβ : β ∈ cs.geometricRoots) :
    cs.geometricRepresentation (cs.reflectionOfRoot β hβ) = M.rootReflection β := by
  obtain ⟨w, i, hi⟩ := cs.mem_geometricRoots.mp hβ
  rw [cs.reflectionOfRoot_eq w i β hβ hi, cs.geometricRepresentation_conj_simple, hi]

/-- `posRepresentative` of a geometric root is a positive geometric root. -/
theorem posRepresentative_mem_posGeometricRoots {v : B →₀ ℝ} (hv : v ∈ cs.geometricRoots) :
    TauCeti.posRepresentative v ∈ cs.posGeometricRoots := by
  classical
  unfold TauCeti.posRepresentative
  split_ifs with hpos
  · exact cs.mem_posGeometricRoots.mpr ⟨hv, hpos⟩
  · refine cs.mem_posGeometricRoots.mpr ⟨?_, ?_⟩
    · exact cs.neg_mem_geometricRoots_iff.mpr hv
    · have hneg : v < 0 := by
        rcases cs.pos_or_neg_of_mem_geometricRoots hv with hp | hn
        · exact (hpos hp).elim
        · exact hn
      simpa using hneg

/-- The positive root attached to a conjugate `w sᵢ w⁻¹` of a simple reflection: the positive one
among `ρ(w) αᵢ` and its negative. -/
noncomputable def posRootOfConj (w : W) (i : B) : B →₀ ℝ :=
  TauCeti.posRepresentative (cs.geometricRepresentation w (Finsupp.single i 1))

/-- `posRootOfConj w i` is a positive geometric root. -/
theorem posRootOfConj_mem_posGeometricRoots (w : W) (i : B) :
    cs.posRootOfConj w i ∈ cs.posGeometricRoots := by
  exact cs.posRepresentative_mem_posGeometricRoots (cs.mem_geometricRoots.mpr ⟨w, i, rfl⟩)

/-- The geometric action of `w sᵢ w⁻¹` is reflection in `posRootOfConj w i`. -/
theorem geometricRepresentation_conj_simple_eq_rootReflection (w : W) (i : B) :
    cs.geometricRepresentation (w * cs.simple i * w⁻¹) =
      M.rootReflection (cs.posRootOfConj w i) := by
  simpa [posRootOfConj] using cs.geometricRepresentation_conj_simple w i

/-- `posRootOfConj` is independent of the chosen conjugate representation of a reflection. -/
theorem posRootOfConj_eq_of_conj_eq {w w' : W} {i i' : B}
    (h : w * cs.simple i * w⁻¹ = w' * cs.simple i' * w'⁻¹) :
    cs.posRootOfConj w i = cs.posRootOfConj w' i' := by
  have hform : M.rootReflection (cs.posRootOfConj w i) =
      M.rootReflection (cs.posRootOfConj w' i') := by
    rw [← cs.geometricRepresentation_conj_simple_eq_rootReflection,
      ← cs.geometricRepresentation_conj_simple_eq_rootReflection, h]
  have hβ := cs.posRootOfConj_mem_posGeometricRoots w i
  have hγ := cs.posRootOfConj_mem_posGeometricRoots w' i'
  rcases M.eq_or_eq_neg_of_rootReflection_eq_unit
      (cs.geometricForm_self_of_mem_geometricRoots (cs.root_of_mem_posGeometricRoots hγ))
      hform with heq | heq
  · exact heq
  · exact (cs.ne_neg_of_mem_posGeometricRoots hβ hγ heq).elim

/-- The positive root attached to a reflection `t`, selected via classical choice of a conjugate
representation `t = w sᵢ w⁻¹`. -/
noncomputable def positiveRootOfReflection (t : W) (ht : cs.IsReflection t) : B →₀ ℝ :=
  cs.posRootOfConj (Classical.choose ht) (Classical.choose (Classical.choose_spec ht))

/-- The positive root of a reflection is a positive geometric root. -/
theorem positiveRootOfReflection_mem_posGeometricRoots (t : W) (ht : cs.IsReflection t) :
    cs.positiveRootOfReflection t ht ∈ cs.posGeometricRoots := by
  exact cs.posRootOfConj_mem_posGeometricRoots _ _

/-- The positive root of a reflection is independent of the chosen conjugate representation. -/
theorem positiveRootOfReflection_of_eq (t : W) (ht : cs.IsReflection t) {w : W} {i : B}
    (h : t = w * cs.simple i * w⁻¹) :
    cs.positiveRootOfReflection t ht = cs.posRootOfConj w i := by
  unfold positiveRootOfReflection
  apply cs.posRootOfConj_eq_of_conj_eq
  exact (Classical.choose_spec (Classical.choose_spec ht)).symm.trans h

/-- The geometric action of a reflection is reflection in its positive root. -/
theorem geometricRepresentation_eq_rootReflection_positiveRootOfReflection (t : W)
    (ht : cs.IsReflection t) :
    cs.geometricRepresentation t =
      M.rootReflection (cs.positiveRootOfReflection t ht) := by
  unfold positiveRootOfReflection
  conv_lhs => rw [Classical.choose_spec (Classical.choose_spec ht)]
  rw [cs.geometricRepresentation_conj_simple_eq_rootReflection]

/-- The reflection of the positive root of a reflection is the original reflection. -/
theorem reflectionOf_positiveRootOfReflection (t : W) (ht : cs.IsReflection t) :
    cs.reflectionOfRoot (cs.positiveRootOfReflection t ht)
      (cs.root_of_mem_posGeometricRoots (cs.positiveRootOfReflection_mem_posGeometricRoots t ht)) =
      t := by
  apply cs.geometricRepresentation_injective
  calc
    cs.geometricRepresentation (cs.reflectionOfRoot (cs.positiveRootOfReflection t ht)
        (cs.root_of_mem_posGeometricRoots
          (cs.positiveRootOfReflection_mem_posGeometricRoots t ht))) =
        M.rootReflection (cs.positiveRootOfReflection t ht) :=
      cs.geometricRepresentation_reflectionOfRoot _ _
    _ = cs.geometricRepresentation t :=
      (cs.geometricRepresentation_eq_rootReflection_positiveRootOfReflection t ht).symm

/-- The positive root of the reflection of a positive geometric root is that root. -/
theorem positiveRootOf_reflectionOfRoot (β : B →₀ ℝ)
    (hβ : β ∈ cs.posGeometricRoots) :
    cs.positiveRootOfReflection (cs.reflectionOfRoot β
        (cs.root_of_mem_posGeometricRoots hβ))
      (cs.isReflection_reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ)) = β := by
  obtain ⟨w, i, hi⟩ := cs.mem_geometricRoots.mp (cs.root_of_mem_posGeometricRoots hβ)
  have hconj := cs.reflectionOfRoot_eq w i β (cs.root_of_mem_posGeometricRoots hβ) hi
  rw [cs.positiveRootOfReflection_of_eq _ _ hconj]
  unfold posRootOfConj
  rw [hi]
  exact TauCeti.posRepresentative_of_pos (cs.pos_of_mem_posGeometricRoots hβ)

/-- **The positive-root/reflection bijection.** Positive geometric roots are in bijection with the
reflections of the Coxeter system, by `β ↦ w sᵢ w⁻¹` for any `β = ρ(w) αᵢ`, with inverse
`t ↦ ±ρ(w) αᵢ` for any `t = w sᵢ w⁻¹`, choosing the positive sign. -/
noncomputable def posRootReflectionEquiv :
    {β : B →₀ ℝ // β ∈ cs.posGeometricRoots} ≃ {t : W // cs.IsReflection t} where
  toFun β := ⟨cs.reflectionOfRoot β.val (cs.root_of_mem_posGeometricRoots β.property),
    cs.isReflection_reflectionOfRoot β.val (cs.root_of_mem_posGeometricRoots β.property)⟩
  invFun t := ⟨cs.positiveRootOfReflection t.val t.property,
    cs.positiveRootOfReflection_mem_posGeometricRoots t.val t.property⟩
  left_inv β := Subtype.ext (cs.positiveRootOf_reflectionOfRoot β.val β.property)
  right_inv t := Subtype.ext (cs.reflectionOf_positiveRootOfReflection t.val t.property)

/-- Conjugating a reflection transports the geometric action by the geometric representation. -/
theorem geometricRepresentation_conj_reflection (w t : W) (ht : cs.IsReflection t) :
    cs.geometricRepresentation (w * t * w⁻¹) =
      M.rootReflection (cs.geometricRepresentation w (cs.positiveRootOfReflection t ht)) := by
  apply LinearMap.ext
  intro v
  calc
    cs.geometricRepresentation (w * t * w⁻¹) v =
        cs.geometricRepresentation w
          (M.rootReflection (cs.positiveRootOfReflection t ht)
            (cs.geometricRepresentation w⁻¹ v)) := by
      rw [map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
        cs.geometricRepresentation_eq_rootReflection_positiveRootOfReflection t ht]
    _ = v - (2 * M.geometricForm
          (cs.geometricRepresentation w (cs.positiveRootOfReflection t ht)) v) •
          cs.geometricRepresentation w (cs.positiveRootOfReflection t ht) := by
      rw [M.rootReflection_apply, map_sub, map_smul, cs.geometricForm_conj]
      have hcomp : cs.geometricRepresentation w (cs.geometricRepresentation w⁻¹ v) = v := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel]
        simp
      rw [hcomp]
    _ = M.rootReflection
          (cs.geometricRepresentation w (cs.positiveRootOfReflection t ht)) v := by
      rw [M.rootReflection_apply]

/-- The positive root of a conjugate `w t w⁻¹` is the positive representative of `±ρ(w) β`,
where `β` is the positive root of `t`. -/
theorem positiveRootOf_conj_eq (w : W) (t : W) (ht : cs.IsReflection t) :
    cs.positiveRootOfReflection (w * t * w⁻¹) (ht.conj w) =
      TauCeti.posRepresentative
        (cs.geometricRepresentation w (cs.positiveRootOfReflection t ht)) := by
  classical
  have hposroot := cs.positiveRootOfReflection_mem_posGeometricRoots t ht
  obtain ⟨u, i, hi⟩ := cs.mem_geometricRoots.mp (cs.root_of_mem_posGeometricRoots hposroot)
  let w₀ := Classical.choose ht
  let i₀ := Classical.choose (Classical.choose_spec ht)
  have h₀ : t = w₀ * cs.simple i₀ * w₀⁻¹ := Classical.choose_spec (Classical.choose_spec ht)
  have hroot : cs.geometricRepresentation u (Finsupp.single i 1) =
      cs.posRootOfConj w₀ i₀ := by
    change cs.geometricRepresentation u (Finsupp.single i 1) = cs.positiveRootOfReflection t ht
    exact hi
  have hconj : w₀ * cs.simple i₀ * w₀⁻¹ = u * cs.simple i * u⁻¹ := by
    apply cs.geometricRepresentation_injective
    have hform : M.rootReflection (cs.geometricRepresentation w₀ (Finsupp.single i₀ 1)) =
        M.rootReflection (cs.posRootOfConj w₀ i₀) :=
      (cs.geometricRepresentation_conj_simple w₀ i₀).symm.trans
        (cs.geometricRepresentation_conj_simple_eq_rootReflection w₀ i₀)
    rw [cs.geometricRepresentation_conj_simple, cs.geometricRepresentation_conj_simple,
      hform, hroot]
  have hrep : w * t * w⁻¹ = (w * u) * cs.simple i * (w * u)⁻¹ := by
    rw [h₀, hconj]
    group
  rw [cs.positiveRootOfReflection_of_eq (w * t * w⁻¹) (ht.conj w) hrep]
  unfold posRootOfConj
  rw [map_mul, mul_apply_eq_comp, hi]

/-- The positive geometric root associated by conjugation to a positive root `β` and `w : W`. -/
noncomputable def posRootOfConjAction (w : W) (β : B →₀ ℝ)
    (hβ : β ∈ cs.posGeometricRoots) : B →₀ ℝ :=
  cs.positiveRootOfReflection (w * cs.reflectionOfRoot β
      (cs.root_of_mem_posGeometricRoots hβ) * w⁻¹)
    ((cs.isReflection_reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ)).conj w)

/-- `posRootOfConjAction w β` is a positive geometric root. -/
theorem posRootOfConjAction_mem_posGeometricRoots (w : W) (β : B →₀ ℝ)
    (hβ : β ∈ cs.posGeometricRoots) :
    cs.posRootOfConjAction w β hβ ∈ cs.posGeometricRoots :=
  cs.positiveRootOfReflection_mem_posGeometricRoots _ _

/-- The positive root of a conjugate of `reflectionOfRoot β` is the positive representative of
`±ρ(w) β`. -/
theorem posRootOfConjAction_eq (w : W) (β : B →₀ ℝ) (hβ : β ∈ cs.posGeometricRoots) :
    cs.posRootOfConjAction w β hβ = TauCeti.posRepresentative (cs.geometricRepresentation w β) := by
  unfold posRootOfConjAction
  rw [cs.positiveRootOf_conj_eq w
      (cs.reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ))
      (cs.isReflection_reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ)),
    (cs.positiveRootOf_reflectionOfRoot β hβ)]

/-- Conjugation by `w` commutes with the root/reflection bijection: the reflection of the
transported positive root is the conjugate of the reflection of `β`. -/
theorem conj_reflectionOfRoot (w : W) (β : B →₀ ℝ)
    (hβ : β ∈ cs.posGeometricRoots) :
    cs.reflectionOfRoot (cs.posRootOfConjAction w β hβ)
        (cs.root_of_mem_posGeometricRoots
          (cs.posRootOfConjAction_mem_posGeometricRoots w β hβ)) =
      w * cs.reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ) * w⁻¹ :=
  cs.reflectionOf_positiveRootOfReflection _ _

/-- The geometric root `ρ((π(ω.drop (j + 1)))⁻¹) α_{ω[j]}` of the `j`-th entry of the right
inversion sequence of a reduced word `ω` is positive: `π(ω.drop j) = s_{ω[j]} π(ω.drop (j + 1))`
is reduced, so `ω[j]` is not a right descent of `π(ω.drop (j + 1))⁻¹`. -/
private theorem posRightInvSeqRoot_mem_posGeometricRoots {ω : List B} (hω : cs.IsReduced ω)
    {j : ℕ} (hj : j < ω.length) :
    cs.geometricRepresentation (cs.wordProd (ω.drop (j + 1)))⁻¹
        (Finsupp.single ω[j] 1) ∈ cs.posGeometricRoots := by
  let u := cs.wordProd (ω.drop (j + 1))
  let k := ω[j]
  have hdropj : cs.IsReduced (ω.drop j) := hω.drop j
  have hdropj1 : cs.IsReduced (ω.drop (j + 1)) := hω.drop (j + 1)
  have hcons : ω.drop j = k :: ω.drop (j + 1) := by rw [List.drop_eq_getElem_cons hj]
  have hlen_su : cs.length (cs.simple k * u) = (ω.drop j).length := by
    rw [show cs.simple k * u = cs.wordProd (k :: ω.drop (j + 1)) by
      simp [u, cs.wordProd_cons]]
    rw [← hcons]
    exact hdropj
  apply cs.geometricRepresentation_single_mem_posGeometricRoots
  rw [cs.not_isRightDescent_iff]
  have h1 : cs.length u⁻¹ = (ω.drop (j + 1)).length := by rw [cs.length_inv, hdropj1]
  have h2 : cs.length (u⁻¹ * cs.simple k) = (ω.drop j).length := by
    rw [← inv_simple, ← mul_inv_rev, cs.length_inv, hlen_su]
  rw [h1, h2]
  simp only [List.length_drop]
  omega

/-- The geometric representation sends the root of an entry of the right inversion sequence of a
reduced word to a negative root. -/
private theorem geometricRepresentation_neg_of_rightInvSeqEntry {ω : List B}
    (hω : cs.IsReduced ω) {j : ℕ} (hj : j < ω.length) :
    cs.geometricRepresentation (cs.wordProd ω)
      (cs.geometricRepresentation (cs.wordProd (ω.drop (j + 1)))⁻¹
        (Finsupp.single ω[j] 1)) < 0 := by
  let u := cs.wordProd (ω.drop (j + 1))
  let k := ω[j]
  have htake : ω.take (j + 1) = ω.take j ++ [k] := by simp [k]
  have hdesc : cs.IsRightDescent (cs.wordProd (ω.take (j + 1))) k := by
    change cs.length (cs.wordProd (ω.take (j + 1)) * cs.simple k) <
      cs.length (cs.wordProd (ω.take (j + 1)))
    have hredj := hω.take j
    have hredj1 := hω.take (j + 1)
    calc
      cs.length (cs.wordProd (ω.take (j + 1)) * cs.simple k)
          = cs.length (cs.wordProd (ω.take j)) := by
        rw [htake, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
          cs.simple_mul_simple_self, mul_one]
      _ = (ω.take j).length := hredj
      _ < (ω.take (j + 1)).length := by simp only [List.length_take]; omega
      _ = cs.length (cs.wordProd (ω.take (j + 1))) := hredj1.symm
  have hneg := (cs.geometricRepresentation_single_neg_iff
    (cs.wordProd (ω.take (j + 1))) k).mpr hdesc
  have hsplit : cs.wordProd ω = cs.wordProd (ω.take (j + 1)) * u := by
    conv_lhs => rw [← List.take_append_drop (j + 1) ω]
    rw [cs.wordProd_append]
  rw [hsplit, map_mul, mul_apply_eq_comp]
  simpa [u, k] using hneg

/-- If the reflection of a positive root `β` is a right inversion of `w`, then `ρ(w) β` is
negative. This is the strong exchange condition read through the geometric sign criterion. -/
private theorem geometricRepresentation_neg_of_isRightInversion {w : W} {β : B →₀ ℝ}
    (hβ : β ∈ cs.posGeometricRoots)
    (hinv : cs.IsRightInversion w
      (cs.reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ))) :
    cs.geometricRepresentation w β < 0 := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  let t := cs.reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ)
  have htmem : t ∈ cs.rightInvSeq ω := cs.mem_rightInvSeq_of_isRightInversion ω hinv
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp htmem
  rw [cs.length_rightInvSeq] at hj
  let u := cs.wordProd (ω.drop (j + 1))
  let k := ω[j]
  have hris : (cs.rightInvSeq ω)[j]'(by rw [cs.length_rightInvSeq]; exact hj) =
      u⁻¹ * cs.simple k * u := by
    simpa [u, k, hj] using cs.getElem_rightInvSeq ω j hj
  have hrep : t = u⁻¹ * cs.simple k * u := (hris.symm.trans hjt).symm
  let βj := cs.geometricRepresentation u⁻¹ (Finsupp.single k 1)
  have hβj : βj ∈ cs.posGeometricRoots := by
    simpa [βj, u, k] using cs.posRightInvSeqRoot_mem_posGeometricRoots hω hj
  have hβeq : β = βj := by
    have hform : M.rootReflection β = M.rootReflection βj := by
      calc
        M.rootReflection β = cs.geometricRepresentation t :=
          (cs.geometricRepresentation_reflectionOfRoot β
            (cs.root_of_mem_posGeometricRoots hβ)).symm
        _ = cs.geometricRepresentation (u⁻¹ * cs.simple k * u) := by rw [hrep]
        _ = M.rootReflection βj := by
          simpa only [βj, inv_inv] using cs.geometricRepresentation_conj_simple u⁻¹ k
    rcases M.eq_or_eq_neg_of_rootReflection_eq_unit
        (cs.geometricForm_self_of_mem_geometricRoots (cs.root_of_mem_posGeometricRoots hβj))
        hform with heq | heq
    · exact heq
    · exact (cs.ne_neg_of_mem_posGeometricRoots hβ hβj heq).elim
  rw [hβeq]
  simpa [βj, u, k] using cs.geometricRepresentation_neg_of_rightInvSeqEntry hω hj

/-- For a positive root `β` and its reflection `t`, the Bruhat step `w ↦ w * t` lowers the
length exactly when the rotated root `ρ(w) β` is negative. -/
theorem length_mul_reflectionOfRoot_lt_iff {w : W} {β : B →₀ ℝ}
    (hβ : β ∈ cs.posGeometricRoots) :
    cs.length (w * cs.reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ)) <
        cs.length w ↔
      cs.geometricRepresentation w β < 0 := by
  let t := cs.reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ)
  have ht : cs.IsReflection t := cs.isReflection_reflectionOfRoot β
    (cs.root_of_mem_posGeometricRoots hβ)
  constructor
  · intro hlt
    exact cs.geometricRepresentation_neg_of_isRightInversion hβ ⟨ht, hlt⟩
  · intro hneg
    by_contra hnlt
    have hgt : cs.length (w * t) > cs.length w := lt_of_le_of_ne' (le_of_not_gt hnlt)
      (ht.length_mul_left_ne w)
    have hinv' : cs.IsRightInversion (w * t) t := by
      refine ⟨ht, ?_⟩
      rwa [mul_assoc, ht.mul_self, mul_one]
    have hneg' := cs.geometricRepresentation_neg_of_isRightInversion hβ hinv'
    have hnorm := cs.geometricForm_self_of_mem_geometricRoots
      (cs.root_of_mem_posGeometricRoots hβ)
    have hmap : cs.geometricRepresentation (w * t) β =
        -cs.geometricRepresentation w β := by
      rw [map_mul, mul_apply_eq_comp,
        cs.geometricRepresentation_reflectionOfRoot β
          (cs.root_of_mem_posGeometricRoots hβ),
        M.rootReflection_apply_self hnorm, map_neg]
    rw [hmap, neg_lt_zero] at hneg'
    exact hneg.not_gt hneg'

/-- A step of the directed Bruhat graph is exactly right multiplication by the reflection of a
positive root which is positive at the source, in the geometric representation. -/
theorem bruhatStep_iff_exists_posGeometricRoots (w v : W) :
    cs.BruhatStep w v ↔
      ∃ β : {β : B →₀ ℝ // β ∈ cs.posGeometricRoots},
        v = w * cs.reflectionOfRoot β.val
          (cs.root_of_mem_posGeometricRoots β.property) ∧
          0 < cs.geometricRepresentation w β.val := by
  rw [cs.bruhatStep_iff]
  constructor
  · rintro ⟨t, ht, hv, hlen⟩
    let t' := w⁻¹ * t * w
    have ht' : cs.IsReflection t' := by simpa using ht.conj w⁻¹
    have hwt : w * t' = v := by
      calc
        w * t' = w * (w⁻¹ * t * w) := rfl
        _ = t * w := by group
        _ = v := hv.symm
    let β := cs.positiveRootOfReflection t' ht'
    have hβ : β ∈ cs.posGeometricRoots := cs.positiveRootOfReflection_mem_posGeometricRoots t' ht'
    have hrefl : cs.reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ) = t' :=
      cs.reflectionOf_positiveRootOfReflection t' ht'
    refine ⟨⟨β, hβ⟩, ?_, ?_⟩
    · rw [hrefl, hwt]
    · have hnot : ¬cs.geometricRepresentation w β < 0 := by
        intro hneg
        have hlt := (cs.length_mul_reflectionOfRoot_lt_iff hβ).mpr hneg
        rw [hrefl, hwt] at hlt
        omega
      rcases cs.pos_or_neg_of_mem_geometricRoots
          ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w).2
            (cs.root_of_mem_posGeometricRoots hβ)) with hpos | hneg
      · exact hpos
      · exact (hnot hneg).elim
  · rintro ⟨⟨β, hβ⟩, hv, hpos⟩
    let t := cs.reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ)
    have ht : cs.IsReflection t :=
      cs.isReflection_reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ)
    refine ⟨w * t * w⁻¹, ht.conj w, ?_, ?_⟩
    · calc
        v = w * cs.reflectionOfRoot β (cs.root_of_mem_posGeometricRoots hβ) := hv
        _ = (w * t * w⁻¹) * w := by dsimp [t]; group
    · rw [hv]
      change cs.length w < cs.length (w * t)
      have hnlt : ¬cs.length (w * t) < cs.length w := fun hlt =>
        hpos.not_gt ((cs.length_mul_reflectionOfRoot_lt_iff hβ).mp hlt)
      have hne := ht.length_mul_left_ne w
      omega

end CoxeterSystem
