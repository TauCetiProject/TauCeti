/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.WeakPreStability.Heart
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.StabilityFunction

/-!
# Pre-stability conditions and hearts

Let `C` be an essentially small triangulated category and `v : K₀(C) →+ Λ` a class map.
Pre-stability conditions with respect to `v` correspond to pairs of a bounded t-structure `t` on
`C`, with heart `A`, and an additive map `Z : Λ →+ ℂ` whose composite with `K₀(A) → K₀(C)` and `v`
is a stability function on `A` with the Harder–Narasimhan property (Bridgeland, Proposition 5.3):
`TauCeti.PreStabilityCondition.equivHeartPair`. The pair records `Z` on `Λ`, and not only the
stability function on `A`, which need not determine `Z` outside the image of `v`.

A pre-stability condition `σ = (P, Z)` is sent to the t-structure of its slicing at `0`, with heart
`P((0, 1])`, and to `Z`. The semistable objects of the heart of phase `φ` are the nonzero objects of
`P(φ)`. In the other direction, a pair `(t, Z)` is sent to `Z` and to the slicing whose slices of
phases in `(0, 1]` are made of the zero objects and of the semistable objects of `A` of the given
phase.

This is the case without nonzero objects of charge zero of the correspondence for weak pre-stability
conditions (`TauCeti.WeakPreStabilityCondition.equivWeakHeartPair`), from which it is deduced.

## Main definitions

* `TauCeti.PreStabilityCondition.heartStabilityFunction`: the stability function of a pre-stability
  condition on its heart `P((0, 1])`.
* `TauCeti.HeartPair v`: the pairs of a bounded t-structure and an additive map `Λ →+ ℂ` giving a
  stability function with the Harder–Narasimhan property on the heart.
* `TauCeti.PreStabilityCondition.toHeartPair`, `TauCeti.HeartPair.toPreStabilityCondition`: the two
  constructions.
* `TauCeti.PreStabilityCondition.equivHeartPair`: the equivalence they form.

## Main results

* `TauCeti.PreStabilityCondition.isSemistable_and_phase_eq_iff`: the semistable objects of the heart
  of phase `φ` are the nonzero objects of `P(φ)`.
* `TauCeti.PreStabilityCondition.hasHNProperty_heartStabilityFunction`: the stability function on
  the heart has the Harder–Narasimhan property.
* `TauCeti.PreStabilityCondition.eq_of_heart_eq_of_Z_eq`: a pre-stability condition is determined by
  its heart and its central charge.
* `TauCeti.HeartPair.toPreStabilityCondition_slicing_P`,
  `TauCeti.HeartPair.tStructure_toPreStabilityCondition_slicing`: the slices and the t-structure of
  the pre-stability condition of a pair.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Proposition 5.3.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  [IsTriangulated C]

namespace TauCeti

variable {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ}

namespace PreStabilityCondition

variable (σ : PreStabilityCondition v) {E : C}

/-! ### The stability function on the heart -/

/-- An object of the heart `P((0, 1])` with central charge zero is zero. -/
theorem isZero_of_heart_of_Z_eq_zero (hE : (σ.slicing.tStructure 0).heart E)
    (hZ : σ.Z (v (TriangulatedK0.of E)) = 0) : IsZero E :=
  σ.isZero_of_zeroCharge <| σ.toWeakPreStabilityCondition.zeroCharge_iff_heart_and_Z_eq_zero.2
    ⟨by simpa only [toWeakPreStabilityCondition_slicing] using hE,
      by simpa only [toWeakPreStabilityCondition_Z] using hZ⟩

/-- The central charge of a nonzero object of the heart `P((0, 1])` has positive argument. -/
theorem arg_Z_pos_of_heart (hE : (σ.slicing.tStructure 0).heart E) (hE' : ¬ IsZero E) :
    0 < (σ.Z (v (TriangulatedK0.of E))).arg := by
  have h := σ.toWeakPreStabilityCondition.arg_Z_pos_of_heart (E := E)
  rw [toWeakPreStabilityCondition_slicing, toWeakPreStabilityCondition_Z] at h
  exact h hE (mt (σ.isZero_of_heart_of_Z_eq_zero hE) hE')

/-- The stability function of a pre-stability condition on its heart `P((0, 1])`, with central
charge `[X] ↦ Z(v[X])` (Bridgeland, Proposition 5.3). -/
noncomputable def heartStabilityFunction :
    StabilityFunction.{w} (σ.slicing.tStructure 0).heart.FullSubcategory :=
  (σ.slicing.tStructure 0).stabilityFunction (σ.Z.comp v) fun _ ↦ σ.arg_Z_pos_of_heart

/-- `σ.heartStabilityFunction` is the stability function given by `Z ∘ v` on the heart of the
t-structure of the slicing at `0`. -/
lemma heartStabilityFunction_def :
    σ.heartStabilityFunction = (σ.slicing.tStructure 0).stabilityFunction (σ.Z.comp v)
      fun _ ↦ σ.arg_Z_pos_of_heart :=
  (rfl)

/-- The central charge of the stability function on the heart is the composite of the map
`K₀(A) →+ K₀(C)` for the heart `A`, of `v` and of `Z`. -/
@[simp]
lemma heartStabilityFunction_centralCharge :
    σ.heartStabilityFunction.centralCharge =
      (σ.Z.comp v).comp (σ.slicing.tStructure 0).heartToTriangulatedK0 := by
  rw [heartStabilityFunction_def, TStructure.stabilityFunction_centralCharge]

/-- The central charge of an object `X` of the heart is `Z(v[X])`. -/
lemma heartStabilityFunction_centralCharge_of
    (X : (σ.slicing.tStructure 0).heart.FullSubcategory) :
    σ.heartStabilityFunction.centralCharge (AbelianK0.of X) =
      σ.Z (v (TriangulatedK0.of X.obj)) := by
  rw [heartStabilityFunction_def, TStructure.stabilityFunction_centralCharge_of,
    AddMonoidHom.comp_apply]

/-- The stability function on the heart, as a weak stability function, has the Harder–Narasimhan
property, and its semistable objects of phase `φ` are the nonzero objects of `P(φ)`. This is the
statement for `σ` as a weak pre-stability condition. -/
private lemma toWeakStabilityFunction_heartStabilityFunction_spec :
    σ.heartStabilityFunction.toWeakStabilityFunction.HasHNProperty ∧
      ∀ (X : (σ.slicing.tStructure 0).heart.FullSubcategory) (φ : ℝ),
        σ.heartStabilityFunction.toWeakStabilityFunction.IsSemistable X ∧
            σ.heartStabilityFunction.toWeakStabilityFunction.phase X = φ ↔
          ¬ IsZero X.obj ∧ σ.slicing.P φ X.obj := by
  -- The slicings of `σ` and of the weak pre-stability condition are only propositionally equal.
  have h (τ : WeakPreStabilityCondition v) (s : Slicing C) (hs : τ.slicing = s) (W : _ →+ ℂ)
      (hW : τ.Z.comp v = W) (hW' : ∀ X, (s.tStructure 0).heart X → W (TriangulatedK0.of X) ≠ 0 →
        0 < (W (TriangulatedK0.of X)).arg) :
      ((s.tStructure 0).weakStabilityFunction W hW').HasHNProperty ∧
        ∀ (X : (s.tStructure 0).heart.FullSubcategory) (φ : ℝ),
          ((s.tStructure 0).weakStabilityFunction W hW').IsSemistable X ∧
              ((s.tStructure 0).weakStabilityFunction W hW').phase X = φ ↔
            ¬ IsZero X.obj ∧ s.P φ X.obj := by
    subst hs hW
    rw [← τ.heartWeakStabilityFunction_def]
    exact ⟨τ.hasHNProperty_heartWeakStabilityFunction, fun X φ ↦ τ.isSemistable_and_phase_eq_iff⟩
  rw [heartStabilityFunction_def, TStructure.toWeakStabilityFunction_stabilityFunction]
  exact h _ _ σ.toWeakPreStabilityCondition_slicing _
    (by rw [toWeakPreStabilityCondition_Z]) _

/-- The stability function of a pre-stability condition on its heart has the Harder–Narasimhan
property (Bridgeland, Proposition 5.3). -/
theorem hasHNProperty_heartStabilityFunction : σ.heartStabilityFunction.HasHNProperty :=
  σ.heartStabilityFunction.hasHNProperty_toWeakStabilityFunction_iff.1
    σ.toWeakStabilityFunction_heartStabilityFunction_spec.1

/-- **Semistable objects of the heart** (Bridgeland, Proposition 5.3): the semistable objects of the
heart of phase `φ` are the nonzero objects of the heart that lie in the slice `P(φ)`. For
`φ ∉ (0, 1]` there are none. -/
theorem isSemistable_and_phase_eq_iff {X : (σ.slicing.tStructure 0).heart.FullSubcategory}
    {φ : ℝ} :
    σ.heartStabilityFunction.IsSemistable X ∧ σ.heartStabilityFunction.phase X = φ ↔
      ¬ IsZero X.obj ∧ σ.slicing.P φ X.obj := by
  rw [← σ.toWeakStabilityFunction_heartStabilityFunction_spec.2 X φ,
    StabilityFunction.isSemistable_toWeakStabilityFunction_iff]
  exact and_congr_right fun h ↦ by
    rw [StabilityFunction.phase_toWeakStabilityFunction _ h.not_isZero]

/-- **The heart and the central charge determine a pre-stability condition** (Bridgeland,
Proposition 5.3). The heart alone need not: the central charges `-dim` and `i · dim` on complexes of
vector spaces give the same heart and different slicings
(`TauCeti.Examples.PreStabilityCondition.slicing_neg_one_ne_slicing_I`). -/
theorem eq_of_heart_eq_of_Z_eq {σ τ : PreStabilityCondition v}
    (h : (σ.slicing.tStructure 0).heart = (τ.slicing.tStructure 0).heart) (hZ : σ.Z = τ.Z) :
    σ = τ :=
  (equivWeakPreStabilityCondition v).injective <| Subtype.ext <|
    WeakPreStabilityCondition.eq_of_heart_eq_of_Z_eq (by simpa using h) (by simpa using hZ)

end PreStabilityCondition

/-! ### Pairs of a bounded t-structure and a central charge -/

variable (v) in
/-- A bounded t-structure `t` on `C` with an additive map `Z : Λ →+ ℂ` whose composite with the
class map `v` is a stability function on the heart of `t` with the Harder–Narasimhan property
(Bridgeland, Proposition 5.3). -/
@[ext]
structure HeartPair where
  /-- The t-structure. -/
  t : TStructure C
  /-- The t-structure is bounded. -/
  bounded (X : C) : t.bounded X
  /-- The central charge. -/
  Z : Λ →+ ℂ
  /-- The central charge of every nonzero object of the heart has positive argument. -/
  arg_pos (X : C) : t.heart X → ¬ IsZero X → 0 < (Z (v (TriangulatedK0.of X))).arg
  /-- The stability function on the heart has the Harder–Narasimhan property. -/
  hasHNProperty : (t.stabilityFunction (Z.comp v) arg_pos).HasHNProperty

namespace HeartPair

variable (p : HeartPair v)

/-- The stability function on the heart of the t-structure of a pair. -/
noncomputable abbrev stabilityFunction : StabilityFunction.{w} p.t.heart.FullSubcategory :=
  p.t.stabilityFunction (p.Z.comp v) p.arg_pos

/-- A pair of a bounded t-structure and a central charge giving a stability function on the heart,
as a pair giving a weak stability function. -/
def toWeakHeartPair : WeakHeartPair v where
  t := p.t
  bounded := p.bounded
  Z := p.Z
  arg_pos X hX h := p.arg_pos X hX fun h₀ ↦
    h (by rw [TriangulatedK0.of_eq_zero_of_isZero h₀, map_zero, map_zero])
  hasHNProperty := by
    have h := p.stabilityFunction.hasHNProperty_toWeakStabilityFunction_iff.2 p.hasHNProperty
    rwa [TStructure.toWeakStabilityFunction_stabilityFunction] at h

/-- The t-structure of `p.toWeakHeartPair` is that of `p`. -/
@[simp]
lemma toWeakHeartPair_t : p.toWeakHeartPair.t = p.t :=
  (rfl)

/-- The central charge of `p.toWeakHeartPair` is that of `p`. -/
@[simp]
lemma toWeakHeartPair_Z : p.toWeakHeartPair.Z = p.Z :=
  (rfl)

/-- The weak pre-stability condition of `p.toWeakHeartPair` has no nonzero object of central charge
zero. -/
lemma isZero_of_zeroCharge_toWeakHeartPair (E : C)
    (hE : p.toWeakHeartPair.toWeakPreStabilityCondition.zeroCharge E) : IsZero E := by
  have hE' : p.t.heart E ∧ p.Z (v (TriangulatedK0.of E)) = 0 := by
    simpa using
      p.toWeakHeartPair.toWeakPreStabilityCondition.zeroCharge_iff_heart_and_Z_eq_zero.1 hE
  exact by_contra fun h ↦ (p.arg_pos E hE'.1 h).ne' (by rw [hE'.2, Complex.arg_zero])

/-- The pre-stability condition of a pair (Bridgeland, Proposition 5.3): the slicing of the bounded
heart for the semistable objects of its stability function, with the same central charge. -/
noncomputable def toPreStabilityCondition : PreStabilityCondition v :=
  p.toWeakHeartPair.toWeakPreStabilityCondition.toPreStabilityCondition
    p.isZero_of_zeroCharge_toWeakHeartPair

/-- The pre-stability condition of a pair `p` is the weak pre-stability condition of
`p.toWeakHeartPair`, in which no nonzero object has central charge zero. -/
lemma toPreStabilityCondition_def : p.toPreStabilityCondition =
    p.toWeakHeartPair.toWeakPreStabilityCondition.toPreStabilityCondition
      p.isZero_of_zeroCharge_toWeakHeartPair :=
  (rfl)

/-- The central charge of the pre-stability condition of a pair is that of the pair. -/
@[simp]
lemma toPreStabilityCondition_Z : p.toPreStabilityCondition.Z = p.Z := by
  rw [toPreStabilityCondition_def, WeakPreStabilityCondition.toPreStabilityCondition_Z,
    WeakHeartPair.toWeakPreStabilityCondition_Z, toWeakHeartPair_Z]

private lemma toPreStabilityCondition_slicing :
    p.toPreStabilityCondition.slicing = p.toWeakHeartPair.slicing := by
  rw [toPreStabilityCondition_def, WeakPreStabilityCondition.toPreStabilityCondition_slicing,
    WeakHeartPair.toWeakPreStabilityCondition_slicing]

/-- The slices of the pre-stability condition of a pair are the slices given by the semistable
objects of the heart and their phases. -/
@[simp]
lemma toPreStabilityCondition_slicing_P : p.toPreStabilityCondition.slicing.P =
    p.t.semistableSlice p.stabilityFunction.IsSemistable p.stabilityFunction.phase := by
  rw [toPreStabilityCondition_slicing, WeakHeartPair.slicing_P]
  have h : p.toWeakHeartPair.weakStabilityFunction =
      p.stabilityFunction.toWeakStabilityFunction :=
    (p.t.toWeakStabilityFunction_stabilityFunction _ _).symm
  rw [h]
  exact p.t.semistableSlice_congr
    (fun _ ↦ p.stabilityFunction.isSemistable_toWeakStabilityFunction_iff)
    fun _ hX ↦ p.stabilityFunction.phase_toWeakStabilityFunction hX.not_isZero

/-- The t-structure at `0` of the pre-stability condition of a pair is the t-structure of the
pair. -/
@[simp]
lemma tStructure_toPreStabilityCondition_slicing :
    p.toPreStabilityCondition.slicing.tStructure 0 = p.t := by
  rw [toPreStabilityCondition_slicing, WeakHeartPair.tStructure_slicing, toWeakHeartPair_t]

end HeartPair

namespace PreStabilityCondition

variable (σ : PreStabilityCondition v)

/-- The pair of a pre-stability condition (Bridgeland, Proposition 5.3): the t-structure of its
slicing at `0`, whose heart is `P((0, 1])`, with the same central charge. -/
noncomputable def toHeartPair : HeartPair v where
  t := σ.slicing.tStructure 0
  bounded := σ.slicing.bounded_tStructure 0
  Z := σ.Z
  arg_pos _ := σ.arg_Z_pos_of_heart
  hasHNProperty := by
    rw [← heartStabilityFunction_def]
    exact σ.hasHNProperty_heartStabilityFunction

/-- The t-structure of the pair of a pre-stability condition is that of its slicing at `0`. -/
@[simp]
lemma toHeartPair_t : σ.toHeartPair.t = σ.slicing.tStructure 0 :=
  (rfl)

/-- The central charge of the pair of a pre-stability condition is its central charge. -/
@[simp]
lemma toHeartPair_Z : σ.toHeartPair.Z = σ.Z :=
  (rfl)

/-- For a pre-stability condition, the pair of a bounded t-structure and a central charge is the
one that it has as a weak pre-stability condition. -/
@[simp]
lemma toHeartPair_toWeakHeartPair :
    σ.toHeartPair.toWeakHeartPair = σ.toWeakPreStabilityCondition.toWeakHeartPair := by
  ext1 <;> simp

/-- The pre-stability condition of the pair of `σ` is `σ`. -/
@[simp]
lemma toHeartPair_toPreStabilityCondition : σ.toHeartPair.toPreStabilityCondition = σ :=
  eq_of_heart_eq_of_Z_eq (by simp) (by simp)

end PreStabilityCondition

/-- The pair of the pre-stability condition of a pair `p` is `p`. -/
@[simp]
lemma HeartPair.toPreStabilityCondition_toHeartPair (p : HeartPair v) :
    p.toPreStabilityCondition.toHeartPair = p := by
  ext1 <;> simp

namespace PreStabilityCondition

variable (v) in
/-- **Pre-stability conditions and hearts** (Bridgeland, Proposition 5.3): pre-stability conditions
with respect to `v` correspond to pairs of a bounded t-structure and an additive map `Z : Λ →+ ℂ`
whose composite with `v` is a stability function on the heart with the Harder–Narasimhan
property. -/
noncomputable def equivHeartPair : PreStabilityCondition v ≃ HeartPair v where
  toFun := toHeartPair
  invFun := HeartPair.toPreStabilityCondition
  left_inv := toHeartPair_toPreStabilityCondition
  right_inv := HeartPair.toPreStabilityCondition_toHeartPair

/-- `equivHeartPair` sends `σ` to `σ.toHeartPair`. -/
@[simp]
lemma equivHeartPair_apply (σ : PreStabilityCondition v) : equivHeartPair v σ = σ.toHeartPair :=
  (rfl)

/-- The inverse of `equivHeartPair` sends `p` to `p.toPreStabilityCondition`. -/
@[simp]
lemma equivHeartPair_symm_apply (p : HeartPair v) :
    (equivHeartPair v).symm p = p.toPreStabilityCondition :=
  (rfl)

end PreStabilityCondition

end TauCeti
