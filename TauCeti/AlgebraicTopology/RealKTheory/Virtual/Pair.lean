/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Orthogonal stabilization of pairs of finite-dimensional subspaces

An object is a pair of finite-rank orthogonal projections on a real Hilbert space.
A morphism embeds each summand isometrically and identifies the two orthogonal
complements. All three isometries are extended by zero on the perpendicular space.
The morphism spaces have the subspace topology from the operator norm.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace TauCeti.RealKTheory.Virtual

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A formal difference of two finite-dimensional real inner-product spaces. -/
@[ext]
structure Pair (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  /-- Positive summand. -/
  p : E →L[ℝ] E
  /-- Negative summand. -/
  q : E →L[ℝ] E
  /-- Orthogonality of the positive projection. -/
  hp : IsStarProjection p
  /-- Orthogonality of the negative projection. -/
  hq : IsStarProjection q
  /-- Finite rank on the positive side. -/
  fp : FiniteDimensional ℝ p.toLinearMap.range
  /-- Finite rank on the negative side. -/
  fq : FiniteDimensional ℝ q.toLinearMap.range

/-- An orthogonal stabilization with a specified isometry of complements. -/
@[ext]
structure Emb (X Y : Pair E) where
  /-- Positive embedding. -/
  u : E →L[ℝ] E
  /-- Negative embedding. -/
  v : E →L[ℝ] E
  /-- Identification of the positive complement with the negative complement. -/
  w : E →L[ℝ] E
  /-- Initial projection of the positive embedding. -/
  uu : star u * u = X.p
  /-- Initial projection of the negative embedding. -/
  vv : star v * v = X.q
  /-- Initial projection of the identification. -/
  ww : star w * w = Y.p - u * star u
  /-- Final projection of the identification. -/
  ww' : w * star w = Y.q - v * star v
  /-- Right support of the positive embedding. -/
  up : u * X.p = u
  /-- Left support of the positive embedding. -/
  pu : Y.p * u = u
  /-- Right support of the negative embedding. -/
  vq : v * X.q = v
  /-- Left support of the negative embedding. -/
  qv : Y.q * v = v
  /-- Right support of the identification. -/
  wp : w * Y.p = w
  /-- Left support of the identification. -/
  qw : Y.q * w = w
  /-- Orthogonality at the source of the identification. -/
  wu : w * u = 0
  /-- Orthogonality at its target. -/
  vw : star v * w = 0

namespace Emb

variable {X Y Z : Pair E}

/-- Unchanged summands have zero complement. -/
def id (X : Pair E) : Emb X X where
  u := X.p
  v := X.q
  w := 0
  uu := by rw [X.hp.isSelfAdjoint.star_eq, X.hp.isIdempotentElem.eq]
  vv := by rw [X.hq.isSelfAdjoint.star_eq, X.hq.isIdempotentElem.eq]
  ww := by simp [X.hp.isSelfAdjoint.star_eq, X.hp.isIdempotentElem.eq]
  ww' := by simp [X.hq.isSelfAdjoint.star_eq, X.hq.isIdempotentElem.eq]
  up := X.hp.isIdempotentElem
  pu := X.hp.isIdempotentElem
  vq := X.hq.isIdempotentElem
  qv := X.hq.isIdempotentElem
  wp := zero_mul _
  qw := mul_zero _
  wu := zero_mul _
  vw := mul_zero _

theorem star_pu (f : Emb X Y) : star f.u * Y.p = star f.u := by
  simpa only [star_mul, Y.hp.isSelfAdjoint.star_eq] using congrArg star f.pu

theorem star_up (f : Emb X Y) : X.p * star f.u = star f.u := by
  simpa only [star_mul, X.hp.isSelfAdjoint.star_eq] using congrArg star f.up

theorem star_vq (f : Emb X Y) : X.q * star f.v = star f.v := by
  simpa only [star_mul, X.hq.isSelfAdjoint.star_eq] using congrArg star f.vq

theorem star_wp (f : Emb X Y) : Y.p * star f.w = star f.w := by
  simpa only [star_mul, Y.hp.isSelfAdjoint.star_eq] using congrArg star f.wp

theorem star_wu (f : Emb X Y) : star f.u * star f.w = 0 := by
  simpa only [star_mul, star_zero] using congrArg star f.wu

theorem star_vw (f : Emb X Y) : star f.w * f.v = 0 := by
  simpa only [star_mul, star_star, star_zero] using congrArg star f.vw

/-- Transport the first complement through the second pair of embeddings,
then add the second complement. -/
def comp (f : Emb X Y) (g : Emb Y Z) : Emb X Z where
  u := g.u * f.u
  v := g.v * f.v
  w := g.w + g.v * f.w * star g.u
  uu := by rw [star_mul, mul_assoc, ← mul_assoc (star g.u), g.uu, f.pu, f.uu]
  vv := by rw [star_mul, mul_assoc, ← mul_assoc (star g.v), g.vv, f.qv, f.vv]
  ww := by
    rw [star_add, star_mul, star_mul, star_star, add_mul, mul_add, mul_add,
      ← mul_assoc (star g.w), ← mul_assoc (star g.w), g.star_vw, zero_mul,
      zero_mul, add_zero, mul_assoc _ (star f.w * _), mul_assoc (star f.w),
      g.vw, mul_zero, mul_zero, zero_add, g.ww]
    simp only [← mul_assoc]
    rw [mul_assoc _ (star g.v), g.vv, mul_assoc g.u, show star f.w * Y.q = star f.w by
        simpa only [star_mul, Y.hq.isSelfAdjoint.star_eq] using congrArg star f.qw,
      mul_assoc g.u, f.ww, mul_sub, sub_mul, g.up, star_mul]
    simp only [mul_assoc, sub_add_sub_cancel]
  ww' := by
    rw [star_add, star_mul, star_mul, star_star, add_mul, mul_add, mul_add,
      ← mul_assoc g.w, g.wu, zero_mul, add_zero, mul_assoc _ (star g.u),
      g.star_wu, mul_zero, zero_add, g.ww']
    simp only [← mul_assoc]
    rw [mul_assoc _ (star g.u), g.uu, mul_assoc g.v, f.wp,
      mul_assoc g.v, f.ww', mul_sub, sub_mul, g.vq, star_mul]
    simp only [mul_assoc, sub_add_sub_cancel]
  up := by rw [mul_assoc, f.up]
  pu := by rw [← mul_assoc, g.pu]
  vq := by rw [mul_assoc, f.vq]
  qv := by rw [← mul_assoc, g.qv]
  wp := by rw [add_mul, g.wp, mul_assoc, g.star_pu]
  qw := by rw [mul_add, g.qw, ← mul_assoc, ← mul_assoc, g.qv]
  wu := by
    rw [add_mul, ← mul_assoc g.w, g.wu, zero_mul, zero_add,
      mul_assoc _ (star g.u), ← mul_assoc (star g.u), g.uu, f.pu, mul_assoc, f.wu, mul_zero]
  vw := by
    rw [star_mul, mul_add, mul_assoc, g.vw, mul_zero, zero_add]
    simp only [← mul_assoc]
    rw [mul_assoc _ (star g.v), g.vv, mul_assoc _ Y.q, f.qw, f.vw, zero_mul]

end Emb

instance : Category (Pair E) where
  Hom := Emb
  id := Emb.id
  comp := Emb.comp
  id_comp := by
    intro X Y f
    apply Emb.ext <;> simp [Emb.comp, Emb.id, f.up, f.vq]
  comp_id := by
    intro X Y f
    apply Emb.ext <;> simp [Emb.comp, Emb.id, f.pu, f.qv, f.qw, f.wp,
      Y.hp.isSelfAdjoint.star_eq]
  assoc := by
    intro W X Y Z f g h
    apply Emb.ext <;> simp only [Emb.comp, mul_add, add_mul, star_mul, mul_assoc, add_assoc]

namespace Emb

variable {X Y Z : Pair E}

@[simp] theorem id_u (X : Pair E) : Emb.u (𝟙 X) = X.p := rfl
@[simp] theorem id_v (X : Pair E) : Emb.v (𝟙 X) = X.q := rfl
@[simp] theorem id_w (X : Pair E) : Emb.w (𝟙 X) = 0 := rfl

@[simp] theorem comp_u (f : X ⟶ Y) (g : Y ⟶ Z) : Emb.u (f ≫ g) = (Emb.u g) * (Emb.u f) := rfl
@[simp] theorem comp_v (f : X ⟶ Y) (g : Y ⟶ Z) : Emb.v (f ≫ g) = (Emb.v g) * (Emb.v f) := rfl
@[simp] theorem comp_w (f : X ⟶ Y) (g : Y ⟶ Z) :
    Emb.w (f ≫ g) = (Emb.w g) + (Emb.v g) * (Emb.w f) * star (Emb.u g) := rfl

instance (X Y : Pair E) : TopologicalSpace (X ⟶ Y) :=
  TopologicalSpace.induced (fun f ↦ ((Emb.u f), (Emb.v f), (Emb.w f))) inferInstance

theorem continuous_iff {A : Type} [TopologicalSpace A] {f : A → (X ⟶ Y)} :
    Continuous f ↔ (Continuous fun a ↦ Emb.u (f a)) ∧ (Continuous fun a ↦ Emb.v (f a)) ∧
      (Continuous fun a ↦ Emb.w (f a)) := by
  rw [continuous_induced_rng]
  exact continuous_prodMk.trans (and_congr_right fun _ ↦ continuous_prodMk)

theorem continuous_comp {A : Type} [TopologicalSpace A]
    {f : A → (X ⟶ Y)} {g : A → (Y ⟶ Z)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ f a ≫ g a := by
  obtain ⟨fu, fv, fw⟩ := continuous_iff.mp hf
  obtain ⟨gu, gv, gw⟩ := continuous_iff.mp hg
  exact continuous_iff.mpr ⟨gu.mul fu, gv.mul fv, gw.add ((gv.mul fw).mul gu.star)⟩

end Emb

end TauCeti.RealKTheory.Virtual
end
end
