/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.SemidirectProduct.Action
public import TauCeti.GroupTheory.TrivialIntersection

/-!
# One-dimensional affine groups

For a ring `F`, the one-dimensional affine group is the semidirect product of the additive
group of `F` by its unit group.  We realize the additive group as `Multiplicative F`, so that
Mathlib's multiplicative semidirect product can be used directly.  An element `(b, a)` acts on
`F` by `x ↦ b + a * x`.

This file records the composition and inversion formulas and identifies the translation and
linear-factor subgroups: the translations form the kernel of the linear-part homomorphism
`SemidirectProduct.rightHom`, the linear factor is the stabilizer of `0`, of index `|F|`, and the
two are complementary, all over an arbitrary ring.  Over a ring without zero divisors, every
nonidentity linear factor acts without nonidentity fixed points on the translations.  Over a
division ring it also computes the cardinalities of the two factors.  Thus finite affine groups
with at least three elements are Frobenius groups; their Frobenius kernels are identified in
`TauCeti.RepresentationTheory.FrobeniusGroup.Affine`.

## Main definitions and results

* `TauCeti.affineAction`: multiplication by a unit on the additive group of a ring.
* `TauCeti.AffineGroup`: the semidirect product `F ⋊ Fˣ` for this action, acting faithfully on
  `F` by affine maps (`TauCeti.AffineGroup.smul_def`). This is the action of a semidirect product
  on its normal factor, transported from `Multiplicative F` to `F`
  (`TauCeti.AffineGroup.toAdd_smul`).
* `TauCeti.AffineGroup.smul_sub_smul`: an affine map multiplies differences by its linear part.
* `TauCeti.AffineGroup.smul_eq_self_iff` and `TauCeti.AffineGroup.existsUnique_smul_eq_self`:
  over a division ring, an element with nontrivial linear part has exactly one fixed point.
* `TauCeti.AffineGroup.map`: the homomorphism of affine groups induced by a ring homomorphism;
  it sends the dilation by `a` to the dilation by `f a` (`TauCeti.AffineGroup.map_inr`).
* `TauCeti.affineTranslationSubgroup` and `TauCeti.affineLinearSubgroup`: the two canonical
  factors.
* `TauCeti.AffineGroup.zpow_translation`, `TauCeti.AffineGroup.mul_pow_translation` and
  `TauCeti.AffineGroup.conj_mul_pow_translation` compute the displacements of powers of
  translations and of products with a conjugate over any ring.
* `TauCeti.AffineGroup.toAdd_mul_mul_inv_left` and `TauCeti.AffineGroup.mul_mul_inv_right`: over
  a commutative ring, `(a, u) (b, v) (a, u)⁻¹ = (u b + (1 - v) a, v)`.
* `TauCeti.isComplement'_affineTranslationSubgroup_affineLinearSubgroup`: the two factors are
  complementary.
* `TauCeti.affineTranslationSubgroup_eq_ker_rightHom`, `TauCeti.AffineGroup.stabilizer_zero`:
  the translations are the kernel of the linear part, and the linear factor is the stabilizer
  of `0`.
* `TauCeti.card_affineGroup_eq_card_mul_card_units`: the affine group of any ring has order
  `|F| |Fˣ|`; over a division ring this is `|F| (|F| - 1)` (`TauCeti.card_affineGroup`).
* `TauCeti.normalCore_affineLinearSubgroup`: the linear factor has trivial normal core.
* `TauCeti.fixedPointFree_conjNormal_affineTranslationSubgroup`: a nonidentity linear factor
  fixes no nonidentity translation.
* `TauCeti.isFrobeniusComplement_affineLinearSubgroup`: for a finite division ring of order at least
  three, the linear factor is a Frobenius complement.

The construction is the standard affine-group example; see Isaacs, *Character Theory of Finite
Groups*, Chapter 7.
-/

public section

namespace TauCeti

/-- Multiplication by units, regarded as automorphisms of the additive group of a ring. -/
def affineAction (F : Type*) [Ring F] : Fˣ →* MulAut (Multiplicative F) where
  toFun u := (DistribMulAction.toAddEquiv F u).toMultiplicative
  map_one' := by
    ext x
    simp
  map_mul' u v := by
    ext x
    simp [mul_smul]

@[simp]
theorem affineAction_apply_toAdd {F : Type*} [Ring F] (u : Fˣ) (x : Multiplicative F) :
    (affineAction F u x).toAdd = (u : F) * x.toAdd :=
  by simp [affineAction, DistribMulAction.toAddEquiv, Units.smul_def]

/-- The inverse of multiplication by a unit `u` is multiplication by `u⁻¹`. -/
@[simp]
theorem affineAction_symm_apply_toAdd {F : Type*} [Ring F] (u : Fˣ) (x : Multiplicative F) :
    ((affineAction F u).symm x).toAdd = ((u⁻¹ : Fˣ) : F) * x.toAdd := by
  rw [← MulAut.inv_def, ← map_inv, affineAction_apply_toAdd]

/-- The one-dimensional affine group `F ⋊ Fˣ`, with units acting on the additive group by
multiplication. -/
abbrev AffineGroup (F : Type*) [Ring F] :=
  Multiplicative F ⋊[affineAction F] Fˣ

/-- An element `(b, a)` of the affine group sends `x` to `b + a * x`. -/
instance {F : Type*} [Ring F] : SMul (AffineGroup F) F where
  smul g x := g.left.toAdd + (g.right : F) * x

/-- An element `(b, a)` of the affine group acts by `x ↦ b + a * x`. -/
theorem AffineGroup.smul_def {F : Type*} [Ring F] (g : AffineGroup F) (x : F) :
    g • x = g.left.toAdd + (g.right : F) * x :=
  (rfl)

/-- Two elements of the affine group are equal when their translation and linear parts agree. -/
@[ext]
theorem AffineGroup.ext {F : Type*} [Ring F] {g g' : AffineGroup F}
    (h₁ : g.left.toAdd = g'.left.toAdd) (h₂ : (g.right : F) = g'.right) : g = g' :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective h₁) (Units.ext h₂)

/-- The affine group acts on its ring by affine maps. -/
instance {F : Type*} [Ring F] : MulAction (AffineGroup F) F where
  one_smul x := by simp [AffineGroup.smul_def]
  mul_smul g h x := by simp [AffineGroup.smul_def, mul_add, mul_assoc, add_assoc]

/-- The affine group acts transitively on its ring. -/
instance AffineGroup.isPretransitive {F : Type*} [Ring F] :
    MulAction.IsPretransitive (AffineGroup F) F where
  exists_smul_eq x y := by
    refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd (y - x)), ?_⟩
    simp only [AffineGroup.smul_def, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      toAdd_ofAdd, Units.val_one, one_mul, sub_add_cancel]

open scoped SemidirectProduct.AffineAction in
/-- The action of the affine group on `F` is its action as a semidirect product on its normal
factor `Multiplicative F` (the scoped instance of `SemidirectProduct.AffineAction`), read through
`Multiplicative.toAdd`. -/
@[simp]
theorem AffineGroup.toAdd_smul {F : Type*} [Ring F] (g : AffineGroup F) (x : Multiplicative F) :
    (g • x).toAdd = g • x.toAdd := by
  simp [AffineGroup.smul_def, SemidirectProduct.smul_def]

/-- The affine group acts faithfully on its ring: an affine map is determined by its values at
`0` and `1`. -/
instance {F : Type*} [Ring F] : FaithfulSMul (AffineGroup F) F where
  eq_of_smul_eq_smul {g h} hgh := by
    have h0 := hgh 0
    have h1 := hgh 1
    simp only [AffineGroup.smul_def, mul_zero, add_zero, mul_one] at h0 h1
    rw [h0, add_right_inj] at h1
    exact AffineGroup.ext h0 h1

/-- A ring homomorphism `f : F →+* E` induces the homomorphism of affine groups
`(b, a) ↦ (f b, f a)`. -/
def AffineGroup.map {F E : Type*} [Ring F] [Ring E] (f : F →+* E) :
    AffineGroup F →* AffineGroup E :=
  SemidirectProduct.map (AddMonoidHom.toMultiplicative (f : F →+ E)) (Units.map (f : F →* E))
    fun u ↦ by
      ext x
      simp

/-- The translation part of `AffineGroup.map f g` is the image of that of `g`. -/
@[simp]
theorem AffineGroup.toAdd_map_left {F E : Type*} [Ring F] [Ring E] (f : F →+* E)
    (g : AffineGroup F) : (AffineGroup.map f g).left.toAdd = f g.left.toAdd :=
  (rfl)

/-- The linear part of `AffineGroup.map f g` is the image of that of `g`. -/
@[simp]
theorem AffineGroup.coe_map_right {F E : Type*} [Ring F] [Ring E] (f : F →+* E)
    (g : AffineGroup F) : ((AffineGroup.map f g).right : E) = f g.right :=
  (rfl)

/-- `AffineGroup.map f` sends the dilation by a unit `a` to the dilation by its image. -/
@[simp]
theorem AffineGroup.map_inr {F E : Type*} [Ring F] [Ring E] (f : F →+* E) (a : Fˣ) :
    AffineGroup.map f (SemidirectProduct.inr a) =
      SemidirectProduct.inr (Units.map (f : F →* E) a) :=
  SemidirectProduct.map_inr _ _ _ a

/-- The homomorphism of affine groups induced by an injective ring homomorphism is injective. -/
theorem AffineGroup.map_injective {F E : Type*} [Ring F] [Ring E] {f : F →+* E}
    (hf : Function.Injective f) : Function.Injective (AffineGroup.map f) := by
  intro g h hgh
  ext
  · exact hf (by simpa using congrArg (fun k : AffineGroup E ↦ k.left.toAdd) hgh)
  · exact hf (by simpa using congrArg (fun k : AffineGroup E ↦ (k.right : E)) hgh)

/-- A ring homomorphism intertwines the affine actions: `map f g • f x = f (g • x)`. -/
theorem AffineGroup.map_smul {F E : Type*} [Ring F] [Ring E] (f : F →+* E) (g : AffineGroup F)
    (x : F) : AffineGroup.map f g • f x = f (g • x) := by
  simp [AffineGroup.smul_def]

/-- An affine map multiplies differences by its linear part: `g • x - g • y = a (x - y)`. -/
theorem AffineGroup.smul_sub_smul {F : Type*} [Ring F] (g : AffineGroup F) (x y : F) :
    g • x - g • y = (g.right : F) * (x - y) := by
  rw [AffineGroup.smul_def, AffineGroup.smul_def, mul_sub, add_sub_add_left_eq_sub]

/-- The translation part of a composite: `(b, a) * (b', a') = (b + a b', a a')`, matching the
composite `x ↦ b + a (b' + a' x)` of the affine maps. -/
theorem AffineGroup.toAdd_mul_left {F : Type*} [Ring F] (g h : AffineGroup F) :
    (g * h).left.toAdd = g.left.toAdd + (g.right : F) * h.left.toAdd := by
  simp [SemidirectProduct.mul_left]

/-- The translation part of an inverse: `(b, a)⁻¹ = (-(a⁻¹ b), a⁻¹)`. -/
theorem AffineGroup.toAdd_inv_left {F : Type*} [Ring F] (g : AffineGroup F) :
    g⁻¹.left.toAdd = -(((g.right⁻¹ : Fˣ) : F) * g.left.toAdd) := by
  rw [SemidirectProduct.inv_left, affineAction_apply_toAdd, toAdd_inv, mul_neg]

/-- An affine map sends `0` to its translation part. -/
@[simp]
theorem AffineGroup.smul_zero_eq_toAdd_left {F : Type*} [Ring F] (g : AffineGroup F) :
    g • (0 : F) = g.left.toAdd := by
  simp [AffineGroup.smul_def]

/-- The linear part of an affine map is read off from its action as `g • 1 - g • 0`; together with
`AffineGroup.smul_zero_eq_toAdd_left` this recovers both coordinates of `g` from its action. -/
theorem AffineGroup.coe_right_eq_smul_one_sub_smul_zero {F : Type*} [Ring F]
    (g : AffineGroup F) : (g.right : F) = g • (1 : F) - g • (0 : F) := by
  rw [AffineGroup.smul_sub_smul, sub_zero, mul_one]

/-- An affine map with nontrivial linear part `a` fixes exactly the point `(1 - a)⁻¹ b`. -/
theorem AffineGroup.smul_eq_self_iff {F : Type*} [DivisionRing F] {g : AffineGroup F}
    (hg : g.right ≠ 1) {x : F} : g • x = x ↔ x = (1 - (g.right : F))⁻¹ * g.left.toAdd := by
  have h1 : 1 - (g.right : F) ≠ 0 :=
    sub_ne_zero.mpr fun h => hg (Units.ext h.symm)
  rw [AffineGroup.smul_def, eq_inv_mul_iff_mul_eq₀ h1, sub_mul, one_mul, sub_eq_iff_eq_add,
    eq_comm]

/-- An affine map with nontrivial linear part has exactly one fixed point. -/
theorem AffineGroup.existsUnique_smul_eq_self {F : Type*} [DivisionRing F] {g : AffineGroup F}
    (hg : g.right ≠ 1) : ∃! x : F, g • x = x :=
  ⟨_, (AffineGroup.smul_eq_self_iff hg).mpr rfl,
    fun _ hx => (AffineGroup.smul_eq_self_iff hg).mp hx⟩

namespace AffineGroup

open SemidirectProduct Multiplicative

variable {F : Type*} [Ring F] {x a : AffineGroup F}

/-- Dilation by a unit `a` carries translation by `b` to translation by `a * b`. -/
theorem semiconjBy_inr_inl (a : Fˣ) (b : F) :
    SemiconjBy (inr a : AffineGroup F) (inl (ofAdd b)) (inl (ofAdd ((a : F) * b))) := by
  have h : affineAction F a (ofAdd b) = ofAdd ((a : F) * b) := by
    apply Multiplicative.toAdd.injective
    rw [affineAction_apply_toAdd, toAdd_ofAdd, toAdd_ofAdd]
  rw [SemiconjBy, inr_mul_inl, h]

/-- An integral power of a translation multiplies its displacement by the exponent. -/
theorem zpow_translation (ha : a.right = 1) (s : ℤ) :
    a ^ s = inl (ofAdd ((s : F) * a.left.toAdd)) := by
  simpa only [inl_left_of_right_eq_one ha, ← zsmul_eq_mul, ← toAdd_zpow, ofAdd_toAdd] using
    (map_zpow (inl : Multiplicative F →* AffineGroup F) a.left s).symm

/-- Composing a translation with a power of another adds the corresponding multiple
of its displacement. -/
theorem mul_pow_translation (hx : x.right = 1) (ha : a.right = 1) (m : ℕ) :
    x * a ^ m = inl (ofAdd (x.left.toAdd + (m : F) * a.left.toAdd)) := by
  rw [← zpow_natCast, zpow_translation ha, Int.cast_natCast]
  ext <;> simp [hx]

/-- Conjugating a translation and composing with a power of its `s`-th power multiplies
its displacement by the sum of the linear part and `m * s`. -/
theorem conj_mul_pow_translation (g : AffineGroup F) (ha : a.right = 1) (s : ℤ) (m : ℕ) :
    g * a * g⁻¹ * (a ^ s) ^ m =
      inl (ofAdd (((g.right : F) + (m : F) * (s : F)) * a.left.toAdd)) := by
  have hc : g * a * g⁻¹ = inl (affineAction F g.right a.left) := by
    rw [← mul_inl_mul_inv_of_comm, inl_left_of_right_eq_one ha]
  rw [hc, zpow_translation ha, mul_pow_translation (right_inl _) (right_inl _)]
  simp [add_mul, mul_assoc]

end AffineGroup

/-- **The conjugation formula, translation part.** Over a commutative ring, conjugating `(b, v)`
by `(a, u)` gives the translation part `u b + (1 - v) a`. -/
theorem AffineGroup.toAdd_mul_mul_inv_left {F : Type*} [CommRing F] (g h : AffineGroup F) :
    (g * h * g⁻¹).left.toAdd =
      (g.right : F) * h.left.toAdd + (1 - (h.right : F)) * g.left.toAdd := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left,
    toAdd_mul, affineAction_apply_toAdd, toAdd_inv, Units.val_mul]
  rw [mul_comm (g.right : F) (h.right : F), mul_assoc (h.right : F), Units.mul_inv_cancel_left]
  ring

/-- **The conjugation formula, linear part.** Over a commutative ring, conjugation does not change
the linear part. -/
theorem AffineGroup.mul_mul_inv_right {F : Type*} [CommRing F] (g h : AffineGroup F) :
    (g * h * g⁻¹).right = h.right := by
  simp [mul_comm g.right]

open scoped commutatorElement
open SemidirectProduct Multiplicative

/-- The commutator of two affine maps over a commutative ring is a translation. -/
theorem AffineGroup.commutatorElement_eq_inl {R : Type*} [CommRing R] (g h : AffineGroup R) :
    ⁅g, h⁆ = inl (ofAdd ((1 - (h.right : R)) * g.left.toAdd -
      (1 - (g.right : R)) * h.left.toAdd)) := by
  rw [commutatorElement_def]
  apply AffineGroup.ext
  · rw [mul_left, toAdd_mul, AffineGroup.toAdd_mul_mul_inv_left, AffineGroup.mul_mul_inv_right]
    simp only [left_inl, toAdd_ofAdd, inv_left, affineAction_apply_toAdd, toAdd_inv,
      Units.mul_inv_cancel_left]
    ring
  · rw [mul_right, AffineGroup.mul_mul_inv_right, right_inl]
    simp

/-- A subgroup with all multipliers and a nontrivial translation is the full affine group. -/
theorem AffineGroup.eq_top_of_map_rightHom_of_inl_mem {F : Type*} [DivisionRing F]
    {K : Subgroup (AffineGroup F)} (hK : K.map rightHom = ⊤) {t : F} (ht : t ≠ 0)
    (hm : inl (ofAdd t) ∈ K) : K = ⊤ := by
  have hker : rightHom.ker ≤ K := by
    rw [← range_inl_eq_ker_rightHom]
    rintro _ ⟨b, rfl⟩
    by_cases hb : b.toAdd = 0
    · simp [toAdd_eq_zero.mp hb]
    let a := Units.mk0 (b.toAdd / t) (div_ne_zero hb ht)
    obtain ⟨g, hg, ha⟩ := show a ∈ K.map rightHom by rw [hK]; exact Subgroup.mem_top _
    have h : g.right = a := by simpa only [rightHom_eq_right] using ha
    have hc := K.mul_mem (K.mul_mem hg hm) (K.inv_mem hg)
    rw [mul_inl_mul_inv_of_comm, h] at hc
    have he : affineAction F a (ofAdd t) = b := by
      apply toAdd.injective
      simp [a, ht]
    rwa [he] at hc
  rw [← Subgroup.comap_map_eq_self hker, hK, Subgroup.comap_top]

/-- The normal subgroup of translations in the affine group. -/
def affineTranslationSubgroup (F : Type*) [Ring F] : Subgroup (AffineGroup F) :=
  (SemidirectProduct.inl : Multiplicative F →* AffineGroup F).range

/-- The subgroup of linear maps fixing zero in the affine group. -/
def affineLinearSubgroup (F : Type*) [Ring F] : Subgroup (AffineGroup F) :=
  (SemidirectProduct.inr : Fˣ →* AffineGroup F).range

/-- The linear factor is the image of the unit group under `SemidirectProduct.inr`. -/
theorem affineLinearSubgroup_def (F : Type*) [Ring F] :
    affineLinearSubgroup F = (SemidirectProduct.inr : Fˣ →* AffineGroup F).range :=
  (rfl)

/-- The translation subgroup is the kernel of the linear-part homomorphism
`SemidirectProduct.rightHom : AffineGroup F →* Fˣ`, which is surjective by
`SemidirectProduct.rightHom_surjective`. -/
theorem affineTranslationSubgroup_eq_ker_rightHom (F : Type*) [Ring F] :
    affineTranslationSubgroup F = (SemidirectProduct.rightHom : AffineGroup F →* Fˣ).ker :=
  SemidirectProduct.range_inl_eq_ker_rightHom

/-- An affine transformation is a translation exactly when its linear coordinate is one. -/
@[simp]
theorem mem_affineTranslationSubgroup_iff {F : Type*} [Ring F] (g : AffineGroup F) :
    g ∈ affineTranslationSubgroup F ↔ g.right = 1 := by
  rw [affineTranslationSubgroup_eq_ker_rightHom, MonoidHom.mem_ker,
    SemidirectProduct.rightHom_eq_right]

/-- An affine transformation lies in the linear factor exactly when its translation coordinate
is zero. -/
@[simp]
theorem mem_affineLinearSubgroup_iff {F : Type*} [Ring F] (g : AffineGroup F) :
    g ∈ affineLinearSubgroup F ↔ g.left.toAdd = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    rfl
  · intro hg
    refine ⟨g.right, SemidirectProduct.ext ?_ rfl⟩
    exact Multiplicative.ext hg.symm

/-- The linear factor of an affine group has trivial normal core: conjugating a nonidentity
element of it by the translation `x ↦ x + 1` gives an element outside it. Equivalently
(`Subgroup.normalCore_eq_ker`), the affine group acts faithfully on the cosets of the linear
factor. -/
theorem normalCore_affineLinearSubgroup (F : Type*) [Ring F] :
    (affineLinearSubgroup F).normalCore = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  let t : AffineGroup F := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  have h₀ : g.left.toAdd = 0 := (mem_affineLinearSubgroup_iff g).mp (Subgroup.normalCore_le _ hg)
  have h₁ := (mem_affineLinearSubgroup_iff _).mp (hg t)
  -- The translation part of `t g t⁻¹` is `1 - v` for `g = (0, v)`, and it must vanish.
  have h₂ : 1 + -(g.right : F) = 0 := by simpa [t, h₀] using h₁
  have hv : (g.right : F) = 1 := (add_neg_eq_zero.mp h₂).symm
  exact AffineGroup.ext (by simpa using h₀) (by simpa using hv)

/-- The translation subgroup of an affine group is normal. -/
instance {F : Type*} [Ring F] : (affineTranslationSubgroup F).Normal := by
  rw [affineTranslationSubgroup_eq_ker_rightHom]
  infer_instance

/-- The stabilizer of `0` in the affine group is the linear factor. -/
theorem AffineGroup.stabilizer_zero (F : Type*) [Ring F] :
    MulAction.stabilizer (AffineGroup F) (0 : F) = affineLinearSubgroup F := by
  ext g
  simp

/-- The linear factor has index `|F|` in the affine group: it is the stabilizer of a point for
a transitive action on `F`. -/
theorem index_affineLinearSubgroup (F : Type*) [Ring F] :
    (affineLinearSubgroup F).index = Nat.card F := by
  rw [← AffineGroup.stabilizer_zero, MulAction.index_stabilizer_of_transitive]

/-- The translation and linear-factor subgroups of an affine group are complementary. -/
theorem isComplement'_affineTranslationSubgroup_affineLinearSubgroup
    (F : Type*) [Ring F] :
    (affineTranslationSubgroup F).IsComplement' (affineLinearSubgroup F) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · refine Subgroup.disjoint_def.mpr ?_
    rintro g ⟨b, rfl⟩ ⟨a, ha⟩
    have hb : b = 1 := by
      apply Multiplicative.ext
      simpa using congrArg (fun x : AffineGroup F ↦ x.left.toAdd) ha.symm
    subst b
    simp
  · apply Set.eq_univ_iff_forall.mpr
    intro g
    rw [Set.mem_mul]
    exact ⟨SemidirectProduct.inl g.left, ⟨g.left, rfl⟩,
      SemidirectProduct.inr g.right, ⟨g.right, rfl⟩,
      SemidirectProduct.inl_left_mul_inr_right g⟩

/-- The translation subgroup of an affine group has the same natural cardinality as the ring. -/
theorem card_affineTranslationSubgroup (F : Type*) [Ring F] :
    Nat.card (affineTranslationSubgroup F) = Nat.card F := by
  rw [affineTranslationSubgroup_eq_ker_rightHom, SemidirectProduct.card_ker_rightHom]
  exact Nat.card_congr Multiplicative.toAdd

/-- The linear factor of an affine group has the same natural cardinality as the unit group. -/
theorem card_affineLinearSubgroup_eq_card_units (F : Type*) [Ring F] :
    Nat.card (affineLinearSubgroup F) = Nat.card Fˣ :=
  Nat.card_range_of_injective (f := (SemidirectProduct.inr : Fˣ →* AffineGroup F))
    SemidirectProduct.inr_injective

/-- The linear factor of an affine group has natural cardinality one less than the ring. -/
theorem card_affineLinearSubgroup (F : Type*) [DivisionRing F] :
    Nat.card (affineLinearSubgroup F) = Nat.card F - 1 :=
  (card_affineLinearSubgroup_eq_card_units F).trans (Nat.card_units F)

/-- The one-dimensional affine group of a ring has natural cardinality `|F| |Fˣ|`. -/
theorem card_affineGroup_eq_card_mul_card_units (F : Type*) [Ring F] :
    Nat.card (AffineGroup F) = Nat.card F * Nat.card Fˣ := by
  rw [SemidirectProduct.card, Nat.card_congr (Multiplicative.toAdd (α := F))]

/-- The one-dimensional affine group of a division ring has natural cardinality
`|F| (|F| - 1)`. -/
theorem card_affineGroup (F : Type*) [DivisionRing F] :
    Nat.card (AffineGroup F) = Nat.card F * (Nat.card F - 1) := by
  rw [card_affineGroup_eq_card_mul_card_units, Nat.card_units]

/-- A nonidentity element of the linear factor acts without nonidentity fixed points on the
translation subgroup. -/
theorem fixedPointFree_conjNormal_affineTranslationSubgroup
    {F : Type*} [Ring F] [NoZeroDivisors F]
    (h : affineLinearSubgroup F) (hh : h ≠ 1) :
    MonoidHom.FixedPointFree
      (MulAut.conjNormal (h : AffineGroup F) : MulAut (affineTranslationSubgroup F)) := by
  rintro n hn
  rcases h.property with ⟨u, hu⟩
  rcases n.property with ⟨x, hx⟩
  have hu_one : u ≠ 1 := by
    intro h1
    apply hh
    apply Subtype.ext
    simpa [h1] using hu.symm
  have hu_val : (u : F) ≠ 1 := fun hu_val ↦ hu_one (Units.ext hu_val)
  have hux : (u : F) * x.toAdd = x.toAdd := by
    have hconj : (h : AffineGroup F) * (n : AffineGroup F) * (h : AffineGroup F)⁻¹ = n :=
      (MulAut.conjNormal_apply _ _).symm.trans (congrArg Subtype.val hn)
    rw [← hu, ← hx] at hconj
    rw [← map_inv, ← SemidirectProduct.inl_aut] at hconj
    exact congrArg (fun y : AffineGroup F ↦ y.left.toAdd) hconj
  have hx_zero : x.toAdd = 0 := by
    have hzero : ((u : F) - 1) * x.toAdd = 0 := by
      rw [sub_mul, one_mul, hux, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hu_val)
  apply Subtype.ext
  rw [← hx]
  apply SemidirectProduct.ext
  · exact Multiplicative.ext hx_zero
  · simp

/-- The linear factor in an affine group is a trivial-intersection subgroup. -/
theorem isTISubgroup_affineLinearSubgroup
    (F : Type*) [Ring F] [NoZeroDivisors F] :
    IsTISubgroup (affineLinearSubgroup F) := by
  apply isTISubgroup_of_sup_eq_top_of_fixedPointFree
    (isComplement'_affineTranslationSubgroup_affineLinearSubgroup F).sup_eq_top
  exact fixedPointFree_conjNormal_affineTranslationSubgroup

/-- For a finite division ring of order at least three, its affine group is a Frobenius group
with the linear factor as a Frobenius complement. -/
theorem isFrobeniusComplement_affineLinearSubgroup
    (F : Type*) [DivisionRing F] (hF : 3 ≤ Nat.card F) :
    IsFrobeniusComplement (affineLinearSubgroup F) := by
  refine isFrobeniusComplement_of_sup_eq_top_of_fixedPointFree
    (isComplement'_affineTranslationSubgroup_affineLinearSubgroup F).sup_eq_top ?_ ?_
    fixedPointFree_conjNormal_affineTranslationSubgroup
  · intro hbot
    have hcard := card_affineLinearSubgroup F
    rw [hbot, Nat.card_unique] at hcard
    omega
  · intro htop
    have hmem : SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)) ∈
        affineLinearSubgroup F := htop ▸ Subgroup.mem_top _
    rw [mem_affineLinearSubgroup_iff] at hmem
    simp at hmem

end TauCeti
