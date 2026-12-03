/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Functor
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.SingleObj
public import TauCeti.CategoryTheory.Monoidal.Braided.BraidExponent

/-!
# A nontrivial one-object tensorator

The tensorator of a semistrict monoidal 2-category need not be an equality
2-morphism. For braids modulo exponent sum (`TauCeti.BraidExponent`) the tensorator of `f` and `g`
has exponent `g * f`, its inverse exponent `-(g * f)`, and
`TauCeti.BraidExponent.tensorator_hom_ne_eqToHom` shows that it is not an equality 2-morphism as
soon as both strand bundles are nonempty.

Replacing each strand by `k` parallel strands and multiplying every exponent by an integer `c`
is a strict 2-functor `TauCeti.BraidExponent.scale k c` commuting with tensoring by the object.
It preserves the tensorator, and so is a structure-preserving map of semistrict monoidal
2-categories, exactly when `c = k ^ 2`
(`TauCeti.BraidExponent.exists_toStrictPseudofunctor_eq_scale_iff`): `m` strands crossing `n`
strands become `k * m` strands crossing `k * n`. The structure-preserving map for `c = k ^ 2` is
the `k`-cabling `TauCeti.BraidExponent.cable k`, in which each crossing becomes `k ^ 2` crossings.

## References

* J. Baez, M. Neuchl, *Higher dimensional algebra I: braided monoidal 2-categories*,
  Adv. Math. 121 (1996), §2.1.
-/

public section

namespace TauCeti.BraidExponent

open CategoryTheory SemistrictMonoidal

variable {a b c d : MonoidalSingleObj BraidExponent}

/-- In the one-object semistrict monoidal 2-category of braids modulo exponent sum, the tensorator
of `f` and `g` is the positive braid of `g` past `f`, with one crossing for each pair of
strands. -/
@[simp↓]
theorem tensorator_hom_exponent (f : a ⟶ b) (g : c ⟶ d) :
    Hom.exponent (tensorator f g).hom = BraidExponent.strands g * BraidExponent.strands f :=
  rfl

/-- The inverse tensorator is the negative braid of `g` past `f`. -/
@[simp↓]
theorem tensorator_inv_exponent (f : a ⟶ b) (g : c ⟶ d) :
    Hom.exponent (tensorator f g).inv = -(BraidExponent.strands g * BraidExponent.strands f) :=
  rfl

/-- Semistrictness does not make the tensorator an identity: in the one-object semistrict monoidal
2-category of braids modulo exponent sum, the tensorator of two nonempty strand bundles is not an
equality 2-morphism. -/
theorem tensorator_hom_ne_eqToHom (f : a ⟶ b) (g : c ⟶ d) (hf : BraidExponent.strands f ≠ 0)
    (hg : BraidExponent.strands g ≠ 0) (h) : (tensorator f g).hom ≠ eqToHom h := by
  intro he
  have := congr_arg Hom.exponent he
  simp [hf, hg] at this

section Cabling

variable {f g f' g' : a ⟶ b}

/-- 2-morphisms of the one-object bicategory of braids modulo exponent sum with equal endpoints
are heterogeneously equal when their exponents agree. -/
theorem heq_of_exponent_eq (hf : f = f') (hg : g = g') {η : f ⟶ g} {η' : f' ⟶ g'}
    (h : Hom.exponent η = Hom.exponent η') : η ≍ η' := by
  subst hf hg
  exact heq_of_eq (hom_ext h)

/-- Heterogeneously equal 2-morphisms of the one-object bicategory of braids modulo exponent sum
with equal endpoints have the same exponent. -/
theorem exponent_eq_of_heq (hf : f = f') (hg : g = g') {η : f ⟶ g} {η' : f' ⟶ g'}
    (h : η ≍ η') : Hom.exponent η = Hom.exponent η' := by
  subst hf hg
  rw [eq_of_heq h]

/-- The strict 2-functor replacing each strand by `k` parallel strands and multiplying the
exponent of every braid by `c`. -/
def scale (k : ℕ) (c : ℤ) :
    StrictPseudofunctor (MonoidalSingleObj BraidExponent) (MonoidalSingleObj BraidExponent) :=
  .mk'' { obj _ := MonoidalSingleObj.star BraidExponent
          map f := (⟨k * BraidExponent.strands f⟩ : BraidExponent)
          map₂ η := ⟨by rw [Hom.eq η], c * Hom.exponent η⟩
          map₂_id _ := hom_ext (mul_zero c)
          map₂_comp _ _ := hom_ext (mul_add c _ _)
          map_id _ := BraidExponent.ext (mul_zero k)
          map_comp _ _ := BraidExponent.ext (Nat.mul_add k _ _)
          map₂_whisker_left _ _ _ _ := hom_ext (by simp)
          map₂_whisker_right _ _ := hom_ext (by simp) }

@[simp]
theorem scale_map_strands (k : ℕ) (c : ℤ) {a b : MonoidalSingleObj BraidExponent} (f : a ⟶ b) :
    BraidExponent.strands ((scale k c).map f) = k * BraidExponent.strands f :=
  (rfl)

@[simp]
theorem scale_map₂_exponent (k : ℕ) (c : ℤ) {a b : MonoidalSingleObj BraidExponent}
    {f g : a ⟶ b} (η : f ⟶ g) : Hom.exponent ((scale k c).map₂ η) = c * Hom.exponent η :=
  (rfl)

/-- The `k`-cabling of braids modulo exponent sum, replacing each strand by `k` parallel strands,
as a structure-preserving map of semistrict monoidal 2-categories. Each crossing becomes `k ^ 2`
crossings. -/
def cable (k : ℕ) :
    SemistrictMonoidalFunctor (MonoidalSingleObj BraidExponent) (MonoidalSingleObj BraidExponent)
    where
  toStrictPseudofunctor := scale k (k ^ 2)
  obj_tensorObj _ _ := rfl
  obj_tensorUnit := rfl
  map_tensorLeftMap _ _ _ _ := HEq.rfl
  map_tensorRightMap _ _ := HEq.rfl
  map₂_tensorLeftMap₂ _ _ _ _ _ _ := HEq.rfl
  map₂_tensorRightMap₂ _ _ := HEq.rfl
  map₂_tensorator_hom f g := heq_of_exponent_eq (BraidExponent.ext (Nat.mul_add k _ _))
    (BraidExponent.ext (Nat.mul_add k _ _)) (by
      rw [scale_map₂_exponent, tensorator_hom_exponent, tensorator_hom_exponent, scale_map_strands,
        scale_map_strands]
      push_cast
      ring)

@[simp]
theorem cable_toStrictPseudofunctor (k : ℕ) : (cable k).toStrictPseudofunctor = scale k (k ^ 2) :=
  (rfl)

/-- Scaling strands by `k` and exponents by `c` underlies a structure-preserving map of
semistrict monoidal 2-categories exactly when `c = k ^ 2`. For other `c` it commutes with
tensoring by objects but not with the tensorator. -/
theorem exists_toStrictPseudofunctor_eq_scale_iff (k : ℕ) (c : ℤ) :
    (∃ F : SemistrictMonoidalFunctor (MonoidalSingleObj BraidExponent)
      (MonoidalSingleObj BraidExponent), F.toStrictPseudofunctor = scale k c) ↔
      c = (k : ℤ) ^ 2 := by
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun h ↦ ⟨cable k, by rw [cable_toStrictPseudofunctor, h]⟩⟩
  -- Compare the exponents of the two tensorators of a single strand with itself.
  let e : MonoidalSingleObj.star BraidExponent ⟶ MonoidalSingleObj.star BraidExponent :=
    (⟨1⟩ : BraidExponent)
  have h := F.map₂_tensorator_hom e e
  rw [hF] at h
  have := exponent_eq_of_heq (BraidExponent.ext (Nat.mul_add k _ _))
    (BraidExponent.ext (Nat.mul_add k _ _)) h
  rw [scale_map₂_exponent, tensorator_hom_exponent, tensorator_hom_exponent, scale_map_strands]
    at this
  simpa [e, sq] using this

end Cabling

end TauCeti.BraidExponent
