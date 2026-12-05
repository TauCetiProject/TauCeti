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
is a strict 2-functor `TauCeti.BraidExponent.scale k c`. For every `c` it commutes with left and
right tensoring by the object (`TauCeti.BraidExponent.tensorLeft_comp_scale` and
`TauCeti.BraidExponent.tensorRight_comp_scale`), and with a single object it preserves the tensor
product of objects and its unit. It preserves the tensorator, and so is a structure-preserving
map of semistrict monoidal 2-categories, exactly when `c = k ^ 2`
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

/-- For every `c`, `scale k c` intertwines left tensoring by `s` with left tensoring by its
image: tensoring by an object is the identity of the one-object bicategory. -/
theorem tensorLeft_comp_scale (k : ℕ) (c : ℤ) (s : MonoidalSingleObj BraidExponent) :
    (tensorLeft s).comp (scale k c) = (scale k c).comp (tensorLeft ((scale k c).obj s)) :=
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- For every `c`, `scale k c` intertwines right tensoring by `t` with right tensoring by its
image: tensoring by an object is the identity of the one-object bicategory. -/
theorem tensorRight_comp_scale (k : ℕ) (c : ℤ) (t : MonoidalSingleObj BraidExponent) :
    (tensorRight t).comp (scale k c) = (scale k c).comp (tensorRight ((scale k c).obj t)) :=
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- `scale k c` preserves the tensorator of `f` and `g` exactly when multiplying its exponent by
`c` agrees with multiplying it by `k ^ 2`, the effect of scaling both strand bundles by `k`. -/
theorem scale_map₂_tensorator_hom_heq_iff (k : ℕ) (c : ℤ)
    {a b a' b' : MonoidalSingleObj BraidExponent} (f : a ⟶ b) (g : a' ⟶ b') :
    (scale k c).map₂ (tensorator f g).hom ≍
        (tensorator ((scale k c).map f) ((scale k c).map g)).hom ↔
      c * (BraidExponent.strands g * BraidExponent.strands f) =
        (k : ℤ) ^ 2 * (BraidExponent.strands g * BraidExponent.strands f) := by
  refine (heq_iff_exponent_eq (BraidExponent.ext (Nat.mul_add k _ _))
    (BraidExponent.ext (Nat.mul_add k _ _))).trans ?_
  simp only [scale_map₂_exponent, tensorator_hom_exponent, scale_map_strands]
  push_cast
  rw [mul_mul_mul_comm, ← sq]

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
  map₂_tensorator_hom f g := (scale_map₂_tensorator_hom_heq_iff k _ f g).2 rfl

@[simp]
theorem cable_toStrictPseudofunctor (k : ℕ) : (cable k).toStrictPseudofunctor = scale k (k ^ 2) :=
  (rfl)

/-- Scaling strands by `k` and exponents by `c` underlies a structure-preserving map of
semistrict monoidal 2-categories exactly when `c = k ^ 2`. For other `c` it still commutes with
tensoring by objects (`tensorLeft_comp_scale` and `tensorRight_comp_scale`), but not with the
tensorator. -/
theorem exists_toStrictPseudofunctor_eq_scale_iff (k : ℕ) (c : ℤ) :
    (∃ F : SemistrictMonoidalFunctor (MonoidalSingleObj BraidExponent)
      (MonoidalSingleObj BraidExponent), F.toStrictPseudofunctor = scale k c) ↔
      c = (k : ℤ) ^ 2 := by
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun h ↦ ⟨cable k, by rw [cable_toStrictPseudofunctor, h]⟩⟩
  -- Compare the exponents of the two tensorators of a single strand with itself.
  let e : MonoidalSingleObj.star BraidExponent ⟶ MonoidalSingleObj.star BraidExponent :=
    (⟨1⟩ : BraidExponent)
  have h := F.map₂_tensorator_hom e e
  rw [hF, scale_map₂_tensorator_hom_heq_iff] at h
  simpa [e] using h

end Cabling

end TauCeti.BraidExponent
