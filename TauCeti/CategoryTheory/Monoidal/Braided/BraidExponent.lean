/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Tactic.Ring

/-!
# Braids modulo their exponent sum

The category `TauCeti.BraidExponent` has an object for each number of strands and only
endomorphisms, each recorded by an integer exponent; composition and tensor product add exponents,
and the braiding of `m` strands past `n` strands has exponent `m * n`. Sending a braid to its
exponent sum (the number of positive crossings minus the number of negative ones) is compatible
with composition, tensor product and braiding. For fewer than two strands this category has more
endomorphisms than the trivial braid group.

It is a strict braided monoidal category which is not symmetric: braiding `m` strands past `n`
strands and back has exponent `2 * m * n`. Its one-object bicategory is strict, so it supplies
non-symmetric one-object models in which coherence data given by equalities coexists with a
nontrivial braiding.

## References

* E. Artin, *Theory of braids*, Ann. of Math. 48 (1947).
* A. Joyal, R. Street, *Braided tensor categories*, Adv. Math. 102 (1993), §2.
-/

@[expose] public section

namespace TauCeti

open CategoryTheory MonoidalCategory

/-- Braids modulo their exponent sum. An object is a number of strands. -/
@[ext]
structure BraidExponent where
  /-- The number of strands. -/
  strands : ℕ

namespace BraidExponent

/-- A morphism of `BraidExponent`: a braid between equal numbers of strands, recorded by its
exponent sum. -/
@[ext]
structure Hom (m n : BraidExponent) where
  /-- Braids only exist between equal numbers of strands. -/
  eq : m = n
  /-- The exponent sum of the braid. -/
  exponent : ℤ

instance : Category BraidExponent where
  Hom := Hom
  id _ := ⟨rfl, 0⟩
  comp f g := ⟨f.eq.trans g.eq, f.exponent + g.exponent⟩
  id_comp f := Hom.ext (zero_add f.exponent)
  comp_id f := Hom.ext (add_zero f.exponent)
  assoc f g h := Hom.ext (add_assoc f.exponent g.exponent h.exponent)

variable {m n k : BraidExponent}

@[ext]
theorem hom_ext {f g : m ⟶ n} (h : f.exponent = g.exponent) : f = g :=
  Hom.ext h

@[simp]
theorem id_exponent (m : BraidExponent) : Hom.exponent (𝟙 m) = 0 :=
  rfl

@[simp]
theorem comp_exponent (f : m ⟶ n) (g : n ⟶ k) :
    Hom.exponent (f ≫ g) = f.exponent + g.exponent :=
  rfl

@[simp]
theorem eqToHom_exponent (h : m = n) : Hom.exponent (eqToHom h) = 0 := by
  subst h
  rfl

/-- The braid of exponent `e` between equal numbers of strands, as an isomorphism. -/
def isoOfExponent (h : m = n) (e : ℤ) : m ≅ n where
  hom := ⟨h, e⟩
  inv := ⟨h.symm, -e⟩
  hom_inv_id := hom_ext (add_neg_cancel e)
  inv_hom_id := hom_ext (neg_add_cancel e)

@[simp]
theorem isoOfExponent_hom_exponent (h : m = n) (e : ℤ) : Hom.exponent (isoOfExponent h e).hom = e :=
  rfl

@[simp]
theorem isoOfExponent_inv_exponent (h : m = n) (e : ℤ) :
    Hom.exponent (isoOfExponent h e).inv = -e :=
  rfl

instance : MonoidalCategory BraidExponent where
  tensorObj m n := ⟨m.strands + n.strands⟩
  whiskerLeft _ _ _ f := ⟨by rw [f.eq], f.exponent⟩
  whiskerRight f _ := ⟨by rw [f.eq], f.exponent⟩
  tensorHom f g := ⟨by rw [f.eq, g.eq], f.exponent + g.exponent⟩
  tensorUnit := ⟨0⟩
  associator m n k :=
    isoOfExponent (BraidExponent.ext (Nat.add_assoc m.strands n.strands k.strands)) 0
  leftUnitor m := isoOfExponent (BraidExponent.ext (Nat.zero_add m.strands)) 0
  rightUnitor m := isoOfExponent (BraidExponent.ext (Nat.add_zero m.strands)) 0
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (add_add_add_comm _ _ _ _)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := hom_ext (by simp [add_assoc])
  leftUnitor_naturality f := hom_ext (by simp)
  rightUnitor_naturality f := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

@[simp]
theorem tensorObj_strands (m n : BraidExponent) : (m ⊗ n).strands = m.strands + n.strands :=
  rfl

@[simp]
theorem tensorUnit_strands : (𝟙_ BraidExponent).strands = 0 :=
  rfl

@[simp]
theorem whiskerLeft_exponent (m : BraidExponent) (f : n ⟶ k) :
    Hom.exponent (m ◁ f) = f.exponent :=
  rfl

@[simp]
theorem whiskerRight_exponent (f : n ⟶ k) (m : BraidExponent) :
    Hom.exponent (f ▷ m) = f.exponent :=
  rfl

@[simp]
theorem tensorHom_exponent {m' n' : BraidExponent} (f : m ⟶ m') (g : n ⟶ n') :
    Hom.exponent (f ⊗ₘ g) = f.exponent + g.exponent :=
  rfl

@[simp]
theorem associator_hom_exponent (m n k : BraidExponent) : Hom.exponent (α_ m n k).hom = 0 :=
  rfl

@[simp]
theorem associator_inv_exponent (m n k : BraidExponent) : Hom.exponent (α_ m n k).inv = 0 :=
  neg_zero

@[simp]
theorem leftUnitor_hom_exponent (m : BraidExponent) : Hom.exponent (λ_ m).hom = 0 :=
  rfl

@[simp]
theorem rightUnitor_hom_exponent (m : BraidExponent) : Hom.exponent (ρ_ m).hom = 0 :=
  rfl

@[simp]
theorem leftUnitor_inv_exponent (m : BraidExponent) : Hom.exponent (λ_ m).inv = 0 :=
  neg_zero

@[simp]
theorem rightUnitor_inv_exponent (m : BraidExponent) : Hom.exponent (ρ_ m).inv = 0 :=
  neg_zero

/-- The braiding of `m` strands past `n` strands is the positive braid with `m * n` crossings. -/
instance : BraidedCategory BraidExponent where
  braiding m n := isoOfExponent (BraidExponent.ext (Nat.add_comm m.strands n.strands))
    (m.strands * n.strands)
  braiding_naturality_right m n k f := by
    obtain rfl := f.eq
    exact hom_ext (by simp [add_comm])
  braiding_naturality_left f n := by
    obtain rfl := f.eq
    exact hom_ext (by simp [add_comm])
  hexagon_forward m n k := hom_ext (by simp; ring)
  hexagon_reverse m n k := hom_ext (by simp; ring)

@[simp]
theorem braiding_hom_exponent (m n : BraidExponent) :
    Hom.exponent (β_ m n).hom = m.strands * n.strands :=
  rfl

@[simp]
theorem braiding_inv_exponent (m n : BraidExponent) :
    Hom.exponent (β_ m n).inv = -(m.strands * n.strands) :=
  rfl

/-- Braids modulo exponent sum do not form a symmetric monoidal category: braiding one strand
past another and back has exponent `2`, not `0`. -/
theorem braiding_hom_comp_braiding_hom_ne_id :
    (β_ (⟨1⟩ : BraidExponent) ⟨1⟩).hom ≫ (β_ (⟨1⟩ : BraidExponent) ⟨1⟩).hom ≠ 𝟙 _ := by
  intro h
  simpa using congr_arg Hom.exponent h

/-- Equality 2-morphisms of the one-object bicategory are braids of exponent zero. -/
@[simp]
theorem eqToHom_exponent_monoidalSingleObj {a b : MonoidalSingleObj BraidExponent} {f g : a ⟶ b}
    (h : f = g) : Hom.exponent (eqToHom h) = 0 := by
  subst h
  rfl

/-- Vertical composition of 2-morphisms of the one-object bicategory adds exponents. -/
@[simp]
theorem comp_exponent_monoidalSingleObj {a b : MonoidalSingleObj BraidExponent} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) : Hom.exponent (η ≫ θ) = Hom.exponent η + Hom.exponent θ :=
  (rfl)

/-- Left whiskering in the one-object bicategory preserves exponents. -/
@[simp]
theorem whiskerLeft_exponent_monoidalSingleObj {a b c : MonoidalSingleObj BraidExponent}
    (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    Hom.exponent (Bicategory.whiskerLeft f η) = Hom.exponent η :=
  (rfl)

/-- Right whiskering in the one-object bicategory preserves exponents. -/
@[simp]
theorem whiskerRight_exponent_monoidalSingleObj {a b c : MonoidalSingleObj BraidExponent}
    {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    Hom.exponent (Bicategory.whiskerRight η h) = Hom.exponent η :=
  (rfl)

/-- 2-morphisms of the one-object bicategory with equal endpoints are heterogeneously equal
exactly when their exponents agree. -/
theorem heq_iff_exponent_eq {a b : MonoidalSingleObj BraidExponent} {f g f' g' : a ⟶ b}
    (hf : f = f') (hg : g = g') {η : f ⟶ g} {η' : f' ⟶ g'} :
    η ≍ η' ↔ Hom.exponent η = Hom.exponent η' := by
  subst hf hg
  exact heq_iff_eq.trans ⟨congrArg Hom.exponent, hom_ext⟩

private theorem iso_eqToIso_of_exponent_eq_zero
    {a b : MonoidalSingleObj BraidExponent} {f g : a ⟶ b} (e : f ≅ g) (h : f = g)
    (he : Hom.exponent e.hom = 0) : e = eqToIso h :=
  Iso.ext (hom_ext (by simpa using he))

/-- The one-object bicategory of braids modulo exponent sum is strict: the unit and associativity
isomorphisms of the tensor product are braids of exponent zero. -/
instance : Bicategory.Strict (MonoidalSingleObj BraidExponent) where
  id_comp f := BraidExponent.ext (Nat.zero_add (f : BraidExponent).strands)
  comp_id _ := rfl
  assoc f g h := BraidExponent.ext
    (Nat.add_assoc (f : BraidExponent).strands (g : BraidExponent).strands
      (h : BraidExponent).strands)
  -- The bicategory coherence maps are the monoidal ones by definition of MonoidalSingleObj.
  leftUnitor_eqToIso f := iso_eqToIso_of_exponent_eq_zero _ _ (leftUnitor_hom_exponent f)
  rightUnitor_eqToIso f := iso_eqToIso_of_exponent_eq_zero _ _ (rightUnitor_hom_exponent f)
  associator_eqToIso f g h := iso_eqToIso_of_exponent_eq_zero _ _ (associator_hom_exponent f g h)

end BraidExponent

end TauCeti
