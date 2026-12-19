/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.RingQuot

import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# The presented nilHecke algebra

The nilHecke algebra on `n` strands over a commutative ring `R` has commuting dot generators
`x i`, for `i : Fin n`, and crossing generators `d r`, for `r : Fin (n - 1)`. Crossings satisfy
square-zero, distant commutation and braid relations. Our sign convention is
`x r * d r = d r * x (r + 1) + 1` and `d r * x r = x (r + 1) * d r + 1`, so the polynomial
realization sends `d r` to the divided difference `(f - s_r f) / (X r - X (r + 1))`.

We construct the algebra by generators and relations, independently of its polynomial
realization. `NilHeckeAlgebra.lift` and `NilHeckeAlgebra.hom_ext` give its universal property;
`NilHeckeAlgebra.Relations` is the interface for constructing representations. On zero strands
the algebra is the coefficient ring, and on one strand it is the polynomial ring.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke presentation and its polynomial sign convention.
* The quotient construction follows `RingQuot` and the universal-property pattern of
  `TauCeti.TypeAHeckeAlgebra`.
-/

public section

noncomputable section

namespace TauCeti

namespace NilHeckeAlgebra

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The nilHecke relations on the free algebra on dots and crossings. Crossing `r` acts on
positions `r` and `r + 1`, with positions numbered from zero. -/
inductive Rel : FreeAlgebra R (Fin n ⊕ Fin (n - 1)) →
    FreeAlgebra R (Fin n ⊕ Fin (n - 1)) → Prop
  | dots (i j : Fin n) :
      Rel (FreeAlgebra.ι R (.inl i) * FreeAlgebra.ι R (.inl j))
        (FreeAlgebra.ι R (.inl j) * FreeAlgebra.ι R (.inl i))
  | square (r : Fin (n - 1)) :
      Rel (FreeAlgebra.ι R (.inr r) * FreeAlgebra.ι R (.inr r)) 0
  | distant {r s : Fin (n - 1)} (h : (r : ℕ) + 2 ≤ s) :
      Rel (FreeAlgebra.ι R (.inr r) * FreeAlgebra.ι R (.inr s))
        (FreeAlgebra.ι R (.inr s) * FreeAlgebra.ι R (.inr r))
  | braid {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s) :
      Rel (FreeAlgebra.ι R (.inr r) * FreeAlgebra.ι R (.inr s) * FreeAlgebra.ι R (.inr r))
        (FreeAlgebra.ι R (.inr s) * FreeAlgebra.ι R (.inr r) * FreeAlgebra.ι R (.inr s))
  | commute_d_x (r : Fin (n - 1)) (i : Fin n) (h₀ : (i : ℕ) ≠ r)
      (h₁ : (i : ℕ) ≠ r + 1) :
      Rel (FreeAlgebra.ι R (.inr r) * FreeAlgebra.ι R (.inl i))
        (FreeAlgebra.ι R (.inl i) * FreeAlgebra.ι R (.inr r))
  | x_mul_d (r : Fin (n - 1)) :
      Rel (FreeAlgebra.ι R (.inl ⟨r, by omega⟩) * FreeAlgebra.ι R (.inr r))
        (FreeAlgebra.ι R (.inr r) * FreeAlgebra.ι R (.inl ⟨r + 1, by omega⟩) + 1)
  | d_mul_x (r : Fin (n - 1)) :
      Rel (FreeAlgebra.ι R (.inr r) * FreeAlgebra.ι R (.inl ⟨r, by omega⟩))
        (FreeAlgebra.ι R (.inl ⟨r + 1, by omega⟩) * FreeAlgebra.ι R (.inr r) + 1)

end NilHeckeAlgebra

/-- The nilHecke algebra on `n` strands over `R`, presented by its dot and crossing relations. -/
def NilHeckeAlgebra (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  RingQuot (NilHeckeAlgebra.Rel R n)

instance (R : Type*) [CommRing R] (n : ℕ) : Ring (NilHeckeAlgebra R n) :=
  inferInstanceAs (Ring (RingQuot (NilHeckeAlgebra.Rel R n)))

instance (R : Type*) [CommRing R] (n : ℕ) : Algebra R (NilHeckeAlgebra R n) :=
  inferInstanceAs (Algebra R (RingQuot (NilHeckeAlgebra.Rel R n)))

namespace NilHeckeAlgebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The quotient map from the free algebra on the dot and crossing generators. -/
def mkAlgHom : FreeAlgebra R (Fin n ⊕ Fin (n - 1)) →ₐ[R] NilHeckeAlgebra R n :=
  RingQuot.mkAlgHom R (Rel R n)

/-- The dot on strand `i`. -/
def x (i : Fin n) : NilHeckeAlgebra R n := mkAlgHom (FreeAlgebra.ι R (.inl i))

/-- The crossing of strands `r` and `r + 1`, with the divided-difference sign convention. -/
def d (r : Fin (n - 1)) : NilHeckeAlgebra R n := mkAlgHom (FreeAlgebra.ι R (.inr r))

@[simp]
theorem mkAlgHom_ι_inl (i : Fin n) : mkAlgHom (FreeAlgebra.ι R (.inl i)) = x (R := R) i :=
  (rfl)

@[simp]
theorem mkAlgHom_ι_inr (r : Fin (n - 1)) : mkAlgHom (FreeAlgebra.ι R (.inr r)) = d (R := R) r :=
  (rfl)

/-- Every nilHecke element has a representative in the free algebra. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom (R := R) (n := n)) :=
  RingQuot.mkAlgHom_surjective R _

/-- Defining relations become equalities in the presented algebra. -/
theorem mkAlgHom_rel {a b : FreeAlgebra R (Fin n ⊕ Fin (n - 1))} (h : Rel R n a b) :
    mkAlgHom a = mkAlgHom b := RingQuot.mkAlgHom_rel R h

/-- The dot generators commute. -/
theorem commute_x (i j : Fin n) : Commute (x (R := R) i) (x j) := by
  simpa only [commute_iff_eq, map_mul, mkAlgHom_ι_inl] using
    mkAlgHom_rel (Rel.dots (R := R) i j)

/-- Each crossing squares to zero. -/
@[simp]
theorem d_mul_self (r : Fin (n - 1)) : d (R := R) r * d r = 0 := by
  simpa only [map_mul, map_zero, mkAlgHom_ι_inr] using
    mkAlgHom_rel (Rel.square (R := R) r)

/-- Crossings on disjoint pairs of strands commute. -/
theorem commute_d {r s : Fin (n - 1)} (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    Commute (d (R := R) r) (d s) := by
  rcases h with h | h
  · simpa only [commute_iff_eq, map_mul, mkAlgHom_ι_inr] using
      mkAlgHom_rel (Rel.distant (R := R) h)
  · simpa only [commute_iff_eq, map_mul, mkAlgHom_ι_inr] using
      (mkAlgHom_rel (Rel.distant (R := R) h)).symm

/-- Crossings on adjacent pairs of strands satisfy the braid relation. -/
theorem d_braid {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r) :
    d (R := R) r * d s * d r = d s * d r * d s := by
  rcases h with h | h
  · simpa only [map_mul, mkAlgHom_ι_inr] using
      mkAlgHom_rel (Rel.braid (R := R) h)
  · simpa only [map_mul, mkAlgHom_ι_inr] using
      (mkAlgHom_rel (Rel.braid (R := R) h)).symm

/-- A crossing commutes with dots on the other strands. -/
theorem commute_d_x (r : Fin (n - 1)) (i : Fin n) (h₀ : (i : ℕ) ≠ r)
    (h₁ : (i : ℕ) ≠ r + 1) : Commute (d (R := R) r) (x i) := by
  simpa only [commute_iff_eq, map_mul, mkAlgHom_ι_inl, mkAlgHom_ι_inr] using
    mkAlgHom_rel (Rel.commute_d_x (R := R) r i h₀ h₁)

/-- Moving the left dot down through a crossing produces the identity term. -/
theorem x_mul_d (r : Fin (n - 1)) :
    x (R := R) ⟨r, by omega⟩ * d r = d r * x ⟨r + 1, by omega⟩ + 1 := by
  simpa only [map_mul, map_add, map_one, mkAlgHom_ι_inl, mkAlgHom_ι_inr] using
    mkAlgHom_rel (Rel.x_mul_d (R := R) r)

/-- Moving the left dot up through a crossing produces the identity term. -/
theorem d_mul_x (r : Fin (n - 1)) :
    d (R := R) r * x ⟨r, by omega⟩ = x ⟨r + 1, by omega⟩ * d r + 1 := by
  simpa only [map_mul, map_add, map_one, mkAlgHom_ι_inl, mkAlgHom_ι_inr] using
    mkAlgHom_rel (Rel.d_mul_x (R := R) r)

section UniversalProperty

variable {A : Type*} [Semiring A]

/-- Families of dots and crossings satisfying the nilHecke relations. These are precisely the
families that extend to a representation of the presented algebra. -/
structure Relations (X : Fin n → A) (D : Fin (n - 1) → A) : Prop where
  /-- Dots commute. -/
  dots : ∀ i j, Commute (X i) (X j)
  /-- Crossings square to zero. -/
  square : ∀ r, D r * D r = 0
  /-- Distant crossings commute. -/
  distant : ∀ {r s : Fin (n - 1)}, (r : ℕ) + 2 ≤ s → Commute (D r) (D s)
  /-- Adjacent crossings satisfy the braid relation. -/
  braid : ∀ {r s : Fin (n - 1)}, (r : ℕ) + 1 = s → D r * D s * D r = D s * D r * D s
  /-- Crossings commute with dots outside their two strands. -/
  commute_d_x : ∀ (r : Fin (n - 1)) (i : Fin n), (i : ℕ) ≠ r → (i : ℕ) ≠ r + 1 → Commute (D r) (X i)
  /-- The first dot-crossing relation. -/
  x_mul_d : ∀ (r : Fin (n - 1)), X ⟨r, by omega⟩ * D r = D r * X ⟨r + 1, by omega⟩ + 1
  /-- The second dot-crossing relation. -/
  d_mul_x : ∀ (r : Fin (n - 1)), D r * X ⟨r, by omega⟩ = X ⟨r + 1, by omega⟩ * D r + 1

/-- With at most one strand, commuting dots satisfy all nilHecke relations. -/
theorem Relations.of_le_one {X : Fin n → A} {D : Fin (n - 1) → A}
    (hn : n ≤ 1) (hX : ∀ i j, Commute (X i) (X j)) : Relations X D := by
  have hempty : Fin (n - 1) → False := fun r ↦ by have := r.isLt; omega
  exact
    { dots := hX
      square := fun r ↦ (hempty r).elim
      distant := fun {r} ↦ (hempty r).elim
      braid := fun {r} ↦ (hempty r).elim
      commute_d_x := fun r ↦ (hempty r).elim
      x_mul_d := fun r ↦ (hempty r).elim
      d_mul_x := fun r ↦ (hempty r).elim }

/-- The canonical generators satisfy the nilHecke relations. -/
theorem relations : Relations (x (R := R) (n := n)) d where
  dots := commute_x
  square := d_mul_self
  distant h := commute_d (.inl h)
  braid h := d_braid (.inl h)
  commute_d_x := commute_d_x
  x_mul_d := x_mul_d
  d_mul_x := d_mul_x

variable [Algebra R A] {X : Fin n → A} {D : Fin (n - 1) → A}

/-- The universal map taking the generators to a family satisfying the nilHecke relations. -/
def lift (X : Fin n → A) (D : Fin (n - 1) → A) (h : Relations X D) :
    NilHeckeAlgebra R n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim X D), by
    intro a b hab
    cases hab with
    | dots i j => simpa using (h.dots i j).eq
    | square r => simpa using h.square r
    | distant hr => simpa using (h.distant hr).eq
    | braid hr => simpa using h.braid hr
    | commute_d_x r i h₀ h₁ => simpa using (h.commute_d_x r i h₀ h₁).eq
    | x_mul_d r => simpa using h.x_mul_d r
    | d_mul_x r => simpa using h.d_mul_x r⟩

/-- The universal map takes each dot to its specified value. -/
@[simp]
theorem lift_x (h : Relations X D) (i : Fin n) : lift X D h (x (R := R) i) = X i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The universal map takes each crossing to its specified value. -/
@[simp]
theorem lift_d (h : Relations X D) (r : Fin (n - 1)) : lift X D h (d (R := R) r) = D r :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Algebra maps out of the nilHecke algebra are determined by their values on dots and
crossings. -/
@[ext high]
theorem hom_ext {f g : NilHeckeAlgebra R n →ₐ[R] A}
    (hx : ∀ i, f (x i) = g (x i)) (hd : ∀ r, f (d r) = g (d r)) : f = g :=
  RingQuot.ringQuot_ext' R f g <| FreeAlgebra.hom_ext <| funext <| Sum.rec hx hd

omit [Algebra R A] in
/-- Ring maps out of the nilHecke algebra are determined by their values on coefficients,
dots and crossings. Unlike `hom_ext`, the maps need not preserve a fixed scalar action. -/
@[ext high]
theorem ringHom_ext {f g : NilHeckeAlgebra R n →+* A}
    (hR : ∀ a, f (algebraMap R _ a) = g (algebraMap R _ a))
    (hx : ∀ i, f (x i) = g (x i)) (hd : ∀ r, f (d r) = g (d r)) : f = g := by
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := mkAlgHom_surjective z
  induction a using FreeAlgebra.induction with
  | grade0 a => simpa only [AlgHom.commutes] using hR a
  | grade1 i => cases i with
    | inl i => exact hx i
    | inr r => exact hd r
  | mul a b ha hb => simpa only [map_mul] using congrArg₂ (· * ·) ha hb
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb

/-- The universal map is the unique algebra map with the specified generator values. -/
theorem lift_unique (h : Relations X D) (f : NilHeckeAlgebra R n →ₐ[R] A)
    (hx : ∀ i, f (x i) = X i) (hd : ∀ r, f (d r) = D r) : f = lift X D h :=
  hom_ext (fun i ↦ (hx i).trans (lift_x h i).symm)
    (fun r ↦ (hd r).trans (lift_d h r).symm)

/-- Taking the images of dots and crossings under a ring homomorphism preserves all relations. -/
theorem Relations.map (h : Relations X D) {B : Type*} [Semiring B]
    (f : A →+* B) : Relations (fun i ↦ f (X i)) (fun r ↦ f (D r)) where
  dots i j := (h.dots i j).map f
  square r := by simpa using congrArg f (h.square r)
  distant hr := (h.distant hr).map f
  braid hr := by simpa using congrArg f (h.braid hr)
  commute_d_x r i h₀ h₁ := (h.commute_d_x r i h₀ h₁).map f
  x_mul_d r := by simpa using congrArg f (h.x_mul_d r)
  d_mul_x r := by simpa using congrArg f (h.d_mul_x r)

/-- Every map is the universal map for its generator images. -/
theorem lift_comp_x_comp_d (f : NilHeckeAlgebra R n →ₐ[R] A) :
    lift (fun i ↦ f (x i)) (fun r ↦ f (d r)) (relations.map f.toRingHom) = f :=
  (lift_unique _ f (fun _ ↦ rfl) (fun _ ↦ rfl)).symm

end UniversalProperty

/-- Dots and crossings generate the presented algebra. -/
theorem adjoin_range_x_union_range_d :
    Algebra.adjoin R (Set.range (x (R := R) (n := n)) ∪ Set.range d) = ⊤ := by
  have hgen : Sum.elim (x (R := R) (n := n)) d =
      mkAlgHom ∘ FreeAlgebra.ι R := by
    funext i
    cases i <;> simp
  rw [← Set.Sum.elim_range, hgen, Set.range_comp,
    Algebra.adjoin_image_eq_range _ (FreeAlgebra.adjoin_range_ι R _)]
  exact (AlgHom.range_eq_top _).mpr mkAlgHom_surjective

/-- The image of a nilHecke element lies in the subalgebra generated by the images of its
dot and crossing generators. -/
theorem map_mem_adjoin_image {A : Type*} [Semiring A] [Algebra R A]
    (z : NilHeckeAlgebra R n) (f : NilHeckeAlgebra R n →ₐ[R] A) :
    f z ∈ Algebra.adjoin R (f '' (Set.range x ∪ Set.range d)) := by
  rw [_root_.Algebra.adjoin_image_eq_range _ adjoin_range_x_union_range_d]
  exact f.mem_range_self z

section Small

variable (R)

/-- The algebra map from the zero-strand nilHecke algebra to its coefficient ring. -/
def zeroStrandAlgHom : NilHeckeAlgebra R 0 →ₐ[R] R :=
  lift Fin.elim0 Fin.elim0 (Relations.of_le_one (by decide) (fun i ↦ Fin.elim0 i))

/-- The nilHecke algebra on zero strands is the coefficient ring. -/
def zeroStrandAlgEquiv : NilHeckeAlgebra R 0 ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (zeroStrandAlgHom R) (Algebra.ofId R _)
    (by ext) (hom_ext (fun i ↦ Fin.elim0 i) (fun r ↦ Fin.elim0 r))

/-- The algebra map sending the unique dot to the polynomial variable. -/
def oneStrandAlgHom : NilHeckeAlgebra R 1 →ₐ[R] Polynomial R :=
  lift (fun _ ↦ Polynomial.X) Fin.elim0
    (Relations.of_le_one (by decide) (fun _ _ ↦ Commute.refl _))

/-- The unique dot maps to the polynomial variable. -/
@[simp]
theorem oneStrandAlgHom_x (i : Fin 1) : oneStrandAlgHom R (x i) = Polynomial.X :=
  lift_x _ i

/-- The nilHecke algebra on one strand is the polynomial ring, with its dot mapping to `X`. -/
def oneStrandAlgEquiv : NilHeckeAlgebra R 1 ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom (oneStrandAlgHom R) (Polynomial.aeval (x 0))
    (Polynomial.algHom_ext (by simp))
    (hom_ext (fun i ↦ by have : i = 0 := Subsingleton.elim _ _; subst i; simp)
      (fun r ↦ Fin.elim0 r))

/-- The unique dot corresponds to the polynomial variable. -/
@[simp]
theorem oneStrandAlgEquiv_x (i : Fin 1) : oneStrandAlgEquiv R (x i) = Polynomial.X := by
  simpa only [oneStrandAlgEquiv, AlgEquiv.ofAlgHom_apply] using oneStrandAlgHom_x R i

/-- The inverse identification sends the polynomial variable to the unique dot. -/
@[simp]
theorem oneStrandAlgEquiv_symm_X : (oneStrandAlgEquiv R).symm Polynomial.X = x 0 := by
  simp only [oneStrandAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, Polynomial.aeval_X]

end Small

end NilHeckeAlgebra

end TauCeti
