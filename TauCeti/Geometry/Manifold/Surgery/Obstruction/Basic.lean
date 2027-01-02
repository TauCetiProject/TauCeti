/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-!
# The additive presentation of even-dimensional Wall groups

In dimension `2 * q` a surgery kernel over the integers carries a unimodular pairing of
sign `(-1)^q` and a quadratic refinement. In particular, when `q` is odd, the alternating
integral pairing and the mod-two quadratic refinement encode different information.
An isometry must respect both.

`EvenWallGroup.of` takes such a form to its class. The presentation imposes invariance
under isometry, additivity under orthogonal sum and vanishing on the hyperbolic plane.
`EvenWallGroup.lift` and `EvenWallGroup.hom_ext` allow the construction and comparison
of invariants directly on these generators.

See A. Ranicki, *Foundations of algebraic surgery*, §2, and C. T. C. Wall,
*Surgery on Compact Manifolds*, §5.
-/

public section

namespace TauCeti

/-- A free integral surgery kernel in a chosen basis. -/
abbrev WallLattice (rank : ℕ) := Fin rank → ℤ

/-- Values of a quadratic refinement in dimension `2 * q`. For even `q` this is
`ZMod 0`, i.e. the integers, and for odd `q` it is the field of two elements. -/
abbrev WallQuadraticValue (q : ℕ) := ZMod (if Even q then 0 else 2)

/-- Refinements in odd middle dimension have characteristic two. -/
theorem WallQuadraticValue.charP_two {q : ℕ} (hq : Odd q) : CharP (WallQuadraticValue q) 2 := by
  unfold WallQuadraticValue
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr hq)]
  infer_instance

/-- A nonsingular integral quadratic surgery form in dimension `2 * q`. -/
@[ext]
structure EvenWallForm (q : ℕ) where
  /-- Rank of the underlying free module. -/
  rank : ℕ
  /-- Integral intersection pairing. -/
  pairing : LinearMap.BilinForm ℤ (WallLattice rank)
  /-- Quadratic self-intersection. -/
  quadratic : QuadraticMap ℤ (WallLattice rank) (WallQuadraticValue q)
  /-- Interchanging the arguments introduces the middle-dimensional sign. -/
  pairing_symmetry : ∀ x y, pairing x y = (-1 : ℤ) ^ q * pairing y x
  /-- The reduced pairing is the polarization of the refinement. -/
  polar_eq : ∀ x y, QuadraticMap.polar quadratic x y = (pairing x y : WallQuadraticValue q)
  /-- The adjoint identifies the lattice with its integral dual. -/
  unimodular : Function.Bijective pairing

attribute [simp] EvenWallForm.polar_eq

namespace EvenWallForm

variable {q : ℕ} (F G K : EvenWallForm q)

/-- In `WallQuadraticValue q`, the self-pairing of `x` is `μ(x) + (-1)^q μ(x)`,
where `μ` is the quadratic refinement of `F`. -/
theorem diagonal (x : WallLattice F.rank) :
    (F.pairing x x : WallQuadraticValue q) =
      F.quadratic x + ((-1 : ℤ) ^ q : WallQuadraticValue q) * F.quadratic x := by
  rw [← F.polar_eq, QuadraticMap.polar_self, two_nsmul]
  rcases Nat.even_or_odd q with h | h
  · simp [h.neg_one_pow]
  · have := WallQuadraticValue.charP_two h
    simp [CharTwo.neg_one_eq_one]

/-- Unimodularity makes the intersection pairing perfect over the integers. -/
instance : F.pairing.IsPerfPair := .of_bijective _ F.unimodular

/-- Orthogonality for the signed intersection pairing is symmetric. -/
theorem isRefl_pairing : F.pairing.IsRefl := by
  intro x y h
  rw [F.pairing_symmetry y x, h, mul_zero]

/-- In odd middle dimension the integral pairing is alternating. -/
theorem isAlt_pairing (hq : Odd q) : F.pairing.IsAlt := by
  refine LinearMap.isAlt_iff_eq_neg_flip.mpr (LinearMap.ext₂ fun x y ↦ ?_)
  simpa only [hq.neg_one_pow, neg_one_mul, LinearMap.neg_apply, LinearMap.flip_apply] using
    F.pairing_symmetry x y

/-- A vector with vanishing refinement has zero integral self-pairing for either sign. -/
theorem pairing_self_eq_zero_of_quadratic_eq_zero {x : WallLattice F.rank}
    (hx : F.quadratic x = 0) : F.pairing x x = 0 := by
  rcases Nat.even_or_odd q with hq | hq
  · have h : (F.pairing x x : WallQuadraticValue q) = 0 := by simp [F.diagonal, hx]
    simpa [WallQuadraticValue, hq, ZMod.intCast_zmod_eq_zero_iff_dvd] using h
  · exact (F.isAlt_pairing hq).self_eq_zero x

/-- The refinement of a sum has the reduced integral pairing as cross term. -/
theorem quadratic_add (x y : WallLattice F.rank) :
    F.quadratic (x + y) = F.quadratic x + F.quadratic y + F.pairing x y := by
  rw [QuadraticMap.map_add F.quadratic, F.polar_eq]

/-- An isometry of the refinements that preserves the integral pairing. -/
@[ext]
structure Isometry where
  /-- The underlying quadratic isometry. -/
  quadraticIsometry : F.quadratic.IsometryEquiv G.quadratic
  /-- Equality of integral pairings before reduction. -/
  pairing_eq : ∀ x y, G.pairing (quadraticIsometry x) (quadraticIsometry y) = F.pairing x y

attribute [simp ↓] Isometry.pairing_eq

namespace Isometry

/-- The identity isometry of a surgery form. -/
def refl : F.Isometry F :=
  ⟨.refl _, fun _ _ ↦ rfl⟩

@[simp]
theorem refl_quadraticIsometry : (refl F).quadraticIsometry = .refl F.quadratic := (rfl)

variable {F G K}

/-- The inverse of an integral isometry. -/
def symm (e : F.Isometry G) : G.Isometry F where
  quadraticIsometry := e.quadraticIsometry.symm
  pairing_eq x y := by
    rw [← e.pairing_eq]
    simp only [QuadraticMap.IsometryEquiv.apply_symm_apply]

@[simp]
theorem symm_quadraticIsometry (e : F.Isometry G) :
    e.symm.quadraticIsometry = e.quadraticIsometry.symm := (rfl)

/-- Compose integral isometries in the order they are applied. -/
def trans (e : F.Isometry G) (f : G.Isometry K) : F.Isometry K where
  quadraticIsometry := e.quadraticIsometry.trans f.quadraticIsometry
  pairing_eq x y := (f.pairing_eq _ _).trans (e.pairing_eq x y)

@[simp]
theorem trans_quadraticIsometry (e : F.Isometry G) (f : G.Isometry K) :
    (e.trans f).quadraticIsometry = e.quadraticIsometry.trans f.quadraticIsometry := (rfl)

end Isometry

/-- An identification of `K` with the orthogonal sum of `F` and `G`, without fixing a
particular enumeration of the combined basis. -/
@[ext]
structure SumIsometry where
  /-- The identification of the underlying lattices. -/
  toLinearEquiv : (WallLattice F.rank × WallLattice G.rank) ≃ₗ[ℤ] WallLattice K.rank
  /-- Orthogonal decomposition of the integral pairing. -/
  pairing_eq : ∀ x y, K.pairing (toLinearEquiv x) (toLinearEquiv y) =
    F.pairing x.1 y.1 + G.pairing x.2 y.2
  /-- Orthogonal decomposition of the refinement. -/
  quadratic_eq : ∀ x, K.quadratic (toLinearEquiv x) = F.quadratic x.1 + G.quadratic x.2

attribute [simp] SumIsometry.pairing_eq SumIsometry.quadratic_eq

/-- A hyperbolic plane has a basis with vanishing refinements and mutual pairing one. -/
def IsHyperbolicPlane : Prop :=
  ∃ e : WallLattice 2 ≃ₗ[ℤ] WallLattice F.rank,
    (∀ x y, F.pairing (e x) (e y) = x 0 * y 1 + (-1 : ℤ) ^ q * x 1 * y 0) ∧
    (∀ x, F.quadratic (e x) = ((x 0 * x 1 : ℤ) : WallQuadraticValue q))

/-- Characterization of a hyperbolic plane by its integral coordinates. -/
theorem isHyperbolicPlane_iff : F.IsHyperbolicPlane ↔
    ∃ e : WallLattice 2 ≃ₗ[ℤ] WallLattice F.rank,
      (∀ x y, F.pairing (e x) (e y) = x 0 * y 1 + (-1 : ℤ) ^ q * x 1 * y 0) ∧
      (∀ x, F.quadratic (e x) = ((x 0 * x 1 : ℤ) : WallQuadraticValue q)) :=
  (Iff.rfl)

end EvenWallForm

open FreeAddCommGroup in
/-- Relations identifying isometric forms, adding orthogonal summands and killing
hyperbolic planes. -/
def evenWallRelations (q : ℕ) : Set (FreeAddCommGroup (EvenWallForm q)) :=
  {r | (∃ F G : EvenWallForm q, Nonempty (F.Isometry G) ∧ r = of F - of G) ∨
    (∃ F G K : EvenWallForm q, Nonempty (F.SumIsometry G K) ∧ r = of K - (of F + of G)) ∨
    (∃ F : EvenWallForm q, F.IsHyperbolicPlane ∧ r = of F)}

open FreeAddCommGroup in
/-- Membership in the generating set of relations, before taking its additive closure. -/
theorem mem_evenWallRelations_iff {q : ℕ} {r : FreeAddCommGroup (EvenWallForm q)} :
    r ∈ evenWallRelations q ↔
    (∃ F G : EvenWallForm q, Nonempty (F.Isometry G) ∧ r = of F - of G) ∨
    (∃ F G K : EvenWallForm q, Nonempty (F.SumIsometry G K) ∧ r = of K - (of F + of G)) ∨
    (∃ F : EvenWallForm q, F.IsHyperbolicPlane ∧ r = of F) :=
  (Iff.rfl)

/-- The simply connected Wall group in dimension `2 * q`, by generators and relations. -/
abbrev EvenWallGroup (q : ℕ) :=
  FreeAddCommGroup (EvenWallForm q) ⧸ AddSubgroup.closure (evenWallRelations q)

namespace EvenWallGroup

variable {q : ℕ} {F G K : EvenWallForm q} {A : Type*} [AddCommGroup A]

/-- The class of a surgery form. -/
def of (F : EvenWallForm q) : EvenWallGroup q :=
  QuotientAddGroup.mk (FreeAddCommGroup.of F)

@[simp]
theorem mk_of (F : EvenWallForm q) : (FreeAddCommGroup.of F : EvenWallGroup q) = of F :=
  (rfl)

private theorem relation_eq_zero {r : FreeAddCommGroup (EvenWallForm q)}
    (h : r ∈ evenWallRelations q) : (r : EvenWallGroup q) = 0 :=
  (QuotientAddGroup.eq_zero_iff r).mpr (AddSubgroup.subset_closure h)

/-- Isometric forms represent the same class. -/
theorem of_eq_of_isometry (e : F.Isometry G) : of F = of G := by
  apply sub_eq_zero.mp
  exact relation_eq_zero (r := FreeAddCommGroup.of F - FreeAddCommGroup.of G)
    (.inl ⟨F, G, ⟨e⟩, rfl⟩)

/-- The class of an orthogonal sum is the sum of the two classes. -/
theorem of_eq_add_of_sumIsometry (e : F.SumIsometry G K) : of K = of F + of G := by
  apply sub_eq_zero.mp
  exact relation_eq_zero (r := FreeAddCommGroup.of K -
    (FreeAddCommGroup.of F + FreeAddCommGroup.of G)) (.inr (.inl ⟨F, G, K, ⟨e⟩, rfl⟩))

/-- Hyperbolic planes have trivial class. -/
theorem of_eq_zero_of_isHyperbolicPlane (h : F.IsHyperbolicPlane) : of F = 0 :=
  relation_eq_zero (r := FreeAddCommGroup.of F) (.inr (.inr ⟨F, h, rfl⟩))

/-- A homomorphism out of the Wall group is determined by its values on forms. -/
@[ext]
theorem hom_ext {f g : EvenWallGroup q →+ A} (h : ∀ F, f (of F) = g (of F)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAddCommGroup.lift_ext _ _ h)

variable (f : EvenWallForm q → A)
  (hi : ∀ {F G}, EvenWallForm.Isometry F G → f F = f G)
  (hs : ∀ {F G K}, EvenWallForm.SumIsometry F G K → f K = f F + f G)
  (hh : ∀ {F}, EvenWallForm.IsHyperbolicPlane F → f F = 0)

/-- Descend an additive isometry invariant vanishing on hyperbolic planes to the Wall group. -/
def lift : EvenWallGroup q →+ A :=
  QuotientAddGroup.lift _ (FreeAddCommGroup.lift f) <| by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro r (⟨F, G, ⟨e⟩, rfl⟩ | ⟨F, G, K, ⟨e⟩, rfl⟩ | ⟨F, h, rfl⟩)
    · simp [hi e]
    · simp [hs e]
    · simp [hh h]

/-- Evaluation of the descended invariant on a generator. -/
@[simp]
theorem lift_of (F : EvenWallForm q) : lift f @hi @hs @hh (of F) = f F :=
  FreeAddCommGroup.lift_apply_of f F

end EvenWallGroup

end TauCeti
