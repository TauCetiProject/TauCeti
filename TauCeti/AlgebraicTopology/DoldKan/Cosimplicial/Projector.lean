/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex

/-!
# The Dold–Kan projector of a cosimplicial object

For a simplicial object in a preadditive category, Mathlib constructs the idempotent endomorphism
`AlgebraicTopology.DoldKan.PInfty` of the alternating face map complex. It is homotopic to the
identity and it kills the degenerate simplices.

This file gives the cosimplicial counterpart. A cosimplicial object `X` of a preadditive category
`C` is a simplicial object of `Cᵒᵖ`, and the differential of the alternating coface map complex
of `X` is the opposite of the differential of the alternating face map complex of that simplicial
object (Mathlib's `AlgebraicTopology.AlternatingCofaceMapComplex.d_eq_unop_d`). Taking the
opposite of Mathlib's projector therefore gives an endomorphism
`AlgebraicTopology.AlternatingCofaceMapComplex.PInfty X` of the alternating coface map complex
of `X`. It is an idempotent cochain map, homotopic to the identity. Its values are
killed by every codegeneracy, and it fixes whatever every codegeneracy kills. For a cosimplicial
module, its image in each degree is thus the submodule of normalized cochains, the intersection of
the kernels of the codegeneracies, and the homotopy shows that the normalized cochains compute the
same cohomology as all cochains.

## Main declarations

* `AlgebraicTopology.AlternatingCofaceMapComplex.PInfty`: the projector, as a cochain map.
* `AlgebraicTopology.AlternatingCofaceMapComplex.PInfty_f_comp_σ`: the codegeneracies vanish on
  its values.
* `AlgebraicTopology.AlternatingCofaceMapComplex.comp_PInfty_f_eq_self_iff`: a morphism into a
  term of positive degree is fixed by the projector exactly when every codegeneracy kills it.
* `AlgebraicTopology.AlternatingCofaceMapComplex.homotopyPInftyToId`: the projector is homotopic
  to the identity.

## References

* Mathlib's `AlgebraicTopology.DoldKan.PInfty` and the files of
  `Mathlib.AlgebraicTopology.DoldKan` (Joël Riou), which this file dualizes.
* C. A. Weibel, *An Introduction to Homological Algebra*, Section 8.3, for normalized complexes.
-/

public noncomputable section

open CategoryTheory Category Opposite

open scoped Simplicial

namespace AlgebraicTopology.AlternatingCofaceMapComplex

variable {C : Type*} [Category* C] [Preadditive C]

/-- A cosimplicial object of `C`, as a simplicial object of `Cᵒᵖ`. This is the simplicial object
in terms of which Mathlib's `AlgebraicTopology.AlternatingCofaceMapComplex.d_eq_unop_d` expresses
the differential of the alternating coface map complex. -/
private abbrev opSimplicial (X : CosimplicialObject C) : SimplicialObject Cᵒᵖ :=
  (cosimplicialSimplicialEquiv C).functor.obj (op X)

variable (X : CosimplicialObject C)

/-- The differential of the alternating coface map complex of `X` is the opposite of the
differential of the alternating face map complex of `X`, seen as a simplicial object of `Cᵒᵖ`. -/
private lemma op_obj_d (n : ℕ) :
    (((alternatingCofaceMapComplex C).obj X).d n (n + 1)).op =
      ((alternatingFaceMapComplex Cᵒᵖ).obj (opSimplicial X)).d (n + 1) n := by
  rw [alternatingCofaceMapComplex_obj_d, d_eq_unop_d, alternatingFaceMapComplex_obj_d]
  -- Both sides are now the opposite of the differential `AlternatingFaceMapComplex.objD` of a
  -- simplicial object of `Cᵒᵖ`: the one `d_eq_unop_d` builds from `X` on the left and
  -- `opSimplicial X` on the right, which is that simplicial object by definition.
  rfl

/-- The components of the projector, with the terms of the alternating coface map complex as
source and target, so that composites with them are type correct without unfolding. -/
private def pInftyF (n : ℕ) :
    ((alternatingCofaceMapComplex C).obj X).X n ⟶ ((alternatingCofaceMapComplex C).obj X).X n :=
  ((DoldKan.PInfty (X := opSimplicial X)).f n).unop

/-- The Dold–Kan projector of a cosimplicial object `X` of a preadditive category: the
endomorphism of the alternating coface map complex of `X` that is, in each degree, the opposite
of Mathlib's `AlgebraicTopology.DoldKan.PInfty` for `X` seen as a simplicial object of the
opposite category. -/
def PInfty : (alternatingCofaceMapComplex C).obj X ⟶ (alternatingCofaceMapComplex C).obj X where
  f := pInftyF X
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    apply Quiver.Hom.op_inj
    rw [op_comp, op_comp, op_obj_d]
    exact ((DoldKan.PInfty (X := opSimplicial X)).comm (i + 1) i).symm

/-- The projector is the identity in degree zero. -/
@[simp]
theorem PInfty_f_zero : (PInfty X).f 0 = 𝟙 _ :=
  Quiver.Hom.op_inj (DoldKan.PInfty_f_0 (X := opSimplicial X))

/-- The projector is idempotent in each degree. -/
@[reassoc (attr := simp)]
theorem PInfty_f_idem (n : ℕ) : (PInfty X).f n ≫ (PInfty X).f n = (PInfty X).f n :=
  Quiver.Hom.op_inj (DoldKan.PInfty_f_idem (X := opSimplicial X) n)

/-- The projector is idempotent. -/
@[reassoc (attr := simp)]
theorem PInfty_idem : PInfty X ≫ PInfty X = PInfty X := by
  ext n
  exact PInfty_f_idem X n

/-- Every codegeneracy vanishes on the values of the projector. -/
@[reassoc, simp]
theorem PInfty_f_comp_σ {n : ℕ} (i : Fin (n + 1)) : (PInfty X).f (n + 1) ≫ X.σ i = 0 :=
  Quiver.Hom.op_inj (DoldKan.σ_comp_PInfty (opSimplicial X) i)

/-- The projector fixes a morphism into a term of positive degree that every codegeneracy
kills. -/
theorem comp_PInfty_f_eq_self {Z : C} {n : ℕ} {φ : Z ⟶ X.obj ⦋n + 1⦌}
    (hφ : ∀ i : Fin (n + 1), φ ≫ X.σ i = 0) : φ ≫ (PInfty X).f (n + 1) = φ := by
  -- In the opposite category `φ` vanishes on degeneracies, so the complementary projector
  -- `QInfty`, a sum of morphisms ending with a degeneracy, kills it.
  have h : ∀ ψ : (opSimplicial X) _⦋n + 1⦌ ⟶ op Z, DoldKan.DegeneraciesVanish ψ →
      (DoldKan.PInfty (X := opSimplicial X)).f (n + 1) ≫ ψ = ψ := fun ψ hψ ↦ by
    have hPQ := congrArg (· ≫ ψ) (DoldKan.PInfty_f_add_QInfty_f (X := opSimplicial X) (n + 1))
    rwa [Preadditive.add_comp, (DoldKan.degeneraciesVanish_iff_QInfty_f_comp ψ).1 hψ, add_zero,
      id_comp] at hPQ
  exact Quiver.Hom.op_inj
    (h φ.op ((DoldKan.degeneraciesVanish_succ_iff _).2 fun i ↦ congrArg Quiver.Hom.op (hφ i)))

/-- A morphism into a term of positive degree is fixed by the projector exactly when every
codegeneracy kills it. -/
theorem comp_PInfty_f_eq_self_iff {Z : C} {n : ℕ} {φ : Z ⟶ X.obj ⦋n + 1⦌} :
    φ ≫ (PInfty X).f (n + 1) = φ ↔ ∀ i : Fin (n + 1), φ ≫ X.σ i = 0 :=
  ⟨fun h i ↦ (congrArg (· ≫ X.σ i) h).symm.trans
    ((assoc φ _ _).trans ((congrArg (φ ≫ ·) (PInfty_f_comp_σ X i)).trans Limits.comp_zero)),
    comp_PInfty_f_eq_self X⟩

variable {X} in
/-- The projector is natural in the cosimplicial object. -/
@[reassoc]
theorem PInfty_f_naturality {Y : CosimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    f.app ⦋n⦌ ≫ (PInfty Y).f n = (PInfty X).f n ≫ f.app ⦋n⦌ :=
  Quiver.Hom.op_inj
    (DoldKan.PInfty_f_naturality n ((cosimplicialSimplicialEquiv C).functor.map f.op)).symm

variable {X} in
/-- The projector commutes with the cochain map induced by a morphism of cosimplicial objects. -/
@[reassoc]
theorem map_comp_PInfty {Y : CosimplicialObject C} (f : X ⟶ Y) :
    (alternatingCofaceMapComplex C).map f ≫ PInfty Y =
      PInfty X ≫ (alternatingCofaceMapComplex C).map f := by
  ext n
  exact PInfty_f_naturality f n

/-- The components of the homotopy between the projector and the identity, with the terms of the
alternating coface map complex as source and target. -/
private def homotopyHom (i j : ℕ) :
    ((alternatingCofaceMapComplex C).obj X).X i ⟶ ((alternatingCofaceMapComplex C).obj X).X j :=
  ((DoldKan.homotopyPInftyToId (opSimplicial X)).hom j i).unop

/-- The Dold–Kan projector of a cosimplicial object is homotopic to the identity: the opposite of
Mathlib's `AlgebraicTopology.DoldKan.homotopyPInftyToId`. -/
def homotopyPInftyToId : Homotopy (PInfty X) (𝟙 ((alternatingCofaceMapComplex C).obj X)) where
  hom := homotopyHom X
  zero i j hij :=
    congrArg Quiver.Hom.unop ((DoldKan.homotopyPInftyToId (opSimplicial X)).zero j i hij)
  comm n := by
    apply Quiver.Hom.op_inj
    have h := (DoldKan.homotopyPInftyToId (opSimplicial X)).comm n
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at h
      rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex, add_zero, op_add,
        op_comp, op_obj_d]
      exact h
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, add_comm (_ ≫ _)] at h
      rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex, op_add, op_add,
        op_comp, op_comp, op_obj_d, op_obj_d]
      exact h

end AlgebraicTopology.AlternatingCofaceMapComplex
