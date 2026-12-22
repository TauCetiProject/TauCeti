/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Radical.Quotient.Basic
public import TauCeti.RingTheory.LocalRing.Residue
-- Non-public: the dimension theory of a module over a division ring, and the left-right symmetry
-- of the Jacobson radical, are used only inside proofs; the statements below mention only
-- `Module.rank` and Mathlib's `Ring.jacobson` of an opposite ring.
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# The irreducible morphisms as a bimodule over the residue rings

`TauCeti.irreducibleMorphismSpace k X Y` is the quotient `rad(X, Y) / rad²(X, Y)`, whose nonzero
classes between objects with local endomorphism rings are the irreducible morphisms `X ⟶ Y`. It
carries more structure than the `k`-module structure it is built with: composing on the left with
an endomorphism of `X` and on the right with one of `Y` preserves the radical and its square, and
an endomorphism lying in `rad(End X)` or `rad(End Y)` pushes a radical morphism into `rad²`. So the
two actions descend to the residue rings `End X ⧸ rad(End X)` and `End Y ⧸ rad(End Y)`, and this
file builds them.

Between objects with local endomorphism rings both residue rings are **division** rings
(`TauCeti.IsLocalRing.instDivisionRingQuotientJacobson`), so the space of irreducible morphisms has
a rank over each of them. These are two genuinely different invariants of it, and neither is the
`k`-dimension computed in `TauCeti/CategoryTheory/Preadditive/Radical/Quotient/Basic.lean`: all
three agree when the two residue division rings are `k` itself, as happens for instance over an
algebraically closed `k` when the two endomorphism algebras are finite-dimensional over it, and
also, vacuously, whenever `Irr(X, Y)` vanishes. The textbook convention recalled in the references
below puts a single arrow `X → Y` in a *valued* Auslander-Reiten quiver exactly when `Irr(X, Y)` is
nonzero and takes the pair of these two ranks as the valuation of that arrow; nothing is proved
here about the value of either rank. What is proved is their positivity: each of the two ranks is
positive exactly when an irreducible morphism `X ⟶ Y` exists.

The left action is antimultiplicative — `(a₁ ≫ a₂) ≫ f` is `a₁` applied after `a₂` — so it is
recorded as an action of `(End X)ᵐᵒᵖ`, and it descends to `(End X)ᵐᵒᵖ ⧸ rad((End X)ᵐᵒᵖ)`, which is
again a division ring because the opposite of a local ring is local
(`IsLocalRing.instMulOpposite`).

## Main definitions

* `TauCeti.irreducibleMorphismPostcomp` and `TauCeti.irreducibleMorphismPrecomp`: composing with an
  endomorphism of the target, resp. of the source, as a `k`-linear endomorphism of the space of
  irreducible morphisms.
* `TauCeti.irreducibleMorphismPostcompHom` and `TauCeti.irreducibleMorphismPrecompHom`: those two
  operations as ring homomorphisms out of `End Y` and out of `(End X)ᵐᵒᵖ`.
* `TauCeti.irreducibleMorphismResiduePostcompHom` and
  `TauCeti.irreducibleMorphismResiduePrecompHom`: their descents to the residue rings, and the
  module structures `TauCeti.instModuleResiduePostcomp` and `TauCeti.instModuleResiduePrecomp`
  they induce.

## Main results

* `TauCeti.irreducibleMorphismPostcomp_eq_zero_of_mem_jacobson` and
  `TauCeti.irreducibleMorphismPrecomp_eq_zero_of_mem_jacobson`: a radical endomorphism of either
  end acts by zero, which is what lets the two actions descend.
* `TauCeti.instSMulCommClassResidue`: **the two actions commute**, so the space of irreducible
  morphisms is a genuine bimodule; `TauCeti.instSMulCommClassResiduePostcomp` and
  `TauCeti.instSMulCommClassResiduePrecomp` record that each of them commutes with the base
  scalars.
* `TauCeti.irreducibleMorphismSpace_residue_smul_eq` and
  `TauCeti.irreducibleMorphismSpace_residueOp_smul_eq`: the two residue actions are postcomposition
  and precomposition by a representative, on every element of the space.
* `TauCeti.residue_smul_irreducibleMorphismMk_eq_irreducibleMorphismMk_iff` and
  `TauCeti.residueOp_smul_irreducibleMorphismMk_eq_irreducibleMorphismMk_iff`: a residue class
  sends the class of `f` to the class of `u` exactly when the corresponding composite with `f`
  differs from `u` by an element of the square of the radical.
* `TauCeti.instIsScalarTowerResiduePostcomp` and `TauCeti.instIsScalarTowerResiduePrecomp`: over
  a commutative base ring `k`, both residue actions are compatible with the scalars of `k`, so
  `k → End Y / rad(End Y) → Irr(X, Y)` and its mirror image are scalar towers. This is what
  compares dimensions over the residue rings with dimensions over `k`
  (`TauCeti/CategoryTheory/Preadditive/Radical/Valuation.lean`).
* `TauCeti.rank_irreducibleMorphismSpace_pos_iff`: **the target-side rank is positive exactly
  when an irreducible morphism exists** — the rank of the space of irreducible morphisms over the
  residue division ring of the target is positive exactly when there is an irreducible morphism
  `X ⟶ Y`.
* `TauCeti.rank_irreducibleMorphismSpace_op_pos_iff`: the same criterion for the source-side rank.
  The two theorems record the same positivity condition on two ranks that need not be equal, not
  an equality of ranks.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), V.7 and VII.1, the source of the valued Auslander-Reiten quiver whose
  arrows are valued by the pair of ranks of `rad / rad²` over the two residue division rings.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1*, LMS Student Texts 65, CUP (2006), IV.1, which works over an algebraically
  closed field and counts the arrows of the Auslander-Reiten quiver by the `k`-dimension of
  `rad / rad²` instead.
-/

public section

namespace TauCeti

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Actions

variable (k : Type*) [Ring k] [Linear k C] (X Y : C)

/-! ### Composing with an endomorphism of the target -/

/-- **Postcomposition by an endomorphism of the target**, on the radical morphisms `X ⟶ Y`. -/
def jacobsonRadicalPostcomp (g : End Y) :
    jacobsonRadicalSubmodule k X Y →ₗ[k] jacobsonRadicalSubmodule k X Y :=
  (Linear.rightComp k X g.asHom).restrict fun _ hf => mem_jacobsonRadicalSubmodule.mpr
    (comp_mem_jacobsonRadical_right (mem_jacobsonRadicalSubmodule.mp hf) g.asHom)

@[simp]
theorem coe_jacobsonRadicalPostcomp (g : End Y) (f : jacobsonRadicalSubmodule k X Y) :
    (jacobsonRadicalPostcomp k X Y g f : X ⟶ Y) = (f : X ⟶ Y) ≫ g.asHom :=
  (rfl)

/-- **Postcomposition by an endomorphism of the target**, on the space of irreducible morphisms.
It is well defined because postcomposition preserves the square of the radical. -/
def irreducibleMorphismPostcomp (g : End Y) :
    irreducibleMorphismSpace k X Y →ₗ[k] irreducibleMorphismSpace k X Y :=
  irreducibleMorphismLift ((irreducibleMorphismMk k X Y).comp (jacobsonRadicalPostcomp k X Y g))
    fun _ hf => by
      simpa using comp_mem_jacobsonRadicalSq_right hf g.asHom

@[simp]
theorem irreducibleMorphismPostcomp_irreducibleMorphismMk (g : End Y)
    (f : jacobsonRadicalSubmodule k X Y) :
    irreducibleMorphismPostcomp k X Y g (irreducibleMorphismMk k X Y f) =
      irreducibleMorphismMk k X Y (jacobsonRadicalPostcomp k X Y g f) :=
  irreducibleMorphismLift_irreducibleMorphismMk _ _ f

/-- **Postcomposition as a ring homomorphism** `End Y →+* Module.End k (rad / rad²)`. The
multiplication of `CategoryTheory.End` composes in the opposite order to the arrows, so
postcomposition is multiplicative and not antimultiplicative. -/
def irreducibleMorphismPostcompHom :
    End Y →+* Module.End k (irreducibleMorphismSpace k X Y) where
  toFun := irreducibleMorphismPostcomp k X Y
  map_one' := by
    ext f
    simp only [irreducibleMorphismPostcomp_irreducibleMorphismMk, one_apply_eq_self]
    congr 1
    ext
    simp [End.one_asHom]
  map_mul' g₁ g₂ := by
    ext f
    simp only [irreducibleMorphismPostcomp_irreducibleMorphismMk, mul_apply_eq_comp]
    congr 1
    ext
    simp [End.mul_asHom]
  map_zero' := by
    ext f
    simp only [irreducibleMorphismPostcomp_irreducibleMorphismMk, LinearMap.zero_apply,
      ← map_zero (irreducibleMorphismMk k X Y)]
    congr 1
    ext
    simp
  map_add' g₁ g₂ := by
    ext f
    simp only [irreducibleMorphismPostcomp_irreducibleMorphismMk, LinearMap.add_apply,
      ← map_add (irreducibleMorphismMk k X Y)]
    congr 1
    ext
    exact Preadditive.comp_add _ _ _ _ _ _

@[simp]
theorem irreducibleMorphismPostcompHom_apply (g : End Y) :
    irreducibleMorphismPostcompHom k X Y g = irreducibleMorphismPostcomp k X Y g :=
  (rfl)

/-- **A radical endomorphism of the target acts by zero**: a radical morphism followed by a radical
endomorphism is a composite of two radical morphisms, hence lies in `rad²`. This is what lets
postcomposition descend to the residue ring of `End Y`. -/
theorem irreducibleMorphismPostcomp_eq_zero_of_mem_jacobson {g : End Y}
    (hg : g ∈ Ring.jacobson (End Y)) : irreducibleMorphismPostcomp k X Y g = 0 := by
  ext f
  simpa using comp_mem_jacobsonRadicalSq (mem_jacobsonRadicalSubmodule.mp f.property)
    (mem_jacobsonRadical_self_iff_mem_jacobson.mpr hg)

/-! ### Composing with an endomorphism of the source -/

/-- **Precomposition by an endomorphism of the source**, on the radical morphisms `X ⟶ Y`. -/
def jacobsonRadicalPrecomp (a : End X) :
    jacobsonRadicalSubmodule k X Y →ₗ[k] jacobsonRadicalSubmodule k X Y :=
  (Linear.leftComp k Y a.asHom).restrict fun _ hf => mem_jacobsonRadicalSubmodule.mpr
    (comp_mem_jacobsonRadical_left a.asHom (mem_jacobsonRadicalSubmodule.mp hf))

@[simp]
theorem coe_jacobsonRadicalPrecomp (a : End X) (f : jacobsonRadicalSubmodule k X Y) :
    (jacobsonRadicalPrecomp k X Y a f : X ⟶ Y) = a.asHom ≫ (f : X ⟶ Y) :=
  (rfl)

/-- **Precomposition by an endomorphism of the source**, on the space of irreducible morphisms. -/
def irreducibleMorphismPrecomp (a : End X) :
    irreducibleMorphismSpace k X Y →ₗ[k] irreducibleMorphismSpace k X Y :=
  irreducibleMorphismLift ((irreducibleMorphismMk k X Y).comp (jacobsonRadicalPrecomp k X Y a))
    fun _ hf => by
      simpa using comp_mem_jacobsonRadicalSq_left a.asHom hf

@[simp]
theorem irreducibleMorphismPrecomp_irreducibleMorphismMk (a : End X)
    (f : jacobsonRadicalSubmodule k X Y) :
    irreducibleMorphismPrecomp k X Y a (irreducibleMorphismMk k X Y f) =
      irreducibleMorphismMk k X Y (jacobsonRadicalPrecomp k X Y a f) :=
  irreducibleMorphismLift_irreducibleMorphismMk _ _ f

/-- **Precomposition as a ring homomorphism** `(End X)ᵐᵒᵖ →+* Module.End k (rad / rad²)`. The
opposite is needed because precomposing by `a₁` and then by `a₂` is precomposing by `a₂ ≫ a₁`,
which is `a₁ * a₂` in `CategoryTheory.End`. -/
def irreducibleMorphismPrecompHom :
    (End X)ᵐᵒᵖ →+* Module.End k (irreducibleMorphismSpace k X Y) where
  toFun a := irreducibleMorphismPrecomp k X Y a.unop
  map_one' := by
    ext f
    simp only [irreducibleMorphismPrecomp_irreducibleMorphismMk, one_apply_eq_self]
    congr 1
    ext
    simp [End.one_asHom]
  map_mul' a₁ a₂ := by
    ext f
    simp only [irreducibleMorphismPrecomp_irreducibleMorphismMk, mul_apply_eq_comp]
    congr 1
    ext
    simp [End.mul_asHom]
  map_zero' := by
    ext f
    simp only [irreducibleMorphismPrecomp_irreducibleMorphismMk, LinearMap.zero_apply,
      ← map_zero (irreducibleMorphismMk k X Y)]
    congr 1
    ext
    simp
  map_add' a₁ a₂ := by
    ext f
    simp only [irreducibleMorphismPrecomp_irreducibleMorphismMk, LinearMap.add_apply,
      ← map_add (irreducibleMorphismMk k X Y)]
    congr 1
    ext
    exact Preadditive.add_comp _ _ _ _ _ _

@[simp]
theorem irreducibleMorphismPrecompHom_apply (a : (End X)ᵐᵒᵖ) :
    irreducibleMorphismPrecompHom k X Y a = irreducibleMorphismPrecomp k X Y a.unop :=
  (rfl)

/-- **A radical endomorphism of the source acts by zero**, the mirror image of
`TauCeti.irreducibleMorphismPostcomp_eq_zero_of_mem_jacobson`. -/
theorem irreducibleMorphismPrecomp_eq_zero_of_mem_jacobson {a : End X}
    (ha : a ∈ Ring.jacobson (End X)) : irreducibleMorphismPrecomp k X Y a = 0 := by
  ext f
  simpa using comp_mem_jacobsonRadicalSq
    (mem_jacobsonRadical_self_iff_mem_jacobson.mpr ha) (mem_jacobsonRadicalSubmodule.mp f.property)

/-- The two actions commute: `a ≫ (f ≫ g)` and `(a ≫ f) ≫ g` are the same morphism. -/
theorem irreducibleMorphismPrecomp_comp_postcomp (a : End X) (g : End Y) :
    (irreducibleMorphismPrecomp k X Y a).comp (irreducibleMorphismPostcomp k X Y g) =
      (irreducibleMorphismPostcomp k X Y g).comp (irreducibleMorphismPrecomp k X Y a) := by
  ext f
  simp [Category.assoc]

end Actions

/-! ### The descent to the residue rings -/

section Residue

variable (k : Type*) [Ring k] [Linear k C] (X Y : C)

/-- **Postcomposition, descended to the residue ring of the target.** -/
def irreducibleMorphismResiduePostcompHom :
    (End Y ⧸ Ring.jacobson (End Y)) →+* Module.End k (irreducibleMorphismSpace k X Y) :=
  Ideal.Quotient.lift _ (irreducibleMorphismPostcompHom k X Y) fun _ hg =>
    irreducibleMorphismPostcomp_eq_zero_of_mem_jacobson k X Y hg

/-- **Postcomposition by a residue class** is postcomposition by any representative of it. -/
@[simp]
theorem irreducibleMorphismResiduePostcompHom_mk (g : End Y) :
    irreducibleMorphismResiduePostcompHom k X Y (Ideal.Quotient.mk (Ring.jacobson (End Y)) g) =
      irreducibleMorphismPostcomp k X Y g :=
  (rfl)

/-- **Precomposition, descended to the residue ring of the source**, which is the opposite
endomorphism ring because the action is antimultiplicative. -/
def irreducibleMorphismResiduePrecompHom :
    ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ) →+*
      Module.End k (irreducibleMorphismSpace k X Y) :=
  Ideal.Quotient.lift _ (irreducibleMorphismPrecompHom k X Y) fun _ ha =>
    irreducibleMorphismPrecomp_eq_zero_of_mem_jacobson k X Y
      (Ring.mem_jacobson_mulOpposite_iff.mp ha)

/-- **Precomposition by a residue class** is precomposition by any representative of it. -/
@[simp]
theorem irreducibleMorphismResiduePrecompHom_mk (a : (End X)ᵐᵒᵖ) :
    irreducibleMorphismResiduePrecompHom k X Y
        (Ideal.Quotient.mk (Ring.jacobson (End X)ᵐᵒᵖ) a) =
      irreducibleMorphismPrecomp k X Y a.unop :=
  (rfl)

/-- The space of irreducible morphisms is a module over the residue ring of the target. -/
instance instModuleResiduePostcomp :
    Module (End Y ⧸ Ring.jacobson (End Y)) (irreducibleMorphismSpace k X Y) :=
  Module.compHom _ (irreducibleMorphismResiduePostcompHom k X Y)

/-- The space of irreducible morphisms is a module over the residue ring of the opposite
endomorphism ring of the source. -/
instance instModuleResiduePrecomp :
    Module ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ) (irreducibleMorphismSpace k X Y) :=
  Module.compHom _ (irreducibleMorphismResiduePrecompHom k X Y)

variable {k X Y}

/-- **The residue action of the target is postcomposition**, on every element of the space and
not only on the class of a radical morphism. -/
@[simp]
theorem irreducibleMorphismSpace_residue_smul_eq (g : End Y) (m : irreducibleMorphismSpace k X Y) :
    (Ideal.Quotient.mk (Ring.jacobson (End Y)) g) • m = irreducibleMorphismPostcomp k X Y g m :=
  (rfl)

/-- **The residue action of the source is precomposition**, on every element of the space and not
only on the class of a radical morphism. -/
@[simp]
theorem irreducibleMorphismSpace_residueOp_smul_eq (a : (End X)ᵐᵒᵖ)
    (m : irreducibleMorphismSpace k X Y) :
    (Ideal.Quotient.mk (Ring.jacobson (End X)ᵐᵒᵖ) a) • m =
      irreducibleMorphismPrecomp k X Y a.unop m :=
  (rfl)

/-- **The residue action of the target on a class**: the class of `g` sends the class of `f` to
the class of `u` exactly when `f ≫ g - u` lies in the square of the radical. -/
theorem residue_smul_irreducibleMorphismMk_eq_irreducibleMorphismMk_iff (g : End Y)
    (f u : jacobsonRadicalSubmodule k X Y) :
    (Ideal.Quotient.mk (Ring.jacobson (End Y)) g) • irreducibleMorphismMk k X Y f =
        irreducibleMorphismMk k X Y u ↔
      (f : X ⟶ Y) ≫ g.asHom - u ∈ jacobsonRadicalSq X Y := by
  rw [irreducibleMorphismSpace_residue_smul_eq, irreducibleMorphismPostcomp_irreducibleMorphismMk,
    irreducibleMorphismMk_eq_iff, coe_jacobsonRadicalPostcomp]

/-- **The residue action of the source on a class**: the class of `a` sends the class of `f` to
the class of `u` exactly when `a ≫ f - u` lies in the square of the radical. -/
theorem residueOp_smul_irreducibleMorphismMk_eq_irreducibleMorphismMk_iff (a : (End X)ᵐᵒᵖ)
    (f u : jacobsonRadicalSubmodule k X Y) :
    (Ideal.Quotient.mk (Ring.jacobson (End X)ᵐᵒᵖ) a) • irreducibleMorphismMk k X Y f =
        irreducibleMorphismMk k X Y u ↔
      a.unop.asHom ≫ (f : X ⟶ Y) - u ∈ jacobsonRadicalSq X Y := by
  rw [irreducibleMorphismSpace_residueOp_smul_eq, irreducibleMorphismPrecomp_irreducibleMorphismMk,
    irreducibleMorphismMk_eq_iff, coe_jacobsonRadicalPrecomp]

variable (k X Y)

/-- The residue action of the target commutes with the base scalars, postcomposition being
`k`-linear. -/
instance instSMulCommClassResiduePostcomp :
    SMulCommClass k (End Y ⧸ Ring.jacobson (End Y)) (irreducibleMorphismSpace k X Y) where
  smul_comm c g m := ((irreducibleMorphismResiduePostcompHom k X Y g).map_smul c m).symm

/-- The residue action of the source commutes with the base scalars, precomposition being
`k`-linear. -/
instance instSMulCommClassResiduePrecomp :
    SMulCommClass k ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ)
      (irreducibleMorphismSpace k X Y) where
  smul_comm c a m := ((irreducibleMorphismResiduePrecompHom k X Y a).map_smul c m).symm

/-- **The two residue actions commute**, so the space of irreducible morphisms is a bimodule over
the residue ring of the source and that of the target: `a ≫ (f ≫ g)` and `(a ≫ f) ≫ g` are the
same morphism. -/
instance instSMulCommClassResidue :
    SMulCommClass ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ) (End Y ⧸ Ring.jacobson (End Y))
      (irreducibleMorphismSpace k X Y) where
  smul_comm A B m := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective A
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective B
    simpa using LinearMap.congr_fun (irreducibleMorphismPrecomp_comp_postcomp k X Y a.unop g) m

end Residue

/-! ### Compatibility with the base scalars -/

section Scalars

variable (k : Type*) [CommRing k] [Linear k C] (X Y : C)

/-- Postcomposition by a scalar multiple of an endomorphism is the scalar multiple of the
postcomposition. -/
@[simp]
theorem irreducibleMorphismPostcomp_smul (c : k) (g : End Y) :
    irreducibleMorphismPostcomp k X Y (c • g) = c • irreducibleMorphismPostcomp k X Y g := by
  ext f
  simp only [irreducibleMorphismPostcomp_irreducibleMorphismMk, LinearMap.smul_apply,
    ← map_smul (irreducibleMorphismMk k X Y)]
  congr 1
  ext
  simp [End.smul_asHom]

/-- Precomposition by a scalar multiple of an endomorphism is the scalar multiple of the
precomposition. -/
@[simp]
theorem irreducibleMorphismPrecomp_smul (c : k) (a : End X) :
    irreducibleMorphismPrecomp k X Y (c • a) = c • irreducibleMorphismPrecomp k X Y a := by
  ext f
  simp only [irreducibleMorphismPrecomp_irreducibleMorphismMk, LinearMap.smul_apply,
    ← map_smul (irreducibleMorphismMk k X Y)]
  congr 1
  ext
  simp [End.smul_asHom]

/-- The residue action of the target is compatible with the base scalars: `k → F_Y → Irr(X, Y)`
is a scalar tower. -/
instance instIsScalarTowerResiduePostcomp :
    IsScalarTower k (End Y ⧸ Ring.jacobson (End Y)) (irreducibleMorphismSpace k X Y) where
  smul_assoc c G m := by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective G
    rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
      irreducibleMorphismSpace_residue_smul_eq,
      irreducibleMorphismSpace_residue_smul_eq, irreducibleMorphismPostcomp_smul,
      LinearMap.smul_apply]

/-- The residue action of the source is compatible with the base scalars: `k → F_X → Irr(X, Y)`
is a scalar tower. -/
instance instIsScalarTowerResiduePrecomp :
    IsScalarTower k ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ)
      (irreducibleMorphismSpace k X Y) where
  smul_assoc c A m := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective A
    rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
      irreducibleMorphismSpace_residueOp_smul_eq,
      irreducibleMorphismSpace_residueOp_smul_eq, MulOpposite.unop_smul,
      irreducibleMorphismPrecomp_smul, LinearMap.smul_apply]

end Scalars

/-! ### The ranks over the residue division rings -/

section Rank

variable {k : Type*} [Ring k] [Linear k C] [Limits.HasBinaryBiproducts C]
variable {X Y : C} [IsLocalRing (End X)] [IsLocalRing (End Y)]

/-- **The target-side rank is positive exactly when an irreducible morphism exists.**

The residue ring of a local endomorphism ring is a division ring, so the space of irreducible
morphisms is a vector space over the residue ring of the target and has a rank there. That is one
of the two ranks the textbook convention recalled in the module docstring takes as the valuation of
a valued arrow `X → Y` of the Auslander-Reiten quiver. Nothing is claimed here about the value of
the rank: what is proved is that it is positive exactly when there is an irreducible morphism
`X ⟶ Y`. -/
theorem rank_irreducibleMorphismSpace_pos_iff :
    0 < Module.rank (End Y ⧸ Ring.jacobson (End Y)) (irreducibleMorphismSpace k X Y) ↔
      ∃ f : X ⟶ Y, IsIrreducibleMorphism f := by
  rw [rank_pos_iff_nontrivial]
  exact nontrivial_irreducibleMorphismSpace_iff

/-- **The source-side rank of the space of irreducible morphisms.** The residue ring of the
opposite of a local endomorphism ring is again a division ring, so the space of irreducible
morphisms has a rank over it too. That rank is a different invariant from the target-side rank of
`TauCeti.rank_irreducibleMorphismSpace_pos_iff` — the two residue division rings need not
agree — but it is positive under exactly the same condition. -/
theorem rank_irreducibleMorphismSpace_op_pos_iff :
    0 < Module.rank ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ)
        (irreducibleMorphismSpace k X Y) ↔
      ∃ f : X ⟶ Y, IsIrreducibleMorphism f := by
  rw [rank_pos_iff_nontrivial]
  exact nontrivial_irreducibleMorphismSpace_iff

end Rank

end TauCeti
