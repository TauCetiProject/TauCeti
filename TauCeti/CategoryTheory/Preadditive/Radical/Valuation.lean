/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Radical.Bimodule
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Length
-- Non-public: the tower law, finiteness transfer and Schur's lemma for division algebras are used
-- only inside proofs.
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.RingTheory.Jacobson.Quotient
import TauCeti.RingTheory.Length.Free
import TauCeti.RingTheory.Semisimple.Schur

/-!
# The valuation of a space of irreducible morphisms

Let `X` and `Y` be objects with local endomorphism rings in a `k`-linear category with binary
biproducts. The space `Irr(X, Y) = rad(X, Y) / rad²(X, Y)` of irreducible morphisms is a bimodule
over the residue division rings `F_Y = End Y / rad(End Y)` and `F_X = End X / rad(End X)`
(`TauCeti/CategoryTheory/Preadditive/Radical/Bimodule.lean`; the source acts through the opposite
ring, the action being antimultiplicative). The pair of its dimensions over these two division
rings is the **valuation** `(a, b)` of the arrow `X → Y` of the valued Auslander-Reiten quiver:
`a` is the dimension over the residue ring `F_Y` of the target and `b` the dimension over the
residue ring `F_X` of the source (`TauCeti.irreducibleMorphismValuation`).

This file makes the valuation usable. Over any base ring `k`, without finiteness assumptions, an
entry of the valuation is one exactly when one irreducible morphism generates `Irr(X, Y)` over the
corresponding residue ring, which is how valuations of explicit arrows are computed.

Over a commutative base ring `k`, both residue actions are compatible with the scalars of `k`
(`TauCeti.instIsScalarTowerResiduePostcomp` and `TauCeti.instIsScalarTowerResiduePrecomp`), so
`k → F_Y → Irr(X, Y)` and `k → F_X → Irr(X, Y)` are scalar towers. Consequently:

* **finiteness**: when `Irr(X, Y)` is finitely generated over `k` it is finite-dimensional over
  both residue division rings. This is the case for finitely generated modules over an Artin
  algebra, whose morphism spaces are finitely generated over the commutative Artinian base, and
  `Irr(X, Y)` inherits that by the Noetherian instance of
  `TauCeti/CategoryTheory/Preadditive/Radical/Quotient/Basic.lean`;
* **positivity**: in that case both entries of the valuation are positive exactly when an
  irreducible morphism `X ⟶ Y` exists, so a nonzero `Irr(X, Y)` is valued by a pair of positive
  integers;
* **the tower law over a field**: `dim_k Irr(X, Y) = dim_k F_Y · a = dim_k F_X · b`. The two residue
  division rings need not have the same `k`-dimension, which is how asymmetric valuations arise;
* **algebraically closed fields**: when `k` is algebraically closed and the endomorphism algebras
  are finite-dimensional, both residue division rings are `k` itself, and the valuation is
  `(n, n)` with `n = dim_k Irr(X, Y)`.

## Main definitions

* `TauCeti.irreducibleMorphismValuation k X Y`: the pair of dimensions of `Irr(X, Y)` over the
  residue division rings of the target and of the source.

## Main results

* `TauCeti.instFiniteResiduePostcomp` and `TauCeti.instFiniteResiduePrecomp`: finiteness over the
  base gives finiteness over each residue division ring.
* `TauCeti.irreducibleMorphismValuation_fst_pos_iff` and
  `TauCeti.irreducibleMorphismValuation_snd_pos_iff`: the entries of the valuation are positive
  exactly when an irreducible morphism exists.
* `TauCeti.irreducibleMorphismValuation_fst_eq_one_iff` and
  `TauCeti.irreducibleMorphismValuation_snd_eq_one_iff`: an entry of the valuation is one exactly
  when the class of one irreducible morphism generates over the corresponding residue ring;
  `TauCeti.irreducibleMorphismValuation_eq_one_one_of_forall_sub_smul_mem` gives the valuation
  `(1, 1)` when it already generates over a ring of scalars acting linearly on the category.
* `TauCeti.finrank_residue_mul_irreducibleMorphismValuation_fst` and
  `TauCeti.finrank_residueOp_mul_irreducibleMorphismValuation_snd`: **the tower law**
  `dim_k F_Y · a = dim_k Irr(X, Y) = dim_k F_X · b` over a field.
* `TauCeti.irreducibleMorphismValuation_eq_one_one_of_finrank_eq_one`: over a field, when `X`
  and `Y` have local endomorphism rings, a one-dimensional `Irr(X, Y)` has valuation `(1, 1)`.
* `TauCeti.toNat_length_irreducibleMorphismSpace_eq_fst_mul` and
  `TauCeti.toNat_length_irreducibleMorphismSpace_eq_snd_mul`: the corresponding tower laws for
  module lengths converted to natural numbers over a commutative base ring.
* `TauCeti.irreducibleMorphismValuation_eq_of_isAlgClosed`: over an algebraically closed field
  the valuation is `(dim_k Irr(X, Y), dim_k Irr(X, Y))`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Section VII.1, for the valuation of an arrow of the Auslander-Reiten
  quiver by the two dimensions of `Irr(X, Y)` over the residue division rings.
-/

public section

namespace TauCeti

open CategoryTheory Module

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-! ### Finiteness over the residue rings -/

section Finite

variable (k : Type*) [CommRing k] [Linear k C] (X Y : C)

/-- **Finiteness over the residue ring of the target**: a space of irreducible morphisms that is
finitely generated over the base ring is finitely generated over the residue ring of the target. -/
instance instFiniteResiduePostcomp [Module.Finite k (irreducibleMorphismSpace k X Y)] :
    Module.Finite (End Y ⧸ Ring.jacobson (End Y)) (irreducibleMorphismSpace k X Y) :=
  .of_restrictScalars_finite k _ _

/-- **Finiteness over the residue ring of the source**: a space of irreducible morphisms that is
finitely generated over the base ring is finitely generated over the residue ring of the source. -/
instance instFiniteResiduePrecomp [Module.Finite k (irreducibleMorphismSpace k X Y)] :
    Module.Finite ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ) (irreducibleMorphismSpace k X Y) :=
  .of_restrictScalars_finite k _ _

end Finite

/-! ### The valuation -/

section Valuation

variable (k : Type*) [Ring k] [Linear k C] (X Y : C)

/-- **The valuation of the space of irreducible morphisms** `X ⟶ Y`: its dimension over the
residue ring `End Y / rad(End Y)` of the target, and its dimension over the residue ring
`End X / rad(End X)` of the source (acting through the opposite ring). Between objects with local
endomorphism rings both residue rings are division rings, and when the space is nonzero and finite
over the base ring this is the pair of positive integers labelling the arrow `X → Y` of the valued
Auslander-Reiten quiver.

The dimension over the target ring comes first. The opposite order is also in use for the labels of
the arrows, so the convention has to be compared before a label is taken from the literature. -/
noncomputable def irreducibleMorphismValuation : ℕ × ℕ :=
  (finrank (End Y ⧸ Ring.jacobson (End Y)) (irreducibleMorphismSpace k X Y),
    finrank ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ) (irreducibleMorphismSpace k X Y))

/-- The first entry of the valuation is the dimension over the residue ring of the target. -/
@[simp]
theorem irreducibleMorphismValuation_fst :
    (irreducibleMorphismValuation k X Y).1 =
      finrank (End Y ⧸ Ring.jacobson (End Y)) (irreducibleMorphismSpace k X Y) :=
  (rfl)

/-- The second entry of the valuation is the dimension over the residue ring of the source. -/
@[simp]
theorem irreducibleMorphismValuation_snd :
    (irreducibleMorphismValuation k X Y).2 =
      finrank ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ) (irreducibleMorphismSpace k X Y) :=
  (rfl)

variable [Limits.HasBinaryBiproducts C] [IsLocalRing (End X)] [IsLocalRing (End Y)]

/-- **The first entry of the valuation is positive exactly when an irreducible morphism exists**,
for a space of irreducible morphisms that is finitely generated over the residue ring of the
target. -/
theorem irreducibleMorphismValuation_fst_pos_iff
    [Module.Finite (End Y ⧸ Ring.jacobson (End Y)) (irreducibleMorphismSpace k X Y)] :
    0 < (irreducibleMorphismValuation k X Y).1 ↔ ∃ f : X ⟶ Y, IsIrreducibleMorphism f := by
  rw [irreducibleMorphismValuation_fst, finrank_pos_iff_of_free,
    nontrivial_irreducibleMorphismSpace_iff]

/-- **The second entry of the valuation is positive exactly when an irreducible morphism exists**,
for a space of irreducible morphisms that is finitely generated over the residue ring of the
source. -/
theorem irreducibleMorphismValuation_snd_pos_iff
    [Module.Finite ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ) (irreducibleMorphismSpace k X Y)] :
    0 < (irreducibleMorphismValuation k X Y).2 ↔ ∃ f : X ⟶ Y, IsIrreducibleMorphism f := by
  rw [irreducibleMorphismValuation_snd, finrank_pos_iff_of_free,
    nontrivial_irreducibleMorphismSpace_iff]

/-- **The first entry of the valuation is one exactly when one irreducible morphism generates
over the target**: there is an irreducible `f : X ⟶ Y` such that every radical morphism
`X ⟶ Y` is, modulo the square of the radical, `f` followed by an endomorphism of `Y`. -/
theorem irreducibleMorphismValuation_fst_eq_one_iff :
    (irreducibleMorphismValuation k X Y).1 = 1 ↔ ∃ f : X ⟶ Y, IsIrreducibleMorphism f ∧
      ∀ u ∈ jacobsonRadical X Y, ∃ g : Y ⟶ Y, u - f ≫ g ∈ jacobsonRadicalSq X Y := by
  rw [irreducibleMorphismValuation_fst, finrank_eq_one_iff']
  constructor
  · rintro ⟨v, hv, hgen⟩
    obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective v
    refine ⟨f, irreducibleMorphismMk_ne_zero_iff.mp hv, fun u hu => ?_⟩
    obtain ⟨c, hc⟩ := hgen (irreducibleMorphismMk k X Y ⟨u, mem_jacobsonRadicalSubmodule.mpr hu⟩)
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [residue_smul_irreducibleMorphismMk_eq_irreducibleMorphismMk_iff] at hc
    exact ⟨g.asHom, by simpa using neg_mem hc⟩
  · rintro ⟨f, hf, hgen⟩
    refine ⟨irreducibleMorphismMk k X Y
      ⟨f, mem_jacobsonRadicalSubmodule.mpr hf.mem_jacobsonRadical⟩,
      irreducibleMorphismMk_ne_zero_iff.mpr hf, fun w => ?_⟩
    obtain ⟨u, rfl⟩ := irreducibleMorphismMk_surjective w
    obtain ⟨g, hg⟩ := hgen u (mem_jacobsonRadicalSubmodule.mp u.property)
    refine ⟨Ideal.Quotient.mk _ (End.of g), ?_⟩
    rw [residue_smul_irreducibleMorphismMk_eq_irreducibleMorphismMk_iff]
    simpa using neg_mem hg

/-- **The second entry of the valuation is one exactly when one irreducible morphism generates
over the source**: there is an irreducible `f : X ⟶ Y` such that every radical morphism
`X ⟶ Y` is, modulo the square of the radical, an endomorphism of `X` followed by `f`. -/
theorem irreducibleMorphismValuation_snd_eq_one_iff :
    (irreducibleMorphismValuation k X Y).2 = 1 ↔ ∃ f : X ⟶ Y, IsIrreducibleMorphism f ∧
      ∀ u ∈ jacobsonRadical X Y, ∃ a : X ⟶ X, u - a ≫ f ∈ jacobsonRadicalSq X Y := by
  rw [irreducibleMorphismValuation_snd, finrank_eq_one_iff']
  constructor
  · rintro ⟨v, hv, hgen⟩
    obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective v
    refine ⟨f, irreducibleMorphismMk_ne_zero_iff.mp hv, fun u hu => ?_⟩
    obtain ⟨c, hc⟩ := hgen (irreducibleMorphismMk k X Y ⟨u, mem_jacobsonRadicalSubmodule.mpr hu⟩)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [residueOp_smul_irreducibleMorphismMk_eq_irreducibleMorphismMk_iff] at hc
    exact ⟨a.unop.asHom, by simpa using neg_mem hc⟩
  · rintro ⟨f, hf, hgen⟩
    refine ⟨irreducibleMorphismMk k X Y
      ⟨f, mem_jacobsonRadicalSubmodule.mpr hf.mem_jacobsonRadical⟩,
      irreducibleMorphismMk_ne_zero_iff.mpr hf, fun w => ?_⟩
    obtain ⟨u, rfl⟩ := irreducibleMorphismMk_surjective w
    obtain ⟨a, ha⟩ := hgen u (mem_jacobsonRadicalSubmodule.mp u.property)
    refine ⟨Ideal.Quotient.mk _ (MulOpposite.op (End.of a)), ?_⟩
    rw [residueOp_smul_irreducibleMorphismMk_eq_irreducibleMorphismMk_iff]
    simpa using neg_mem ha

variable {X Y} in
/-- **The valuation is `(1, 1)` when one irreducible morphism spans over scalars**: if every
radical morphism `X ⟶ Y` is, modulo the square of the radical, a scalar multiple of one
irreducible `f : X ⟶ Y`, for any ring `A` acting linearly on the category, then both entries of
the valuation are one. -/
theorem irreducibleMorphismValuation_eq_one_one_of_forall_sub_smul_mem {A : Type*} [Ring A]
    [Linear A C] {f : X ⟶ Y} (hf : IsIrreducibleMorphism f)
    (h : ∀ u ∈ jacobsonRadical X Y, ∃ c : A, u - c • f ∈ jacobsonRadicalSq X Y) :
    irreducibleMorphismValuation k X Y = (1, 1) :=
  Prod.ext
    ((irreducibleMorphismValuation_fst_eq_one_iff k X Y).2 ⟨f, hf, fun u hu =>
      let ⟨c, hc⟩ := h u hu
      ⟨c • 𝟙 Y, by rwa [Linear.comp_smul, Category.comp_id]⟩⟩)
    ((irreducibleMorphismValuation_snd_eq_one_iff k X Y).2 ⟨f, hf, fun u hu =>
      let ⟨c, hc⟩ := h u hu
      ⟨c • 𝟙 X, by rwa [Linear.smul_comp, Category.id_comp]⟩⟩)

omit [Limits.HasBinaryBiproducts C] in
/-- Isomorphisms of the endpoints preserve both entries of the irreducible-morphism valuation. -/
theorem irreducibleMorphismValuation_congr {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    irreducibleMorphismValuation k X Y = irreducibleMorphismValuation k X' Y' := by
  let i := (irreducibleMorphismSpaceCongr k e e').toAddEquiv
  refine Prod.ext (congrArg Cardinal.toNat ?_) (congrArg Cardinal.toNat ?_)
  · refine rank_eq_of_equiv_equiv e'.endRingEquiv.quotientJacobsonCongr i
      e'.endRingEquiv.quotientJacobsonCongr.bijective ?_
    intro r m
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective m
    -- `rank_eq_of_equiv_equiv` states semilinearity for the additive equivalence `i`. Restate it
    -- for `irreducibleMorphismSpaceCongr`, to which the `simp` lemmas below apply.
    change irreducibleMorphismSpaceCongr k e e' (_ • _) =
      _ • irreducibleMorphismSpaceCongr k e e' _
    simp only [RingEquiv.quotientJacobsonCongr_mk,
      irreducibleMorphismSpace_residue_smul_eq, irreducibleMorphismPostcomp_irreducibleMorphismMk,
      irreducibleMorphismSpaceCongr_mk]
    apply congrArg (irreducibleMorphismMk k X' Y')
    apply Subtype.ext
    simp [Category.assoc]
  · let d := RingEquiv.op e.endRingEquiv
    refine rank_eq_of_equiv_equiv d.quotientJacobsonCongr i
      d.quotientJacobsonCongr.bijective ?_
    intro r m
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective m
    -- As in the first component: restate semilinearity for `irreducibleMorphismSpaceCongr`.
    change irreducibleMorphismSpaceCongr k e e' (_ • _) =
      _ • irreducibleMorphismSpaceCongr k e e' _
    simp only [RingEquiv.quotientJacobsonCongr_mk,
      irreducibleMorphismSpace_residueOp_smul_eq,
      irreducibleMorphismPrecomp_irreducibleMorphismMk, irreducibleMorphismSpaceCongr_mk]
    apply congrArg (irreducibleMorphismMk k X' Y')
    apply Subtype.ext
    simp only [coe_jacobsonRadicalPrecomp]
    -- `d` is `RingEquiv.op e.endRingEquiv`, so `d a` unfolds to `op (e.endRingEquiv a.unop)`; state
    -- the composite with the endomorphism of `X'` so that `simp` can reassociate it.
    change _ = (e.endRingEquiv a.unop).asHom ≫ _
    simp [Category.assoc]

end Valuation

/-! ### Length over the base ring -/

section Length

variable (k : Type*) [CommRing k] [Linear k C] (X Y : C)

/-- The base-ring length of the space of irreducible morphisms, converted to a natural number,
is the first entry of the valuation times the converted length of the target's residue division
ring. -/
theorem toNat_length_irreducibleMorphismSpace_eq_fst_mul [IsLocalRing (End Y)] :
    (length k (irreducibleMorphismSpace k X Y)).toNat =
      (irreducibleMorphismValuation k X Y).1 * (length k (End Y ⧸ Ring.jacobson (End Y))).toNat :=
  Module.toNat_length_eq_finrank_mul_of_free k (End Y ⧸ Ring.jacobson (End Y)) _

/-- The base-ring length of the space of irreducible morphisms, converted to a natural number,
is the second entry of the valuation times the converted length of the opposite of the source's
residue division ring. -/
theorem toNat_length_irreducibleMorphismSpace_eq_snd_mul [IsLocalRing (End X)] :
    (length k (irreducibleMorphismSpace k X Y)).toNat =
      (irreducibleMorphismValuation k X Y).2 *
        (length k ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ)).toNat :=
  Module.toNat_length_eq_finrank_mul_of_free k ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ) _

end Length

/-! ### Over a field -/

section Field

variable (k : Type*) [Field k] [Linear k C] (X Y : C)

/-- **The tower law for the target**: over a field `k`, the `k`-dimension of the space of
irreducible morphisms is the `k`-dimension of the residue division ring of the target times the
first entry of the valuation. -/
theorem finrank_residue_mul_irreducibleMorphismValuation_fst [IsLocalRing (End Y)] :
    finrank k (End Y ⧸ Ring.jacobson (End Y)) * (irreducibleMorphismValuation k X Y).1 =
      finrank k (irreducibleMorphismSpace k X Y) :=
  finrank_mul_finrank _ _ _

/-- **The tower law for the source**: over a field `k`, the `k`-dimension of the space of
irreducible morphisms is the `k`-dimension of the residue division ring of the source times the
second entry of the valuation. -/
theorem finrank_residueOp_mul_irreducibleMorphismValuation_snd [IsLocalRing (End X)] :
    finrank k ((End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ) * (irreducibleMorphismValuation k X Y).2 =
      finrank k (irreducibleMorphismSpace k X Y) :=
  finrank_mul_finrank _ _ _

variable {k X Y} in
/-- **A one-dimensional space of irreducible morphisms has valuation `(1, 1)`**: over a field `k`,
when `X` and `Y` have local endomorphism rings, each entry of the valuation divides the dimension
over `k` by the two tower laws. -/
theorem irreducibleMorphismValuation_eq_one_one_of_finrank_eq_one [IsLocalRing (End X)]
    [IsLocalRing (End Y)] (h : finrank k (irreducibleMorphismSpace k X Y) = 1) :
    irreducibleMorphismValuation k X Y = (1, 1) :=
  Prod.ext
    (Nat.eq_one_of_dvd_one <| Dvd.intro_left _ <|
      (finrank_residue_mul_irreducibleMorphismValuation_fst k X Y).trans h)
    (Nat.eq_one_of_dvd_one <| Dvd.intro_left _ <|
      (finrank_residueOp_mul_irreducibleMorphismValuation_snd k X Y).trans h)

variable [IsAlgClosed k]

/-- Over an algebraically closed field, the first entry of the valuation is the `k`-dimension of
the space of irreducible morphisms, when the endomorphism algebra of the target is local and
finite-dimensional. -/
theorem irreducibleMorphismValuation_fst_of_isAlgClosed [IsLocalRing (End Y)]
    [FiniteDimensional k (End Y)] :
    (irreducibleMorphismValuation k X Y).1 = finrank k (irreducibleMorphismSpace k X Y) := by
  obtain ⟨e⟩ := nonempty_algEquiv_self_of_finiteDimensional_divisionRing (k := k)
    (D := End Y ⧸ Ring.jacobson (End Y))
  rw [← finrank_residue_mul_irreducibleMorphismValuation_fst, e.toLinearEquiv.finrank_eq,
    finrank_self, one_mul]

/-- Over an algebraically closed field, the second entry of the valuation is the `k`-dimension of
the space of irreducible morphisms, when the endomorphism algebra of the source is local and
finite-dimensional. -/
theorem irreducibleMorphismValuation_snd_of_isAlgClosed [IsLocalRing (End X)]
    [FiniteDimensional k (End X)] :
    (irreducibleMorphismValuation k X Y).2 = finrank k (irreducibleMorphismSpace k X Y) := by
  obtain ⟨e⟩ := nonempty_algEquiv_self_of_finiteDimensional_divisionRing (k := k)
    (D := (End X)ᵐᵒᵖ ⧸ Ring.jacobson (End X)ᵐᵒᵖ)
  rw [← finrank_residueOp_mul_irreducibleMorphismValuation_snd, e.toLinearEquiv.finrank_eq,
    finrank_self, one_mul]

/-- **Over an algebraically closed field the valuation is symmetric**: between objects with local
finite-dimensional endomorphism algebras, the valuation of the space of irreducible morphisms is
`(n, n)` with `n` its `k`-dimension. -/
theorem irreducibleMorphismValuation_eq_of_isAlgClosed [IsLocalRing (End X)]
    [IsLocalRing (End Y)] [FiniteDimensional k (End X)] [FiniteDimensional k (End Y)] :
    irreducibleMorphismValuation k X Y =
      (finrank k (irreducibleMorphismSpace k X Y), finrank k (irreducibleMorphismSpace k X Y)) :=
  Prod.ext (irreducibleMorphismValuation_fst_of_isAlgClosed k X Y)
    (irreducibleMorphismValuation_snd_of_isAlgClosed k X Y)

end Field

end TauCeti
