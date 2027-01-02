/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.WeylPoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Points
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# The Weyl element of an `sl₂`-triple

Let `G` be an affine group of finite type over a field `k` of characteristic zero. An `sl₂`-triple
`t = (h, e, f)` in `Lie G` comes from a unique homomorphism `SL₂ → G`
(`IsSl2Triple.sl2CoordinateMap`). The image of the matrix `w = [[0, -1], [1, 0]]` is a rational
point `t.weylPoint` of `G`. Its adjoint action sends `h`, `e` and `f` to `-h`, `-f` and `-e`, and it
fixes every tangent vector that commutes with `e` and `f`.

If `h` is tangent to a torus of `G` and `e` is a root vector of it, these formulas say that
`t.weylPoint` acts on the Lie algebra of the torus as the reflection in the root.

## Main definitions

* `IsSl2Triple.weylPoint`: the Weyl element of an `sl₂`-triple.

## Main results

* `IsSl2Triple.adjointRepresentation_weylPoint_h`, `IsSl2Triple.adjointRepresentation_weylPoint_e`,
  `IsSl2Triple.adjointRepresentation_weylPoint_f`: the adjoint action of the Weyl element on the
  triple.
* `IsSl2Triple.conjCocharacter_weylPoint`: the Weyl element inverts the cocharacter of the triple.
* `IsSl2Triple.adjointRepresentation_mapDomain_sl2CoordinateMap_eq_self`: the image of `SL₂` fixes
  the tangent vectors that commute with the triple.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.2 and Section 21.b.
* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre VIII, §1, no. 5.
-/

public section

open CategoryTheory LieAlgebra TauCeti WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsSl2Triple

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- **The Weyl element of an `sl₂`-triple** in the Lie algebra of an affine group `G`: the rational
point of `G` that is the image of `[[0, -1], [1, 0]]` under the homomorphism `SL₂ → G` of the
triple. -/
noncomputable def weylPoint (t : IsSl2Triple h e f) : WithConv (H →ₐ[k] k) :=
  BialgHom.mapDomain t.sl2CoordinateMap.hom (SpecialLinear.weylPoint k)

theorem weylPoint_def (t : IsSl2Triple h e f) :
    t.weylPoint = BialgHom.mapDomain t.sl2CoordinateMap.hom (SpecialLinear.weylPoint k) := (rfl)

/-- The Weyl element acts on the image of `sl₂` in `Lie G` as conjugation by `[[0, -1], [1, 0]]`,
which takes a trace-zero matrix `A` to `[[-A₀₀, -A₁₀], [-A₀₁, A₀₀]]`. -/
private theorem adjointRepresentation_weylPoint_toLieHom (t : IsSl2Triple h e f)
    (A : SpecialLinear.sl (Fin 2) k) {a b c : k} (ha : A.val 0 0 = a) (hb : A.val 0 1 = b)
    (hc : A.val 1 0 = c) :
    Derivation.adjointRepresentation k H k t.weylPoint (t.isSl2TripleOrZero.toLieHom k A) =
      -(c • e + b • f + a • h) := by
  subst ha hb hc
  have htr : A.val 1 1 = -A.val 0 0 := by
    have := LieAlgebra.SpecialLinear.mem_sl_iff.mp A.property
    rw [Matrix.trace_fin_two] at this
    linear_combination this
  -- On the tangent matrices of `SL₂`, the adjoint action is conjugation.
  have hA : (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2
      (Derivation.adjointRepresentation k _ k (SpecialLinear.weylPoint k)
        ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm A))).val =
      !![-A.val 0 0, -A.val 1 0; -A.val 0 1, A.val 0 0] := by
    rw [SpecialLinear.tangentLieEquivSl_apply,
      SpecialLinear.tangentMatrix_adjointRepresentation_coe, SpecialLinear.pointsMulEquiv_weylPoint,
      ← SpecialLinear.tangentLieEquivSl_apply, LieEquiv.apply_symm_apply,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_modularGroup_S]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul_eq_sum, Matrix.adjugate_fin_two, htr]
  rw [← t.derivationComp_sl2CoordinateMap_symm, weylPoint_def,
    ← Derivation.derivationComp_adjointRepresentation, t.derivationComp_sl2CoordinateMap,
    t.isSl2TripleOrZero.toLieHom_apply k, hA]
  match_scalars <;> simp

/-- The Weyl element of an `sl₂`-triple `(h, e, f)` sends `h` to `-h`. -/
-- Match the adjoint action before `Derivation.adjointRepresentation_apply` unfolds it.
@[simp↓]
theorem adjointRepresentation_weylPoint_h (t : IsSl2Triple h e f) :
    Derivation.adjointRepresentation k H k t.weylPoint h = -h := by
  have := t.adjointRepresentation_weylPoint_toLieHom (SpecialLinear.singleSubSingle 0 1 1)
    (a := 1) (b := 0) (c := 0) (by simp [SpecialLinear.val_singleSubSingle])
    (by simp [SpecialLinear.val_singleSubSingle]) (by simp [SpecialLinear.val_singleSubSingle])
  rw [t.isSl2TripleOrZero.toLieHom_singleSubSingle k] at this
  rw [this]
  module

/-- The Weyl element of an `sl₂`-triple `(h, e, f)` sends `e` to `-f`. -/
@[simp↓]
theorem adjointRepresentation_weylPoint_e (t : IsSl2Triple h e f) :
    Derivation.adjointRepresentation k H k t.weylPoint e = -f := by
  have := t.adjointRepresentation_weylPoint_toLieHom (SpecialLinear.single 0 1 zero_ne_one 1)
    (a := 0) (b := 1) (c := 0) (by simp [SpecialLinear.val_single])
    (by simp [SpecialLinear.val_single]) (by simp [SpecialLinear.val_single])
  rw [t.isSl2TripleOrZero.toLieHom_single_zero_one k] at this
  rw [this]
  module

/-- The Weyl element of an `sl₂`-triple `(h, e, f)` sends `f` to `-e`. -/
@[simp↓]
theorem adjointRepresentation_weylPoint_f (t : IsSl2Triple h e f) :
    Derivation.adjointRepresentation k H k t.weylPoint f = -e := by
  have := t.adjointRepresentation_weylPoint_toLieHom (SpecialLinear.single 1 0 one_ne_zero 1)
    (a := 0) (b := 0) (c := 1) (by simp [SpecialLinear.val_single])
    (by simp [SpecialLinear.val_single]) (by simp [SpecialLinear.val_single])
  rw [t.isSl2TripleOrZero.toLieHom_single_one_zero k] at this
  rw [this]
  module

/-- The Weyl element of an `sl₂`-triple conjugates its cocharacter to the opposite one. -/
@[simp]
theorem conjCocharacter_weylPoint (t : IsSl2Triple h e f) :
    t.cocharacter.conjCocharacter t.weylPoint = t.cocharacter.oppositeCocharacter := by
  apply BialgHom.eq_of_derivationComp_eq
  rw [BialgHom.derivationComp_conjCocharacter, t.derivationComp_cocharacter_unit,
    ← t.cocharacter_symm, t.symm.derivationComp_cocharacter_unit,
    ← Derivation.adjointRepresentation_apply, t.adjointRepresentation_weylPoint_h]

/-- **Naturality of the Weyl element** along a homomorphism of affine groups of finite type. -/
theorem weylPoint_map {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
    (t : IsSl2Triple h e f) (ψ : CommHopfAlgCat.of k H' ⟶ CommHopfAlgCat.of k H)
    (hψ : derivationCompLieHom (B := k) ψ.hom h ≠ 0) :
    (t.map (derivationCompLieHom (B := k) ψ.hom) hψ).weylPoint =
      BialgHom.mapDomain ψ.hom t.weylPoint := by
  rw [weylPoint_def, weylPoint_def, t.sl2CoordinateMap_map ψ hψ, CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- A tangent vector that commutes with `e` and `f` is fixed by the image of every rational point of
`SL₂` under the homomorphism of the `sl₂`-triple `(h, e, f)`. -/
theorem adjointRepresentation_mapDomain_sl2CoordinateMap_eq_self (t : IsSl2Triple h e f)
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)} (he : ⁅d, e⁆ = 0) (hf : ⁅d, f⁆ = 0)
    (g : WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k)) :
    Derivation.adjointRepresentation k H k (BialgHom.mapDomain t.sl2CoordinateMap.hom g) d = d := by
  refine adjointRepresentation_mapDomain_eq_self_of_forall_lie_eq_zero
    (SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 2)
    t.sl2CoordinateMap (fun y ↦ ?_) g
  have hh : ⁅d, h⁆ = 0 := by
    rw [← t.lie_e_f, leibniz_lie, he, hf, zero_lie, lie_zero, add_zero]
  rw [t.derivationComp_sl2CoordinateMap, t.isSl2TripleOrZero.toLieHom_apply k]
  simp only [lie_add, lie_smul, he, hf, hh]
  module

end IsSl2Triple
