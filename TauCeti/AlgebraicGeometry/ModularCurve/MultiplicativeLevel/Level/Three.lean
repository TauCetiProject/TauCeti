/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GammaOneThreeForm
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.ClassifyingPoint
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Descent
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.FieldPoints
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Multiplicative level structures of level three are not rigid

Let `F` be a field with a primitive cube root of unity `ζ`. The elliptic curve `y² + y = x³` over
`F` has the point `(0, 0)` of order three, so it has the multiplicative level structure
`μ₃ ↪ E[3]`, `ζ ↦ (0, 0)`. The automorphism `(x, y) ↦ (ζ²x, y)` of the curve has order three and
fixes this point, hence the level structure.

So the multiplicative level problem of level three over `Ell/B` is not rigid for any scheme `B`
with a point at which `3` is invertible
(`TauCeti.AlgebraicGeometry.ModuliProblem.not_isRigid_multiplicativeLevel_three`): the example
lives over an algebraic closure of the residue field. In particular the problem is not
representable. This shows that the bound `N ≥ 4` in the rigidity theorem
`ModuliProblem.isRigid_multiplicativeLevel`, and in the construction of the fine moduli scheme
`Y_μ(N)`, cannot be improved to `N ≥ 3`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §2.7.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite WeierstrassCurve

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {F : Type u} [Field F] {ζ : F}

/-- A change of variables `(x, y) ↦ (u²x, u³y + u²sx)` carrying `W` to `V` carries a level structure
with value `(0, 0)` at `ζ` to one with value `(0, 0)` at `ζ`. -/
private theorem coe_multiplicativeLevelEquivExactOrder_map_eq_some_zero [DecidableEq F] {N : ℕ}
    [NeZero N] (hζ : IsPrimitiveRoot ζ N) {V W : WeierstrassCurve F} [V.IsElliptic] [W.IsElliptic]
    {C : VariableChange F} (hr : C.r = 0) (ht : C.t = 0) (h : V = C • W)
    (hV : V.toAffine.Nonsingular 0 0) (hW : W.toAffine.Nonsingular 0 0)
    {α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj)}
    (hα : (W.multiplicativeLevelEquivExactOrder hζ α).val = .some 0 0 hW) :
    (V.multiplicativeLevelEquivExactOrder hζ ((multiplicativeLevel (Spec (.of F)) N).map
      (eqToHom (toEllObj_congr h) ≫ (W.toEllObjVariableChangeIso C).hom).op α)).val =
        .some 0 0 hV := by
  subst h
  apply (Affine.Point.equivVariableChange W C).injective
  rw [eqToHom_refl, Category.id_comp,
    equivVariableChange_multiplicativeLevelEquivExactOrder_map, hα]
  simp [hr, ht]

/-- Over a field with a primitive cube root of unity `ζ`, the automorphism `(x, y) ↦ (ζ²x, y)` of
`y² + y = x³` fixes the level structure `μ₃ ↪ E[3]` which carries `ζ` to the point `(0, 0)`. -/
private theorem not_isRigid_multiplicativeLevel_three_of_isPrimitiveRoot
    (hζ : IsPrimitiveRoot ζ 3) : ¬ (multiplicativeLevel (Spec (.of F)) 3).IsRigid := by
  classical
  intro hP
  let W := gammaOneThreeForm (0 : F) 1
  have h3 : (3 : F) ≠ 0 := by exact_mod_cast hζ.neZero'.out
  have : W.IsElliptic := ⟨by
    rw [gammaOneThreeForm_Δ, isUnit_iff_ne_zero]
    intro h
    exact pow_ne_zero 3 h3 (by linear_combination -h)⟩
  let C : VariableChange F := ⟨(hζ.isUnit (by norm_num)).unit, 0, 0, 0⟩
  have hCu : (C.u : F) = ζ := by simp [C]
  have hr : C.r = 0 := by simp [C]
  have hs : C.s = 0 := by simp [C]
  have ht : C.t = 0 := by simp [C]
  have hC : C • W = W := by
    have hu : (C.u : F) ^ 3 = 1 := by rw [hCu, hζ.pow_eq_one]
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, W, hu, hr, hs, ht]
  let α := (W.multiplicativeLevelEquivExactOrder hζ).symm
    ⟨_, addOrderOf_gammaOneThreeForm_zero 0 one_ne_zero⟩
  have hα : (W.multiplicativeLevelEquivExactOrder hζ α).val =
      .some 0 0 (nonsingular_gammaOneThreeForm_zero 0 one_ne_zero) := by
    simp [α]
  have hC1 : C = 1 := by
    refine hP.eq_one_of_map_eq hC α ((W.multiplicativeLevelEquivExactOrder hζ).injective <|
      Subtype.ext ?_)
    rw [hα]
    exact coe_multiplicativeLevelEquivExactOrder_map_eq_some_zero hζ hr ht hC.symm _ _ hα
  exact hζ.ne_one (by norm_num) (by rw [← hCu, hC1, VariableChange.one_def, Units.val_one])

/-- **Multiplicative level structures of level three are not rigid** over a scheme `B` with a point
at which `3` is invertible: over an algebraic closure of its residue field, the automorphism
`(x, y) ↦ (ζ²x, y)` of `y² + y = x³` fixes the level structure `μ₃ ↪ E[3]`, `ζ ↦ (0, 0)`. -/
theorem not_isRigid_multiplicativeLevel_three {B : Scheme.{u}} {b : B}
    (hb : (3 : B.residueField b) ≠ 0) : ¬ (multiplicativeLevel B 3).IsRigid := by
  intro hP
  let K := AlgebraicClosure (B.residueField b)
  have : NeZero ((3 : ℕ) : K) := ⟨by
    rw [← map_natCast (algebraMap (B.residueField b) K)]
    exact (map_ne_zero _).mpr (by exact_mod_cast hb)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  let p : Spec (.of K) ⟶ B := B.fromSpecAlgebraicClosure b
  exact not_isRigid_multiplicativeLevel_three_of_isPrimitiveRoot hζ
    ((hP.restrict p).of_hom (multiplicativeLevelRestrictIso p).inv)

end TauCeti.AlgebraicGeometry.ModuliProblem
