/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cokernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units

/-!
# The automorphisms of an elliptic curve acting on its points and its torsion

The automorphisms of an elliptic curve `W` fixing the point at infinity are the changes of
variables `α = (u, r, s, t)` fixing `W`, its stabilizer `W.autGroup`
(`TauCeti.Isogeny.Hom.autGroupEquivUnits`). Such an `α` acts on the points of `W` by the inverse
substitution `(x, y) ↦ (u⁻²(x - r), u⁻³(y - s(x - r) - t))`, and so on the `N`-torsion `W[N]` by a
`ZMod N`-linear automorphism. This is the action of `Aut(W)` on level-`N` structures: through
Mathlib's action of linear automorphisms on bases (`Module.Basis.smul_eq_map`), `Aut(W)` acts on
the ordered bases of `W[N]`.

This action is rigid. If `α ≠ 1`, then `α - 1` is an isogeny, and its degree is at most `4`: it is
`2 - t` for the trace `t` of `α`, and `|t| ≤ 2` as `α` has degree one. So `α` fixes at most four
points. For `N ≥ 3`, a basis of two points makes `W[N]` a group of order `N² > 4`, so `Aut(W)` acts
freely on such bases, and faithfully on `W[N]` when there is one. The bound is sharp: `-1` fixes the
`2`-torsion. Counting orbits, the number of ordered bases of `W[N]` is then the number of
`Aut(W)`-orbits of bases times `#Aut(W)`.

## Main definitions

* `TauCeti.Isogeny.Hom.autGroupToTorsionLinearEquiv`: the action of `W.autGroup` on `W[N]`, as a
  group homomorphism to the `ZMod N`-linear automorphisms of `W[N]`.

## Main results

* `TauCeti.Isogeny.Hom.eq_one_of_forall_mem_pointMap_eq_self`: an automorphism fixing every point
  of a subgroup of more than four points is the identity.
* `TauCeti.Isogeny.Hom.autGroupToTorsionLinearEquiv_smul_eq_self_iff`: for `N ≥ 3`, `Aut(W)` acts
  freely on the ordered bases of `W[N]` with two elements.
* `TauCeti.Isogeny.Hom.autGroupToTorsionLinearEquiv_injective`: for `N ≥ 3`, `Aut(W)` acts
  faithfully on `W[N]` if `W[N]` has a basis of two points.
* `TauCeti.Isogeny.Hom.natCard_orbitRel_quotient_mul_natCard_autGroup`: for `N ≥ 3`, the ordered
  bases of `W[N]` with two elements form free `Aut(W)`-orbits, so their number is the number of
  orbits times `#Aut(W)`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.3, III.10 and
  V.1.2.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 3.1.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F : Type*} [Field F] [DecidableEq F]

variable (W : WeierstrassCurve.Affine F) [W.IsElliptic] (N : ℕ)

/-- **The automorphisms of `W` act on its `N`-torsion** by `ZMod N`-linear automorphisms: a change
of variables `α` fixing `W` acts on `W[N]` through the point map of the automorphism
`TauCeti.Isogeny.Hom.autGroupToUnits W α` of `W`. -/
noncomputable def autGroupToTorsionLinearEquiv :
    W.autGroup →* (AddSubgroup.torsionBy W.Point (N : ℤ) ≃ₗ[ZMod N]
      AddSubgroup.torsionBy W.Point (N : ℤ)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).toMonoidHom.comp <|
    (Units.map (torsionRepresentation W N).toMonoidHom).comp (autGroupToUnits W)

/-- An automorphism acts on the `N`-torsion through its point map. -/
@[simp]
theorem coe_autGroupToTorsionLinearEquiv_apply (α : W.autGroup)
    (P : AddSubgroup.torsionBy W.Point (N : ℤ)) :
    (autGroupToTorsionLinearEquiv W N α P : W.Point) =
      (autGroupToUnits W α : Hom W W).pointMap P := by
  simp [autGroupToTorsionLinearEquiv]

variable {W N}

/-- **Rigidity of automorphisms**: an automorphism of an elliptic curve `W` fixing every point of a
subgroup of more than four points is the identity. Otherwise `α - 1` would be an isogeny of degree
at most `4` whose kernel contains the subgroup. -/
theorem eq_one_of_forall_mem_pointMap_eq_self {S : AddSubgroup W.Point} (hS : 4 < Nat.card S)
    {α : W.autGroup} (hα : ∀ P ∈ S, (autGroupToUnits W α : Hom W W).pointMap P = P) : α = 1 := by
  refine autGroupToUnits_injective W (Units.ext ?_)
  rw [_root_.map_one, Units.val_one]
  set f : Hom W W := (autGroupToUnits W α : Hom W W)
  have hf : f.degree = 1 := degree_coe_units _
  by_contra hne
  have hne' : f - 1 ≠ 0 := sub_ne_zero.2 hne
  have hle : S ≤ (f - 1).pointMapHom.ker := fun P hP ↦ by
    rw [mem_ker_pointMapHom_iff, sub_pointMap, hα P hP, one_def, id_pointMap, sub_self]
  have := (f - 1).finite_ker_pointMapHom hne'
  have hker : Nat.card (f - 1).pointMapHom.ker ≤ (f - 1).degree := by
    obtain ⟨φ, hφ⟩ := (eq_zero_or_exists_ofIsogeny (f - 1)).resolve_left hne'
    rw [hφ, ← card_ker_eq_card_ker_pointMapHom, degree_ofIsogeny]
    exact φ.card_ker_le_degree
  -- `deg (f - 1) = 2 - t` for the trace `t` of `f`, and `|t| ≤ 2`
  have hdeg : ((f - 1).degree : ℤ) ≤ 4 := by
    have ht := (abs_le.1 (abs_polar_degree_le_two_of_degree_eq_one hf)).1
    have hneg := QuadraticMap.polar_neg_right (degreeForm W W) f 1
    have hform : ⇑(degreeForm W W) = fun h : Hom W W ↦ (h.degree : ℤ) := funext degreeForm_apply
    rw [hform] at hneg
    rw [QuadraticMap.polar, ← sub_eq_add_neg, degree_neg, hf, one_def, degree_id, ← one_def,
      Nat.cast_one] at hneg
    linarith
  have := (AddSubgroup.card_le_of_le hle).trans hker
  omega

/-- **`Aut(W)` acts freely on level-`N` structures for `N ≥ 3`**: an automorphism of an elliptic
curve `W` fixing an ordered basis of two points of `W[N]` is the identity. -/
theorem autGroupToTorsionLinearEquiv_smul_eq_self_iff (hN : 3 ≤ N) {α : W.autGroup}
    (b : Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy W.Point (N : ℤ))) :
    autGroupToTorsionLinearEquiv W N α • b = b ↔ α = 1 := by
  refine ⟨fun h ↦ eq_one_of_forall_mem_pointMap_eq_self
    (S := AddSubgroup.torsionBy W.Point (N : ℤ)) ?_ fun P hP ↦ ?_,
    fun h ↦ by rw [h, _root_.map_one, one_smul]⟩
  · rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    nlinarith
  · -- the automorphism of the torsion fixes the basis `b`, hence every point of `W[N]`
    have hb : autGroupToTorsionLinearEquiv W N α = LinearEquiv.refl _ _ :=
      b.ext' fun i ↦ by
        simpa [Module.Basis.smul_eq_map] using congrArg (· i) h
    rw [← coe_autGroupToTorsionLinearEquiv_apply W N α ⟨P, hP⟩, hb, LinearEquiv.refl_apply]

/-- **`Aut(W)` acts faithfully on `W[N]` for `N ≥ 3`**, provided that `W[N]` has a basis of two
points over `ℤ/N`. -/
theorem autGroupToTorsionLinearEquiv_injective (hN : 3 ≤ N)
    (b : Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy W.Point (N : ℤ))) :
    Function.Injective (autGroupToTorsionLinearEquiv W N) :=
  (injective_iff_map_eq_one _).2 fun α hα ↦
    (autGroupToTorsionLinearEquiv_smul_eq_self_iff hN b).1 (by rw [hα, one_smul])

/-- **Counting level-`N` structures by `Aut(W)`-orbits**: for `N ≥ 3`, `Aut(W)` acts freely on the
ordered bases of `W[N]` with two elements, so their number is the number of `Aut(W)`-orbits of
bases times `#Aut(W)`. Both sides are `0` when `W[N]` has no such basis. -/
theorem natCard_orbitRel_quotient_mul_natCard_autGroup (hN : 3 ≤ N) :
    Nat.card (MulAction.orbitRel.Quotient (autGroupToTorsionLinearEquiv W N).range
        (Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy W.Point (N : ℤ)))) *
      Nat.card W.autGroup =
    Nat.card (Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy W.Point (N : ℤ))) := by
  rcases isEmpty_or_nonempty
    (Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy W.Point (N : ℤ))) with h | h
  · simp
  obtain ⟨b⟩ := h
  -- a linear automorphism fixing a basis is the identity
  have hfree : ∀ b' : Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy W.Point (N : ℤ)),
      MulAction.stabilizer (autGroupToTorsionLinearEquiv W N).range b' = ⊥ := fun b' ↦
    eq_bot_iff.2 fun g hg ↦ Subtype.ext <| b'.ext' fun i ↦ by
      simpa [Subgroup.smul_def, Module.Basis.smul_eq_map] using congrArg (· i) hg
  rw [Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hfree), Nat.card_prod,
    Nat.card_congr (MonoidHom.ofInjective (autGroupToTorsionLinearEquiv_injective hN b)).toEquiv]

end TauCeti.Isogeny.Hom
