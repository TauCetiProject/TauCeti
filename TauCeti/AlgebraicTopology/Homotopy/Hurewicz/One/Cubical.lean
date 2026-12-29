/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Comparison
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Cube.Pair
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Sign

/-!
# The cubical and singular Hurewicz maps in degree one

A loop `p : Ω^ (Fin 1) X x` has two homology classes:

* its **cubical Hurewicz class** `GenLoop.cubicalHurewicz k p`, the class of the `1`-cube `p`
  itself, which is a cycle of the normalized cubical chains of `X`;
* its **Hurewicz class** `GenLoop.hurewicz R p` in simplicial singular homology, the image of the
  generator of `H₁(I¹, ∂I¹; R) ≅ R` under `p : (I¹, ∂I¹) ⟶ (X, {x})`.

The cubical–simplicial comparison `TauCeti.singularCubicalHomologyIso` identifies them,
over every ring `k` up to the sign `-1` (`GenLoop.singularCubicalHomologyIso_inv_cubicalHurewicz`).
This is the case `n = 0` of the comparison in degree `n + 1`, where the sign is
`(-1) ^ ((n + 1) (n + 2) / 2)` (`GenLoop.hurewicz_hom_one_eq_neg_one_pow_smul_cubicalHurewicz`).

A third class is the one of Tau Ceti's degree-one Hurewicz isomorphism
`TauCeti.HurewiczOne.hurewiczHomologyAddEquiv : π₁(X, x)ᵃᵇ ≃+ H₁(X; ℤ)`, the class of the singular
`1`-simplex traced by the loop, which is minus the Hurewicz class
(`GenLoop.hurewicz_eq_neg_ιHomology₁`). Composing that isomorphism with the comparison gives its
cubical form `TauCeti.HurewiczOne.hurewiczCubicalHomologyAddEquiv : π₁(X, x)ᵃᵇ ≃+ H^□₁(X; ℤ)` for a
path-connected space, with no further sign or map. It sends the class of a loop to the
class of the same loop read as a `1`-cube: the cubical boundary of a `1`-cube `c` is
`c(1) - c(0)`, as the simplicial boundary of a `1`-simplex `σ` is `σ(1) - σ(0)`. It is natural in
based maps and independent of the base point, as the singular isomorphism is.

## Main results

* `GenLoop.singularCubicalHomologyIso_inv_cubicalHurewicz`: the comparison carries the cubical
  Hurewicz class of a loop to minus its Hurewicz class.
* `GenLoop.singularCubicalHomologyIso_inv_cubicalHurewicz_eq_loopClass`: the comparison carries it
  to the class of the singular `1`-simplex traced by the loop, over every ring `k`.
* `HomotopyGroup.singularCubicalHomologyIso_inv_cubicalHurewicz`,
  `HomotopyGroup.singularCubicalHomologyIso_inv_cubicalHurewiczHom`: the same for the Hurewicz maps
  and homomorphisms on `π₁(X, x)`.
* `TauCeti.HurewiczOne.hurewiczCubicalHomologyAddEquiv`: the degree-one Hurewicz isomorphism in
  cubical homology, and `TauCeti.HurewiczOne.hurewiczCubicalHomologyAddEquiv_ofMul_of_mk`, its value
  on a loop.
* `TauCeti.HurewiczOne.homologyMap_hurewiczCubicalHomologyAddEquiv_mapOfEq`,
  `TauCeti.HurewiczOne.hurewiczCubicalHomologyAddEquiv_fundamentalGroupMulEquivOfPath`: its
  naturality in based maps and its independence of the base point.
* `HomotopyGroup.cubicalHurewiczHom_zero_eq_hurewiczCubicalHomologyAddEquiv`: the cubical
  Hurewicz homomorphism on `π₁(X, x)` is the cubical Hurewicz isomorphism.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 2A.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti
open scoped Topology.Homotopy

universe u

namespace GenLoop

variable (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X] {x : X}

/-- **The degree-one cubical and singular Hurewicz classes agree up to sign**: over every ring `k`,
the cubical–simplicial comparison carries the cubical Hurewicz class of a loop `p : Ω^ (Fin 1) X x`,
the class of the `1`-cube `p`, to minus its Hurewicz class in simplicial singular homology. -/
theorem singularCubicalHomologyIso_inv_cubicalHurewicz (p : Ω^ (Fin 1) X x) :
    (singularCubicalHomologyIso k (TopCat.of X) 1).inv (cubicalHurewicz k p) =
      -(hurewicz (ModuleCat.of k k) p).hom 1 := by
  -- The sign `(-1) ^ ((0 + 1) * (0 + 2) / 2)` of the general comparison is `-1`.
  have h := hurewicz_hom_one_eq_neg_one_pow_smul_cubicalHurewicz k p
  rw [show (0 + 1) * (0 + 2) / 2 = 1 from rfl, pow_one, neg_one_smul] at h
  exact neg_eq_iff_eq_neg.1 h.symm

/-- **The cubical class of a loop is the class of the loop.** Over every ring `k`, the
cubical–simplicial comparison carries the class of the `1`-cube `p` to the class of the singular
`1`-simplex that the loop `p` traces: the two signs relating these classes to the Hurewicz class
cancel. -/
theorem singularCubicalHomologyIso_inv_cubicalHurewicz_eq_loopClass (p : Ω^ (Fin 1) X x) :
    (singularCubicalHomologyIso k (TopCat.of X) 1).inv (cubicalHurewicz k p) =
      HurewiczOne.H₁AddEquivHomology k (TopCat.of X)
        (HurewiczOne.loopClass k (genLoopEquivOfUnique (Fin 1) p)) := by
  rw [singularCubicalHomologyIso_inv_cubicalHurewicz]
  -- The Hurewicz class lives in `singularHomologyFunctor` in degree `0 + 1`, the class of the loop
  -- in the homology of `singularChains` in degree `1`. These agree only by unfolding, so the
  -- comparison is applied as a term rather than rewritten.
  exact neg_eq_iff_eq_neg.2 (hurewicz_hom_one_eq_neg_loopClass k p)

end GenLoop

namespace HomotopyGroup

variable (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X] {x : X}

/-- **The degree-one cubical and singular Hurewicz maps agree up to sign**: over every ring `k`, the
cubical–simplicial comparison carries the cubical Hurewicz class of `a ∈ π₁(X, x)` to minus its
Hurewicz class in simplicial singular homology. -/
theorem singularCubicalHomologyIso_inv_cubicalHurewicz (a : HomotopyGroup (Fin 1) X x) :
    (singularCubicalHomologyIso k (TopCat.of X) 1).inv (cubicalHurewicz k 0 a) =
      -(hurewicz (ModuleCat.of k k) 0 a).hom 1 :=
  Quotient.inductionOn a fun p ↦ by
    rw [cubicalHurewicz_mk, hurewicz_mk]
    exact GenLoop.singularCubicalHomologyIso_inv_cubicalHurewicz k p

/-- **The degree-one cubical and singular Hurewicz homomorphisms agree up to sign**: over every
ring `k`, the cubical–simplicial comparison carries the cubical Hurewicz class of `a ∈ π₁(X, x)` to
minus its Hurewicz class in simplicial singular homology. -/
theorem singularCubicalHomologyIso_inv_cubicalHurewiczHom
    (a : Additive (HomotopyGroup (Fin 1) X x)) :
    (singularCubicalHomologyIso k (TopCat.of X) 1).inv (cubicalHurewiczHom k 0 a) =
      -(hurewiczHom (ModuleCat.of k k) 0 a).hom 1 := by
  rw [cubicalHurewiczHom_apply, hurewiczHom_apply]
  exact singularCubicalHomologyIso_inv_cubicalHurewicz k a.toMul

end HomotopyGroup

/-! ### The cubical form of the degree-one Hurewicz isomorphism -/

namespace TauCeti.HurewiczOne

variable {X : TopCat.{0}}

/-- **The degree-one Hurewicz isomorphism in cubical homology**: for a path-connected space `X`
with a base point `x`, the Hurewicz isomorphism `π₁(X, x)ᵃᵇ ≃+ H₁(X; ℤ)` followed by the
cubical–simplicial comparison `H₁(X; ℤ) ≅ H^□₁(X; ℤ)`. It sends the class of a loop to the
class of the same loop read as a `1`-cube (`hurewiczCubicalHomologyAddEquiv_ofMul_of_mk`). -/
def hurewiczCubicalHomologyAddEquiv [PathConnectedSpace X] (x : X) :
    Additive (Group.Abelianization (FundamentalGroup X x)) ≃+
      ((normalizedCubicalChainComplex ℤ).obj X).homology 1 :=
  (hurewiczHomologyAddEquiv x (.refl ℤ)).trans
    (singularCubicalHomologyIso ℤ X 1).toLinearEquiv.toAddEquiv

/-- The cubical Hurewicz isomorphism is the singular one followed by the cubical–simplicial
comparison. -/
theorem hurewiczCubicalHomologyAddEquiv_apply [PathConnectedSpace X] {x : X}
    (a : Additive (Group.Abelianization (FundamentalGroup X x))) :
    hurewiczCubicalHomologyAddEquiv x a =
      (singularCubicalHomologyIso ℤ X 1).hom (hurewiczHomologyAddEquiv x (.refl ℤ) a) := by
  rw [hurewiczCubicalHomologyAddEquiv, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, Iso.toLinearEquiv_apply]

/-- **The cubical Hurewicz isomorphism on a loop**: the class of a loop `γ` goes to the
cubical class of `γ` read as a `1`-cube. -/
@[simp]
theorem hurewiczCubicalHomologyAddEquiv_ofMul_of_mk [PathConnectedSpace X] {x : X}
    (γ : Path x x) :
    hurewiczCubicalHomologyAddEquiv x (Additive.ofMul ((Group.Abelianization.of :
      FundamentalGroup X x →* _) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      GenLoop.cubicalHurewicz ℤ ((genLoopEquivOfUnique (Fin 1)).symm γ) := by
  set p := (genLoopEquivOfUnique (Fin 1)).symm γ
  -- The comparison carries the cubical class of `p` to the singular class of `γ`.
  have h := GenLoop.singularCubicalHomologyIso_inv_cubicalHurewicz_eq_loopClass ℤ p
  rw [Equiv.apply_symm_apply] at h
  rw [hurewiczCubicalHomologyAddEquiv_apply, hurewiczHomologyAddEquiv_ofMul_of_mk,
    ← h, Iso.inv_hom_id_apply]

/-- The inverse of the cubical Hurewicz isomorphism sends the cubical class of a loop read as a
`1`-cube to the class of the loop. -/
theorem hurewiczCubicalHomologyAddEquiv_symm_cubicalHurewicz [PathConnectedSpace X] {x : X}
    (p : Ω^ (Fin 1) X x) :
    (hurewiczCubicalHomologyAddEquiv x).symm (GenLoop.cubicalHurewicz ℤ p) =
      Additive.ofMul ((Group.Abelianization.of : FundamentalGroup X x →* _)
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (genLoopEquivOfUnique (Fin 1) p)))) := by
  rw [AddEquiv.symm_apply_eq, hurewiczCubicalHomologyAddEquiv_ofMul_of_mk,
    Equiv.symm_apply_apply]

variable {Y : TopCat.{0}} (f : X ⟶ Y)

/-- **Naturality of the cubical Hurewicz isomorphism** in based maps: for a continuous map
carrying the base point `x` to a prescribed base point `y` of the target. -/
theorem homologyMap_hurewiczCubicalHomologyAddEquiv_mapOfEq [PathConnectedSpace X]
    [PathConnectedSpace Y] {x : X} {y : Y} (h : f x = y)
    (a : Additive (Group.Abelianization (FundamentalGroup X x))) :
    (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex ℤ).map f) 1).hom
        (hurewiczCubicalHomologyAddEquiv x a) =
      hurewiczCubicalHomologyAddEquiv y (Additive.ofMul (Group.Abelianization.map
        (FundamentalGroup.mapOfEq f.hom h) a.toMul)) := by
  rw [hurewiczCubicalHomologyAddEquiv_apply, hurewiczCubicalHomologyAddEquiv_apply,
    ← homologyMap_hurewiczHomologyAddEquiv_mapOfEq f h (.refl ℤ), ← ModuleCat.comp_apply,
    ← ModuleCat.comp_apply, singularCubicalHomologyIso_hom_naturality]

/-- **Naturality of the cubical Hurewicz isomorphism** of path-connected spaces. -/
theorem homologyMap_hurewiczCubicalHomologyAddEquiv [PathConnectedSpace X]
    [PathConnectedSpace Y] {x : X} (a : Additive (Group.Abelianization (FundamentalGroup X x))) :
    (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex ℤ).map f) 1).hom
        (hurewiczCubicalHomologyAddEquiv x a) =
      hurewiczCubicalHomologyAddEquiv (f x) (Additive.ofMul (Group.Abelianization.map
        (FundamentalGroup.map f.hom x) a.toMul)) := by
  rw [hurewiczCubicalHomologyAddEquiv_apply, hurewiczCubicalHomologyAddEquiv_apply,
    ← homologyMap_hurewiczHomologyAddEquiv f (.refl ℤ), ← ModuleCat.comp_apply,
    ← ModuleCat.comp_apply,
    singularCubicalHomologyIso_hom_naturality]

/-- **Independence of the base point**: changing the base point along a path does not change the
cubical homology class supplied by the cubical Hurewicz isomorphism. -/
theorem hurewiczCubicalHomologyAddEquiv_fundamentalGroupMulEquivOfPath [PathConnectedSpace X]
    {x x' : X} (p : Path x x') (a : FundamentalGroup X x) :
    hurewiczCubicalHomologyAddEquiv x' (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p a))) =
      hurewiczCubicalHomologyAddEquiv x (Additive.ofMul (Group.Abelianization.of a)) := by
  rw [hurewiczCubicalHomologyAddEquiv_apply, hurewiczCubicalHomologyAddEquiv_apply,
    hurewiczHomologyAddEquiv_fundamentalGroupMulEquivOfPath]

end TauCeti.HurewiczOne

namespace HomotopyGroup

open TauCeti.HurewiczOne

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X}

/-- **The cubical Hurewicz map in degree one is the cubical Hurewicz isomorphism**: on
`π₁(X, x)`, the cubical Hurewicz homomorphism `HomotopyGroup.cubicalHurewiczHom` with integer
coefficients, sending a loop to the class of the `1`-cube it is, is
`TauCeti.HurewiczOne.hurewiczCubicalHomologyAddEquiv` on the abelianization. -/
theorem cubicalHurewiczHom_zero_eq_hurewiczCubicalHomologyAddEquiv
    (a : Additive (HomotopyGroup (Fin 1) X x)) :
    cubicalHurewiczHom ℤ 0 a =
      hurewiczCubicalHomologyAddEquiv (X := TopCat.of X) x (Additive.ofMul (Group.Abelianization.of
        (homotopyGroupOfUniqueMulEquivFundamentalGroup (Fin 1) a.toMul))) := by
  rw [hurewiczCubicalHomologyAddEquiv_apply,
    ← Iso.inv_hom_id_apply (singularCubicalHomologyIso ℤ (TopCat.of X) 1)
      (cubicalHurewiczHom ℤ 0 a),
    singularCubicalHomologyIso_inv_cubicalHurewiczHom]
  -- As in `GenLoop.singularCubicalHomologyIso_inv_cubicalHurewicz_eq_loopClass`, the homology
  -- groups of the two Hurewicz classes agree only by unfolding, so the last step is a term.
  exact congrArg _ (neg_eq_iff_eq_neg.2 (hurewiczHom_hom_one_eq_neg_hurewiczHomologyAddEquiv a))

end HomotopyGroup
