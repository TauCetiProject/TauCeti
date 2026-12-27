/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

/-!
# Cap products of simplices with ring-valued singular cochains

For a commutative ring `k`, a singular cochain with coefficients `𝟙_ (ModuleCat k)` is determined
by its values in `k` on singular simplices (`TauCeti.cochainValuesEquiv`). This file computes the
cap product along the unitors in these terms: capping a singular `(p + q)`-simplex `σ` with a
`p`-cochain `φ` gives the back `q`-face of `σ` with coefficient the value of `φ` on its front
`p`-face,
the cap product `σ ⌢ φ = φ(σ|[v₀, …, v_p]) σ|[v_p, …, v_{p+q}]` of Hatcher, Section 3.3. It is
the counterpart for cap products of
`TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal`.

The tensor unit `𝟙_ (ModuleCat k)` is `ModuleCat.of k k` by definition, and the cochains are given
directly to `cochainValuesEquiv k (ModuleCat.of k k)`, as for cup products.

## Main results

* `TopCat.capChain_ιChainComplex_one`: the cap product of a singular simplex and a cochain.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial TauCeti

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

/-- **The cap product of a simplex and a cochain**: with values in a commutative ring `k`, capping
a singular `(p + q)`-simplex `σ` with a `p`-cochain `φ` gives the back `q`-face of `σ` with
coefficient the value of `φ` on the front `p`-face of `σ`. -/
lemma capChain_ιChainComplex_one (p q n : ℕ) (h : p + q = n)
    (φ : ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).X p ⟶ 𝟙_ (ModuleCat.{w} k))
    (σ : (toSSet.obj X) _⦋n⦌) :
    (TauCeti.ChainComplex.capChain k (X.alexanderWhitneyDiagonal (λ_ _).inv)
        ((toSSet.obj X).chainComplexPairing (λ_ _).hom) p q n h φ).hom
        (((toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{w} k)) σ).hom 1) =
      ((toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{w} k))
          ((toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ)).hom
        (cochainValuesEquiv k (ModuleCat.of k k) (toSSet.obj X) p φ
          ((toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ)) := by
  rw [← ModuleCat.comp_apply, ιChainComplex_capChain_alexanderWhitneyDiagonal]
  -- `simp` does not unfold this composite through the unit object `𝟙_ (ModuleCat k)`, so the
  -- composite and the unitors are rewritten explicitly first.
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, ModuleCat.comp_apply, smul_eq_mul, mul_one,
    cochainValuesEquiv_apply]

end TopCat
