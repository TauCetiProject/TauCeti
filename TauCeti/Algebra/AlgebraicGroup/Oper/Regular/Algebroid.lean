/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.AdjointConnection
public import TauCeti.Algebra.AlgebraicGroup.Oper.Algebroid

/-!
# The algebroid fibre of a regular oper

Let `D + A` be a connection with an oper symbol on the trivial `G`-torsor over the formal disc
`Spec S⟦t⟧`, as in `TauCeti.Algebra.AlgebraicGroup.Oper.Algebroid`. **Throughout this file, no
adjoint weight of the torus is allowed to pair to `-1` with `2ρ^∨`** (the hypothesis `hodd`). This
holds, for example, when the roots span the character lattice of the torus. It ensures that the
adjoint connection `∇_ad` maps `𝔫 ⊗ S⟦t⟧` into `𝔟 ⊗ S⟦t⟧`, without which neither the algebroid fibre
nor its anchor is defined. The anchor maps the algebroid fibre at `D + A`, the kernel of
`∇_ad : (𝔤/𝔫) ⊗ S⟦t⟧ → (𝔤/𝔟) ⊗ S⟦t⟧`, to the cokernel of `∇_ad : 𝔫 ⊗ S⟦t⟧ → 𝔟 ⊗ S⟦t⟧`. This cokernel
classifies the first-order deformations of `A` with the same constant symbol, modulo **infinitesimal
gauge transformations** by `N = U_G(2ρ^∨)`: the points of `N` over the dual numbers `S⟦t⟧[ε]` that
reduce to the identity modulo `ε`. In this file **deformations** of the oper are always meant in
this sense: the symbol is fixed, and neither the torus nor the points of `N(S⟦t⟧)` that fix `D + A`
are divided out. The file computes the kernel and the image of the anchor over the disc, and
compares both modules with those of the restriction of `D + A` to the punctured disc `Spec S⸨t⸩`.

**On the disc**, over a `ℚ`-algebra `S`, connections have no nontrivial deformations, and the
infinitesimal automorphisms of each are `Lie(G)(S)`, by evaluation at `t = 0`. So the anchor is
surjective, and its kernel is the image of `Lie(G)(S)`. Suppose moreover that the base ring is a
field, that `D + A` is an oper, that is, its symbol consists of units, and that `∑ᵢ fᵢ` belongs to
an `sl₂`-triple whose neutral element is the differential of `2ρ^∨`. Then this gives a short exact
sequence

```text
0 → Lie(G)(S) → ker (∇_ad on (𝔤/𝔫) ⊗ S⟦t⟧) → coker (∇_ad : 𝔫 ⊗ S⟦t⟧ → 𝔟 ⊗ S⟦t⟧) → 0.
```

**Restriction to the punctured disc** is injective on the algebroid fibres, and also on the
deformations when `S` has no additive torsion. In that case an element of the algebroid fibre at the
restricted oper comes from the disc exactly when its anchor is a deformation that comes from the
disc.

**Geometric interpretation.** Let the base ring be a field of characteristic zero, `G` of finite
type and the root datum adjoint, that is, the roots span the character lattice of the torus (so the
standing hypothesis on the weights holds), and suppose that `∑ᵢ fᵢ` belongs to an `sl₂`-triple as
above. Then every oper can be normalized to have symbol `1`, and normalized opers are isomorphic as
opers exactly when a point of `N` relates them, see
`TauCeti.Algebra.AlgebraicGroup.Oper.Normalization`. Moreover an oper has only the identity
automorphism (`IsSl2Triple.subsingleton_operGroupoid_hom`), so every isomorphism between two
first-order deformations of a normalized oper `D + A` is the identity modulo `ε`. Hence the
deformations above are the tangent vectors at `D + A` to the space of opers up to isomorphism. The
exact sequence is then the fibre at `D + A` of the one that expresses the Lie algebroid of the
regular isomonodromy groupoid as an extension of the tangent bundle of the space of regular opers by
the adjoint bundle of its universal `G`-torsor, and the statement about restriction says that this
algebroid consists of the elements of the algebroid over all opers whose anchor is tangent to the
regular ones. Without these further hypotheses the results below hold as stated, but the
deformations need not be such tangent vectors.

## Main definitions

* `Derivation.HasOperSymbol.regularIsotropyMap`: the map from `Lie(G)(S)` to the algebroid fibre,
  for a `ℚ`-algebra `S`.

## Main results

* `Derivation.HasOperSymbol.operAnchor_powerSeries_surjective`: the anchor is surjective on the
  disc, for a `ℚ`-algebra `S`.
* `Derivation.HasOperSymbol.exact_regularIsotropyMap_operAnchor`,
  `IsSl2Triple.regularIsotropyMap_injective`: exactness of the sequence for a `ℚ`-algebra `S`, the
  second for an oper over a base field and an `sl₂`-triple as above.
* `Derivation.HasOperSymbol.algebroidMap_ofPowerSeriesAlg_injective`,
  `Derivation.HasOperSymbol.deformationMap_ofPowerSeriesAlg_injective`: injectivity of the
  restriction to the punctured disc, on deformations when `S` has no additive torsion.
* `Derivation.HasOperSymbol.mem_range_algebroidMap_ofPowerSeriesAlg_iff`: the algebroid fibre on
  the disc as a fibre product, when `S` has no additive torsion.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.4, Proposition 4.4.3 and
  its proof.
-/

public section

open TauCeti RootPairing WithConv PowerSeries
open scoped LaurentSeries

universe u v w x y

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace Derivation.HasOperSymbol

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {S : Type y} [CommRing S] [Algebra R S]
  {A : Derivation R H (Bialgebra.CounitAlgebra R H S⟦X⟧)} {ψ : b.support → S⟦X⟧}
  (h : HasOperSymbol e A ψ)
  (hodd : ∀ χ : Multiplicative M,
    DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1 →
      Derivation.adjointWeightSpace π χ = ⊥)

section Rational

variable [Algebra ℚ S]

/-- **The anchor is surjective on the disc**, over a `ℚ`-algebra `S`: the first-order deformations
of the oper `D + A` with constant symbol, modulo infinitesimal gauge transformations by `N`, do not
deform its connection. -/
theorem operAnchor_powerSeries_surjective :
    Function.Surjective (h.operAnchor (d⁄dX.restrictScalars R) hodd) :=
  (h.operAnchor_surjective_iff _ hodd).mpr fun x _ ↦
    Derivation.adConnection_derivative_surjective A x

/-- The map from `Lie(G)(S)` to the algebroid fibre at `D + A` that sends `x₀` to the class of the
horizontal section `x` of `∇_ad` over the disc with `x(0) = x₀`. -/
noncomputable def regularIsotropyMap :
    Derivation R H (Bialgebra.CounitAlgebra R H S) →ₗ[R]
      LinearMap.ker (h.quotientAdConnection (d⁄dX.restrictScalars R) hodd) :=
  h.isotropyMap _ hodd ∘ₗ (Derivation.kerAdConnectionEquiv A).symm

/-- The map from `Lie(G)(S)` sends `x₀` to the class of the horizontal section with value `x₀` at
`t = 0`. -/
@[simp]
theorem coe_regularIsotropyMap_apply (x₀ : Derivation R H (Bialgebra.CounitAlgebra R H S)) :
    (h.regularIsotropyMap hodd x₀).val =
      Submodule.Quotient.mk ((Derivation.kerAdConnectionEquiv A).symm x₀).val := by
  rw [regularIsotropyMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_isotropyMap_apply]

/-- The map from `Lie(G)(S)` sends the value at `t = 0` of a horizontal section to its class. -/
@[simp]
theorem regularIsotropyMap_mapValue
    (x : LinearMap.ker ((d⁄dX.restrictScalars R : Derivation R S⟦X⟧ S⟦X⟧).adConnection A)) :
    h.regularIsotropyMap hodd (Derivation.mapValue (constantCoeffAlgHom R) x.val) =
      h.isotropyMap _ hodd x := by
  rw [regularIsotropyMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Derivation.kerAdConnectionEquiv_symm_mapValue]

/-- **The kernel of the anchor on the disc** is the image of `Lie(G)(S)`. -/
theorem exact_regularIsotropyMap_operAnchor :
    Function.Exact (h.regularIsotropyMap hodd)
      (h.operAnchor (d⁄dX.restrictScalars R) hodd) := by
  rw [regularIsotropyMap, LinearEquiv.precomp_exact_iff_exact]
  exact h.exact_isotropyMap_operAnchor _ hodd

end Rational

/-- **Restriction of algebroid fibres from the disc to the punctured disc is injective.** -/
theorem algebroidMap_ofPowerSeriesAlg_injective :
    Function.Injective (h.algebroidMap (d⁄dX.restrictScalars R) hodd
      (HahnSeries.ofPowerSeriesAlg ℤ R) (relativeLaurentSeriesDerivation_ofPowerSeriesAlg R S)) :=
  h.algebroidMap_injective _ hodd _ HahnSeries.ofPowerSeries_injective

/-- **Restriction of first-order deformations of an oper from the disc to the punctured disc is
injective**, when `S` has no additive torsion. The deformations have constant symbol and are taken
modulo infinitesimal gauge transformations by `N`. -/
theorem deformationMap_ofPowerSeriesAlg_injective [HasUniqueDiv S] :
    Function.Injective (h.deformationMap (d⁄dX.restrictScalars R) hodd
      (HahnSeries.ofPowerSeriesAlg ℤ R) (relativeLaurentSeriesDerivation_ofPowerSeriesAlg R S)) :=
  h.deformationMap_injective _ hodd _ HahnSeries.ofPowerSeries_injective fun _ _ ↦
    HopfAlgebra.adConnection_mem_range_mapValue_ofPowerSeriesAlg_iff.mp

/-- **The algebroid fibre at a regular oper.** Let `S` have no additive torsion. An element of the
algebroid fibre at the restriction of an oper to the punctured disc comes from the algebroid fibre
on the disc exactly when its anchor comes from a first-order deformation on the disc, with constant
symbol and modulo infinitesimal gauge transformations by `N`. -/
theorem mem_range_algebroidMap_ofPowerSeriesAlg_iff [HasUniqueDiv S]
    {y : LinearMap.ker ((h.mapValue (HahnSeries.ofPowerSeriesAlg ℤ R)).quotientAdConnection
      (relativeLaurentSeriesDerivation R S) hodd)} :
    y ∈ LinearMap.range (h.algebroidMap (d⁄dX.restrictScalars R) hodd
        (HahnSeries.ofPowerSeriesAlg ℤ R)
        (relativeLaurentSeriesDerivation_ofPowerSeriesAlg R S)) ↔
      (h.mapValue (HahnSeries.ofPowerSeriesAlg ℤ R)).operAnchor
          (relativeLaurentSeriesDerivation R S) hodd y ∈
        LinearMap.range (h.deformationMap (d⁄dX.restrictScalars R) hodd
          (HahnSeries.ofPowerSeriesAlg ℤ R)
          (relativeLaurentSeriesDerivation_ofPowerSeriesAlg R S)) :=
  h.mem_range_algebroidMap_iff _ hodd _ HahnSeries.ofPowerSeries_injective fun _ _ ↦
    HopfAlgebra.adConnection_mem_range_mapValue_ofPowerSeriesAlg_iff.mp

end Derivation.HasOperSymbol

namespace IsSl2Triple

open Derivation

variable {k H : Type u} {ι : Type v} {M : Type w} {N : Type x} [Field k]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [AddCommGroup N]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
      e₀ (∑ i, (e i 1 : Module.Dual k (Bialgebra.CotangentSpace k H))))
  {S : Type y} [CommRing S] [Algebra k S] [Algebra ℚ S]
  {A : Derivation k H (Bialgebra.CounitAlgebra k H S⟦X⟧)} {ψ : b.support → S⟦X⟧ˣ}
include t

/-- **The infinitesimal automorphisms `Lie(G)(S)` embed into the algebroid fibre at an oper on the
disc**, over a base field and for a `ℚ`-algebra `S`, when no adjoint weight pairs to `-1` with
`2ρ^∨` and `∑ᵢ fᵢ` belongs to an `sl₂`-triple whose neutral element is the differential of
`2ρ^∨`. -/
theorem regularIsotropyMap_injective (h : HasOperSymbol e A fun i ↦ ψ i)
    (hodd : ∀ χ : Multiplicative M,
      DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1 →
        Derivation.adjointWeightSpace π χ = ⊥) :
    Function.Injective (h.regularIsotropyMap hodd) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · have := (Bialgebra.CounitAlgebra.algEquivSelf k H S).injective.subsingleton
    exact fun x y _ ↦ Derivation.ext fun _ ↦ Subsingleton.elim _ _
  · -- The nontrivial `k`-algebra `S` contains `ℚ`, so `k` has characteristic zero.
    have := algebraRat.charZero S
    have := (algebraMap k S).charZero
    rw [HasOperSymbol.regularIsotropyMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
    exact (t.isotropyMap_injective _ h hodd).comp
      (Derivation.kerAdConnectionEquiv A).symm.injective

end IsSl2Triple
