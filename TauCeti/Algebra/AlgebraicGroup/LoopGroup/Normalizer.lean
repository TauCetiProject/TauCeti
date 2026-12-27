/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Translation
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.RingTheory.LaurentSeries.UnitOrder
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Centralizer

/-!
# Loops in the normalizer of a torus and the extended affine Weyl group

Let `G` be an affine group over an integral domain `k`, and let `T = D(X)` be a closed
diagonalizable subgroup which is its own centralizer, such as a split maximal torus of a reductive
group. Let `N` be its normalizer, `W` its Weyl group and `Y = Hom(X, ℤ)` its group of cocharacters.
This file proves

  `N(k[t, t⁻¹]) / T(k[t]) ≃ Y ⋊ W`  and  `N(k⸨t⸩) / T(k⟦t⟧) ≃ Y ⋊ W`.

In both cases, the class of `t^λ n` corresponds to `(λ, w)`, for a cocharacter `λ` and a point `n`
of `N` over `k` which acts on the characters by `w`
(`BialgHom.normalizerQuotientTranslationEquiv_mk`). The inclusion `k[t, t⁻¹] → k⸨t⸩` induces the
identity of `Y ⋊ W`. The translations are all cocharacters of `T`, and not only those of a derived
subgroup.

For polynomial loops no further hypothesis is needed, since a loop can be evaluated at `t = 1`. For
formal loops we assume that `N(k⸨t⸩)` acts on the characters through `W`. This holds if `k` is an
algebraically closed field and `G` is of finite type
(`BialgHom.range_universalNormalizerCharacterHom_of_isAlgClosed`).

If `k` has a nonzero nilpotent element `ε`, then the statements fail already for `𝔾ₘ`, because
`1 + ε t⁻¹` is not a power of `t` times a unit of `k⟦t⟧`.

## Main definitions

* `BialgHom.polynomialLoopNormalizerQuotientEquiv`: the isomorphism
  `N(k[t, t⁻¹]) / T(k[t]) ≃ Y ⋊ W`.
* `BialgHom.loopNormalizerQuotientEquiv`: the isomorphism `N(k⸨t⸩) / T(k⟦t⟧) ≃ Y ⋊ W`.

## Main results

* `BialgHom.coe_cocharacterPoint_genericUnit` and `BialgHom.coe_cocharacterPoint_unitX`: the
  translation by `λ` is the point `λ(t)`, that is, the loop `t^λ`.
* `BialgHom.loopNormalizerQuotientEquiv_mapValue_toLaurentSeriesAlgHom`: the inclusion
  `k[t, t⁻¹] → k⸨t⸩` induces the identity of `Y ⋊ W`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §1.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv
open scoped LaurentPolynomial LaurentSeries Polynomial PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in
-- `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace BialgHom

noncomputable section

universe u

variable {k H X : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π)

/-- The translation of a cocharacter `λ` by the unit `T` of `k[T;T⁻¹]` is the generic point of
`λ`. -/
theorem coe_cocharacterPoint_genericUnit (ψ : X →* Multiplicative ℤ) :
    (cocharacterPoint (B := .of k k[T;T⁻¹]) π (LaurentPolynomial.genericUnit k) ψ :
        WithConv (H →ₐ[k] k[T;T⁻¹])) = Cocharacter.genericPoint k (π.cocharacter ψ) :=
  (coe_cocharacterPoint _ _).trans (Cocharacter.genericPoint_eq_pointsHom _).symm

/-- The translation of a cocharacter `λ` by the unit `t` of `k⸨t⸩` is the loop `t^λ`. -/
theorem coe_cocharacterPoint_unitX (ψ : X →* Multiplicative ℤ) :
    (cocharacterPoint (B := .of k k⸨X⸩) π LaurentSeries.unitX ψ : WithConv (H →ₐ[k] k⸨X⸩)) =
      Cocharacter.loopPoint k (π.cocharacter ψ) :=
  (coe_cocharacterPoint _ _).trans (Cocharacter.loopPoint_def k _).symm

variable [IsDomain k]

/-- The points of `T` over `k[t]` are normal in the points over `k[t, t⁻¹]` of its normalizer. This
is an instance because `normal_integralTorusPoints` is not found for this algebra. -/
instance normal_integralTorusPoints_toLaurentAlg :
    (integralTorusPoints (B := .of k k[T;T⁻¹]) hπ (Polynomial.toLaurentAlg (R := k))).Normal :=
  normal_integralTorusPoints hπ _

/-- The points of `T` over `k⟦t⟧` are normal in the points over `k⸨t⸩` of its normalizer. This
is an instance because `normal_integralTorusPoints` is not found for this algebra. -/
instance normal_integralTorusPoints_ofPowerSeriesAlg :
    (integralTorusPoints (B := .of k k⸨X⸩) hπ (HahnSeries.ofPowerSeriesAlg ℤ k)).Normal :=
  normal_integralTorusPoints hπ _

variable (hZ : centralizerHopfIdeal π = HopfIdeal.kerOfSurjective π hπ)

/-- **Polynomial loops in the normalizer of a torus.** If the closed diagonalizable subgroup
`T = D(X)` is its own centralizer, then the points over `k[t, t⁻¹]` of its normalizer, modulo the
points of `T` over `k[t]`, are the semidirect product `Y ⋊ W` of the cocharacters of `T` by the Weyl
group. This is `BialgHom.normalizerQuotientTranslationEquiv` for `k[t] → k[t, t⁻¹]`, whose lemmas
compute it. -/
abbrev polynomialLoopNormalizerQuotientEquiv :
    π.universalNormalizerPoints (.of k k[T;T⁻¹]) ⧸
        integralTorusPoints (B := .of k k[T;T⁻¹]) hπ (Polynomial.toLaurentAlg (R := k)) ≃*
      (X →* Multiplicative ℤ) ⋊[(weylGroup π hπ).subtype.dualAction (Multiplicative ℤ)]
        weylGroup π hπ :=
  -- `by exact` records these proofs with the types of the hypotheses, which `rw` needs in order to
  -- apply the general lemmas.
  normalizerQuotientTranslationEquiv hπ (B := .of k k[T;T⁻¹])
    (i := Polynomial.toLaurentAlg (R := k)) (by exact Polynomial.toLaurent_injective)
    (by exact LaurentPolynomial.ker_unitOrderHom k) hZ
    (LaurentPolynomial.unitOrderHom_genericUnit k)
    (range_universalNormalizerCharacterHom_of_algHom hπ (.of k k[T;T⁻¹])
      (laurentEval (R := k) (1 : kˣ)))

variable (hW : (universalNormalizerCharacterHom hπ (.of k k⸨X⸩)).range = weylGroup π hπ)

/-- **Formal loops in the normalizer of a torus.** Suppose that the closed diagonalizable subgroup
`T = D(X)` is its own centralizer, and that the points over `k⸨t⸩` of its normalizer act on the
characters through the Weyl group. Then these points, modulo the points of `T` over `k⟦t⟧`, are the
semidirect product `Y ⋊ W` of the cocharacters of `T` by the Weyl group. This is
`BialgHom.normalizerQuotientTranslationEquiv` for `k⟦t⟧ → k⸨t⸩`, whose lemmas compute it. For `G` of
finite type over an algebraically closed field, the hypothesis `hW` is
`BialgHom.range_universalNormalizerCharacterHom_of_isAlgClosed`. -/
abbrev loopNormalizerQuotientEquiv :
    π.universalNormalizerPoints (.of k k⸨X⸩) ⧸
        integralTorusPoints (B := .of k k⸨X⸩) hπ (HahnSeries.ofPowerSeriesAlg ℤ k) ≃*
      (X →* Multiplicative ℤ) ⋊[(weylGroup π hπ).subtype.dualAction (Multiplicative ℤ)]
        weylGroup π hπ :=
  -- For `by exact`, see `polynomialLoopNormalizerQuotientEquiv`.
  normalizerQuotientTranslationEquiv hπ (B := .of k k⸨X⸩)
    (i := HahnSeries.ofPowerSeriesAlg ℤ k) (by exact HahnSeries.ofPowerSeries_injective)
    (by exact LaurentSeries.ker_unitOrderHom k) hZ (LaurentSeries.unitOrderHom_unitX k) hW

/-- **The coefficient inclusion is the identity of `Y ⋊ W`.** A polynomial loop in the normalizer
and the formal loop which it defines correspond to the same element of `Y ⋊ W`. -/
theorem loopNormalizerQuotientEquiv_mapValue_toLaurentSeriesAlgHom
    (n : π.universalNormalizerPoints (.of k k[T;T⁻¹])) :
    loopNormalizerQuotientEquiv hπ hZ hW
        ((⟨AlgHom.mapValue (LaurentPolynomial.toLaurentSeriesAlgHom k) n,
          mapValue_mem_universalNormalizerPoints π (A := .of k k[T;T⁻¹]) (B := .of k k⸨X⸩) _
            n.property⟩ : π.universalNormalizerPoints (.of k k⸨X⸩)) : _ ⧸ _) =
      polynomialLoopNormalizerQuotientEquiv hπ hZ (n : _ ⧸ _) :=
  normalizerQuotientTranslationEquiv_mapValue (B := .of k k[T;T⁻¹]) (B' := .of k k⸨X⸩) hπ
    (i := Polynomial.toLaurentAlg (R := k)) (i' := HahnSeries.ofPowerSeriesAlg ℤ k)
    _ _ hZ _ _ _ _ _ hW (LaurentPolynomial.toLaurentSeriesAlgHom k)
    ((Polynomial.coeToPowerSeries.algHom k).restrictScalars k)
    (AlgHom.ext fun p ↦ by simp [LaurentPolynomial.toLaurentSeries_toLaurent])
    (Units.ext (by simp [LaurentPolynomial.toLaurentSeries_T])) n

/-- The diagonal torus of `GLₙ` over an integral domain is its own centralizer. Hence the points of
its normalizer over `k[t, t⁻¹]`, modulo the diagonal matrices over `k[t]`, are `Y ⋊ W`. -/
example (n : ℕ) :
    Nonempty
      ((GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := n)).hom.universalNormalizerPoints
          (.of k k[T;T⁻¹]) ⧸
        integralTorusPoints (B := .of k k[T;T⁻¹])
          (GeneralLinear.diagonalTorusCoordinateMap_surjective k n)
          (Polynomial.toLaurentAlg (R := k)) ≃*
      (Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ) ⋊[(weylGroup _
          (GeneralLinear.diagonalTorusCoordinateMap_surjective k n)).subtype.dualAction
            (Multiplicative ℤ)]
        weylGroup _ (GeneralLinear.diagonalTorusCoordinateMap_surjective k n)) :=
  ⟨polynomialLoopNormalizerQuotientEquiv _ <| by
    rw [GeneralLinear.centralizerHopfIdeal_diagonalTorusCoordinateMap,
      GeneralLinear.diagonalTorusDefiningIdeal_eq_ker]⟩

end

end BialgHom
