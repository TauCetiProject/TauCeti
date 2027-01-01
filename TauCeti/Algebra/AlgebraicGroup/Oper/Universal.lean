/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.FunctionAlgebra
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.CompletedLaurentSeries.Basic

/-!
# The universal oper on the punctured disc

Let `G = Spec H` be an affine group scheme of finite type over a field `k` of characteristic zero,
with a homomorphism `T → G` from the split torus of a root datum whose roots span the character
lattice, and an `sl₂` triple `(2ρ^∨, e₀, ∑ᵢ fᵢ)` in the Lie algebra of `G`, as in
`TauCeti.Algebra.AlgebraicGroup.Oper.NormalForm`. Fix a basis `p` of the centralizer of `e₀`,
indexed by `κ`. The coordinate algebra `A` of `κ`-tuples of Laurent series over `k` is then the
algebra of functions on the opers on the punctured disc, by
`TauCeti.Algebra.AlgebraicGroup.Oper.FunctionAlgebra`.

This file constructs the **universal oper** `∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ`. Its coordinates are the universal
series `qⱼ = ∑ₙ q_(j,n) tⁿ`, whose coefficients are the coordinate functions. They have infinitely
many terms of negative exponent, so the universal oper is not defined over `A⸨t⸩`: it is an oper
over the larger differential algebra of completed Laurent series over `A`
(`TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries`), a compatible family of opers over the
Laurent series over the stages of `A`.

Let `S` be a discrete commutative `k`-algebra. Every oper on the trivial torsor over `S⸨t⸩` is
carried, by a unique element of the gauge group of opers, to the specialisation of the universal
oper along a unique continuous character `A → S`, which is the character attached to the oper by
`IsSl2Triple.operCharacterEquiv`.

Everything here is relative to the choice of the coordinate `t` and of the basis, and concerns the
trivial torsor.

## Main definitions

* `Derivation.universalOper`: the universal oper.

## Main results

* `Derivation.mapValue_proj_universalOper`: the universal oper in the stages.
* `Derivation.mapValue_mapCoeff_eval_universalOper`: every connection in Drinfeld–Sokolov form is a
  specialisation of the universal oper.
* `IsSl2Triple.isOper_universalOper`: the universal oper is an oper.
* `IsSl2Triple.operCoords_universalOper`: its coordinates are the universal tuple.
* `IsSl2Triple.exists_mem_operGaugeGroup_pointGauge_eq_mapValue_universalOper_iff`: an oper is
  carried to the specialisation of the universal oper along its character, and along no other.
* `IsSl2Triple.existsUnique_pointGauge_eq_mapValue_universalOper`: the universal property.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.4 and §4.3.1.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), Corollary 1.3.2.
-/

public section

open Derivation LieAlgebra TauCeti
open TauCeti.LaurentCoordinateAlgebra TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries
open scoped LaurentSeries

universe u v w x

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace Derivation

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  {P : RootDatum ι M N} {b : P.Base}
  (e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))
  {κ : Type*} [Fintype κ] (p : κ → Module.Dual R (Bialgebra.CotangentSpace R H))

/-- **The universal oper on the punctured disc**, relative to a family `p` of tangent vectors: the
connection `∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ` whose coordinates `qⱼ = ∑ₙ q_(j,n) tⁿ` are the universal tuple of
Laurent series. Its coefficients lie in the completed Laurent series over the coordinate algebra
of `κ`-tuples of Laurent series over `R`. In the applications `p` is a basis of the centralizer
of `e₀` in a principal `sl₂` triple. -/
noncomputable def universalOper :
    Derivation R H (Bialgebra.CounitAlgebra R H (CompletedLaurentSeries κ R)) :=
  operOfCoords e p (universalTuple R)

/-- The universal oper is the connection with the universal tuple as coordinates. -/
theorem universalOper_def : universalOper e p = operOfCoords e p (universalTuple R) :=
  (rfl)

/-- The image of the universal oper in the stage `N` is the connection whose coordinates are the
generic tuple of Laurent series with poles of order at most `N`. So the universal oper is the
compatible family of these connections. -/
@[simp]
theorem mapValue_proj_universalOper (N : ℕ) :
    Derivation.mapValue (CompletedLaurentSeries.proj N) (universalOper e p) =
      operOfCoords e p (genericTuple κ R N) := by
  rw [universalOper_def, mapValue_operOfCoords]
  congr 1 with j : 1
  simp

variable {S : Type*} [CommRing S] [Algebra R S]

/-- **Every connection `∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ` is a specialisation of the universal oper**, along the
evaluation of functions at the tuple `q` of Laurent series. -/
@[simp]
theorem mapValue_mapCoeff_eval_universalOper (q : κ → S⸨X⸩) :
    Derivation.mapValue (mapCoeff (eval q (exists_isPoleBound q))
      ((exists_isPoleBound q).imp fun _ hN _ ↦ eval_eq_zero_of_proj_eq_zero _ hN))
        (universalOper e p) = operOfCoords e p q := by
  rw [universalOper_def, mapValue_operOfCoords]
  congr 1 with j : 1
  simp

/-- The specialisation of the universal oper along a continuous character with values in a discrete
algebra is the connection with the corresponding tuple of Laurent series as coordinates. -/
theorem mapValue_mapCoeff_universalOper [TopologicalSpace S] [DiscreteTopology S]
    (χ : {χ : LaurentCoordinateAlgebra κ R →ₐ[R] S // Continuous χ}) :
    Derivation.mapValue (mapCoeff χ.val ((continuous_iff_exists_proj_eq_zero _).1 χ.property))
      (universalOper e p) = operOfCoords e p ((continuousCharacterEquiv S).symm χ) := by
  rw [universalOper_def, mapValue_operOfCoords]
  congr 1 with j : 1
  exact mapCoeff_universalTuple_of_continuous χ j

end Derivation

namespace IsSl2Triple

variable {k H : Type u} {ι : Type v} {M : Type w} {N : Type x} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [AddCommGroup N]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base} {κ : Type*} [Fintype κ]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

section Fin

variable [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
    e₀ (∑ i, (e i 1 : Module.Dual k (Bialgebra.CotangentSpace k H))))
include t

/-- The universal oper has symbol `1`. -/
theorem hasOperSymbol_one_universalOper {p : κ → 𝔤} (hp : ∀ j, p j ∈ (ad k 𝔤 e₀).ker) :
    HasOperSymbol e (universalOper e p) 1 :=
  t.hasOperSymbol_one_operOfCoords hp _

/-- The universal oper is an oper over the completed Laurent series. -/
theorem isOper_universalOper {p : κ → 𝔤} (hp : ∀ j, p j ∈ (ad k 𝔤 e₀).ker) :
    IsOper e (universalOper e p) :=
  t.isOper_operOfCoords hp _

end Fin

section Algebraic

variable [Algebra.FiniteType k H]
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
    e₀ (∑ i, (e i 1 : Module.Dual k (Bialgebra.CotangentSpace k H))))
  (hspan : P.rootSpan ℤ = ⊤)
  (p : Module.Basis κ k (ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) e₀).ker)

/-- The Drinfeld–Sokolov coordinates of the universal oper, for the derivative `d/dt` of completed
Laurent series, are the universal tuple. -/
@[simp]
theorem operCoords_universalOper :
    t.operCoords hspan ((derivative κ k).restrictScalars k) p
      (t.isOper_universalOper fun j ↦ (p j).property) = universalTuple k :=
  t.operCoords_operOfCoords hspan _ p _ _

variable {S : Type*} [CommRing S] [Algebra k S] [TopologicalSpace S] [DiscreteTopology S]
  {A : Derivation k H (Bialgebra.CounitAlgebra k H S⸨X⸩)}

/-- **Opers are specialisations of the universal oper along their characters**: an element of the
gauge group of opers carries an oper over `S⸨t⸩` to the specialisation of the universal oper along
a continuous character `χ` exactly when `χ` is the character of the oper. -/
theorem exists_mem_operGaugeGroup_pointGauge_eq_mapValue_universalOper_iff (hA : IsOper e A)
    (χ : {χ : LaurentCoordinateAlgebra κ k →ₐ[k] S // Continuous χ}) :
    (∃ g ∈ π.operGaugeGroup b S⸨X⸩, (relativeLaurentSeriesDerivation k S).pointGauge g A =
      Derivation.mapValue (mapCoeff χ.val ((continuous_iff_exists_proj_eq_zero _).1 χ.property))
        (universalOper e fun j ↦ (p j : 𝔤))) ↔
      t.operCharacterEquiv hspan p S (Quotient.mk _
        (OperGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) e ⟨A, hA⟩)) = χ := by
  rw [mapValue_mapCoeff_universalOper, operCharacterEquiv_apply, operClassEquiv_mk,
    ← Equiv.eq_symm_apply]
  refine ⟨fun ⟨g, hg, h⟩ ↦
    t.operCoords_eq_of_mem_operGaugeGroup_of_pointGauge_eq hspan _ p hA hg h, fun h ↦ h ▸ ?_⟩
  exact t.exists_mem_operGaugeGroup_pointGauge_eq_operOfCoords_operCoords hspan _ p hA

include t hspan in
/-- **Universality.** For a discrete algebra `S`, every oper over `S⸨t⸩` is carried by a unique
element of the gauge group of opers to the specialisation of the universal oper along a unique
continuous character of the coordinate algebra. -/
theorem existsUnique_pointGauge_eq_mapValue_universalOper (hA : IsOper e A) :
    ∃! gχ : WithConv (H →ₐ[k] S⸨X⸩) × {χ : LaurentCoordinateAlgebra κ k →ₐ[k] S // Continuous χ},
      gχ.1 ∈ π.operGaugeGroup b S⸨X⸩ ∧
        (relativeLaurentSeriesDerivation k S).pointGauge gχ.1 A = Derivation.mapValue
          (mapCoeff gχ.2.val ((continuous_iff_exists_proj_eq_zero _).1 gχ.2.property))
            (universalOper e fun j ↦ (p j : 𝔤)) := by
  simp_rw [mapValue_mapCoeff_universalOper]
  exact ((Equiv.refl _).prodCongr (continuousCharacterEquiv S).symm).bijective.existsUnique_iff.1
    (t.existsUnique_mem_operGaugeGroup_pointGauge_eq_operOfCoords hspan
      (relativeLaurentSeriesDerivation k S) p hA)

end Algebraic

end IsSl2Triple
