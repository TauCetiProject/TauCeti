/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Groupoid
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra

/-!
# Opers on the punctured disc as characters of a topological algebra

Let `G = Spec H` be an affine group scheme of finite type over a field `k` of characteristic zero,
with a homomorphism `T → G` from the split torus of a root datum whose roots span the character
lattice, and an `sl₂` triple `(2ρ^∨, e₀, ∑ᵢ fᵢ)` in the Lie algebra of `G`, as in
`TauCeti.Algebra.AlgebraicGroup.Oper.NormalForm`. Fix a basis of the centralizer of `e₀`, indexed by
`κ`. For a commutative `k`-algebra `S`, the opers on the trivial torsor over the punctured disc
`Spec S⸨t⸩`, with the derivation `d/dt`, then have Drinfeld–Sokolov coordinates
`q : κ → S⸨t⸩`.

The coordinate algebra of such tuples is the topological algebra
`TauCeti.LaurentCoordinateAlgebra κ k`, the inverse limit of the polynomial algebras in the
coefficients `q_(j,n)` with `n ≥ -N`. So the isomorphism classes of opers over `S⸨t⸩` are the
continuous characters of this algebra with values in the discrete algebra `S`
(`IsSl2Triple.operCharacterEquiv`), naturally in `S`. In this sense, on discrete test algebras, it
is the algebra of functions on the opers on the punctured disc.

An oper over `S⸨t⸩` is **regular** when an element of the gauge group of opers carries it to the
base change of an oper on the disc `Spec S⟦t⟧`. The regular opers are those with coordinates in
`S⟦t⟧`, and in terms of characters they are those that factor through the first stage
`k[q_(j,n) : n ≥ 0]` of the limit
(`IsSl2Triple.exists_pointGauge_eq_mapValue_ofPowerSeriesAlg_iff_operCharacterEquiv`).

Everything here is relative to the choice of the coordinate `t` and of the basis, and concerns the
trivial torsor.

## Main definitions

* `IsSl2Triple.operCharacterEquiv`: the bijection from the isomorphism classes of opers on the
  punctured disc over `S` to the continuous characters with values in `S`.

## Main results

* `IsSl2Triple.operCharacterEquiv_mk_apply_coord`: the character of an oper sends `q_(j,n)` to the
  `n`-th coefficient of the `j`-th coordinate of the oper.
* `IsSl2Triple.operCharacterEquiv_map`: naturality in `S`.
* `IsSl2Triple.exists_pointGauge_eq_mapValue_ofPowerSeriesAlg_iff` and
  `IsSl2Triple.exists_pointGauge_eq_mapValue_ofPowerSeriesAlg_iff_operCharacterEquiv`: the regular
  opers in terms of coordinates and of characters.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.4 and §4.3.1.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §1.
-/

public section

open CategoryTheory Derivation HahnSeries LieAlgebra RootPairing TauCeti WithConv
open scoped LaurentSeries PowerSeries

universe u v w x

namespace IsSl2Triple

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {k H : Type u} {ι : Type v} {M : Type w} {N : Type x} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup M] [AddCommGroup N]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
    e₀ (∑ i, (e i 1 : Module.Dual k (Bialgebra.CotangentSpace k H))))
  (hspan : P.rootSpan ℤ = ⊤) {κ : Type*} [Fintype κ]
  (p : Module.Basis κ k (ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) e₀).ker)
  (S : Type*) [CommRing S] [Algebra k S]

section Character

variable [TopologicalSpace S] [DiscreteTopology S]

/-- **Opers on the punctured disc are continuous characters.** For a discrete `k`-algebra `S`, the
isomorphism classes of opers on the trivial torsor over `S⸨t⸩` are in bijection with the continuous
`k`-algebra maps to `S` from the coordinate algebra of `κ`-tuples of Laurent series. -/
noncomputable def operCharacterEquiv :
    Quotient (isIsomorphicSetoid ((relativeLaurentSeriesDerivation k S).OperGroupoid e)) ≃
      {χ : LaurentCoordinateAlgebra κ k →ₐ[k] S // Continuous χ} :=
  (t.operClassEquiv hspan (relativeLaurentSeriesDerivation k S) p).trans
    (LaurentCoordinateAlgebra.continuousCharacterEquiv S)

/-- The character of a class of opers is evaluation at its Drinfeld–Sokolov coordinates. -/
theorem operCharacterEquiv_apply
    (c : Quotient (isIsomorphicSetoid ((relativeLaurentSeriesDerivation k S).OperGroupoid e))) :
    t.operCharacterEquiv hspan p S c = LaurentCoordinateAlgebra.continuousCharacterEquiv S
      (t.operClassEquiv hspan (relativeLaurentSeriesDerivation k S) p c) :=
  (rfl)

/-- The character of an oper sends the function `q_(j,n)` to the coefficient of `tⁿ` in the `j`-th
Drinfeld–Sokolov coordinate of the oper. -/
@[simp]
theorem operCharacterEquiv_mk_apply_coord
    (A : {A : Derivation k H (Bialgebra.CounitAlgebra k H S⸨X⸩) // IsOper e A}) (j : κ) (n : ℤ) :
    (t.operCharacterEquiv hspan p S
        (Quotient.mk _ (OperGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) e A))).val
      (LaurentCoordinateAlgebra.coord j n) =
        (t.operCoords hspan (relativeLaurentSeriesDerivation k S) p A.property j).coeff n := by
  simp [operCharacterEquiv_apply]

/-- The class of opers with a given character is that of `∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ`, for the tuple `q` of
Laurent series corresponding to the character. -/
@[simp]
theorem operCharacterEquiv_symm_apply
    (χ : {χ : LaurentCoordinateAlgebra κ k →ₐ[k] S // Continuous χ}) :
    (t.operCharacterEquiv hspan p S).symm χ =
      Quotient.mk _ (OperGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) e
        ⟨operOfCoords e (fun j ↦ (p j : Module.Dual k (Bialgebra.CotangentSpace k H)))
          ((LaurentCoordinateAlgebra.continuousCharacterEquiv S).symm χ),
        t.isOper_operOfCoords (fun j ↦ (p j).property) _⟩) :=
  t.operClassEquiv_symm_apply hspan _ p _

variable {S}

/-- **Naturality in the coefficient algebra**: for a map `f : S → S'` of discrete `k`-algebras, the
character of the base change of an oper along `f` is its character followed by `f`. -/
theorem operCharacterEquiv_map {S' : Type*} [CommRing S'] [Algebra k S'] [TopologicalSpace S']
    [DiscreteTopology S'] (f : S →ₐ[k] S')
    (a : (relativeLaurentSeriesDerivation k S).OperGroupoid e) :
    (t.operCharacterEquiv hspan p S' (Quotient.mk _ ((OperGroupoid.map (mapAlgHom f)
      (relativeLaurentSeriesDerivation_mapAlgHom f)).obj a))).val =
        f.comp (t.operCharacterEquiv hspan p S (Quotient.mk _ a)).val := by
  obtain ⟨A, rfl⟩ := (OperGroupoid.objEquiv _ e).surjective a
  refine LaurentCoordinateAlgebra.algHom_ext_of_continuous
    (t.operCharacterEquiv hspan p S' _).property
    ((continuous_of_discreteTopology (f := f)).comp
      (t.operCharacterEquiv hspan p S _).property) fun j n ↦ ?_
  rw [OperGroupoid.map_obj_objEquiv, operCharacterEquiv_mk_apply_coord, AlgHom.comp_apply,
    operCharacterEquiv_mk_apply_coord, t.operCoords_mapValue hspan _ p (mapAlgHom f) _
      (relativeLaurentSeriesDerivation_mapAlgHom f) A.property]
  simp

end Character

/-! ### Regular opers -/

variable {S} {A : Derivation k H (Bialgebra.CounitAlgebra k H S⸨X⸩)}

/-- **The regular opers have regular coordinates**: an oper over `S⸨t⸩` is carried by an element of
the gauge group of opers to the base change of an oper over `S⟦t⟧` exactly when its Drinfeld–Sokolov
coordinates lie in `S⟦t⟧`. -/
theorem exists_pointGauge_eq_mapValue_ofPowerSeriesAlg_iff (hA : IsOper e A) :
    (∃ g ∈ π.operGaugeGroup b S⸨X⸩, ∃ A₀ : Derivation k H (Bialgebra.CounitAlgebra k H S⟦X⟧),
        IsOper e A₀ ∧ (relativeLaurentSeriesDerivation k S).pointGauge g A =
          Derivation.mapValue (ofPowerSeriesAlg ℤ k) A₀) ↔
      ∀ j, t.operCoords hspan (relativeLaurentSeriesDerivation k S) p hA j ∈
        Set.range (ofPowerSeries ℤ S) :=
  t.exists_pointGauge_eq_mapValue_iff hspan (PowerSeries.derivative.restrictScalars k) p
    (ofPowerSeriesAlg ℤ k) _ (relativeLaurentSeriesDerivation_ofPowerSeriesAlg k S) hA

/-- **The regular opers are the characters of the first stage**: an oper over `S⸨t⸩` is carried by
an element of the gauge group of opers to the base change of an oper over `S⟦t⟧` exactly when its
character factors through the projection to `k[q_(j,n) : n ≥ 0]`. -/
theorem exists_pointGauge_eq_mapValue_ofPowerSeriesAlg_iff_operCharacterEquiv
    [TopologicalSpace S] [DiscreteTopology S] (hA : IsOper e A) :
    (∃ g ∈ π.operGaugeGroup b S⸨X⸩, ∃ A₀ : Derivation k H (Bialgebra.CounitAlgebra k H S⟦X⟧),
        IsOper e A₀ ∧ (relativeLaurentSeriesDerivation k S).pointGauge g A =
          Derivation.mapValue (ofPowerSeriesAlg ℤ k) A₀) ↔
      ∀ x, LaurentCoordinateAlgebra.proj 0 x = 0 →
        (t.operCharacterEquiv hspan p S (Quotient.mk _
          (OperGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) e ⟨A, hA⟩))).val x = 0 := by
  rw [t.exists_pointGauge_eq_mapValue_ofPowerSeriesAlg_iff hspan p hA, operCharacterEquiv_apply,
    operClassEquiv_mk, LaurentCoordinateAlgebra.continuousCharacterEquiv_apply_coe,
    ← LaurentCoordinateAlgebra.isPoleBound_iff_eval_eq_zero,
    LaurentCoordinateAlgebra.isPoleBound_iff]
  exact forall_congr' fun j ↦ TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.trans (by simp)

end IsSl2Triple
