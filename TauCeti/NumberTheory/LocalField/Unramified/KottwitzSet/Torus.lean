/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.NewtonSlopes
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet

/-!
# Kottwitz's set `B(T)` of an unramified torus

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ` the Frobenius of `Breve E` over `E`. Let `T = Spec H` be a torus over `E` which
splits over `Breve E`: the group-like elements span `Breve E ⊗[E] H`, and the group `X` that they
form, the group of characters of `T` over `Breve E`, is finitely generated and torsion-free. Such
tori are called unramified. Let `X_* = Hom(X, ℤ)` be the group of cocharacters.

This file proves the following results of Kottwitz.

* **The Kottwitz map is a bijection** from `B(T)` to the coinvariants of `σ` on `X_*`. It sends the
  class of `b` to the class of the cocharacter `χ ↦ v(χ(b))`, where `v` is the normalized valuation
  of `Breve E`. The inverse sends the class of `λ` to the class of `λ(π)`, for any uniformizer `π`
  of `E`.
* **The average of the cocharacter gives the slopes.** The Newton point `ν` of the class of `b` is
  defined here as the average of the cocharacter of `b` over the powers of `σ`; so for the class
  that corresponds to `λ` it is the average of `λ`. It gives the slopes of every representation of
  `T`: in the isocrystal attached to a representation `V` and to `b`, the weight space of `χ` has
  the slope `⟨ν, χ⟩`. This is the property by which Kottwitz defines Newton points. That it
  determines `ν` is not proved here.

The bijection rests on Lang's theorem for the units of `Breve E`: for `n ≠ 0`, every unit of the
valuation ring has the form `z / σⁿ z`
(`TauCeti.MaxUnramifiedCompletion.ker_normalizedValuation_subset_range_commutatorMap_iterate`).

If `σ` acts on `X` by inversion, as for the norm-one torus of the unramified quadratic extension of
`E`, then `B(T)` is `X_* / 2 X_*`, although all Newton points vanish. So the Newton point does not
determine the class.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.torusKottwitzEquiv`: the bijection from `B(T)` to the
  coinvariants of `σ` on `X_*`.
* `TauCeti.MaxUnramifiedCompletion.torusKottwitzMulEquiv`: the Kottwitz map as a group isomorphism.
* `TauCeti.MaxUnramifiedCompletion.torusNewtonPoint`: the Newton point of a class in `B(T)`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.rationalCocharacterRepresentation_torusNewtonPoint`: Newton
  points are invariant under Frobenius.
* `TauCeti.MaxUnramifiedCompletion.torusNewtonPoint_torusKottwitzEquiv_symm_mk`: the Newton point of
  the class that corresponds to `λ` is the average of `λ`.
* `TauCeti.MaxUnramifiedCompletion.torusKottwitzEquiv_mapDomain`,
  `TauCeti.MaxUnramifiedCompletion.torusNewtonPoint_mapDomain`: naturality in `T`.
* `TauCeti.MaxUnramifiedCompletion.isSlopeCocharacter_torusNewtonPoint`: the Newton point of a class
  gives the slopes of the representations of `T`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSet_mk_eq_mk_iff_of_smul_eq_inv`,
  `TauCeti.MaxUnramifiedCompletion.torusNewtonPoint_eq_zero_of_smul_eq_inv`: if `σ` acts on `X` by
  inversion, the classes are determined by their cocharacters modulo `2`, and all Newton points
  vanish.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 2.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  255–339, Sections 4 and 7.
-/

public section

open Function Representation ValuativeRel WithConv
open TauCeti.MultiplicativeType
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-! ### The Kottwitz map -/

variable {H : Type*} [CommRing H] [HopfAlgebra E H]
  (hsplit : SplitsOver E (Breve E) H)
  [Group.FG (CharacterGroup E (Breve E) H)]

section Kottwitz

variable [IsMulTorsionFree (CharacterGroup E (Breve E) H)]

/-- **The Kottwitz map of an unramified torus.** Let `T = Spec H` be a torus over `E` which splits
over `Breve E`: the group `X` of its characters over `Breve E` spans `Breve E ⊗[E] H` and is
finitely generated and torsion-free. Then Kottwitz's set `B(T)` is in bijection with the
coinvariants of Frobenius on the group `Hom(X, ℤ)` of cocharacters. The class of `b` goes to the
class of the cocharacter `χ ↦ v(χ(b))`, for the normalized valuation `v` of `Breve E`. -/
noncomputable def torusKottwitzEquiv :
    KottwitzSet E H ≃ (cocharacterAut H (frobenius E)).zpowersRepresentation.Coinvariants :=
  twistedConjClassesEquivCoinvariants hsplit normalizedValuation_comp_frobenius
    (Valuation.normalizedValuation_surjective _) fun _ hn ↦
      ker_normalizedValuation_subset_range_commutatorMap_iterate hn

/-- The Kottwitz map sends the class of `b` to the class of the cocharacter of `b`. -/
@[simp]
theorem torusKottwitzEquiv_mk (b : WithConv (H →ₐ[E] Breve E)) :
    torusKottwitzEquiv hsplit (.mk _ b) =
      Coinvariants.mk (cocharacterAut H (frobenius E)).zpowersRepresentation
        (cocharacterOfPoint hsplit (valuation (Breve E)).normalizedValuation b).toAdd :=
  twistedConjClassesEquivCoinvariants_mk hsplit _ _ _ b

/-- The Kottwitz invariant of the twisted norm of length `n` is `n` times the original
invariant, in the integral coinvariants. -/
theorem torusKottwitzEquiv_mk_twistedNorm (n : ℕ) (b : WithConv (H →ₐ[E] Breve E)) :
    torusKottwitzEquiv hsplit
        (.mk _ ((AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm n b)) =
      n • torusKottwitzEquiv hsplit (.mk _ b) :=
  twistedConjClassesEquivCoinvariants_mk_twistedNorm hsplit _ _ _ n b

/-- With the group law on `B(T)`, the Kottwitz map turns products into sums. -/
@[simp]
theorem torusKottwitzEquiv_mul [Coalgebra.IsCocomm E H] (x y : KottwitzSet E H) :
    torusKottwitzEquiv hsplit (x * y) =
      torusKottwitzEquiv hsplit x + torusKottwitzEquiv hsplit y :=
  twistedConjClassesEquivCoinvariants_mul hsplit _ _ _ x y

/-- The trivial class has Kottwitz invariant zero. -/
@[simp]
theorem torusKottwitzEquiv_one [Coalgebra.IsCocomm E H] :
    torusKottwitzEquiv hsplit 1 = 0 :=
  twistedConjClassesEquivCoinvariants_one hsplit _ _ _

section IsCocomm

variable [Coalgebra.IsCocomm E H]

/-- The Kottwitz map of an unramified torus as a group isomorphism. -/
noncomputable def torusKottwitzMulEquiv :
    KottwitzSet E H ≃*
      Multiplicative (cocharacterAut H (frobenius E)).zpowersRepresentation.Coinvariants :=
  twistedConjClassesMulEquivCoinvariants hsplit normalizedValuation_comp_frobenius
    (Valuation.normalizedValuation_surjective _) fun _ hn ↦
      ker_normalizedValuation_subset_range_commutatorMap_iterate hn

/-- The group isomorphism sends a class to its Kottwitz invariant. -/
@[simp]
theorem torusKottwitzMulEquiv_apply (x : KottwitzSet E H) :
    torusKottwitzMulEquiv hsplit x = .ofAdd (torusKottwitzEquiv hsplit x) :=
  twistedConjClassesMulEquivCoinvariants_apply hsplit _ _ _ x

/-- The inverse group isomorphism is the inverse Kottwitz map on the underlying class. -/
@[simp]
theorem torusKottwitzMulEquiv_symm_apply
    (x : Multiplicative (cocharacterAut H (frobenius E)).zpowersRepresentation.Coinvariants) :
    (torusKottwitzMulEquiv hsplit).symm x = (torusKottwitzEquiv hsplit).symm x.toAdd :=
  twistedConjClassesMulEquivCoinvariants_symm_apply hsplit _ _ _ x

end IsCocomm

/-- The class in `B(T)` that corresponds to the class of a cocharacter `λ` is the class of `λ(π)`,
for every uniformizer `π` of `E`. -/
theorem torusKottwitzEquiv_symm_mk {π : Eˣ} (hπ : IsUniformizer E π)
    (l : CocharacterGroup E (Breve E) H) :
    (torusKottwitzEquiv hsplit).symm
        (Coinvariants.mk (cocharacterAut H (frobenius E)).zpowersRepresentation l) =
      .mk _ (pointOfCocharacter hsplit (Units.map (algebraMap E (Breve E) : E →* Breve E) π)
        (.ofAdd l)) :=
  twistedConjClassesEquivCoinvariants_symm_mk hsplit _ _ _
    (normalizedValuation_algebraMap_of_isUniformizer hπ) l

/-- **Naturality of the Kottwitz map.** For a morphism `φ : H →ₐc[E] H'` of coordinate rings, that
is, a homomorphism of tori from `Spec H'` to `Spec H`, the Kottwitz maps carry the induced map
`B(Spec H') → B(Spec H)` to the map on coinvariants induced by the map on cocharacters. -/
theorem torusKottwitzEquiv_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra E H']
    [Group.FG (CharacterGroup E (Breve E) H')] [IsMulTorsionFree (CharacterGroup E (Breve E) H')]
    (hsplit' : SplitsOver E (Breve E) H') (φ : H →ₐc[E] H') (c : KottwitzSet E H') :
    torusKottwitzEquiv hsplit
        (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E) φ c) =
      cocharacterCoinvariantsMap φ (frobenius E) (torusKottwitzEquiv hsplit' c) :=
  twistedConjClassesEquivCoinvariants_mapDomain hsplit _ _ _ hsplit' φ c

end Kottwitz

/-! ### The Newton point -/

/-- **The Newton point of a class in `B(T)`**, for a group `T` which is diagonalizable over
`Breve E`: the average over the powers of Frobenius of the cocharacter `χ ↦ v(χ(b))` of a
representative `b`. -/
noncomputable def torusNewtonPoint :
    KottwitzSet E H → RationalCocharacterGroup E (Breve E) H :=
  newtonCocharacter hsplit normalizedValuation_comp_frobenius

/-- The Newton point of the class of `b` is the average of the cocharacter of `b`. -/
@[simp]
theorem torusNewtonPoint_mk (b : WithConv (H →ₐ[E] Breve E)) :
    torusNewtonPoint hsplit (.mk _ b) =
      cocharacterAverage (frobenius E)
        (cocharacterOfPoint hsplit (valuation (Breve E)).normalizedValuation b).toAdd :=
  newtonCocharacter_mk hsplit _ b

/-- **Newton points are invariant under Frobenius.** -/
@[simp]
theorem rationalCocharacterRepresentation_torusNewtonPoint (c : KottwitzSet E H) :
    rationalCocharacterRepresentation E (Breve E) H (frobenius E) (torusNewtonPoint hsplit c) =
      torusNewtonPoint hsplit c :=
  rationalCocharacterRepresentation_newtonCocharacter hsplit normalizedValuation_comp_frobenius c

/-- **Naturality of the Newton point.** For a morphism `φ : H →ₐc[E] H'` of coordinate rings, the
Newton point of the image of a class under the induced map `B(Spec H') → B(Spec H)` is the image of
its Newton point. -/
theorem torusNewtonPoint_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra E H']
    [Group.FG (CharacterGroup E (Breve E) H')] (hsplit' : SplitsOver E (Breve E) H')
    (φ : H →ₐc[E] H') (c : KottwitzSet E H') :
    torusNewtonPoint hsplit
        (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E) φ c) =
      (cocharacterMap (Breve E) φ).rTensor ℚ (torusNewtonPoint hsplit' c) :=
  newtonCocharacter_mapDomain hsplit _ hsplit' φ c

variable [IsMulTorsionFree (CharacterGroup E (Breve E) H)]

/-- A class of an unramified torus has zero Newton point exactly when its Kottwitz
invariant has finite additive order. -/
theorem torusNewtonPoint_eq_zero_iff_isOfFinAddOrder (x : KottwitzSet E H) :
    torusNewtonPoint hsplit x = 0 ↔ IsOfFinAddOrder (torusKottwitzEquiv hsplit x) :=
  newtonCocharacter_eq_zero_iff_isOfFinAddOrder hsplit _ _ _ x

/-- The Newton point of the class in `B(T)` that corresponds to the class of a cocharacter `λ` under
`torusKottwitzEquiv` is the average of `λ` over the powers of Frobenius. For the relation of this
average to slopes see `isSlopeCocharacter_torusNewtonPoint`. -/
@[simp]
theorem torusNewtonPoint_torusKottwitzEquiv_symm_mk (l : CocharacterGroup E (Breve E) H) :
    torusNewtonPoint hsplit ((torusKottwitzEquiv hsplit).symm
        (Coinvariants.mk (cocharacterAut H (frobenius E)).zpowersRepresentation l)) =
      cocharacterAverage (frobenius E) l :=
  newtonCocharacter_twistedConjClassesEquivCoinvariants_symm_mk hsplit _ _ _ l

omit [IsMulTorsionFree (CharacterGroup E (Breve E) H)] in
/-- **The slopes of the representations of an unramified torus.** Let `b` be a point of `T` with
values in `Breve E`, let `ν` be the Newton point of the class of `b`, and let `π` be a uniformizer
of `E`. For every representation `V` of `T`, the space `Breve E ⊗[E] V` has a basis of weight
vectors `eᵢ`, of weights `χᵢ`, on which some iterate `Φ ^ r`, with `r > 0`, of the Frobenius
`Φ = b ∘ (σ ⊗ id)` acts by `eᵢ ↦ π ^ (r * ⟨ν, χᵢ⟩) • eᵢ`. -/
theorem isSlopeCocharacter_torusNewtonPoint (V : Type*) [AddCommGroup V] [Module E V]
    [Comodule E H V] {π : Eˣ} (hπ : IsUniformizer E π) (b : WithConv (H →ₐ[E] Breve E)) :
    IsSlopeCocharacter V (frobenius E) (algebraMap E (Breve E) π) b
      (torusNewtonPoint hsplit (.mk _ b)) :=
  isSlopeCocharacter_newtonCocharacter hsplit normalizedValuation_comp_frobenius
    (fun _ hn ↦ ker_normalizedValuation_subset_range_commutatorMap_iterate hn)
    (normalizedValuation_algebraMap_of_isUniformizer hπ) b

/-! ### Frobenius acting by inversion -/

section Inv

/-- **`B(T)` for a torus on whose characters Frobenius acts by inversion**, such as the norm-one
torus of the unramified quadratic extension of `E`: two points have the same class exactly when
their cocharacters agree modulo `2`. -/
theorem kottwitzSet_mk_eq_mk_iff_of_smul_eq_inv
    (hinv : ∀ χ : CharacterGroup E (Breve E) H, frobenius E • χ = χ⁻¹)
    (b c : WithConv (H →ₐ[E] Breve E)) :
    (.mk _ b : KottwitzSet E H) = .mk _ c ↔
      ∃ m, m + m + (cocharacterOfPoint hsplit (valuation (Breve E)).normalizedValuation b).toAdd =
        (cocharacterOfPoint hsplit (valuation (Breve E)).normalizedValuation c).toAdd :=
  twistedConjClasses_mk_eq_mk_iff_of_smul_eq_inv hsplit normalizedValuation_comp_frobenius
    (Valuation.normalizedValuation_surjective _)
    (fun _ hn ↦ ker_normalizedValuation_subset_range_commutatorMap_iterate hn) hinv b c

omit [IsMulTorsionFree (CharacterGroup E (Breve E) H)] in
/-- If Frobenius acts on the characters by inversion, all Newton points vanish. -/
theorem torusNewtonPoint_eq_zero_of_smul_eq_inv
    (hinv : ∀ χ : CharacterGroup E (Breve E) H, frobenius E • χ = χ⁻¹)
    (c : KottwitzSet E H) : torusNewtonPoint hsplit c = 0 :=
  newtonCocharacter_eq_zero_of_smul_eq_inv hsplit normalizedValuation_comp_frobenius hinv c

end Inv

end TauCeti.MaxUnramifiedCompletion
