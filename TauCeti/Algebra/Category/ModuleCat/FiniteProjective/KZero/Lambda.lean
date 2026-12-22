/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ExteriorPower
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.StalkRank
public import TauCeti.RingTheory.LambdaRing.LocallyConstant
public import Mathlib.RingTheory.PicardGroup
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Ring
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic

/-!
# The exterior pre-λ structure on projective `K₀`

Let `R` be a commutative ring and `K₀(R)` the split Grothendieck group of finitely generated
projective `R`-modules, a commutative ring under the tensor product. The exterior powers of a
finitely generated projective module are finitely generated projective, and the exterior powers
of a direct sum are given by the sum formula

```text
⋀ⁿ (P ⊕ Q) ≅ ⨁ i + j = n, ⋀ⁱ P ⊗ ⋀ʲ Q
```

(`TauCeti.exteriorPower.prodEquivTensor`). In `K₀(R)` this says that the series
`λ_t [P] = ∑ₙ [⋀ⁿ P] tⁿ`, whose constant coefficient is `[⋀⁰ P] = [R] = 1`, turns direct sums
into products: `λ_t [P ⊕ Q] = λ_t [P] λ_t [Q]`. It therefore extends from the classes of modules
to a homomorphism from the additive group of `K₀(R)` to the multiplicative group of power series
with constant coefficient `1`, whose coefficients are the operations `λⁿ` of a pre-λ structure on
`K₀(R)`, the exterior pre-λ structure. On a virtual class it is given by the formal inverse,
`λ_t ([P] - [Q]) = λ_t [P] / λ_t [Q]` (`TauCeti.PreLambdaStructure.totalSeries_sub`), and, when
`R` is nonzero, the operations `λⁿ`, `n ≥ 2`, are not additive.

The exterior powers of `P` vanish above its rank at every prime, so the class of a module of rank
at most one at every prime, for instance an invertible module or `R` itself, is a line element:
`λ_t [L] = 1 + [L] t`. As `1 = [R]` is a line element, `λⁿ m = (m choose n)` for every integer `m`
(`TauCeti.PreLambdaStructure.lambda_intCast_of_isLine_one`): for instance `λ² 2 = 1` although
`λ² 1 = 0`, and `λ_t (-1) = 1 - t + t² - ⋯`.

The structure is natural. Extension of scalars along a ring homomorphism `R →+* S` is a morphism
of exterior pre-λ structures, because exterior powers commute with base change
(`RingHom.balancedExtensionExteriorPowerEquiv`). The rank `K₀(R) →+* H(R)`, valued in the
locally constant integer functions on `Spec R`, is a morphism to the pointwise binomial
structure, because the rank of `⋀ⁿ P` at a prime `𝔭` is `(rank_𝔭 P choose n)`
(`exteriorPower.rankAtStalk_eq_choose`).

The rank section `H(R) →+* K₀(R)`, which sends the characteristic function `χ_U` of a clopen set
`U` to the class of the projective module `P_U`, is a morphism in the other direction, so it is a
λ-section of the rank. The characteristic functions generate `H(R)` additively, and `χ_U` and
`[P_U]` are line elements: `χ_U` takes the values `0` and `1`, and `P_U` has rank at most one at
every prime. The Adams operations `ψᵏ`, `k ≥ 1`, of the pointwise binomial structure are the
identity, so `ψᵏ` fixes every class in the image of the rank section: this image has Adams weight
zero.

## Main definitions

* `TauCeti.FiniteProjectiveModules.exteriorLambda R`: the exterior pre-λ structure on `K₀(R)`.
* `TauCeti.FiniteProjectiveModules.rankLambdaHom R`: the rank, as a morphism from the exterior
  pre-λ structure to the pointwise binomial structure on `LocallyConstant (PrimeSpectrum R) ℤ`.
* `TauCeti.FiniteProjectiveModules.rankSectionLambdaHom R`: the rank section, as a morphism from
  the pointwise binomial structure to the exterior pre-λ structure.
* `RingHom.finiteProjectiveModulesExteriorLambdaHom f`: extension of scalars along
  `f : R →+* S`, as a morphism of exterior pre-λ structures.

## Main results

* `TauCeti.FiniteProjectiveModules.splitK0_of_exteriorPower_zero` and
  `TauCeti.FiniteProjectiveModules.splitK0_of_exteriorPower_one`: `[⋀⁰ P] = 1` and `[⋀¹ P] = [P]`.
* `TauCeti.FiniteProjectiveModules.exteriorLambda_lambda_of`: `λⁿ [P] = [⋀ⁿ P]`, and
  `TauCeti.FiniteProjectiveModules.totalSeries_exteriorLambda_of`: `λ_t [P] = ∑ₙ [⋀ⁿ P] tⁿ`.
* `TauCeti.FiniteProjectiveModules.eq_exteriorLambda`: the exterior pre-λ structure is the only
  pre-λ structure on `K₀(R)` with `λⁿ [P] = [⋀ⁿ P]`.
* `TauCeti.FiniteProjectiveModules.exteriorLambda_lambda_of_eq_zero_of_rankAtStalk_lt`:
  `λⁿ [P] = 0` when `n` exceeds the rank of `P` at every prime.
* `TauCeti.FiniteProjectiveModules.isLine_exteriorLambda_of_rankAtStalk_le_one`: the class of a
  module of rank at most one at every prime is a line element; so are the class of an invertible
  module (`TauCeti.FiniteProjectiveModules.isLine_exteriorLambda_of_invertible`) and `1`
  (`TauCeti.FiniteProjectiveModules.isLine_exteriorLambda_one`).
* `TauCeti.FiniteProjectiveModules.rankLambdaHom_comp_rankSectionLambdaHom`: the rank section is a
  λ-section of the rank.
* `TauCeti.FiniteProjectiveModules.adams_rankSection`: `ψᵏ (rankSection f) = rankSection f` for
  `k ≥ 1`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society, 2013, Chapter II, §4, Example 4.1.2 and
  Exercise 4.1.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory PowerSeries

namespace TauCeti

namespace FiniteProjectiveModules

universe u

variable (R : Type u) [CommRing R]

/-! ### Classes of exterior powers -/

variable {R} in
/-- The class of the zeroth exterior power is `1 = [R]`. -/
@[simp]
theorem splitK0_of_exteriorPower_zero (P : (finiteProjectiveModules R).FullSubcategory) :
    SplitK0.of.{u} (exteriorPower P 0) = 1 := by
  rw [← splitK0_of_self R]
  exact SplitK0.of_congr
    (ObjectProperty.isoMk _ (_root_.exteriorPower.zeroEquiv R P.obj).toModuleIso)

variable {R} in
/-- The class of the first exterior power is the class of the module. -/
@[simp]
theorem splitK0_of_exteriorPower_one (P : (finiteProjectiveModules R).FullSubcategory) :
    SplitK0.of.{u} (exteriorPower P 1) = SplitK0.of.{u} P :=
  SplitK0.of_congr (ObjectProperty.isoMk _ (_root_.exteriorPower.oneEquiv R P.obj).toModuleIso)

/-! ### The total exterior operation on classes of modules -/

/-- The series `∑ₙ [⋀ⁿ P] tⁿ` of the classes of the exterior powers of `P`. -/
private def exteriorSeries (P : (finiteProjectiveModules R).FullSubcategory) :
    (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)⟦X⟧ :=
  PowerSeries.mk fun n ↦ SplitK0.of.{u} (exteriorPower P n)

private theorem constantCoeff_exteriorSeries (P : (finiteProjectiveModules R).FullSubcategory) :
    constantCoeff (exteriorSeries R P) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, exteriorSeries, coeff_mk, splitK0_of_exteriorPower_zero]

private theorem coeff_one_exteriorSeries (P : (finiteProjectiveModules R).FullSubcategory) :
    coeff 1 (exteriorSeries R P) = SplitK0.of.{u} P := by
  rw [exteriorSeries, coeff_mk, splitK0_of_exteriorPower_one]

/-- The sum formula: `∑ₙ [⋀ⁿ (P ⊕ Q)] tⁿ = (∑ₙ [⋀ⁿ P] tⁿ) (∑ₙ [⋀ⁿ Q] tⁿ)`. -/
private theorem exteriorSeries_biprod (P Q : (finiteProjectiveModules R).FullSubcategory) :
    exteriorSeries R (P ⊞ Q) = exteriorSeries R P * exteriorSeries R Q := by
  refine PowerSeries.ext fun n ↦ ?_
  -- `⋀ⁿ (P × Q) ≃ ⨁ i ≤ n, ⋀ⁱ P ⊗ ⋀ⁿ⁻ⁱ Q`, and the class of the sum is the sum of the classes.
  let e : (exteriorPower (P ⊞ Q) n).obj ≃ₗ[R]
      ∀ i : Fin (n + 1), (exteriorPower P i ⊗ exteriorPower Q (n - i)).obj :=
    ((biprodLinearEquiv P Q).exteriorPower n).trans
      ((TauCeti.exteriorPower.prodEquivTensor R P.obj Q.obj n).trans
        (DirectSum.linearEquivFunOnFintype R _ _))
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (exteriorSeries R P) * coeff j (exteriorSeries R Q)),
    ← Fin.sum_univ_eq_sum_range]
  simp only [exteriorSeries, coeff_mk]
  rw [SplitK0.of_eq_sum_of_linearEquiv_pi _ e]
  simp [SplitK0.of_mul_of]

private theorem isUnit_exteriorSeries (P : (finiteProjectiveModules R).FullSubcategory) :
    IsUnit (exteriorSeries R P) :=
  isUnit_iff_constantCoeff.2 (by rw [constantCoeff_exteriorSeries]; exact isUnit_one)

/-- The total exterior operation on the classes of modules, as a biproduct-additive invariant
with values in the units of `K₀(R)⟦t⟧`, written additively. -/
private def exteriorInvariant :
    SplitK0.AdditiveInvariant (finiteProjectiveModules R).FullSubcategory
      (Additive (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)⟦X⟧ˣ) where
  obj P := Additive.ofMul (isUnit_exteriorSeries R P).unit
  map_iso P Q e := by
    refine congrArg Additive.ofMul (Units.ext (PowerSeries.ext fun n ↦ ?_))
    simp only [IsUnit.unit_spec, exteriorSeries, coeff_mk]
    exact SplitK0.of_congr (ObjectProperty.isoMk _
      ((((finiteProjectiveModules R).ι.mapIso e).toLinearEquiv.exteriorPower n).toModuleIso))
  map_biprod P Q := by
    rw [← ofMul_mul]
    exact congrArg Additive.ofMul (Units.ext (exteriorSeries_biprod R P Q))

/-- The total exterior operation `x ↦ λ_t x` on `K₀(R)`, as a monoid homomorphism from the
additive group of `K₀(R)`, written multiplicatively. -/
private def exteriorTotalHom :
    Multiplicative (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) →*
      (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)⟦X⟧ :=
  (Units.coeHom _).comp
    (AddMonoidHom.toMultiplicativeLeft (SplitK0.lift.{u} (exteriorInvariant R)))

private theorem exteriorTotalHom_of (P : (finiteProjectiveModules R).FullSubcategory) :
    exteriorTotalHom R (Multiplicative.ofAdd (SplitK0.of.{u} P)) = exteriorSeries R P := by
  simp [exteriorTotalHom, exteriorInvariant]

private theorem constantCoeff_exteriorTotalHom
    (x : Multiplicative (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)) :
    constantCoeff (exteriorTotalHom R x) = 1 := by
  -- The constant coefficient of the total operation is a homomorphism, trivial on generators.
  have h : (constantCoeff.toMonoidHom.comp (exteriorTotalHom R)).toAdditiveRight = 0 :=
    SplitK0.hom_ext fun P ↦ by simp [exteriorTotalHom_of, constantCoeff_exteriorSeries]
  exact congrArg Additive.toMul (DFunLike.congr_fun h x.toAdd)

private theorem coeff_one_exteriorTotalHom
    (x : Multiplicative (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)) :
    coeff 1 (exteriorTotalHom R x) = x.toAdd := by
  -- Both sides are additive in `x`, since the series have constant coefficient `1`.
  let c : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+
      SplitK0.{u} (finiteProjectiveModules R).FullSubcategory :=
    AddMonoidHom.mk' (fun x ↦ coeff 1 (exteriorTotalHom R (.ofAdd x))) fun a b ↦ by
      rw [ofAdd_add, map_mul, coeff_one_mul, constantCoeff_exteriorTotalHom,
        constantCoeff_exteriorTotalHom, mul_one, mul_one, add_comm]
  have hc : c = AddMonoidHom.id _ := SplitK0.hom_ext fun P ↦ by
    simp [c, exteriorTotalHom_of, coeff_one_exteriorSeries]
  exact DFunLike.congr_fun hc x.toAdd

/-! ### The exterior pre-λ structure -/

/-- **The exterior pre-λ structure on projective `K₀`**: `λⁿ [P] = [⋀ⁿ P]` on the class of a
finitely generated projective module `P`, extended to virtual classes by the sum law
`λ_t (x + y) = λ_t x λ_t y`. -/
def exteriorLambda : PreLambdaStructure (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :=
  PreLambdaStructure.ofTotalHom (exteriorTotalHom R) (constantCoeff_exteriorTotalHom R)
    (coeff_one_exteriorTotalHom R)

/-- The exterior operations on the class of a module are the classes of its exterior powers. -/
@[simp]
theorem exteriorLambda_lambda_of (n : ℕ) (P : (finiteProjectiveModules R).FullSubcategory) :
    (exteriorLambda R).lambda n (SplitK0.of.{u} P) = SplitK0.of.{u} (exteriorPower P n) := by
  simp [exteriorLambda, exteriorTotalHom_of, exteriorSeries]

/-- The total exterior operation on the class of a module: `λ_t [P] = ∑ₙ [⋀ⁿ P] tⁿ`. -/
theorem totalSeries_exteriorLambda_of (P : (finiteProjectiveModules R).FullSubcategory) :
    (exteriorLambda R).totalSeries (SplitK0.of.{u} P) =
      PowerSeries.mk fun n ↦ SplitK0.of.{u} (exteriorPower P n) := by
  ext n
  simp

/-- The exterior pre-λ structure is the only pre-λ structure on `K₀(R)` whose operations on the
class of every finitely generated projective module are the classes of its exterior powers. -/
theorem eq_exteriorLambda
    {Λ : PreLambdaStructure (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)}
    (h : ∀ n (P : (finiteProjectiveModules R).FullSubcategory),
      Λ.lambda n (SplitK0.of.{u} P) = SplitK0.of.{u} (exteriorPower P n)) :
    Λ = exteriorLambda R := by
  refine PreLambdaStructure.ext_of_closure SplitK0.closure_range_of ?_
  rintro _ ⟨P, rfl⟩
  ext n
  simp [h]

variable {R}

/-- The exterior operations vanish above the rank: `λⁿ [P] = 0` when `n` exceeds the rank of `P`
at every prime. -/
theorem exteriorLambda_lambda_of_eq_zero_of_rankAtStalk_lt {n : ℕ}
    {P : (finiteProjectiveModules R).FullSubcategory}
    (hn : ∀ p, Module.rankAtStalk (R := R) P.obj p < n) :
    (exteriorLambda R).lambda n (SplitK0.of.{u} P) = 0 := by
  have := _root_.exteriorPower.subsingleton_of_rankAtStalk_lt hn
  rw [exteriorLambda_lambda_of]
  exact SplitK0.of_eq_zero_of_isZero (IsZero.of_full_of_faithful_of_isZero
    (finiteProjectiveModules R).ι _ (ModuleCat.isZero_of_subsingleton (.of R (⋀[R]^n P.obj))))

/-- The class of a finitely generated projective module of rank at most one at every prime is a
line element: `λ_t [P] = 1 + [P] t`. -/
theorem isLine_exteriorLambda_of_rankAtStalk_le_one
    {P : (finiteProjectiveModules R).FullSubcategory}
    (h : ∀ p, Module.rankAtStalk (R := R) P.obj p ≤ 1) :
    (exteriorLambda R).IsLine (SplitK0.of.{u} P) :=
  (PreLambdaStructure.isLine_iff _).2 fun _ hn ↦
    exteriorLambda_lambda_of_eq_zero_of_rankAtStalk_lt fun p ↦ (h p).trans_lt hn

/-- The class of an invertible module, a line bundle on `Spec R`, is a line element:
`λ_t [L] = 1 + [L] t`. -/
theorem isLine_exteriorLambda_of_invertible {L : (finiteProjectiveModules R).FullSubcategory}
    [Module.Invertible R L.obj] : (exteriorLambda R).IsLine (SplitK0.of.{u} L) :=
  isLine_exteriorLambda_of_rankAtStalk_le_one fun p ↦
    (Module.Invertible.rankAtStalk_eq_one p).le

variable (R)

/-- `1 = [R]` is a line element of the exterior structure: `λ_t 1 = 1 + t`. -/
@[simp]
theorem isLine_exteriorLambda_one : (exteriorLambda R).IsLine 1 := by
  rw [← splitK0_of_self]
  refine isLine_exteriorLambda_of_rankAtStalk_le_one fun p ↦ ?_
  have := p.nontrivial
  exact (congrFun Module.rankAtStalk_self p).le

/-! ### The rank -/

/-- **The pointwise binomial rank formula.** The rank `K₀(R) →+* H(R)`, valued in the locally
constant integer functions on `Spec R`, is a morphism from the exterior pre-λ structure to the
pointwise binomial structure: the rank of `λⁿ x` at a prime `𝔭` is `(rank_𝔭 x choose n)`. -/
def rankLambdaHom : PreLambdaHom (exteriorLambda R)
    ((PreLambdaStructure.binomial ℤ).locallyConstant (PrimeSpectrum R)) :=
  PreLambdaHom.ofClosure (rank R) SplitK0.closure_range_of <| by
    rintro _ ⟨P, rfl⟩
    ext n p
    simp only [coeff_map, PreLambdaStructure.coeff_totalSeries, exteriorLambda_lambda_of, rank_of,
      PreLambdaStructure.locallyConstant_lambda_apply, PreLambdaStructure.binomial_lambda,
      Ring.choose_natCast, Nat.cast_inj]
    exact _root_.exteriorPower.rankAtStalk_eq_choose n p

@[simp]
theorem coe_rankLambdaHom : ⇑(rankLambdaHom R) = rank R :=
  PreLambdaHom.coe_ofClosure _ _ _

/-! ### The rank section -/

/-- **The rank section is a λ-section.** The rank section `H(R) →+* K₀(R)`, which sends the
characteristic function of a clopen set `U` to the class of the projective module `P_U`, is a
morphism from the pointwise binomial structure to the exterior pre-λ structure. The
characteristic functions generate `H(R)` additively, and `χ_U` and `[P_U]` are line elements. -/
def rankSectionLambdaHom :
    PreLambdaHom ((PreLambdaStructure.binomial ℤ).locallyConstant (PrimeSpectrum R))
      (exteriorLambda R) :=
  PreLambdaHom.ofClosure (rankSection R) LocallyConstant.closure_range_charFn <| by
    rintro _ ⟨U, rfl⟩
    -- `P_U` has rank `χ_U`, which is at most one at every prime.
    have hP (p : PrimeSpectrum R) :
        Module.rankAtStalk (R := R) (clopenProjective R U).obj p ≤ 1 := by
      have h := LocallyConstant.congr_fun (rank_of_clopenProjective R U) p
      rw [rank_of, LocallyConstant.coe_charFn] at h
      by_cases hp : p ∈ (U : Set (PrimeSpectrum R)) <;> simp [hp] at h <;> omega
    rw [(PreLambdaStructure.isLine_locallyConstant_charFn PreLambdaStructure.isLine_binomial_one
        U.isClopen).totalSeries_eq, rankSection_charFn,
      (isLine_exteriorLambda_of_rankAtStalk_le_one hP).totalSeries_eq]
    simp [rankSection_charFn]

@[simp]
theorem coe_rankSectionLambdaHom : ⇑(rankSectionLambdaHom R) = rankSection R :=
  PreLambdaHom.coe_ofClosure _ _ _

/-- The rank section is a section of the rank, as morphisms of pre-λ structures. -/
theorem rankLambdaHom_comp_rankSectionLambdaHom :
    (rankLambdaHom R).comp (rankSectionLambdaHom R) = PreLambdaHom.id _ :=
  PreLambdaHom.ext fun f ↦ by simp

/-- **The rank section has Adams weight zero.** For `k ≥ 1`, the Adams operation `ψᵏ` of the
exterior structure fixes `rankSection f`, because `ψᵏ` is the identity of the pointwise binomial
structure. -/
@[simp]
theorem adams_rankSection {k : ℕ} (hk : k ≠ 0) (f : LocallyConstant (PrimeSpectrum R) ℤ) :
    (exteriorLambda R).adams k (rankSection R f) = rankSection R f := by
  rw [← coe_rankSectionLambdaHom, ← PreLambdaHom.map_adams,
    PreLambdaStructure.binomial_locallyConstant_adams_apply hk]

end FiniteProjectiveModules

end TauCeti

/-! ### Extension of scalars -/

namespace RingHom

open TauCeti FiniteProjectiveModules

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

/-- **Extension of scalars is a morphism of exterior pre-λ structures.** Along a ring
homomorphism `f : R →+* S`, the ring homomorphism `K₀(R) →+* K₀(S)` induced by extension of
scalars commutes with every `λⁿ`, since `S ⊗_R ⋀ⁿ P ≅ ⋀ⁿ (S ⊗_R P)`. -/
def finiteProjectiveModulesExteriorLambdaHom (f : R →+* S) :
    PreLambdaHom (exteriorLambda R) (exteriorLambda S) :=
  PreLambdaHom.ofClosure f.finiteProjectiveModulesSplitK0Extend SplitK0.closure_range_of <| by
    rintro _ ⟨P, rfl⟩
    ext n
    simp only [coeff_map, PreLambdaStructure.coeff_totalSeries, exteriorLambda_lambda_of,
      finiteProjectiveModulesSplitK0Extend_of]
    exact SplitK0.of_extendScalars_obj (f.balancedExtensionExteriorPowerEquiv P n)

@[simp]
theorem coe_finiteProjectiveModulesExteriorLambdaHom (f : R →+* S) :
    ⇑f.finiteProjectiveModulesExteriorLambdaHom = f.finiteProjectiveModulesSplitK0Extend :=
  PreLambdaHom.coe_ofClosure _ _ _

end RingHom
