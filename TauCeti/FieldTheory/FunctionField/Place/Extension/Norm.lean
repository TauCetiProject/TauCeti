/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.Place.TameValue
import Mathlib.RingTheory.Localization.NormTrace
import TauCeti.Algebra.BigOperators.WithZero
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Length.Norm.Basic
import TauCeti.RingTheory.Norm.Fiber

/-!
# The order and the residue of a norm at a place

Let `F' / k'` be a finite extension of the field extension `F / k`, with `k'` integral over `k`,
and let `P` be a place of `F / k` whose local model `𝒪'_P`, the integral closure of `𝒪_P` in
`F'`, is a finite `𝒪_P`-module. This holds when `F' / F` is separable
(`TauCeti.Place.moduleFinite_integralClosure`) and when `F / k` is an algebraic function field
(`TauCeti.Place.moduleFinite_integralClosure_of_isFunctionField`). For `x ∈ F'` this file then
proves the **order-of-a-norm formula**

`ord_P (N_{F'/F} x) = ∑_{P' ∣ P} f(P' ∣ P) · ord_{P'} x`,

the sum running over the finitely many places `P'` of `F' / k'` above `P`, weighted by their
relative degrees. It is the coefficient identity behind the norm of divisors,
`N(div x) = div (N_{F'/F} x)` (`TauCeti.Divisor.norm_principal`).

The proof reads Fulton's order-of-a-norm formula `TauCeti.ordFrac_norm_eq_finprod` on the local
model `𝒪_P ⊆ 𝒪'_P`, which needs `𝒪'_P` to be a finite `𝒪_P`-module. The maximal ideals of the
Dedekind domain `𝒪'_P` are the centres of the places above `P`, their local rings are the
valuation rings of those places, and the `𝒪_P`-length of each residue ring is the relative degree,
so Fulton's formula is the displayed one.

For a finite extension `F' / F` of algebraic function fields over the same constant field `k`, the
residues of a norm obey the companion **residue-of-a-norm formula**: if `x ∈ F'` is a unit at
every place above `P`, then

`N_{k(P)/k} ((N_{F'/F} x)(P)) = ∏_{P' ∣ P} N_{k(P')/k} (x(P')) ^ e(P' ∣ P)`,

now weighted by the ramification indices. It is read off the same local model: the reduction at
the maximal ideal of `𝒪_P` of the norm of `𝒪'_P / 𝒪_P` is the product of the norms of the residue
extensions at the maximal ideals of `𝒪'_P`, each raised to its ramification index
(`Ideal.algebraMap_projectiveNorm_eq_finprod_norm_pow_ramificationIdx`). Together with the
order-of-a-norm formula it gives the **projection formula for tame values**,

`N_{k(P)/k} (tameValue P (N_{F'/F} x) u) = ∏_{P' ∣ P} N_{k(P')/k} (tameValue P' x u)`

for `x ∈ F'ˣ` and `u ∈ Fˣ` such that at each place above `P` one of `x` and `u` is a unit. This
is the local step of Weil reciprocity
(`TauCeti.Place.finprod_normUnits_tameValue_eq_one_of_disjoint`).

## Main results

* `TauCeti.Place.ord_norm_of_moduleFinite`: the order-of-a-norm formula whenever `𝒪'_P` is a finite
  `𝒪_P`-module, in particular for a separable extension.
* `TauCeti.Place.ord_norm_of_isFunctionField`: the order-of-a-norm formula for any finite extension
  of an algebraic function field, with no separability hypothesis.
* `TauCeti.Place.normResidueOrOne_normUnits`: the residue-of-a-norm formula.
* `TauCeti.Place.residueUnit_map_algebraMap_restrict`: the residue of a function of `F` at a place
  above `P` is its residue at `P`.
* `TauCeti.Place.normResidueOrOne_map_algebraMap_restrict`: hence its norm is raised to the relative
  degree.
* `TauCeti.Place.tameValue_map_algebraMap_restrict`: the ramification formula for tame values.
* `TauCeti.Place.normUnits_normUnits_map_algebraMap_restrict`: norms of residues are compatible
  with an enlargement of the constants inside `F`.
* `TauCeti.Place.normUnits_tameValue_normUnits`: the projection formula for tame values.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Springer, 1998, Appendix A.3 and Proposition 1.4.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.1 (places of an extension, ramification index and relative degree).
-/

public section

open IsDedekindDomain IsLocalRing

namespace TauCeti

namespace Place

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

variable [FiniteDimensional F F']

section LocalModel

/-! ### The order of a norm on the local model

Throughout, `𝒪'_P` is the integral closure of `𝒪_P` in `F'`, assumed to be a finite `𝒪_P`-module,
and given its `k'`-algebra structure. It is then a semilocal Dedekind domain whose maximal ideals
are the centres of the places above `P`, so Fulton's order-of-a-norm formula
`TauCeti.ordFrac_norm_eq_finprod` for `𝒪_P ⊆ 𝒪'_P` is the formula for `ord_P` of a norm. -/

variable (P : Place k F) [Module.Finite P.integers (integralClosure P.integers F')]
  [IsDedekindDomain (integralClosure P.integers F')] [Algebra k' (integralClosure P.integers F')]
  [IsScalarTower k' (integralClosure P.integers F') F']

/-- The `𝒪_P`-length of the residue ring of a height one prime `𝔓` of the local model is the
relative degree of the place of `𝔓`. -/
private theorem length_quotient_toNat (𝔓 : HeightOneSpectrum (integralClosure P.integers F')) :
    (Module.length P.integers (integralClosure P.integers F' ⧸ 𝔓.asIdeal)).toNat =
      relativeDegree k F (ofPrime k' F' 𝔓) := by
  have := Ideal.liesOver_maximalIdeal_of_isIntegral (R := P.integers) 𝔓.asIdeal
  let _ : Field (P.integers ⧸ IsLocalRing.maximalIdeal P.integers) := Ideal.Quotient.field _
  have : Module.Finite (P.integers ⧸ IsLocalRing.maximalIdeal P.integers)
      (integralClosure P.integers F' ⧸ 𝔓.asIdeal) :=
    Module.Finite.of_restrictScalars_finite P.integers _ _
  rw [relativeDegree_ofPrime (k := k) (F := F) (R := P.integers),
    Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal P.integers) 𝔓.asIdeal,
    Module.length_eq_of_surjective (R := P.integers ⧸ IsLocalRing.maximalIdeal P.integers)
      Ideal.Quotient.mk_surjective, Module.length_eq_finrank, ENat.toNat_natCast]

/-- **The order of a norm on the local model**, in multiplicative form. -/
private theorem valuation_norm_inv {s : Finset (Place k' F')}
    (hs : ∀ P' : Place k' F', P' ∈ s ↔ P'.restrict k F = P) {x : F'} (hx : x ≠ 0) :
    (P.valuation (Algebra.norm F x))⁻¹ =
      ∏ P' ∈ s, ((P'.valuation x)⁻¹) ^ relativeDegree k F P' := by
  have hR : ∀ r : P.integers, algebraMap P.integers F r ∈ P.integers := fun r ↦ r.property
  have hne (m : MaximalSpectrum (integralClosure P.integers F')) : m.asIdeal ≠ ⊥ :=
    have := Ideal.liesOver_maximalIdeal_of_isIntegral (R := P.integers) m.asIdeal
    Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field P.integers) m.asIdeal
  -- An opaque name for the height one prime of a maximal ideal, so that the instances on its
  -- place are found syntactically.
  obtain ⟨toH, htoH⟩ : ∃ toH : MaximalSpectrum (integralClosure P.integers F') →
      HeightOneSpectrum (integralClosure P.integers F'), ∀ m, (toH m).asIdeal = m.asIdeal :=
    ⟨fun m ↦ ⟨m.asIdeal, m.isMaximal.isPrime, hne m⟩, fun _ ↦ rfl⟩
  have : ∀ m, IsLocalization.AtPrime (ofPrime k' F' (toH m)).integers m.asIdeal := fun m ↦ by
    have h : IsLocalization.AtPrime (ofPrime k' F' (toH m)).integers (toH m).asIdeal :=
      inferInstance
    convert h using 2
    exact (htoH m).symm
  -- The family instances of `ordFrac_norm_eq_finprod` are not found under the binder `∀ m`, so
  -- they are stated here.
  let _ : ∀ m, Algebra (integralClosure P.integers F') (ofPrime k' F' (toH m)).integers :=
    fun _ ↦ inferInstance
  have : ∀ m, IsScalarTower (integralClosure P.integers F') (ofPrime k' F' (toH m)).integers F' :=
    fun _ ↦ inferInstance
  have key := ordFrac_norm_eq_finprod (A := P.integers) (K := F)
    (B := integralClosure P.integers F') (L := F') (fun m ↦ (ofPrime k' F' (toH m)).integers) hx
  -- Reindex the maximal ideals of the local model by the places above `P`: these are the primes
  -- of the local model over the centre of `P`, the maximal ideal of `𝒪_P`.
  have hs' (P' : Place k' F') : P' ∈ s ↔ P'.restrict k F = ofPrime k F (P.center hR) := by
    rw [hs, ofPrime_center]
  let e : {P' // P' ∈ s} ≃ MaximalSpectrum (integralClosure P.integers F') :=
    ((Equiv.subtypeEquivRight hs').trans (restrictOfPrimeEquivPrimesOver k F (P.center hR))).trans
      { toFun 𝔓 := ⟨𝔓.val, 𝔓.property.1.isMaximal (Ideal.ne_bot_of_mem_primesOver
          (P.center hR).ne_bot 𝔓.property)⟩
        invFun m := ⟨m.asIdeal, m.isMaximal.isPrime, P.center_integers_asIdeal hR ▸
          Ideal.liesOver_maximalIdeal_of_isIntegral m.asIdeal⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  have he (P' : {P' // P' ∈ s}) : ofPrime k' F' (toH (e P')) = P' :=
    (congrArg _ (HeightOneSpectrum.ext ((htoH _).trans
      (restrictOfPrimeEquivPrimesOver_apply_coe k F (P.center hR) _)))).trans
      (ofPrime_center k' F' P'.val _)
  rw [← ordFrac_integers, key, ← finprod_comp_equiv e,
    finprod_eq_prod_of_fintype, ← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun P' _ ↦ ?_
  rw [ordFrac_integers, ← he P', ← length_quotient_toNat P (toH (e P')), htoH]

end LocalModel

variable [Algebra.IsIntegral k k']

/-- **The order of a norm** at a place `P` of `F / k` whose local model `𝒪'_P` is a finite
`𝒪_P`-module: for `x ∈ F'`, `ord_P (N_{F'/F} x) = ∑_{P' ∣ P} f(P' ∣ P) · ord_{P'} x`.

The finite set `s` is the fibre of `TauCeti.Place.restrict` over `P`. The finiteness hypothesis
holds for a separable `F' / F` (`TauCeti.Place.moduleFinite_integralClosure`) and for any finite
extension of an algebraic function field; that case is
`TauCeti.Place.ord_norm_of_isFunctionField`. -/
theorem ord_norm_of_moduleFinite (P : Place k F)
    [Module.Finite P.integers (integralClosure P.integers F')]
    {s : Finset (Place k' F')} (hs : ∀ P' : Place k' F', P' ∈ s ↔ P'.restrict k F = P)
    (x : F') : P.ord (Algebra.norm F x) = ∑ P' ∈ s, (relativeDegree k F P' : ℤ) * P'.ord x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have : IsDedekindDomain (integralClosure P.integers F') :=
    TauCeti.integralClosure.isDedekindDomain P.integers F F'
  let _ := algebraConstantsIntegralClosure (k' := k') (F' := F') P
  have := isScalarTower_constants_integralClosure (k' := k') (F' := F') P
  have hkey := valuation_norm_inv P hs hx
  simp only [valuation_eq_exp_neg_ord _ (Algebra.norm_ne_zero_iff.mpr hx),
    valuation_eq_exp_neg_ord _ hx, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul] at hkey
  rw [← WithZero.exp_inj, hkey, ← WithZero.exp_sum]
  simp

/-- **The order of a norm** at a place of an algebraic function field: if `F / k` is an algebraic
function field, `F' / F` is finite, `P` is a place of `F / k` and `x ∈ F'`, then
`ord_P (N_{F'/F} x) = ∑_{P' ∣ P} f(P' ∣ P) · ord_{P'} x`, with no separability hypothesis.

The finite set `s` is the fibre of `TauCeti.Place.restrict` over `P`. -/
theorem ord_norm_of_isFunctionField (hF : IsFunctionField k F) (P : Place k F)
    {s : Finset (Place k' F')} (hs : ∀ P' : Place k' F', P' ∈ s ↔ P'.restrict k F = P) (x : F') :
    P.ord (Algebra.norm F x) = ∑ P' ∈ s, (relativeDegree k F P' : ℤ) * P'.ord x := by
  have := moduleFinite_integralClosure_of_isFunctionField F' P hF
  exact ord_norm_of_moduleFinite P hs x

section Residue

/-! ### The residue of a norm

From now on `F' / F` is an extension of function fields over the same constant field `k`, so that
residue fields at places of `F` and of `F'` are both `k`-algebras and their norms to `k` can be
compared. -/

omit [Algebra k F'] [IsScalarTower k F F'] [FiniteDimensional F F'] in
/-- On the local model, the reduction at the maximal ideal `𝔭` of `𝒪_P` of the norm of `y ∈ 𝒪'_P`
has, after the field norm to `k`, the norms of the residues of `y` at the primes `𝔮` over `𝔭` as
factors, each raised to the ramification index `e(𝔮 ∣ 𝔭)`. The ideal `𝔭` is passed with an equation
`h𝔭` so that it may be the centre of `P`. -/
private theorem norm_residue_norm_integralClosure (P : Place k F)
    [Module.Finite P.integers (integralClosure P.integers F')]
    [Algebra k (integralClosure P.integers F')]
    [IsScalarTower k P.integers (integralClosure P.integers F')]
    (𝔭 : Ideal P.integers) (h𝔭 : 𝔭 = maximalIdeal P.integers)
    (y : integralClosure P.integers F') :
    Algebra.norm k (residue P.integers (Algebra.norm P.integers y)) =
      ∏ᶠ 𝔮 : 𝔭.primesOver (integralClosure P.integers F'),
        Algebra.norm k (algebraMap _ 𝔮.val.ResidueField y) ^ 𝔮.val.ramificationIdx P.integers := by
  subst h𝔭
  have : Finite ((maximalIdeal P.integers).primesOver (integralClosure P.integers F')) :=
    (Algebra.QuasiFinite.finite_primesOver (maximalIdeal P.integers)).to_subtype
  -- `P.ResidueField` is the quotient by the maximal ideal, which is the residue field of the ideal
  let e₀ : P.ResidueField ≃+* (maximalIdeal P.integers).ResidueField :=
    RingEquiv.ofBijective _ (maximalIdeal P.integers).bijective_algebraMap_quotient_residueField
  have he (r : P.integers) : e₀ (residue P.integers r) = algebraMap _ _ r :=
    Ideal.algebraMap_quotient_residueField_mk _ r
  let e : P.ResidueField ≃ₐ[k] (maximalIdeal P.integers).ResidueField :=
    .ofCommutes e₀ fun c ↦ by
      rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField, ResidueField.algebraMap_eq,
        he, ← IsScalarTower.algebraMap_apply]
  replace he (r : P.integers) : e (residue P.integers r) = algebraMap _ _ r := he r
  rw [← Algebra.norm_eq_of_algEquiv e, he, ← Algebra.projectiveNorm_eq_norm (R := P.integers),
    Ideal.algebraMap_projectiveNorm_eq_finprod_norm_pow_ramificationIdx,
    MonoidHom.map_finprod _ (Set.toFinite _)]
  refine finprod_congr fun 𝔮 ↦ ?_
  let _ := Localization.AtPrime.algebraOfLiesOver (maximalIdeal P.integers) 𝔮.val
  have : IsScalarTower k (maximalIdeal P.integers).ResidueField 𝔮.val.ResidueField :=
    .of_algebraMap_eq fun c ↦ by
      rw [IsScalarTower.algebraMap_apply k P.integers (maximalIdeal P.integers).ResidueField,
        ← IsScalarTower.algebraMap_apply P.integers _ 𝔮.val.ResidueField,
        IsScalarTower.algebraMap_apply P.integers (integralClosure P.integers F'),
        ← IsScalarTower.algebraMap_apply k P.integers, ← IsScalarTower.algebraMap_apply k]
  have : Module.Free (maximalIdeal P.integers).ResidueField 𝔮.val.ResidueField :=
    .of_divisionRing _ _
  rw [map_pow, Algebra.norm_norm]

omit [IsScalarTower k F F'] in
/-- The residue of an integral element `y` of `F'` at a place `P'` above `P` is its residue at the
centre of `P'` on the local model, as elements of `k`-algebras identified by
`TauCeti.Place.quotientAlgEquivResidueField`; in particular the two have the same norm to `k`. -/
private theorem norm_residue_eq_norm_algebraMap_residueField (P : Place k F)
    [IsDedekindDomain (integralClosure P.integers F')] [Algebra k (integralClosure P.integers F')]
    [IsScalarTower k (integralClosure P.integers F') F'] (P' : Place k F')
    (hS : ∀ y : integralClosure P.integers F', algebraMap _ F' y ∈ P'.integers)
    (𝔮 : Ideal (integralClosure P.integers F')) [𝔮.IsPrime] (h𝔮 : 𝔮 = (P'.center hS).asIdeal)
    (y : integralClosure P.integers F') :
    Algebra.norm k (residue P'.integers ⟨(y : F'), hS y⟩) =
      Algebra.norm k (algebraMap _ 𝔮.ResidueField y) := by
  subst h𝔮
  have : (P'.center hS).asIdeal.IsMaximal := (P'.center hS).isMaximal
  -- the quotient by a maximal ideal is its residue field
  let e : (integralClosure P.integers F' ⧸ (P'.center hS).asIdeal) ≃ₐ[k]
      (P'.center hS).asIdeal.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom k _ _)
      (P'.center hS).asIdeal.bijective_algebraMap_quotient_residueField
  have he : e (Ideal.Quotient.mk _ y) = algebraMap _ (P'.center hS).asIdeal.ResidueField y :=
    Ideal.algebraMap_quotient_residueField_mk _ y
  rw [← Algebra.norm_eq_of_algEquiv (e.symm.trans (P'.quotientAlgEquivResidueField hS)),
    AlgEquiv.trans_apply, ← he, AlgEquiv.symm_apply_apply, quotientAlgEquivResidueField_mk,
    residueHom_apply]
  -- the two members of `𝒪_{P'}` agree, since `algebraMap` of the integral closure is the inclusion
  rfl

/-- **The residue of a norm**: if `F / k` is an algebraic function field, `F' / F` is finite and
`x ∈ F'ˣ` is a unit at every place above the place `P`, then
`N_{k(P)/k} ((N_{F'/F} x)(P)) = ∏_{P' ∣ P} N_{k(P')/k} (x(P')) ^ e(P' ∣ P)`.

On the local model `𝒪'_P` this is the reduction formula
`Ideal.algebraMap_projectiveNorm_eq_finprod_norm_pow_ramificationIdx` at the maximal ideal of
`𝒪_P`, whose primes above it are the centres of the places above `P`. The finite set `s` is the
fibre of `TauCeti.Place.restrict` over `P`. -/
theorem normResidueOrOne_normUnits (hF : IsFunctionField k F) (P : Place k F)
    {s : Finset (Place k F')} (hs : ∀ P' : Place k F', P' ∈ s ↔ P'.restrict k F = P)
    {x : F'ˣ} (hx : ∀ P' ∈ s, P'.ord (x : F') = 0) :
    P.normResidueOrOne (Algebra.normUnits F x) =
      ∏ P' ∈ s, P'.normResidueOrOne x ^ ramificationIdx F P' := by
  classical
  have hord : P.ord ((Algebra.normUnits F x : Fˣ) : F) = 0 := by
    rw [Algebra.coe_normUnits, ord_norm_of_isFunctionField hF P hs]
    exact Finset.sum_eq_zero fun P' hP' ↦ by rw [hx P' hP', mul_zero]
  have := moduleFinite_integralClosure_of_isFunctionField F' P hF
  have : IsDedekindDomain (integralClosure P.integers F') :=
    TauCeti.integralClosure.isDedekindDomain P.integers F F'
  let _ := algebraConstantsIntegralClosure (k' := k) (F' := F') P
  have := isScalarTower_constants_integralClosure (k' := k) (F' := F') P
  have : IsScalarTower k P.integers (integralClosure P.integers F') :=
    .of_algebraMap_eq fun c ↦ IsFractionRing.injective _ F' <| by
      rw [← IsScalarTower.algebraMap_apply k _ F', ← IsScalarTower.algebraMap_apply P.integers _ F',
        IsScalarTower.algebraMap_apply P.integers F F',
        ← IsScalarTower.algebraMap_apply k P.integers F, ← IsScalarTower.algebraMap_apply k F F']
  -- `x` lies in the local model `𝒪'_P`, and its norm is the norm of `𝒪'_P / 𝒪_P`
  let y : integralClosure P.integers F' :=
    ⟨x, (mem_integralClosure_iff_forall_restrict_eq_mem_integers k P).2 fun P' h ↦
      P'.mem_integers_iff_ord_nonneg.2 (hx P' ((hs P').2 h)).ge⟩
  have hy : (⟨_, P.mem_integers_iff_ord_nonneg.2 hord.ge⟩ : P.integers) =
      Algebra.norm P.integers y :=
    Subtype.ext ((Algebra.coe_normUnits _ _).trans
      (Algebra.norm_localization (Sₘ := F') P.integers (nonZeroDivisors P.integers) y))
  have hR : ∀ r : P.integers, algebraMap P.integers F r ∈ P.integers := fun r ↦ r.property
  ext
  rw [normResidueOrOne_of_ord_eq_zero hord, coe_normResidue, coe_residueUnit, hy,
    norm_residue_norm_integralClosure P _ (P.center_integers_asIdeal hR) y,
    finprod_eq_prod_of_fintype, Units.coe_prod, ← Finset.prod_coe_sort s]
  -- reindex the primes of `𝒪'_P` over the centre of `P` by the places above `P`
  have hs' (P' : Place k F') : P' ∈ s ↔ P'.restrict k F = ofPrime k F (P.center hR) := by
    rw [hs, ofPrime_center]
  refine (Fintype.prod_equiv ((Equiv.subtypeEquivRight hs').trans
    (restrictOfPrimeEquivPrimesOver k F (P.center hR))) _ _ fun P' ↦ ?_).symm
  have hS := algebraMap_mem_integers_of_restrict_eq_ofPrime (S := integralClosure P.integers F') k
    F (P.center hR) ((hs' P').1 P'.property)
  have h𝔮 : _ = (P'.val.center hS).asIdeal :=
    restrictOfPrimeEquivPrimesOver_apply_coe (S := integralClosure P.integers F') k F
      (P.center hR) (Equiv.subtypeEquivRight hs' P')
  rw [Units.val_pow_eq_pow_val, normResidueOrOne_of_ord_eq_zero (hx P' P'.property),
    coe_normResidue, coe_residueUnit, ramificationIdx_eq_ramificationIdx_center
      (R := P.integers) k F P'.val hS, Equiv.trans_apply, ← h𝔮]
  exact congrArg (· ^ _) (norm_residue_eq_norm_algebraMap_residueField P P'.val hS _ h𝔮 y)

omit [FiniteDimensional F F'] [Algebra.IsIntegral k k'] in
/-- **The residue of a function of `F` at a place `P'` above `P`** is its residue at `P`, seen in
the larger residue field: `u(P') = u(P)` for `u ∈ Fˣ` of order zero at `P = P' ∩ F`. -/
theorem residueUnit_map_algebraMap_restrict [Algebra.IsIntegral F F'] (P' : Place k' F') {u : Fˣ}
    (hu : (P'.restrict k F).ord (u : F) = 0) :
    P'.residueUnit (Units.map (algebraMap F F' : F →* F') u)
        (by simp [ord_algebraMap_restrict k F P', hu]) =
      Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
        (P'.restrict k F).ResidueField →* P'.ResidueField)
          ((P'.restrict k F).residueUnit u hu) := by
  ext
  simp only [coe_residueUnit, Units.coe_map, MonoidHom.coe_ofClass]
  exact (algebraMap_residueField_residue k F P' ⟨u, _⟩ _).symm

omit [FiniteDimensional F F'] [Algebra.IsIntegral k k'] in
/-- **The ramification formula for tame values**: the tame value at a place `P'` of `F'` of two
functions of `F` is the `e(P' ∣ P)`-th power of their tame value at the place `P` below `P'`. -/
theorem tameValue_map_algebraMap_restrict [Algebra.IsIntegral F F'] (P' : Place k' F')
    (f g : Fˣ) :
    P'.tameValue (Units.map (algebraMap F F' : F →* F') f)
        (Units.map (algebraMap F F' : F →* F') g) =
      Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
        (P'.restrict k F).ResidueField →* P'.ResidueField)
          ((P'.restrict k F).tameValue f g) ^ P'.ramificationIdx F := by
  rw [tameValue_def, tameValue_def, (P'.restrict k F).valuation.tameSymbol_map_algebraMap
    P'.valuation (e := P'.ramificationIdx F)
      (fun r ↦ by simpa only [ord_valuation] using ord_algebraMap_restrict k F P' r),
    zpow_natCast, map_pow]
  congr 1
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  exact residueFieldEquivValuationSubring_symm_algebraMap k F P' _

/-- **The residue of a function of `F` at a place above `P`** is its residue at `P`, seen in the
larger residue field, so its norm to `k` is raised to the relative degree: for `u ∈ Fˣ` and a
place `P'` of `F'`, `N_{k(P')/k} (u(P')) = N_{k(P)/k} (u(P)) ^ f(P' ∣ P)`, both sides being `1`
when `u` is not a unit at `P = P' ∩ F`. -/
theorem normResidueOrOne_map_algebraMap_restrict (P' : Place k F') (u : Fˣ) :
    P'.normResidueOrOne (Units.map (algebraMap F F' : F →* F') u) =
      (P'.restrict k F).normResidueOrOne u ^ relativeDegree k F P' := by
  have hord : P'.ord ((Units.map (algebraMap F F' : F →* F') u : F'ˣ) : F') =
      ramificationIdx F P' * (P'.restrict k F).ord (u : F) := ord_algebraMap_restrict k F P' _
  by_cases hu : (P'.restrict k F).ord (u : F) = 0
  · have hu' : P'.ord ((Units.map (algebraMap F F' : F →* F') u : F'ˣ) : F') = 0 := by
      rw [hord, hu, mul_zero]
    have : IsScalarTower k (P'.restrict k F).ResidueField P'.ResidueField :=
      .of_algebraMap_eq fun c ↦ (algebraMap_residueField_algebraMap (F := F) P' c).symm
    ext
    rw [normResidueOrOne_of_ord_eq_zero hu, normResidueOrOne_of_ord_eq_zero hu',
      Units.val_pow_eq_pow_val, coe_normResidue, coe_normResidue,
      ← Algebra.norm_norm (S := (P'.restrict k F).ResidueField),
      residueUnit_map_algebraMap_restrict P' hu, Units.coe_map, MonoidHom.coe_ofClass,
      Algebra.norm_algebraMap, map_pow, relativeDegree_def]
  · have hu' : P'.ord ((Units.map (algebraMap F F' : F →* F') u : F'ˣ) : F') ≠ 0 := by
      rw [hord]
      exact mul_ne_zero (by exact_mod_cast (ramificationIdx_pos F P').ne') hu
    rw [normResidueOrOne_of_ord_ne_zero hu, normResidueOrOne_of_ord_ne_zero hu', one_pow]

/-- **The projection formula for tame values**: if `F / k` is an algebraic function field,
`F' / F` is finite, `x ∈ F'ˣ`, `u ∈ Fˣ`, and at every place `P'` above `P` one of `x` and `u` is a
unit, then `N_{k(P)/k} (tameValue P (N_{F'/F} x) u) = ∏_{P' ∣ P} N_{k(P')/k} (tameValue P' x u)`.

If `u` is a unit at `P`, both sides are powers of `N_{k(P)/k} (u(P))`, with exponents matched by
the order-of-a-norm formula `TauCeti.Place.ord_norm_of_isFunctionField`; otherwise `x` is a unit
at every place above `P`, and both sides are powers of the residue norms of `x`, matched by the
residue-of-a-norm formula `TauCeti.Place.normResidueOrOne_normUnits`. The finite set `s` is the
fibre of `TauCeti.Place.restrict` over `P`. -/
theorem normUnits_tameValue_normUnits (hF : IsFunctionField k F) (P : Place k F)
    {s : Finset (Place k F')} (hs : ∀ P' : Place k F', P' ∈ s ↔ P'.restrict k F = P)
    (x : F'ˣ) (u : Fˣ) (h : ∀ P' ∈ s, P'.ord (x : F') = 0 ∨
      P'.ord ((Units.map (algebraMap F F' : F →* F') u : F'ˣ) : F') = 0) :
    Algebra.normUnits k (P.tameValue (Algebra.normUnits F x) u) =
      ∏ P' ∈ s, Algebra.normUnits k (P'.tameValue x (Units.map (algebraMap F F' : F →* F') u)) := by
  have hord (P' : Place k F') (hP' : P' ∈ s) :
      P'.ord ((Units.map (algebraMap F F' : F →* F') u : F'ˣ) : F') =
        ramificationIdx F P' * P.ord (u : F) := by
    rw [← (hs P').1 hP']
    exact ord_algebraMap_restrict k F P' _
  by_cases hu : P.ord (u : F) = 0
  · -- both sides are powers of the residue norm of `u`
    have hu' (P' : Place k F') (hP' : P' ∈ s) :
        P'.ord ((Units.map (algebraMap F F' : F →* F') u : F'ˣ) : F') = 0 := by
      rw [hord P' hP', hu, mul_zero]
    rw [tameValue_of_ord_eq_zero_right P _ hu, map_zpow, normUnits_residueUnit_eq_normResidueOrOne,
      Algebra.coe_normUnits, ord_norm_of_isFunctionField hF P hs, ← Finset.sum_neg_distrib,
      ← Finset.prod_zpow_eq_zpow_sum]
    refine Finset.prod_congr rfl fun P' hP' ↦ ?_
    rw [tameValue_of_ord_eq_zero_right P' _ (hu' P' hP'), map_zpow,
      normUnits_residueUnit_eq_normResidueOrOne, normResidueOrOne_map_algebraMap_restrict,
      (hs P').1 hP', ← zpow_natCast, ← zpow_mul, neg_mul_eq_mul_neg]
  · -- `x` is a unit above `P`, and both sides are powers of its residue norms
    have hx (P' : Place k F') (hP' : P' ∈ s) : P'.ord (x : F') = 0 :=
      (h P' hP').resolve_right <| by
        rw [hord P' hP']
        exact mul_ne_zero (by exact_mod_cast (ramificationIdx_pos F P').ne') hu
    have hN : P.ord ((Algebra.normUnits F x : Fˣ) : F) = 0 := by
      rw [Algebra.coe_normUnits, ord_norm_of_isFunctionField hF P hs]
      exact Finset.sum_eq_zero fun P' hP' ↦ by rw [hx P' hP', mul_zero]
    rw [tameValue_of_ord_eq_zero_left P hN, map_zpow, normUnits_residueUnit_eq_normResidueOrOne,
      normResidueOrOne_normUnits hF P hs hx, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun P' hP' ↦ ?_
    rw [tameValue_of_ord_eq_zero_left P' (hx P' hP'), map_zpow,
      normUnits_residueUnit_eq_normResidueOrOne, hord P' hP', ← zpow_natCast, ← zpow_mul]

end Residue

section Self

variable {k k₀ F : Type*} [Field k] [Field k₀] [Field F] [Algebra k k₀] [Algebra k F]
  [Algebra k₀ F] [IsScalarTower k k₀ F]

/-- **Norms of residues and enlarged constants**: enlarging the constants inside `F` from `k` to
`k₀` does not change the residue fields, so the norm to `k` of a residue is the norm to `k` of its
norm to `k₀`. No finiteness is needed, since the norm of an infinite extension is `1`. -/
theorem normUnits_normUnits_map_algebraMap_restrict (Q : Place k₀ F)
    (a : (Q.restrict k F).ResidueFieldˣ) :
    Algebra.normUnits k (Algebra.normUnits k₀ (Units.map (algebraMap (Q.restrict k F).ResidueField
      Q.ResidueField : (Q.restrict k F).ResidueField →* Q.ResidueField) a)) =
        Algebra.normUnits k a := by
  let := integersAlgebraBase k Q
  have := isScalarTower_integersAlgebraBase k Q
  have := isScalarTower_integers_restrict k F Q
  rw [← MonoidHom.comp_apply, Algebra.normUnits_comp_normUnits,
    ← Algebra.normUnits_comp_normUnits (R := k) (A := (Q.restrict k F).ResidueField),
    MonoidHom.comp_apply, Algebra.normUnits_unitsMap_algebraMap, ← relativeDegree_def,
    relativeDegree_self, pow_one]

end Self

end Place

end TauCeti
