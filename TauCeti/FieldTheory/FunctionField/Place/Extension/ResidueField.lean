/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
-- Proof-only: perfect closure detects inseparable constants at a rational place.
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
-- Proof-only: linear independence of separable elements over purely inseparable extensions.
import Mathlib.FieldTheory.PurelyInseparable.Tower
-- Proof-only: linear disjointness transports linear independence of the constants.
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint

/-!
# Residue field extensions of places and the relative degree

Let `F' / k'` be a field extension lying over `F / k`, with `F'` algebraic over `F`, and let `P'`
be a place of `F' / k'` lying over `P = P'.restrict k F` of `F / k`. The valuation ring `𝒪_P` maps
locally into `𝒪_{P'}`, inducing an algebraic extension of residue fields `F_P ⊆ F'_{P'}`. The
**relative degree** `f(P' ∣ P)` is defined as `Module.finrank F_P F'_{P'}`, so it equals
`[F'_{P'} : F_P]` when `F'_{P'} / F_P` is finite and takes the `Module.finrank` junk value `0`
when `F'_{P'} / F_P` is infinite.

When the constant field grows from `k` to `k'`, comparing the two towers `k ⊆ k' ⊆ F'_{P'}` and
`k ⊆ F_P ⊆ F'_{P'}` gives the cross-multiplied degree identity
`[k' : k] · deg P' = f(P' ∣ P) · deg P` (so for finite `k' / k`, `deg P'` is `f(P' ∣ P) · deg P`
divided by `[k' : k]`; when `k' / k` is infinite both sides vanish under `Module.finrank`). This
file also records the separability and linear disjointness properties of the residue field
extension under constant field extensions, including the multiplication map `F_P ⊗[k] k' → F'_{P'}`
and its injectivity when `k' / k` is purely inseparable and `F_P / k` is separable.

The linear-independence bound `e(P' ∣ P) · f(P' ∣ P) ≤ [F' : F]` and finiteness of `F'_{P'} / F_P`
for finite `F' / F` are proved in
`TauCeti/FieldTheory/FunctionField/Place/Extension/Independence.lean`.

## Main definitions

* `TauCeti.Place.relativeDegree`: the relative degree `f(P' ∣ P) = Module.finrank F_P F'_{P'}`
  (`0` when `F'_{P'} / F_P` is infinite).
* `TauCeti.Place.integersAlgebraBase`: the `k`-algebra structure on `𝒪_{P'}` through the constants
  `k'`, to be installed locally with `TauCeti.Place.isScalarTower_integersAlgebraBase` and
  `TauCeti.Place.isScalarTower_integers_restrict`.
* `TauCeti.Place.fibreResidueMap`: the residue extension `F_P → F'_{P'}` at a place `P'` in the
  fibre over a fixed place `P`.
* `TauCeti.Place.residueFieldMulMap`: the multiplication map `F_P ⊗[k] k' → F'_{P'}`, surjective
  exactly when the constants span `F'_{P'}` over `F_P`
  (`TauCeti.Place.residueFieldMulMap_surjective_iff`) and injective for purely inseparable `k' / k`
  at a place with residue field separable over `k`
  (`TauCeti.Place.residueFieldMulMap_injective_of_isPurelyInseparable`).

## Main results

* `TauCeti.Place.hasExtension_valuation_of_restrict_eq`: the valuation of a place over `P` extends
  that of `P`.
* `TauCeti.Place.algebraMap_residueField_residue`: the residue extension sends the residue of a
  function of `F` to its residue at `P'`, and
  `TauCeti.Place.residueFieldEquivValuationSubring_symm_algebraMap` identifies it with the residue
  extension of the valuations.
* `TauCeti.Place.isAlgebraic_residueField_restrict`: the residue extension of an integral
  extension of places is algebraic.
* `TauCeti.Place.one_le_relativeDegree`: `1 ≤ f(P' ∣ P)` when the residue extension `F'_{P'} / F_P`
  is finite-dimensional.
* `TauCeti.Place.bijective_algebraMap_residueField_restrict_self`: enlarging the constants inside
  `F` does not change the residue fields.
* `TauCeti.Place.relativeDegree_self`: along the identity extension, `f(P ∣ P) = 1`.
* `TauCeti.Place.degree_restrict_self`: along the identity extension, shrinking the constant field
  from `k'` to `k` multiplies the degree of a place by `[k' : k]`.
* `TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict`:
  `[k' : k] · deg P' = f(P' ∣ P) · deg P`, the comparison of the degrees of `P'` and of the place
  it lies over.
* `TauCeti.Place.isSeparable_residueField_of_isSeparable_restrict`: residue fields separable over
  the constants stay separable over the enlarged constants when the residue extension is
  separable.
* `TauCeti.Place.linearIndependent_algebraMap_residueField_of_isPurelyInseparable`: for purely
  inseparable `k' / k`, a residue field separable over `k` stays linearly disjoint from `k'`.
* `TauCeti.Place.linearIndependent_algebraMap_constants_of_isPurelyInseparable`: the same linear
  disjointness, read the other way: constants independent over `k` stay independent over `F_P`.
* `TauCeti.Place.degree_restrict_le_degree_of_isPurelyInseparable`: for purely inseparable
  `k' / k`, a place with residue field separable over `k` has degree at most that of any place
  above it (when `F'_{P'}` is finite over `k'`).
* `TauCeti.Place.algebraMap_residueField_algebraMap`: the two routes from `k` into `F'_{P'}`,
  through `F_P` and through `k'`, agree.
* `TauCeti.Place.not_isSeparable_residueField_of_degree_eq_one`: over a place of degree one, the
  residue extension is not separable once the constants `k'` contain a purely inseparable element
  outside `k`.
* `TauCeti.Place.isSeparable_residueField_iff_of_degree_eq_one`: at a rational place over a
  rational place, the residue extension is separable exactly when the constant extension is.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.1.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Place

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Algebra k F]
variable [Field k'] [Field F']
variable [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

section ResidueField

variable (k F) (P' : Place k' F') [Algebra.IsIntegral F F']

/-- The valuation of the restricted place extends along `F → F'`; hence Mathlib's generic
valuation-extension API supplies the valuation-ring algebra map, its locality, and the induced
residue-field extension. -/
instance instHasExtensionValuation :
    Valuation.HasExtension (P'.restrict k F).valuation P'.valuation where
  val_isEquiv_comap := ((restrict_eq_iff_isEquiv_comap k F P' (P'.restrict k F)).mp rfl).symm

variable {k F} in
omit P' in
/-- The valuation of a place `P'` over `P` extends the valuation of `P`. This is
`TauCeti.Place.instHasExtensionValuation` indexed by the places over a fixed `P`. -/
instance hasExtension_valuation_of_restrict_eq (P : Place k F)
    (P' : {P' : Place k' F' // P'.restrict k F = P}) :
    P.valuation.HasExtension P'.val.valuation := by
  obtain ⟨P', rfl⟩ := P'
  exact instHasExtensionValuation k F P'

/-- The valuation ring of the restriction is carried into the valuation ring of `P'`, so the
latter is an algebra over the former. -/
noncomputable instance instAlgebraIntegers : Algebra (P'.restrict k F).integers P'.integers :=
  (((algebraMap F F').comp (algebraMap (P'.restrict k F).integers F)).codRestrict
    P'.integers fun x ↦ (mem_integers_restrict_iff k F P' (x : F)).mp x.property).toAlgebra

@[simp]
theorem coe_algebraMap_integers (x : (P'.restrict k F).integers) :
    ((algebraMap (P'.restrict k F).integers P'.integers x : P'.integers) : F') =
      algebraMap F F' (x : F) := (rfl)

section

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

/-- The valuation-ring extension `𝒪_P ⊆ 𝒪_{P'}` forms a scalar tower inside `F'`. -/
instance isScalarTower_restrict_integers_field :
    IsScalarTower (P'.restrict k F).integers P'.integers F' :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply (P'.restrict k F).integers F F',
      ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, coe_algebraMap_integers]

end

/-- The valuation-ring algebra map is local, so it induces the residue-field extension used by
`relativeDegree`. -/
instance instIsLocalHomIntegers :
    IsLocalHom (algebraMap (P'.restrict k F).integers P'.integers) where
  map_nonunit a ha := by
    rw [(P'.restrict k F).isUnit_iff_valuation_eq_one]
    rw [P'.isUnit_iff_valuation_eq_one, coe_algebraMap_integers] at ha
    exact (Valuation.HasExtension.val_map_eq_one_iff _ _ _).mp ha

/-- **The residue of a function of `F` at a place `P'` above `P`** is its residue at `P`, seen in
the larger residue field. -/
theorem algebraMap_residueField_residue (f : (P'.restrict k F).integers)
    (hf : algebraMap F F' f ∈ P'.integers) :
    algebraMap (P'.restrict k F).ResidueField P'.ResidueField (IsLocalRing.residue _ f) =
      IsLocalRing.residue P'.integers ⟨algebraMap F F' f, hf⟩ := by
  rw [IsLocalRing.ResidueField.algebraMap_residue]
  exact congrArg _ (Subtype.ext (coe_algebraMap_integers k F P' f))

/-- The residue extension of a place `P'` over the place below it is the residue extension of
their valuations, through `TauCeti.Place.residueFieldEquivValuationSubring`. -/
theorem residueFieldEquivValuationSubring_symm_algebraMap
    (x : IsLocalRing.ResidueField (P'.restrict k F).valuation.valuationSubring) :
    P'.residueFieldEquivValuationSubring.symm
        (algebraMap _ (IsLocalRing.ResidueField P'.valuation.valuationSubring) x) =
      algebraMap (P'.restrict k F).ResidueField P'.ResidueField
        ((P'.restrict k F).residueFieldEquivValuationSubring.symm x) := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  have hx : (x : F) ∈ (P'.restrict k F).integers := (P'.restrict k F).integers_def.symm ▸ x.property
  rw [IsLocalRing.ResidueField.algebraMap_residue, residueFieldEquivValuationSubring_symm_residue,
    residueFieldEquivValuationSubring_symm_residue, algebraMap_residueField_residue k F P' ⟨x, hx⟩
      ((mem_integers_restrict_iff k F P' _).1 hx)]
  exact congrArg _ (Subtype.ext (Valuation.HasExtension.coe_algebraMap_valuationSubring_eq
    (P'.restrict k F).valuation P'.valuation x))

open Polynomial in
/-- The residue field of a place is algebraic over the residue field of the place below it, for
any integral extension `F' / F`. The minimal polynomial over `F` of `y ∈ 𝒪_{P'}`, normalized so
that its coefficients lie in `𝒪_P` and one of them is a unit, reduces to a nonzero polynomial
over `F_P` vanishing at the residue of `y`. -/
instance isAlgebraic_residueField_restrict :
    Algebra.IsAlgebraic (P'.restrict k F).ResidueField P'.ResidueField := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  set p := minpoly F (y : F')
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  obtain ⟨i₀, hi₀, hdiv⟩ := (P'.restrict k F).exists_ne_zero_forall_div_mem_integers
    (fun i : Fin (p.natDegree + 1) ↦ p.coeff i) (i₁ := Fin.last _) (by simpa using hp0)
  have hlift : C (p.coeff i₀)⁻¹ * p ∈ lifts (algebraMap (P'.restrict k F).integers F) := by
    refine lifts_iff_coeff_lifts _ |>.mpr fun n ↦ ?_
    rw [coeff_C_mul]
    rcases le_or_gt n p.natDegree with hn | hn
    · exact ⟨⟨_, hdiv ⟨n, Nat.lt_succ_of_le hn⟩⟩, by simp [div_eq_inv_mul]⟩
    · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt hn]⟩
  obtain ⟨q, hq⟩ := hlift
  rw [coe_mapRingHom] at hq
  refine ⟨q.map (algebraMap _ (P'.restrict k F).ResidueField), fun h ↦ ?_, ?_⟩
  · have hc := congrArg (fun r : (P'.restrict k F).ResidueField[X] ↦ r.coeff i₀) h
    have hc' := congrArg (fun r : F[X] ↦ r.coeff i₀) hq
    simp only [coeff_map, coeff_zero, IsLocalRing.ResidueField.algebraMap_eq,
      IsLocalRing.residue_eq_zero_iff] at hc
    simp only [coeff_map, coeff_C_mul, inv_mul_cancel₀ hi₀] at hc'
    have h1 : q.coeff i₀ = 1 := Subtype.ext hc'
    rw [h1] at hc
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr hc)
  · have hy : aeval y q = 0 := by
      apply Subtype.ext
      have := hom_eval₂ q (algebraMap (P'.restrict k F).integers P'.integers) P'.integers.subtype y
      -- Both composites are `algebraMap F F'` on the elements of `𝒪_P`: the algebra structure
      -- of `𝒪_{P'}` over `𝒪_P` is the restriction of `algebraMap F F'`.
      rw [show P'.integers.subtype.comp (algebraMap (P'.restrict k F).integers P'.integers) =
        (algebraMap F F').comp (algebraMap (P'.restrict k F).integers F) from
          RingHom.ext fun _ ↦ rfl, ← eval₂_map, hq] at this
      rw [ZeroMemClass.coe_zero, aeval_def]
      exact this.trans (by simp [eval₂_mul, ← aeval_def, p])
    rw [aeval_map_algebraMap, ← IsLocalRing.ResidueField.algebraMap_eq, aeval_algebraMap_apply,
      hy, map_zero]

/-- The **relative degree** `f(P' ∣ P)` of a place `P'` of `F' / k'` over the place `P` of `F / k`
it lies over (Stichtenoth, Definition 3.1.5), defined as `Module.finrank F_P F'_{P'}` (hence `0`
when the residue field extension `F'_{P'} / F_P` is infinite). -/
noncomputable def relativeDegree : ℕ :=
  Module.finrank (P'.restrict k F).ResidueField P'.ResidueField

/-- The relative degree is the finrank of the extension of residue fields. -/
theorem relativeDegree_def :
    relativeDegree k F P' = Module.finrank (P'.restrict k F).ResidueField P'.ResidueField := by
  rw [relativeDegree]

/-- The relative degree is positive when the residue field extension is finite-dimensional, because
a residue field extension is nontrivial. -/
theorem one_le_relativeDegree
    [FiniteDimensional (P'.restrict k F).ResidueField P'.ResidueField] :
    1 ≤ relativeDegree k F P' :=
  Module.finrank_pos

omit [Algebra k F'] [IsScalarTower k k' F'] in
/-- Through the constants `k'`, the valuation ring of `P'` is a `k`-algebra. This is not an
instance: for `k = k'` it would compete with the constant-field algebra of `P'`. Use it as a local
instance together with `isScalarTower_integersAlgebraBase` and
`isScalarTower_integers_restrict`. -/
noncomputable abbrev integersAlgebraBase : Algebra k P'.integers :=
  ((algebraMap k' P'.integers).comp (algebraMap k k')).toAlgebra

omit [Algebra k F'] [IsScalarTower k k' F'] in
/-- The `k`-algebra `integersAlgebraBase` on the valuation ring of `P'` factors through the
constants `k'`. -/
theorem isScalarTower_integersAlgebraBase :
    letI := integersAlgebraBase k P'
    IsScalarTower k k' P'.integers :=
  letI := integersAlgebraBase k P'
  .of_algebraMap_eq fun _ ↦ rfl

/-- The `k`-algebra `integersAlgebraBase` on the valuation ring of `P'` is compatible with the
valuation ring of the place below. -/
theorem isScalarTower_integers_restrict :
    letI := integersAlgebraBase k P'
    IsScalarTower k (P'.restrict k F).integers P'.integers := by
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  refine .of_algebraMap_eq fun c ↦ Subtype.ext ?_
  rw [coe_algebraMap_integers, coe_algebraMap_constants, ← IsScalarTower.algebraMap_apply k F F',
    IsScalarTower.algebraMap_apply k k' P'.integers, coe_algebraMap_constants,
    ← IsScalarTower.algebraMap_apply k k' F']

/-- **The degree of a place and the degree of the place below it** (Stichtenoth, Section III.1):
the residue field `F'_{P'}` sits in the two towers `k ⊆ k' ⊆ F'_{P'}` and `k ⊆ F_P ⊆ F'_{P'}`,
whose successive degrees are `[k' : k]`, `deg P'` and `deg P`, `f(P' ∣ P)`.  Comparing them gives
`[k' : k] · deg P' = f(P' ∣ P) · deg P`.

The factor `[k' : k]` is mandatory and the identity is stated cross-multiplied: for a finite
constant extension `k' / k`, `deg P'` falls short of `f(P' ∣ P) · deg P` by exactly that factor
(whereas if `k' / k` is infinite, `Module.finrank k k' = 0` and both sides vanish). -/
theorem finrank_mul_degree_eq_relativeDegree_mul_degree_restrict :
    Module.finrank k k' * P'.degree = relativeDegree k F P' * (P'.restrict k F).degree := by
  -- The residue field of `P'` is a `k`-algebra through the constants `k'` of `F'`.
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have := isScalarTower_integers_restrict k F P'
  rw [degree_eq_finrank, degree_eq_finrank, relativeDegree_def,
    Module.finrank_mul_finrank k k' P'.ResidueField,
    mul_comm (Module.finrank (P'.restrict k F).ResidueField P'.ResidueField),
    Module.finrank_mul_finrank k (P'.restrict k F).ResidueField P'.ResidueField]

/-- **Separable residue fields stay separable over the enlarged constants**: if the residue field
of the place below `P'` is separable over `k` and `F'_{P'}` is separable over it, then `F'_{P'}` is
separable over `k'`. -/
theorem isSeparable_residueField_of_isSeparable_restrict
    [Algebra.IsSeparable k (P'.restrict k F).ResidueField]
    [Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField] :
    Algebra.IsSeparable k' P'.ResidueField := by
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have := isScalarTower_integers_restrict k F P'
  have := Algebra.IsSeparable.trans k (P'.restrict k F).ResidueField P'.ResidueField
  exact Algebra.isSeparable_tower_top_of_isSeparable k k' P'.ResidueField

/-- **A separable residue field stays linearly disjoint from purely inseparable constants**: if
`k' / k` is purely inseparable and the residue field `F_P` of the place `P` below `P'` is separable
over `k`, then a family of `F_P` linearly independent over `k` stays linearly independent over
`k'` in `F'_{P'}`. -/
theorem linearIndependent_algebraMap_residueField_of_isPurelyInseparable
    [IsPurelyInseparable k k'] [Algebra.IsSeparable k (P'.restrict k F).ResidueField] {ι : Type*}
    {b : ι → (P'.restrict k F).ResidueField} (hb : LinearIndependent k b) :
    LinearIndependent k' (algebraMap (P'.restrict k F).ResidueField P'.ResidueField ∘ b) := by
  -- The residue field of `P'` is a `k`-algebra through the constants `k'`, compatibly with the
  -- residue field of the place below.
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have := isScalarTower_integers_restrict k F P'
  let φ := IsScalarTower.toAlgHom k (P'.restrict k F).ResidueField P'.ResidueField
  exact LinearIndependent.map_of_isPurelyInseparable_of_isSeparable k'
    (fun i ↦ (Algebra.IsSeparable.isSeparable k (b i)).map φ φ.injective)
    (hb.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective))

/-- **Purely inseparable constants stay linearly disjoint from a separable residue field**: if
`k' / k` is purely inseparable and the residue field `F_P` of the place `P` below `P'` is separable
over `k`, then constants linearly independent over `k` have residues linearly independent over
`F_P`. This is the other side of
`TauCeti.Place.linearIndependent_algebraMap_residueField_of_isPurelyInseparable`: the image of
`F_P` in `F'_{P'}` and the constants are linearly disjoint over `k`. -/
theorem linearIndependent_algebraMap_constants_of_isPurelyInseparable
    [IsPurelyInseparable k k'] [Algebra.IsSeparable k (P'.restrict k F).ResidueField] {ι : Type*}
    {b : ι → k'} (hb : LinearIndependent k b) :
    LinearIndependent (P'.restrict k F).ResidueField (algebraMap k' P'.ResidueField ∘ b) := by
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have := isScalarTower_integers_restrict k F P'
  let φ := IsScalarTower.toAlgHom k (P'.restrict k F).ResidueField P'.ResidueField
  -- The image of `F_P` is separable over `k`, hence linearly disjoint from `k'`.
  have : Algebra.IsSeparable k φ.fieldRange :=
    Algebra.IsSeparable.of_algHom k _ φ.equivFieldRange.symm.toAlgHom
  exact IntermediateField.LinearDisjoint.linearIndependent_algebraMap_comp
    (φ.fieldRange.linearDisjoint_of_isPurelyInseparable_of_isSeparable k') hb

/-- The **multiplication map of the residue fields**: the `F_P`-algebra map
`F_P ⊗[k] k' → F'_{P'}`, `a ⊗ c ↦ a · c`, from the fibre of `k' / k` over the residue field `F_P`
of the place below `P'`. It is surjective exactly when the residues of the constants span
`F'_{P'}` over `F_P` (`TauCeti.Place.residueFieldMulMap_surjective_iff`), and then `F'_{P'}` is
the quotient of the fibre by its kernel. -/
noncomputable def residueFieldMulMap :
    (P'.restrict k F).ResidueField ⊗[k] k' →ₐ[(P'.restrict k F).ResidueField] P'.ResidueField :=
  letI := integersAlgebraBase k P'
  haveI := isScalarTower_integersAlgebraBase k P'
  haveI := isScalarTower_integers_restrict k F P'
  AlgHom.liftEquiv k (P'.restrict k F).ResidueField k' P'.ResidueField
    (IsScalarTower.toAlgHom k k' P'.ResidueField)

/-- The multiplication map sends `a ⊗ c` to the product of `a` and the residue of `c`. -/
@[simp]
theorem residueFieldMulMap_tmul (a : (P'.restrict k F).ResidueField) (c : k') :
    residueFieldMulMap k F P' (a ⊗ₜ c) =
      algebraMap (P'.restrict k F).ResidueField P'.ResidueField a *
        algebraMap k' P'.ResidueField c := by
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have := isScalarTower_integers_restrict k F P'
  rw [residueFieldMulMap, AlgHom.liftEquiv_tmul, IsScalarTower.coe_toAlgHom', Algebra.smul_def]

/-- The multiplication map `F_P ⊗[k] k' → F'_{P'}` is surjective exactly when the residues of the
constants span `F'_{P'}` over `F_P`. -/
theorem residueFieldMulMap_surjective_iff :
    Function.Surjective (residueFieldMulMap k F P') ↔
      Submodule.span (P'.restrict k F).ResidueField (Set.range (algebraMap k' P'.ResidueField)) =
        ⊤ := by
  rw [← AlgHom.coe_toLinearMap, ← LinearMap.range_eq_top]
  refine ⟨fun h ↦ eq_top_iff.2 (h.symm.le.trans ?_), fun h ↦ eq_top_iff.2 (h.symm.le.trans ?_)⟩
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      rw [AlgHom.toLinearMap_apply, residueFieldMulMap_tmul, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self c))
    | add x y hx hy => simpa using add_mem hx hy
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    exact ⟨1 ⊗ₜ c, by simp⟩

/-- **The fibre of purely inseparable constants embeds in the residue field**: if `k' / k` is
purely inseparable and the residue field `F_P` of the place below `P'` is separable over `k`, the
multiplication map `F_P ⊗[k] k' → F'_{P'}` is injective. A `k`-basis of `k'` gives an `F_P`-basis
of the fibre whose image stays linearly independent
(`TauCeti.Place.linearIndependent_algebraMap_constants_of_isPurelyInseparable`). -/
theorem residueFieldMulMap_injective_of_isPurelyInseparable [IsPurelyInseparable k k']
    [Algebra.IsSeparable k (P'.restrict k F).ResidueField] :
    Function.Injective (residueFieldMulMap k F P') := by
  let b := Module.Free.chooseBasis k k'
  let B := Algebra.TensorProduct.basis (P'.restrict k F).ResidueField b
  have := B.injective_constr_of_linearIndependent (R₂ := (P'.restrict k F).ResidueField)
    (v := fun i ↦ (residueFieldMulMap k F P').toLinearMap (B i)) <| by
      simpa [B, Function.comp_def] using
        linearIndependent_algebraMap_constants_of_isPurelyInseparable k F P' b.linearIndependent
  rwa [B.constr_self] at this

/-- **Purely inseparable constants keep separable residue degrees**: if `k' / k` is purely
inseparable, `F'_{P'}` is finite-dimensional over `k'`, and the residue field `F_P` of the place
`P` below `P'` is separable over `k`, then `deg P ≤ deg P'`. A `k`-basis of `F_P` stays linearly
independent over `k'` in `F'_{P'}`. -/
theorem degree_restrict_le_degree_of_isPurelyInseparable [IsPurelyInseparable k k']
    [FiniteDimensional k' P'.ResidueField] [Algebra.IsSeparable k (P'.restrict k F).ResidueField] :
    (P'.restrict k F).degree ≤ P'.degree := by
  set R := (P'.restrict k F).ResidueField
  by_cases hR : FiniteDimensional k R
  swap
  · rw [degree_eq_finrank, Module.finrank_of_not_finite hR]
    exact Nat.zero_le _
  simpa [degree_eq_finrank] using (linearIndependent_algebraMap_residueField_of_isPurelyInseparable
    k F P' (Module.finBasis k R).linearIndependent).fintype_card_le_finrank

end ResidueField

section ResidueConstants

variable [Algebra.IsIntegral F F']

/-- A constant of `k`, reduced at the place below `P'` and carried up to `F'_{P'}`, is the
residue at `P'` of the same constant seen in `k'`. -/
theorem algebraMap_residueField_algebraMap (P' : Place k' F') (c : k) :
    algebraMap (P'.restrict k F).ResidueField P'.ResidueField
        (algebraMap k (P'.restrict k F).ResidueField c) =
      algebraMap k' P'.ResidueField (algebraMap k k' c) := by
  rw [algebraMap_residueField (R := k), algebraMap_residueField (R := k'),
    IsLocalRing.ResidueField.algebraMap_residue]
  congr 1
  apply Subtype.ext
  rw [coe_algebraMap_integers, coe_algebraMap_constants, coe_algebraMap_constants,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- **A purely inseparable constant makes the residue extension at a rational place
inseparable**: if `P'` lies over a place of degree one and `k'` contains `α ∉ k` with
`α ^ (q ^ n) ∈ k`, where `q` is the exponential characteristic of `k`, then `F'_{P'}` is not
separable over the residue field of the place below. -/
theorem not_isSeparable_residueField_of_degree_eq_one (P' : Place k' F')
    (hP : (P'.restrict k F).degree = 1) (q : ℕ) [ExpChar k q] {α : k'}
    (hα : α ∉ (algebraMap k k').range) {n : ℕ} (hn : α ^ q ^ n ∈ (algebraMap k k').range) :
    ¬ Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField := by
  -- The residue of `α` would lie in the perfect closure of `F_P = k`, hence in `F_P = k`.
  intro hsep
  set S := (P'.restrict k F).ResidueField
  have := expChar_of_injective_algebraMap (algebraMap k S).injective q
  obtain ⟨c, hc⟩ := hn
  have hmem : algebraMap k' P'.ResidueField α ∈ perfectClosure S P'.ResidueField := by
    rw [mem_perfectClosure_iff_pow_mem q]
    exact ⟨n, algebraMap k S c, by rw [algebraMap_residueField_algebraMap, hc, map_pow]⟩
  rw [perfectClosure.eq_bot_of_isSeparable, IntermediateField.mem_bot] at hmem
  obtain ⟨s, hs⟩ := hmem
  obtain ⟨d, rfl⟩ := (degree_eq_one_iff_algebraMap_surjective _).mp hP s
  rw [algebraMap_residueField_algebraMap] at hs
  exact hα ⟨d, (algebraMap k' P'.ResidueField).injective hs⟩

/-- **At a rational place over a rational place, the residue extension is the constant
extension**: if `P'` and the place below it have degree one, then `F'_{P'}` is separable over the
residue field of the place below exactly when `k'` is separable over `k`, since these residue
fields are `k'` and `k`. -/
theorem isSeparable_residueField_iff_of_degree_eq_one (P' : Place k' F') (h' : P'.degree = 1)
    (h : (P'.restrict k F).degree = 1) :
    Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField ↔
      Algebra.IsSeparable k k' := by
  refine (Algebra.IsSeparable.iff_of_equiv_equiv
    ((P'.restrict k F).residueFieldEquivOfDegreeEqOne h).toRingEquiv
    (P'.residueFieldEquivOfDegreeEqOne h').toRingEquiv (RingHom.ext fun c ↦ ?_)).symm
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
    AlgEquiv.coe_toRingEquiv, residueFieldEquivOfDegreeEqOne_apply,
    algebraMap_residueField_algebraMap]

end ResidueConstants

section FibreResidueMap

variable [Algebra.IsIntegral F F'] {P : Place k F}

/-- **The residue field extension at a point of a fibre**: the map `F_P → F'_{P'}` for a place `P'`
in the fibre over a fixed place `P`. It is the `algebraMap` of residue fields
(`TauCeti.Place.fibreResidueMap_mk_rfl`), transported along the equality `P' ∩ F = P`, so that an
element of the one field `F_P` has images at all places over `P`. -/
noncomputable def fibreResidueMap (P' : {P' : Place k' F' // P'.restrict k F = P}) :
    P.ResidueField →+* P'.val.ResidueField :=
  P'.property.rec (motive := fun Q _ ↦ Q.ResidueField →+* P'.val.ResidueField)
    (algebraMap (P'.val.restrict k F).ResidueField P'.val.ResidueField)

/-- At a place `P'`, seen in the fibre over the place below it, `TauCeti.Place.fibreResidueMap` is
the `algebraMap` of residue fields. -/
@[simp]
theorem fibreResidueMap_mk_rfl (P' : Place k' F') :
    fibreResidueMap (P := P'.restrict k F) ⟨P', rfl⟩ =
      algebraMap (P'.restrict k F).ResidueField P'.ResidueField :=
  (rfl)

/-- The residue field extension at a point of a fibre sends the residue of a function of `F` to its
residue upstairs. -/
@[simp]
theorem fibreResidueMap_residue (P' : {P' : Place k' F' // P'.restrict k F = P})
    (f : P.integers) :
    fibreResidueMap P' (IsLocalRing.residue _ f) =
      IsLocalRing.residue P'.val.integers ⟨algebraMap F F' f,
        (mem_integers_restrict_iff k F P'.val f).1 (P'.property.symm ▸ f.property)⟩ := by
  obtain ⟨P', rfl⟩ := P'
  rw [fibreResidueMap_mk_rfl, algebraMap_residueField_residue]

/-- The residue field extension at a point of a fibre is compatible with the constants. -/
@[simp]
theorem fibreResidueMap_algebraMap (P' : {P' : Place k' F' // P'.restrict k F = P}) (c : k) :
    fibreResidueMap P' (algebraMap k P.ResidueField c) =
      algebraMap k' P'.val.ResidueField (algebraMap k k' c) := by
  obtain ⟨P', rfl⟩ := P'
  rw [fibreResidueMap_mk_rfl]
  exact algebraMap_residueField_algebraMap (F := F) P' c

end FibreResidueMap

section Self

variable {k k' F : Type*} [Field k] [Field k'] [Field F]
variable [Algebra k k'] [Algebra k F] [Algebra k' F] [IsScalarTower k k' F]

/-- **Enlarging the constants inside `F` does not change the residue fields**: for a place `P` of
`F / k'`, the residue field of `P` as a place of `F / k` maps isomorphically to that of `P`. -/
theorem bijective_algebraMap_residueField_restrict_self (P : Place k' F) :
    Function.Bijective (algebraMap (P.restrict k F).ResidueField P.ResidueField) := by
  refine ⟨(algebraMap (P.restrict k F).ResidueField P.ResidueField).injective, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨IsLocalRing.residue _ ⟨y, (mem_integers_restrict_iff k F P y).2 y.property⟩,
    algebraMap_residueField_residue k F P _ y.property⟩

/-- **The identity extension has relative degree one**, even when the constant field changes:
`f(P ∣ P|_F) = 1` for `P : Place k' F`. -/
@[simp]
theorem relativeDegree_self (P : Place k' F) : relativeDegree k F P = 1 := by
  rw [relativeDegree_def, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact bijective_algebraMap_residueField_restrict_self P

/-- **Along the identity extension, shrinking the constant field from `k'` to `k` multiplies the
degree by `[k' : k]`**: `deg (P|_F) = [k' : k] · deg P` for `P : Place k' F`. -/
@[simp]
theorem degree_restrict_self (P : Place k' F) :
    (P.restrict k F).degree = Module.finrank k k' * P.degree := by
  simpa using (finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k F P).symm

end Self

end Place

end TauCeti
