/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteLocal
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.InfiniteLocal
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ArtinMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ComplexConjugation
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.IdentityComponent.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.Factorization
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Kernel
import TauCeti.NumberTheory.ClassFieldTheory.Global.Tower.Absolute
import TauCeti.NumberTheory.LocalField.Unramified.Character
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.ArtinMap
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Idele class characters attached to continuous Galois characters

For a number field `K`, pull a continuous character `χ : G_K → A` back along the absolute global
Artin map after factoring through the topological abelianization. The target can be any commutative
group with a T₁ topology, in particular the multiplicative group of a p-adic field.

* `ContinuousMonoidHom.ideleClassCharacter` is the continuous character of the idele class group
  characterized by evaluation on representatives of global Artin symbols (`eq_ideleClassCharacter`).
* `ideleClassCharacter_injective` and `mem_range_ideleClassCharacter_iff`: `χ` is determined by its
  idele class character, and the idele class characters which occur are those trivial on the
  identity component of the idele class group.
* `ideleClassCharacter_comp_mapOfAlgebra`: restricting `χ` to the absolute Galois group of a finite
  extension composes its idele class character with the norm.
* `ideleClassCharacter_ofAdicCompletion` and `ideleClassCharacter_ofCompletion` identify every
  local component with the restricted character evaluated on the corresponding local symbol.
* `exists_ideleClassCharacter_ofAdicCompletion_eq_of_mem_frobeniusSet`: the value of `χ` at an
  arithmetic Frobenius element of `G_K` is that of the idele class character at some uniformizer.
* `map_ideleClassCharacter_unitFiltration_zero` identifies the image of local units with the
  image of inertia. In particular unramifiedness passes in both directions. At an unramified
  place, `ideleClassCharacter_ofAdicCompletion_of_isUniformizer` evaluates any uniformizer
  at any **arithmetic** Frobenius lift.
* `ideleClassCharacter_ofAdicCompletion_of_unramified` evaluates any nonzero local element
  by raising that Frobenius value to the normalized valuation. For a number-field element
  `ideleClassCharacter_ofAdicCompletion_algebraMap_of_unramified` expresses the exponent
  as its multiplicity in a principal fractional ideal.
* `inv_ideleClassCharacter_ofAdicCompletion` and
  `inv_ideleClassCharacter_ofAdicCompletion_of_isUniformizer` are the same local formulas in the
  geometric normalization, where a uniformizer is evaluated at a **geometric** Frobenius lift.
* `ideleClassCharacter_ofAdicCompletion_of_mk_eq_weilArtinMap` evaluates the finite components on
  the local Weil groups.
* `ideleClassCharacter_ofCompletion_of_isComplexConjugation` evaluates the component at a real place
  on a negative element as the value of `χ` at a complex conjugation.

The arithmetic convention is that of `absoluteGlobalArtinMap`. The finite-idele map
`finiteIdeleArtinMap` uses the geometric convention, hence the inverse in
`ideleClassCharacter_ofFiniteIdele`. The finite idele of a totally positive principal element
is evaluated at one. The local character formulas follow from
`absoluteGlobalArtinMap_ofAdicCompletion_eq_of_mk_eq_artinMap` and
`absoluteGlobalArtinMap_ofCompletion_eq_of_mk_eq_infiniteArtinAt`.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Proposition 5.2 and Theorem 5.3.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, §2.4.
-/

public noncomputable section

open scoped NumberField nonZeroDivisors
open TauCeti TauCeti.ClassFieldTheory NumberField IsDedekindDomain
open IsDedekindDomain.FiniteAdeleRing ValuativeRel
open TauCeti.GlobalNumberFields TauCeti.GaloisRep

namespace ContinuousMonoidHom

variable {K : Type} [Field K] [NumberField K]
  {A : Type*} [CommGroup A] [TopologicalSpace A] [T1Space A]
  (χ : Field.absoluteGaloisGroup K →ₜ* A)

/-- The idele class character attached to a continuous Galois character by
arithmetic reciprocity. -/
def ideleClassCharacter : IdeleClassGroup (𝓞 K) K →ₜ* A :=
  (TopologicalAbelianization.lift χ).comp
    ⟨absoluteGlobalArtinMap K, continuous_absoluteGlobalArtinMap K⟩

/-- An idele class is evaluated at its absolute global Artin symbol. -/
theorem ideleClassCharacter_apply (c : IdeleClassGroup (𝓞 K) K) :
    χ.ideleClassCharacter c = TopologicalAbelianization.lift χ (absoluteGlobalArtinMap K c) :=
  (rfl)

/-- A representative of the Artin symbol suffices to evaluate the character. -/
theorem ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap
    {c : IdeleClassGroup (𝓞 K) K} {σ : Field.absoluteGaloisGroup K}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = absoluteGlobalArtinMap K c) :
    χ.ideleClassCharacter c = χ σ := by
  rw [ideleClassCharacter_apply, ← hσ, TopologicalAbelianization.lift_mk]

variable {χ} in
/-- The arithmetic reciprocity identity on all representatives characterizes the pullback. -/
theorem eq_ideleClassCharacter {ψ : IdeleClassGroup (𝓞 K) K →ₜ* A}
    (h : ∀ (c : IdeleClassGroup (𝓞 K) K) (σ : Field.absoluteGaloisGroup K),
      (σ : Field.absoluteGaloisGroupAbelianization K) = absoluteGlobalArtinMap K c → ψ c = χ σ) :
    ψ = χ.ideleClassCharacter := by
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (absoluteGlobalArtinMap K c)
  rw [h c σ hσ, ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap χ hσ]

/-- Pullback commutes with a change of value group. -/
theorem ideleClassCharacter_comp {B : Type*} [CommGroup B] [TopologicalSpace B] [T1Space B]
    (f : A →ₜ* B) :
    (f.comp χ).ideleClassCharacter = f.comp χ.ideleClassCharacter := by
  symm
  apply eq_ideleClassCharacter
  intro c σ hσ
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap χ hσ]

/-- The trivial Galois character gives the trivial idele class character. -/
@[simp]
theorem ideleClassCharacter_one :
    (1 : Field.absoluteGaloisGroup K →ₜ* A).ideleClassCharacter = 1 :=
  (eq_ideleClassCharacter fun _ _ _ ↦ by simp).symm

/-- Pullback along the Artin map respects products. -/
@[simp]
theorem ideleClassCharacter_mul [ContinuousMul A] (χ' : Field.absoluteGaloisGroup K →ₜ* A) :
    (χ * χ').ideleClassCharacter = χ.ideleClassCharacter * χ'.ideleClassCharacter :=
  (eq_ideleClassCharacter fun _ _ hσ ↦ by
    simp [ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap _ hσ]).symm

/-- Pullback along the Artin map respects powers. -/
@[simp]
theorem ideleClassCharacter_pow [ContinuousMul A] (n : ℕ) :
    (χ ^ n).ideleClassCharacter = χ.ideleClassCharacter ^ n :=
  (eq_ideleClassCharacter fun _ _ hσ ↦ by
    simp [ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap _ hσ]).symm

/-- Pullback along the Artin map respects inversion. -/
@[simp]
theorem ideleClassCharacter_inv [IsTopologicalGroup A] :
    (χ⁻¹).ideleClassCharacter = χ.ideleClassCharacter⁻¹ :=
  (eq_ideleClassCharacter fun _ _ hσ ↦ by
    simp [ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap _ hσ]).symm

/-- The arithmetic character on a finite idele evaluates the inverse of its
geometric Artin symbol. -/
theorem ideleClassCharacter_ofFiniteIdele (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    χ.ideleClassCharacter (IdeleGroup.ofFiniteIdele (𝓞 K) K a) =
      (TopologicalAbelianization.lift χ (finiteIdeleArtinMap K a))⁻¹ := by
  rw [ideleClassCharacter_apply, finiteIdeleArtinMap_apply, map_inv, inv_inv]

/-- **The value at a Frobenius element of the absolute Galois group.** If `σ ∈ G_K` is an arithmetic
Frobenius element at the finite place `v`, then `χ σ` is the value of the idele class character of
`χ` at the class of some uniformizer of `K_v`. The place may be ramified for `χ`, and the
uniformizer depends on `σ`. -/
theorem exists_ideleClassCharacter_ofAdicCompletion_eq_of_mem_frobeniusSet
    {v : HeightOneSpectrum (𝓞 K)} {σ : Field.absoluteGaloisGroup K} (hσ : σ ∈ frobeniusSet {v}) :
    ∃ π : (v.adicCompletion K)ˣ, Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) ∧
      χ.ideleClassCharacter (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π) = χ σ := by
  obtain ⟨_, rfl, Q, _, hQ, hfrob⟩ := mem_frobeniusSet.1 hσ
  obtain ⟨π, hπ, h⟩ := hfrob.exists_finiteIdeleArtinMap_eq hQ
  refine ⟨π, hπ, ?_⟩
  have h' := χ.ideleClassCharacter_ofFiniteIdele (FiniteAdeleRing.unitsOfAdicCompletion K _ π)
  rw [h, TopologicalAbelianization.lift_mk, map_inv, inv_inv] at h'
  rwa [IdeleClassGroup.ofAdicCompletion_apply, HeightOneSpectrum.ofAdicCompletion_eq_ofFiniteIdele]

/-- The arithmetic character on finite ideles kills totally positive principal elements. -/
theorem ideleClassCharacter_ofFiniteIdele_unitEmbedding_of_isTotallyPositive {x : Kˣ}
    (hx : IsTotallyPositive (x : K)) :
    χ.ideleClassCharacter
      (IdeleGroup.ofFiniteIdele (𝓞 K) K (unitEmbedding (𝓞 K) K x)) = 1 := by
  rw [ideleClassCharacter_ofFiniteIdele,
    finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive hx, map_one, inv_one]

/-- Principal reciprocity in the simp normal form of total positivity. -/
@[simp]
theorem ideleClassCharacter_ofFiniteIdele_unitEmbedding_of_pos {x : Kˣ}
    (hx : ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < InfinitePlace.embedding_of_isReal hw ↑x) :
    χ.ideleClassCharacter
      (IdeleGroup.ofFiniteIdele (𝓞 K) K (unitEmbedding (𝓞 K) K x)) = 1 :=
  χ.ideleClassCharacter_ofFiniteIdele_unitEmbedding_of_isTotallyPositive
    (isTotallyPositive_iff.mpr hx)

/-- The idele class character attached to the continuous Galois character `χ` is
trivial on the identity component. -/
theorem ideleClassCharacter_eq_one_of_mem_connectedComponent
    {c : IdeleClassGroup (𝓞 K) K} (hc : c ∈ connectedComponent 1) :
    χ.ideleClassCharacter c = 1 := by
  rw [ideleClassCharacter_apply, absoluteGlobalArtinMap_eq_one_of_mem_connectedComponent K hc,
    map_one]

/-- The idele class character attached to `χ` takes the same values as `χ`. -/
@[simp]
theorem range_ideleClassCharacter : Set.range χ.ideleClassCharacter = Set.range χ := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun c ↦ ?_)
    (Set.range_subset_iff.mpr fun σ ↦ ?_)
  · obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (absoluteGlobalArtinMap K c)
    exact ⟨σ, (ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap χ hσ).symm⟩
  · obtain ⟨c, hc⟩ := surjective_absoluteGlobalArtinMap K σ
    exact ⟨c, ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap χ hc.symm⟩

/-- A continuous Galois character is determined by its idele class character. -/
theorem ideleClassCharacter_injective :
    Function.Injective (ideleClassCharacter (K := K) (A := A)) := by
  intro χ χ' h
  ext σ
  obtain ⟨c, hc⟩ := surjective_absoluteGlobalArtinMap K σ
  rw [← ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap χ hc.symm, h,
    ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap χ' hc.symm]

variable {χ} in
/-- Two continuous Galois characters are equal exactly when their idele class characters are. -/
@[simp]
theorem ideleClassCharacter_inj {χ' : Field.absoluteGaloisGroup K →ₜ* A} :
    χ.ideleClassCharacter = χ'.ideleClassCharacter ↔ χ = χ' :=
  ideleClassCharacter_injective.eq_iff

variable {χ} in
/-- The idele class character of `χ` is trivial exactly when `χ` is. -/
@[simp]
theorem ideleClassCharacter_eq_one_iff : χ.ideleClassCharacter = 1 ↔ χ = 1 :=
  ideleClassCharacter_injective.eq_iff' ideleClassCharacter_one

/-- **The idele class characters attached to Galois characters.** A continuous character of the
idele class group comes from a continuous character of the absolute Galois group exactly when it is
trivial on the identity component. -/
theorem mem_range_ideleClassCharacter_iff {ψ : IdeleClassGroup (𝓞 K) K →ₜ* A} :
    ψ ∈ Set.range (ideleClassCharacter (K := K) (A := A)) ↔
      Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) ≤ ψ.ker := by
  constructor
  · rintro ⟨χ, rfl⟩ c hc
    exact χ.ideleClassCharacter_eq_one_of_mem_connectedComponent hc
  · intro h
    refine ⟨TopologicalAbelianization.lift.symm ((quotientLift ψ _ h).comp
      (absoluteGlobalArtinEquiv K).symm.toContinuousMonoidHom),
      ContinuousMonoidHom.ext fun c ↦ ?_⟩
    rw [ideleClassCharacter_apply, Equiv.apply_symm_apply]
    simp

/-- **Restriction of Galois characters corresponds to the norm.** For a finite extension `L/K` of
number fields with compatibly embedded algebraic closures, the idele class character of the
restriction of `χ` to `G_L` is the composite of the idele class character of `χ` with the norm
`C_L → C_K`. -/
theorem ideleClassCharacter_comp_mapOfAlgebra {L : Type} [Field L] [NumberField L] [Algebra K L]
    [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)] :
    (χ.comp (Field.absoluteGaloisGroup.mapOfAlgebra K L)).ideleClassCharacter =
      χ.ideleClassCharacter.comp (ideleClassNormMap K L) := by
  refine (eq_ideleClassCharacter fun c σ hσ ↦ ?_).symm
  rw [coe_comp, coe_comp, Function.comp_apply, Function.comp_apply]
  exact ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap χ
    (c.absoluteGlobalArtinMap_ideleClassNormMap σ hσ).symm

/-- To compute a local component by restriction, compare global and local symbols
on representatives in the local Galois group. -/
private theorem ideleClassCharacter_eq_lift_comp_mapOfAlgebra
    {F : Type*} [Field F] [Algebra K F] [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (c : IdeleClassGroup (𝓞 K) K) (x : Field.absoluteGaloisGroupAbelianization F)
    (hx : ∀ σ : Field.absoluteGaloisGroup F, (σ : Field.absoluteGaloisGroupAbelianization F) = x →
      absoluteGlobalArtinMap K c =
        (Field.absoluteGaloisGroup.mapOfAlgebra K F σ :
          Field.absoluteGaloisGroupAbelianization K)) :
    χ.ideleClassCharacter c =
      TopologicalAbelianization.lift (χ.comp (Field.absoluteGaloisGroup.mapOfAlgebra K F)) x := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective x
  rw [ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap χ (hx σ hσ).symm, ← hσ,
    TopologicalAbelianization.lift_mk, ContinuousMonoidHom.coe_comp, Function.comp_apply]

section Finite

variable (v : HeightOneSpectrum (𝓞 K))
  [Algebra (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]

local notation "F" => HeightOneSpectrum.adicCompletion K v
local notation "ρ" => ContinuousMonoidHom.comp χ (Field.absoluteGaloisGroup.mapOfAlgebra K F)

/-- At every finite place the component is the restricted character evaluated
on the arithmetic local Artin symbol, including at a ramified place. -/
theorem ideleClassCharacter_ofAdicCompletion (x : Fˣ) :
    χ.ideleClassCharacter (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) =
      TopologicalAbelianization.lift ρ (artinMap F x) :=
  ideleClassCharacter_eq_lift_comp_mapOfAlgebra χ _ _
    (fun _ hσ ↦ absoluteGlobalArtinMap_ofAdicCompletion_eq_of_mk_eq_artinMap v x hσ)

/-- **Geometric normalization at a finite place.** The inverse of the idele class character of `χ`
is, at every finite place, the restricted character evaluated on the geometric local Artin
symbol. -/
theorem inv_ideleClassCharacter_ofAdicCompletion (x : Fˣ) :
    (χ.ideleClassCharacter (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x))⁻¹ =
      TopologicalAbelianization.lift ρ (geometricArtinMap F x) := by
  rw [ideleClassCharacter_ofAdicCompletion, geometricArtinMap_apply, map_inv]

/-- **The finite components on the local Weil groups.** If `w` in the Weil group of the completion
represents the local Artin symbol of `x`, the component at `v` of the idele class character of `χ`
takes at `x` the value of `χ` at the image of `w` in the absolute Galois group of `K`. -/
theorem ideleClassCharacter_ofAdicCompletion_of_mk_eq_weilArtinMap {x : Fˣ} {w : WeilGroup F}
    (hw : (w : TopologicalAbelianization (WeilGroup F)) = weilArtinMap F x) :
    χ.ideleClassCharacter (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) =
      χ (Field.absoluteGaloisGroup.mapOfAlgebra K F (weilToAbsolute F w)) := by
  rw [ideleClassCharacter_ofAdicCompletion, ← weilToAbsoluteAbelianization_weilArtinMap, ← hw,
    weilToAbsoluteAbelianization_mk, TopologicalAbelianization.lift_mk,
    ContinuousMonoidHom.coe_comp, Function.comp_apply]

/-- The image of the local units under the idele class character is exactly
the image of inertia under the restricted Galois character. -/
theorem map_ideleClassCharacter_unitFiltration_zero :
    (unitFiltration F 0).map (χ.ideleClassCharacter.toMonoidHom.comp
      (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v)) =
      (inertiaSubgroup F).map (ρ).toMonoidHom := by
  have he : χ.ideleClassCharacter.toMonoidHom.comp (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) =
      (TopologicalAbelianization.lift ρ).toMonoidHom.comp (artinMap F) :=
    MonoidHom.ext (χ.ideleClassCharacter_ofAdicCompletion v)
  rw [he, ← Subgroup.map_map, map_artinMap_unitFiltration_zero, Subgroup.map_map]
  exact congrArg (fun f ↦ (inertiaSubgroup F).map f) (TopologicalAbelianization.coe_lift_comp_mk' ρ)

/-- The finite component is unramified exactly when the Galois character
is unramified at this place. -/
theorem unitFiltration_zero_le_ker_ideleClassCharacter_iff :
    unitFiltration F 0 ≤ (χ.ideleClassCharacter.toMonoidHom.comp
      (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v)).ker ↔
      inertiaSubgroup F ≤ (ρ).toMonoidHom.ker := by
  rw [← Subgroup.map_eq_bot_iff, ← Subgroup.map_eq_bot_iff,
    map_ideleClassCharacter_unitFiltration_zero]

/-- At an unramified place every uniformizer has the value of the character
at any arithmetic Frobenius lift. -/
theorem ideleClassCharacter_ofAdicCompletion_of_isUniformizer
    (hχ : inertiaSubgroup F ≤ (ρ).toMonoidHom.ker)
    {π : Fˣ} (hπ : IsUniformizer F π) {σ : Field.absoluteGaloisGroup F}
    (hσ : IsArithFrobeniusLift F σ) :
    χ.ideleClassCharacter (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π) =
      χ (Field.absoluteGaloisGroup.mapOfAlgebra K F σ) := by
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap F π)
  have ht := isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer F hπ τ hτ
  have hm := MonoidHom.mem_ker.mp (hχ (ht.isArithFrobeniusLift_iff_inv_mul_mem.mp hσ))
  rw [map_mul, map_inv, inv_mul_eq_one] at hm
  rw [ideleClassCharacter_ofAdicCompletion, ← hτ, TopologicalAbelianization.lift_mk]
  exact hm

/-- **Geometric normalization at a uniformizer.** At an unramified place the inverse of the idele
class character of `χ` takes at every uniformizer the value of `χ` at any geometric Frobenius lift,
that is, at any `σ` whose inverse is an arithmetic Frobenius lift. -/
theorem inv_ideleClassCharacter_ofAdicCompletion_of_isUniformizer
    (hχ : inertiaSubgroup F ≤ (ρ).toMonoidHom.ker)
    {π : Fˣ} (hπ : IsUniformizer F π) {σ : Field.absoluteGaloisGroup F}
    (hσ : IsArithFrobeniusLift F σ⁻¹) :
    (χ.ideleClassCharacter (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π))⁻¹ =
      χ (Field.absoluteGaloisGroup.mapOfAlgebra K F σ) := by
  rw [ideleClassCharacter_ofAdicCompletion_of_isUniformizer χ v hχ hπ hσ, map_inv, map_inv, inv_inv]

/-- At an unramified place the local component takes the value on any arithmetic Frobenius
lift to the power given by the normalized valuation. -/
theorem ideleClassCharacter_ofAdicCompletion_of_unramified
    (hχ : inertiaSubgroup F ≤ (ρ).toMonoidHom.ker)
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobeniusLift F σ) (x : Fˣ) :
    χ.ideleClassCharacter (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) =
      χ (Field.absoluteGaloisGroup.mapOfAlgebra K F σ) ^ (normalizedValuation F x).toAdd := by
  let δ := χ.ideleClassCharacter.toMonoidHom.comp (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v)
  have hδ (u : Fˣ) (hu : valuation F (u : F) = 1) : δ u = 1 :=
    MonoidHom.mem_ker.mp ((χ.unitFiltration_zero_le_ker_ideleClassCharacter_iff v).mpr hχ
      ((mem_unitFiltration_zero u).mpr hu))
  obtain ⟨π, hπ⟩ := exists_isUniformizer F
  have he := apply_eq_unramifiedCharacter_of_isUniformizer (δ := δ) hδ hπ x
  have hπ' : δ π = χ (Field.absoluteGaloisGroup.mapOfAlgebra K F σ) := by
    simpa only [δ, MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom,
      MonoidHom.coe_ofClass] using
      χ.ideleClassCharacter_ofAdicCompletion_of_isUniformizer v hχ hπ hσ
  rw [unramifiedCharacter_apply, hπ'] at he
  simpa only [δ, MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass] using he

/-- On a number-field element the local exponent is the multiplicity of the prime in the
principal fractional ideal. Negative multiplicities are permitted. -/
theorem ideleClassCharacter_ofAdicCompletion_algebraMap_of_unramified
    (hχ : inertiaSubgroup F ≤ (ρ).toMonoidHom.ker)
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobeniusLift F σ) (x : Kˣ) :
    χ.ideleClassCharacter (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v
      (Units.map (algebraMap K F : K →* F) x)) =
      χ (Field.absoluteGaloisGroup.mapOfAlgebra K F σ) ^
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)) := by
  rw [ideleClassCharacter_ofAdicCompletion_of_unramified χ v hχ hσ,
    FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]
  congr 1
  rw [← WithZero.log_exp ((normalizedValuation F
      (Units.map (algebraMap K F : K →* F) x)).toAdd),
    WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd,
    v.coe_normalizedValuation_unitsMap_algebraMap (K := K) x, WithZero.log_inv]

end Finite

section Infinite

variable (w : InfinitePlace K)

/-- At an archimedean place the local component is obtained by the
archimedean reciprocity map. -/
theorem ideleClassCharacter_ofCompletion
    [Algebra (AlgebraicClosure K) (AlgebraicClosure w.Completion)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure w.Completion)]
    (x : w.Completionˣ) :
    χ.ideleClassCharacter (IdeleClassGroup.ofCompletion (𝓞 K) K w x) =
      TopologicalAbelianization.lift
        (χ.comp (Field.absoluteGaloisGroup.mapOfAlgebra K w.Completion))
        (infiniteArtinAt w x) :=
  ideleClassCharacter_eq_lift_comp_mapOfAlgebra χ _ _
    (fun _ hσ ↦ absoluteGlobalArtinMap_ofCompletion_eq_of_mk_eq_infiniteArtinAt w x hσ)

/-- At a complex place all elements, and at a real place all positive elements,
have trivial image. -/
theorem ideleClassCharacter_ofCompletion_eq_one (x : w.Completionˣ)
    (hx : ∀ hw : w.IsReal, 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw x) :
    χ.ideleClassCharacter (IdeleClassGroup.ofCompletion (𝓞 K) K w x) = 1 := by
  rw [ideleClassCharacter_apply, absoluteGlobalArtinMap_ofCompletion_eq_one w x hx, map_one]

variable {w} in
/-- **The component at a real place and complex conjugation.** At a real place, the idele class
character of `χ` takes at every negative element the value of `χ` at any complex conjugation. -/
theorem ideleClassCharacter_ofCompletion_of_isComplexConjugation
    {c : Field.absoluteGaloisGroup K} (hc : IsComplexConjugation w c) {x : w.Completionˣ}
    (hx : InfinitePlace.Completion.extensionEmbeddingOfIsReal hc.isReal x < 0) :
    χ.ideleClassCharacter (IdeleClassGroup.ofCompletion (𝓞 K) K w x) = χ c := by
  obtain ⟨c', hc', hc'x⟩ :=
    exists_isComplexConjugation_mk_eq_absoluteGlobalArtinMap_ofCompletion hc.isReal hx
  rw [ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap χ hc'x]
  simpa only [isConj_iff_eq, MonoidHom.coe_ofClass] using
    (χ : Field.absoluteGaloisGroup K →* A).map_isConj (hc'.isConj hc)

end Infinite

end ContinuousMonoidHom
