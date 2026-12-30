/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# The absolute Galois group of an algebraic extension inside that of the base

Let `L/K` be an algebraic extension of fields, not necessarily separable, and `τ : Kˢ → Lˢ` a
`K`-embedding of separable closures. Then `Lˢ` is purely inseparable over the image of `Kˢ`, so an
automorphism of `Lˢ` is determined by its restriction to `Kˢ`, and the map `G_L → G_K` along `τ` is
injective.

Its image is closed, and an open subgroup `V` of `G_K` containing it comes from a finite separable
subextension of `L/K`: the fixed field of `V` in `Kˢ` is finite over `K`, and `τ` carries it into
`L`. This turns statements about open subgroups of `G_K`, such as those on the continuous
cohomology of a closed subgroup, into statements about finite subextensions of `L/K`.

## Main results

* `TauCeti.isPurelyInseparable_separableClosure`: `Lˢ/Kˢ` is purely inseparable for `L/K` algebraic.
* `TauCeti.injective_absoluteGaloisGroupMap`: `G_L → G_K` is injective for `L/K` algebraic.
* `TauCeti.exists_range_absoluteGaloisGroupMap_le_of_isOpen`: an open subgroup of `G_K` that
  contains the image of `G_L` contains the image of `G_E` for a finite separable subextension `E` of
  `L/K`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II, §1.1, for the map `G_L → G_K` of an
  extension of fields.
-/

public section

namespace TauCeti

open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For `L/K` algebraic, `Lˢ` is purely inseparable over `Kˢ`, embedded by any `τ`. -/
theorem isPurelyInseparable_separableClosure [Algebra.IsAlgebraic K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    letI := (τ : SeparableClosure K →+* SeparableClosure L).toAlgebra
    IsPurelyInseparable (SeparableClosure K) (SeparableClosure L) := by
  let := (τ : SeparableClosure K →+* SeparableClosure L).toAlgebra
  have : IsScalarTower K (SeparableClosure K) (SeparableClosure L) :=
    .of_algebraMap_eq fun x ↦ (τ.commutes x).symm
  have : Algebra.IsAlgebraic K (SeparableClosure L) := .trans K L _
  have : Algebra.IsAlgebraic (SeparableClosure K) (SeparableClosure L) :=
    .tower_top (K := K) _
  infer_instance

/-- **The absolute Galois group of an algebraic extension embeds in that of the base**: for `L/K`
algebraic, not necessarily separable, the map `G_L → G_K` along any `K`-embedding `Kˢ → Lˢ` is
injective.The corresponding statement for Mathlib's map between the automorphism groups of algebraic
closures is `TauCeti.injective_absoluteGaloisGroup_mapOfAlgebra`. -/
theorem injective_absoluteGaloisGroupMap [Algebra.IsAlgebraic K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Injective (absoluteGaloisGroupMap τ) := by
  let := (τ : SeparableClosure K →+* SeparableClosure L).toAlgebra
  have := isPurelyInseparable_separableClosure τ
  refine (injective_iff_map_eq_one _).2 fun g hg ↦ ?_
  -- `g` is linear over `Kˢ`, and `Lˢ` has only one endomorphism over `Kˢ`
  let g' : SeparableClosure L →ₐ[SeparableClosure K] SeparableClosure L :=
    { (g : SeparableClosure L →+* SeparableClosure L) with
      commutes' := (absoluteGaloisGroupMap_eq_iff τ).1 hg }
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun (Subsingleton.elim g' (AlgHom.id _ _)) x

/-- **Open subgroups containing the absolute Galois group of an algebraic extension.** Let `L/K` be
an extension and `V` an open subgroup of `G_K` that contains the image of `G_L` along `τ : Kˢ → Lˢ`.
Then `V` contains the image of `G_E`, along a suitable embedding `Kˢ → Eˢ`, for some finite
separable subextension `E` of `L/K`. -/
theorem exists_range_absoluteGaloisGroupMap_le_of_isOpen
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) {V : Subgroup (AbsoluteGaloisGroup K)}
    (hV : IsOpen (V : Set (AbsoluteGaloisGroup K))) (hτ : ∀ g, absoluteGaloisGroupMap τ g ∈ V) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧
      ∃ τ' : SeparableClosure K →ₐ[K] SeparableClosure E, ∀ g, absoluteGaloisGroupMap τ' g ∈ V := by
  -- `V` is the subgroup fixing a finite extension `M` of `K` in `Kˢ`
  let M : IntermediateField K (SeparableClosure K) := fixedField V
  have hM : M.fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V, Subgroup.isClosed_of_isOpen V hV⟩
  have : FiniteDimensional K M := (InfiniteGalois.isOpen_iff_finite M).1 (by rw [hM]; exact hV)
  -- `τ` carries `M` into `L`
  let ι : L →ₐ[K] SeparableClosure L := IsScalarTower.toAlgHom K L _
  have hι (y : M) : τ.comp M.val y ∈ ι.range := by
    obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (τ y)).2 fun g ↦ by
      rw [← absoluteGaloisGroupMap_commutes τ g]
      exact congrArg τ (y.property ⟨_, hτ g⟩)
    exact ⟨z, hz⟩
  let j : M →ₐ[K] L := ((AlgEquiv.ofInjectiveField ι).symm : ι.range →ₐ[K] L).comp
    ((τ.comp M.val).codRestrict ι.range hι)
  let e : M ≃ₐ[K] j.fieldRange := AlgEquiv.ofInjectiveField j
  let σ : j.fieldRange →ₐ[K] SeparableClosure K := M.val.comp e.symm
  have hσ : σ.fieldRange = M := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨e ⟨x, hx⟩, by simp [σ]⟩⟩
    rintro ⟨y, rfl⟩
    exact (e.symm y).property
  refine ⟨j.fieldRange, e.toLinearEquiv.finiteDimensional, .of_algHom K _ σ,
    separableClosureAlgEquiv K _ σ, fun g ↦ ?_⟩
  have hle : σ.fieldRange.fixingSubgroup ≤ V := (hσ ▸ hM).le
  rw [absoluteGaloisGroupMap_separableClosureAlgEquiv]
  exact hle (absoluteGaloisGroupEquivFixingSubgroup K _ σ g).property

end TauCeti
