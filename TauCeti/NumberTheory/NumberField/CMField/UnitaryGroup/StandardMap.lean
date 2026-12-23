/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseChange
import TauCeti.Algebra.Group.End
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Rational points of standard definite spaces over CM fields

A homomorphism `f : K →+* L` of CM fields commutes with the complex conjugations. Applied to the
entries, it maps the rational points `U(1_n)(K⁺)` of the standard definite space over `K` to those
over `L`. For an extension `L / K` this gives the base change of rational points and the action of
`Gal(L/K)` on them. The finite rational embedding turns them into the base change and the Galois
action on finite adelic unitary groups.

## Main definitions

* `TauCeti.FramedHermitianSpace.standardMap ι f`: the map of rational points along `f`.
* `TauCeti.FramedHermitianSpace.standardGaloisAction K ι`: the action of `Gal(L/K)`.

## Main results

* `TauCeti.FramedHermitianSpace.coe_iterate_standardGaloisAction`: the iterates of the action of
  `σ` are the actions of the powers of `σ`, on matrix entries.
* `TauCeti.FramedHermitianSpace.standardGaloisAction_standardMap_algebraMap`: `Gal(L/K)` fixes the
  base changes of rational points over `K`.
* `TauCeti.FramedHermitianSpace.finiteRationalEmbedding_standardMap_algebraMap`,
  `TauCeti.FramedHermitianSpace.finiteRationalEmbedding_standardGaloisAction`: compatibility with
  the finite rational embedding.

## Provenance

The two maps are the maps `j` and `ω` in the statement of
`New.exists_trace_mul_weightRep_eq_of_twistedNorm_eq` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {K L M : Type*} [Field K] [NumberField K] [IsCMField K] [Field L] [NumberField L]
  [IsCMField L] [Field M] [NumberField M] [IsCMField M] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The entrywise map `U(1_n)(K⁺) → U(1_n)(L⁺)` on rational points of standard definite spaces, for
a homomorphism `f` of CM fields. -/
def standardMap (f : K →+* L) :
    unitaryGroupOf (standard K ι).gram →* unitaryGroupOf (standard L ι).gram :=
  (MulEquiv.subgroupCongr (by rw [gram_standard, gram_standard, Matrix.map_one _ (map_zero f)
    (map_one f)])).toMonoidHom.comp
    (unitaryGroupOf.map fun x ↦ by rw [star_eq_complexConj, star_eq_complexConj, map_complexConj])

/-- The matrix of `standardMap ι f γ` is that of `γ` with `f` applied to the entries. -/
@[simp]
theorem coe_standardMap (f : K →+* L) (γ : unitaryGroupOf (standard K ι).gram) :
    (standardMap ι f γ : GL ι L) = GeneralLinearGroup.map f (γ : GL ι K) :=
  unitaryGroupOf.coe_map _ γ

/-- `standardMap` of the identity is the identity. -/
@[simp]
theorem standardMap_id : standardMap ι (RingHom.id K) = MonoidHom.id _ :=
  MonoidHom.ext fun γ ↦ Subtype.ext <| by simp

/-- `standardMap` is compatible with composition. -/
theorem standardMap_comp (g : L →+* M) (f : K →+* L) :
    standardMap ι (g.comp f) = (standardMap ι g).comp (standardMap ι f) :=
  MonoidHom.ext fun γ ↦ Subtype.ext <| by simp [GeneralLinearGroup.map_comp_apply]

/-- `standardMap` is injective. -/
theorem standardMap_injective (f : K →+* L) : Function.Injective (standardMap ι f) :=
  fun _ _ h ↦ Subtype.ext <| GeneralLinearGroup.map_injective f.injective <| by
    simpa using congrArg Subtype.val h

section Algebra

variable [Algebra K L]

variable (K ι) in
/-- The action of `Gal(L/K)` on the rational points of the standard definite space over `L`, entry
by entry. -/
def standardGaloisAction : Gal(L/K) →* MulAut (unitaryGroupOf (standard L ι).gram) where
  toFun σ := (standardMap ι (σ : L →+* L)).toMulEquiv (standardMap ι (σ.symm : L →+* L))
    (by rw [← standardMap_comp, ← standardMap_id]; congr 1; ext x; simp)
    (by rw [← standardMap_comp, ← standardMap_id]; congr 1; ext x; simp)
  map_one' := by
    ext γ i j
    simp
  map_mul' σ τ := by
    ext γ i j
    simp

omit [NumberField K] [IsCMField K] in
/-- `σ ∈ Gal(L/K)` acts on rational points as `standardMap ι σ`. -/
@[simp]
theorem standardGaloisAction_apply (σ : Gal(L/K)) (γ : unitaryGroupOf (standard L ι).gram) :
    standardGaloisAction K ι σ γ = standardMap ι (σ : L →+* L) γ :=
  (rfl)

omit [NumberField K] [IsCMField K] in
/-- Iterating the action of `σ` is the action of a power of `σ`. -/
theorem iterate_standardGaloisAction_apply (σ : Gal(L/K)) (t : ℕ)
    (δ : unitaryGroupOf (standard L ι).gram) :
    (standardGaloisAction K ι σ)^[t] δ = standardGaloisAction K ι (σ ^ t) δ := by
  rw [← pow_apply_eq_iterate, ← map_pow]

omit [NumberField K] [IsCMField K] in
/-- The matrix of the `t`-th iterate of the action of `σ` on `δ` is `δ` with `σ ^ t` applied to
the entries. -/
theorem coe_iterate_standardGaloisAction (σ : Gal(L/K)) (t : ℕ)
    (δ : unitaryGroupOf (standard L ι).gram) :
    ((standardGaloisAction K ι σ)^[t] δ : GL ι L) =
      GeneralLinearGroup.map ((σ ^ t : Gal(L/K)) : L →+* L) (δ : GL ι L) := by
  rw [iterate_standardGaloisAction_apply, standardGaloisAction_apply, coe_standardMap]

/-- `Gal(L/K)` fixes the base changes of the rational points over `K`. -/
@[simp]
theorem standardMap_algEquiv_standardMap_algebraMap (σ : Gal(L/K))
    (γ : unitaryGroupOf (standard K ι).gram) :
    standardMap ι (σ : L →+* L) (standardMap ι (algebraMap K L) γ) =
      standardMap ι (algebraMap K L) γ := by
  rw [← MonoidHom.comp_apply, ← standardMap_comp]
  congr 2
  exact RingHom.ext σ.commutes

/-- `Gal(L/K)` fixes the base changes of the rational points over `K`. -/
theorem standardGaloisAction_standardMap_algebraMap (σ : Gal(L/K))
    (γ : unitaryGroupOf (standard K ι).gram) :
    standardGaloisAction K ι σ (standardMap ι (algebraMap K L) γ) =
      standardMap ι (algebraMap K L) γ := by
  simp

/-- The finite rational embedding turns `standardMap` along `K → L` into the base change of finite
adelic unitary groups. -/
theorem finiteRationalEmbedding_standardMap_algebraMap
    (γ : unitaryGroupOf (standard K ι).gram) :
    (standard L ι).finiteRationalEmbedding (standardMap ι (algebraMap K L) γ) =
      finiteAdelicUnitaryGroup.baseChange K L ι ((standard K ι).finiteRationalEmbedding γ) :=
  Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by simp

omit [NumberField K] [IsCMField K] in
/-- The finite rational embedding is equivariant for the actions of `Gal(L/K)`. -/
theorem finiteRationalEmbedding_standardGaloisAction (σ : Gal(L/K))
    (γ : unitaryGroupOf (standard L ι).gram) :
    (standard L ι).finiteRationalEmbedding (standardGaloisAction K ι σ γ) =
      finiteAdelicUnitaryGroup.galoisAction K ι σ ((standard L ι).finiteRationalEmbedding γ) :=
  Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by simp

end Algebra

end TauCeti.FramedHermitianSpace
