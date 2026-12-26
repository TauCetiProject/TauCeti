/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Periodic
import TauCeti.Algebra.Module.LinearMap.Iterate

/-!
# Scalar extension of Frobenius modules with a scalar power of Frobenius

Let `f : R →+* S` be a morphism of commutative rings with `f ∘ σ = τ ∘ f` for endomorphisms `σ` of
`R` and `τ` of `S`. This file shows how scalar extension along `f` changes the condition
`c F ^ d = 1` on the Frobenius `F` of a linearized Frobenius module.

## Main declarations

* `TauCeti.FrobeniusModuleCat.isPeriodic_extendScalars`: if `τ ^ n = 1`, scalar extension sends the
  modules with `a F ^ n = 1` to modules with `f a F ^ n = 1`.
* `TauCeti.FrobeniusModuleCat.extendScalarsPeriodic`: if `σ ^ d` fixes `c` and `τ ^ (d e) = 1`,
  scalar extension as a functor from the modules over `R` with `c F ^ d = 1` to the modules over `S`
  with `f c ^ e F ^ (d e) = 1`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 8.5.7.
-/

public section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : f.comp σ = τ.comp f)

/-- On the scalar extension, the operator `f a F ^ n` sends `1 ⊗ m` to `1 ⊗ a F ^ n m`. -/
theorem smul_extendScalars_frobenius_iterate_tmul_one (M : FrobeniusModuleCat σ) (a : R) (n : ℕ)
    (m : M.carrier) :
    f a • ((extendScalars f h).obj M).frobenius^[n] ((1 : S) ⊗ₜ[R,f] m) =
      (1 : S) ⊗ₜ[R,f] (a • M.frobenius^[n] m) := by
  -- The scalar `f a` moves across the tensor sign. As in `extendScalars_frobenius_tmul`, the goal
  -- is not type-correct at reducible transparency, so the steps are chained with `Eq.trans`.
  refine (congrArg (f a • ·) (extendScalars_frobenius_iterate_tmul_one f h M n m)).trans ?_
  exact (ModuleCat.ExtendScalars.smul_one_tmul f _ _).trans
    (ModuleCat.ExtendScalars.one_tmul_smul f _ a _).symm

/-- If `τ ^ n = 1`, scalar extension sends the modules with `a F ^ n = 1` to modules with
`f a F ^ n = 1`. -/
theorem isPeriodic_extendScalars (a : R) {n : ℕ} (hτ : τ^[n] = id) :
    isPeriodic σ a n ≤ (isPeriodic τ (f a) n).inverseImage (extendScalars f h) := fun M hM ↦ by
  -- The operator `f a F ^ n` is linear, because `τ ^ n = 1`, and it fixes the generators `1 ⊗ m`.
  let E := (extendScalars f h).obj M
  have hE (m : M.carrier) (v : E.carrier) (hv : v = (1 : S) ⊗ₜ[R,f] m) :
      f a • E.frobenius^[n] v = v :=
    (congrArg (f a • E.frobenius^[n] ·) hv).trans <|
      (smul_extendScalars_frobenius_iterate_tmul_one f h M a n m).trans <|
        (congrArg ((1 : S) ⊗ₜ[R,f] ·) (isPeriodic_iff.1 hM m)).trans hv.symm
  have hU (v : E.carrier) : (f a • E.frobenius.linearIterate hτ) v = f a • E.frobenius^[n] v := by
    rw [LinearMap.smul_apply, LinearMap.linearIterate_apply]
  have hid : f a • E.frobenius.linearIterate hτ = LinearMap.id :=
    LinearMap.ext_on_range (ModuleCat.ExtendScalars.span_range_oneTmul f M.carrier) fun m ↦
      (hU _).trans (hE m _ (ModuleCat.ExtendScalars.oneTmul_apply f M.carrier m))
  rw [ObjectProperty.prop_inverseImage_iff, isPeriodic_iff]
  exact fun v ↦ (hU v).symm.trans (LinearMap.congr_fun hid v)

variable {c : R} {d e : ℕ} (hc : σ^[d] c = c) (hτ : τ^[d * e] = id)
include hc hτ

/-- If `σ ^ d` fixes `c` and `τ ^ (d e) = 1`, scalar extension sends the modules with `c F ^ d = 1`
to modules with `f c ^ e F ^ (d e) = 1`. -/
theorem isPeriodic_extendScalars_pow :
    isPeriodic σ c d ≤ (isPeriodic τ (f c ^ e) (d * e)).inverseImage (extendScalars f h) := by
  rw [← map_pow]
  exact (isPeriodic_le_isPeriodic_pow hc e).trans (isPeriodic_extendScalars f h _ hτ)

/-- Scalar extension from the modules over `R` with `c F ^ d = 1` to the modules over `S` with
`f c ^ e F ^ (d e) = 1`, if `σ ^ d` fixes `c` and `τ ^ (d e) = 1`. -/
-- The object map is exposed: the types of the projection lemmas depend on it.
@[expose] noncomputable def extendScalarsPeriodic :
    (isPeriodic σ c d).FullSubcategory ⥤ (isPeriodic τ (f c ^ e) (d * e)).FullSubcategory :=
  (isPeriodic τ (f c ^ e) (d * e)).lift ((isPeriodic σ c d).ι ⋙ extendScalars f h) fun M ↦
    isPeriodic_extendScalars_pow f h hc hτ M.obj M.property

/-- The underlying module of `extendScalarsPeriodic` is the scalar extension. -/
@[simp]
theorem extendScalarsPeriodic_obj_obj (M : (isPeriodic σ c d).FullSubcategory) :
    ((extendScalarsPeriodic f h hc hτ).obj M).obj = (extendScalars f h).obj M.obj :=
  (rfl)

/-- The underlying morphism of `extendScalarsPeriodic` is the scalar extension. -/
@[simp]
theorem extendScalarsPeriodic_map_hom {M N : (isPeriodic σ c d).FullSubcategory} (a : M ⟶ N) :
    ((extendScalarsPeriodic f h hc hτ).map a).hom = (extendScalars f h).map a.hom :=
  (rfl)

end TauCeti.FrobeniusModuleCat
