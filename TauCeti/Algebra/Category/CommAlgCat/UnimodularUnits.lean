/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.AffineSpace
public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.Category.Ring.Units
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# The coordinate of `𝔸¹ ∖ 0` as a unit

On commutative `k`-algebras, the coordinate of a point of `𝔸¹ ∖ 0` (the unimodular vectors of
length one) is a unit. It gives a map `ℤ[𝔸¹ ∖ 0] ⟶ 𝔾_m` from the free abelian functor on
`𝔸¹ ∖ 0` to the units, written additively. We also record the short exact sequence
`0 → ℤ[𝔸^d ∖ 0] → ℤ[𝔸^d] → ℤ[𝔸^d] / ℤ[𝔸^d ∖ 0] → 0` of the pair `(𝔸^d, 𝔸^d ∖ 0)`.

## Main definitions and statements

* `TauCeti.CommAlgCat.unimodularCoordUnits`: the map `ℤ[𝔸¹ ∖ 0] ⟶ 𝔾_m`, `[v] ↦ v 0`.
* `TauCeti.CommAlgCat.unimodularFreeShortComplex`,
  `TauCeti.CommAlgCat.unimodularFreeShortComplex_shortExact`: the sequence of the pair
  `(𝔸^d, 𝔸^d ∖ 0)` and its exactness.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits

namespace TauCeti.CommAlgCat

variable (k : Type u) [CommRing k]

/-- The coordinate of a point of `𝔸¹ ∖ 0` is a unit. -/
theorem isUnit_of_mem_unimodular_one {A : _root_.CommAlgCat.{u} k} {v : Fin 1 → A}
    (hv : v ∈ (unimodular.{u, 0, u} k (Fin 1)).obj A) : IsUnit (v 0) := by
  rw [mem_unimodular_iff] at hv
  simpa [Set.range_unique, Ideal.span_singleton_eq_top] using hv

/-- The coordinate `ℤ[𝔸¹ ∖ 0] ⟶ 𝔾_m`, sending a generator `[v]` to the unit `v 0`. -/
def unimodularCoordUnits :
    (unimodular.{u, 0, u} k (Fin 1)).toFunctor ⋙ AddCommGrpCat.free ⟶
      forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u} ⋙ CommRingCat.additiveUnits where
  app _ := AddCommGrpCat.freeDesc fun v ↦
    Additive.ofMul (isUnit_of_mem_unimodular_one k v.property).unit
  naturality _ _ f :=
    AddCommGrpCat.freeDesc_naturality (F := (unimodular.{u, 0, u} k (Fin 1)).toFunctor)
      (H := forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u} ⋙ CommRingCat.additiveUnits)
      (fun _ v ↦ Additive.ofMul (isUnit_of_mem_unimodular_one k v.property).unit) f fun v ↦
        Additive.toMul.injective (Units.ext (unimodular_toFunctor_map_apply k f v 0))

/-- `unimodularCoordUnits` sends a generator `[v]` to the unit `v 0`. -/
theorem unimodularCoordUnits_app_freeMk (A : _root_.CommAlgCat.{u} k)
    (v : (unimodular.{u, 0, u} k (Fin 1)).toFunctor.obj A) :
    (unimodularCoordUnits k).app A (AddCommGrpCat.freeMk v) =
      Additive.ofMul (isUnit_of_mem_unimodular_one k v.property).unit :=
  AddCommGrpCat.freeDesc_apply _ v


/-- The short complex `ℤ[𝔸^d ∖ 0] → ℤ[𝔸^d] → ℤ[𝔸^d] / ℤ[𝔸^d ∖ 0]` of functors on `k`-algebras. -/
def unimodularFreeShortComplex (d : ℕ) :
    ShortComplex (_root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) :=
  ShortComplex.mk (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin d)).ι AddCommGrpCat.free)
    (cokernel.π _) (cokernel.condition _)

/-- `ℤ[𝔸^d ∖ 0] → ℤ[𝔸^d] → ℤ[𝔸^d] / ℤ[𝔸^d ∖ 0]` is short exact. -/
theorem unimodularFreeShortComplex_shortExact (d : ℕ) :
    (unimodularFreeShortComplex k d).ShortExact :=
  { exact := ShortComplex.exact_cokernel _
    mono_f := inferInstanceAs
      (Mono (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin d)).ι AddCommGrpCat.free))
    epi_g := coequalizer.π_epi }

end TauCeti.CommAlgCat
