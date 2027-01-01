/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Hom
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot
public import TauCeti.Algebra.GroupAction.TypeTags

/-!
# The reflections of a root datum on the points of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
and let `P` be a root datum whose weight lattice is the character lattice of `T`. The reflection
`s_i` of `P` acts on the characters of `T`, and hence on its points. This file computes that action
in terms of the coroot `α_i^∨ : 𝔾ₘ → T`:

`s_i(t) = α_i^∨(α_i(t))⁻¹ t`.

On cocharacters the action is given by the coreflections of `P`.

## Main results

* `TauCeti.SplitMaximalTorus.mapDomain_pointsMap_reflection`: the reflection `s_i` on the points of
  `T`.
* `RootPairing.coweightCocharacter_comp_reflection`: the reflection `s_i` on the cocharacters given
  by coweights.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XX, Théorème 3.1 (the action
  of the Weyl element of a root on the torus).
-/

public section

open RootPairing TauCeti TauCeti.DiagonalizableGroup WithConv

universe u v w

/-- Precomposing the cocharacter of a coweight `y` with the reflection `s_i` on characters gives the
cocharacter of `s_i y`, since the pairing is invariant: `⟨s_i χ, y⟩ = ⟨χ, s_i y⟩`. -/
theorem RootPairing.coweightCocharacter_comp_reflection {ι X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] (P : RootDatum ι X Y) (i : ι) (y : Y) :
    (P.toLinearMap.coweightCocharacter y).comp (MulDistribMulAction.toMulAut P.Aut
      (Multiplicative X) (Equiv.reflection P i)).toMonoidHom =
      P.toLinearMap.coweightCocharacter (P.coreflection i y) := by
  ext χ
  simp [RootPairing.reflection_apply, RootPairing.coreflection_apply, mul_comm]

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable (T : SplitMaximalTorus R H r) (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y)
variable {A : Type*} [CommRing A] [Algebra R A]

/-- **The reflection of a root on the points of the torus.** The reflection `s_i` of `P` sends a
point `t` of `T` to `α_i^∨(α_i(t))⁻¹ t`, where `α_i(t)` is the value of the root `α_i` at `t`. -/
theorem mapDomain_pointsMap_reflection (i : ι)
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) :
    T.coordinateMap.hom.mapDomain (pointsMap (MulDistribMulAction.toMulAut P.Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) (Equiv.reflection P i)).toMonoidHom t) =
      (T.corootPoints P i (pointsMulEquiv t (.ofAdd (P.root i))))⁻¹ *
        T.coordinateMap.hom.mapDomain t := by
  rw [corootPoints_def, cocharacter_def, BialgHom.pointsHom_cocharacter, ← map_inv, ← map_mul]
  congr 1
  apply (pointsMulEquiv (R := R) (A := A)).injective
  refine MonoidHom.ext fun χ ↦ ?_
  rw [pointsMulEquiv_pointsMap, map_mul, map_inv, mul_apply, inv_apply,
    pointsMulEquiv_cocharPoints_symm_zpowersHom, LinearMap.pairing_coweightCocharacter]
  have hχ : (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (Equiv.reflection P i)).toMonoidHom χ =
      χ * (Multiplicative.ofAdd (P.root i)) ^ (-P.toLinearMap χ.toAdd (P.coroot i)) := by
    apply Multiplicative.toAdd.injective
    simp [RootPairing.reflection_apply, sub_eq_add_neg]
  rw [MonoidHom.comp_apply, hχ, map_mul, map_zpow, zpow_neg, mul_comm]

end TauCeti.SplitMaximalTorus
