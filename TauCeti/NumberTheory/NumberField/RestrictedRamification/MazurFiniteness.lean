/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.MazurFiniteness
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Cohomology

/-!
# Mazur's finiteness condition for Galois groups with restricted ramification

For a number field `K` and a finite set `S` of its finite places, Hermite's theorem gives
finitely many continuous homomorphisms from each open subgroup of `G_{K,S}` to a finite discrete
group (`TauCeti.RestrictedRamification.finite_continuousMonoidHom`). For `p ≠ 0`, taking the
target to be the additive group of `ZMod p` supplies the finiteness hypothesis for global Galois
deformation rings. The condition also holds for `Gal(L / K)`, for every normal extension `L / K`
unramified outside `S`.

## References

* T. Gee, *Modularity lifting theorems*, Essential Number Theory 1 (2022), §3.1.
* M. Kisin, *Lectures on deformations of Galois representations*, Lecture 1, (1.2).
-/

public section

open IsDedekindDomain
open scoped NumberField

namespace TauCeti.RestrictedRamification

/-- The Galois group of the maximal subextension of a normal extension `Ω/K` unramified outside
a finite set `S` of finite places of a number field `K` satisfies Mazur's finiteness condition
for every `p ≠ 0`, with characters valued in the additive group of `ZMod p`. Ramification at
infinite places is allowed. -/
theorem mazurFiniteness_galoisGroupS {K Ω : Type*} [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] [Normal K Ω] (p : ℕ) [NeZero p]
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    MazurFiniteness p (galoisGroupS K Ω S) :=
  mazurFiniteness_iff_forall_finite.mpr fun U ↦
    have : Finite (U.toSubgroup →ₜ* Multiplicative (ZMod p)) :=
      finite_continuousMonoidHom S hS U.isOpen (Multiplicative (ZMod p))
    inferInstance

/-- **Mazur's finiteness condition for the subextensions of `K_S`.** If `L / K` is a normal
extension unramified outside a finite set `S` of finite places of a number field `K`, that is,
`L ≤ K_S`, then `Gal(L / K)` satisfies Mazur's finiteness condition for every `p ≠ 0`. The extension
`L / K` may be infinite, and the ambient field `Ω` need not be normal over `K`; it may be `ℂ`. -/
theorem mazurFiniteness_of_le_maxUnramifiedOutside {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] (p : ℕ) [NeZero p] {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    {L : IntermediateField K Ω} [Normal K L] (hL : L ≤ maxUnramifiedOutside K Ω S) :
    MazurFiniteness p Gal(L/K) := by
  -- Inside `L`, the maximal extension unramified outside `S` is `L` itself.
  have h : ⊤ ≤ maxUnramifiedOutside K L S := by
    rw [← comap_maxUnramifiedOutside L.val]
    exact fun x _ ↦ hL x.property
  let f : L →ₐ[K] maxUnramifiedOutside K L S :=
    (IntermediateField.inclusion h).comp IntermediateField.topEquiv.symm.toAlgHom
  exact (mazurFiniteness_galoisGroupS p S hS).of_surjective f.restrictNormalContinuousMonoidHom
    (AlgHom.restrictNormalContinuousMonoidHom_surjective _)

end TauCeti.RestrictedRamification
