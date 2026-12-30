/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Component
public import TauCeti.RingTheory.ClassGroup.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Commensurable
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Index

/-!
# Finitely many cusps for the congruence level `K₀(I)` and the component groups `Γ₀(𝔫, 𝔞)`

Let `A` be a Dedekind domain with fraction field `K` and finite class group, and let `I` be an
ideal of `A` with finite quotient. The congruence subgroup `K₀(I)` has finite index in `GL₂(A)`,
so its image in `GL₂(K)` has finitely many orbits on the projective line `ℙ¹(K)`, because the
image of every finite-index subgroup of `GL₂(A)` does
(`Projectivization.finite_orbitRel_quotient_map_of_finiteIndex`). For the ring of
integers of an imaginary quadratic field these orbits are the cusps of the Bianchi congruence
subgroup `Γ₀(𝔫)`.

When every nonzero ideal of `A` has finite index, each component group `Γ₀(𝔫, 𝔞) ≤ GL₂(K)` with
`𝔫 ≠ 0` and `𝔞 ≠ 0` is commensurable with the image of `GL₂(A)`
(`TauCeti.Gamma0Component.commensurable_range_map`), so it too has finitely many orbits on
`ℙ¹(K)`: these are its cusps.

## Main results

* `TauCeti.GL2K0.finite_orbitRel_quotient_map`: the congruence subgroup `K₀(I)` of an ideal of
  finite norm has finitely many orbits on `ℙ¹(K)`.
* `TauCeti.GL2K0.finite_orbitRel_quotient_map_comap_toGL`: so does its determinant-one part
  `K₀(I) ∩ SL₂(A)`.
* `TauCeti.Gamma0Component.finite_orbitRel_quotient`: a component group `Γ₀(𝔫, 𝔞)` with nonzero
  level and nonzero component has finitely many orbits on `ℙ¹(K)`.
-/

public section

open Matrix MulAction Projectivization
open scoped LinearAlgebra.Projectivization nonZeroDivisors

namespace TauCeti

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsDedekindDomain A]

/-- For an ideal `I` of finite norm in a Dedekind domain `A` with finite class group, the image of
the congruence subgroup `K₀(I) ≤ GL₂(A)` in `GL₂(K)` has finitely many orbits on `ℙ¹(K)`. -/
theorem GL2K0.finite_orbitRel_quotient_map [Finite (ClassGroup A)] (I : Ideal A)
    [Finite (A ⧸ I)] :
    Finite (orbitRel.Quotient ((GL2K0 I).map (GeneralLinearGroup.map (algebraMap A K)))
      (ℙ K (Fin 2 → K))) :=
  finite_orbitRel_quotient_map_of_finiteIndex

/-- For an ideal `I` of finite norm in a Dedekind domain `A` with finite class group, the image in
`GL₂(K)` of the determinant-one part `K₀(I) ∩ SL₂(A)` has finitely many orbits on `ℙ¹(K)`. -/
theorem GL2K0.finite_orbitRel_quotient_map_comap_toGL [Finite (ClassGroup A)] (I : Ideal A)
    [Finite (A ⧸ I)] :
    Finite (orbitRel.Quotient (((GL2K0 I).comap SpecialLinearGroup.toGL).map
        ((GeneralLinearGroup.map (algebraMap A K)).comp SpecialLinearGroup.toGL))
      (ℙ K (Fin 2 → K))) :=
  finite_orbitRel_quotient_map_toGL_of_finiteIndex

/-- **Finitely many cusps for the component groups**: if every nonzero ideal of the Dedekind
domain `A` has finite index and its class group is finite, then for a nonzero level `𝔫` and a
nonzero fractional ideal `𝔞` the component group `Γ₀(𝔫, 𝔞) ≤ GL₂(K)` has finitely many orbits on
`ℙ¹(K)`. -/
theorem Gamma0Component.finite_orbitRel_quotient [Ring.HasFiniteQuotients A]
    [Finite (ClassGroup A)] {𝔫 : Ideal A} (h𝔫 : 𝔫 ≠ ⊥) {𝔞 : FractionalIdeal A⁰ K} (h𝔞 : 𝔞 ≠ 0) :
    Finite (orbitRel.Quotient (Gamma0Component 𝔫 𝔞) (ℙ K (Fin 2 → K))) :=
  finite_orbitRel_quotient_of_relIndex_range_map_ne_zero (A := A) <|
    mt (Subgroup.relIndex_eq_zero_of_le_right (by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩))
      (Gamma0Component.commensurable_range_map h𝔫 h𝔞).1.relIndex_ne_zero

end TauCeti
