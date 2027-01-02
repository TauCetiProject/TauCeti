/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RepresentationTheory.HeckeAlgebra.Comap

/-!
# The unramified Hecke algebras of `GL_n`

Let `R` be a Dedekind domain with fraction field `F`, and let `S` be a set of height one primes of
`R`. At a place `v ∉ S` the integral points of the standard model of `GL_n` over the `S`-integers
are `GL_n(𝒪_v)`, so the algebra of Hecke functions of `GL_n(F_v)` with respect to them is
commutative, by Gelfand's trick. At a place `v ∈ S` the restricting subgroup is all of `GL_n(F_v)`,
and the algebra is commutative for trivial reasons.

## Main results

* `TauCeti.IntegralModel.SIntegerModel.isMulCommutative_heckeFunctionAlgebra_level_generalLinear`:
  the algebra of Hecke functions at every place is commutative.
-/

public section

open IsDedekindDomain TauCeti.AdelicPoints

namespace TauCeti.IntegralModel.SIntegerModel

/-- **The unramified Hecke algebras of `GL_n` are commutative.** At every place `v`, the algebra of
Hecke functions of `GL_n(F_v)` with respect to the restricting subgroup of the standard model of
`GL_n` over the `S`-integers is commutative. This subgroup consists of the integral points if
`v ∉ S`, and is the whole group if `v ∈ S`. -/
theorem isMulCommutative_heckeFunctionAlgebra_level_generalLinear {R F : Type*} [CommRing R]
    [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (S : Set (HeightOneSpectrum R)) (v : HeightOneSpectrum R) (A : Type*) [CommSemiring A] :
    IsMulCommutative (((generalLinear F n S).level v).HeckeFunctionAlgebra A) := by
  by_cases hv : v ∈ S
  · rw [level_of_mem _ hv]
    exact .of_comm fun f f' ↦ Subgroup.HeckeFunctionAlgebra.commute_of_inv_mem_doubleCoset (.refl _)
      (fun g ↦ ⟨g⁻¹ * g⁻¹, Subgroup.mem_top _, 1, one_mem _, by simp⟩) f f'
  refine (Subgroup.HeckeFunctionAlgebra.isMulCommutative_iff_of_comap_eq A
    (φ := (GeneralLinear.pointsMulEquiv (R := F) (A := v.adicCompletion F) n).toMonoidHom)
    (K := (Matrix.GeneralLinearGroup.map (n := Fin n) (v.adicCompletionIntegers F).subtype).range)
    (GeneralLinear.pointsMulEquiv n).surjective (Subgroup.ext fun g ↦ ?_)).2 ?_
  · rw [level_of_notMem _ hv]
    simpa using (mem_localPoints_generalLinear_iff hv).symm
  · rw [← ValuationSubring.map_algebraMap_eq_map_subtype]
    exact ⟨⟨mul_comm⟩⟩

end TauCeti.IntegralModel.SIntegerModel
