/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Commutativity
public import TauCeti.NumberTheory.HeckeRing.InvariantAction

/-!
# Commutation of spherical operators on representations of `GL_n`

The local Hecke ring over a discrete valuation ring with finite residue field is commutative.
Its action on the spherical vectors of any representation therefore makes all double-coset
operators commute there. This applies in particular to the Hecke operators at a split place
of a unitary group. The proof uses the spherical commutativity theorem of Shimura, §3.1,
Proposition 3.8, via `HeckeRing.GLn.mul_comm_integralGLHeckeRing`.
-/

public section

open Matrix HeckeCosetModule HeckeRing.GLn
open scoped HeckeCosetModule

namespace Representation

/-- Double-coset operators for `GL_n` over a discretely valued field commute on the vectors
fixed by its integral subgroup. The ambient endomorphisms need not commute off that subspace. -/
theorem doubleCosetOperator_apply_comm_integralGL {O K R V : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)]
    [Field K] [Algebra O K] [IsFractionRing O K] [CommSemiring R] [AddCommMonoid V] [Module R V]
    {n : ℕ} (ρ : Representation R (GL (Fin n) K) V) (g h : GL (Fin n) K) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL O K (Fin n)).subtype) 1) :
    ρ.doubleCosetOperator (integralGL O K (Fin n)) g
        (ρ.doubleCosetOperator (integralGL O K (Fin n)) h v) =
      ρ.doubleCosetOperator (integralGL O K (Fin n)) h
        (ρ.doubleCosetOperator (integralGL O K (Fin n)) g v) := by
  let H := integralGL O K (Fin n)
  let basis (a : GL (Fin n) K) : 𝕋 ⊤ H R :=
    single R (HeckeCoset.mk H H ⟨a, Submonoid.mem_top a⟩) 1
  let u : weightSpace (ρ.comp H.subtype : Representation R H V) 1 := ⟨v, hv⟩
  have he := congrArg (fun t : 𝕋 ⊤ H R ↦ (ρ.heckeRingAction t u : V))
    (HeckeRing.GLn.mul_comm_integralGLHeckeRing O K n R (basis g) (basis h))
  simpa only [basis, map_mul, mul_apply_eq_comp, heckeRingAction_single_one_apply] using he

end Representation
