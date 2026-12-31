/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Coadjoint.NilpotentCone
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
import TauCeti.RepresentationTheory.Langlands.TwistedCoadjointInvariants

/-!
# Checks for the twisted coadjoint invariants of Langlands parameters

Let `K` be a nonarchimedean local field with residue field of order `q`, and let `k` be a field in
which `q` is not zero. The Weil group of `K` acts trivially on the groups in this file. The twisted
invariants at a parameter are the module `H⁰(W_K, 𝔤*(1))`, see
`TauCeti.CrossedCocycle.twistedCoadjointInvariants`.

* For `𝔾ₘ`, if `q ≠ 1` in `k`, then the module of twisted invariants and the coadjoint nilpotent
  cone are both zero.
* For `𝔾ₘ`, if `q = 1` in `k`, then the module of twisted invariants at every parameter is the
  whole space `𝔤*`, and it is not contained in the coadjoint nilpotent cone. So the condition on
  `q` in the theorem on nilpotence cannot be dropped.
* For `GL₂` in characteristic zero, the module of twisted invariants at the trivial parameter is
  zero, but the coadjoint nilpotent cone contains the covector of `E₁₂`. So the inclusion can be
  strict.
-/

open CategoryTheory

namespace TauCeti.CrossedCocycle.TwistedCoadjointInvariantsChecks

open ClassFieldTheory _root_.TauCeti.CommHopfAlgCat
open _root_.ValuativeRel
open scoped TensorProduct LaurentPolynomial

universe u

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {k : Type u} [Field k] {Q : Type*} [Group Q] {η : WeilGroup K →* Q}

/-- For `𝔾ₘ`, if `q ≠ 1` in `k`, then the module of twisted invariants and the coadjoint nilpotent
cone are both zero. -/
example {ρ : Q →* Aut (_root_.CommHopfAlgCat.of k k[T;T⁻¹])} (hρ : ρ.comp η = 1)
    (c : CrossedCocycle ((pointsAction ρ k).comp η)) (hq : IsUnit (Nat.card 𝓀[K] : k))
    (h : (Nat.card 𝓀[K] : k) ≠ 1) :
    c.twistedCoadjointInvariants hq = ⊥ ∧
      coadjointNilpotentConePoints k (_root_.CommHopfAlgCat.of k k[T;T⁻¹]) k = {0} := by
  refine ⟨(Submodule.eq_bot_iff _).mpr fun ψ hψ ↦ ?_,
    coadjointNilpotentConePoints_eq_singleton_zero_of_isCocomm k _ k⟩
  rw [mem_twistedCoadjointInvariants_iff_of_isCocomm hρ] at hψ
  exact (smul_eq_zero.mp hψ).resolve_left (sub_ne_zero.mpr h)

/-- For `𝔾ₘ`, if `q = 1` in `k`, then the module of twisted invariants is the whole space `𝔤*`, and
it is not contained in the coadjoint nilpotent cone. -/
example {ρ : Q →* Aut (_root_.CommHopfAlgCat.of k k[T;T⁻¹])} (hρ : ρ.comp η = 1)
    (c : CrossedCocycle ((pointsAction ρ k).comp η)) (hq : IsUnit (Nat.card 𝓀[K] : k))
    (h : (Nat.card 𝓀[K] : k) = 1) :
    c.twistedCoadjointInvariants hq = ⊤ ∧
      ∃ ψ ∈ c.twistedCoadjointInvariants hq,
        ψ ∉ coadjointNilpotentConePoints k (_root_.CommHopfAlgCat.of k k[T;T⁻¹]) k := by
  have ht (ψ) : ψ ∈ c.twistedCoadjointInvariants hq := by
    rw [mem_twistedCoadjointInvariants_iff_of_isCocomm hρ, h, sub_self, zero_smul]
  -- The linear form that sends a tangent vector to its coordinate is not zero.
  let e := (Derivation.cotangentLinearEquiv (R := k) (A := k[T;T⁻¹]) (B := k)).trans
    (MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k))
  refine ⟨eq_top_iff.mpr fun ψ _ ↦ ht ψ, LinearMap.liftBaseChange k e.toLinearMap, ht _,
    fun h0 ↦ one_ne_zero (α := k) ?_⟩
  rw [coadjointNilpotentConePoints_eq_singleton_zero_of_isCocomm k _ k,
    Set.mem_singleton_iff] at h0
  simpa using LinearMap.congr_fun h0 (1 ⊗ₜ e.symm 1)

/-- For `GL₂` in characteristic zero, the module of twisted invariants at the trivial parameter is
zero, but the coadjoint nilpotent cone has a point that is not zero. -/
example [CharZero k]
    {ρ : Q →* Aut (_root_.CommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k 2))}
    (hρ : ρ.comp η = 1) (hq : IsUnit (Nat.card 𝓀[K] : k)) :
    (1 : CrossedCocycle ((pointsAction ρ k).comp η)).twistedCoadjointInvariants hq = ⊥ ∧
      ∃ ψ ∈ coadjointNilpotentConePoints k (GeneralLinear.coordinateHopfAlgebra k 2) k, ψ ≠ 0 := by
  have hq1 : (Nat.card 𝓀[K] : k) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_ne_one.mpr Finite.one_lt_card.ne')
  refine ⟨(Submodule.eq_bot_iff _).mpr fun ψ hψ ↦
      (smul_eq_zero.mp ((mem_twistedCoadjointInvariants_one_iff hρ).mp hψ)).resolve_left hq1,
    LinearMap.liftBaseChange k (GeneralLinear.traceCovector k (Matrix.single 0 1 1)),
    liftBaseChange_mem_coadjointNilpotentConePoints_iff.mpr
      GeneralLinear.coadjointNilpotentConeIdeal_le_ker_lift_traceCovector_single_zero_one,
    fun h ↦ one_ne_zero (α := k) ?_⟩
  -- The covector of `E₁₂` takes the value `1` at `E₂₁`.
  simpa [Matrix.trace_fin_two, Matrix.mul_apply] using LinearMap.congr_fun h
    (1 ⊗ₜ GeneralLinear.cotangentDualMatrixEquiv.symm (Matrix.single 1 0 1))

end TauCeti.CrossedCocycle.TwistedCoadjointInvariantsChecks
