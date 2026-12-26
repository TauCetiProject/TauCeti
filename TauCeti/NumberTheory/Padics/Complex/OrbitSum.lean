/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.OrbitSum
import TauCeti.Topology.Algebra.UniformRing

/-!
# Integral Galois orbit sums in `ℂ_p`

For a finite extension `K/ℚ_p`, every neighbourhood of the identity in `G_K` contains
a Frobenius lift over a finite extension of `K` together with all its powers.
For each positive `n`, some integral element of `ℂ_p` has its first `n` translates by
this lift sum to one. These elements allow averaging in semilinear representations
without dividing by `n`, even when `n` is a large power of `p`.
-/

public section

open Topology Finset UniformSpace.Completion

namespace TauCeti.PadicComplex

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K]

/-- Arbitrarily near the identity of `G_K` there are elements all of whose powers stay
in the given neighbourhood and admit integral orbit sums of one of any positive length. -/
theorem exists_forall_pow_mem_and_sum_smul_eq_one {U : Set Gal(PadicAlgCl p/K)} (hU : U ∈ 𝓝 1) :
    ∃ σ : Gal(PadicAlgCl p/K), (∀ i : ℕ, σ ^ i ∈ U) ∧ ∀ n : ℕ, 0 < n →
      ∃ a : ℂ_[p], ‖a‖ ≤ 1 ∧ ∑ i ∈ range n, (σ ^ i) • a = 1 := by
  obtain ⟨L, hL, hLU⟩ := (krullTopology_mem_nhds_one_iff K (PadicAlgCl p) _).mp hU
  let M := L.restrictScalars ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := FiniteDimensional.trans ℚ_[p] K L
  obtain ⟨f, φ, hf, hφ, hF, -⟩ := M.exists_isFrob_and_fixingSubgroup_subset_closure
  let τ := M.fixingSubgroupEquiv ⟨φ, hφ⟩
  let σ := τ.restrictScalars K
  refine ⟨σ, fun i => hLU (L.fixingSubgroup.pow_mem (L.restrictScalars_mem_fixingSubgroup τ) i),
    fun n hn => ?_⟩
  obtain ⟨x, hx, -, hs⟩ := PadicAlgCl.exists_norm_le_one_sum_pow_apply_eq_one hf hF hn
  refine ⟨x, by rwa [norm_coe], ?_⟩
  have hpow (i : ℕ) : (σ ^ i) • (x : ℂ_[p]) = ((φ ^ i) x : ℂ_[p]) := by
    simp [algEquiv_smul_coe, σ, τ, AlgEquiv.coe_pow]
  simp_rw [hpow]
  simpa only [map_sum, map_one, coeRingHom_apply] using congrArg coeRingHom hs

end TauCeti.PadicComplex
