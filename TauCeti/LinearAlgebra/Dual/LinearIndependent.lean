/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Pi
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.LinearAlgebra.Dual.DoubleDual

/-!
# Scaled dual families of a finite linearly independent family of functionals

Let `R` be a domain and `f` a finite linearly independent family of linear functionals on `M`.
There need not be a family `x` in `M` with `fⱼ(xᵢ) = δᵢⱼ`: on `M = ℤ` the functional `f = (2 ·)`
is linearly independent, but `2` takes no value `1`. There is one up to a common nonzero scalar:
`fⱼ(xᵢ) = a δᵢⱼ` for some `a ≠ 0`.

The proof: the map `ρ : M → R^ι`, `x ↦ (fⱼ x)ⱼ` has torsion cokernel, since a functional on `R^ι`
killing its range is `c ↦ Σ cⱼ φⱼ` with `Σ φⱼ fⱼ = 0`, so it is zero
(`Submodule.isTorsion_quotient_of_forall_dual_eq_zero`). A finite torsion module is annihilated by
a single `a ≠ 0`, so every `a eⱼ` lies in the range of `ρ`.

For a pairing `p : M × N → R` and a linearly independent family `v` in `N`, the functionals
`p(·, vⱼ)` are linearly independent when `p.flip` is injective, for instance for a perfect pairing.

## Main results

* `Submodule.isTorsion_quotient_of_forall_dual_eq_zero`: over a domain, if `P ⧸ L` is finite and
  every functional on `P` killing `L` is zero, then `P ⧸ L` is torsion.
* `LinearIndependent.exists_forall_apply_eq_ite`: a family `x` in `M` and `a ≠ 0` with
  `fⱼ(xᵢ) = a δᵢⱼ`.
-/

public section

variable {R M P ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

namespace Submodule

/-- For a submodule `L` of a module `P` over a domain with `P ⧸ L` finite, if every functional
vanishing on `L` is zero, then `P ⧸ L` is torsion. -/
theorem isTorsion_quotient_of_forall_dual_eq_zero {L : Submodule R P} [Module.Finite R (P ⧸ L)]
    (h : ∀ φ : Module.Dual R P, (∀ x ∈ L, φ x = 0) → φ = 0) : Module.IsTorsion R (P ⧸ L) := by
  intro q
  by_contra hq
  let T := torsion R (P ⧸ L)
  have hqT : T.mkQ q ≠ 0 := by
    rwa [Ne, mkQ_apply, Quotient.mk_eq_zero, mem_torsion_iff]
  obtain ⟨ψ, hψ⟩ := TauCeti.Module.Dual.injective_eval_iff.1
    (TauCeti.Module.Dual.injective_eval_of_finite (R := R)) _ hqT
  have h0 := h (ψ ∘ₗ T.mkQ ∘ₗ L.mkQ) fun x hx => by simp [(Quotient.mk_eq_zero L).2 hx]
  obtain ⟨c, rfl⟩ := L.mkQ_surjective q
  exact hψ (by simpa using congr($h0 c))

end Submodule

/-- A finite linearly independent family `f` of functionals over a domain has a dual family up to
a common nonzero scalar `a`: `fⱼ(xᵢ) = a δᵢⱼ`. -/
theorem LinearIndependent.exists_forall_apply_eq_ite [Finite ι] [DecidableEq ι]
    {f : ι → Module.Dual R M} (hf : LinearIndependent R f) :
    ∃ a : R, a ≠ 0 ∧ ∃ x : ι → M, ∀ i j, f j (x i) = if i = j then a else 0 := by
  cases nonempty_fintype ι
  let ρ : M →ₗ[R] ι → R := LinearMap.pi f
  let e : ι → ι → R := fun i j => if i = j then 1 else 0
  have htors : Module.IsTorsion R ((ι → R) ⧸ LinearMap.range ρ) :=
    Submodule.isTorsion_quotient_of_forall_dual_eq_zero fun φ hφ => by
      have h0 : ∑ j, φ (e j) • f j = 0 := by
        ext x
        have := hφ (ρ x) (LinearMap.mem_range_self ρ x)
        rw [LinearMap.pi_apply_eq_sum_univ] at this
        simpa [ρ, mul_comm] using this
      have hc := Fintype.linearIndependent_iff.1 hf _ h0
      refine LinearMap.ext fun y => ?_
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [e, hc]
  obtain ⟨a, ha, hta⟩ := Module.IsTorsion'.exists_isTorsionBy_of_finite htors
  choose x hx using fun i => (Module.isTorsionBy_quotient_iff _ a).1 hta (e i)
  refine ⟨a, nonZeroDivisors.ne_zero ha, x, fun i j => ?_⟩
  simpa [ρ, e] using congr_fun (hx i) j
