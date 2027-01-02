/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.LinearAlgebra.Dual.DoubleDual

/-!
# Linear independence of functionals over a domain

Let `R` be a domain and `f` a finite linearly independent family of linear functionals on `M`.
There need not be a family `x` in `M` with `fⱼ(xᵢ) = δᵢⱼ`: on `M = ℤ` the functional `f = (2 ·)`
is linearly independent, but `2` takes no value `1`. There is one up to a common nonzero scalar:
`fⱼ(xᵢ) = a δᵢⱼ` for some `a ≠ 0`.

The proof: the map `ρ : M → R^ι`, `x ↦ (fⱼ x)ⱼ` has torsion cokernel, since a functional on `R^ι`
killing its range is `c ↦ Σ cⱼ φⱼ` with `Σ φⱼ fⱼ = 0`, so it is zero
(`Submodule.isTorsion_quotient_of_forall_dual_eq_zero`, in `TauCeti.LinearAlgebra.Dual.DoubleDual`).
This is `LinearIndependent.isTorsion_quotient_range_pi`.
A finite torsion module is annihilated by a single `a ≠ 0`, so every `a eⱼ` lies in the range of
`ρ`.

For a pairing `p : M × N → R` and a linearly independent family `v` in `N`, the functionals
`p(·, vⱼ)` are linearly independent when `p.flip` is injective, for instance for a perfect pairing.

In the other direction, two functionals in a space of rank at most one are linearly dependent, and
the values at any vector give a relation: `l(v) l' = l'(v) l`.

## Main results

* `LinearIndependent.isTorsion_quotient_range_pi`: the map `M → R^ι`, `x ↦ (fⱼ x)ⱼ` has torsion
  cokernel.
* `LinearIndependent.exists_forall_apply_eq_ite`: a family `x` in `M` and `a ≠ 0` with
  `fⱼ(xᵢ) = a δᵢⱼ`.
* `Module.Dual.apply_smul_eq_apply_smul_of_rank_le_one`: functionals `l`, `l'` in a space of rank
  at most one satisfy `l v • l' = l' v • l`.
-/

public section

variable {R M ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

/-- The values of a finite linearly independent family `f` of functionals over a domain give a map
`M → R^ι`, `x ↦ (fⱼ x)ⱼ`, with torsion cokernel. -/
theorem LinearIndependent.isTorsion_quotient_range_pi [Finite ι] {f : ι → Module.Dual R M}
    (hf : LinearIndependent R f) :
    Module.IsTorsion R ((ι → R) ⧸ LinearMap.range (LinearMap.pi f)) := by
  classical
  cases nonempty_fintype ι
  refine Submodule.isTorsion_quotient_of_forall_dual_eq_zero fun φ hφ => ?_
  have h0 : ∑ j, φ (fun k => if j = k then 1 else 0) • f j = 0 := by
    ext x
    have := hφ (LinearMap.pi f x) (LinearMap.mem_range_self _ x)
    rw [LinearMap.pi_apply_eq_sum_univ] at this
    simpa [mul_comm] using this
  have hc := Fintype.linearIndependent_iff.1 hf _ h0
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp [hc]

/-- A finite linearly independent family `f` of functionals over a domain has a dual family up to
a common nonzero scalar `a`: `fⱼ(xᵢ) = a δᵢⱼ`. -/
theorem LinearIndependent.exists_forall_apply_eq_ite [Finite ι] [DecidableEq ι]
    {f : ι → Module.Dual R M} (hf : LinearIndependent R f) :
    ∃ a : R, a ≠ 0 ∧ ∃ x : ι → M, ∀ i j, f j (x i) = if i = j then a else 0 := by
  let e : ι → ι → R := fun i j => if i = j then 1 else 0
  obtain ⟨a, ha, hta⟩ :=
    Module.IsTorsion'.exists_isTorsionBy_of_finite hf.isTorsion_quotient_range_pi
  choose x hx using fun i => (Module.isTorsionBy_quotient_iff _ a).1 hta (e i)
  refine ⟨a, nonZeroDivisors.ne_zero ha, x, fun i j => ?_⟩
  simpa [e] using congr_fun (hx i) j

/-- Two functionals `l`, `l'` in a space of rank at most one over a domain are proportional, with
their values at any vector `v` as factors. For functionals on a vector space of dimension one see
`Module.Dual.apply_smul_eq_apply_smul_of_finrank_eq_one`. -/
theorem Module.Dual.apply_smul_eq_apply_smul_of_rank_le_one {E : Submodule R (Module.Dual R M)}
    (hE : Module.rank R E ≤ 1) {l l' : Module.Dual R M} (hl : l ∈ E) (hl' : l' ∈ E) (v : M) :
    l v • l' = l' v • l := by
  have h : ¬ LinearIndependent R ![(⟨l, hl⟩ : E), ⟨l', hl'⟩] := fun h ↦ by
    simpa using h.cardinal_lift_le_rank.trans (Cardinal.lift_le_one_iff.2 hE)
  rw [LinearIndependent.pair_iff (R := R) (M := E)] at h
  push Not at h
  obtain ⟨s, t, hst, h0⟩ := h
  have hst' (x : M) : s * l x + t * l' x = 0 :=
    LinearMap.congr_fun (congrArg Subtype.val hst) x
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.smul_apply, smul_eq_mul]
  -- One of the coefficients `s`, `t` of the relation can be cancelled.
  by_cases hs : s = 0
  · refine mul_left_cancel₀ (h0 hs) ?_
    linear_combination l v * hst' x - l x * hst' v
  · refine mul_left_cancel₀ hs ?_
    linear_combination l' x * hst' v - l' v * hst' x
