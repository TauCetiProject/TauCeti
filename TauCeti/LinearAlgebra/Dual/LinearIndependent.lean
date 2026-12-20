/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Dimension.Localization

/-!
# Scaled dual families of a finite linearly independent family

Let `R` be a domain and `p : M × N → R` a pairing that separates the points of `N`
(`p.flip` is injective), for instance a perfect pairing. For a finite linearly independent family
`v` in `N` there need not be a family `x` in `M` with `p (xᵢ) (vⱼ) = δᵢⱼ`: the pairing
`ℤ × ℤ → ℤ`, `(a, b) ↦ ab` is perfect and `v = (2)` is linearly independent, but `2` has no dual
vector. There is one up to a common nonzero scalar: `p (xᵢ) (vⱼ) = a δᵢⱼ` for some `a ≠ 0`.

The proof: the map `ρ : M → R^ι`, `x ↦ (p x vⱼ)ⱼ` has torsion cokernel, since a functional on
`R^ι` killing its range is `c ↦ Σ cⱼ φⱼ` with `Σ φⱼ vⱼ` paired to zero by all of `M`, so it is
zero, while a non-torsion element of the cokernel is detected by a coordinate of an embedding of
`coker ρ / torsion` into a free module. So every basis vector `eⱼ` has a nonzero multiple `aⱼ eⱼ`
in the range of `ρ`, and `a = Π aⱼ` works for all of them.

## Main results

* `LinearMap.exists_forall_apply_eq_ite_of_linearIndependent`: a family `x` in `M` and `a ≠ 0`
  with `p (xᵢ) (vⱼ) = a δᵢⱼ`.
-/

public section

namespace LinearMap

variable {R M N ι : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι] [DecidableEq ι]

/-- For a pairing `p` separating the points of `N` over a domain, a finite linearly independent
family `v` in `N` has a dual family up to a common nonzero scalar `a`:
`p (xᵢ) (vⱼ) = a δᵢⱼ`. -/
theorem exists_forall_apply_eq_ite_of_linearIndependent (p : M →ₗ[R] N →ₗ[R] R)
    (hp : Function.Injective p.flip) {v : ι → N} (hv : LinearIndependent R v) :
    ∃ a : R, a ≠ 0 ∧ ∃ x : ι → M, ∀ i j, p (x i) (v j) = if i = j then a else 0 := by
  cases nonempty_fintype ι
  let ρ : M →ₗ[R] ι → R := LinearMap.pi fun j => p.flip (v j)
  let L := LinearMap.range ρ
  let e : ι → ι → R := fun i j => if i = j then 1 else 0
  -- A functional on `R^ι` killing the range of `ρ` is zero.
  have hann (φ : (ι → R) →ₗ[R] R) (hφ : ∀ x, φ (ρ x) = 0) : φ = 0 := by
    have h0 : ∑ j, φ (e j) • v j = 0 := hp <| by
      ext x
      have := hφ x
      rw [pi_apply_eq_sum_univ] at this
      simpa [ρ, map_sum, mul_comm] using this
    have hc := Fintype.linearIndependent_iff.1 hv _ h0
    refine LinearMap.ext fun y => ?_
    rw [pi_apply_eq_sum_univ]
    simp [e, hc]
  -- The cokernel of `ρ` is torsion.
  have htors : Module.IsTorsion R ((ι → R) ⧸ L) := by
    intro q
    by_contra hq
    let T := Submodule.torsion R ((ι → R) ⧸ L)
    have hqT : T.mkQ q ≠ 0 := by
      rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_injective_linearMap_pi_of_isTorsionFree R
      (((ι → R) ⧸ L) ⧸ T)
    obtain ⟨l, hl⟩ : ∃ l, f (T.mkQ q) l ≠ 0 := by
      by_contra! h
      exact hqT (hf ((funext h).trans (map_zero f).symm))
    let ψ := LinearMap.proj (R := R) (φ := fun _ : Fin r => R) l ∘ₗ f
    have hψ : ψ (T.mkQ q) ≠ 0 := hl
    have h := hann (ψ ∘ₗ T.mkQ ∘ₗ L.mkQ) fun x => by
      simp [L, (Submodule.Quotient.mk_eq_zero L).2 (LinearMap.mem_range_self ρ x)]
    obtain ⟨c, rfl⟩ := L.mkQ_surjective q
    exact hψ (by simpa using congr($h c))
  -- Each `eⱼ` has a nonzero multiple in the range of `ρ`.
  have hmul (j : ι) : ∃ a : R, a ≠ 0 ∧ ∃ y : M, ρ y = a • e j := by
    obtain ⟨a, ha⟩ := htors (x := L.mkQ (e j))
    rw [Submonoid.smul_def, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
    obtain ⟨y, hy⟩ := ha
    exact ⟨a, nonZeroDivisors.coe_ne_zero a, y, hy⟩
  choose a ha y hy using hmul
  refine ⟨∏ k, a k, Finset.prod_ne_zero_iff.2 fun k _ => ha k,
    fun i => (∏ k ∈ Finset.univ.erase i, a k) • y i, fun i j => ?_⟩
  have hij : p (y i) (v j) = a i * e i j := by simpa [ρ] using congr_fun (hy i) j
  rw [LinearMap.map_smul₂, hij, smul_eq_mul, ← mul_assoc,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp [e]

end LinearMap
