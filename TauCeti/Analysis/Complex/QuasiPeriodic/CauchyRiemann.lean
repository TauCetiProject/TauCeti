/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.QuasiPeriodic.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Periodic solutions of `∂bar + c` on a torus

Let `L ⊆ ℂ` be a lattice and `c ∈ ℂ`. In a periodic unitary frame, the Cauchy–Riemann operator of
a flat unitary line bundle on the torus `ℂ ⧸ L` is `∂bar + c` with a constant coefficient `c`. This
file shows that, when the holonomy `exp (2i Im (c conj ω))` of that line is nontrivial, the operator
`∂bar + c` has no nonzero periodic solution
(`TauCeti.eq_zero_of_conjWirtingerDeriv_add_mul_eq_zero`). When the holonomy has infinite order,
this holds on every finite covering torus `ℂ ⧸ L'`, `L' ≤ L` of finite index
(`TauCeti.eq_zero_of_conjWirtingerDeriv_add_mul_eq_zero_of_irrational`), since the holonomy of the
cover around a positive multiple of a period is again of infinite order
(`TauCeti.exists_mem_forall_im_mul_conj_ne_of_irrational`).

Multiplying by the twisted exponential `e(z) = exp (c conj z - conj c z)`, of modulus one, turns a
solution `v` of `∂bar v + c v = 0` into a holomorphic map `e v`, since `∂bar e = c e`
(`TauCeti.conjWirtingerDeriv_cexp_mul_sub_conj_mul_conj`). If `v` is `L`-periodic, then `e v` is
quasi-periodic, `(e v)(z + ω) = exp (2i Im (c conj ω)) (e v)(z)`
(`TauCeti.cexp_mul_add_sub_conj_mul_conj_add`), so it is a holomorphic section of the flat line of
holonomy `exp (2i Im (c conj ω))`, which vanishes when that line is nontrivial
(`Differentiable.eq_zero_of_add_eq_smul`).

Infinite order of the holonomy is the condition that a square-zero torus whose normal operator is
`∂bar + c` in a periodic frame is nondegenerate on all its finite unbranched covers. It holds for
instance whenever the holonomy of the flat normal connection is irrational along one period of the
lattice.

## Main results

* `TauCeti.eq_zero_of_conjWirtingerDeriv_add_mul_eq_zero`: if `Im (c conj ω₀)` is not an integer
  multiple of `π` for some `ω₀ ∈ L`, every `L`-periodic solution of `∂bar v + c v = 0` vanishes.
* `TauCeti.exists_mem_forall_im_mul_conj_ne_of_irrational`: irrational holonomy stays nontrivial
  on finite covers, on powers and after rational shifts.
* `TauCeti.eq_zero_of_conjWirtingerDeriv_add_mul_eq_zero_of_irrational`: if `Im (c conj ω₀) / π`
  is irrational for some `ω₀ ∈ L`, every periodic solution of `∂bar v + c v = 0` on a finite
  covering torus of `ℂ ⧸ L` vanishes.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (square-zero tori and their finite covers).
-/

public section

open Complex ComplexConjugate Real

namespace TauCeti

/-- **No periodic solutions of `∂bar + c` for nontrivial holonomy.** Let `L ⊆ ℂ` be a full lattice
and `c ∈ ℂ` such that `Im (c conj ω₀)` is not an integer multiple of `π` for some `ω₀ ∈ L`, so that
the flat unitary line of the operator `∂bar + c`, of holonomy `exp (2i Im (c conj ω))` around `ω`,
is nontrivial. Then every `L`-periodic, real-differentiable solution of `∂bar v + c v = 0` on `ℂ`
vanishes. -/
theorem eq_zero_of_conjWirtingerDeriv_add_mul_eq_zero {L : Submodule ℤ ℂ} [DiscreteTopology L]
    [IsZLattice ℝ L] {c ω₀ : ℂ} (hω₀L : ω₀ ∈ L) (hω₀ : ∀ n : ℤ, (c * conj ω₀).im ≠ n * π)
    {v : ℂ → ℂ} (hv : Differentiable ℝ v) (heq : ∀ z, conjWirtingerDeriv v z 1 + c * v z = 0)
    (hper : ∀ ω ∈ L, ∀ z, v (z + ω) = v z) : v = 0 := by
  -- The twisted exponential `e z = exp (a z - conj a conj z)`, `a = -conj c`, has `∂bar e = c e`.
  set a : ℂ := -conj c with ha
  set e : ℂ → ℂ := fun z ↦ cexp (a * z - conj a * conj z) with he
  have he_diff : Differentiable ℝ e :=
    (contDiff_cexp_mul_sub_conj_mul_conj (n := 1) a).differentiable one_ne_zero
  have he_cr (z : ℂ) : conjWirtingerDeriv e z 1 = c * e z := by
    rw [he, conjWirtingerDeriv_cexp_mul_sub_conj_mul_conj, ha, map_neg, conj_conj, neg_neg]
  -- So `e v` is holomorphic.
  have hhol : Differentiable ℂ fun z ↦ e z * v z := fun z ↦ by
    rw [differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero (f := fun z ↦ e z * v z)
      ((he_diff z).mul (hv z)), conjWirtingerDeriv_fun_mul (he_diff z) (hv z)]
    simp only [add_apply, smul_apply, smul_eq_mul, he_cr]
    linear_combination e z * heq z
  -- The holonomy of the flat line of `e v` along `ω` is `exp (2πi θ ω)`, nontrivial at `ω₀`.
  let θ : L →+ ℝ :=
    { toFun := fun ω ↦ (c * conj (ω : ℂ)).im / π
      map_zero' := by simp
      map_add' := fun ω ω' ↦ by simp [mul_add, add_div] }
  have hψ : Real.fourierChar.compAddMonoidHom θ ≠ 1 := fun h ↦ by
    have h₀ := DFunLike.congr_fun h ⟨ω₀, hω₀L⟩
    simp only [AddChar.compAddMonoidHom_apply, one_apply, Real.fourierChar_apply',
      Circle.exp_eq_one] at h₀
    obtain ⟨n, hn⟩ := h₀
    refine hω₀ n ?_
    have hθ : θ ⟨ω₀, hω₀L⟩ = n := by
      apply mul_left_cancel₀ (two_pi_pos.ne' : 2 * π ≠ 0)
      rw [hn]
      ring
    simpa [θ, div_eq_iff pi_ne_zero] using hθ
  have hzero := hhol.eq_zero_of_add_eq_smul hψ fun z ω ↦ by
    have hθω : (a * ω).im = π * (((0 : ℤ) : ℝ) + θ ω) := by
      simp [θ, ha, mul_div_cancel₀ _ pi_ne_zero, add_comm]
    simp only [he, cexp_mul_add_sub_conj_mul_conj_add_of_im_mul_eq a hθω, hper ω ω.property z,
      AddChar.compAddMonoidHom_apply, Real.fourierChar_apply, smul_eq_mul]
    push_cast
    ring
  funext z
  simpa [he, Complex.exp_ne_zero] using congrFun hzero z

/-- **Irrational holonomy is nontrivial on covers, powers and rational shifts.** Let
`Im (c conj ω₀) / π` be irrational for a period `ω₀` of a subgroup `L ⊆ ℂ`, let `Λ` have finite
index in `L`, let `j ≠ 0` be an integer and let `κ ∈ ℂ` have `Im (κ conj ω) / π` rational for every
`ω ∈ Λ`. Then some `ω ∈ Λ` has `Im ((j c + κ) conj ω)` not an integer multiple of `π`: the flat
line of `∂bar + j c + κ` on `ℂ ⧸ Λ` has nontrivial holonomy. -/
theorem exists_mem_forall_im_mul_conj_ne_of_irrational {L Λ : AddSubgroup ℂ} {c κ ω₀ : ℂ}
    (hω₀L : ω₀ ∈ L) (hω₀ : Irrational ((c * conj ω₀).im / π)) (hidx : Λ.relIndex L ≠ 0) {j : ℤ}
    (hj : j ≠ 0) (hκ : ∀ γ ∈ Λ, ∃ q : ℚ, (κ * conj γ).im = q * π) :
    ∃ γ ∈ Λ, ∀ n : ℤ, ((j * c + κ) * conj γ).im ≠ n * π := by
  obtain ⟨m, hm, -, hmem⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero hidx hω₀L
  obtain ⟨q, hq⟩ := hκ _ hmem.1
  refine ⟨m • ω₀, hmem.1, fun n hn ↦ ?_⟩
  -- `Im ((j c + κ) conj (m ω₀)) / π = j m Im (c conj ω₀) / π + q` would be the integer `n`.
  have hjm : j * (m : ℤ) ≠ 0 := mul_ne_zero hj (Int.natCast_ne_zero.2 hm.ne')
  refine ((hω₀.intCast_mul hjm).add_ratCast q).ne_int n ?_
  have him : ((j * c + κ) * conj (m • ω₀)).im = j * m * (c * conj ω₀).im + q * π := by
    rw [add_mul, add_im, hq]
    simp [nsmul_eq_mul, mul_im]
    ring
  rw [him] at hn
  push_cast
  field_simp
  linarith

/-- **No periodic solutions of `∂bar + c` on finite covers.** Let `L ⊆ ℂ` be a lattice and `c ∈ ℂ`
such that `Im (c conj ω₀) / π` is irrational for some `ω₀ ∈ L`, so that the flat unitary line of
the operator `∂bar + c` has holonomy of infinite order. Then for every subgroup `L' ≤ L` of finite
index, every `L'`-periodic, real-differentiable solution of `∂bar v + c v = 0` on `ℂ` vanishes. -/
theorem eq_zero_of_conjWirtingerDeriv_add_mul_eq_zero_of_irrational {L : Submodule ℤ ℂ}
    [DiscreteTopology L] [IsZLattice ℝ L] {c ω₀ : ℂ} (hω₀L : ω₀ ∈ L)
    (hω₀ : Irrational ((c * conj ω₀).im / π)) {L' : AddSubgroup ℂ} (hL' : L' ≤ L.toAddSubgroup)
    (hidx : L'.relIndex L.toAddSubgroup ≠ 0) {v : ℂ → ℂ} (hv : Differentiable ℝ v)
    (heq : ∀ z, conjWirtingerDeriv v z 1 + c * v z = 0)
    (hper : ∀ ω ∈ L', ∀ z, v (z + ω) = v z) : v = 0 := by
  have hL'' : L'.toIntSubmodule ≤ L := by
    rw [← Submodule.toAddSubgroup_toIntSubmodule L]
    exact AddSubgroup.toIntSubmodule.monotone hL'
  have : DiscreteTopology L'.toIntSubmodule := .of_subset ‹DiscreteTopology L› hL''
  have : IsZLattice ℝ L'.toIntSubmodule := IsZLattice.of_relIndex_ne_zero (L₂ := L) (by simpa)
  obtain ⟨γ, hγ, hne⟩ := exists_mem_forall_im_mul_conj_ne_of_irrational (κ := 0) hω₀L hω₀ hidx
    one_ne_zero fun _ _ ↦ ⟨0, by simp⟩
  exact eq_zero_of_conjWirtingerDeriv_add_mul_eq_zero (L := L'.toIntSubmodule) hγ
    (by simpa using hne) hv heq hper

end TauCeti
