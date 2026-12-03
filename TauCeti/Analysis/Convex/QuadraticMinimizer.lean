/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniqueness of the minimum point of a positive definite quadratic form on a convex set

For a symmetric linear map `K : V* → V` that is positive definite, in the sense that
`ν (K ν) > 0` for `ν ≠ 0`, the quadratic form `ν ↦ ν (K ν)` has at most one minimum point on a
convex set of covectors (`TauCeti.subsingleton_isMinOn_of_posDef`). No norm or topology is
involved: at the midpoint `m` of two minimum points `a` and `b`, the parallelogram identity gives
`m (K m) = a (K a) - (a - b) (K (a - b)) / 4`.

For a torus moment map `μ` and the norm square `ν ↦ ⟨ν, K ν⟩` on `𝔤*`, this makes the closest
point to the origin of a convex hull of fixed-point values unique.
-/

public section

open Set

namespace TauCeti

/-- **A positive definite quadratic form has at most one minimum point on a convex set.** For a
symmetric linear map `K : V* → V` with `ν (K ν) > 0` for `ν ≠ 0` and a convex set `C ⊆ V*`, the
function `ν ↦ ν (K ν)` has at most one minimum point on `C`: at the midpoint `m` of two minimum
points `a` and `b`, `m (K m) = a (K a) - (a - b) (K (a - b)) / 4`. -/
theorem subsingleton_isMinOn_of_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K : Module.Dual ℝ V →ₗ[ℝ] V} (hK : ∀ ν ν' : Module.Dual ℝ V, ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Module.Dual ℝ V, ν ≠ 0 → 0 < ν (K ν)) {C : Set (Module.Dual ℝ V)}
    (hC : Convex ℝ C) : {a ∈ C | IsMinOn (fun ν ↦ ν (K ν)) C a}.Subsingleton := by
  rintro a ⟨ha, hamin⟩ b ⟨hb, hbmin⟩
  have hmid : (1 / 2 : ℝ) • (a + b) ∈ C := by
    simpa [smul_add] using
      hC ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hma := hamin hmid
  have hab := hamin hb
  have hba := hbmin ha
  simp only [mem_ofPred_eq, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    smul_eq_mul, hK b a] at hma hab hba
  by_contra hne
  have hpos := hKpos (a - b) (sub_ne_zero.2 hne)
  simp only [map_sub, LinearMap.sub_apply, hK b a] at hpos
  nlinarith

end TauCeti
