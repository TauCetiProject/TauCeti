/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.L1
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Realizing simple-function operators in ℓ¹

An operator from a finite-dimensional real space into `L¹(μ; E)` whose values are simple
functions has the same pointwise norms as an operator into `ℓ¹(ℕ; E)`. One common finite
partition suffices for the images of a basis. The sequence coordinates are the values on
each cell weighted by `μ.real` of that cell. Infinite-mass cells contribute zero, since
integrability forces every member of the family to vanish there.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearMap

variable {Ω V E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An operator into `L¹(μ; E)` with simple-function values on a finite-dimensional real
space has the same pointwise norms as an operator into `ℓ¹(ℕ; E)`. In particular, an
injective such operator can be realized without changing its distortion. -/
theorem exists_lp_norm_apply_eq_of_simpleFunc (U : V →L[ℝ] Lp E 1 μ)
    (hU : ∀ x, U x ∈ Lp.simpleFunc E 1 μ) :
    ∃ T : V →L[ℝ] lp (fun _ : ℕ ↦ E) 1, ∀ x, ‖T x‖ = ‖U x‖ := by
  classical
  let b := Module.finBasis ℝ V
  let f i : Lp.simpleFunc E 1 μ := ⟨U (b i), hU (b i)⟩
  let F := SimpleFunc.pi (fun i ↦ Lp.simpleFunc.toSimpleFunc (f i))
  let e : F.range ↪ ℕ := (Fintype.equivFin F.range).toEmbedding.trans Fin.valEmbedding
  let t (z : F.range) : V →ₗ[ℝ] E := b.constr ℝ (fun i ↦ z.val i)
  let T : V →ₗ[ℝ] lp (fun _ : ℕ ↦ E) 1 :=
    ∑ z : F.range, (lp.lsingle 1 (e z)).comp (μ.real (F ⁻¹' {z.val}) • t z)
  have heval (x : V) : T x = ∑ z : F.range,
      lp.single 1 (e z) (μ.real (F ⁻¹' {z.val}) • ∑ i, b.repr x i • z.val i) := by
    simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      lp.lsingle_apply, t, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply]
  refine ⟨T.toContinuousLinearMap, fun x ↦ ?_⟩
  have hnorm := lp.norm_sum_single_of_injOn (E := fun _ : ℕ ↦ E) (p := 1) (s := Finset.univ)
    (by simp) (g := e) (fun _ _ _ _ h ↦ e.injective h)
    (fun z ↦ μ.real (F ⁻¹' {z.val}) • ∑ i, b.repr x i • z.val i)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hnorm
  have hUx : U x = ∑ i, b.repr x i • (f i : Lp E 1 μ) := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp [f]
  rw [LinearMap.coe_toContinuousLinearMap', heval, hnorm]
  simp_rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
  rw [hUx, TauCeti.norm_sum_smul_eq_sum_simpleFuncPi_range]
  exact Finset.sum_coe_sort F.range
    (fun z ↦ μ.real (F ⁻¹' {z}) * ‖∑ i, b.repr x i • z i‖)

end ContinuousLinearMap
