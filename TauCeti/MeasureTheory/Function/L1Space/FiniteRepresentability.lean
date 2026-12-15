/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.MeasureTheory.Function.SimpleFunc.L1

/-!
# Finite representability of real L¹ in ℓ¹

Every finite-dimensional subspace of real `L¹(μ)` embeds into `ℓ¹(ℕ)` with arbitrarily small
norm distortion, for an arbitrary measure `μ`. Thus estimates inherited under finite
representability can be transferred from the sequence space to the function space.

A finite family of integrable simple functions has one common finite partition. Weighting
its values by the masses of the cells preserves the L¹ norm of every linear combination.
Approximating a finite-dimensional inclusion by a simple-function-valued operator gives the
finite representability theorem via `LinearIsometry.finitelyRepresentable_of_denseRange`.
No finiteness or σ-finiteness assumption on `μ` is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Chapter 4, Remark 4.2.4.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

attribute [local instance] Lp.simpleFunc.normedSpace

namespace ContinuousLinearMap

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A simple-function-valued operator on a finite-dimensional real space has the same
pointwise norms as an operator into `ℓ¹(ℕ)`. In particular, an injective such operator can
be realized inside the sequence space without changing its distortion. -/
theorem exists_norm_eq_lp_of_simpleFunc (U : V →L[ℝ] Lp.simpleFunc ℝ 1 μ) :
    ∃ T : V →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1, ∀ x, ‖T x‖ = ‖U x‖ := by
  classical
  let b := Module.finBasis ℝ V
  let F := SimpleFunc.pi (fun i ↦ Lp.simpleFunc.toSimpleFunc (U (b i)))
  let e : F.range ↪ ℕ :=
    ⟨fun z ↦ (Fintype.equivFin F.range z).val,
      Fin.val_injective.comp (Fintype.equivFin F.range).injective⟩
  let t (z : F.range) : V →ₗ[ℝ] ℝ := ∑ i, z.val i • b.coord i
  let T : V →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    ∑ z : F.range, (lp.lsingle 1 (e z)).comp (μ.real (F ⁻¹' {z.val}) • t z)
  have heval (x : V) : T x = ∑ z : F.range,
      lp.single 1 (e z) (μ.real (F ⁻¹' {z.val}) * ∑ i, b.repr x i * z.val i) := by
    simp [T, t, Module.Basis.coord_apply, mul_comm]
  refine ⟨T.toContinuousLinearMap, fun x ↦ ?_⟩
  have hnorm := lp.norm_sum_single_of_injOn (E := fun _ : ℕ ↦ ℝ) (p := 1) (s := Finset.univ)
    (by simp) (g := e) (fun _ _ _ _ h ↦ e.injective h)
    (fun z ↦ μ.real (F ⁻¹' {z.val}) * ∑ i, b.repr x i * z.val i)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hnorm
  have hU : (U x : Lp ℝ 1 μ) = ∑ i, b.repr x i • (U (b i) : Lp ℝ 1 μ) := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp
  rw [LinearMap.coe_toContinuousLinearMap', heval, hnorm]
  simp_rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
  rw [← AddSubgroup.norm_coe, hU, Lp.simpleFunc.norm_sum_smul_eq_sum_pi]
  exact Finset.sum_coe_sort F.range
    (fun z ↦ μ.real (F ⁻¹' {z}) * ‖∑ i, b.repr x i * z i‖)

end ContinuousLinearMap

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real `L¹` over any measure is finitely representable in real `ℓ¹(ℕ)`. -/
theorem finitelyRepresentable_L1_lp (μ : Measure Ω) :
    FinitelyRepresentable ℝ (Lp ℝ 1 μ) (lp (fun _ : ℕ ↦ ℝ) 1) := by
  let I : Lp.simpleFunc ℝ 1 μ →ₗᵢ[ℝ] Lp ℝ 1 μ :=
    { (Lp.simpleFunc.coeToLp Ω ℝ ℝ (p := 1) (μ := μ)).toLinearMap with
      norm_map' := AddSubgroup.norm_coe }
  apply (I.finitelyRepresentable_of_denseRange (Lp.simpleFunc.denseRange (by simp))).trans
  apply finitelyRepresentable_iff.2
  intro S _ ε hε
  obtain ⟨T, hT⟩ := ContinuousLinearMap.exists_norm_eq_lp_of_simpleFunc
    (Ω := Ω) (μ := μ) (V := S) S.subtypeL
  refine ⟨T, fun x ↦ ?_⟩
  rw [hT, Submodule.subtypeL_apply, Submodule.norm_coe]
  constructor <;> nlinarith [norm_nonneg x]

end TauCeti
