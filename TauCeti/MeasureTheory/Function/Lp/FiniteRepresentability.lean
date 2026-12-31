/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.MeasureTheory.Function.SimpleFunc.Norm

/-!
# Finite representability of Bochner Lᵖ in ℓᵖ

For `1 ≤ p < ∞`, every Bochner space `Lp E p μ` is finitely representable in the
sequence space `lp (fun _ : ℕ ↦ E) p`, over the real or complex field. The measure is arbitrary
and the fibre need not be complete. In particular scalar Lᵖ estimates inherited under finite
representability follow from the corresponding scalar sequence-space estimates.

A finite family of simple functions has one common finite partition. Multiplying its values
by the `1 / p` powers of the cell masses preserves the norm of every linear combination.
Simple-function density then supplies almost isometric embeddings of every finite-dimensional
subspace of Lᵖ.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Chapter 4, Remark 4.2.4 (the L¹ case).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

attribute [local instance] Lp.simpleFunc.normedSpace

namespace ContinuousLinearMap

variable {Ω V 𝕜 E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A simple-function-valued operator on a finite-dimensional real or complex space has
exactly the same pointwise norms as an operator into the matching sequence space. -/
theorem exists_norm_eq_lp_of_simpleFunc (hp : p ≠ ∞) (U : V →L[𝕜] Lp.simpleFunc E p μ) :
    ∃ T : V →L[𝕜] lp (fun _ : ℕ ↦ E) p, ∀ x, ‖T x‖ = ‖U x‖ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let b := Module.finBasis 𝕜 V
  let F := SimpleFunc.pi (fun i ↦ Lp.simpleFunc.toSimpleFunc (U (b i)))
  let e : F.range ↪ ℕ :=
    ⟨fun z ↦ (Fintype.equivFin F.range z).val,
      Fin.val_injective.comp (Fintype.equivFin F.range).injective⟩
  let t (z : F.range) : V →ₗ[𝕜] E := ∑ i, (b.coord i).smulRight (z.val i)
  let w (z : F.range) : ℝ := μ.real (F ⁻¹' {z.val}) ^ (1 / p.toReal)
  let T : V →ₗ[𝕜] lp (fun _ : ℕ ↦ E) p :=
    ∑ z : F.range, (lp.lsingle p (e z)).comp ((w z : 𝕜) • t z)
  have heval (x : V) : T x = ∑ z : F.range,
      lp.single p (e z) ((w z : 𝕜) • ∑ i, b.repr x i • z.val i) := by
    simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      t, LinearMap.smulRight_apply, Module.Basis.coord_apply, lp.lsingle_apply]
  refine ⟨T.toContinuousLinearMap, fun x ↦ ?_⟩
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hpr.ne').mp
  have hnorm := lp.norm_sum_single_of_injOn (E := fun _ : ℕ ↦ E) (p := p) (s := Finset.univ)
    (g := e) hpr (fun _ _ _ _ h ↦ e.injective h)
    (fun z ↦ (w z : 𝕜) • ∑ i, b.repr x i • z.val i)
  have hU : (U x : Lp E p μ) = ∑ i, b.repr x i • (U (b i) : Lp E p μ) := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp
  rw [LinearMap.coe_toContinuousLinearMap', heval, hnorm]
  simp_rw [w, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.rpow_nonneg measureReal_nonneg _),
    Real.mul_rpow (Real.rpow_nonneg measureReal_nonneg _) (norm_nonneg _),
    ← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hpr.ne', Real.rpow_one]
  rw [← AddSubgroup.norm_coe, hU, Lp.simpleFunc.norm_sum_smul_rpow_eq_sum_pi hp0 hp]
  exact Finset.sum_coe_sort F.range
    (fun z ↦ μ.real (F ⁻¹' {z}) * ‖∑ i, b.repr x i • z i‖ ^ p.toReal)

end ContinuousLinearMap

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For every measure, a real or complex Bochner Lᵖ space at a finite exponent `p ≥ 1` is
finitely representable in the sequence space with the same exponent and fibre. -/
theorem finitelyRepresentable_Lp_lp (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (μ : Measure Ω) :
    FinitelyRepresentable 𝕜 (Lp E p μ) (lp (fun _ : ℕ ↦ E) p) := by
  let I : Lp.simpleFunc E p μ →ₗᵢ[𝕜] Lp E p μ :=
    { (Lp.simpleFunc.coeToLp Ω E 𝕜 (p := p) (μ := μ)).toLinearMap with
      norm_map' := AddSubgroup.norm_coe }
  apply (I.finitelyRepresentable_of_denseRange (Lp.simpleFunc.denseRange hp)).trans
  apply finitelyRepresentable_iff.2
  intro S _ ε hε
  obtain ⟨T, hT⟩ := ContinuousLinearMap.exists_norm_eq_lp_of_simpleFunc hp
    (Ω := Ω) (μ := μ) (𝕜 := 𝕜) (E := E) (V := S) S.subtypeL
  refine ⟨T, fun x ↦ ?_⟩
  rw [hT, Submodule.subtypeL_apply, Submodule.norm_coe]
  constructor <;> nlinarith [norm_nonneg x]

end TauCeti
