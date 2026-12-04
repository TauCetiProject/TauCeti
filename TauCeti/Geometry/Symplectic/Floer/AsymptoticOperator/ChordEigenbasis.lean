/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.BoundaryValue.Eigenbasis
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.CompatibleMetric

/-!
# The eigenbasis of `J d/dt` at transverse Lagrangian boundary conditions

Let `J` be an almost complex structure on a finite-dimensional real inner product space `V`,
compatible with a symplectic form `ω` in the sense that `ω(v, J w) = ⟪v, w⟫`, and let `L₀`, `L₁` be
transverse Lagrangian subspaces. The operator `J d/dt` on paths `[0, 1] → V` with `e 0 ∈ L₀` and
`e 1 ∈ L₁` is the asymptotic operator of the constant Floer strip at a transverse intersection
point of two Lagrangian submanifolds, in a unitary trivialization. This file shows that
`L²((0, 1], V)` has a Hilbert basis of classical eigenfunctions of it with nonzero eigenvalues
(`TauCeti.Floer.exists_hilbertBasis_hasDerivAt_eq_neg_smul`). It is the chord counterpart of
`TauCeti.Floer.exists_hilbertBasis_asymptoticOperator_eq_smul` for loops.

The eigenbasis is the case `A = 0` of the eigenbasis of `J (d/dt - A)` at a nondegenerate chord
(`TauCeti.PathSobolev.exists_hilbertBasis_compLpL_comp_boundaryValueOperator_eq_smul`):
transversality makes `d/dt` invertible
(`TauCeti.PathSobolev.isInvertible_boundaryValueOperator_zero`), and an eigenvector `J e' = λ e`
solves `e' = -λ J e`, so it is a classical solution
(`TauCeti.PathSobolev.exists_hasDerivAt_and_valueL_ae_eq_of_derivL_eq`).

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547 (the operator `J d/dt` with Lagrangian boundary conditions and its spectrum).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33 (the operators `J d/dt` with Lagrangian boundary conditions).
-/

public section

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal

universe u

namespace TauCeti.Floer

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

/-- **Eigenfunctions of `J d/dt` at transverse Lagrangian boundary conditions.** With `J`
compatible with `ω` and `L₀`, `L₁` transverse Lagrangian subspaces, `L²((0, 1], V)` has a Hilbert
basis `b` of functions agreeing on `(0, 1]` with solutions of `e' = -λ J e` on the line, that is
`J e' = λ e`, with `λ ≠ 0`, `e 0 ∈ L₀` and `e 1 ∈ L₁`. -/
theorem exists_hilbertBasis_hasDerivAt_eq_neg_smul (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (Lp V 2 μ₁)) (e : ι → ℝ → V) (lam : ι → ℝ), ∀ i,
      lam i ≠ 0 ∧ (∀ t, HasDerivAt (e i) ((-lam i) • J (e i t)) t) ∧ e i 0 ∈ L₀ ∧ e i 1 ∈ L₁ ∧
        (b i : ℝ → V) =ᵐ[μ₁] e i := by
  set Jc : V →L[ℝ] V := LinearMap.toContinuousLinearMap J.toLinearMap
  have hJJ (v : V) : Jc (Jc v) = -v := J.apply_apply v
  have hJinv : Jc.IsInvertible := by
    simpa using J.isInvertible_smul_id_add_smul (a := 0) (b := 1) (by norm_num)
  have hiso {L : Submodule ℝ V} (hL' : ω.IsLagrangian L) : ∀ u ∈ L, ∀ v ∈ L, ⟪Jc u, v⟫ = 0 :=
    fun u hu v hv ↦ by
      rw [LinearMap.coe_toContinuousLinearMap',
        SymplecticForm.inner_apply_left_eq_of_apply_apply_eq_inner hg]
      exact SymplecticForm.mem_orthogonal_iff.1
        (SymplecticForm.isIsotropic_iff_le.1 hL'.isIsotropic hv) u hu
  have hdim : Module.finrank ℝ L₀ + Module.finrank ℝ L₁ = Module.finrank ℝ V := by
    have h₀ := hL₀.two_mul_finrank
    have h₁ := hL₁.two_mul_finrank
    omega
  have hSymm : ∀ᵐ t ∂μ₁, ∀ u v : V,
      ⟪(0 : Lp (V →L[ℝ] V) ∞ μ₁) t u, Jc v⟫ = ⟪Jc u, (0 : Lp (V →L[ℝ] V) ∞ μ₁) t v⟫ :=
    (Lp.coeFn_zero ..).mono fun t ht u v ↦ by
      rw [ht]
      simp
  obtain ⟨ι, b, x, lam, c, hc, hx⟩ :=
    PathSobolev.exists_hilbertBasis_compLpL_comp_boundaryValueOperator_eq_smul
      (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg) hJinv (hiso hL₀)
      (hiso hL₁) hSymm (PathSobolev.isInvertible_boundaryValueOperator_zero hL hdim)
  suffices key : ∀ i, ∃ e : ℝ → V, lam i ≠ 0 ∧ (∀ t, HasDerivAt e ((-lam i) • J (e t)) t) ∧
      e 0 ∈ L₀ ∧ e 1 ∈ L₁ ∧ (b i : ℝ → V) =ᵐ[μ₁] e by
    choose e he using key
    exact ⟨ι, b, e, lam, he⟩
  intro i
  obtain ⟨hxb, hcl, hxl⟩ := hx i
  -- `J x' = λ x` in `L²` gives `x' = -λ J x`, so `x` is a classical solution of `e' = -λ J e`.
  have hd : PathSobolev.derivL L₀ L₁ (x i) =
      ((-lam i) • Jc).compLpL 2 μ₁ (PathSobolev.valueL L₀ L₁ (x i)) := by
    rw [ContinuousLinearMap.comp_apply, PathSobolev.boundaryValueOperator_zero_apply, ← hxb]
      at hxl
    have hxl' := congrArg (fun y : Lp V 2 μ₁ ↦ (y : ℝ → V)) hxl
    refine Lp.ext ?_
    filter_upwards [Jc.coeFn_compLpL (p := 2) (PathSobolev.derivL L₀ L₁ (x i)),
      ((-lam i) • Jc).coeFn_compLpL (p := 2) (PathSobolev.valueL L₀ L₁ (x i)),
      Lp.coeFn_smul (lam i) (PathSobolev.valueL L₀ L₁ (x i))] with t h1 h2 h3
    have h6 := congrArg Jc (show Jc ((PathSobolev.derivL L₀ L₁ (x i) : ℝ → V) t) =
        lam i • (PathSobolev.valueL L₀ L₁ (x i) : ℝ → V) t by rw [← h1, hxl', h3, Pi.smul_apply])
    rw [hJJ, map_smul] at h6
    rw [h2, smul_apply, neg_smul, ← h6, neg_neg]
  obtain ⟨e, he, he₀, he₁, hve⟩ :=
    PathSobolev.exists_hasDerivAt_and_valueL_ae_eq_of_derivL_eq hL hdim hd
  exact ⟨e, fun h0 ↦ by rw [h0, abs_zero] at hcl; linarith, he, he₀, he₁, hxb ▸ hve⟩

end TauCeti.Floer
