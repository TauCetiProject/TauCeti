/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Frame

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Automatic continuity of representations admitting a Hodge–Tate frame

Let `ρ` be a representation of a monoid `Γ` on a finite free `R`-module `T` with basis `e`,
equipped with a homomorphism `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])` and a ring homomorphism
`γ : R →+* ℂ_[p]`. If `ρ` admits a column Hodge–Tate frame `P` of weights `k` in `e`
(`PadicComplex.IsHodgeTateFrame`), then along `comap j (𝓝 1)` the matrix of `ρ g` satisfies
`((ρ g).toMatrix e e).map γ = P * diagonal (χ(j g) ^ (-k l)) * (j g • P⁻¹)`
(`PadicComplex.toMatrix_eq_of_isHodgeTateFrame`). Continuity of the Galois action on `ℂ_[p]` and of
the cyclotomic twist implies `((ρ g).toMatrix e e).map γ → 1` along `comap j (𝓝 1)`
(`PadicComplex.tendsto_toMatrix_map_of_isHodgeTateFrame`).

When `γ` is inducing (`Topology.IsInducing γ`), as for `ℚ_[p] → ℂ_[p]` and `ℤ_[p] → ℂ_[p]`,
`(ρ g).toMatrix e e → 1` in `Matrix ι ι R` (`PadicComplex.tendsto_toMatrix_of_isHodgeTateFrame`).
For a topological group `Γ` with continuous `j` and a topological semiring `R`, multiplicativity
propagates continuity from `1` to all of `Γ`
(`PadicComplex.continuous_toMatrix_of_isHodgeTateFrame`), yielding joint continuity of
`(g, v) ↦ ρ g v` whenever `T` carries the `R`-module topology
(`PadicComplex.continuous_uncurry_of_isHodgeTateFrame`), and unconditionally on finite-dimensional
Hausdorff topological `ℚ_[p]`-vector spaces
(`PadicComplex.continuous_uncurry_ratPadic_of_isHodgeTateFrame`).

## Main results

* `PadicComplex.tendsto_toMatrix_map_of_isHodgeTateFrame`,
  `PadicComplex.tendsto_toMatrix_of_isHodgeTateFrame`: convergence to `1` along `comap j (𝓝 1)`.
* `PadicComplex.continuous_toMatrix_of_isHodgeTateFrame`,
  `PadicComplex.continuous_uncurry_of_isHodgeTateFrame`,
  `PadicComplex.continuous_apply_of_isHodgeTateFrame`: automatic continuity from a Hodge–Tate frame.
* `PadicComplex.continuous_uncurry_ratPadic_of_isHodgeTateFrame`: specialization to Hausdorff
  topological `ℚ_[p]`-vector spaces.

## Provenance

Original formalization written directly in Tau Ceti's `PadicComplex.IsHodgeTateFrame` framework.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), §2.
-/

public section

open Topology Filter Module Matrix

namespace PadicComplex

section Tendsto

variable {p : ℕ} [Fact p.Prime] {Γ R T ι : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- If `ρ` admits a column Hodge–Tate frame `P` in a finite `R`-basis `e`, then
`((ρ g).toMatrix e e).map γ` tends to `1` in `Matrix ι ι ℂ_[p]` along `comap j (𝓝 1)`. -/
theorem tendsto_toMatrix_map_of_isHodgeTateFrame {e : Basis ι R T}
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Tendsto (fun g : Γ ↦ ((ρ g).toMatrix e e).map γ) (comap j (𝓝 1)) (𝓝 1) := by
  obtain ⟨hP_unit, -⟩ := (isHodgeTateFrame_iff e P k).mp hP
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hlim : Tendsto (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
      P * Matrix.diagonal (fun l ↦ twist (-k l) τ.toRingEquiv) *
        P⁻¹.map (MulSemiringAction.toRingHom _ ℂ_[p] τ)) (𝓝 1) (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    have hcont : Continuous (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
        (P * Matrix.diagonal (fun l ↦ twist (-k l) τ.toRingEquiv) *
          P⁻¹.map (MulSemiringAction.toRingHom _ ℂ_[p] τ)) a b) := by
      simp only [Matrix.mul_apply (M := P * Matrix.diagonal _), Matrix.mul_diagonal,
        Matrix.map_apply, MulSemiringAction.toRingHom_apply]
      refine continuous_finsetSum _ fun l _ ↦ ?_
      exact (continuous_const.mul (continuous_twist p (K := ℚ_[p]) (-k l))).mul
        (continuous_smul.comp (continuous_id.prodMk (continuous_const (y := P⁻¹ l b))))
    have h1 : (P * Matrix.diagonal (fun l ↦ twist (-k l)
        (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv) *
        P⁻¹.map (MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] 1)) a b =
        (1 : Matrix ι ι ℂ_[p]) a b := by
      have hdiag : Matrix.diagonal (fun l : ι ↦ twist (-k l)
          (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv) = 1 := by
        ext r s
        have hone : (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv = 1 :=
          RingEquiv.ext fun _ ↦ rfl
        simp [Matrix.diagonal_apply, Matrix.one_apply, twist_def, hone]
      have hmap : P⁻¹.map
          (MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] 1) = P⁻¹ := by
        ext r s
        simp [MulSemiringAction.toRingHom_apply, one_smul]
      rw [hdiag, hmap, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]
    simpa only [h1] using (hcont.continuousAt (x := 1)).tendsto
  exact (hlim.comp tendsto_comap).congr'
    ((toMatrix_eq_of_isHodgeTateFrame hP).mono fun _ hg ↦ hg.symm)

/-- When `γ : R →+* ℂ_[p]` is inducing (`Topology.IsInducing`), a column Hodge–Tate
frame forces `(ρ g).toMatrix e e` to tend to `1` in `Matrix ι ι R` along `comap j (𝓝 1)`. -/
theorem tendsto_toMatrix_of_isHodgeTateFrame [TopologicalSpace R] (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Tendsto (fun g : Γ ↦ (ρ g).toMatrix e e) (comap j (𝓝 1)) (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ hγ.tendsto_nhds_iff.mpr ?_
  have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    (tendsto_toMatrix_map_of_isHodgeTateFrame hP) a) b
  simpa only [Function.comp_def, Matrix.map_apply, Matrix.one_apply, apply_ite γ, map_one,
    map_zero] using h1

end Tendsto

section Continuity

variable {p : ℕ} [Fact p.Prime] {Γ R T ι : Type*} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommMonoid T] [Module R T] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- **Automatic continuity of matrix entries from a Hodge–Tate frame.** If `j` is continuous,
`γ : R →+* ℂ_[p]` is inducing, and `ρ` admits a column Hodge–Tate frame in a finite
`R`-basis `e`, then `g ↦ (ρ g).toMatrix e e` is continuous on `Γ`. -/
theorem continuous_toMatrix_of_isHodgeTateFrame (hj : Continuous j) (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Continuous (fun g : Γ ↦ (ρ g).toMatrix e e) := by
  have h1 : Tendsto (fun g : Γ ↦ (ρ g).toMatrix e e) (𝓝 1) (𝓝 1) :=
    (tendsto_toMatrix_of_isHodgeTateFrame hγ hP).mono_left <| by
      simpa only [map_one] using (hj.continuousAt (x := 1)).tendsto.le_comap
  let φ : Γ →* Matrix ι ι R :=
    { toFun g := (ρ g).toMatrix e e
      map_one' := by simp
      map_mul' g₁ g₂ := by simp [LinearMap.toMatrix_mul] }
  exact continuous_of_continuousAt_one φ (by simpa [ContinuousAt, φ] using h1)

/-- **Joint automatic continuity of a representation from a Hodge–Tate frame.** Under the hypotheses
of `continuous_toMatrix_of_isHodgeTateFrame`, if `T` carries the `R`-module topology
(`IsModuleTopology R T`), then `(g, v) ↦ ρ g v` is jointly continuous. -/
theorem continuous_uncurry_of_isHodgeTateFrame [TopologicalSpace T] [IsModuleTopology R T]
    (hj : Continuous j) (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Continuous (Function.uncurry fun g : Γ ↦ fun v : T ↦ ρ g v) :=
  (TauCeti.ModuleTopology.continuous_linearMap_apply_iff_continuous_toMatrix e e ρ).mpr
    (continuous_toMatrix_of_isHodgeTateFrame hj hγ hP)

/-- Pointwise automatic continuity of `g ↦ ρ g v` from a Hodge–Tate frame. -/
theorem continuous_apply_of_isHodgeTateFrame [TopologicalSpace T] [IsModuleTopology R T]
    (hj : Continuous j) (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ}
    (hP : IsHodgeTateFrame j ρ γ e P k) (v : T) :
    Continuous (fun g : Γ ↦ ρ g v) :=
  (continuous_uncurry_of_isHodgeTateFrame hj hγ hP).comp (continuous_id.prodMk continuous_const)

end Continuity

section PadicSpecializations

variable {p : ℕ} [Fact p.Prime] {Γ T ι : Type*} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- Joint automatic continuity of a representation on a finite-dimensional Hausdorff topological
`ℚ_[p]`-vector space admitting a Hodge–Tate frame. -/
theorem continuous_uncurry_ratPadic_of_isHodgeTateFrame [AddCommGroup T] [Module ℚ_[p] T]
    [TopologicalSpace T] [IsTopologicalAddGroup T] [ContinuousSMul ℚ_[p] T] [T2Space T]
    {ρ : Representation ℚ_[p] Γ T} (hj : Continuous j) {e : Basis ι ℚ_[p] T}
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ}
    (hP : IsHodgeTateFrame j ρ (algebraMap ℚ_[p] ℂ_[p]) e P k) :
    Continuous (Function.uncurry fun g : Γ ↦ fun v : T ↦ ρ g v) := by
  have : FiniteDimensional ℚ_[p] T := Module.Finite.of_basis e
  have : IsModuleTopology ℚ_[p] T := isModuleTopologyOfFiniteDimensional
  exact continuous_uncurry_of_isHodgeTateFrame hj
    (algebraMap_isometry (𝕜 := ℚ_[p]) ℂ_[p]).isUniformInducing.isInducing hP

end PadicSpecializations

end PadicComplex
