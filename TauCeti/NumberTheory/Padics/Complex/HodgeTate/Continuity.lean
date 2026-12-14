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
`(ρ g).toMatrix e e → 1` in `Matrix ι ι R` (`PadicComplex.tendsto_toMatrix_of_isHodgeTateFrame`),
and `R` inherits a topological semiring structure from `ℂ_[p]`. For a group `Γ` with separately
continuous multiplication (`SeparatelyContinuousMul Γ`) and continuous `j`, multiplicativity
propagates continuity from `1` to all of `Γ`
(`PadicComplex.continuous_toMatrix_of_isHodgeTateFrame`), yielding joint continuity of
`(g, v) ↦ ρ g v` whenever `T` carries the `R`-module topology
(`PadicComplex.continuous_uncurry_of_isHodgeTateFrame`), and without verifying `IsModuleTopology`
or `IsInducing` separately on finite-dimensional Hausdorff topological `ℚ_[p]`-vector spaces
(`PadicComplex.continuous_uncurry_ratPadic_of_isHodgeTateFrame`).

## Main results

* `PadicComplex.tendsto_toMatrix_map_of_isHodgeTateFrame`,
  `PadicComplex.tendsto_toMatrix_of_isHodgeTateFrame`: convergence to `1` along `comap j (𝓝 1)`.
* `PadicComplex.continuous_toMatrix_of_isHodgeTateFrame`,
  `PadicComplex.continuous_uncurry_of_isHodgeTateFrame`: automatic continuity from a Hodge–Tate
  frame.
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
  have hcont : Continuous (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
      P * Matrix.diagonal (fun l ↦ twist (-k l) τ.toRingEquiv) * (τ • P⁻¹)) := by
    have hdiag : Continuous (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
        Matrix.diagonal (fun l ↦ twist (-k l) τ.toRingEquiv)) :=
      Continuous.matrix_diagonal (continuous_pi fun l ↦ by fun_prop)
    have hinv : Continuous (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦ τ • P⁻¹) :=
      continuous_smul.comp (continuous_id.prodMk continuous_const)
    exact (continuous_const.matrix_mul hdiag).matrix_mul hinv
  have hlim : Tendsto (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
      P * Matrix.diagonal (fun l ↦ twist (-k l) τ.toRingEquiv) * (τ • P⁻¹)) (𝓝 1) (𝓝 1) := by
    have h1 : P * Matrix.diagonal (fun l ↦ twist (-k l)
        (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv) *
        ((1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) • P⁻¹) = 1 := by
      rw [one_smul (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) P⁻¹]
      simp [twist_algEquiv_one, Matrix.mul_nonsing_inv _ hdet]
    simpa only [h1] using (hcont.continuousAt (x := 1)).tendsto
  refine (hlim.comp tendsto_comap).congr'
    ((toMatrix_eq_of_isHodgeTateFrame hP).mono fun g hg ↦ ?_)
  have hsmul : P⁻¹.map (MulSemiringAction.toRingHom _ ℂ_[p] (j g)) = j g • P⁻¹ := by
    ext r s
    simp [Matrix.map_apply, MulSemiringAction.toRingHom_apply]
  simpa only [Function.comp_apply, hsmul] using hg.symm

/-- When `γ : R →+* ℂ_[p]` is inducing (`Topology.IsInducing`), a column Hodge–Tate
frame forces `(ρ g).toMatrix e e` to tend to `1` in `Matrix ι ι R` along `comap j (𝓝 1)`. -/
theorem tendsto_toMatrix_of_isHodgeTateFrame [TopologicalSpace R] (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Tendsto (fun g : Γ ↦ (ρ g).toMatrix e e) (comap j (𝓝 1)) (𝓝 1) := by
  refine (hγ.matrix_map (m := ι) (n := ι)).tendsto_nhds_iff.mpr ?_
  simpa only [Function.comp_def, Matrix.map_one γ (map_zero γ) (map_one γ)] using
    tendsto_toMatrix_map_of_isHodgeTateFrame hP

end Tendsto

section Continuity

private theorem isTopologicalSemiring_of_isInducing {R S : Type*} [NonAssocSemiring R]
    [TopologicalSpace R] [NonAssocSemiring S] [TopologicalSpace S]
    [IsTopologicalSemiring S] (f : R →+* S) (hf : Topology.IsInducing f) :
    IsTopologicalSemiring R :=
  have : ContinuousAdd R := hf.continuousAdd f
  have : ContinuousMul R := hf.continuousMul f
  ⟨⟩

private theorem continuous_of_tendsto_nhds_one {G M hom : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [MulOneClass M] [TopologicalSpace M] [ContinuousMul M]
    [FunLike hom G M] [MonoidHomClass hom G M] (f : hom) (hf : Tendsto f (𝓝 1) (𝓝 1)) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun g ↦ ?_
  have hmap : Filter.map (g * ·) (𝓝 1) = 𝓝 g := by
    simpa only [Homeomorph.coe_mulLeft, mul_one] using (Homeomorph.mulLeft g).map_nhds_eq 1
  simpa only [ContinuousAt, ← hmap, tendsto_map'_iff, Function.comp_def, map_mul, mul_one] using
    hf.const_mul (f g)

variable {p : ℕ} [Fact p.Prime] {Γ R T ι : Type*} [Group Γ] [TopologicalSpace Γ]
  [SeparatelyContinuousMul Γ] [CommSemiring R] [TopologicalSpace R]
  [AddCommMonoid T] [Module R T] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- **Automatic continuity of matrix entries from a Hodge–Tate frame.** If `j` is continuous,
`γ : R →+* ℂ_[p]` is inducing, and `ρ` admits a column Hodge–Tate frame in a finite
`R`-basis `e`, then `g ↦ (ρ g).toMatrix e e` is continuous on `Γ`. -/
theorem continuous_toMatrix_of_isHodgeTateFrame (hj : Continuous j) (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Continuous (fun g : Γ ↦ (ρ g).toMatrix e e) := by
  have : IsTopologicalSemiring R := isTopologicalSemiring_of_isInducing γ hγ
  have h1 : Tendsto (fun g : Γ ↦ (ρ g).toMatrix e e) (𝓝 1) (𝓝 1) :=
    (tendsto_toMatrix_of_isHodgeTateFrame hγ hP).mono_left <| by
      simpa only [map_one] using (hj.continuousAt (x := 1)).tendsto.le_comap
  have hf : ⇑((LinearMap.toMatrixAlgEquiv e).toMonoidHom.comp ρ) =
      fun g : Γ ↦ (ρ g).toMatrix e e := by
    funext g
    ext i j
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, LinearMap.toMatrix_apply]
    exact LinearMap.toMatrixAlgEquiv_apply e (ρ g) i j
  rw [← hf] at h1 ⊢
  exact continuous_of_tendsto_nhds_one ((LinearMap.toMatrixAlgEquiv e).toMonoidHom.comp ρ) h1

/-- **Joint automatic continuity of a representation from a Hodge–Tate frame.** Under the hypotheses
of `continuous_toMatrix_of_isHodgeTateFrame`, if `T` carries the `R`-module topology
(`IsModuleTopology R T`), then `(g, v) ↦ ρ g v` is jointly continuous. -/
theorem continuous_uncurry_of_isHodgeTateFrame [TopologicalSpace T] [IsModuleTopology R T]
    (hj : Continuous j) (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Continuous (Function.uncurry fun g : Γ ↦ fun v : T ↦ ρ g v) := by
  have : IsTopologicalSemiring R := isTopologicalSemiring_of_isInducing γ hγ
  exact (TauCeti.ModuleTopology.continuous_linearMap_apply_iff_continuous_toMatrix e e ρ).mpr
    (continuous_toMatrix_of_isHodgeTateFrame hj hγ hP)

end Continuity

section PadicSpecializations

variable {p : ℕ} [Fact p.Prime] {Γ T ι : Type*} [Group Γ] [TopologicalSpace Γ]
  [SeparatelyContinuousMul Γ] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- Joint automatic continuity of a representation on a finite-dimensional Hausdorff topological
`ℚ_[p]`-vector space admitting a column Hodge–Tate frame with respect to the canonical map
`ℚ_[p] → ℂ_[p]` along a continuous homomorphism `j`. -/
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
