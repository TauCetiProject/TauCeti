/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.LinearAlgebra.Complex.LinearPart

/-!
# Elliptic regularity of Floer solutions in a manifold

Let `u : ℝ × ℝ → M` be a map into a manifold `M` with a two-form `ω` that solves the Floer
equation `(du - X_K)^{0,1} = 0` on an open set `U` of the domain, for a perturbation
`K = K_s ds + K_t dt` and domain-dependent almost complex structures `J(z, x)` on the tangent spaces
of `M`. This file proves that a solution of class `C¹` is as regular as the data: if, read in the
chart at every point of `M`, the structures and the Hamiltonian vector fields of `K_s` and `K_t`
are of class `C^ℓ` over `U`, then `u` is of class `C^ℓ` on `U`, and smooth when the data are
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`). In particular a `C¹`
map that is `J₀`-holomorphic for a smooth almost complex structure `J₀` is smooth
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero`).

The compactness theorems for Floer solutions produce limits that are `C¹` solutions of the Floer
equation off their bubbling points, while the analysis of individual solutions (removal of
punctures, the mean-value inequality, convergence along cylindrical ends) is stated for `C³`
solutions. This regularity theorem is the passage from the former to the latter.

The proof is local. Near a point `z₀ ∈ U`, the coordinate expression `v = extChartAt I α ∘ u` in
the chart at `α = u z₀` solves the coordinate Floer equation

`∂ₜv - X(z, v) (0, 1) = J(z, v) (∂ₛv - X(z, v) (1, 0))`

with the structure and the Hamiltonian one-form read in the chart
(`TauCeti.SmoothTwoForm.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub`). Since
`J(z, v)² = -1`, this is the inhomogeneous Cauchy–Riemann equation
`∂ₛv + J(z, v) ∂ₜv = X(z, v) (1, 0) + J(z, v) X(z, v) (0, 1)`, and interior elliptic
bootstrapping in the complex coordinate of the domain
(`TauCeti.contDiffOn_of_cauchyRiemann`) gives the regularity of `v`
(`TauCeti.Floer.contDiffOn_of_fderiv_stdComplexLineImag_sub`).

## Main results

* `TauCeti.Floer.contDiffOn_of_fderiv_stdComplexLineImag_sub`: a `C¹` solution of the coordinate
  Floer equation on an open subset of `ℝ × ℝ`, with values in a finite-dimensional vector space and
  `C^ℓ` data, is `C^ℓ`.
* `TauCeti.SymplecticForm.contDiffOn_of_isComplexLinearMap_perturbedFDeriv`: a `C¹` solution of the
  Floer equation in a symplectic vector space, with `C^ℓ` structures and `C^{ℓ + 1}` Hamiltonians,
  is `C^ℓ`.
* `TauCeti.SymplecticForm.contDiffOn_of_floerOperator_eq_zero`: the same for a zero of the Floer
  operator, for data on all of `U × V`.
* `TauCeti.SymplecticForm.contDiff_of_isComplexLinearMap_perturbedFDeriv`: the same on the whole
  plane, for data on all of `(ℝ × ℝ) × V`.
* `TauCeti.SymplecticForm.contDiff_of_isComplexLinearMap_perturbedFDeriv_cylindrical`: the same for
  the Floer equation on the cylinder, with structures `J_t` and a Hamiltonian `H_t`.
* `TauCeti.SymplecticForm.contDiffOn_of_isComplexLinearMap_perturbedFDeriv_family`: the same for a
  solution at one parameter of a family of data.
* `TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`: a `C¹` solution of
  the Floer equation in a manifold without boundary, with data that are `C^ℓ` in every chart, is
  `C^ℓ`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`: the
  same for a nondegenerate form, with the regularity of the perturbation stated for the Hamiltonians
  instead of their vector fields in charts.
* `TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero`: a `C¹`
  `J₀`-holomorphic map, for a smooth almost complex structure `J₀`, is smooth. Here a
  `J₀`-holomorphic map is a solution of the Floer equation with zero perturbation, whose perturbed
  derivative is the derivative (`TauCeti.SmoothTwoForm.perturbedMFDeriv_zero`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix B.4
  (Theorem B.4.1 and Remark B.4.3, elliptic bootstrapping) and Section 8.1 (the inhomogeneous
  Cauchy–Riemann equation).
-/

public section

open Set
open scoped Manifold

namespace TauCeti

namespace Floer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Regularity of `C¹` solutions of the coordinate Floer equation.** Let `J(z, x)` and the
one-form `X(z, x)` be of class `C^ℓ`, `ℓ ≤ ∞`, on an open set `W ⊆ (ℝ × ℝ) × E` containing the graph
of `v` over an open set `U ⊆ ℝ × ℝ`, with `J(z, v z)² = -1` on `U`. A map `v` of class `C¹` on `U`
solving `∂ₜv - X(z, v) (0, 1) = J(z, v) (∂ₛv - X(z, v) (1, 0))` on `U` is of class `C^ℓ` on `U`. -/
theorem contDiffOn_of_fderiv_stdComplexLineImag_sub {ℓ : ℕ∞} {U : Set (ℝ × ℝ)}
    {W : Set ((ℝ × ℝ) × E)} {J : (ℝ × ℝ) × E → E →L[ℝ] E} {X : (ℝ × ℝ) × E → ℝ × ℝ →L[ℝ] E}
    {v : ℝ × ℝ → E} (hU : IsOpen U) (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ J W)
    (hX : ContDiffOn ℝ ℓ X W) (hvW : ∀ z ∈ U, (z, v z) ∈ W)
    (hJsq : ∀ z ∈ U, ∀ w, J (z, v z) (J (z, v z) w) = -w) (hv : ContDiffOn ℝ 1 v U)
    (h : ∀ z ∈ U, fderiv ℝ v z stdComplexLineImag - X (z, v z) stdComplexLineImag =
      J (z, v z) (fderiv ℝ v z stdComplexLineReal - X (z, v z) stdComplexLineReal)) :
    ContDiffOn ℝ ℓ v U := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  -- Read the equation in the complex coordinate `e` of the domain.
  set g : ℂ × E → (ℝ × ℝ) × E := fun q ↦ (e q.1, q.2)
  have hg : ContDiff ℝ ℓ g := (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo g (g ⁻¹' W) W := mapsTo_preimage g W
  have hJ' : ContDiffOn ℝ ℓ (fun q : ℂ × E ↦ J (e q.1, q.2)) (g ⁻¹' W) :=
    hJ.comp hg.contDiffOn hmaps
  have hX' : ContDiffOn ℝ ℓ (fun q : ℂ × E ↦ X (e q.1, q.2)) (g ⁻¹' W) :=
    hX.comp hg.contDiffOn hmaps
  -- With `J² = -1` the equation is `∂ₛv + J ∂ₜv = X (1, 0) + J X (0, 1)`.
  have hreg := contDiffOn_of_cauchyRiemann (Ω := ⟨e ⁻¹' U, hU.preimage e.continuous⟩)
    (J := fun z y ↦ J (e z, y))
    (η := fun z y ↦ X (e z, y) stdComplexLineReal + J (e z, y) (X (e z, y) stdComplexLineImag))
    (u := v ∘ e) (hW.preimage hg.continuous) hJ'
    (hX'.clm_apply contDiffOn_const |>.add (hJ'.clm_apply (hX'.clm_apply contDiffOn_const)))
    (fun z hz ↦ hvW (e z) hz) (fun z hz ↦ hJsq (e z) hz)
    (hv.comp e.contDiff.contDiffOn fun _ hz ↦ hz) fun z hz ↦ by
      rw [Function.comp_apply, fderiv_comp_equivRealProdCLM_one, fderiv_comp_equivRealProdCLM_I,
        add_apply_eq_add_apply_iff_sub_eq_apply_sub (hJsq (e z) hz)]
      exact h (e z) hz
  exact (hreg.comp e.symm.contDiff.contDiffOn fun y hy ↦ by simpa using hy).congr
    fun y _ ↦ by simp

end Floer

/-- **Elliptic regularity of Floer solutions in a vector space.** Let the almost complex structures
`J(z, x)` be of class `C^ℓ` and the Hamiltonians `K_s(z, x)` and `K_t(z, x)` of class `C^{ℓ + 1}`,
`ℓ ≤ ∞`, on an open set `W ⊆ (ℝ × ℝ) × V` containing the graph of `u` over an open set `U`. If `u`
is of class `C¹` on `U` and solves the Floer equation `(du - X_K)^{0,1} = 0` there, for the
perturbation `K = K_s ds + K_t dt`, then `u` is of class `C^ℓ` on `U`. -/
theorem SymplecticForm.contDiffOn_of_isComplexLinearMap_perturbedFDeriv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {ℓ : ℕ∞} {U : Set (ℝ × ℝ)}
    {W : Set ((ℝ × ℝ) × V)} {u : ℝ × ℝ → V} (hU : IsOpen U) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ℓ
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hKs : ContDiffOn ℝ (ℓ + 1) (Function.uncurry Ks) W)
    (hKt : ContDiffOn ℝ (ℓ + 1) (Function.uncurry Kt) W) (huW : ∀ z ∈ U, (z, u z) ∈ W)
    (hu : ContDiffOn ℝ 1 u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ContDiffOn ℝ ℓ u U := by
  refine Floer.contDiffOn_of_fderiv_stdComplexLineImag_sub hU hW hJ
    (ω.contDiffOn_uncurry_hamiltonianOneForm hW hKs hKt) huW
    (fun z _ w ↦ AlmostComplexStructure.apply_apply _ w) hu fun z hz ↦ ?_
  have h := hfl z hz
  rw [isComplexLinearMap_stdComplexLine_iff] at h
  simpa only [ω.perturbedFDeriv_eq_sub, sub_apply, ContinuousLinearMap.coe_coe,
    Function.uncurry_apply_pair, LinearMap.coe_toContinuousLinearMap'] using h

/-- **Elliptic regularity of zeros of the Floer operator.** Let the almost complex structures
`J(z, x)` be of class `C^ℓ` and the Hamiltonians `K_s(z, x)` and `K_t(z, x)` of class `C^{ℓ + 1}`,
`ℓ ≤ ∞`, on `U × V` for an open set `U`. Then every map of class `C¹` on `U` on which the Floer
operator vanishes on `U` is of class `C^ℓ` on `U`. -/
theorem SymplecticForm.contDiffOn_of_floerOperator_eq_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {ℓ : ℕ∞} {U : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → V} (hU : IsOpen U)
    (hJ : ContDiffOn ℝ ℓ
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (U ×ˢ univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (Function.uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (Function.uncurry Kt) (U ×ˢ univ)) (hu : ContDiffOn ℝ 1 u U)
    (hfl : ∀ z ∈ U, ω.floerOperator
      (fun w x ↦ (J w x).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0) :
    ContDiffOn ℝ ℓ u U :=
  ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv hU (hU.prod isOpen_univ) hJ hKs hKt
    (fun _ hz ↦ ⟨hz, mem_univ _⟩) hu fun z hz ↦
      (ω.floerOperator_eq_zero_iff J Ks Kt u z).1 (hfl z hz)

/-- **Elliptic regularity of Floer solutions on the plane.** If the almost complex structures
`J(z, x)` are of class `C^ℓ` and the Hamiltonians `K_s(z, x)` and `K_t(z, x)` of class `C^{ℓ + 1}`,
`ℓ ≤ ∞`, then every `C¹` solution `u : ℝ × ℝ → V` of the Floer equation `(du - X_K)^{0,1} = 0`, for
`K = K_s ds + K_t dt`, is of class `C^ℓ`. -/
theorem SymplecticForm.contDiff_of_isComplexLinearMap_perturbedFDeriv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {ℓ : ℕ∞} {u : ℝ × ℝ → V}
    (hJ : ContDiff ℝ ℓ fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ (ℓ + 1) (Function.uncurry Ks))
    (hKt : ContDiff ℝ (ℓ + 1) (Function.uncurry Kt)) (hu : ContDiff ℝ 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) : ContDiff ℝ ℓ u :=
  contDiffOn_univ.1 <| ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv isOpen_univ isOpen_univ
    hJ.contDiffOn hKs.contDiffOn hKt.contDiffOn (fun _ _ ↦ mem_univ _) hu.contDiffOn
    fun z _ ↦ hfl z

/-- **Elliptic regularity of Floer cylinders.** If the almost complex structures `J_t(x)` are of
class `C^ℓ` and the Hamiltonian `H_t(x)` of class `C^{ℓ + 1}` in `(t, x)`, `ℓ ≤ ∞`, then every `C¹`
solution `u : ℝ × ℝ → V` of the Floer equation for the perturbation `H_t dt` is of class `C^ℓ`. No
periodicity in `t` is needed. -/
theorem SymplecticForm.contDiff_of_isComplexLinearMap_perturbedFDeriv_cylindrical {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ} {ℓ : ℕ∞} {u : ℝ × ℝ → V}
    (hJ : ContDiff ℝ ℓ fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ (ℓ + 1) (Function.uncurry H)) (hu : ContDiff ℝ 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) : ContDiff ℝ ℓ u :=
  ω.contDiff_of_isComplexLinearMap_perturbedFDeriv (J := fun z ↦ J z.2)
    (ContDiff.uncurry_comp_snd
      (f := fun t x ↦ (J t x).toLinearMap.toContinuousLinearMap) hJ) contDiff_const
    (contDiff_uncurry_cylindrical hH) hu hfl

/-- **Elliptic regularity at one parameter.** Let the structures `J(p, z, x)` be of class `C^ℓ` and
the Hamiltonians `K_s(p, z, x)` and `K_t(p, z, x)` of class `C^{ℓ + 1}` on `W × V`, for a set `W`
of pairs `(p, z)` of a parameter and a point of the plane, and let `U` be an open set with
`(p, z) ∈ W` for `z ∈ U`. Then a `C¹` solution on `U` of the Floer equation at `p` is of class
`C^ℓ` on `U`. -/
theorem SymplecticForm.contDiffOn_of_isComplexLinearMap_perturbedFDeriv_family {V P : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup P]
    [NormedSpace ℝ P] (ω : SymplecticForm V) {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt : P → ℝ × ℝ → V → ℝ} {W : Set (P × (ℝ × ℝ))} {ℓ : ℕ∞}
    (hJ : ContDiffOn ℝ ℓ (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (Function.uncurry (Function.uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (Function.uncurry (Function.uncurry Kt)) (W ×ˢ univ))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p : P} (hm : MapsTo (Prod.mk p) U W) {f : ℝ × ℝ → V}
    (hf : ContDiffOn ℝ 1 f U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (f z))
      (ω.perturbedFDeriv (Ks p) (Kt p) f z : ℝ × ℝ →ₗ[ℝ] V)) : ContDiffOn ℝ ℓ f U :=
  ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv (J := J p) hU (hU.prod isOpen_univ)
    (hJ.comp_prodMap_prodMk_right hm) (hKs.comp_prodMap_prodMk_right hm)
    (hKt.comp_prodMap_prodMk_right hm) (fun _ hz ↦ ⟨hz, mem_univ _⟩) hf hfl

namespace SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- **Elliptic regularity of Floer solutions in a manifold.** Let `u : ℝ × ℝ → M` be of class
`C¹` on an open set `U`, with values in a manifold without boundary, and solve the Floer equation
`(du - X_K)^{0,1} = 0` on `U` for the perturbation `K = K_s ds + K_t dt` and the structures
`J(z, u)`. If, read in the chart at every point of `M`, the structures `J` and the Hamiltonian
vector fields of `K_s` and `K_t` are of class `C^ℓ` on `U` times the chart target, then `u` is of
class `C^ℓ` on `U`; in particular it is smooth when they are smooth. -/
theorem contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv (ω : SmoothTwoForm I M)
    {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {ℓ : ℕ∞} {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M} (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ ℓ (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ℓ u U := by
  have : IsManifold I ℓ M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)
  refine contMDiffOn_of_locally_contMDiffOn fun z₀ hz₀ ↦ ?_
  -- Work in the chart at `α = u z₀`, on the open set where `u` takes values in its source.
  set α := u z₀
  set U' := U ∩ u ⁻¹' (extChartAt I α).source
  have hU' : IsOpen U' := hu.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source α)
  have hsrc : MapsTo u U' (extChartAt I α).source := fun _ hz ↦ hz.2
  refine ⟨U', hU', ⟨hz₀, mem_extChartAt_source α⟩, ?_⟩
  rw [inter_eq_right.2 inter_subset_left]
  -- The coordinate expression `v` is a `C¹` solution of the coordinate Floer equation.
  obtain ⟨hv, hCR⟩ := ω.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub hU'
    (hu.mono inter_subset_left) one_ne_zero hsrc fun z hz ↦ hfl z hz.1
  have hvW (z : ℝ × ℝ) (hz : z ∈ U') :
      (z, (extChartAt I α ∘ u) z) ∈ U ×ˢ (extChartAt I α).target :=
    ⟨hz.1, (extChartAt I α).map_source (hsrc hz)⟩
  have hvreg := contDiffOn_of_fderiv_stdComplexLineImag_sub hU'
    (hU.prod (isOpen_extChartAt_target α)) (hJ α)
    (contDiffOn_hamiltonianOneFormInChartAt (hXs α) (hXt α)) hvW
    (fun z hz ↦ almostComplexInChartAt_apply_apply (hvW z hz).2 z) hv hCR
  -- A map into the chart source is `C^ℓ` exactly when its coordinate expression is.
  refine (contMDiffOn_iff_of_subset_source' (x := z₀) (y := α) (by simp) hsrc).2 ?_
  simpa [extChartAt_model_space_eq_id] using hvreg

/-- **Elliptic regularity of Floer solutions, for `C^{ℓ + 1}` Hamiltonians.** Let `ω` be
nondegenerate, let `K_s` and `K_t` be jointly of class `C^{ℓ + 1}` at the points of `U × M`, for an
open set `U` of the plane, and let the structures `J`, read in the chart at every point of `M`, be
of class `C^ℓ` on `U` times the chart target. Then a `C¹` solution on `U` of the Floer equation
`(du - X_K)^{0,1} = 0` is of class `C^ℓ` on `U`. -/
theorem IsNondegenerate.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv {ω : SmoothTwoForm I M}
    (hω : ω.IsNondegenerate) {Ks Kt : ℝ × ℝ → M → ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {ℓ : ℕ∞} {U : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → M} (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ ℓ (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hKs : ∀ z ∈ U, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (ℓ + 1) (Function.uncurry Ks) (z, x))
    (hKt : ∀ z ∈ U, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (ℓ + 1) (Function.uncurry Kt) (z, x))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ℓ u U :=
  ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv hU hJ
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt hKs)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt hKt) hu hfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- For the zero perturbation the perturbed derivative `du - X_K` is the derivative `du`, so the
Floer equation with zero perturbation and the structure `J₀` says that `u` is `J₀`-holomorphic. -/
@[simp]
theorem perturbedMFDeriv_zero (ω : SmoothTwoForm I M) (u : ℝ × ℝ → M) (z : ℝ × ℝ) :
    ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z = mfderiv 𝓘(ℝ, ℝ × ℝ) I u z :=
  -- The zero vector fields drop out; the two sides then differ only in how the tangent spaces of
  -- the domain and of `M` at `u z` are written.
  ContinuousLinearMap.ext fun v ↦ by simp [perturbedMFDeriv_apply]; rfl

/-- **Elliptic regularity of `J₀`-holomorphic maps in a manifold.** Let `J₀` be a smooth almost
complex structure on a manifold `M` without boundary, and let `u : ℝ × ℝ → M` be of class `C¹`
and `J₀`-holomorphic on an open set `U`, that is, solve the Floer equation on `U` with zero
perturbation and the structure `J₀`. Then `u` is smooth on `U`. This is the case of
`contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv` with constant structure and vanishing
Hamiltonian vector fields. -/
theorem contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero (ω : SmoothTwoForm I M)
    (J₀ : SmoothAlmostComplexStructure I M) {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u U :=
  ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv hU
    (fun α ↦ (contDiffOn_almostComplexInChartAt_const J₀ α).mono
      (prod_mono (subset_univ _) subset_rfl))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α)
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α) hu hfl

end SmoothTwoForm

end TauCeti
