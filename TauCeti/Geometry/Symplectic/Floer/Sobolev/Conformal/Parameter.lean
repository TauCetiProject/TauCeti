/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Parameter
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ApplyToLp
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The Floer operator of a family of data: the parameter direction

Let `(J_q, K_{s,q}, K_{t,q})` be Floer data on a set `U` of the plane that depend on a parameter
`q` in a normed space `P`. The solutions of the Floer equations of the family are pairs
`(q, u)`, and the linearization of the equation at a pair `(p, u)` is the extended operator
`(ξ, μ) ↦ D_u ξ + S μ`, for the linearized operator `D_u` at the parameter `p` and the derivative
`S` of the Floer operator in the parameter. This file realizes `S`, defined pointwise as
`TauCeti.SymplecticForm.floerParameterDeriv`, as an operator `P → L²(U)` and, in the orthonormal
frame of a conformal metric `ρ (ds² + dt²)`, as an operator `P → Lᵖ(U, ρ ds dt; V)`. It also shows
that the difference of two solutions at nearby parameters solves the linearized equation up to a
small error, on compact subsets of an open set `U` with a weight.

When `U` is measurable and the parameter derivative vanishes on `U` off a compact set `L`, as for
a homotopy of data with fixed cylindrical ends, `S μ` is square integrable on `U`. The set `U` need
not be open, and `L` need not lie in `U`.

## Main definitions

* `TauCeti.SymplecticForm.floerParameterOperator`: the derivative of the Floer operator in the
  parameter, as an operator to `L²(U)`.
* `TauCeti.SymplecticForm.floerConformalParameterOperator`: the same derivative in the orthonormal
  frame of a conformal metric `ρ (ds² + dt²)`, as an operator to `Lᵖ(U, ρ ds dt; V)`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `memLp_floerParameterDeriv`: integrability on a measurable set `U` when the parameter derivative
  vanishes on `U` off a compact set.
* `memLp_inv_sqrt_smul_floerParameterDeriv`: in that case, for a compact set in `U`, integrability
  in the orthonormal frame of a conformal metric.
* `floerConformalParameterOperator_congr`: the operator to `Lᵖ(U, ρ ds dt; V)` only depends on the
  parameter derivatives at the points of `U`.
* `floerConformalParameterOperator_congr_data_of_eventuallyEq`: the operator along `u` only depends
  on the almost complex structures along the graph of `u` and the Hamiltonians near it.
* `coprod_floerParameterOperator_const`, `injective_coprod_floerParameterOperator_const` and
  `range_coprod_floerParameterOperator_const`: for a constant family of data the extended operator
  `(ξ, μ) ↦ D ξ + S μ` is `D` applied to `ξ`.
* `exists_pos_forall_mem_norm_floerLinearization_add_floerParameterDeriv_le`: the linearized
  equation for the difference of solutions at nearby parameters.
* `forall_pos_eventually_norm_floerLinearization_add_floerParameterDeriv_le`: the linearized
  equation on all of `U` for a convergent sequence of solutions, when the data depend on the
  parameter over a compact set only and the error off it is quadratic.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

noncomputable section

open MeasureTheory Set Function Filter Topology TauCeti.ConformalSobolev ContinuousLinearMap
open scoped ENNReal

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The parameter derivative of a constant family of data is in every `Lʳ`. -/
theorem memLp_floerParameterDeriv_const (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (p : P) (r : ℝ≥0∞) (μ : Measure (ℝ × ℝ)) :
    MemLp (ω.floerParameterDeriv (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u p) r μ := by
  have h : ω.floerParameterDeriv (fun _ : P ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u p =
      fun _ ↦ (0 : P →L[ℝ] V) := funext fun z ↦ ω.floerParameterDeriv_const J Ks Kt u p z
  rw [h]
  exact MemLp.zero' (ε := P →L[ℝ] V)

/-- **The parameter derivative as an operator to `L²`.** It sends `μ ∈ P` to the class in
`L²(U, V)` of the parameter derivative `z ↦ ∂_q(Floer operator)(z) μ` along `u` at the parameter
`p`. It is `0` by convention when the parameter derivative is not square integrable on `U`. The
extended operator `(ξ, μ) ↦ D_u ξ + S μ` of a family of Floer data is its coproduct with
`TauCeti.SymplecticForm.floerConformalSobolevOperator`. -/
def floerParameterOperator (ω : SymplecticForm V) (U : Set (ℝ × ℝ))
    (J : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (p : P) :
    P →L[ℝ] Lp V 2 (volume.restrict U) :=
  applyToLpL (ω.floerParameterDeriv J Ks Kt u p) 2 (volume.restrict U)

/-- The operator is `0` by convention when the parameter derivative is not square integrable. -/
theorem floerParameterOperator_of_not_memLp (ω : SymplecticForm V) {U : Set (ℝ × ℝ)}
    {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {p : P}
    (h : ¬ MemLp (ω.floerParameterDeriv J Ks Kt u p) 2 (volume.restrict U)) :
    ω.floerParameterOperator U J Ks Kt u p = 0 :=
  applyToLpL_of_not_memLp h

/-- When the parameter derivative is square integrable on `U`, the operator it defines acts
pointwise. -/
theorem coeFn_floerParameterOperator (ω : SymplecticForm V) {U : Set (ℝ × ℝ)}
    {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {p : P}
    (h : MemLp (ω.floerParameterDeriv J Ks Kt u p) 2 (volume.restrict U)) (μ : P) :
    ω.floerParameterOperator U J Ks Kt u p μ =ᵐ[volume.restrict U]
      fun z ↦ ω.floerParameterDeriv J Ks Kt u p z μ :=
  coeFn_applyToLpL h μ

/-- The parameter derivative of a constant family of data vanishes, as an operator to `L²`. -/
@[simp]
theorem floerParameterOperator_const (ω : SymplecticForm V) (U : Set (ℝ × ℝ))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (p : P) :
    ω.floerParameterOperator U (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u p = 0 := by
  have h : ω.floerParameterDeriv (fun _ : P ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u p = 0 :=
    funext fun z ↦ ω.floerParameterDeriv_const J Ks Kt u p z
  rw [floerParameterOperator, h, applyToLpL_zero]

/-- The coproduct of an operator `D` with the parameter derivative of a constant family of data is
`D` applied to the first component. -/
theorem coprod_floerParameterOperator_const (ω : SymplecticForm V) (U : Set (ℝ × ℝ))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (p : P) {X : Type*}
    [TopologicalSpace X] [AddCommGroup X] [Module ℝ X] (D : X →L[ℝ] Lp V 2 (volume.restrict U)) :
    D.coprod (ω.floerParameterOperator U (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u p) =
      D.comp (ContinuousLinearMap.fst ℝ X P) := by
  rw [floerParameterOperator_const, ContinuousLinearMap.coprod_zero_right]

/-- Over a subsingleton parameter space, the coproduct of an injective operator `D` with the
parameter derivative of a constant family of data is injective. -/
theorem injective_coprod_floerParameterOperator_const [Subsingleton P] (ω : SymplecticForm V)
    {U : Set (ℝ × ℝ)} (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (p : P)
    {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    {D : X →L[ℝ] Lp V 2 (volume.restrict U)} (hD : Injective D) :
    Injective
      (D.coprod (ω.floerParameterOperator U (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u p)) := by
  rw [coprod_floerParameterOperator_const]
  exact hD.comp Prod.fst_injective

/-- The coproduct of an operator `D` with the parameter derivative of a constant family of data has
the range of `D`. -/
theorem range_coprod_floerParameterOperator_const (ω : SymplecticForm V) (U : Set (ℝ × ℝ))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (p : P) {X : Type*}
    [TopologicalSpace X] [AddCommGroup X] [Module ℝ X] (D : X →L[ℝ] Lp V 2 (volume.restrict U)) :
    range (D.coprod (ω.floerParameterOperator U (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u p)) =
      range D := by
  rw [coprod_floerParameterOperator_const, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_fst', Prod.fst_surjective.range_comp]

/-- **The parameter derivative as an operator to `Lᵖ` of a conformal metric.** It sends `μ ∈ P` to
the class in `Lᵖ(U, ρ ds dt; V)` of `ρ^(-1/2)` times the derivative of the Floer operator along `u`
in the direction `μ` of the parameter, at the parameter `q`
(`TauCeti.SymplecticForm.floerParameterDeriv`). It is `0` by convention when this field is not in
`Lᵖ`. -/
def floerConformalParameterOperator (ω : SymplecticForm V) (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : P → ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (q : P) : P →L[ℝ] Lp V p (areaMeasure U ρ) :=
  applyToLpL (fun z ↦ (√(ρ z))⁻¹ • ω.floerParameterDeriv J Ks Kt u q z) p (areaMeasure U ρ)

/-- The parameter derivative as an operator to `Lᵖ` of a conformal metric on `U` only depends on the
derivatives of the Floer operator at the points of `U`. -/
theorem floerConformalParameterOperator_congr (ω : SymplecticForm V) {U : Set (ℝ × ℝ)}
    (hU : MeasurableSet U) (ρ : ℝ × ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {J J' : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Ks' Kt Kt' : P → ℝ × ℝ → V → ℝ} {u u' : ℝ × ℝ → V}
    {q q' : P} (h : ∀ z ∈ U,
      ω.floerParameterDeriv J Ks Kt u q z = ω.floerParameterDeriv J' Ks' Kt' u' q' z) :
    ω.floerConformalParameterOperator U ρ p J Ks Kt u q =
      ω.floerConformalParameterOperator U ρ p J' Ks' Kt' u' q' :=
  applyToLpL_congr_ae ((ae_areaMeasure_mem hU).mono fun z hz ↦ by simp only [h z hz])

/-- The operator is `0` by convention when the parameter derivative is not in `Lᵖ`. -/
theorem floerConformalParameterOperator_of_not_memLp (ω : SymplecticForm V) {U : Set (ℝ × ℝ)}
    {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : P → ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : P → ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {q : P}
    (h : ¬ MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerParameterDeriv J Ks Kt u q z) p (areaMeasure U ρ)) :
    ω.floerConformalParameterOperator U ρ p J Ks Kt u q = 0 :=
  applyToLpL_of_not_memLp h

/-- When the parameter derivative is in `Lᵖ`, the operator it defines acts pointwise. -/
theorem coeFn_floerConformalParameterOperator (ω : SymplecticForm V) {U : Set (ℝ × ℝ)}
    {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : P → ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : P → ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {q : P}
    (h : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerParameterDeriv J Ks Kt u q z) p (areaMeasure U ρ))
    (μ : P) :
    ω.floerConformalParameterOperator U ρ p J Ks Kt u q μ =ᵐ[areaMeasure U ρ]
      fun z ↦ (√(ρ z))⁻¹ • ω.floerParameterDeriv J Ks Kt u q z μ :=
  coeFn_applyToLpL h μ

/-- The parameter derivative along `u`, as an operator to `Lᵖ` of a conformal metric, only depends,
for parameters near `q`, on the almost complex structures along the graph of `u` and on the
Hamiltonians near it. -/
theorem floerConformalParameterOperator_congr_data_of_eventuallyEq (ω : SymplecticForm V)
    {U : Set (ℝ × ℝ)} (hU : MeasurableSet U) (ρ : ℝ × ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {J J' : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Ks' Kt Kt' : P → ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {q : P}
    (h : ∀ z ∈ U, ∀ᶠ q' in 𝓝 q, J' q' z (u z) = J q' z (u z) ∧
      Ks' q' z =ᶠ[𝓝 (u z)] Ks q' z ∧ Kt' q' z =ᶠ[𝓝 (u z)] Kt q' z) :
    ω.floerConformalParameterOperator U ρ p J' Ks' Kt' u q =
      ω.floerConformalParameterOperator U ρ p J Ks Kt u q :=
  ω.floerConformalParameterOperator_congr hU ρ p fun z hz ↦
    ω.floerParameterDeriv_congr_data_of_eventuallyEq u (h z hz)

/-- The parameter derivative of a constant family of data vanishes, as an operator to `Lᵖ` of a
conformal metric. -/
@[simp]
theorem floerConformalParameterOperator_const (ω : SymplecticForm V) (U : Set (ℝ × ℝ))
    (ρ : ℝ × ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (q : P) :
    ω.floerConformalParameterOperator U ρ p (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u q = 0 := by
  have h : (fun z ↦ (√(ρ z))⁻¹ •
      ω.floerParameterDeriv (fun _ : P ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u q z) = 0 :=
    funext fun z ↦ by rw [floerParameterDeriv_const, smul_zero, Pi.zero_apply]
  rw [floerConformalParameterOperator, h, applyToLpL_zero]

variable {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {p : P}

/-- The Floer operator as a function of the parameter and of the value and the partial derivatives
of the map at a point. -/
private def floerPointwise (ω : SymplecticForm V) (J : P → ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : P → ℝ × ℝ → V → ℝ) (z : ℝ × ℝ) (x : P × V × V × V) : V :=
  x.2.2.1 - ω.hamiltonianVectorField (Ks x.1 z) x.2.1 +
    J x.1 z x.2.1 (x.2.2.2 - ω.hamiltonianVectorField (Kt x.1 z) x.2.1)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The pointwise expression at the jet of a map is the Floer operator. -/
private theorem floerPointwise_jet (ω : SymplecticForm V) (q : P) (w : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerPointwise J Ks Kt z (q, w z, fderiv ℝ w z stdComplexLineReal,
      fderiv ℝ w z stdComplexLineImag) = ω.floerOperator (J q) (Ks q) (Kt q) w z :=
  (floerOperator_def ..).symm

/-- The pointwise expression is `C¹` in the domain point and in all its arguments. -/
private theorem contDiffAt_floerPointwise (ω : SymplecticForm V) {z : ℝ × ℝ} {x : P × V × V × V}
    (hJ : ContDiffAt ℝ 1 (uncurry (uncurry J)) ((x.1, z), x.2.1))
    (hKs : ContDiffAt ℝ 2 (uncurry (uncurry Ks)) ((x.1, z), x.2.1))
    (hKt : ContDiffAt ℝ 2 (uncurry (uncurry Kt)) ((x.1, z), x.2.1)) :
    ContDiffAt ℝ 1 (uncurry (ω.floerPointwise J Ks Kt)) (z, x) := by
  have hφ : ContDiffAt ℝ 1 (fun y : (ℝ × ℝ) × (P × V × V × V) ↦ ((y.2.1, y.1), y.2.2.1)) (z, x) :=
    (by fun_prop : ContDiff ℝ 1 fun y : (ℝ × ℝ) × (P × V × V × V) ↦
      ((y.2.1, y.1), y.2.2.1)).contDiffAt
  have hX {G : P → ℝ × ℝ → V → ℝ}
      (hG : ContDiffAt ℝ 2 (uncurry (uncurry G)) ((x.1, z), x.2.1)) :
      ContDiffAt ℝ 1 (fun y : (ℝ × ℝ) × (P × V × V × V) ↦
        ω.hamiltonianVectorField (G y.2.1 y.1) y.2.2.1) (z, x) := by
    exact ContDiffAt.comp (g := fun w : (P × (ℝ × ℝ)) × V ↦ ω.hamiltonianVectorField
      (uncurry G w.1) w.2) (z, x) (ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1)
        (hG.of_le (by norm_num))) hφ
  have h₁ : ContDiffAt ℝ 1 (fun y : (ℝ × ℝ) × (P × V × V × V) ↦ J y.2.1 y.1 y.2.2.1) (z, x) :=
    ContDiffAt.comp (g := uncurry (uncurry J)) (z, x) hJ hφ
  exact (contDiffAt_snd.snd.snd.fst.sub (hX hKs)).add
    (h₁.clm_apply (contDiffAt_snd.snd.snd.snd.sub (hX hKt)))

/-- The parameter derivative of the Floer operator is the partial derivative of its pointwise
expression. -/
private theorem floerParameterDeriv_eq_comp_inl (ω : SymplecticForm V) {z : ℝ × ℝ}
    (hJ : ContDiffAt ℝ 1 (uncurry (uncurry J)) ((p, z), u z))
    (hKs : ContDiffAt ℝ 2 (uncurry (uncurry Ks)) ((p, z), u z))
    (hKt : ContDiffAt ℝ 2 (uncurry (uncurry Kt)) ((p, z), u z)) :
    DifferentiableAt ℝ (ω.floerPointwise J Ks Kt z) (p, u z, fderiv ℝ u z stdComplexLineReal,
        fderiv ℝ u z stdComplexLineImag) ∧
      ω.floerParameterDeriv J Ks Kt u p z =
        (fderiv ℝ (ω.floerPointwise J Ks Kt z) (p, u z, fderiv ℝ u z stdComplexLineReal,
          fderiv ℝ u z stdComplexLineImag)).comp (ContinuousLinearMap.inl ℝ P (V × V × V)) := by
  set x : P × V × V × V := (p, u z, fderiv ℝ u z stdComplexLineReal,
    fderiv ℝ u z stdComplexLineImag)
  have hd : DifferentiableAt ℝ (ω.floerPointwise J Ks Kt z) x :=
    ((ω.contDiffAt_floerPointwise (x := x) hJ hKs hKt).differentiableAt one_ne_zero).comp x
      ((differentiableAt_const z).prodMk differentiableAt_id)
  refine ⟨hd, ?_⟩
  have h : (fun q ↦ ω.floerOperator (J q) (Ks q) (Kt q) u z) =
      ω.floerPointwise J Ks Kt z ∘ fun q ↦ (q, x.2) :=
    funext fun q ↦ (ω.floerPointwise_jet q u z).symm
  rw [floerParameterDeriv_def, h]
  exact (hd.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x.2)).fderiv

/-- The parameter derivative along a map `u` is in `Lʳ(U)` for every `r`, if on the measurable set
`U` it vanishes off a compact set `L` near which `u` is `C¹` and over which the data are `C¹` (with
`C²` Hamiltonians) in all variables. -/
theorem memLp_floerParameterDeriv (ω : SymplecticForm V) {U L : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    (hL : IsCompact L)
    (hJ : ∀ z ∈ L, ContDiffAt ℝ 1 (uncurry (uncurry J)) ((p, z), u z))
    (hKs : ∀ z ∈ L, ContDiffAt ℝ 2 (uncurry (uncurry Ks)) ((p, z), u z))
    (hKt : ∀ z ∈ L, ContDiffAt ℝ 2 (uncurry (uncurry Kt)) ((p, z), u z))
    (hu : ∀ z ∈ L, ContDiffAt ℝ 1 u z)
    (hvan : ∀ z ∈ U, z ∉ L → ω.floerParameterDeriv J Ks Kt u p z = 0) (r : ℝ≥0∞) :
    MemLp (ω.floerParameterDeriv J Ks Kt u p) r (volume.restrict U) := by
  have hc : ContinuousOn (ω.floerParameterDeriv J Ks Kt u p) L := by
    have hj (z : ℝ × ℝ) (hz : z ∈ L) : ContDiffAt ℝ 0 (fun z ↦ (p, u z,
        fderiv ℝ u z stdComplexLineReal, fderiv ℝ u z stdComplexLineImag)) z := by
      have h := hu z hz
      have h' := h.fderiv_right (m := 0) (by simp)
      exact contDiffAt_const.prodMk ((h.of_le zero_le_one).prodMk
        ((h'.clm_apply contDiffAt_const).prodMk (h'.clm_apply contDiffAt_const)))
    refine ContinuousOn.congr (fun z hz ↦ ?_)
      fun z hz ↦ (ω.floerParameterDeriv_eq_comp_inl (hJ z hz) (hKs z hz) (hKt z hz)).2
    exact ((ContDiffAt.fderiv (ω.contDiffAt_floerPointwise (hJ z hz) (hKs z hz) (hKt z hz))
      (hj z hz) (by simp)).continuousAt.clm_comp continuousAt_const).continuousWithinAt
  have h := hc.memLp_restrict_of_subset_isCompact (μ := volume) hL hL.measurableSet subset_rfl r
  rw [← memLp_indicator_iff_restrict hL.measurableSet.nullMeasurableSet] at h
  refine (h.restrict U).ae_eq ((ae_restrict_mem hU).mono fun z hz ↦ ?_)
  by_cases hzL : z ∈ L
  · exact indicator_of_mem hzL _
  · rw [indicator_of_notMem hzL, hvan z hz hzL]

/-- The parameter derivative along a map `u`, in the orthonormal frame of the metric of a weight `ρ`
on `U`, is in `Lʳ` of the area measure for every `r`, if on `U` it vanishes off a compact set
`L ⊆ U` near which `u` is `C¹` and over which the data are `C¹` (with `C²` Hamiltonians) in all
variables. -/
theorem memLp_inv_sqrt_smul_floerParameterDeriv (ω : SymplecticForm V) {U L : Set (ℝ × ℝ)}
    {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ) (hL : IsCompact L) (hLU : L ⊆ U)
    (hJ : ∀ z ∈ L, ContDiffAt ℝ 1 (uncurry (uncurry J)) ((p, z), u z))
    (hKs : ∀ z ∈ L, ContDiffAt ℝ 2 (uncurry (uncurry Ks)) ((p, z), u z))
    (hKt : ∀ z ∈ L, ContDiffAt ℝ 2 (uncurry (uncurry Kt)) ((p, z), u z))
    (hu : ∀ z ∈ L, ContDiffAt ℝ 1 u z)
    (hvan : ∀ z ∈ U, z ∉ L → ω.floerParameterDeriv J Ks Kt u p z = 0) (r : ℝ≥0∞) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerParameterDeriv J Ks Kt u p z) r (areaMeasure U ρ) := by
  have hS := MemLp.mono_ac_top (ω.memLp_floerParameterDeriv hρ.isOpen.measurableSet hL hJ hKs hKt hu
    hvan ∞) (areaMeasure_absolutelyContinuous (ρ := ρ))
  refine ((memLp_indicator_inv_sqrt hρ hL hLU r).smul (r := r) hS).ae_eq ?_
  filter_upwards [ae_areaMeasure_mem hρ.isOpen.measurableSet] with z hzU
  by_cases hzL : z ∈ L
  · rw [Pi.smul_apply', indicator_of_mem hzL]
  · rw [Pi.smul_apply', hvan z hzU hzL, smul_zero, smul_zero]

/-- **The linearization in the parameter and the map.** The derivative of the pointwise expression
at the jet of `u`, in the direction of `μ` and of the jet of `ξ`, is `D_u ξ` plus the parameter
derivative applied to `μ`. -/
private theorem fderiv_floerPointwise_jet (ω : SymplecticForm V) {z : ℝ × ℝ}
    (hJ : ContDiffAt ℝ 1 (uncurry (uncurry J)) ((p, z), u z))
    (hKs : ContDiffAt ℝ 2 (uncurry (uncurry Ks)) ((p, z), u z))
    (hKt : ContDiffAt ℝ 2 (uncurry (uncurry Kt)) ((p, z), u z)) (ξ : ℝ × ℝ → V) (μ : P) :
    fderiv ℝ (ω.floerPointwise J Ks Kt z) (p, u z, fderiv ℝ u z stdComplexLineReal,
        fderiv ℝ u z stdComplexLineImag)
      (μ, ξ z, fderiv ℝ ξ z stdComplexLineReal, fderiv ℝ ξ z stdComplexLineImag) =
    ω.floerLinearization (J p) (Ks p) (Kt p) u ξ z + ω.floerParameterDeriv J Ks Kt u p z μ := by
  set x : P × V × V × V := (p, u z, fderiv ℝ u z stdComplexLineReal,
    fderiv ℝ u z stdComplexLineImag) with hx
  obtain ⟨hd, hP⟩ := ω.floerParameterDeriv_eq_comp_inl hJ hKs hKt
  rw [← hx] at hd hP
  -- The direction of the map.
  have hslice {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (P × (ℝ × ℝ)) × V → F}
      (hf : DifferentiableAt ℝ f ((p, z), u z)) :
      DifferentiableAt ℝ (fun y ↦ f ((p, z), y)) (u z) :=
    hf.comp (u z) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hX {G : P → ℝ × ℝ → V → ℝ} (hG : ContDiffAt ℝ 2 (uncurry (uncurry G)) ((p, z), u z)) :
      DifferentiableAt ℝ (ω.hamiltonianVectorField (G p z)) (u z) :=
    hslice ((ω.contDiffAt_hamiltonianVectorField_uncurry (K := uncurry G) (n := 1)
      (hG.of_le (by norm_num))).differentiableAt one_ne_zero)
  have hy : HasFDerivAt (fun y : V × V × V ↦ y.1) (ContinuousLinearMap.fst ℝ V (V × V)) x.2 :=
    hasFDerivAt_fst
  have ha : HasFDerivAt (fun y : V × V × V ↦ y.2.1) _ x.2 :=
    ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).hasFDerivAt
  have hb : HasFDerivAt (fun y : V × V × V ↦ y.2.2) _ x.2 :=
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).hasFDerivAt
  have hXc {G : P → ℝ × ℝ → V → ℝ} (hG : ContDiffAt ℝ 2 (uncurry (uncurry G)) ((p, z), u z)) :
      HasFDerivAt (fun y : V × V × V ↦ ω.hamiltonianVectorField (G p z) y.1)
        ((fderiv ℝ (ω.hamiltonianVectorField (G p z)) (u z)).comp
          (ContinuousLinearMap.fst ℝ V (V × V))) x.2 :=
    HasFDerivAt.comp (g := ω.hamiltonianVectorField (G p z)) x.2 (hX hG).hasFDerivAt hy
  have hJc : HasFDerivAt (fun y : V × V × V ↦ J p z y.1)
      ((fderiv ℝ (J p z) (u z)).comp (ContinuousLinearMap.fst ℝ V (V × V))) x.2 :=
    HasFDerivAt.comp (g := J p z) x.2 (hslice (hJ.differentiableAt one_ne_zero)).hasFDerivAt hy
  have hV := ((ha.fun_sub (hXc hKs)).fun_add (hJc.clm_apply (hb.fun_sub (hXc hKt)))).unique
    (hd.hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x.2))
  have hV' := DFunLike.congr_fun hV
    (ξ z, fderiv ℝ ξ z stdComplexLineReal, fderiv ℝ ξ z stdComplexLineImag)
  have hsum : (μ, ξ z, fderiv ℝ ξ z stdComplexLineReal, fderiv ℝ ξ z stdComplexLineImag) =
      ((0 : P), ξ z, fderiv ℝ ξ z stdComplexLineReal, fderiv ℝ ξ z stdComplexLineImag) +
        (μ, 0) := by
    simp
  rw [hP, ContinuousLinearMap.comp_apply, inl_apply, hsum, map_add]
  congr 1
  refine Eq.trans ?_ (hV'.symm.trans ?_)
  · simp
  · simp [floerLinearization_def, hx]
    abel

/-- **The linearized equation for solutions at nearby parameters.** Let the data be `C¹` (with `C²`
Hamiltonians) jointly in the parameter, the domain point and the target point along the graph of `u`
over a compact set `L ⊆ U` at the parameter `p`, and let the `C¹` map `u` solve the Floer equation
at `p` on `L`. Then for every `ε > 0` there is `δ > 0` such that, if `w` solves the Floer equation
at a parameter `q` at the point `z ∈ L`, and `q - p`, `ξ(z)` and `dξ(z)` have norm at most `δ`, for
`ξ = w - u`, then `(ξ, q - p)` solves the linearized equation at `z` up to an error of at most
`ε (‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖ + ‖q - p‖)`. -/
theorem exists_pos_forall_mem_norm_floerLinearization_add_floerParameterDeriv_le
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ)
    {L : Set (ℝ × ℝ)} (hL : IsCompact L) (hLU : L ⊆ U)
    (hJ : ∀ z ∈ L, ContDiffAt ℝ 1 (uncurry (uncurry J)) ((p, z), u z))
    (hKs : ∀ z ∈ L, ContDiffAt ℝ 2 (uncurry (uncurry Ks)) ((p, z), u z))
    (hKt : ∀ z ∈ L, ContDiffAt ℝ 2 (uncurry (uncurry Kt)) ((p, z), u z))
    (hu : ContDiffOn ℝ 1 u U)
    (huF : ∀ z ∈ L, ω.floerOperator (J p) (Ks p) (Kt p) u z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : P, ‖q - p‖ ≤ δ → ∀ w : ℝ × ℝ → V, ∀ z ∈ L, DifferentiableAt ℝ w z →
      ω.floerOperator (J q) (Ks q) (Kt q) w z = 0 →
      ‖(w - u) z‖ ≤ δ → ‖fderiv ℝ (w - u) z‖ ≤ δ →
        ‖ω.floerLinearization (J p) (Ks p) (Kt p) u (w - u) z +
          ω.floerParameterDeriv J Ks Kt u p z (q - p)‖ ≤
            ε * (‖jet ρ (w - u) z‖ + ‖q - p‖) := by
  have hU := hρ.isOpen
  obtain ⟨a, _, ha, hab⟩ := hρ.exists_pos_forall_le_and_le hL hLU
  have hdu := (hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hLU
  obtain ⟨δ, hδ, h⟩ := hL.exists_pos_forall_norm_sub_sub_fderiv_le
    (F := ω.floerPointwise J Ks Kt) (x := fun z ↦ (p, u z, fderiv ℝ u z stdComplexLineReal,
      fderiv ℝ u z stdComplexLineImag))
    (fun z hz ↦ ω.contDiffAt_floerPointwise (hJ z hz) (hKs z hz) (hKt z hz))
    (continuousOn_const.prodMk ((hu.continuousOn.mono hLU).prodMk
      ((hdu.clm_apply continuousOn_const).prodMk (hdu.clm_apply continuousOn_const))))
    (ε := ε / (1 + (√a)⁻¹)) (by positivity)
  refine ⟨δ, hδ, fun q hq w z hz hw hwF hξ hdξ ↦ ?_⟩
  have hud : DifferentiableAt ℝ u z :=
    (hu.contDiffAt (hU.mem_nhds (hLU hz))).differentiableAt one_ne_zero
  have hfd := fderiv_sub hw hud
  have hst : ‖(stdComplexLineReal : ℝ × ℝ)‖ ≤ 1 ∧ ‖(stdComplexLineImag : ℝ × ℝ)‖ ≤ 1 := by
    simp [stdComplexLineReal_eq, stdComplexLineImag_eq, Prod.norm_def]
  set η : P × V × V × V := (q - p, (w - u) z, fderiv ℝ (w - u) z stdComplexLineReal,
    fderiv ℝ (w - u) z stdComplexLineImag) with hη
  have hηδ : ‖η‖ ≤ δ := norm_prod_le_iff.2 ⟨hq, norm_prod_le_iff.2 ⟨hξ, norm_prod_le_iff.2
    ⟨(le_of_opNorm_le _ hdξ _).trans (mul_le_of_le_one_right hδ.le hst.1),
      (le_of_opNorm_le _ hdξ _).trans (mul_le_of_le_one_right hδ.le hst.2)⟩⟩⟩
  have hjet : ‖η‖ ≤ (1 + (√a)⁻¹) * (‖jet ρ (w - u) z‖ + ‖q - p‖) := by
    have h0 := norm_fderiv_zero_one_add_norm_le_mul_norm_jet (w - u) ha (hab z hz).1
    have h1 := norm_fderiv_one_zero_le_norm_jet ρ (w - u) z
    have hs : 0 ≤ (√a)⁻¹ := by positivity
    have hj := norm_nonneg (jet ρ (w - u) z)
    have hqp := norm_nonneg (q - p)
    have h2 := norm_nonneg ((w - u) z)
    have h3 := norm_nonneg (fderiv ℝ (w - u) z (0, 1))
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩⟩ <;>
      simp only [hη, stdComplexLineReal_eq, stdComplexLineImag_eq] <;>
      nlinarith [mul_nonneg hs hj, mul_nonneg hs hqp]
  have h' := h z hz η hηδ
  have hxη : ((p, u z, fderiv ℝ u z stdComplexLineReal, fderiv ℝ u z stdComplexLineImag) :
      P × V × V × V) + η = (q, w z, fderiv ℝ w z stdComplexLineReal,
        fderiv ℝ w z stdComplexLineImag) := by
    simp [hη, hfd]
  rw [hxη, floerPointwise_jet, floerPointwise_jet, hwF, huF z hz, sub_zero, zero_sub, norm_neg, hη,
    ω.fderiv_floerPointwise_jet (hJ z hz) (hKs z hz) (hKt z hz)] at h'
  refine h'.trans ((mul_le_mul_of_nonneg_left hjet (by positivity)).trans_eq ?_)
  have : (1 + (√a)⁻¹) ≠ 0 := by positivity
  field_simp

/-- **The linearized equation of a family, globally on `U`.** Let the data be `C¹` (with `C²`
Hamiltonians) jointly in the parameter, the domain point and the target point along the graph of `u`
over a compact set `L ⊆ U` at the parameter `p`, and let the parameter derivative along `u` vanish
on `U` off `L`. Let the `C¹` map `u` solve the Floer equation at `p` on `L`, and let `w_k` solve it
on `L` at parameters `q_k → p`, with `w_k → u` uniformly on `U` and `dw_k → du` uniformly on `L`.
Suppose that off `L` the linearized operator satisfies a quadratic estimate
`‖D_u ξ_k(z)‖ ≤ A ‖ξ_k(z)‖ ‖(√ρ ξ_k, ∂s ξ_k, ∂t ξ_k)(z)‖` where `‖ξ_k(z)‖ ≤ δ`, for `ξ_k = w_k - u`.

Then for every `ε > 0` the pairs `(ξ_k, q_k - p)` eventually solve the linearized equation on `U` up
to an error of `ε` times the norm of the jet of `ξ_k`, plus `ε ‖q_k - p‖` on `L`. This is the
hypothesis on the error in
`TauCeti.SymplecticForm.eventually_eq_and_eqOn_of_injective_floerConformalSobolevOperator_coprod`.
-/
theorem forall_pos_eventually_norm_floerLinearization_add_floerParameterDeriv_le
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ)
    {L : Set (ℝ × ℝ)} (hL : IsCompact L) (hLU : L ⊆ U)
    (hJ : ∀ z ∈ L, ContDiffAt ℝ 1 (uncurry (uncurry J)) ((p, z), u z))
    (hKs : ∀ z ∈ L, ContDiffAt ℝ 2 (uncurry (uncurry Ks)) ((p, z), u z))
    (hKt : ∀ z ∈ L, ContDiffAt ℝ 2 (uncurry (uncurry Kt)) ((p, z), u z))
    (hvan : ∀ z ∈ U, z ∉ L → ω.floerParameterDeriv J Ks Kt u p z = 0)
    (hu : ContDiffOn ℝ 1 u U)
    (huF : ∀ z ∈ L, ω.floerOperator (J p) (Ks p) (Kt p) u z = 0)
    {ι : Type*} {l : Filter ι} {q : ι → P} (hq : Tendsto q l (𝓝 p)) {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, ∀ z ∈ L, DifferentiableAt ℝ (w k) z)
    (hwF : ∀ k, ∀ z ∈ L, ω.floerOperator (J (q k)) (Ks (q k)) (Kt (q k)) (w k) z = 0)
    (hwu : TendstoUniformlyOn w u l U)
    (hdwu : TendstoUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l L)
    (hquad : ∃ δ > 0, ∃ A, ∀ k, ∀ z ∈ U, z ∉ L → ‖(w k - u) z‖ ≤ δ →
      ‖ω.floerLinearization (J p) (Ks p) (Kt p) u (w k - u) z‖ ≤
        A * ‖(w k - u) z‖ * ‖jet ρ (w k - u) z‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ z ∈ U,
      ‖ω.floerLinearization (J p) (Ks p) (Kt p) u (w k - u) z +
        ω.floerParameterDeriv J Ks Kt u p z (q k - p)‖ ≤
          ε * (‖jet ρ (w k - u) z‖ + L.indicator (fun _ ↦ ‖q k - p‖) z) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    ω.exists_pos_forall_mem_norm_floerLinearization_add_floerParameterDeriv_le hρ hL hLU hJ hKs hKt
      hu huF hε
  obtain ⟨δ₂, hδ₂, A, h₂⟩ := hquad
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hwu (min δ₁ (min δ₂ (ε / (|A| + 1))))
      (by positivity), Metric.tendsto_nhds.1 hq δ₁ hδ₁,
    Metric.tendstoUniformlyOn_iff.1 hdwu δ₁ hδ₁] with k hk hqk hdk z hz
  have hξ : ‖(w k - u) z‖ ≤ min δ₁ (min δ₂ (ε / (|A| + 1))) := by
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (hk z hz).le
  by_cases hzL : z ∈ L
  · -- On `L` the difference solves the linearized equation of the family up to a small error.
    rw [indicator_of_mem hzL]
    refine h₁ (q k) (by rw [← dist_eq_norm]; exact hqk.le) (w k) z hzL (hw k z hzL) (hwF k z hzL)
      (hξ.trans (min_le_left _ _)) ?_
    rw [fderiv_sub (hw k z hzL) ((hu.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt
      one_ne_zero), ← dist_eq_norm, dist_comm]
    exact (hdk z hzL).le
  · -- Off `L` the parameter derivative vanishes, and the error is quadratic.
    rw [hvan z hz hzL, zero_apply, add_zero, indicator_of_notMem hzL, add_zero]
    obtain ⟨hξ₂, h⟩ := le_min_iff.1 (hξ.trans (min_le_right _ _))
    refine (h₂ k z hz hzL hξ₂).trans ?_
    have hA : A * ‖(w k - u) z‖ ≤ ε := by
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [le_abs_self A, norm_nonneg ((w k - u) z)]
    gcongr

end TauCeti.SymplecticForm
