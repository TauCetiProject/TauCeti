/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Parameter
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ContinuousMap.Parameter
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.LinearAlgebra.Prod
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp
import TauCeti.MeasureTheory.Function.Lp.Deriv
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The conformal Floer section of a family of data

Let `(J_q, K_{s,q}, K_{t,q})` be Floer data on an open set `U` of the plane with a conformal weight
`ρ` of bounded geometry, depending on a parameter `q` in an open subset `O` of a normed space `P`,
and suppose that the data depend on `q` only over a compact subset `Z` of `U`, as for a homotopy of
data with fixed cylindrical ends. The solutions of the Floer equations of the family are pairs
`(q, u)`. For maps `u = w + ξ` at finite `W^{1,p}` distance from a reference map `w`, `2 < p < ∞`,
they are the zeros of one section

`Ψ(ξ, q) = ρ^(-1/2) F_q(w + ξ) ∈ Lᵖ(U, ρ ds dt; V)`,

for the Floer operator `F_q` of the data at `q`. For data of class `C^(n+1)`, with Hamiltonians of
class `C^(n+2)`, and `m ≤ n + 1`, this file proves that `Ψ` is `C^m` jointly in the map and the
parameter whenever the section of the data at one base parameter is `C^m` in the map. This
hypothesis holds for `m = 1` and `m = 2` under bounds on the derivatives of the base data
(`TauCeti.SymplecticForm.contDiff_floerConformalSection` and
`TauCeti.SymplecticForm.contDiff_two_floerConformalSection`). It also proves that the derivative of
`Ψ` at `(ξ, q)`, for a `C¹` map `u = w + ξ` with `ρ^(-1/2) ∂t u` bounded, is the extended operator

`(η, μ) ↦ D_{q,u} η + S μ : W^{1,p}_0(U, V) × P → Lᵖ(U, ρ ds dt; V)`,

for the linearized Floer operator `D_{q,u}` of the data at `q` and the derivative `S` of the Floer
operator in the parameter. No bound on the data that is uniform in `q` is assumed.

* **Smoothness.** With `a ∈ O` a base parameter, `Ψ(ξ, q)` is the sum of the section
  `Ψ(ξ, a)` of the fixed data at `a` and of the difference `ρ^(-1/2) (F_q - F_a)(w + ξ)`, which is
  supported in `Z`. The coefficients of the difference are superposition operators on the continuous
  functions on the compact set `Z`, evaluated at the values of `w + ξ`, and these lose no
  derivatives. So `Ψ` is as smooth as the data and `Ψ(·, a)` are.
* **The derivative.** An `Lᵖ` derivative is represented by the pointwise derivative of the
  representatives, so it is computed at every point of the plane separately.

The parameter space may have infinite dimension; it can be a Banach space of perturbations, or its
product with a space of parameters.

## Main definitions

In the namespace `TauCeti.SymplecticForm`:

* `IsCompactlyVaryingFloerFamily`: families of Floer data that vary with the parameter over a
  compact subset of the domain only.
* `floerConformalExtendedOperator`: the extended operator `(η, μ) ↦ D_{q,u} η + S μ`.
* `floerConformalFamilySection`: the section `Ψ`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `IsCompactlyVaryingFloerFamily.hasFDerivAt_floerOperator`: the Floer operator is
  differentiable in the parameter.
* `IsCompactlyVaryingFloerFamily.floerConformalFamilySection_base` and
  `IsCompactlyVaryingFloerFamily.floerConformalFamilySection_sub_base_congr`: at the base parameter
  `Ψ` is the conformal Floer section of the base data plus the defect of `w`, and the difference
  `Ψ(ξ, q) - Ψ(ξ, a)` only depends on `w` over the compact set.
* `IsCompactlyVaryingFloerFamily.contDiffAt_floerConformalFamilySection`: `Ψ` is `C^m` at `(ξ, q)`,
  `m ≤ n + 1`, if the section `Ψ(·, a)` of the base data is `C^m` at `ξ`.
* `IsCompactlyVaryingFloerFamily.fderiv_floerConformalFamilySection`: the derivative of `Ψ` at a
  map `u` is the extended operator, if the section of the base data is `C¹` there.
* `IsCompactlyVaryingFloerFamily.floerConformalFamilySection_eq_zero`: solutions are zeros of `Ψ`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces, and
  Section 3.2, on the universal moduli space.
-/

public section

noncomputable section

open MeasureTheory Set Function Filter Topology TauCeti.ConformalSobolev
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {Z : Set (ℝ × ℝ)} {O : Set P}
  {a q : P} {n : ℕ}
  {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ} {u w : ℝ × ℝ → V} {p : ℝ≥0∞}

/-! ### Families of data that vary over a compact set -/

variable (ω U ρ Z O a n J Ks Kt) in
/-- **Families of Floer data with compactly supported variation.** The data `(J_q, K_{s,q},
K_{t,q})`, with `q` in the open set `O` of parameters, are of class `C^(n+1)` for `J` and `C^(n+2)`
for the Hamiltonians, jointly in the parameter, the point of `U` and the point of `V`. Over the
points of `U` off the compact set `Z ⊆ U` they agree with the data at the base parameter `a ∈ O`.
The structure `J_a` is bounded, and `J_a` and the zeroth-order term `ρ^(-1/2) G_a` of the Floer
operator in the orthonormal frame are Lipschitz in the point of `V`, uniformly over the plane.
Nothing is assumed on the size of the data at the other parameters. -/
structure IsCompactlyVaryingFloerFamily : Prop where
  /-- The set of parameters is open. -/
  isOpen : IsOpen O
  /-- The base parameter is one of the parameters. -/
  base_mem : a ∈ O
  /-- The set over which the data vary is compact. -/
  isCompact : IsCompact Z
  /-- The set over which the data vary lies in the domain. -/
  subset : Z ⊆ U
  /-- The structures are jointly `C^(n+1)`. -/
  contDiffOn_structure : ContDiffOn ℝ (n + 1) (uncurry (uncurry J)) ((O ×ˢ U) ×ˢ univ)
  /-- The `ds` components of the perturbations are jointly `C^(n+2)`. -/
  contDiffOn_ds : ContDiffOn ℝ (n + 2) (uncurry (uncurry Ks)) ((O ×ˢ U) ×ˢ univ)
  /-- The `dt` components of the perturbations are jointly `C^(n+2)`. -/
  contDiffOn_dt : ContDiffOn ℝ (n + 2) (uncurry (uncurry Kt)) ((O ×ˢ U) ×ˢ univ)
  /-- Off `Z` the data are those at the base parameter. -/
  eq_base : ∀ q ∈ O, ∀ z ∈ U, z ∉ Z → J q z = J a z ∧ Ks q z = Ks a z ∧ Kt q z = Kt a z
  /-- The structure at the base parameter is bounded. -/
  exists_norm_le : ∃ M : ℝ, ∀ z y, ‖J a z y‖ ≤ M
  /-- The structure at the base parameter is Lipschitz in the target point. -/
  exists_lipschitzWith_structure : ∃ K : ℝ≥0, ∀ z, LipschitzWith K (J a z)
  /-- The zeroth-order term at the base parameter is Lipschitz in the target point. -/
  exists_lipschitzWith_zerothOrder : ∃ L : ℝ≥0, ∀ z,
    LipschitzWith L (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a) z)

namespace IsCompactlyVaryingFloerFamily

variable (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt)
include h

/-- The points over a parameter in `O` and a point of `U` form a neighbourhood. -/
private theorem prod_mem_nhds (hU : IsOpen U) (hq : q ∈ O) {z : ℝ × ℝ} (hz : z ∈ U) (y : V) :
    (O ×ˢ U) ×ˢ (univ : Set V) ∈ 𝓝 ((q, z), y) :=
  ((h.isOpen.prod hU).prod isOpen_univ).mem_nhds ⟨⟨hq, hz⟩, mem_univ _⟩

/-- The zeroth-order terms of the Floer operators of the family are jointly `C^(n+1)`. -/
theorem contDiffOn_floerZerothOrder (hU : IsOpen U) :
    ContDiffOn ℝ (n + 1) (uncurry (uncurry fun q ↦ ω.floerZerothOrder (J q) (Ks q) (Kt q)))
      ((O ×ˢ U) ×ˢ univ) := by
  have hW : IsOpen ((O ×ˢ U) ×ˢ (univ : Set V)) := (h.isOpen.prod hU).prod isOpen_univ
  have hX {G : P → ℝ × ℝ → V → ℝ}
      (hG : ContDiffOn ℝ (n + 2) (uncurry (uncurry G)) ((O ×ˢ U) ×ˢ univ)) :
      ContDiffOn ℝ (n + 1)
        (fun r : (P × (ℝ × ℝ)) × V ↦ ω.hamiltonianVectorField (G r.1.1 r.1.2) r.2)
        ((O ×ˢ U) ×ˢ univ) :=
    ω.contDiffOn_hamiltonianVectorField_uncurry (K := uncurry G) hW
      (by rwa [add_assoc, one_add_one_eq_two])
  exact ((hX h.contDiffOn_ds).neg.sub (h.contDiffOn_structure.clm_apply (hX h.contDiffOn_dt))).congr
    fun r _ ↦ ω.floerZerothOrder_def ..

/-- A family is a family of any smaller order of smoothness. -/
theorem of_le {m : ℕ} (hmn : m ≤ n) : IsCompactlyVaryingFloerFamily ω U ρ Z O a m J Ks Kt :=
  { h with
    contDiffOn_structure := h.contDiffOn_structure.of_le
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
    contDiffOn_ds := h.contDiffOn_ds.of_le (by exact_mod_cast Nat.add_le_add_right hmn 2)
    contDiffOn_dt := h.contDiffOn_dt.of_le (by exact_mod_cast Nat.add_le_add_right hmn 2) }

/-- **The data at one parameter.** At every parameter `q ∈ O` the structure `J_q` is of class
`C^(n+1)` and the Hamiltonians `K_{s,q}`, `K_{t,q}` are of class `C^(n+2)` on `U × V`. -/
theorem contDiffOn_apply (hq : q ∈ O) :
    ContDiffOn ℝ (n + 1) (uncurry (J q)) (U ×ˢ univ) ∧
      ContDiffOn ℝ (n + 2) (uncurry (Ks q)) (U ×ˢ univ) ∧
        ContDiffOn ℝ (n + 2) (uncurry (Kt q)) (U ×ˢ univ) :=
  ⟨h.contDiffOn_structure.comp_prodMap_prodMk_right fun _ hz ↦ ⟨hq, hz⟩,
    h.contDiffOn_ds.comp_prodMap_prodMk_right fun _ hz ↦ ⟨hq, hz⟩,
    h.contDiffOn_dt.comp_prodMap_prodMk_right fun _ hz ↦ ⟨hq, hz⟩⟩

/-- The structure and the zeroth-order term, as functions of the parameter and the target point over
one point of `U`, are differentiable. -/
private theorem differentiableAt_data (hU : IsOpen U) (hq : q ∈ O) {z : ℝ × ℝ} (hz : z ∈ U)
    (y : V) :
    DifferentiableAt ℝ (fun r : P × V ↦ J r.1 z r.2) (q, y) ∧
      DifferentiableAt ℝ (fun r : P × V ↦ ω.floerZerothOrder (J r.1) (Ks r.1) (Kt r.1) z r.2)
        (q, y) := by
  have hφ : DifferentiableAt ℝ (fun r : P × V ↦ ((r.1, z), r.2)) (q, y) := by fun_prop
  have hn : ((n : WithTop ℕ∞) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  exact ⟨DifferentiableAt.comp (g := uncurry (uncurry J)) (q, y)
      ((h.contDiffOn_structure.contDiffAt (h.prod_mem_nhds hU hq hz y)).differentiableAt hn) hφ,
    DifferentiableAt.comp
      (g := uncurry (uncurry fun q ↦ ω.floerZerothOrder (J q) (Ks q) (Kt q))) (q, y)
      (((h.contDiffOn_floerZerothOrder hU).contDiffAt
        (h.prod_mem_nhds hU hq hz y)).differentiableAt hn) hφ⟩

/-- The Hamiltonian vector field of `K_t` at a parameter is differentiable over `U`. -/
private theorem differentiableAt_hamiltonianVectorField (hU : IsOpen U) (hq : q ∈ O) {z : ℝ × ℝ}
    (hz : z ∈ U) (y : V) : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt q z)) y := by
  obtain ⟨-, -, ht⟩ := (h.of_le n.zero_le).contDiffOn_apply hq
  rw [Nat.cast_zero, zero_add] at ht
  exact DifferentiableAt.comp (g := fun r : (ℝ × ℝ) × V ↦ ω.hamiltonianVectorField (Kt q r.1) r.2) y
    ((ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1)
      ((ht.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ y⟩)).of_le
        (by norm_num))).differentiableAt one_ne_zero)
    ((differentiableAt_const z).prodMk differentiableAt_id)

/-- **The Floer operators of a family are differentiable in the parameter.** At every point of `U`
the Floer operator along a fixed map `u` has the derivative
`TauCeti.SymplecticForm.floerParameterDeriv` in the parameter. -/
theorem hasFDerivAt_floerOperator (hU : IsOpen U) (hq : q ∈ O) {z : ℝ × ℝ} (hz : z ∈ U) :
    HasFDerivAt (fun q ↦ ω.floerOperator (J q) (Ks q) (Kt q) u z)
      (ω.floerParameterDeriv J Ks Kt u q z) q := by
  have hn := h.prod_mem_nhds hU hq hz (u z)
  have hφ : ContDiffAt ℝ 2 (fun r : P × V ↦ ((r.1, z), r.2)) (q, u z) := by fun_prop
  have h2 : (2 : WithTop ℕ∞) ≤ n + 2 := by exact_mod_cast Nat.le_add_left 2 n
  exact ω.hasFDerivAt_floerOperator_parameter
    (DifferentiableAt.comp (g := fun r : P × V ↦ J r.1 z r.2) (f := fun q ↦ (q, u z)) q
      (h.differentiableAt_data hU hq hz (u z)).1 (by fun_prop))
    (ContDiffAt.comp (g := uncurry (uncurry Ks)) (q, u z)
      ((h.contDiffOn_ds.contDiffAt hn).of_le h2) hφ)
    (ContDiffAt.comp (g := uncurry (uncurry Kt)) (q, u z)
      ((h.contDiffOn_dt.contDiffAt hn).of_le h2) hφ)

/-! ### The coefficients along a map -/

/-- The coefficient field of the linearized operator on conformal jets, in terms of the derivatives
of the data in the target point. -/
private theorem floerConformalJetCoeff_eq (hU : IsOpen U) (hq : q ∈ O) {z : ℝ × ℝ} (hz : z ∈ U) :
    ω.floerConformalJetCoeff ρ (J q) (Ks q) (Kt q) u z =
      firstOrderJetCoeff (J q z (u z))
        ((fderiv ℝ (J q z) (u z)).flip ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)) +
          fderiv ℝ (ω.floerConformalZerothOrder ρ (J q) (Ks q) (Kt q) z) (u z)) := by
  obtain ⟨hJ, hG⟩ := h.differentiableAt_data hU hq hz (u z)
  have hφ : DifferentiableAt ℝ (fun y : V ↦ (q, y)) (u z) := by fun_prop
  have hG' : DifferentiableAt ℝ (ω.floerZerothOrder (J q) (Ks q) (Kt q) z) (u z) := hG.comp _ hφ
  have hJ' : DifferentiableAt ℝ (J q z) (u z) := hJ.comp _ hφ
  have ht := h.differentiableAt_hamiltonianVectorField hU hq hz (u z)
  exact ω.floerConformalJetCoeff_eq_firstOrderJetCoeff hJ'.hasFDerivAt
    (ω.hasFDerivAt_floerConformalZerothOrder ρ hG'.hasFDerivAt).differentiableAt.hasFDerivAt ht

/-- **The coefficient fields of the family are essentially bounded.** Along a `C¹` map `u` with
`ρ^(-1/2) ∂t u` bounded on `U`, the coefficient field of the linearized Floer operator of the data
at every parameter is in `L^∞`: over the compact set `Z` it is continuous, and off `Z` it is that of
the base data. -/
theorem memLp_top_floerConformalJetCoeff (hρ : IsWeight U ρ) (hq : q ∈ O)
    (hu : ContDiffOn ℝ 1 u U) {B : ℝ} (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B) :
    MemLp (ω.floerConformalJetCoeff ρ (J q) (Ks q) (Kt q) u) ∞ (areaMeasure U ρ) := by
  obtain ⟨hJ, hs, ht⟩ := (h.of_le n.zero_le).contDiffOn_apply hq
  rw [Nat.cast_zero, zero_add] at hJ hs ht
  have hn {z : ℝ × ℝ} (hz : z ∈ U) : U ×ˢ (univ : Set V) ∈ 𝓝 (z, u z) :=
    (hρ.isOpen.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
  have hc := ω.continuousOn_floerConformalJetCoeff hρ (fun z hz ↦ hJ.contDiffAt (hn hz))
    (fun z hz ↦ hs.contDiffAt (hn hz)) (fun z hz ↦ ht.contDiffAt (hn hz)) hu
  obtain ⟨A, hA⟩ := h.isCompact.exists_bound_of_continuousOn (hc.mono h.subset)
  obtain ⟨M, hM⟩ := h.exists_norm_le
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith_structure
  obtain ⟨L, hL⟩ := h.exists_lipschitzWith_zerothOrder
  refine memLp_top_of_bound ((hc.aestronglyMeasurable hρ.isOpen.measurableSet).mono_ac
    areaMeasure_absolutelyContinuous) (max A (1 + M + (K * B + L))) ?_
  filter_upwards [ae_areaMeasure_mem hρ.isOpen.measurableSet] with z hz
  by_cases hzZ : z ∈ Z
  · exact (hA z hzZ).trans (le_max_left _ _)
  · obtain ⟨h₁, h₂, h₃⟩ := h.eq_base q hq z hz hzZ
    rw [ω.floerConformalJetCoeff_congr_data ρ u h₁ h₂ h₃,
      h.floerConformalJetCoeff_eq hρ.isOpen h.base_mem hz]
    exact (norm_firstOrderJetCoeff_flip_add_le (hM z _) (norm_fderiv_le_of_lipschitz ℝ (hK z))
      (norm_fderiv_le_of_lipschitz ℝ (hL z)) (huB z hz)).trans (le_max_right _ _)

/-- **The Floer operators of a family do not depend on the parameter off the compact set** over
which the data vary: there the parameter derivative vanishes. -/
theorem floerParameterDeriv_eq_zero (hq : q ∈ O) {z : ℝ × ℝ} (hz : z ∈ U) (hzZ : z ∉ Z) :
    ω.floerParameterDeriv J Ks Kt u q z = 0 :=
  ω.floerParameterDeriv_eq_zero u (mem_of_superset (h.isOpen.mem_nhds hq) fun q' hq' ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := h.eq_base q' hq' z hz hzZ
    obtain ⟨h₁', h₂', h₃'⟩ := h.eq_base q hq z hz hzZ
    exact ⟨h₁.trans h₁'.symm, h₂.trans h₂'.symm, h₃.trans h₃'.symm⟩)

/-- The parameter derivative of the Floer operator of the family along a `C¹` map, in the
orthonormal frame, lies in every `Lʳ` of the area measure. -/
theorem memLp_inv_sqrt_smul_floerParameterDeriv (hρ : IsWeight U ρ) (hq : q ∈ O)
    (hu : ContDiffOn ℝ 1 u U) (r : ℝ≥0∞) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerParameterDeriv J Ks Kt u q z) r (areaMeasure U ρ) := by
  have hd (z : ℝ × ℝ) (hz : z ∈ Z) := h.prod_mem_nhds hρ.isOpen hq (h.subset hz) (u z)
  have h₀ := h.of_le n.zero_le
  exact ω.memLp_inv_sqrt_smul_floerParameterDeriv hρ h.isCompact h.subset
    (fun z hz ↦ by simpa using h₀.contDiffOn_structure.contDiffAt (hd z hz))
    (fun z hz ↦ by simpa using h₀.contDiffOn_ds.contDiffAt (hd z hz))
    (fun z hz ↦ by simpa using h₀.contDiffOn_dt.contDiffAt (hd z hz))
    (fun z hz ↦ hu.contDiffAt (hρ.isOpen.mem_nhds (h.subset hz)))
    (fun _ hz hzZ ↦ h.floerParameterDeriv_eq_zero hq hz hzZ) r

/-- **The parameter derivative of a family only sees the map over the compact set** over which
the data vary: along two maps with the same values and derivatives there, the parameter derivatives
are the same operator to `Lᵖ`. -/
theorem floerConformalParameterOperator_congr [Fact (1 ≤ p)] (hU : MeasurableSet U) (hq : q ∈ O)
    (hw : ∀ z ∈ Z, w z = u z ∧ fderiv ℝ w z = fderiv ℝ u z) :
    ω.floerConformalParameterOperator U ρ p J Ks Kt w q =
      ω.floerConformalParameterOperator U ρ p J Ks Kt u q := by
  refine ω.floerConformalParameterOperator_congr hU ρ p fun z hz ↦ ?_
  by_cases hzZ : z ∈ Z
  · simp only [floerParameterDeriv_def, floerOperator_def, hw z hzZ]
  · simp only [h.floerParameterDeriv_eq_zero hq hz hzZ]

end IsCompactlyVaryingFloerFamily

/-! ### The extended operator -/

variable [Fact (1 ≤ p)]

variable (U ρ p) in
/-- **The extended operator of a family of Floer data** on `W^{1,p}`: the linearization
`(η, μ) ↦ D_{q,u} η + S μ : W^{1,p}_0(U, V) × P → Lᵖ(U, ρ ds dt; V)` at `(q, u)` of the Floer
equation in the pair of a parameter and a map, in the orthonormal frame of the conformal metric
`ρ (ds² + dt²)`. Here `D_{q,u}` is the linearized Floer operator of the data at `q`
(`TauCeti.SymplecticForm.floerConformalW1pOperator`) and `S` is the derivative of the Floer operator
in the parameter (`TauCeti.SymplecticForm.floerConformalParameterOperator`). -/
def floerConformalExtendedOperator (ω : SymplecticForm V) (J : P → ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : P → ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (q : P) :
    ConformalSobolev.W1p V U ρ p × P →L[ℝ] Lp V p (areaMeasure U ρ) :=
  (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u).coprod
    (ω.floerConformalParameterOperator U ρ p J Ks Kt u q)

/-- The extended operator is the coproduct of the linearized operator and the parameter
derivative. -/
theorem floerConformalExtendedOperator_def (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (q : P) :
    ω.floerConformalExtendedOperator U ρ p J Ks Kt u q =
      (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u).coprod
        (ω.floerConformalParameterOperator U ρ p J Ks Kt u q) :=
  (rfl)

/-- The extended operator sends `(η, μ)` to `D_{q,u} η + S μ`. -/
@[simp]
theorem floerConformalExtendedOperator_apply (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (q : P)
    (x : ConformalSobolev.W1p V U ρ p × P) :
    ω.floerConformalExtendedOperator U ρ p J Ks Kt u q x =
      ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u x.1 +
        ω.floerConformalParameterOperator U ρ p J Ks Kt u q x.2 :=
  (rfl)

/-- If the linearized operator of the data at `q` is onto, so is the extended operator: a parameter
at which the data are regular is regular for every family through it. -/
theorem surjective_floerConformalExtendedOperator_of_surjective (ω : SymplecticForm V)
    (hD : Surjective (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u)) :
    Surjective (ω.floerConformalExtendedOperator U ρ p J Ks Kt u q) := by
  rw [floerConformalExtendedOperator_def, ← ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coprod]
  exact LinearMap.surjective_coprod_of_surjective_left _ hD

/-- **The extended operator along `u` only depends on the data near the graph of `u`**, for
parameters near `q`. -/
theorem floerConformalExtendedOperator_congr_data_of_eventuallyEq (ω : SymplecticForm V)
    (hU : MeasurableSet U) {J' : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks' Kt' : P → ℝ × ℝ → V → ℝ}
    (h : ∀ z ∈ U, ∀ᶠ q' in 𝓝 q, ∀ᶠ y in 𝓝 (u z),
      J' q' z y = J q' z y ∧ Ks' q' z y = Ks q' z y ∧ Kt' q' z y = Kt q' z y) :
    ω.floerConformalExtendedOperator U ρ p J' Ks' Kt' u q =
      ω.floerConformalExtendedOperator U ρ p J Ks Kt u q := by
  rw [floerConformalExtendedOperator_def, floerConformalExtendedOperator_def,
    ω.floerConformalW1pOperator_congr_data_of_eventuallyEq hU ρ p fun z hz ↦ (h z hz).self_of_nhds,
    ω.floerConformalParameterOperator_congr_data_of_eventuallyEq hU ρ p fun z hz ↦
      (h z hz).mono fun _ hq ↦
        ⟨hq.self_of_nhds.1, hq.mono fun _ hy ↦ hy.2.1, hq.mono fun _ hy ↦ hy.2.2⟩]

section FiniteDimensional

variable [FiniteDimensional ℝ P]

/-- **The extended operator is Fredholm.** If the linearized operator `D_{q,u}` is Fredholm and the
parameter space `P` has finite dimension, the extended operator is Fredholm, of index
`ind D_{q,u} + dim P`. -/
theorem isFredholm_and_index_floerConformalExtendedOperator (ω : SymplecticForm V)
    (hD : (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u).IsFredholm) :
    (ω.floerConformalExtendedOperator U ρ p J Ks Kt u q).IsFredholm ∧
      (ω.floerConformalExtendedOperator U ρ p J Ks Kt u q).index =
        (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u).index +
          Module.finrank ℝ P := by
  have := hD.finite_ker
  have : FiniteDimensional ℝ
      (_ ⧸ (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u).range) :=
    hD.finite_coker
  exact ⟨hD.coprod_of_finiteDimensional _, ContinuousLinearMap.index_coprod _ _⟩

/-- **Regular pairs of extended index zero are nondegenerate.** If the extended operator is onto and
its index `ind D_{q,u} + dim P` is at most `0`, it is bijective. -/
theorem bijective_floerConformalExtendedOperator (ω : SymplecticForm V)
    (hD : (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u).IsFredholm)
    (hs : Surjective (ω.floerConformalExtendedOperator U ρ p J Ks Kt u q))
    (hi : (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u).index +
      Module.finrank ℝ P ≤ 0) :
    Bijective (ω.floerConformalExtendedOperator U ρ p J Ks Kt u q) := by
  obtain ⟨hF, hind⟩ :=
    ω.isFredholm_and_index_floerConformalExtendedOperator (J := J) (Ks := Ks) (Kt := Kt) hD
  exact ContinuousLinearMap.bijective_of_surjective_of_index_nonpos _ hF.finite_ker hs (hind ▸ hi)

end FiniteDimensional

/-! ### The section of a family -/

/-- **The Floer operator of a family of data in jet form.** At `x = (ξ, ξ_s, ξ_t)` in
`W^{1,p}_0(U, V)` and a parameter `q` it is the field
`(ρ^(-1/2) ∂s w + ξ_s) + J_q(w + ξ) (ρ^(-1/2) ∂t w + ξ_t) + ρ^(-1/2) G_q(w + ξ)`, the Floer operator
`ρ^(-1/2) F_q(w + ξ)` of the data at `q` in the orthonormal frame, with `ξ` read through its
continuous representative. -/
def floerConformalFamilyField (ω : SymplecticForm V) (hρ : HasBoundedGeometry U ρ)
    (J : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V)
    (r : ConformalSobolev.W1p V U ρ p × P) (z : ℝ × ℝ) : V :=
  (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((r.1 : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
    J r.2 z (w z + continuousValue p hρ r.1 z) ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
      ((r.1 : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
    ω.floerConformalZerothOrder ρ (J r.2) (Ks r.2) (Kt r.2) z (w z + continuousValue p hρ r.1 z)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The defining formula of the Floer operator of a family of data in jet form. -/
theorem floerConformalFamilyField_def (ω : SymplecticForm V) (hρ : HasBoundedGeometry U ρ)
    (J : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V)
    (r : ConformalSobolev.W1p V U ρ p × P) (z : ℝ × ℝ) :
    ω.floerConformalFamilyField hρ J Ks Kt w r z =
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((r.1 : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
        J r.2 z (w z + continuousValue p hρ r.1 z) ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
          ((r.1 : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ (J r.2) (Ks r.2) (Kt r.2) z
          (w z + continuousValue p hρ r.1 z) :=
  (rfl)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The Floer operator of a family in jet form at `(ξ, q)` and `z` only depends on the data at `q`
and `z` near the point `w(z) + ξ(z)`. -/
theorem floerConformalFamilyField_congr_data_of_eventuallyEq (ω : SymplecticForm V)
    (hρ : HasBoundedGeometry U ρ) {J' : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks' Kt' : P → ℝ × ℝ → V → ℝ}
    {r : ConformalSobolev.W1p V U ρ p × P} {z : ℝ × ℝ}
    (h : ∀ᶠ y in 𝓝 (w z + continuousValue p hρ r.1 z),
      J' r.2 z y = J r.2 z y ∧ Ks' r.2 z y = Ks r.2 z y ∧ Kt' r.2 z y = Kt r.2 z y) :
    ω.floerConformalFamilyField hρ J' Ks' Kt' w r z =
      ω.floerConformalFamilyField hρ J Ks Kt w r z := by
  simp only [floerConformalFamilyField_def, floerConformalZerothOrder_def, floerZerothOrder_def,
    h.self_of_nhds.1, ω.hamiltonianVectorField_congr_of_eventuallyEq (h.mono fun _ h ↦ h.2.1),
    ω.hamiltonianVectorField_congr_of_eventuallyEq (h.mono fun _ h ↦ h.2.2)]

/-- **The conformal Floer section of a family of data** around a reference map `w`, on
`W^{1,p}_0(U, V)` for a weight `ρ` of bounded geometry on `U`: the class in `Lᵖ(U, ρ ds dt; V)` of
the Floer operator `ρ^(-1/2) F_q(w + ξ)` of the data at `q` in jet form
(`TauCeti.SymplecticForm.floerConformalFamilyField`), as a function of `x = (ξ, ξ_s, ξ_t)` and `q`.
It is `0` by convention when this field is not in `Lᵖ`. -/
def floerConformalFamilySection (ω : SymplecticForm V) (hρ : HasBoundedGeometry U ρ)
    (J : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V)
    (r : ConformalSobolev.W1p V U ρ p × P) : Lp V p (areaMeasure U ρ) :=
  open scoped Classical in
  if h : MemLp (ω.floerConformalFamilyField hρ J Ks Kt w r) p (areaMeasure U ρ) then h.toLp _ else 0

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- An element of `Lᵖ` represented by the Floer operator in jet form is the value of the section of
the family. -/
theorem floerConformalFamilySection_eq_of_ae_eq (hρ : HasBoundedGeometry U ρ)
    {r : ConformalSobolev.W1p V U ρ p × P} {g : Lp V p (areaMeasure U ρ)}
    (hg : g =ᵐ[areaMeasure U ρ] ω.floerConformalFamilyField hρ J Ks Kt w r) :
    ω.floerConformalFamilySection hρ J Ks Kt w r = g := by
  have hm := (Lp.memLp g).ae_eq hg
  rw [floerConformalFamilySection, dite_eq_left hm]
  exact Lp.ext (hm.coeFn_toLp.trans hg.symm)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The section of the family is `0` by convention when the Floer operator in jet form is not in
`Lᵖ`. -/
theorem floerConformalFamilySection_of_not_memLp (hρ : HasBoundedGeometry U ρ)
    {r : ConformalSobolev.W1p V U ρ p × P}
    (h : ¬ MemLp (ω.floerConformalFamilyField hρ J Ks Kt w r) p (areaMeasure U ρ)) :
    ω.floerConformalFamilySection hρ J Ks Kt w r = 0 :=
  dite_eq_right h

namespace IsCompactlyVaryingFloerFamily

/-- For a function `f` smooth over `O × U × V` and a compact set `K ⊆ U`, the difference of the
values of `f_q` and `f_a` along the graph of `w + e x` over `K` depends smoothly on `(x, q)`, as a
continuous function on `K`. -/
private theorem contDiffAt_mkD_difference {K : Set (ℝ × ℝ)} [CompactSpace K]
    (h : IsCompactlyVaryingFloerFamily ω U ρ K O a n J Ks Kt) (hU : IsOpen U)
    (hw : ContinuousOn w U)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : P → ℝ × ℝ → V → W}
    (hf : ContDiffOn ℝ (n + 1) (uncurry (uncurry f)) ((O ×ˢ U) ×ˢ univ)) (r : X × P)
    (hr : r.2 ∈ O) :
    ContDiffAt ℝ (n + 1) (fun r : X × P ↦
        ContinuousMap.mkD (fun t : K ↦ f r.2 t (w t + e r.1 t) - f a t (w t + e r.1 t)) 0) r ∧
      Continuous fun t : K ↦ f r.2 t (w t + e r.1 t) - f a t (w t + e r.1 t) := by
  have hd : ContDiffOn ℝ (n + 1 : ℕ)
      (fun y : (P × (ℝ × ℝ)) × V ↦ f y.1.1 y.1.2 y.2 - f a y.1.2 y.2) ((O ×ˢ U) ×ˢ univ) := by
    exact_mod_cast hf.sub
      ((hf.comp_prodMap_prodMk_right fun _ hz ↦ ⟨h.base_mem, hz⟩).comp_prodMap_snd O)
  have hmem (t : K) : ((r.2, (t : ℝ × ℝ)), w t + e r.1 t) ∈ (O ×ˢ U) ×ˢ (univ : Set V) :=
    ⟨⟨hr, h.subset t.property⟩, mem_univ _⟩
  have hc := ContinuousMap.contDiffAt_mkD_comp_graph (n + 1 : ℕ)
    ((h.isOpen.prod hU).prod isOpen_univ) hd (hw.mono h.subset) e hmem 0
  exact ⟨by exact_mod_cast hc, hd.continuousOn.comp_continuous
    ((continuous_const.prodMk continuous_subtypeVal).prodMk ((hw.mono h.subset).domRestrict.add
      ((e r.1).continuous.comp continuous_subtypeVal))) hmem⟩

omit [FiniteDimensional ℝ V] in
/-- The derivative `ρ^(-1/2) ∂t w + ξ_t` over a compact set `K ⊆ U` is an affine continuous function
of the jet `(ξ, ξ_s, ξ_t)` with values in `Lᵖ`, when `ρ^(-1/2) ∂t w` is bounded. -/
private theorem exists_contDiff_ae_eq_indicator_add [CompleteSpace V] [SecondCountableTopology V]
    (hρ : IsWeight U ρ) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) {B : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) :
    ∃ β : ConformalSobolev.W1p V U ρ p → Lp V p (areaMeasure U ρ), ContDiff ℝ (⊤ : ℕ∞) β ∧
      ∀ x, β x =ᵐ[areaMeasure U ρ] fun z ↦
        K.indicator (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) z +
          ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2 := by
  have hb := memLp_indicator_of_forall_norm_le
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.aemeasurable w (0, 1)) hK.measurableSet
    (hρ.areaMeasure_lt_top hK hKU).ne (fun z _ ↦ hwB z) p
  let L := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let S : ConformalSobolev.W1p V U ρ p →L[ℝ] Lp V p (areaMeasure U ρ) :=
    (L.compLpL p (areaMeasure U ρ)).comp (ConformalSobolev.W1p V U ρ p).subtypeL
  refine ⟨fun x ↦ hb.toLp _ + S x, contDiff_const.add S.contDiff, fun x ↦ ?_⟩
  filter_upwards [Lp.coeFn_add (hb.toLp _) (S x), hb.coeFn_toLp,
    L.coeFn_compLpL (p := p) (μ := areaMeasure U ρ)
      (x : Lp (V × V × V) p (areaMeasure U ρ))] with z h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂]
  exact congrArg (_ + ·) h₃

/-- The part of the section of a family that depends on the parameter: the product of a
superposition operator with values in the endomorphisms of `V`, over the compact set `Z`, with the
derivative `ρ^(-1/2) ∂t w + ξ_t`, plus a superposition operator with values in `V`. The set `K`
stands for `Z`. -/
private theorem exists_contDiffAt_familyDifference {K : Set (ℝ × ℝ)} [CompactSpace K]
    (h : IsCompactlyVaryingFloerFamily ω U ρ K O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hw : ContinuousOn w U) {B : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) :
    ∃ T : ConformalSobolev.W1p V U ρ p × P → Lp V p (areaMeasure U ρ),
      (∀ r, r.2 ∈ O → ContDiffAt ℝ (n + 1) T r) ∧ ∀ r, r.2 ∈ O →
        T r =ᵐ[areaMeasure U ρ] fun z ↦
          (J r.2 z (w z + continuousValue p hρ r.1 z) - J a z (w z + continuousValue p hρ r.1 z))
              ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
                ((r.1 : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
            (ω.floerConformalZerothOrder ρ (J r.2) (Ks r.2) (Kt r.2) z
                (w z + continuousValue p hρ r.1 z) -
              ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a) z
                (w z + continuousValue p hρ r.1 z)) := by
  have hUo := hρ.isWeight.isOpen
  have hKm : MeasurableSet K := h.isCompact.measurableSet
  have hKn : NullMeasurableSet K (areaMeasure U ρ) := hKm.nullMeasurableSet
  have hN {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : P → ℝ × ℝ → V → W} :=
    h.contDiffAt_mkD_difference (W := W) (f := f) hUo hw (continuousValue p hρ)
  obtain ⟨β, hβs, hβ⟩ := exists_contDiff_ae_eq_indicator_add hρ.isWeight (p := p) h.isCompact
    h.subset hwB
  let M := (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).extendZeroHolderL hKn p
  let E := invSqrtSmulExtendZeroL (V := V) p hρ.isWeight h.subset
  refine ⟨fun r ↦ M (ContinuousMap.mkD (fun t : K ↦ J r.2 t (w t + continuousValue p hρ r.1 t) -
      J a t (w t + continuousValue p hρ r.1 t)) 0) (β r.1) +
    E (ContinuousMap.mkD (fun t : K ↦
      ω.floerZerothOrder (J r.2) (Ks r.2) (Kt r.2) t (w t + continuousValue p hρ r.1 t) -
      ω.floerZerothOrder (J a) (Ks a) (Kt a) t (w t + continuousValue p hρ r.1 t)) 0),
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · exact ((M.contDiff.contDiffAt.comp r (hN h.contDiffOn_structure r hr).1).clm_apply
      ((hβs.of_le (by exact_mod_cast le_top)).contDiffAt.comp r contDiffAt_fst)).add
      (E.contDiff.contDiffAt.comp r (hN (h.contDiffOn_floerZerothOrder hUo) r hr).1)
  · set A := ContinuousMap.mkD (fun t : K ↦ J r.2 t (w t + continuousValue p hρ r.1 t) -
      J a t (w t + continuousValue p hρ r.1 t)) 0 with hA
    set G := ContinuousMap.mkD (fun t : K ↦
      ω.floerZerothOrder (J r.2) (Ks r.2) (Kt r.2) t (w t + continuousValue p hρ r.1 t) -
      ω.floerZerothOrder (J a) (Ks a) (Kt a) t (w t + continuousValue p hρ r.1 t)) 0 with hG
    filter_upwards [Lp.coeFn_add (M A (β r.1))
        (E G),
      (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).coeFn_extendZeroHolderL hKn p A (β r.1),
      hβ r.1, coeFn_invSqrtSmulExtendZeroL (p := p) hρ.isWeight h.subset G,
      ae_areaMeasure_mem hUo.measurableSet] with z h₁ h₂ h₃ h₄ hzU
    rw [h₁, Pi.add_apply, h₂, h₃, h₄, ContinuousLinearMap.id_apply]
    by_cases hz : z ∈ K
    · rw [A.extendZero_of_mem hz, G.extendZero_of_mem hz, hA, hG,
        ContinuousMap.mkD_apply_of_continuous (hN h.contDiffOn_structure r hr).2,
        ContinuousMap.mkD_apply_of_continuous (hN (h.contDiffOn_floerZerothOrder hUo) r hr).2,
        indicator_of_mem hz, smul_sub, floerConformalZerothOrder_def,
        floerConformalZerothOrder_def]
    · obtain ⟨e₁, e₂, e₃⟩ := h.eq_base r.2 hr z hzU hz
      rw [A.extendZero_of_notMem hz, G.extendZero_of_notMem hz, floerConformalZerothOrder_def,
        floerConformalZerothOrder_def, floerZerothOrder_def, floerZerothOrder_def, e₁, e₂, e₃]
      simp

/-- At the base parameter the Floer operator in jet form represents the defect `ρ^(-1/2) F_a(w)` of
the reference map plus the conformal Floer section of the base data. -/
private theorem coeFn_toLp_add_floerConformalSection
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p)
    (hpt : p ≠ ∞) (hw : ContinuousOn w U) {B : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ)) (x : ConformalSobolev.W1p V U ρ p) :
    (hwF.toLp _ + ω.floerConformalSection ρ (continuousValue p hρ) (J a) (Ks a) (Kt a) w x :
      Lp V p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
        ω.floerConformalFamilyField hρ J Ks Kt w (x, a) := by
  have hUo := hρ.isWeight.isOpen
  obtain ⟨M, hM⟩ := h.exists_norm_le
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith_structure
  obtain ⟨L, hL⟩ := h.exists_lipschitzWith_zerothOrder
  have hS := floerConformalSection_apply_ae (fst_ae_eq_continuousValue (V := V) hρ hp hpt)
    (ae_areaMeasure_mem hUo.measurableSet) (h.contDiffOn_apply h.base_mem).1.continuousOn
    (ω.continuousOn_floerConformalZerothOrder (J := J a) (Ks := Ks a) (Kt := Kt a)
      hρ.isWeight.continuousOn hρ.isWeight.pos
      ((h.contDiffOn_floerZerothOrder hUo).comp_prodMap_prodMk_right
        fun _ hz ↦ ⟨h.base_mem, hz⟩).continuousOn) hρ.isWeight.aemeasurable
    ((hw.aestronglyMeasurable hUo.measurableSet).mono_ac areaMeasure_absolutelyContinuous) hwB hM hK
    hL x
  filter_upwards [Lp.coeFn_add (hwF.toLp _) (ω.floerConformalSection ρ (continuousValue p hρ) (J a)
    (Ks a) (Kt a) w x), hwF.coeFn_toLp, hS] with z h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃]
  simp only [floerConformalFamilyField_def, floerOperator_eq_add_floerZerothOrder,
    floerConformalZerothOrder_def, smul_add, map_smul]
  abel

/-- **The section of a family is a perturbation of that of the base data over a compact set.** Up to
a function of `(ξ, q)` that is as smooth as the data, the section of the family at `(ξ, q)` is the
conformal Floer section of the data at the base parameter at `ξ`. It is represented by the Floer
operator `ρ^(-1/2) F_q(w + ξ)` in jet form. -/
private theorem exists_floerConformalFamilySection_eq
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p)
    (hpt : p ≠ ∞) (hw : ContinuousOn w U) {B : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ)) :
    ∃ T : ConformalSobolev.W1p V U ρ p × P → Lp V p (areaMeasure U ρ),
      (∀ r, r.2 ∈ O → ContDiffAt ℝ (n + 1) T r) ∧ ∀ r, r.2 ∈ O →
        ω.floerConformalFamilySection hρ J Ks Kt w r =
          ω.floerConformalSection ρ (continuousValue p hρ) (J a) (Ks a) (Kt a) w r.1 + T r ∧
        ω.floerConformalFamilySection hρ J Ks Kt w r =ᵐ[areaMeasure U ρ]
          ω.floerConformalFamilyField hρ J Ks Kt w r := by
  have : CompactSpace Z := isCompact_iff_compactSpace.1 h.isCompact
  obtain ⟨T, hT, hTr⟩ := h.exists_contDiffAt_familyDifference (p := p) hρ hw hwB
  refine ⟨fun r ↦ hwF.toLp _ + T r, fun r hr ↦ contDiffAt_const.add (hT r hr), fun r hr ↦ ?_⟩
  have hae : (ω.floerConformalSection ρ (continuousValue p hρ) (J a) (Ks a) (Kt a) w r.1 +
      (hwF.toLp _ + T r) : Lp V p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
        ω.floerConformalFamilyField hρ J Ks Kt w r := by
    rw [← add_assoc, add_comm (ω.floerConformalSection _ _ _ _ _ _ _)]
    filter_upwards [Lp.coeFn_add (hwF.toLp _ + ω.floerConformalSection ρ (continuousValue p hρ)
        (J a) (Ks a) (Kt a) w r.1) (T r),
      h.coeFn_toLp_add_floerConformalSection hρ hp hpt hw hwB hwF r.1, hTr r hr] with z h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]
    simp only [floerConformalFamilyField_def, sub_apply]
    abel
  have he := floerConformalFamilySection_eq_of_ae_eq hρ hae
  exact ⟨he, he ▸ hae⟩

/-- **The section of a family is represented by the Floer operator.** Let the data be a family that
varies over a compact set, let `2 < p < ∞`, and let `w` be a reference map, continuous on `U`, with
`ρ^(-1/2) ∂t w` bounded, whose Floer operator `ρ^(-1/2) F_a(w)` for the base data is in `Lᵖ`. Then
the Floer operator `ρ^(-1/2) F_q(w + ξ)` in jet form is in `Lᵖ` for every parameter `q ∈ O`, and it
represents the section of the family. -/
theorem coeFn_floerConformalFamilySection
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p)
    (hpt : p ≠ ∞) (hw : ContinuousOn w U) {B : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ)) {r : ConformalSobolev.W1p V U ρ p × P} (hr : r.2 ∈ O) :
    ω.floerConformalFamilySection hρ J Ks Kt w r =ᵐ[areaMeasure U ρ]
      ω.floerConformalFamilyField hρ J Ks Kt w r := by
  obtain ⟨_, _, hT⟩ := h.exists_floerConformalFamilySection_eq hρ hp hpt hw hwB hwF
  exact (hT r hr).2

/-- **At the base parameter the section of a family is the conformal Floer section of the base
data**, up to the defect `ρ^(-1/2) F_a(w)` of the reference map: `Ψ(ξ, a) = ρ^(-1/2) F_a(w) + S ξ`
for the conformal Floer section `S` of the data at `a` around `w`. -/
theorem floerConformalFamilySection_base
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p)
    (hpt : p ≠ ∞) (hw : ContinuousOn w U) {B : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ)) (x : ConformalSobolev.W1p V U ρ p) :
    ω.floerConformalFamilySection hρ J Ks Kt w (x, a) =
      hwF.toLp _ + ω.floerConformalSection ρ (continuousValue p hρ) (J a) (Ks a) (Kt a) w x :=
  floerConformalFamilySection_eq_of_ae_eq hρ
    (h.coeFn_toLp_add_floerConformalSection hρ hp hpt hw hwB hwF x)

/-- **The dependence of the section of a family on the parameter only sees the reference map over
the compact set** over which the data vary. For two reference maps as in
`TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily.coeFn_floerConformalFamilySection` with the
same values and derivatives there, the differences `Ψ(ξ, q) - Ψ(ξ, a)` of the two sections agree. -/
theorem floerConformalFamilySection_sub_base_congr
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) {w w' : ℝ × ℝ → V} (hw : ContinuousOn w U)
    (hw' : ContinuousOn w' U) {B B' : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwB' : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w' z (0, 1)‖ ≤ B')
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ))
    (hwF' : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w' z) p
      (areaMeasure U ρ)) (hww' : ∀ z ∈ Z, w z = w' z ∧ fderiv ℝ w z = fderiv ℝ w' z)
    {r : ConformalSobolev.W1p V U ρ p × P} (hr : r.2 ∈ O) :
    ω.floerConformalFamilySection hρ J Ks Kt w r -
        ω.floerConformalFamilySection hρ J Ks Kt w (r.1, a) =
      ω.floerConformalFamilySection hρ J Ks Kt w' r -
        ω.floerConformalFamilySection hρ J Ks Kt w' (r.1, a) := by
  have hc (r' : ConformalSobolev.W1p V U ρ p × P) (hr' : r'.2 ∈ O) :=
    And.intro (h.coeFn_floerConformalFamilySection hρ hp hpt hw hwB hwF hr')
      (h.coeFn_floerConformalFamilySection hρ hp hpt hw' hwB' hwF' hr')
  refine Lp.ext ?_
  filter_upwards [ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet, (hc r hr).1, (hc r hr).2,
    (hc (r.1, a) h.base_mem).1, (hc (r.1, a) h.base_mem).2,
    Lp.coeFn_sub (ω.floerConformalFamilySection hρ J Ks Kt w r)
      (ω.floerConformalFamilySection hρ J Ks Kt w (r.1, a)),
    Lp.coeFn_sub (ω.floerConformalFamilySection hρ J Ks Kt w' r)
      (ω.floerConformalFamilySection hρ J Ks Kt w' (r.1, a))] with z hz h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₅, h₆, Pi.sub_apply, Pi.sub_apply, h₁, h₂, h₃, h₄]
  simp only [floerConformalFamilyField_def]
  by_cases hzZ : z ∈ Z
  · rw [(hww' z hzZ).1, (hww' z hzZ).2]
  · obtain ⟨e₁, e₂, e₃⟩ := h.eq_base r.2 hr z hz hzZ
    simp only [floerConformalZerothOrder_def, floerZerothOrder_def, e₁, e₂, e₃, sub_self]

/-- **The section of a family is jointly smooth in the map and the parameter.** Let the data be a
family of order `n` that varies over a compact set, let `2 < p < ∞`, and let `w` be as in
`TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily.coeFn_floerConformalFamilySection`. If the
conformal Floer section of the data at the base parameter is of class `C^m` at `ξ`, `m ≤ n + 1`,
then the section `(ξ, q) ↦ ρ^(-1/2) F_q(w + ξ)` of the family is `C^m` at `(ξ, q)` for every
`q ∈ O`. For `m = 1` the hypothesis on the base data is provided by
`TauCeti.SymplecticForm.contDiff_floerConformalSection`, and for `m = 2` by
`TauCeti.SymplecticForm.contDiff_two_floerConformalSection`. -/
theorem contDiffAt_floerConformalFamilySection
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p)
    (hpt : p ≠ ∞) (hw : ContinuousOn w U) {B : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ)) {m : WithTop ℕ∞} (hm : m ≤ n + 1)
    {r : ConformalSobolev.W1p V U ρ p × P}
    (hS : ContDiffAt ℝ m
      (ω.floerConformalSection ρ (continuousValue p hρ) (J a) (Ks a) (Kt a) w) r.1)
    (hr : r.2 ∈ O) :
    ContDiffAt ℝ m (ω.floerConformalFamilySection hρ J Ks Kt w) r := by
  obtain ⟨T, hT, hTr⟩ := h.exists_floerConformalFamilySection_eq hρ hp hpt hw hwB hwF
  refine ((hS.comp r contDiffAt_fst).add ((hT r hr).of_le hm)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hr)] with r' hr'
  exact (hTr r' hr').1

/-- **Solutions are zeros of the section of the family.** If `u` is differentiable on `U` and solves
the Floer equation of the data at `q ∈ O` there, and `x ∈ W^{1,p}_0(U, V)` is the class of the
orthonormal jet of `u - w`, then the section of the family vanishes at `(x, q)`. -/
theorem floerConformalFamilySection_eq_zero
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p)
    (hpt : p ≠ ∞) (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) {B : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ)) (hq : q ∈ O) (hu : ∀ z ∈ U, DifferentiableAt ℝ u z)
    (huF : ∀ z ∈ U, ω.floerOperator (J q) (Ks q) (Kt q) u z = 0)
    {x : ConformalSobolev.W1p V U ρ p}
    (hx : (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ (u - w)) :
    ω.floerConformalFamilySection hρ J Ks Kt w (x, q) = 0 := by
  refine Lp.ext ((h.coeFn_floerConformalFamilySection hρ hp hpt
    (fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt) hwB hwF (r := (x, q)) hq).trans ?_)
  filter_upwards [ae_floerConformal_add_of_floerOperator_eq_zero hρ hp hpt hw hu huF hx,
    Lp.coeFn_zero V p (areaMeasure U ρ)] with z h₁ h₂
  rw [floerConformalFamilyField_def, h₁, h₂, Pi.zero_apply]

/-! ### The derivative of the section -/

/-- The derivative of the Floer operator in the parameter, in terms of the derivatives of the
structure and of the zeroth-order term. -/
private theorem floerParameterDeriv_eq (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt)
    (hU : IsOpen U) (hq : q ∈ O) {z : ℝ × ℝ} (hz : z ∈ U) (μ : P) :
    ω.floerParameterDeriv J Ks Kt u q z μ =
      fderiv ℝ (fun r : P × V ↦ J r.1 z r.2) (q, u z) (μ, 0) (fderiv ℝ u z (0, 1)) +
        fderiv ℝ (fun r : P × V ↦ ω.floerZerothOrder (J r.1) (Ks r.1) (Kt r.1) z r.2) (q, u z)
          (μ, 0) := by
  obtain ⟨hJ, hG⟩ := h.differentiableAt_data hU hq hz (u z)
  have hd := ((hJ.hasFDerivAt_slice_fst.clm_apply
    (hasFDerivAt_const (fderiv ℝ u z (0, 1)) q)).const_add (fderiv ℝ u z (1, 0))).add
      hG.hasFDerivAt_slice_fst
  have hF : (fun q ↦ ω.floerOperator (J q) (Ks q) (Kt q) u z) = _ :=
    funext fun q ↦ ω.floerOperator_eq_add_floerZerothOrder (J q) (Ks q) (Kt q) u z
  rw [floerParameterDeriv_def, hF]
  refine (DFunLike.congr_fun hd.fderiv μ).trans ?_
  simp

omit [FiniteDimensional ℝ V] in
/-- The derivative at `0` of the Floer operator in jet form along a line in the parameter, the
values and the derivatives, at one point of the plane. -/
private theorem hasDerivAt_line {A : P × V → V →L[ℝ] V} {G : P × V → V} {μ : P} {y η : V}
    (hA : DifferentiableAt ℝ A (q, y)) (hG : DifferentiableAt ℝ G (q, y)) (c c' α b b' β : V) :
    HasDerivAt (fun s : ℝ ↦ c + (c' + s • α) + A (q + s • μ, y + s • η) (b + (b' + s • β)) +
        G (q + s • μ, y + s • η))
      (α + (fderiv ℝ A (q, y) (μ, η) (b + b') + A (q, y) β) + fderiv ℝ G (q, y) (μ, η)) 0 := by
  have hl (v₀ v : V) : HasDerivAt (fun s : ℝ ↦ v₀ + s • v) v 0 :=
    (hasFDerivAt_id v₀).hasLineDerivAt v
  have hA' : HasDerivAt (fun s : ℝ ↦ A (q + s • μ, y + s • η)) (fderiv ℝ A (q, y) (μ, η)) 0 :=
    hA.hasFDerivAt.hasLineDerivAt (μ, η)
  have hG' : HasDerivAt (fun s : ℝ ↦ G (q + s • μ, y + s • η)) (fderiv ℝ G (q, y) (μ, η)) 0 :=
    hG.hasFDerivAt.hasLineDerivAt (μ, η)
  exact ((((hl c' α).const_add c).fun_add (hA'.clm_apply ((hl b' β).const_add b))).fun_add
    hG').congr_deriv (by simp)

/-- The derivative in the parameter and the target point of the zeroth-order term in the orthonormal
frame is `ρ^(-1/2)` times that of the zeroth-order term. -/
private theorem hasFDerivAt_floerConformalZerothOrder_uncurry {z : ℝ × ℝ} {y : V}
    (hG : DifferentiableAt ℝ
      (fun r : P × V ↦ ω.floerZerothOrder (J r.1) (Ks r.1) (Kt r.1) z r.2) (q, y)) :
    HasFDerivAt (fun r : P × V ↦ ω.floerConformalZerothOrder ρ (J r.1) (Ks r.1) (Kt r.1) z r.2)
      ((√(ρ z))⁻¹ • fderiv ℝ
        (fun r : P × V ↦ ω.floerZerothOrder (J r.1) (Ks r.1) (Kt r.1) z r.2) (q, y)) (q, y) :=
  (hG.hasFDerivAt.const_smul (√(ρ z))⁻¹).congr_of_eventuallyEq
    (.of_forall fun _ ↦ ω.floerConformalZerothOrder_def ..)

/-- The Floer operator in jet form along a line in the jets and the parameters. -/
private theorem floerConformalFamilyField_add_smul_ae_eq (hρ : HasBoundedGeometry U ρ)
    (x η : ConformalSobolev.W1p V U ρ p) (q μ : P) (s : ℝ) :
    ω.floerConformalFamilyField hρ J Ks Kt w ((x, q) + s • (η, μ)) =ᵐ[areaMeasure U ρ] fun z ↦
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + (((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          s • ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1) +
        J (q + s • μ) z (w z + continuousValue p hρ x z + s • continuousValue p hρ η z)
          ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
            (((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2 +
              s • ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)) +
        ω.floerConformalZerothOrder ρ (J (q + s • μ)) (Ks (q + s • μ)) (Kt (q + s • μ)) z
          (w z + continuousValue p hρ x z + s • continuousValue p hρ η z) := by
  filter_upwards [Lp.coeFn_add (x : Lp (V × V × V) p (areaMeasure U ρ)) (s • η),
    Lp.coeFn_smul s (η : Lp (V × V × V) p (areaMeasure U ρ))] with z h₁ h₂
  have hz : ((x + s • η : ConformalSobolev.W1p V U ρ p) : Lp (V × V × V) p (areaMeasure U ρ)) z =
      (x : Lp (V × V × V) p (areaMeasure U ρ)) z +
        s • (η : Lp (V × V × V) p (areaMeasure U ρ)) z :=
    h₁.trans (congrArg (_ + ·) h₂)
  have hv : continuousValue p hρ (x + s • η) z =
      continuousValue p hρ x z + s • continuousValue p hρ η z := by
    simp
  rw [floerConformalFamilyField_def]
  simp only [Prod.smul_mk, Prod.mk_add_mk, hz, hv, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, add_assoc]

/-- The derivative of the Floer operator in jet form at the jet of `u`, in the direction of a
parameter `μ` and of a jet `v = (η, η_s, η_t)`, is the sum of the linearized operator applied to `v`
and of the parameter derivative applied to `μ`. -/
private theorem fderiv_add_fderiv_eq (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt)
    (hU : IsOpen U) (hq : q ∈ O) {z : ℝ × ℝ} (hz : z ∈ U) (μ : P) (v : V × V × V) :
    v.2.1 + (fderiv ℝ (fun r : P × V ↦ J r.1 z r.2) (q, u z) (μ, v.1)
        ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)) + J q z (u z) v.2.2) +
      fderiv ℝ (fun r : P × V ↦ ω.floerConformalZerothOrder ρ (J r.1) (Ks r.1) (Kt r.1) z r.2)
        (q, u z) (μ, v.1) =
    ω.floerConformalJetCoeff ρ (J q) (Ks q) (Kt q) u z v +
      (√(ρ z))⁻¹ • ω.floerParameterDeriv J Ks Kt u q z μ := by
  obtain ⟨hJ, hG⟩ := h.differentiableAt_data hU hq hz (u z)
  have hG₁ := hasFDerivAt_floerConformalZerothOrder_uncurry (ρ := ρ) hG
  rw [h.floerConformalJetCoeff_eq hU hq hz, h.floerParameterDeriv_eq hU hq hz,
    firstOrderJetCoeff_apply, fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hJ,
    fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hG₁.differentiableAt,
    fderiv_slice_left hJ, fderiv_slice_left hG₁.differentiableAt, hG₁.fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, smul_apply, map_smul, smul_add]
  abel

/-- The extended operator at a map `u` is represented by the pointwise derivative of the Floer
operator in jet form at the jet of `u - w`. -/
private theorem floerConformalExtendedOperator_ae_eq
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p)
    (hpt : p ≠ ∞) (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) (hq : q ∈ O) (hu : ContDiffOn ℝ 1 u U)
    {B' : ℝ} (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B')
    {x : ConformalSobolev.W1p V U ρ p}
    (hx : (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ (u - w))
    (η : ConformalSobolev.W1p V U ρ p) (μ : P) :
    ω.floerConformalExtendedOperator U ρ p J Ks Kt u q (η, μ) =ᵐ[areaMeasure U ρ] fun z ↦
      ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
        (fderiv ℝ (fun r : P × V ↦ J r.1 z r.2) (q, w z + continuousValue p hρ x z)
            (μ, continuousValue p hρ η z) ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          J q z (w z + continuousValue p hρ x z)
            ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        fderiv ℝ (fun r : P × V ↦ ω.floerConformalZerothOrder ρ (J r.1) (Ks r.1) (Kt r.1) z r.2)
          (q, w z + continuousValue p hρ x z) (μ, continuousValue p hρ η z) := by
  have hUo := hρ.isWeight.isOpen
  have hwc : ContinuousOn w U := fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt
  -- The pointwise derivative is that of the extended operator, since `w + ξ = u`.
  have hξ := eqOn_add_continuousValue hρ hp hpt (hu.continuousOn.sub hwc) hx
  rw [floerConformalExtendedOperator_apply]
  filter_upwards [ae_areaMeasure_mem hUo.measurableSet, hx, fst_ae_eq_continuousValue hρ hp hpt η,
    Lp.coeFn_add (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u η)
      (ω.floerConformalParameterOperator U ρ p J Ks Kt u q μ),
    ω.coeFn_floerConformalW1pOperator
      (h.memLp_top_floerConformalJetCoeff hρ.isWeight hq hu huB) η,
    ω.coeFn_floerConformalParameterOperator
      (h.memLp_inv_sqrt_smul_floerParameterDeriv hρ.isWeight hq hu p) μ] with z hz hxz hηz h₁ h₂ h₃
  have hy : w z + continuousValue p hρ x z = u z := hξ hz
  have hb : (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2 =
      (√(ρ z))⁻¹ • fderiv ℝ u z (0, 1) := by
    rw [hxz, orthonormalJet_apply, fderiv_sub ((hu.contDiffAt (hUo.mem_nhds hz)).differentiableAt
      one_ne_zero) (hw z hz), ← smul_add, sub_apply, add_sub_cancel]
  rw [h₁, Pi.add_apply, h₂, h₃, hy, hb, ← hηz]
  exact (h.fderiv_add_fderiv_eq hUo hq hz μ _).symm

/-- **The derivative of the section of a family is the extended operator.** Let the data be a family
that varies over a compact set, let `2 < p < ∞`, let `w` be a reference map as in
`TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily.coeFn_floerConformalFamilySection`,
differentiable on `U`. Let `u` be `C¹` on `U` with `ρ^(-1/2) ∂t u` bounded, let
`x ∈ W^{1,p}_0(U, V)` be the class of the orthonormal jet of `u - w`, and let the section of the
base data be `C¹` at `x`. Then for every parameter `q ∈ O` the derivative of the section of the
family at `(x, q)` is the extended operator `(η, μ) ↦ D_{q,u} η + S μ`. -/
theorem fderiv_floerConformalFamilySection
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p)
    (hpt : p ≠ ∞) (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) {B : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ))
    {x : ConformalSobolev.W1p V U ρ p}
    (hS : ContDiffAt ℝ 1
      (ω.floerConformalSection ρ (continuousValue p hρ) (J a) (Ks a) (Kt a) w) x)
    (hq : q ∈ O) (hu : ContDiffOn ℝ 1 u U) {B' : ℝ}
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B')
    (hx : (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ (u - w)) :
    fderiv ℝ (ω.floerConformalFamilySection hρ J Ks Kt w) (x, q) =
      ω.floerConformalExtendedOperator U ρ p J Ks Kt u q := by
  have hUo := hρ.isWeight.isOpen
  have hwc : ContinuousOn w U := fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt
  have hΨ := (h.contDiffAt_floerConformalFamilySection hρ hp hpt hwc hwB hwF
    (by exact_mod_cast Nat.le_add_left 1 n) (r := (x, q)) hS hq).differentiableAt one_ne_zero
  refine ContinuousLinearMap.ext fun ⟨η, μ⟩ ↦ Lp.ext ?_
  -- Along a line the section is represented by the Floer operator in jet form, whose derivative is
  -- computed at every point.
  have hF : HasDerivAt
      (fun s : ℝ ↦ ω.floerConformalFamilySection hρ J Ks Kt w ((x, q) + s • (η, μ)))
      (fderiv ℝ (ω.floerConformalFamilySection hρ J Ks Kt w) (x, q) (η, μ)) 0 :=
    hΨ.hasFDerivAt.hasLineDerivAt (η, μ)
  have hO : ∀ᶠ s : ℝ in 𝓝 0, q + s • μ ∈ O :=
    (show ContinuousAt (fun s : ℝ ↦ q + s • μ) 0 by fun_prop).eventually_mem
      (by simpa using h.isOpen.mem_nhds hq)
  have hrep := hO.mono fun s hs ↦ (h.coeFn_floerConformalFamilySection hρ hp hpt hwc hwB hwF
    (r := (x, q) + s • (η, μ)) hs).trans (floerConformalFamilyField_add_smul_ae_eq hρ x η q μ s)
  have hrep' (d : ℝ × ℝ → V) := ae_eq_of_hasDerivAt_Lp (f' := fun _ ↦ d) hF hrep
  refine (hrep' _ ((ae_areaMeasure_mem hUo.measurableSet).mono fun z hz ↦ ?_)).trans
    (h.floerConformalExtendedOperator_ae_eq hρ hp hpt hw hq hu huB hx η μ).symm
  exact hasDerivAt_line (A := fun r : P × V ↦ J r.1 z r.2) (q := q) (μ := μ)
    (G := fun r : P × V ↦ ω.floerConformalZerothOrder ρ (J r.1) (Ks r.1) (Kt r.1) z r.2)
    (y := w z + continuousValue p hρ x z) (η := continuousValue p hρ η z)
    (h.differentiableAt_data hUo hq hz _).1 (hasFDerivAt_floerConformalZerothOrder_uncurry
      (h.differentiableAt_data hUo hq hz _).2).differentiableAt _ _ _ _ _ _

end IsCompactlyVaryingFloerFamily

end TauCeti.SymplecticForm
