/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Strong
public import TauCeti.Analysis.PDE.Incompressible.StrongSolution
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.Renorming
import TauCeti.Analysis.InnerProductSpace.Variational.EnergySpace
import TauCeti.Analysis.PDE.Incompressible.ProdiSerrinRegularity
import TauCeti.Analysis.PDE.Incompressible.StokesSemigroup
import TauCeti.Analysis.PDE.Incompressible.Translation
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The enstrophy of strong solutions

Let `E` be a real inner product space of dimension three with Lebesgue measure and let `ν > 0`.
This file proves the `H¹` energy identity of a strong solution `u` of the Navier–Stokes equations
with no force and initial value in `H¹_σ(E)`,

`‖∇u(t)‖₂² + 2ν ∫ₛᵗ ‖Δu‖₂² = ‖∇u(s)‖₂² + 2 ∫ₛᵗ ∫ ⟪(u · ∇) u, Δu⟫`,

(`TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_add_integral_eq`), and
with it the differential inequality for the enstrophy `y = ‖∇u‖₂²`,

`d/dt y + ν ‖Δu‖₂² ≤ C ν⁻³ y³`, `C = 162 c⁶`,

in integrated form
(`TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_add_integral_le`),
where `c = TauCeti.sobolevConst 3 2` is the constant of Sobolev's inequality `‖u‖₆ ≤ c ‖∇u‖₂`. Here
`‖∇u‖₂²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal, with pointwise Hilbert–Schmidt
norms, and the solution is taken in its representative continuous with values in `H¹_σ(E)`.

## The argument

A field `u ∈ H¹_σ(E)` whose weak Laplacian `L` lies in `L²` satisfies `∫ ⟪∇u, ∇v⟫ = -⟪L, v⟫` for
every `v ∈ H¹_σ(E)` (`TauCeti.SolenoidalW1p.gradientForm_eq_neg_inner_of_mem_graph`): by
Lax–Milgram there is `z ∈ H¹_σ(E)` with `∫ ⟪∇z, ∇v⟫ + ⟪z, v⟫ = ⟪u - L, v⟫` for every `v`, so
`Δz = z - u + L` (`TauCeti.SolenoidalW1p.mem_graph_weakLaplacianLp_of_forall_gradientForm_eq`), and
`Δ(z - u) = z - u` forces `z = u`. Testing with the second difference of `u` then gives
`‖∇u(· + h) - ∇u‖₂ ≤ ‖h‖ ‖L‖₂`, so `∇u` has a weak derivative `V ∈ L²`, the Hessian of `u`
(`TauCeti.SolenoidalW1p.exists_hasWeakFDerivOn_weakFDerivL_of_mem_graph`), whose trace is `L`.

In dimension three the convective term `(u · ∇) u` of a strong solution then lies in `L²` with
`‖(u · ∇) u‖₂² ≤ 9 c³ ‖∇u‖₂³ ‖Δu‖₂` (`TauCeti.eLpNorm_apply_le_of_finrank_eq_three`), so in
`L²(a, b; L²)`. Its Leray projection is measurable in time because the Gelfand embedding of
`L²_σ(E)` into the dual of `H¹_σ(E)` is a measurable embedding, and its image there is the
convective form `B(u, u)`. So `u` solves the linear Stokes system with the force `-ℙ (u · ∇) u`,
and maximal regularity (`TauCeti.IsLinearStokesSolution.exists_memLp_hasWeakLineDerivOn`) gives the
second energy identity `ν ‖∇u(t)‖₂² - ν ‖∇u(s)‖₂² = 2 ∫ₛᵗ ⟪ℙf - ∂ₜu, ∂ₜu⟫` with
`∂ₜu = νΔu + ℙf`, which is the `H¹` energy identity. The convective term against the Laplacian is
absorbed into the dissipation by `TauCeti.two_mul_abs_integral_inner_apply_le_of_finrank_eq_three`.

## Main declarations

* `TauCeti.SolenoidalW1p.gradientForm_eq_neg_inner_of_mem_graph`: `∫ ⟪∇u, ∇v⟫ = -⟪Δu, v⟫` on
  `H¹_σ(E)` when `Δu ∈ L²`.
* `TauCeti.SolenoidalW1p.exists_hasWeakFDerivOn_weakFDerivL_of_mem_graph` and
  `TauCeti.SolenoidalW1p.ae_sum_apply_apply_eq_of_mem_graph`: a field of `H¹_σ(E)` with Laplacian
  in `L²` has a Hessian in `L²`, whose trace in every orthonormal basis is the Laplacian.
* `TauCeti.SolenoidalW1p.two_mul_integral_inner_le_of_mem_graph`: in dimension three,
  `2 ∫ ⟪(u · ∇) u, Δu⟫ ≤ ν ‖Δu‖₂² + 162 c⁶ ν⁻³ ‖∇u‖₂⁶`.
* `TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_add_integral_eq`: the
  `H¹` energy identity of strong solutions.
* `TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_add_integral_le`: the
  differential inequality `d/dt ‖∇u‖₂² + ν ‖Δu‖₂² ≤ 162 c⁶ ν⁻³ ‖∇u‖₂⁶`, integrated.

## References

* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Section 3 (strong solutions and the differential inequality for `‖∇u‖₂²`).
* J. C. Robinson, J. L. Rodrigo, W. Sadowski, *The Three-Dimensional Navier–Stokes Equations*,
  Cambridge University Press, 2016, Chapter 6.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set Filter Topology TopologicalSpace SolenoidalW1p ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Assembling a weak derivative from directional ones.** If `g` is locally integrable and has
weak derivatives `Hᵢ ∈ L²` along the vectors of an orthonormal basis `(eᵢ)`, then it has the weak
derivative `x ↦ ∑ᵢ ⟪eᵢ, ·⟫ Hᵢ x` in `L²`. -/
private theorem exists_memLp_hasWeakFDerivOn_of_forall {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {g : E → G} (hg : LocallyIntegrable g volume) {H : ι → E → G}
    (hH₂ : ∀ i, MemLp (H i) 2 volume) (hH : ∀ i, HasWeakLineDerivOn volume ⊤ g (H i) (e i)) :
    ∃ V : E → E →L[ℝ] G, MemLp V 2 volume ∧ HasWeakFDerivOn volume ⊤ g V := by
  let S (i : ι) : G →L[ℝ] E →L[ℝ] G := smulRightL ℝ ℝ ℝ E G (innerSL ℝ (e i))
  have hS (i : ι) (f : G) (y : E) : S i f y = ⟪e i, y⟫_ℝ • f := by
    simp only [S, smulRightL_apply_apply, smulRight_apply, innerSL_apply_apply]
  have hsum (i : ι) (x : E) : (∑ j, S j (H j x)) (e i) = H i x := by
    rw [sum_apply, Finset.sum_eq_single i (fun j _ hji ↦ by rw [hS, e.orthonormal.2 hji, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ i) h), hS, real_inner_self_eq_norm_sq, e.orthonormal.1 i,
      one_pow, one_smul]
  -- The sum is taken in `L²`, which avoids the instance paths of `memLp_finsetSum` on operators.
  have hW (i : ι) : H i =ᵐ[volume] fun x ↦
      (∑ j, (S j).compLpL 2 volume ((hH₂ j).toLp (H j)) : Lp (E →L[ℝ] G) 2 volume) x (e i) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        fun j ↦ (S j).compLpL 2 volume ((hH₂ j).toLp (H j)),
      ae_all_iff.2 fun j ↦ (S j).coeFn_compLpL ((hH₂ j).toLp (H j)),
      ae_all_iff.2 fun j ↦ (hH₂ j).coeFn_toLp] with x hx₁ hx₂ hx₃
    rw [hx₁]
    simp only [hx₂, hx₃]
    exact (hsum i x).symm
  refine ⟨_, Lp.memLp (∑ j, (S j).compLpL 2 volume ((hH₂ j).toLp (H j))),
    e.toBasis.hasWeakFDerivOn_of_forall (hg.locallyIntegrableOn _) fun i ↦ ?_⟩
  simp only [OrthonormalBasis.coe_toBasis]
  exact (hH i).congr_ae_deriv (ae_restrict_of_ae (hW i))

/-! ### Fields with a Laplacian in `L²` -/

namespace SolenoidalW1p

variable {u : SolenoidalW1p E 2 (volume : Measure E)} {L : Lp E 2 (volume : Measure E)}

/-- Riesz representation for the coercive form `∫ ⟪∇x, ∇y⟫ + ⟪x, y⟫` on `H¹_σ(E)`: it represents
every `w ∈ L²_σ(E)`. -/
private theorem exists_gradientForm_add_inner_eq
    (w : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) :
    ∃ z : SolenoidalW1p E 2 (volume : Measure E), ∀ y, gradientForm volume z y +
      ⟪(toLpL E 2 volume z : Lp E 2 (volume : Measure E)), toLpL E 2 volume y⟫_ℝ =
        ⟪(w : Lp E 2 (volume : Measure E)), toLpL E 2 volume y⟫_ℝ := by
  -- The form `A₁ = A + ι* ι` is coercive and symmetric.
  set A₁ := (1 : ℝ) • gradientForm (volume : Measure E) +
    (1 : ℝ) • (toLpL E 2 (volume : Measure E)).gelfandDual.comp (toLpL E 2 volume)
  have hA₁ (x y : SolenoidalW1p E 2 (volume : Measure E)) : A₁ x y = gradientForm volume x y +
      ⟪(toLpL E 2 volume x : Lp E 2 (volume : Measure E)), toLpL E 2 volume y⟫_ℝ := by
    simp [A₁, gelfandDual_apply, Submodule.coe_inner]
  have hsymm (x y : SolenoidalW1p E 2 (volume : Measure E)) : A₁ x y = A₁ y x := by
    rw [hA₁, hA₁, gradientForm_comm, real_inner_comm]
  have hcoer : IsCoercive A₁ :=
    (toLpL E 2 (volume : Measure E)).isCoercive_add_smul_gelfandDual_comp one_pos
      (mul_norm_sq_sub_le_smul_gradientForm zero_le_one)
  set B := hcoer.coerciveHermitianForm
  -- The Riesz representation theorem in the energy space of `A₁`.
  set z := B.toEnergySpace.symm ((InnerProductSpace.toDual ℝ B.EnergySpace).symm
    (((toLpL E 2 (volume : Measure E)).gelfandDual w).comp
      (B.toEnergySpace.symm : B.EnergySpace →L[ℝ] SolenoidalW1p E 2 (volume : Measure E))))
  refine ⟨z, fun y ↦ ?_⟩
  have h1 := B.inner_toEnergySpace z y
  rw [IsCoercive.coerciveHermitianForm_form_apply, hsymm y z, add_self_div_two] at h1
  rw [← hA₁, ← h1, ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, gelfandDual_apply, Submodule.coe_inner]

/-- **The Laplacian tested against `H¹_σ`.** Let `u ∈ H¹_σ(E)` have weak Laplacian `Δu = L ∈ L²`.
Then `∫ ⟪∇u, ∇v⟫ = -⟪L, v⟫` for every `v ∈ H¹_σ(E)`. This is the converse of
`TauCeti.SolenoidalW1p.mem_graph_weakLaplacianLp_of_forall_gradientForm_eq`. -/
theorem gradientForm_eq_neg_inner_of_mem_graph
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph)
    (v : SolenoidalW1p E 2 (volume : Measure E)) :
    gradientForm volume u v = -⟪L, (toLpL E 2 volume v : Lp E 2 (volume : Measure E))⟫_ℝ := by
  have hLs : L ∈ solenoidalLp E 2 (volume : Measure E) :=
    mem_solenoidalLp_of_mem_graph_weakLaplacianLp ENNReal.ofNat_ne_top hL
      (toLpL E 2 volume u).property
  -- There is `z` with `∫ ⟪∇z, ∇y⟫ + ⟪z, y⟫ = ⟪u - L, y⟫` for every `y`.
  set w : (solenoidalLp E 2 (volume : Measure E)).toSubmodule := toLpL E 2 volume u - ⟨L, hLs⟩
  obtain ⟨z, hz⟩ := exists_gradientForm_add_inner_eq w
  -- So `Δz = z - u + L`, and `Δ(z - u) = z - u` forces `z = u`.
  have hgz (y : SolenoidalW1p E 2 (volume : Measure E)) : gradientForm volume z y =
      -⟪((toLpL E 2 volume z - w : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) :
        Lp E 2 (volume : Measure E)), toLpL E 2 volume y⟫_ℝ := by
    rw [Submodule.coe_sub, inner_sub_left]
    linarith [hz y]
  have hmem := mem_graph_weakLaplacianLp_of_forall_gradientForm_eq hgz
  rw [lerayProjection_eq_self_iff.2 (toLpL E 2 volume z - w).property] at hmem
  have hsub := (weakLaplacianLp E E 2).graph.sub_mem hmem hL
  have hzw : ((toLpL E 2 volume z - w : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) :
      Lp E 2 (volume : Measure E)) - L =
      (toLpL E 2 volume z : Lp E 2 (volume : Measure E)) - toLpL E 2 volume u := by
    simp only [w, Submodule.coe_sub]
    abel
  rw [Prod.mk_sub_mk, hzw] at hsub
  have h0 := eq_zero_of_mem_graph_weakLaplacianLp_smul (c := 1)
    (f := (toLpL E 2 volume z : Lp E 2 (volume : Measure E)) -
      (toLpL E 2 volume u : Lp E 2 (volume : Measure E))) one_pos
    (by rwa [one_smul])
  have hzu : z = u := toLpL_injective (Subtype.ext (sub_eq_zero.1 h0))
  rw [← hzu, hgz v]
  congr 2
  simp only [w, hzu, Submodule.coe_mk, sub_sub_cancel]

/-- **Difference quotients of the gradient.** If `u ∈ H¹_σ(E)` has weak Laplacian `L ∈ L²`, then
`‖∇u(· + h) - ∇u‖₂ ≤ ‖h‖ ‖L‖₂` for every `h`. -/
theorem norm_translateLp_weakFDerivL_sub_le_of_mem_graph
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) (h : E) :
    ‖(volume : Measure E).translateLp 2 h (weakFDerivL E 2 volume u) -
        weakFDerivL E 2 volume u‖ ≤ ‖h‖ * ‖L‖ := by
  set z := translateL E 2 h u - u
  have hz : weakFDerivL E 2 volume z = (volume : Measure E).translateLp 2 h
      (weakFDerivL E 2 volume u) - weakFDerivL E 2 volume u := by
    rw [map_sub, weakFDerivL_translateL]
  rw [← hz]
  -- `‖∇z‖² ≤ ∫ ⟪∇u, ∇(z(· - h) - z)⟫ = -⟪L, z(· - h) - z⟫ ≤ ‖L‖ ‖h‖ ‖∇z‖`.
  have h1 := norm_weakFDerivL_sq_le_gradientForm z
  have h2 : gradientForm volume z z = gradientForm volume u (translateL E 2 (-h) z - z) := by
    rw [map_sub (gradientForm volume) (translateL E 2 h u) u, sub_apply, gradientForm_translateL]
    exact (map_sub _ _ _).symm
  have h3 : ‖(toLpL E 2 volume (translateL E 2 (-h) z - z) : Lp E 2 (volume : Measure E))‖ ≤
      ‖h‖ * ‖weakFDerivL E 2 volume z‖ := by
    rw [map_sub, Submodule.coe_sub, coe_toLpL_translateL]
    simpa only [norm_neg] using norm_translateLp_toLpL_sub_le (-h) z
  have h4 := abs_real_inner_le_norm L
    (toLpL E 2 volume (translateL E 2 (-h) z - z) : Lp E 2 (volume : Measure E))
  rw [h2, gradientForm_eq_neg_inner_of_mem_graph hL, sq] at h1
  have h5 : ‖weakFDerivL E 2 volume z‖ * ‖weakFDerivL E 2 volume z‖ ≤
      ‖h‖ * ‖L‖ * ‖weakFDerivL E 2 volume z‖ := by
    linarith [neg_le_abs ⟪L, (toLpL E 2 volume (translateL E 2 (-h) z - z) :
      Lp E 2 (volume : Measure E))⟫_ℝ, mul_le_mul_of_nonneg_left h3 (norm_nonneg L)]
  rcases (norm_nonneg (weakFDerivL E 2 volume z)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right h5 h0

/-- **The Hessian of a field with a Laplacian in `L²`.** If `u ∈ H¹_σ(E)` has weak Laplacian in
`L²`, then its weak derivative `∇u` has a weak derivative `V ∈ L²`. -/
theorem exists_hasWeakFDerivOn_weakFDerivL_of_mem_graph
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) :
    ∃ V : E → E →L[ℝ] E →L[ℝ] E, MemLp V 2 volume ∧
      HasWeakFDerivOn volume ⊤ (weakFDerivL E 2 volume u) V := by
  set e := stdOrthonormalBasis ℝ E
  set G := weakFDerivL E 2 volume u
  -- Bounded difference quotients along `eᵢ / (n + 1)` give the derivatives `∂ᵢ∇u`.
  have hfreq (i) : ∃ᶠ n : ℕ in atTop, ((n : ℝ) + 1) *
      ‖(volume : Measure E).translateLp 2 ((1 / ((n : ℝ) + 1)) • e i) G - G‖ ≤ ‖L‖ :=
    .of_forall fun n ↦ by
      have hn := norm_translateLp_weakFDerivL_sub_le_of_mem_graph hL ((1 / ((n : ℝ) + 1)) • e i)
      rw [norm_smul, e.orthonormal.1 i, mul_one, Real.norm_of_nonneg (by positivity)] at hn
      calc ((n : ℝ) + 1) * ‖(volume : Measure E).translateLp 2 ((1 / ((n : ℝ) + 1)) • e i) G - G‖
          ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) * ‖L‖) := by gcongr
        _ = ‖L‖ := by rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  choose H hHm _ hH using fun i ↦
    exists_hasWeakLineDerivOn_of_frequently_norm_translateLp_sub_le ENNReal.one_lt_two G (e i)
      (hfreq i)
  exact exists_memLp_hasWeakFDerivOn_of_forall e ((Lp.memLp G).locallyIntegrable one_le_two) hHm hH

/-- **The Laplacian is the trace of the Hessian.** If `u ∈ H¹_σ(E)` has weak Laplacian `L ∈ L²` and
`V ∈ L²` is a weak derivative of `∇u`, then `∑ᵢ V (bᵢ) (bᵢ) = L` almost everywhere, for every
orthonormal basis `(bᵢ)`. -/
theorem ae_sum_apply_apply_eq_of_mem_graph
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph)
    {V : E → E →L[ℝ] E →L[ℝ] E} (hV : HasWeakFDerivOn volume ⊤ (weakFDerivL E 2 volume u) V)
    (hV₂ : MemLp V 2 volume) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    (fun x ↦ ∑ i, V x (b i) (b i)) =ᵐ[volume] L := by
  have hg (i) : HasWeakLineDerivOn volume ⊤ (fun x ↦ weakFDerivL E 2 volume u x (b i))
      (fun x ↦ V x (b i) (b i)) (b i) :=
    (hV.hasWeakLineDerivOn (b i)).clm_comp (ContinuousLinearMap.apply ℝ E (b i))
  have hm : MemLp (fun x ↦ ∑ i, V x (b i) (b i)) 2 volume := memLp_finsetSum _ fun i _ ↦
    hV₂.of_le_mul (g := V) (f := fun x ↦ V x (b i) (b i)) (c := ‖b i‖ * ‖b i‖)
      ((hV₂.aestronglyMeasurable.apply_continuousLinearMap (b i)).apply_continuousLinearMap (b i))
      (ae_of_all _ fun x ↦ ((V x).le_opNorm₂ (b i) (b i)).trans_eq (by ring))
  have hmem : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), hm.toLp _) ∈
      (weakLaplacianLp E E 2).graph := mem_graph_weakLaplacianLp_iff.2 fun φ ↦ by
    rw [(hasWeakFDerivOn u).integral_laplacian_smul_eq_integral_smul_sum b
      (g := fun i x ↦ V x (b i) (b i)) hg φ]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
  rw [← (weakLaplacianLp E E 2).mem_graph_snd_inj hmem hL rfl]
  exact hm.coeFn_toLp.symm

/-- **The convective term of a field with a Laplacian in `L²`**, in dimension three. If
`u ∈ H¹_σ(E)` has weak Laplacian `L ∈ L²`, then `(u · ∇) u ∈ L²` with
`‖(u · ∇) u‖₂² ≤ 9 c³ ‖∇u‖₂³ ‖L‖₂`, where `c = TauCeti.sobolevConst 3 2`. -/
theorem memLp_apply_and_sq_le_of_mem_graph (hE : finrank ℝ E = 3)
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) :
    MemLp (fun x ↦ weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x)) 2 volume ∧
      (eLpNorm (fun x ↦ weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x)) 2
        volume).toReal ^ 2 ≤
        9 * (sobolevConst 3 2 : ℝ) ^ 3 * ‖weakFDerivL E 2 volume u‖ ^ 3 * ‖L‖ := by
  obtain ⟨V, hV₂, hV⟩ := exists_hasWeakFDerivOn_weakFDerivL_of_mem_graph hL
  set U := weakFDerivL E 2 volume u
  set w := (toLpL E 2 volume u : Lp E 2 (volume : Measure E))
  have hB := eLpNorm_apply_le_of_finrank_eq_three hE (hasWeakFDerivOn u) (Lp.memLp w)
    (Lp.memLp U) hV (Lp.memLp U) hV₂
  -- The Hessian is controlled by the Laplacian.
  have hVL := (hasWeakFDerivOn u).eLpNorm_le_eLpNorm_sum_apply_apply hV (Lp.memLp U) hV₂
    (stdOrthonormalBasis ℝ E)
  rw [eLpNorm_congr_ae (ae_sum_apply_apply_eq_of_mem_graph hL hV hV₂ _)] at hVL
  have hfin : 3 * (sobolevConst 3 2 : ℝ≥0∞) ^ (3 / 2 : ℝ) * eLpNorm U 2 volume *
      eLpNorm U 2 volume ^ (1 / 2 : ℝ) * eLpNorm V 2 volume ^ (1 / 2 : ℝ) ≠ ∞ := by
    have := (Lp.memLp U).eLpNorm_ne_top
    have := hV₂.eLpNorm_ne_top
    finiteness
  refine ⟨memLp_iff.2 (hB.trans_lt hfin.lt_top), ?_⟩
  have hN := ENNReal.toReal_mono hfin hB
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
    ENNReal.toReal_ofNat] at hN
  have hc := ENNReal.toReal_mono (Lp.memLp L).eLpNorm_ne_top hVL
  rw [← Lp.norm_def] at hc
  rw [← Lp.norm_def] at hN
  have hK : 0 ≤ (sobolevConst 3 2 : ℝ) := NNReal.coe_nonneg _
  have hV0 : 0 ≤ (eLpNorm V 2 volume).toReal := ENNReal.toReal_nonneg
  have hk : ((sobolevConst 3 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (sobolevConst 3 2 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK]
    norm_num
  have hs : (‖U‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖U‖ := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _)]
  have hq : ((eLpNorm V 2 volume).toReal ^ (1 / 2 : ℝ)) ^ 2 = (eLpNorm V 2 volume).toReal := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hV0]
  calc (eLpNorm (fun x ↦ U x (w x)) 2 volume).toReal ^ 2
      ≤ (3 * (sobolevConst 3 2 : ℝ) ^ (3 / 2 : ℝ) * ‖U‖ * ‖U‖ ^ (1 / 2 : ℝ) *
          (eLpNorm V 2 volume).toReal ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg hN 2
    _ = 9 * ((sobolevConst 3 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 * ‖U‖ ^ 2 * (‖U‖ ^ (1 / 2 : ℝ)) ^ 2 *
          ((eLpNorm V 2 volume).toReal ^ (1 / 2 : ℝ)) ^ 2 := by ring
    _ = 9 * (sobolevConst 3 2 : ℝ) ^ 3 * ‖U‖ ^ 3 * (eLpNorm V 2 volume).toReal := by
        rw [hk, hs, hq]
        ring
    _ ≤ 9 * (sobolevConst 3 2 : ℝ) ^ 3 * ‖U‖ ^ 3 * ‖L‖ := by gcongr

/-- **The convective term against the Laplacian**, in dimension three. If `u ∈ H¹_σ(E)` has weak
Laplacian `L ∈ L²`, then for every `ν > 0`

`2 ∫ ⟪(u · ∇) u, L⟫ ≤ ν ‖L‖₂² + 162 c⁶ ν⁻³ ‖∇u‖₂⁶`,

where `c = TauCeti.sobolevConst 3 2`
(`TauCeti.two_mul_abs_integral_inner_apply_le_of_finrank_eq_three` with the Hessian of `u`). -/
theorem two_mul_integral_inner_le_of_mem_graph (hE : finrank ℝ E = 3)
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) {ν : ℝ} (hν : 0 < ν) :
    2 * ∫ x, ⟪weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x), L x⟫_ℝ ≤
      ν * ‖L‖ ^ 2 + 162 * (sobolevConst 3 2 : ℝ) ^ 6 / ν ^ 3 * ‖weakFDerivL E 2 volume u‖ ^ 6 := by
  obtain ⟨V, hV₂, hV⟩ := exists_hasWeakFDerivOn_weakFDerivL_of_mem_graph hL
  set b := stdOrthonormalBasis ℝ E
  have hΔ := ae_sum_apply_apply_eq_of_mem_graph hL hV hV₂ b
  have key := two_mul_abs_integral_inner_apply_le_of_finrank_eq_three hE hν (hasWeakFDerivOn u)
    hV (Lp.memLp _) (Lp.memLp _) hV₂ b
  rw [eLpNorm_congr_ae hΔ, ← Lp.norm_def, ← Lp.norm_def] at key
  have hI : ∫ x, ⟪weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x), L x⟫_ℝ =
      ∫ x, ⟪weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x),
        ∑ i, V x (b i) (b i)⟫_ℝ :=
    integral_congr_ae (by filter_upwards [hΔ] with x hx; rw [← hx])
  rw [hI]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans key

/-- If `Δu = L ∈ L²` and `c` represents `(u · ∇) u`, then `∫ ⟪(u · ∇) u, L⟫ = -⟪L, ℙ(-c)⟫`. -/
private theorem integral_inner_eq_neg_inner_lerayProjection
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) {c : Lp E 2 (volume : Measure E)}
    (hc : c =ᵐ[volume] fun x ↦ weakFDerivL E 2 volume u x
      ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x)) :
    ∫ x, ⟪weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x),
      L x⟫_ℝ = -⟪L, lerayProjection volume (-c)⟫_ℝ := by
  have hLs : L ∈ solenoidalLp E 2 (volume : Measure E) :=
    mem_solenoidalLp_of_mem_graph_weakLaplacianLp ENNReal.ofNat_ne_top hL
      (toLpL E 2 volume u).property
  rw [← inner_lerayProjection_left_eq_right, lerayProjection_eq_self_iff.2 hLs, inner_neg_right,
    neg_neg, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hc] with x hx
  rw [hx, real_inner_comm]

/-- If `c` represents `(u · ∇) u`, the image of `ℙ(-c)` in the dual of `H¹_σ(E)` is `-B(u, u)`. -/
private theorem gelfandDual_solenoidalProjection_neg_eq (hd : finrank ℝ E ∈ Icc 2 4)
    {c : Lp E 2 (volume : Measure E)}
    (hc : c =ᵐ[volume] fun x ↦ weakFDerivL E 2 volume u x
      ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x)) :
    (toLpL E 2 (volume : Measure E)).gelfandDual (solenoidalProjection volume (-c)) =
      -convectiveFormL hd u u := by
  ext v'
  rw [gelfandDual_toLpL_solenoidalProjection_apply, inner_neg_left, L2.inner_def, neg_apply,
    convectiveFormL_apply_apply_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hc] with x hx
  rw [hx]

/-- If `Δu = L ∈ L²`, `c` represents `(u · ∇) u`, and `d ∈ L²_σ` satisfies
`ν ∫ ⟪∇u, ∇v⟫ = ⟪ℙ(ℙ(-c)) - d, v⟫` for every `v ∈ H¹_σ`, then `d = ℙ(-c) + ν L`, so
`⟪ℙ(ℙ(-c)) - d, d⟫ = ν ∫ ⟪(u · ∇) u, L⟫ - ν² ‖L‖₂²`. -/
private theorem inner_sub_eq_of_forall_gradientForm_eq {ν : ℝ}
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) {c : Lp E 2 (volume : Measure E)}
    (hc : c =ᵐ[volume] fun x ↦ weakFDerivL E 2 volume u x
      ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x))
    {d : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hD : ∀ v' : SolenoidalW1p E 2 (volume : Measure E), ν * gradientForm volume u v' =
      ⟪solenoidalProjection volume
        ((solenoidalProjection volume (-c) : Lp E 2 (volume : Measure E))) - d,
          toLpL E 2 volume v'⟫_ℝ) :
    ⟪solenoidalProjection volume
        ((solenoidalProjection volume (-c) : Lp E 2 (volume : Measure E))) - d, d⟫_ℝ =
      ν * (∫ x, ⟪weakFDerivL E 2 volume u x
        ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x), L x⟫_ℝ) - ν ^ 2 * ‖L‖ ^ 2 := by
  have hLs : L ∈ solenoidalLp E 2 (volume : Measure E) :=
    mem_solenoidalLp_of_mem_graph_weakLaplacianLp ENNReal.ofNat_ne_top hL
      (toLpL E 2 volume u).property
  set D : (solenoidalLp E 2 (volume : Measure E)).toSubmodule := solenoidalProjection volume
    ((solenoidalProjection volume (-c) : Lp E 2 (volume : Measure E))) - d with hDdef
  -- `D + ν L` is orthogonal to the dense subspace `H¹_σ` of `L²_σ`, so `D = -ν L`.
  set Y : Lp E 2 (volume : Measure E) := (D : Lp E 2 (volume : Measure E)) + ν • L with hYdef
  have hY : Y ∈ (solenoidalLp E 2 (volume : Measure E)).toSubmodule :=
    add_mem D.property (Submodule.smul_mem _ ν hLs)
  have hY0 (v' : SolenoidalW1p E 2 (volume : Measure E)) :
      ⟪Y, (toLpL E 2 volume v' : Lp E 2 (volume : Measure E))⟫_ℝ = 0 := by
    have h₁' : ν * gradientForm volume u v' =
        ⟪(D : Lp E 2 (volume : Measure E)),
          (toLpL E 2 volume v' : Lp E 2 (volume : Measure E))⟫_ℝ := by
      rw [← Submodule.coe_inner]
      exact hD v'
    rw [hYdef, inner_add_left, ← h₁', real_inner_smul_left,
      gradientForm_eq_neg_inner_of_mem_graph hL v']
    ring
  have hfun : (fun y : (solenoidalLp E 2 (volume : Measure E)).toSubmodule ↦
      ⟪Y, (y : Lp E 2 (volume : Measure E))⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
    (denseRange_toLpL (E := E) (μ := (volume : Measure E)) (p := 2)
      ENNReal.ofNat_ne_top).equalizer (continuous_const.inner continuous_subtypeVal)
      continuous_const (funext hY0)
  have hX : (D : Lp E 2 (volume : Measure E)) = -(ν • L) :=
    eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 (congr_fun hfun ⟨Y, hY⟩))
  have hP : ((solenoidalProjection volume
      ((solenoidalProjection volume (-c) : Lp E 2 (volume : Measure E))) :
        (solenoidalLp E 2 (volume : Measure E)).toSubmodule) : Lp E 2 (volume : Measure E)) =
      lerayProjection volume (-c) := by
    rw [coe_solenoidalProjection,
      lerayProjection_eq_self_iff.2 (solenoidalProjection volume (-c)).property,
      coe_solenoidalProjection]
  have hdt : (d : Lp E 2 (volume : Measure E)) = lerayProjection volume (-c) + ν • L := by
    rw [hDdef, Submodule.coe_sub, hP] at hX
    rw [← sub_neg_eq_add, ← hX, sub_sub_cancel]
  rw [Submodule.coe_inner, hX, hdt, inner_neg_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    neg_eq_iff_eq_neg.1 (integral_inner_eq_neg_inner_lerayProjection hL hc).symm]
  ring

end SolenoidalW1p

/-! ### Measurability in time -/

/-- A function of time with values in `L²_σ(E)` is almost everywhere strongly measurable if its
image in the dual of `H¹_σ(E)` is: the Gelfand embedding is continuous and injective, so it is a
measurable embedding of the Polish space `L²_σ(E)`. -/
private theorem aestronglyMeasurable_of_gelfandDual {μ : Measure ℝ}
    {g : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hg : AEStronglyMeasurable (fun t ↦ (toLpL E 2 (volume : Measure E)).gelfandDual (g t)) μ) :
    AEStronglyMeasurable g μ := by
  have : SeparableSpace (solenoidalLp E 2 (volume : Measure E)).toSubmodule :=
    (denseRange_toLpL (p := 2) ENNReal.ofNat_ne_top).separableSpace (toLpL E 2 volume).continuous
  let : MeasurableSpace (solenoidalLp E 2 (volume : Measure E)).toSubmodule := borel _
  have : BorelSpace (solenoidalLp E 2 (volume : Measure E)).toSubmodule := ⟨rfl⟩
  let : MeasurableSpace (StrongDual ℝ (SolenoidalW1p E 2 (volume : Measure E))) := borel _
  have : BorelSpace (StrongDual ℝ (SolenoidalW1p E 2 (volume : Measure E))) := ⟨rfl⟩
  have hι : MeasurableEmbedding (toLpL E 2 (volume : Measure E)).gelfandDual :=
    (toLpL E 2 (volume : Measure E)).gelfandDual.continuous.measurableEmbedding
      gelfandDual_toLpL_injective
  exact (hι.aemeasurable_comp_iff.1 hg.aemeasurable).aestronglyMeasurable

/-- An almost everywhere property on `(a, b)` holds almost everywhere on `Ι s t` for
`s, t ∈ [a, b]`. -/
private theorem ae_restrict_uIoc_of_ae_restrict_Ioo {a b s t : ℝ} {P : ℝ → Prop}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (h : ∀ᵐ r ∂volume.restrict (Ioo a b), P r) :
    ∀ᵐ r ∂volume.restrict (Ι s t), P r := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  exact ae_restrict_of_ae_restrict_of_subset (show Ι s t ⊆ Ioc a b from
    fun r hr ↦ ⟨(le_inf hs.1 ht.1).trans_lt hr.1, hr.2.trans (sup_le hs.2 ht.2)⟩) h

/-! ### The `H¹` energy identity -/

namespace IsNavierStokesStrongSolution

variable {ν a b : ℝ} {v₀ : SolenoidalW1p E 2 (volume : Measure E)}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)} {L : ℝ → Lp E 2 (volume : Measure E)}

/-- The convective term `(u · ∇) u` of a strong solution lies in `L²`, with
`‖(u · ∇) u‖₂² ≤ C ‖L‖₂` at almost every time. -/
private theorem exists_convective_and_norm_sq_le (hE : finrank ℝ E = 3)
    (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
        (weakLaplacianLp E E 2).graph) :
    ∃ (c : ℝ → Lp E 2 (volume : Measure E)) (C : ℝ), ∀ᵐ t ∂volume.restrict (Ioo a b),
      (c t =ᵐ[volume] fun x ↦ weakFDerivL E 2 volume (u t) x
        ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)) ∧ ‖c t‖ ^ 2 ≤ C * ‖L t‖ := by
  -- A bound `M` for `‖∇u‖₂`.
  set M := (eLpNorm (fun t ↦ weakFDerivL E 2 volume (u t)) ∞
    (volume.restrict (Ioo a b))).toReal
  have hM : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖weakFDerivL E 2 volume (u t)‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun t ↦ weakFDerivL E 2 volume (u t))
      (μ := volume.restrict (Ioo a b))] with t ht
    exact (ENNReal.ofReal_le_iff_le_toReal h.memLp_weakFDerivL_top.eLpNorm_ne_top).1
      ((ofReal_norm _).trans_le (ht.trans eLpNormEssSup_le_eLpNorm_top))
  obtain ⟨conv, hconv⟩ : ∃ conv : ℝ → Lp E 2 (volume : Measure E), ∀ t,
      MemLp (fun x ↦ weakFDerivL E 2 volume (u t) x
        ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)) 2 volume →
      conv t =ᵐ[volume] fun x ↦ weakFDerivL E 2 volume (u t) x
        ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x) := by
    classical
    exact ⟨fun t ↦ if hm : MemLp (fun x ↦ weakFDerivL E 2 volume (u t) x
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)) 2 volume then hm.toLp _ else 0,
      fun t hm ↦ by simp only [dite_eq_left hm]; exact hm.coeFn_toLp⟩
  refine ⟨conv, 9 * (sobolevConst 3 2 : ℝ) ^ 3 * M ^ 3, ?_⟩
  filter_upwards [hL, hM] with t ht htM
  obtain ⟨hm, hle⟩ := SolenoidalW1p.memLp_apply_and_sq_le_of_mem_graph hE ht
  refine ⟨hconv t hm, ?_⟩
  rw [Lp.norm_def, eLpNorm_congr_ae (hconv t hm)]
  exact hle.trans (by gcongr)

/-- With the force `ℙ f`, `f = -(u · ∇) u ∈ L²(a, b; L²)`, a strong solution solves the linear
Stokes system. -/
private theorem memLp_and_isLinearStokesSolution (hE : finrank ℝ E = 3)
    (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL2 : MemLp L 2 (volume.restrict (Ioo a b))) {c : ℝ → Lp E 2 (volume : Measure E)} {C : ℝ}
    (hc : ∀ᵐ t ∂volume.restrict (Ioo a b), (c t =ᵐ[volume] fun x ↦ weakFDerivL E 2 volume (u t) x
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)) ∧ ‖c t‖ ^ 2 ≤ C * ‖L t‖) :
    MemLp (fun t ↦ (solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E))) 2
        (volume.restrict (Ioo a b)) ∧
      IsLinearStokesSolution ν
        (fun t ↦ (solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E))) 0 a b u := by
  have hd : finrank ℝ E ∈ Icc 2 4 := by rw [hE]; norm_num
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  -- The image of `ℙ f` in the dual of `H¹_σ` is `-B(u, u)`, which is measurable in time.
  have hgd : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (toLpL E 2 (volume : Measure E)).gelfandDual (solenoidalProjection volume (-c t)) =
        -convectiveFormL hd (u t) (u t) :=
    hc.mono fun t ht ↦ SolenoidalW1p.gelfandDual_solenoidalProjection_neg_eq hd ht.1
  have hgm : AEStronglyMeasurable (fun t ↦ solenoidalProjection volume (-c t))
      (volume.restrict (Ioo a b)) :=
    aestronglyMeasurable_of_gelfandDual
      ((h.toIsNavierStokesWeakSolution.memLp_convectiveFormL hd).aestronglyMeasurable.neg.congr
        (hgd.mono fun t ht ↦ ht.symm))
  have hfm : AEStronglyMeasurable
      (fun t ↦ (solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E)))
      (volume.restrict (Ioo a b)) :=
    continuous_subtypeVal.comp_aestronglyMeasurable hgm
  have hf : MemLp (fun t ↦ (solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E)))
      2 (volume.restrict (Ioo a b)) := by
    refine (memLp_two_iff_integrable_sq_norm hfm).2 (((hL2.integrable one_le_two).norm.const_mul
      C).mono' (hfm.norm.pow 2) ?_)
    filter_upwards [hc] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ ht.2
    gcongr
    rw [coe_solenoidalProjection, ← norm_neg (c t)]
    exact norm_lerayProjection_apply_le _
  refine ⟨hf, h.memLp, fun v' ↦ ?_⟩
  refine (((h.toIsNavierStokesWeakSolution.hasWeakLineDerivOn_gelfandDual hd
    integrableOn_zero).clm_comp (apply ℝ ℝ v')).congr_ae
    (.of_forall fun t ↦ ?_)).congr_ae_deriv ?_
  · simp only [apply_apply, gelfandDual_apply, Submodule.coe_inner]
  filter_upwards [hgd] with t ht
  have key := congr($ht v')
  simp only [gelfandDual_apply, Submodule.coe_inner, neg_apply] at key
  simp only [apply_apply, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
    Pi.zero_apply, map_zero, zero_apply]
  linarith

/-- The `H¹` energy identity, with the integrability of its terms. -/
private theorem exists_continuousOn_and_integrableOn_and_eq (hE : finrank ℝ E = 3) (hν : 0 < ν)
    (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
        (weakLaplacianLp E E 2).graph) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E), ContinuousOn v (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v₀ ∧ MemLp L 2 (volume.restrict (Ioo a b)) ∧
      IntegrableOn (fun r ↦ ∫ x, ⟪weakFDerivL E 2 volume (u r) x
        ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ) (Ioo a b) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        gradientForm volume (v t) (v t) + 2 * ν * ∫ r in s..t, ‖L r‖ ^ 2 =
          gradientForm volume (v s) (v s) + 2 * ∫ r in s..t, ∫ x, ⟪weakFDerivL E 2 volume (u r) x
            ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ := by
  have hd : finrank ℝ E ∈ Icc 2 4 := by rw [hE]; norm_num
  -- `L` lies in `L²(a, b; L²)`.
  have hL2 : MemLp L 2 (volume.restrict (Ioo a b)) := by
    obtain ⟨L', hL'2, hL'⟩ := h.exists_memLp_laplacian
    refine hL'2.ae_eq ?_
    filter_upwards [hL, hL'] with t h₁ h₂
    exact (weakLaplacianLp E E 2).mem_graph_snd_inj h₂ h₁ rfl
  have hLsq : IntegrableOn (fun t ↦ ‖L t‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2
  -- The continuous representative in `L²_σ`, which starts at `v₀`.
  obtain ⟨W, hW, hWu⟩ := h.exists_memLp_four_six hE
  have hW' : MemLp W ((4 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Ioo a b)) := by simpa using hW
  obtain ⟨w, hw, huw, hw₀⟩ := h.toIsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_memLp
    hd integrableOn_zero (by rw [hE]; norm_num) (by rw [hE]; norm_num) hW' hWu
  -- `u` solves the linear Stokes system with the force `ℙ(-(u · ∇) u)`; maximal regularity.
  obtain ⟨c, C, hc⟩ := exists_convective_and_norm_sq_le hE h hL
  obtain ⟨hf, hS⟩ := memLp_and_isLinearStokesSolution hE h hL2 hc
  obtain ⟨d, v, -, -, heq, hv, huv, hva, hid, -⟩ :=
    hS.exists_memLp_hasWeakLineDerivOn hν hf hw huw hw₀
  have hint : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⟪solenoidalProjection volume
          ((solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E))) - d t, d t⟫_ℝ =
        ν * (∫ x, ⟪weakFDerivL E 2 volume (u t) x
          ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x), L t x⟫_ℝ) -
          ν ^ 2 * ‖L t‖ ^ 2 := by
    filter_upwards [heq, hL, hc] with t h₁ h₂ h₃
    exact SolenoidalW1p.inner_sub_eq_of_forall_gradientForm_eq h₂ h₃.1 h₁
  -- `∫ ⟪(u · ∇) u, L⟫ = -⟪L, ℙ f⟫` at almost every time, so it is integrable in time.
  have hIf : ∀ᵐ t ∂volume.restrict (Ioo a b), ∫ x, ⟪weakFDerivL E 2 volume (u t) x
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x), L t x⟫_ℝ =
      -⟪L t, (solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E))⟫_ℝ := by
    filter_upwards [hL, hc] with t h₂ h₃
    rw [coe_solenoidalProjection]
    exact SolenoidalW1p.integral_inner_eq_neg_inner_lerayProjection h₂ h₃.1
  have hcI : IntegrableOn (fun r ↦ ∫ x, ⟪weakFDerivL E 2 volume (u r) x
      ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ) (Ioo a b) :=
    (L2.integrable_inner (𝕜 := ℝ) (hL2.toLp _) (hf.toLp _)).neg.congr (by
      filter_upwards [hL2.coeFn_toLp, hf.coeFn_toLp, hIf] with t h₁ h₂ h₃
      exact (congrArg (fun z ↦ -z) (congrArg₂ (fun x y ↦ ⟪x, y⟫_ℝ) h₁ h₂)).trans h₃.symm)
  refine ⟨v, hv, huv, hva, hL2, hcI, fun s hs t ht ↦ ?_⟩
  have h1 := hid s hs t ht
  rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_uIoc_of_ae_restrict_Ioo hs ht hint),
    intervalIntegral.integral_sub
      ((hcI.intervalIntegrable_of_mem_Icc hs ht).const_mul ν)
      ((hLsq.intervalIntegrable_of_mem_Icc hs ht).const_mul (ν ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  refine mul_left_cancel₀ hν.ne' ?_
  linear_combination h1

/-- **The `H¹` energy identity of strong solutions.** Let `E` have dimension three, `ν > 0`, and
let `u` be a strong solution of the Navier–Stokes equations on `(a, b)` with no force and initial
value `v₀ ∈ H¹_σ(E)`, with weak Laplacian `L` at almost every time. Then `u` agrees almost
everywhere on `(a, b)` with a path `v` continuous on `[a, b]` with values in `H¹_σ(E)`, `v a = v₀`,
and for all `s, t ∈ [a, b]`

`‖∇v(t)‖₂² + 2ν ∫ₛᵗ ‖L‖₂² = ‖∇v(s)‖₂² + 2 ∫ₛᵗ ∫ ⟪(u · ∇) u, L⟫`,

where `‖∇v‖₂²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal. -/
theorem exists_continuousOn_and_gradientForm_add_integral_eq (hE : finrank ℝ E = 3) (hν : 0 < ν)
    (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
        (weakLaplacianLp E E 2).graph) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E), ContinuousOn v (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v₀ ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        gradientForm volume (v t) (v t) + 2 * ν * ∫ r in s..t, ‖L r‖ ^ 2 =
          gradientForm volume (v s) (v s) + 2 * ∫ r in s..t, ∫ x, ⟪weakFDerivL E 2 volume (u r) x
            ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ := by
  obtain ⟨v, hv, huv, hva, -, -, hid⟩ := exists_continuousOn_and_integrableOn_and_eq hE hν h hL
  exact ⟨v, hv, huv, hva, hid⟩

/-- **The differential inequality for the enstrophy.** Let `E` have dimension three, `ν > 0`, and
let `u` be a strong solution of the Navier–Stokes equations on `(a, b)` with no force and initial
value `v₀ ∈ H¹_σ(E)`, with weak Laplacian `L` at almost every time. Then `u` agrees almost
everywhere on `(a, b)` with a path `v` continuous on `[a, b]` with values in `H¹_σ(E)`, `v a = v₀`,
and the enstrophy `y = ‖∇v‖₂²` satisfies, for `a ≤ s ≤ t ≤ b`,

`y(t) + ν ∫ₛᵗ ‖L‖₂² ≤ y(s) + 162 c⁶ ν⁻³ ∫ₛᵗ y³`,

the integrated form of `d/dt ‖∇u‖₂² + ν ‖Δu‖₂² ≤ C ν⁻³ ‖∇u‖₂⁶`, with the absolute constant
`C = 162 c⁶`, `c = TauCeti.sobolevConst 3 2`. -/
theorem exists_continuousOn_and_gradientForm_add_integral_le (hE : finrank ℝ E = 3) (hν : 0 < ν)
    (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
        (weakLaplacianLp E E 2).graph) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E), ContinuousOn v (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v₀ ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        gradientForm volume (v t) (v t) + ν * ∫ r in s..t, ‖L r‖ ^ 2 ≤
          gradientForm volume (v s) (v s) + 162 * (sobolevConst 3 2 : ℝ) ^ 6 / ν ^ 3 *
            ∫ r in s..t, gradientForm volume (v r) (v r) ^ 3 := by
  obtain ⟨v, hv, huv, hva, hL2, hcI, hid⟩ := exists_continuousOn_and_integrableOn_and_eq hE hν h hL
  refine ⟨v, hv, huv, hva, fun s hs t ht ↦ ?_⟩
  have hts : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
  have h1 := hid s hs t hts
  have hLsq : IntegrableOn (fun t ↦ ‖L t‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2
  -- The enstrophy is continuous on `[a, b]`.
  have hy : ContinuousOn (fun r ↦ gradientForm volume (v r) (v r) ^ 3) (Icc a b) :=
    ((gradientForm (volume : Measure E)).isBoundedBilinearMap.continuous.comp_continuousOn
      (hv.prodMk hv)).pow 3
  have hyi : IntervalIntegrable (fun r ↦ gradientForm volume (v r) (v r) ^ 3) volume s t :=
    (hy.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc ht.1
  -- At almost every time, `2 ∫ ⟪(u · ∇) u, L⟫ ≤ ν ‖L‖₂² + 162 c⁶ ν⁻³ y³`.
  have hle : ∀ᵐ r ∂volume.restrict (Ioo a b),
      2 * ∫ x, ⟪weakFDerivL E 2 volume (u r) x
        ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ ≤
        ν * ‖L r‖ ^ 2 + 162 * (sobolevConst 3 2 : ℝ) ^ 6 / ν ^ 3 *
          gradientForm volume (v r) (v r) ^ 3 := by
    filter_upwards [hL, huv] with r h₁ h₂
    refine (two_mul_integral_inner_le_of_mem_graph hE h₁ hν).trans ?_
    gcongr
    rw [← h₂]
    calc ‖weakFDerivL E 2 volume (u r)‖ ^ 6 = (‖weakFDerivL E 2 volume (u r)‖ ^ 2) ^ 3 := by ring
      _ ≤ gradientForm volume (u r) (u r) ^ 3 := by
          gcongr
          exact norm_weakFDerivL_sq_le_gradientForm _
  have hmono := intervalIntegral.integral_mono_ae_restrict ht.1
    ((hcI.intervalIntegrable_of_mem_Icc hs hts).const_mul 2)
    (((hLsq.intervalIntegrable_of_mem_Icc hs hts).const_mul ν).add (hyi.const_mul _))
    (by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hle
      exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2) hle)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((hLsq.intervalIntegrable_of_mem_Icc hs hts).const_mul ν) (hyi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  linarith

end IsNavierStokesStrongSolution

end TauCeti
