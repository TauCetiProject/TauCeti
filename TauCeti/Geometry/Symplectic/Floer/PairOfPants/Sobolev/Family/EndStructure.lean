/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.SemiFredholm
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.SemiFredholm
import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# The pair-of-pants operator along a family of end structures

Let `u` be a `C¹` map on the pair of pants `S = ℂ ∖ {0, 1}` into a finite-dimensional symplectic
inner product space `(V, ω)` whose ends are one-periodic orbits: beyond a height `R` of every end
`q`, read in the positive end chart `φ'_q`, `u ∘ φ'_q` is an orbit `x_q` of the end Hamiltonian
`H'_q` (`TauCeti.Floer.positiveEndHamiltonian`). Let `(J_p, K_s, K_t)` be a family of Floer data
on `S`, with a parameter `p` in a real normed space, whose perturbation is fixed and equal to the
pair-of-pants perturbation of `H` beyond the height `R`, and whose almost complex structures are,
beyond that height, structures `J_{p,q}(t)` of the end coordinate `t` that may move with `p`. This
file shows, in the namespace `TauCeti.SymplecticForm`:

* **The ends of a map whose ends are orbits.** Such a map solves the Floer equation of every member
  far out on the ends, and its loops converge to the orbits with slice defects tending to zero:
  the end hypotheses of the Fredholm theory of the pair-of-pants operator
  (`isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq`).
* **Two end structures along an orbit.** At a point `w = φ'_q(ζ)` of an end along which `u` is the
  orbit `x`, the coefficient fields on conformal jets of the cylindrical weight of the operators
  of two structures `J`, `J'` differ by at most `(1 + ‖D_t‖ / 2π) ‖J(w, x t) - J'(w, x t)‖`, where
  `D_t = dX_{H'_q(t)}(x(t))`
  (`mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_positiveEndChart_le_of_orbit`).
* **Continuity.** If the structures `J_{p,q}(t)` along the orbits depend continuously on `(p, t)`,
  the realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operators of the
  members depend continuously on `p` in the operator norm
  (`continuousOn_floerConformalSobolevOperator_of_endStructure_family`).
* **The Fredholm property and the index.** Along a preconnected set of real parameters, with
  compatible structures along `u` and nondegenerate orbits, the operators of all members are
  Fredholm as soon as one is, and then they all have the same index
  (`isFredholm_floerConformalSobolevOperator_and_index_eq_of_endStructure_family`).

The family with fixed end structures and moving end Hamiltonians is treated in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Family`; there the map need only converge
to the orbits. Here the end structures move, and the comparison of the coefficient fields far out
on the ends uses that `u` is the orbit there.

**Proof of the comparison.** Along the stationary end the zeroth-order part of the linearized
operator of the end datum is `C_end = -J D_t`, since the slice defect vanishes. Read in the
coordinate of `ℂ` it is `(a - b J) C(w) = C_end`, for `(a, b) = dφ'_q (1, 0)`
(`TauCeti.SymplecticForm.floerLinearizationCoeff_comp_positiveEndChart_apply`), and inverting
`a - b J` gives `C(w) = r⁻² (b D_t - a J D_t)` with `r² = a² + b²`. So the zeroth-order parts of
the two structures differ by `r⁻² a (J - J') D_t`, of norm at most `‖J - J'‖ ‖D_t‖ / r`, and the
conformal factor `ρ^(-1/2) ≤ r / 2π` of the weight turns this into the bound.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the homotopy invariance of the index of `∂s + J ∂t + S`,
  which depends on the almost complex structures only through a contractible choice.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants operator.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Metric Topology Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The ends of a map whose ends are orbits.** Let `(J, K_s, K_t)` be Floer data on `S` which
beyond the height `T ≥ 2` of every end `q` are structures `J_q(t)` of the end coordinate and the
pair-of-pants perturbation of period-one `C²` Hamiltonians `H`, and let `u` be differentiable on
`S` with `u ∘ φ'_q` a one-periodic orbit `x_q` of the end Hamiltonian `H'_q` beyond `T`. Then `u`
solves the Floer equation beyond `T + 1`, and its loops converge to the orbits with slice defects
tending to zero: the end hypotheses of the Fredholm theory of the pair-of-pants operator. -/
theorem isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    {T : ℝ} (hT : 2 ≤ T) (hJeq : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {u : ℝ × ℝ → V} (hu : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ u z)
    (hux : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2) :
    (∀ q, ∀ z ∈ thricePuncturedSphereReal, T + 1 ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    (∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1)) ∧
    (∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1)) := by
  have hHd : ∀ q t, Differentiable ℝ (H q t) := fun q t ↦
    ((hHs q).differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  refine ⟨fun q z hz hzT ↦ ?_, fun q ↦ (tendstoUniformly_and_sliceDefect_of_forall_le_eq
    (hx q) (u := u ∘ positiveEndChart q) (hux q)).1.tendstoUniformlyOn, fun q ↦
    (tendstoUniformly_and_sliceDefect_of_forall_le_eq (hx q) (hux q)).2.tendstoUniformlyOn⟩
  exact isComplexLinearMap_perturbedFDeriv_of_comp_positiveEndChart_eq (ω := ω) hH hHd hT
    (hJeq q) (hK q) (hx q) (hux q) hz (by linarith) (hu z hz)

/-- **The zeroth-order part along an orbit end.** Let `u` be, near `ζ = (s, t)` with `s ≥ 2`, the
orbit `x` of the end Hamiltonian `H'_q` read in the positive end chart `φ'_q`, and let `u` solve at
`w = φ'_q(ζ)` the Floer equation of the pair-of-pants perturbation of period-one `C²` Hamiltonians
`H` for the structures `J`. Then the zeroth-order part of the linearized operator in the
coordinate of `ℂ` is `C(w) = r⁻² (b D_t - a J(w, x t) D_t)`, where `D_t = dX_{H'_q(t)}(x(t))`,
`(a, b) = dφ'_q (1, 0)` and `r` is the conformal scale of the chart: the end coefficient
`-J D_t` of the stationary end, read through `(a - b J)⁻¹ = (a + b J) / r²`. -/
private theorem floerLinearizationCoeff_positiveEndChart_apply_of_orbit (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1) {q : Puncture}
    (hHs : ∀ t, ContDiff ℝ 2 (H q t)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V} {x : ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hx : HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q ζ.2) (x ζ.2)) ζ.2)
    (hux : u ∘ positiveEndChart q =ᶠ[𝓝 ζ] fun ζ' ↦ x ζ'.2)
    (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V)) (v : V) :
    ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart q ζ) v =
      (positiveEndChartScale q ζ ^ 2)⁻¹ •
        ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 •
            fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q ζ.2)) (x ζ.2) v -
          (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • J (positiveEndChart q ζ) (x ζ.2)
            (fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q ζ.2)) (x ζ.2) v)) := by
  set w := positiveEndChart q ζ
  set D := fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q ζ.2)) (x ζ.2)
  have huw : u w = x ζ.2 := hux.eq_of_nhds
  have hr : 0 < positiveEndChartScale q ζ := positiveEndChartScale_pos q ζ
  -- Along the stationary end the slice defect vanishes, so the zeroth-order part of the end datum
  -- is `-J D`.
  have hd : fderiv ℝ (fun ζ' : ℝ × ℝ ↦ x ζ'.2) ζ (0, 1) =
      ω.hamiltonianVectorField (positiveEndHamiltonian H q ζ.2) (x ζ.2) := by
    have hcomp := hx.hasFDerivAt.comp ζ (hasFDerivAt_snd (𝕜 := ℝ) (p := ζ))
    rw [show (fun ζ' : ℝ × ℝ ↦ x ζ'.2) = x ∘ Prod.snd from rfl, hcomp.fderiv]
    simp
  have hCe : ω.floerLinearizationCoeff
      (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q) ζ v =
        -(J w (x ζ.2) (D v)) := by
    rw [ω.floerLinearizationCoeff_congr_of_eventuallyEq _ _ _ hux, floerLinearizationCoeff_apply,
      stdComplexLineImag_eq, hd, sub_self, map_zero, hamiltonianVectorField_const]
    simp [D, w]
  -- In the coordinate of `ℂ` this is `(a - b J) C(w) = -J D`; apply `a + b J`.
  have hrel := ω.floerLinearizationCoeff_comp_positiveEndChart_apply hH hHs hζ hu hfl v
  rw [hCe, huw] at hrel
  have h := (J w (x ζ.2)).smul_add_smul_apply_smul_sub_smul
    (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2
    (ω.floerLinearizationCoeff
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u w v)
  rw [← hrel, map_neg, AlmostComplexStructure.apply_apply, neg_neg,
    ← sq_positiveEndChartScale_eq_sq_add_sq, smul_neg] at h
  rw [eq_inv_smul_iff₀ (pow_pos hr 2).ne', ← h]
  abel

/-- **Two end structures along an orbit.** Let `u` be, near `ζ = (s, t)` with `s ≥ 2`, the orbit
`x` of the end Hamiltonian `H'_q` read in the positive end chart `φ'_q`, and let `u` solve at
`w = φ'_q(ζ)` the Floer equations of the pair-of-pants perturbation of period-one `C²` Hamiltonians
`H` for two structures `J` and `J'`. Then the coefficient fields on conformal jets of the
cylindrical weight of the two linearized operators satisfy, at `w`,

`2π ‖M_J(w) - M_{J'}(w)‖ ≤ (2π + ‖D_t‖) ‖J(w, x t) - J'(w, x t)‖`,

where `D_t = dX_{H'_q(t)}(x(t))` is the linearized Hamiltonian vector field along the orbit. -/
theorem mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_positiveEndChart_le_of_orbit
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    {q : Puncture} (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {x : ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1)
    (hx : HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q ζ.2) (x ζ.2)) ζ.2)
    (hux : u ∘ positiveEndChart q =ᶠ[𝓝 ζ] fun ζ' ↦ x ζ'.2)
    (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hfl' : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J' (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    2 * π * ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) -
      ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ)‖ ≤
      (2 * π + ‖fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q ζ.2)) (x ζ.2)‖) *
        ‖(J (positiveEndChart q ζ) (x ζ.2)).toLinearMap.toContinuousLinearMap -
          (J' (positiveEndChart q ζ) (x ζ.2)).toLinearMap.toContinuousLinearMap‖ := by
  set w := positiveEndChart q ζ
  set D := fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q ζ.2)) (x ζ.2)
  set a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1
  set r := positiveEndChartScale q ζ with hr_def
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  set ΔJ := (J w (x ζ.2)).toLinearMap.toContinuousLinearMap -
    (J' w (x ζ.2)).toLinearMap.toContinuousLinearMap
  set C := ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u w
  set C' := ω.floerLinearizationCoeff (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u w
  -- The two zeroth-order parts differ by `r⁻² a (J - J') D`, and `|a| ≤ r`.
  have ha : |a| ≤ r := abs_le_of_sq_le_sq (by
    nlinarith [sq_positiveEndChartScale_eq_sq_add_sq q ζ,
      sq_nonneg (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2]) hr.le
  have hC : r * ‖C - C'‖ ≤ ‖ΔJ‖ * ‖D‖ := by
    rw [← le_div_iff₀' hr]
    refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [sub_apply,
      floerLinearizationCoeff_positiveEndChart_apply_of_orbit ω hH hHs hζ hx hux hu hfl,
      floerLinearizationCoeff_positiveEndChart_apply_of_orbit ω hH hHs hζ hx hux hu hfl',
      ← smul_sub,
      show ∀ c d e : V, c - a • d - (c - a • e) = -(a • (d - e)) from fun _ _ _ ↦ by module,
      norm_smul, norm_neg, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hr]
    calc (r ^ 2)⁻¹ * (|a| * ‖J w (x ζ.2) (D v) - J' w (x ζ.2) (D v)‖)
        ≤ (r ^ 2)⁻¹ * (r * (‖ΔJ‖ * (‖D‖ * ‖v‖))) := by
          gcongr
          exact (ΔJ.le_opNorm _).trans (by gcongr; exact D.le_opNorm v)
      _ = ‖ΔJ‖ * ‖D‖ / r * ‖v‖ := by field_simp
  -- On conformal jets the principal parts differ by `J - J'`, the zeroth-order parts are scaled
  -- by `ρ^(-1/2) ≤ r / 2π`.
  have hρ : 2 * π * (√(cylindricalWeight w))⁻¹ ≤ r := by
    rw [hr_def, positiveEndChartScale_apply]
    gcongr
    exact inv_sqrt_cylindricalWeight_le_norm_sub_endCenter q
      (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ)
  have huw : u w = x ζ.2 := hux.eq_of_nhds
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def, huw]
  refine (mul_le_mul_of_nonneg_left (norm_firstOrderJetCoeff_sub_le _ _ _ _)
    (by positivity)).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  calc 2 * π * (‖ΔJ‖ + (√(cylindricalWeight w))⁻¹ * ‖C - C'‖)
        ≤ 2 * π * ‖ΔJ‖ + r * ‖C - C'‖ := by
          rw [mul_add, ← mul_assoc]
          gcongr
      _ ≤ 2 * π * ‖ΔJ‖ + ‖ΔJ‖ * ‖D‖ := by gcongr
      _ = (2 * π + ‖D‖) * ‖ΔJ‖ := by ring

/-- **Two members on an end.** For a family of data as in
`continuousOn_floerConformalSobolevOperator_of_endStructure_family`, at a point `φ'_q(ζ)` beyond the
height `max R 2 + 1` the coefficient fields on conformal jets of two members `p` and `p'` differ by
at most `(1 + ‖D_t‖ / 2π)` times the difference of their end structures at `x_q(t)`, where
`D_t = dX_{H'_q(t)}(x_q(t))`. -/
private theorem mul_norm_floerConformalJetCoeff_sub_le_of_endStructure
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    {P : Type*} {s : Set P} {Je : P → Puncture → ℝ → V → AlmostComplexStructure V}
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (p, positiveEndChart q ζ) = Je p q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {u : ℝ × ℝ → V} (hu : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ u z)
    (hux : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2)
    {p p' : P} (hp : p ∈ s) (hp' : p' ∈ s) (q : Puncture) {ζ : ℝ × ℝ}
    (hζ : max R 2 + 1 < ζ.1) :
    2 * π * ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (positiveEndChart q ζ) -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (p', z) y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (positiveEndChart q ζ)‖ ≤
      (2 * π + ‖fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q ζ.2))
          (x q ζ.2)‖) *
        ‖(Je p q ζ.2 (x q ζ.2)).toLinearMap.toContinuousLinearMap -
          (Je p' q ζ.2 (x q ζ.2)).toLinearMap.toContinuousLinearMap‖ := by
  have hRT : R ≤ max R 2 := le_max_left _ _
  have hζR : R < ζ.1 := by linarith
  have hzS : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith [le_max_right R 2])
  -- Read the perturbation as the pair-of-pants perturbation at the point, and compare along the
  -- orbit.
  obtain ⟨hKs', hKt'⟩ := hK q _ hzS (by rw [fst_positiveEndCoord_positiveEndChart]; exact hζR.le)
  rw [ω.floerConformalJetCoeff_congr_data _ u rfl
      (Ks' := fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (Kt' := fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
      hKs' hKt',
    ω.floerConformalJetCoeff_congr_data _ u rfl
      (Ks' := fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (Kt' := fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
      hKs' hKt', ← hJeq p hp q ζ hζR.le, ← hJeq p' hp' q ζ hζR.le]
  have hfl (p₁ : P) (hp₁ : p₁ ∈ s) :=
    (isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq ω hH
      hHs hx (J := fun z ↦ J (p₁, z)) (Je := Je p₁) (le_max_right R 2)
      (fun q ζ hζ ↦ hJeq p₁ hp₁ q ζ (hRT.trans hζ)) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) hu
      (fun q ζ hζ ↦ hux q ζ (hRT.trans hζ))).1 q _ hzS
      (by rw [fst_positiveEndCoord_positiveEndChart]; exact hζ.le)
  have hux' : u ∘ positiveEndChart q =ᶠ[𝓝 ζ] fun ζ' ↦ x q ζ'.2 := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζR] with ζ' hζ'
    exact hux q ζ' hζ'.le
  exact ω.mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_positiveEndChart_le_of_orbit
    hH (fun t ↦ (hHs q).comp (contDiff_const.prodMk contDiff_id)) (J := fun z ↦ J (p, z))
    (J' := fun z ↦ J (p', z)) (by linarith [le_max_right R 2]) (hx q ζ.2) hux' (hu _ hzS)
    (hfl p hp) (hfl p' hp')

/-- **Uniform closeness on the ends.** Under the hypotheses of
`continuousOn_floerConformalSobolevOperator_of_endStructure_family`, for every `ε > 0` and every
member `p ∈ s` near `lam ∈ s`, the coefficient fields on conformal jets of the members `p` and
`lam` are within `ε` of each other at every point of `S` off the truncation `S_T`,
`T = max R 2 + 1`. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_sub_le_of_endStructure
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    {P : Type*} [TopologicalSpace P] {s : Set P}
    {Je : P → Puncture → ℝ → V → AlmostComplexStructure V}
    (hJex : ∀ q, ContinuousOn
      (fun r : P × ℝ ↦ (Je r.1 q r.2 (x q r.2)).toLinearMap.toContinuousLinearMap) (s ×ˢ univ))
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (p, positiveEndChart q ζ) = Je p q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {u : ℝ × ℝ → V} (hu : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ u z)
    (hux : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2)
    {lam : P} (hlam : lam ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[s] lam, ∀ z ∈ thricePuncturedSphereReal,
      z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (max R 2 + 1) →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (lam, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ ε := by
  -- The linearized vector fields along the orbits are bounded over `t ∈ [0, 1]`.
  have hD (q : Puncture) : ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x q t)‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (ω.continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian (hHs q)
        (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt)).continuousOn
    exact ⟨|B|, abs_nonneg B, fun t ht ↦ (hB t ht).trans (le_abs_self B)⟩
  choose B hB0 hB using hD
  have hpos (q : Puncture) : 0 < 2 * π + B q := by linarith [hB0 q, pi_pos]
  -- The end structures along the orbits converge uniformly over `t ∈ [0, 1]`.
  have hclose (q : Puncture) : ∀ᶠ p in 𝓝[s] lam, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (Je p q t (x q t)).toLinearMap.toContinuousLinearMap
        (Je lam q t (x q t)).toLinearMap.toContinuousLinearMap < 2 * π * ε / (2 * π + B q) := by
    obtain ⟨v, hv, hvp⟩ := isCompact_Icc.mem_uniformity_of_prod
      (f := fun p t ↦ (Je p q t (x q t)).toLinearMap.toContinuousLinearMap)
      ((hJex q).mono (prod_mono subset_rfl (subset_univ _))) hlam (Metric.dist_mem_uniformity
        (div_pos (by positivity) (hpos q) : 0 < 2 * π * ε / (2 * π + B q)))
    filter_upwards [hv] with p hp t ht using hvp p hp t ht
  filter_upwards [eventually_all.2 hclose, self_mem_nhdsWithin] with p hp hps z hz hzK
  rcases subset_preimage_truncation_union_iUnion_image_positiveEndChart (max R 2 + 1) hz with
    hzT | hzT
  · exact absurd hzT hzK
  obtain ⟨q, ζ, ⟨hζ1, hζ2⟩, rfl⟩ := mem_iUnion.1 hzT
  have hcmp := mul_norm_floerConformalJetCoeff_sub_le_of_endStructure ω hH hHs hx hJeq hK hu hux
    hps hlam q hζ1
  have hdist := hp q ζ.2 (Ico_subset_Icc_self hζ2)
  rw [dist_eq_norm] at hdist
  refine le_of_mul_le_mul_left (hcmp.trans ?_) (by positivity : 0 < 2 * π)
  calc _ ≤ (2 * π + B q) * (2 * π * ε / (2 * π + B q)) := by
        gcongr
        · exact (hpos q).le
        · exact hB q ζ.2 (Ico_subset_Icc_self hζ2)
    _ = 2 * π * ε := by field_simp [(hpos q).ne']

/-- **Continuity of the pair-of-pants operators along a family of end structures.** Let
`(J_p, K_s, K_t)`, for `p` in a subset `s` of a normed space `P`, be a family of Floer data on `S`
whose perturbation is fixed and equal to the pair-of-pants perturbation of period-one `C²`
Hamiltonians `H` beyond the height `R` of every end, and whose structures there are, in the
positive end chart `φ'_q`, structures `J_{p,q}(t)` of the end coordinate, `C¹` in `t` and the
point. Let `u` be `C¹` on `S`, with `u ∘ φ'_q` a one-periodic orbit `x_q` of the end Hamiltonian
`H'_q` beyond `R`, and let the structures be `C¹` jointly in the parameter, the domain point and
the target point along the graph of `u`, and the data `C²` along it. If the end structures along
the orbits, `(p, t) ↦ J_{p,q}(t)(x_q(t))`, are continuous on `s × ℝ`, then the realizations
`D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operators of the members depend
continuously on `p ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_of_endStructure_family (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {Je : P → Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ p ∈ s, ∀ q,
      ContDiff ℝ 1 fun r : ℝ × V ↦ (Je p q r.1 r.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, ContinuousOn
      (fun r : P × ℝ ↦ (Je r.1 q r.2 (x q r.2)).toLinearMap.toContinuousLinearMap) (s ×ˢ univ))
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (p, positiveEndChart q ζ) = Je p q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun r : (P × (ℝ × ℝ)) × V ↦ (J r.1 r.2).toLinearMap.toContinuousLinearMap) ((p, z), u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hux : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2) :
    ContinuousOn (fun p ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u) s := by
  set S := thricePuncturedSphereReal
  set T := max R 2
  have hRT : R ≤ T := le_max_left _ _
  have hud (z : ℝ × ℝ) (hz : z ∈ S) : DifferentiableAt ℝ u z :=
    (hu z hz).differentiableAt one_ne_zero
  -- Every member has an essentially bounded coefficient field.
  have hM (p : P) (hp : p ∈ s) : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
      (volume.restrict S) := by
    obtain ⟨hF, hux', hδ⟩ :=
      isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq ω hH
        hHs hx (J := fun z ↦ J (p, z)) (Je := Je p) (le_max_right R 2)
        (fun q ζ hζ ↦ hJeq p hp q ζ (hRT.trans hζ)) (fun q z hz hzT ↦ hK q z hz (hRT.trans hzT))
        hud (fun q ζ hζ ↦ hux q ζ (hRT.trans hζ))
    exact ω.memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn hH hHs
      (fun q ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt).continuousOn)
      (hJe p hp) (J := fun z ↦ J (p, z)) (R₁ := T + 1)
      (fun q ζ hζ ↦ hJeq p hp q ζ (by linarith)) (fun q z hz hzT ↦ hK q z hz (by linarith))
      (fun z hz ↦ (hJ p hp z hz).comp_prodMap_prodMk_right) hKs hKt hu hF hux' hδ
  simp only [floerConformalSobolevOperator_def]
  refine (continuousOn_jetOperator hM fun lam hlam ↦ ?_).clm_comp continuousOn_const
  -- On the compact truncation `S_{T+1}` the coefficient fields are jointly continuous in `(p, z)`;
  -- far out on each end they are uniformly close.
  refine tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le (μ := volume)
    (M := fun p ↦ ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u)
    isOpen_thricePuncturedSphereReal.measurableSet (isCompact_preimage_truncation (T + 1)) hlam
    (eventually_nhdsWithin_of_forall fun p hp ↦ (hM p hp).aestronglyMeasurable)
    (fun z hzK ↦ ?_) fun ε hε ↦
      eventually_forall_norm_floerConformalJetCoeff_sub_le_of_endStructure ω hH hHs hx hJex hJeq
        hK hud hux hlam hε
  have hz := preimage_truncation_subset_thricePuncturedSphereReal (T + 1) hzK
  exact continuousAt_floerConformalJetCoeff_family ω (u := fun _ ↦ u) (p := (lam, z))
    (J := fun p y ↦ (J p y).toLinearMap.toContinuousLinearMap) (Ks := fun r ↦ Ks r.2)
    (Kt := fun r ↦ Kt r.2) (hJ lam hlam z hz)
    ((hKs z hz).comp ((lam, z), u z) (contDiffAt_fst.snd.prodMk contDiffAt_snd))
    ((hKt z hz).comp ((lam, z), u z) (contDiffAt_fst.snd.prodMk contDiffAt_snd))
    ((hu z hz).comp _ contDiffAt_snd)
    (isWeight_cylindricalWeight.continuousOn.continuousAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz))
    (isWeight_cylindricalWeight.pos _ hz)

/-- **The Fredholm property and the index of the pair-of-pants operator along a family of end
structures.** Let `(J_μ, K_s, K_t)`, for `μ` in a preconnected set `P` of real parameters, be a
family of Floer data on `S` as in
`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_of_endStructure_family`, along a
map `u` whose ends are the one-periodic orbits `x_q` beyond the height `R`. Suppose that the orbits
are nondegenerate, that the end Hamiltonians have globally Lipschitz suspended vector fields, and
that the structures of every member are compatible with `ω` along `u` and along the orbits. If the
operator of the member `μ₀` is Fredholm, then so is that of every member `μ₁ ∈ P`, with the same
index. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_of_endStructure_family
    (ω : SymplecticForm V) {P : Set ℝ} (hP : IsPreconnected P) {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P)
    (hμ₁ : μ₁ ∈ P) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : ℝ → Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ μ ∈ P, ∀ q,
      ContDiff ℝ 1 fun r : ℝ × V ↦ (Je μ q r.1 r.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, ContinuousOn
      (fun r : ℝ × ℝ ↦ (Je r.1 q r.2 (x q r.2)).toLinearMap.toContinuousLinearMap) (P ×ˢ univ))
    (hJexc : ∀ μ ∈ P, ∀ q t, ω.Compatible (Je μ q t (x q t)))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ μ ∈ P, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (μ, positiveEndChart q ζ) = Je μ q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ μ ∈ P, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun r : (ℝ × (ℝ × ℝ)) × V ↦ (J r.1 r.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ μ ∈ P, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J (μ, z) (u z)))
    (hux : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2)
    (h : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (μ₀, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (μ₁, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J (μ₁, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J (μ₀, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  set S := thricePuncturedSphereReal
  set T := max R 2
  have hRT : R ≤ T := le_max_left _ _
  -- The end hypotheses of the semi-Fredholm theory hold for every member.
  have hend (μ : ℝ) (hμ : μ ∈ P) :=
    isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq ω hH
      hHs hx (J := fun z ↦ J (μ, z)) (Je := Je μ) (le_max_right R 2)
      (fun q ζ hζ ↦ hJeq μ hμ q ζ (hRT.trans hζ)) (fun q z hz hzT ↦ hK q z hz (hRT.trans hzT))
      (fun z hz ↦ (hu z hz).differentiableAt one_ne_zero)
      (fun q ζ hζ ↦ hux q ζ (hRT.trans hζ))
  set D : ℝ → H1 V S cylindricalWeight →L[ℝ] Lp V 2 (volume.restrict S) := fun μ ↦
    ω.floerConformalSobolevOperator S cylindricalWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have hker (μ : ℝ) (hμ : μ ∈ P) : FiniteDimensional ℝ (D μ).ker :=
    ω.finiteDimensional_ker_floerConformalSobolevOperator_pairOfPants hH hHs hX hx hnd (hJe μ hμ)
      (hJexc μ hμ) (J := fun z ↦ J (μ, z)) (R₁ := T + 1)
      (fun q ζ hζ ↦ hJeq μ hμ q ζ (by linarith)) (fun q z hz hzT ↦ hK q z hz (by linarith))
      (fun z hz ↦ (hJ μ hμ z hz).comp_prodMap_prodMk_right) hKs hKt hu (hc μ hμ)
      (hend μ hμ).1 (hend μ hμ).2.1 (hend μ hμ).2.2
  have hrange (μ : ℝ) (hμ : μ ∈ P) : IsClosed ((D μ).range : Set (Lp V 2 (volume.restrict S))) :=
    ω.isClosed_range_floerConformalSobolevOperator_pairOfPants hH hHs hX hx hnd (hJe μ hμ)
      (hJexc μ hμ) (J := fun z ↦ J (μ, z)) (R₁ := T + 1)
      (fun q ζ hζ ↦ hJeq μ hμ q ζ (by linarith)) (fun q z hz hzT ↦ hK q z hz (by linarith))
      (fun z hz ↦ (hJ μ hμ z hz).comp_prodMap_prodMk_right) hKs hKt hu (hc μ hμ)
      (hend μ hμ).1 (hend μ hμ).2.1 (hend μ hμ).2.2
  -- The operators depend continuously on `μ`, so the Fredholm property and the index are
  -- constant on `P`.
  have hD : ContinuousOn D P :=
    ω.continuousOn_floerConformalSobolevOperator_of_endStructure_family hH hHs hx hJe hJex hJeq hK
      hJ hKs hKt hu hux
  have hFred (μ : ℝ) (hμ : μ ∈ P) : (D μ).IsFredholm :=
    hD.isFredholm_of_isPreconnected hker hrange hP hμ₀ h hμ
  exact ⟨hFred μ₁ hμ₁, hD.index_eq_of_isPreconnected hFred hP hμ₁ hμ₀⟩

end TauCeti.SymplecticForm
