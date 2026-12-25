/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder.EndStructure
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.End.Orbit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Fredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.InputEnd.Kernel
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Kernel
import TauCeti.Geometry.Symplectic.Floer.Translation.Stationary
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The index on spheres with moving input ends, for converging ends and any end structures

A sphere with moving input ends has input ends with centers `c i` and nonzero scales `a i`,
indexed by a finite type `ι`, and an output end at `∞`; it is the plane minus the centers,
`U = ℂ ∖ {c i}`, with the Hamiltonian perturbation
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. The input end `i` is read in the chart
`ψ_i = realChart (z ↦ c i + a i φ₀(z))` and the output end in the positive end chart `φ'_∞`.

Two index formulas on these spheres are already known. One,
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_of_movingEnds_of_exp`, is for maps
converging exponentially to the orbits but only for the complex structure `i`. The other,
`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure`, allows any
structures but only maps whose ends are exactly the orbits. This file covers converging maps and
any structures together, in the namespace `TauCeti.SymplecticForm`. Here `F` is a
finite-dimensional complex inner product space of complex dimension `n`, and `ω = Im ⟪·, ·⟫`.

* **The index formula.** Let `(J, K_s, K_t)` be data with `J` taming `ω` that, beyond the height
  `R` of every end, are `C¹` families of compatible structures `J_e i (t)` and `J_out (t)` and the
  perturbation `puncturedSpherePerturbation c a H Hout`. Let `u` be a map along which `J` is
  compatible with `ω`, which solves the Floer equation there and converges exponentially in `C¹`
  to nondegenerate orbits `y i` and `y_∞`. If the realization `D_u : W^{1,2}_0(U, F) → L²(U, F)`
  of the linearized operator is Fredholm, its index is
  `∑ i, CZ(H i, y i) + CZ(-Hout(-·), y_∞) - (|ι| - 1) n`
  (`index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure_of_exp`).
* **The Fredholm property.** At the height `2`, for `C³` structures, a `C⁴` perturbation and a
  `C³` map, `D_u` is Fredholm
  (`isFredholm_floerConformalSobolevOperator_of_movingEnds`), so it is Fredholm with the index above
  (`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure_of_exp`).

The proof closes the ends one at a time. On the end `e` it glues the stationary cylinder over the
orbit of `e` into the map along a long neck. The operator along that cylinder is invertible
(`floerOperator_eq_zero_and_exists_norm_floerJetCoeff_le_and_isInvertible_floerSobolevOperator`),
so by the additivity of the index under gluing
(`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueAffineEnd_of_movingEnds`,
`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_movingEnds`), the
glued operator is Fredholm with the same index. The glued map is still `C¹`, compatible, a Floer
solution far out and exponentially converging on every end, and is the orbit far out on the ends
closed so far. Once every end is closed, the index is the one for exact ends.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the operators of punctured spheres in terms of the
  Conley–Zehnder indices of their ends, computed by gluing, and the associativity of the
  pair-of-pants product through families of four-punctured spheres.
* D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Chapter 10 and Appendix C, on gluing and on the Fredholm index of
  Cauchy–Riemann operators.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

attribute [local instance] InnerProductSpace.complexToReal

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-! ### The ends, indexed by `Option ι` -/

/-- The datum of the end `e` of a sphere with moving input ends, read in its chart
`movingEndChart c a e`: the datum `X i` of the input end `i`, and `Xout` on the output end. -/
private def endDatum {X : Type*} (Xin : ι → X) (Xout : X) : Option ι → X
  | none => Xout
  | some i => Xin i

/-- The covector field `v ↦ Re v · K_s(w, y) + Im v · K_t(w, y)` with components `(K_s, K_t)`,
the form of the perturbation taken by the gluing theorems at an input end. -/
private def perturbationOfComponents {X : Type*} (Ks Kt : ℝ × ℝ → X → ℝ) (w : ℂ) (y : X) :
    ℂ →L[ℝ] ℝ :=
  Ks (equivRealProdCLM w) y • reCLM + Kt (equivRealProdCLM w) y • imCLM

private theorem perturbationOfComponents_one {X : Type*} (Ks Kt : ℝ × ℝ → X → ℝ) :
    (fun z y ↦ perturbationOfComponents Ks Kt (equivRealProdCLM.symm z) y 1) = Ks := by
  funext z y
  simp [perturbationOfComponents]

private theorem perturbationOfComponents_I {X : Type*} (Ks Kt : ℝ × ℝ → X → ℝ) :
    (fun z y ↦ perturbationOfComponents Ks Kt (equivRealProdCLM.symm z) y I) = Kt := by
  funext z y
  simp [perturbationOfComponents]

/-- A covector field on `ℂ` is determined by its components: if `K_s(w, y) = L 1` and
`K_t(w, y) = L i`, the covector of components `(K_s, K_t)` at `(w, y)` is `L`. -/
private theorem perturbationOfComponents_eq {X : Type*} {Ks Kt : ℝ × ℝ → X → ℝ} {w : ℂ} {y : X}
    {L : ℂ →L[ℝ] ℝ} (hs : Ks (equivRealProdCLM w) y = L 1) (ht : Kt (equivRealProdCLM w) y = L I) :
    perturbationOfComponents Ks Kt w y = L := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = v.re • (1 : ℂ) + v.im • I := by simp
  rw [perturbationOfComponents, hs, ht]
  conv_rhs => rw [hv, map_add, map_smul, map_smul]
  simp [mul_comm]

/-- **The input end datum in angular form.** If `(K_s, K_t)` are the components of the datum
`puncturedSpherePerturbation c a H Hout` beyond the height `R` of the input end `i`, then beyond the
height `T₀ > max R 2` of the end `0` of the pair of pants, the covector of components `(K_s, K_t)`
moved by `w ↦ c i + a i w` is `H i(t(w))` times the angular form of the end `0`: the form taken by
the gluing theorems at an input end. -/
private theorem perturbationOfComponents_add_mul_comp_mul {X : Type*} {H : ι → ℝ → X → ℝ}
    {Hout : ℝ → X → ℝ} (hH : ∀ i, Periodic (H i) 1) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {Ks Kt : ℝ × ℝ → X → ℝ} {R T₀ : ℝ}
    (hT₀ : max R 2 < T₀)
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (i : ι) (w : ℂ) (y : X) (hw : T₀ ≤ zero.endSign * (zero.endCoord w).re) :
    (perturbationOfComponents Ks Kt (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
      H i (zero.endCoord w).im y • zero.endAngularForm w := by
  have hR := le_max_left R 2
  have h2 := le_max_right R 2
  refine comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_zero (T₀ := T₀) (fun z x v hz ↦ ?_)
    (by linarith) le_rfl hw y
  -- On the end the covector is the datum of the input end `i`.
  obtain ⟨hs, ht⟩ := hK i (equivRealProdCLM z) (by simp; linarith)
  rw [TauCeti.Complex.realChart_equivRealProdCLM, ContinuousLinearEquiv.symm_apply_apply] at hs ht
  rw [perturbationOfComponents_eq (congrFun hs x) (congrFun ht x)]
  exact puncturedSpherePerturbation_cylindricalEndLift hsep hout (hH i) (ha i) (by linarith) x v

/-- **On the output end the datum is a pair-of-pants datum.** Beyond the height `2` of the end `∞`,
the datum of a sphere with moving input ends is the pair-of-pants datum whose only nonzero
Hamiltonian is the output Hamiltonian `Hout`, at the end `∞`. -/
private theorem puncturedSpherePerturbation_eq_pairOfPantsPerturbation_single_inf
    {X : Type*} {H : ι → ℝ → X → ℝ} {Hout : ℝ → X → ℝ} (hHout : Periodic Hout 1)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {w : ℂ}
    (hw : 2 ≤ inf.endSign * (inf.endCoord w).re) :
    puncturedSpherePerturbation c a H Hout w = pairOfPantsPerturbation (Pi.single inf Hout) w := by
  funext y
  rw [pairOfPantsPerturbation_eq_smul_endAngularForm hw, Pi.single_eq_same,
    ← comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_inf
      (K := puncturedSpherePerturbation c a H Hout)
      (fun _ x v hz ↦ puncturedSpherePerturbation_cylindricalEndLift_inf hout hHout hz x v)
      two_pos le_rfl hw y]
  ext v
  simp

/-! ### Closing the ends by gluing stationary cylinders -/

section Closing

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- A map `u` converges on the end `e`, read in its chart `ψ_e = movingEndChart c a e`, to the loop
`x` in `C¹` at an exponential rate, for the end Hamiltonian `G`: `‖u(ψ_e(s, t)) - x(t)‖` and the
distance from `d(u ∘ ψ_e)(s, t)` to the derivative `(σ, τ) ↦ τ X_{G(t)}(x(t))` of the stationary
cylinder are at most `C e^{-κ s}` for `t ∈ [0, 1]` and all large `s`. -/
private def ConvergesExpAt (c a : ι → ℂ) (G : ℝ → F → ℝ) (e : Option ι) (x : ℝ → F)
    (u : ℝ × ℝ → F) : Prop :=
  ∃ C κ : ℝ, 0 < κ ∧
    (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ movingEndChart c a e) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s))) ∧
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a e) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((imInnerSymplecticForm F).hamiltonianVectorField (G t) (x t))‖ ≤
          C * Real.exp (-(κ * s))

omit [Fintype ι] in
/-- **Convergence only depends on the germs far out on the end.** If `w'` agrees with `w` near
every point `ψ_e(s, t)` with `s > S` of the end `e`, and `w` converges exponentially on that end,
so does `w'`. -/
private theorem ConvergesExpAt.congr {G : ℝ → F → ℝ} {e : Option ι} {x : ℝ → F}
    {w w' : ℝ × ℝ → F} (hexp : ConvergesExpAt c a G e x w) {S : ℝ}
    (heq : ∀ ζ : ℝ × ℝ, S < ζ.1 → w' =ᶠ[𝓝 (movingEndChart c a e ζ)] w) :
    ConvergesExpAt c a G e x w' := by
  have hcomp (ζ : ℝ × ℝ) (hζ : S < ζ.1) :
      w' ∘ movingEndChart c a e =ᶠ[𝓝 ζ] w ∘ movingEndChart c a e :=
    (heq ζ hζ).comp_tendsto ((contDiff_movingEndChart c a e (n := 0)).continuous.tendsto ζ)
  obtain ⟨C, κ, hκ, h₁, h₂⟩ := hexp
  refine ⟨C, κ, hκ, ?_, ?_⟩
  · filter_upwards [h₁, eventually_gt_atTop S] with s hs hsS t ht
    rw [(hcomp (s, t) hsS).eq_of_nhds]
    exact hs t ht
  · filter_upwards [h₂, eventually_gt_atTop S] with s hs hsS t ht
    rw [(hcomp (s, t) hsS).fderiv_eq]
    exact hs t ht

omit [Fintype ι] in
/-- **An end that is an orbit converges.** If `w ∘ ψ_e` is the stationary cylinder over an orbit
`x` of `G` beyond the height `S`, then `w` converges exponentially to `x` on the end `e`. -/
private theorem convergesExpAt_of_eq_orbit {G : ℝ → F → ℝ} {e : Option ι} {x : ℝ → F}
    (hx : ∀ t, HasDerivAt x ((imInnerSymplecticForm F).hamiltonianVectorField (G t) (x t)) t)
    {w : ℝ × ℝ → F} {S : ℝ}
    (hw : ∀ ζ : ℝ × ℝ, S < ζ.1 → w (movingEndChart c a e ζ) = x ζ.2) :
    ConvergesExpAt c a G e x w := by
  refine ⟨0, 1, one_pos, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop S] with s hs t _
    rw [Function.comp_apply, hw (s, t) hs]
    simp
  · filter_upwards [eventually_gt_atTop S] with s hs t _
    have heq : w ∘ movingEndChart c a e =ᶠ[𝓝 (s, t)] fun ζ : ℝ × ℝ ↦ x ζ.2 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (s, t) ∈ {ζ : ℝ × ℝ | S < ζ.1} from hs)] with ζ hζ using hw ζ hζ
    rw [heq.fderiv_eq, ((hx t).hasFDerivAt_comp_snd (z := (s, t))).fderiv]
    simp

/-- **An end that is an orbit solves the Floer equation.** If `(K_s, K_t)` is the datum of a sphere
with moving input ends beyond the height `R` of every end, and `w ∘ ψ_e` is the orbit of the end
`e` beyond `S ≥ R`, then `w` solves the Floer equation of `(J, K_s, K_t)` at every point `ψ_e ζ`
with `ζ.1 > max S 2` at which it is differentiable. -/
private theorem isComplexLinearMap_of_eq_endDatum {H : ι → ℝ → F → ℝ} {Hout : ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (J : ℝ × ℝ → F → AlmostComplexStructure F) {Ks Kt : ℝ × ℝ → F → ℝ} {R : ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    (e : Option ι) {w : ℝ × ℝ → F} {S : ℝ} (hRS : R ≤ S)
    (hw : ∀ ζ : ℝ × ℝ, S < ζ.1 → w (movingEndChart c a e ζ) = endDatum y yout e ζ.2)
    {ζ : ℝ × ℝ} (hζ : max S 2 < ζ.1) (hd : DifferentiableAt ℝ w (movingEndChart c a e ζ)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a e ζ) (w (movingEndChart c a e ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt w (movingEndChart c a e ζ) :
        ℝ × ℝ →ₗ[ℝ] F) := by
  cases e with
  | none =>
    rw [movingEndChart_none] at hw hd ⊢
    exact (imInnerSymplecticForm F).isComplexLinearMap_perturbedFDeriv_positiveEndChart_inf_of_orbit
      hH hHs hHout hHouts ha hout hyout J (fun ζ hζ ↦ hKout ζ (by linarith)) hw hζ hd
  | some i =>
    rw [movingEndChart_some] at hw hd ⊢
    exact (imInnerSymplecticForm F).isComplexLinearMap_perturbedFDeriv_realChart_of_orbit hH hHs
      hHout hHouts ha hsep hout (hy i) J (fun ζ hζ ↦ hK i ζ (by linarith)) hw hζ hd

omit [Fintype ι] in
/-- Beyond the height `1` of an end `e'`, a point lies at most at the height `1` of every other end
`e`, and in the plane minus the centers. -/
private theorem movingEndCoord_movingEndChart_le_one_and_mem (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {e e' : Option ι} (he : e' ≠ e)
    {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) :
    movingEndCoord c a e (movingEndChart c a e' ζ) ≤ 1 ∧
      movingEndChart c a e' ζ ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} :=
  ⟨movingEndCoord_le_one_of_ne hsep hout he
    (by rwa [movingEndCoord_movingEndChart fun i _ ↦ ha i]),
    movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hζ⟩

/-- **The invariant of the closing of the ends.** The map `w` is `C¹` off the centers, `J` is
compatible with `ω` along it, it solves the Floer equation of `(J, K_s, K_t)` beyond the height `T`
of every end and converges there exponentially to the orbits `y i` and `y_out`, it is the orbit
beyond `T` on the ends `e ∈ P`, and the linearized operator along it is Fredholm of index `n`. -/
private structure IsClosing (c a : ι → ℂ) (H : ι → ℝ → F → ℝ) (Hout : ℝ → F → ℝ) (y : ι → ℝ → F)
    (yout : ℝ → F) (J : ℝ × ℝ → F → AlmostComplexStructure F) (Ks Kt : ℝ × ℝ → F → ℝ) (n : ℤ)
    (P : Set (Option ι)) (T : ℝ) (w : ℝ × ℝ → F) : Prop where
  contDiffOn : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
  compatible : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i},
    (imInnerSymplecticForm F).Compatible (J z (w z))
  floer : ∀ e (ζ : ℝ × ℝ), T < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    (J (movingEndChart c a e ζ) (w (movingEndChart c a e ζ)))
    ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt w (movingEndChart c a e ζ) :
      ℝ × ℝ →ₗ[ℝ] F)
  convergesExpAt : ∀ e, ConvergesExpAt c a (endDatum H (fun t y ↦ -Hout (-t) y) e) e
    (endDatum y yout e) w
  orbit : ∀ e ∈ P, ∀ ζ : ℝ × ℝ, T < ζ.1 → w (movingEndChart c a e ζ) = endDatum y yout e ζ.2
  isFredholm : ((imInnerSymplecticForm F).floerConformalSobolevOperator
    {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
    (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w).IsFredholm
  index : ((imInnerSymplecticForm F).floerConformalSobolevOperator
    {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
    (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w).index = n

/-- **Gluing an orbit into one end keeps the closing invariant.** Let `w` satisfy the closing
invariant for the ends `P` beyond the height `T > max R 2`. Let `w'` be `C¹`, the orbit of `e`
beyond the height `R' + 1` of the end `e`, and equal to `w` near the points of height less than
`R' - 1` on `e`, for some `R' ≥ T + 2`, and let the operator along `w'` be Fredholm with the index
of the one along `w`. Then `w'` satisfies the closing invariant for the ends `insert e P` beyond the
height `R' + 2`. -/
private theorem IsClosing.glue {H : ι → ℝ → F → ℝ} {Hout : ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ι → ℝ → F → AlmostComplexStructure F}
    {Jout : ℝ → F → AlmostComplexStructure F} {R : ℝ}
    (hJeq : ∀ e (ζ : ℝ × ℝ), R < ζ.1 → J (movingEndChart c a e ζ) = endDatum Je Jout e ζ.2)
    (hJec : ∀ e t x, (imInnerSymplecticForm F).Compatible (endDatum Je Jout e t x))
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    {n : ℤ} {P : Set (Option ι)} {w w' : ℝ × ℝ → F} {T R' : ℝ} (hT : max R 2 < T)
    (hR' : T + 2 ≤ R') (e : Option ι) (h : IsClosing c a H Hout y yout J Ks Kt n P T w)
    (hw' : ContDiffOn ℝ 1 w' {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (horb : ∀ ζ : ℝ × ℝ, R' + 1 ≤ ζ.1 → w' (movingEndChart c a e ζ) = endDatum y yout e ζ.2)
    (heq : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i},
      movingEndCoord c a e z < R' - 1 → w' =ᶠ[𝓝 z] w)
    (hD : ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w').IsFredholm)
    (hind : ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w').index =
      ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w).index) :
    IsClosing c a H Hout y yout J Ks Kt n (insert e P) (R' + 2) w' := by
  have hR2 := le_max_right R 2
  have hRT := le_max_left R 2
  -- Far out on another end `e'`, the map `w'` is `w` near every point.
  have hfar {e' : Option ι} (he : e' ≠ e) {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) :
      w' =ᶠ[𝓝 (movingEndChart c a e' ζ)] w :=
    heq _ (movingEndCoord_movingEndChart_le_one_and_mem ha hsep hout he hζ).2
      ((movingEndCoord_movingEndChart_le_one_and_mem ha hsep hout he hζ).1.trans_lt
        (by linarith))
  refine ⟨hw', fun z hz ↦ ?_, fun e' ζ hζ ↦ ?_, fun e' ↦ ?_, fun e' he' ζ hζ ↦ ?_, hD,
    hind.trans h.index⟩
  · -- Where `w'` leaves `w`, the structure is the compatible end structure of `e`.
    by_cases hlt : movingEndCoord c a e z < R' - 1
    · rw [(heq z hz hlt).eq_of_nhds]
      exact h.compatible z hz
    · obtain ⟨ζ, hζ, rfl⟩ := exists_movingEndChart_eq (c := c) (a := a) (e := e) (z := z)
        (by linarith)
      rw [hJeq e ζ (by linarith)]
      exact hJec e _ _
  · by_cases he : e' = e
    · -- Beyond the neck of the end `e` the map `w'` is the orbit.
      subst he
      have hz := movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout
        (show 1 < ζ.1 by linarith) (e := e')
      exact isComplexLinearMap_of_eq_endDatum hH hHs hHout hHouts ha hsep hout hy hyout J hK
        hKout e' (S := R' + 1) (by linarith) (fun ζ hζ ↦ horb ζ hζ.le)
        (max_lt (by linarith) (by linarith))
        ((hw'.differentiableOn one_ne_zero _ hz).differentiableAt
          ((isOpen_movingEndsDomain c).mem_nhds hz))
    · have hw := hfar he (show 1 < ζ.1 by linarith)
      rw [hw.eq_of_nhds, (imInnerSymplecticForm F).perturbedFDeriv_congr_of_eventuallyEq Ks Kt hw]
      exact h.floer e' ζ (by linarith)
  · by_cases he : e' = e
    · subst he
      exact convergesExpAt_of_eq_orbit (by cases e' <;> simp only [endDatum] <;> first
        | exact hyout | exact hy _) (S := R' + 1) fun ζ hζ ↦ horb ζ hζ.le
    · exact (h.convergesExpAt e').congr fun ζ hζ ↦ hfar he hζ
  · by_cases he : e' = e
    · subst he
      exact horb ζ (by linarith)
    · rw [(hfar he (show 1 < ζ.1 by linarith)).eq_of_nhds]
      exact h.orbit e' ((Set.mem_insert_iff.1 he').resolve_left he) ζ (by linarith)

/-- **The coefficients along a converging map are bounded.** For data agreeing with end structures
and the datum of a sphere with moving input ends beyond the height `R`, and a map `w`, `C¹` off the
centers, which solves the Floer equation beyond the height `T ≥ R` of every end and converges
there exponentially to the orbits, the coefficient field of the linearized operator along `w` is
essentially bounded. -/
private theorem memLp_floerConformalJetCoeff_of_convergesExpAt {H : ι → ℝ → F → ℝ}
    {Hout : ℝ → F → ℝ} (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ι → ℝ → F → AlmostComplexStructure F}
    {Jout : ℝ → F → AlmostComplexStructure F}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJout : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {R : ℝ} (hJeq : ∀ e (ζ : ℝ × ℝ), R < ζ.1 → J (movingEndChart c a e ζ) = endDatum Je Jout e ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x,
      ContDiffAt ℝ 2 (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x,
      ContDiffAt ℝ 2 (uncurry Kt) (z, x))
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    {w : ℝ × ℝ → F} {T : ℝ} (hRT : R ≤ T)
    (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ e (ζ : ℝ × ℝ), T < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a e ζ) (w (movingEndChart c a e ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt w (movingEndChart c a e ζ) :
        ℝ × ℝ →ₗ[ℝ] F))
    (hexp : ∀ e, ConvergesExpAt c a (endDatum H (fun t y ↦ -Hout (-t) y) e) e
      (endDatum y yout e) w) :
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) := by
  -- Exponential convergence makes the loops converge, with slice defects tending to zero.
  unfold ConvergesExpAt at hexp
  choose C κ hκ h₁ h₂ using hexp
  have hin (i : ι) := tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le
    ((imInnerSymplecticForm F).contDiff_hamiltonianVectorField_uncurry (n := 1) (hHs i)).continuous
    (hy i) (tendsto_const_mul_exp_neg_mul_atTop (C (some i)) (hκ (some i))) (h₁ (some i))
    (h₂ (some i))
  have hinf := tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le
    ((imInnerSymplecticForm F).contDiff_hamiltonianVectorField_uncurry (n := 1)
      hHouts.uncurry_neg_comp_neg).continuous
    hyout (tendsto_const_mul_exp_neg_mul_atTop (C none) (hκ none)) (h₁ none) (h₂ none)
  simp only [movingEndChart_some] at hin
  rw [movingEndChart_none] at hinf
  exact (imInnerSymplecticForm F).memLp_floerConformalJetCoeff_of_movingEnds hH hHs hHout hHouts
    ha hsep hout
    (fun i ↦ (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt).continuousOn)
    hJe (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt).continuousOn hJout (R₁ := T)
    (fun i ζ hζ ↦ by
      simpa only [movingEndChart_some, endDatum] using hJeq (some i) ζ (by linarith))
    (fun ζ hζ ↦ by simpa only [movingEndChart_none, endDatum] using hJeq none ζ (by linarith))
    (fun i ζ hζ ↦ hK i ζ (by linarith)) (fun ζ hζ ↦ hKout ζ (by linarith))
    (fun z hz ↦ hJ z hz (w z)) (fun z hz ↦ hKs z hz (w z)) (fun z hz ↦ hKt z hz (w z))
    (fun z hz ↦ hw.contDiffAt ((isOpen_movingEndsDomain c).mem_nhds hz))
    (fun i ζ hζ ↦ by simpa only [movingEndChart_some] using hF (some i) ζ hζ)
    (fun ζ hζ ↦ by simpa only [movingEndChart_none] using hF none ζ hζ) (fun i ↦ (hin i).1)
    (fun i ↦ (hin i).2) hinf.1 hinf.2

/-- **Gluing a stationary cylinder into an input end keeps the index.** Let `w` be `C¹` off the
centers, solve the Floer equation beyond the height `T > max R 2` of the input end `i`, where the
data are the end structures `J_e i (t)` and the datum of the sphere, and converge there
exponentially to the nondegenerate orbit `y i`. If the operator along `w` is Fredholm, then for
every large `R'` so is the operator along `w` with the stationary cylinder over `y i` glued into the
input end `i` along a neck of length `R'`, with the same index. -/
private theorem eventually_isFredholm_and_index_preglueAffineEnd_orbit {H : ι → ℝ → F → ℝ}
    {Hout : ℝ → F → ℝ} (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i)))
    {Λ : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hyp : ∀ i, Periodic (y i) 1)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    {Je : ι → ℝ → F → AlmostComplexStructure F}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ i t x, (imInnerSymplecticForm F).Compatible (Je i t x))
    (hJx : ∀ i, ContDiff ℝ 2 fun t ↦ (Je i t (y i t)).toLinearMap.toContinuousLinearMap) {R : ℝ}
    (hJeq : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x,
      ContDiffAt ℝ 2 (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x,
      ContDiffAt ℝ 2 (uncurry Kt) (z, x))
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (i : ι) {w : ℝ × ℝ → F} {T : ℝ} (hT : max R 2 < T)
    (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a (some i) ζ) (w (movingEndChart c a (some i) ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt w (movingEndChart c a (some i) ζ) :
        ℝ × ℝ →ₗ[ℝ] F))
    (hexp : ConvergesExpAt c a (H i) (some i) (y i) w)
    (hM : MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}))
    (hDw : ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w).IsFredholm) :
    ∀ᶠ R' in atTop,
      ((imInnerSymplecticForm F).floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueAffineEnd (c i) (a i) zero (y i) w (fun ζ : ℝ × ℝ ↦ y i ζ.2) R')).IsFredholm ∧
      ((imInnerSymplecticForm F).floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueAffineEnd (c i) (a i) zero (y i) w (fun ζ : ℝ × ℝ ↦ y i ζ.2) R')).index =
      ((imInnerSymplecticForm F).floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w).index := by
  have hR2 := le_max_right R 2
  have hRT := le_max_left R 2
  have hv : ContDiff ℝ 1 (fun ζ : ℝ × ℝ ↦ y i ζ.2) :=
    ((contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) (hHs i) (hy i)).of_le
      (by norm_num)).comp contDiff_snd
  -- The end structures have period one, and the stationary cylinder over `y i` has an invertible
  -- linearized operator.
  have hJep : Periodic (Je i) 1 := periodic_of_forall_comp_eq
    (fun t ↦ realChart_add_mul_cylindricalEndLift_add_one (c i) (a i) T t)
    fun t ↦ hJeq i (T, t) (by simp; linarith)
  obtain ⟨hvF, ⟨Bv, hvB⟩, hDv⟩ :=
    floerOperator_eq_zero_and_exists_norm_floerJetCoeff_le_and_isInvertible_floerSobolevOperator
      (hH i) (hHs i) (hX i) (hy i) (hyp i) (hnd i) hJep (fun t ↦ hJec i t _) (hJx i)
  obtain ⟨C₀, κ, hκ, hux, hdux⟩ := hexp
  have hCe (s : ℝ) : C₀ * Real.exp (-(κ * s)) ≤ max C₀ 0 * Real.exp (-(κ * s)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hC₀ (s : ℝ) : 0 ≤ max C₀ 0 * Real.exp (κ * s) :=
    mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  -- Gluing adds the indices, and the operator along the stationary cylinder has index `0`.
  have h :=
    eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueAffineEnd_of_movingEnds
    (imInnerSymplecticForm F) ha hsep hout i (K := perturbationOfComponents Ks Kt) (T₀ := T + 1)
    (by linarith) (fun w y hw ↦ perturbationOfComponents_add_mul_comp_mul hH ha hsep hout
      (by linarith : max R 2 < T + 1) hK i w y hw) (hH i) ((hHs i).of_le (by norm_num)) (hJe i) hJ
    (fun ζ hζ ↦ by rw [movingEndChart_some]; exact hJeq i ζ (by linarith))
    (by rw [perturbationOfComponents_one]; exact hKs)
    (by rw [perturbationOfComponents_I]; exact hKt) (hy i) (hyp i) hw
    (by rw [perturbationOfComponents_one, perturbationOfComponents_I]
        exact fun ζ hζ ↦ hF ζ (by linarith))
    hv (fun _ ↦ hyp i) hvF hvB hκ (hux.mono fun s hs t ht ↦ (hs t ht).trans (hCe s))
    (hdux.mono fun s hs t ht ↦ (hs t ht).trans (hCe s))
    (.of_forall fun s t _ ↦ by rw [sub_self, norm_zero]; exact hC₀ s)
    (.of_forall fun s t _ ↦ by
      rw [((hy i t).hasFDerivAt_comp_snd (z := (s, t))).fderiv, sub_self, norm_zero]; exact hC₀ s)
    (by rw [perturbationOfComponents_one, perturbationOfComponents_I]; exact hM)
    (by rw [perturbationOfComponents_one, perturbationOfComponents_I]; exact hDw) hDv.isFredholm
  rw [perturbationOfComponents_one, perturbationOfComponents_I] at h
  filter_upwards [h] with R' hR'
  rw [hR'.2, ContinuousLinearMap.index_eq_zero_of_bijective _ hDv.bijective, add_zero]
  exact ⟨hR'.1, rfl⟩

/-- **Gluing a stationary cylinder into the output end keeps the index.** Let `w` be `C¹` off the
centers, solve the Floer equation beyond the height `T > max R 2` of the output end, where the data
are the end structures `J_out(t)` and the datum of the sphere, and converge there exponentially to
the nondegenerate orbit `y_out` of `t ↦ -Hout(-t)`. If the operator along `w` is Fredholm, then for
every large `R'` so is the operator along `w` with the stationary cylinder over `y_out` glued into
the output end along a neck of length `R'`, with the same index. -/
private theorem eventually_isFredholm_and_index_preglueEnd_inf_orbit {H : ι → ℝ → F → ℝ}
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    {Jout : ℝ → F → AlmostComplexStructure F}
    (hJout : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutc : ∀ t x, (imInnerSymplecticForm F).Compatible (Jout t x))
    (hJoutx : ContDiff ℝ 2 fun t ↦ (Jout t (yout t)).toLinearMap.toContinuousLinearMap) {R : ℝ}
    (hJoutq : ∀ ζ : ℝ × ℝ, R < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x,
      ContDiffAt ℝ 2 (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x,
      ContDiffAt ℝ 2 (uncurry Kt) (z, x))
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    {w : ℝ × ℝ → F} {T : ℝ} (hT : max R 2 < T)
    (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a none ζ) (w (movingEndChart c a none ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt w (movingEndChart c a none ζ) :
        ℝ × ℝ →ₗ[ℝ] F))
    (hexp : ConvergesExpAt c a (fun t y ↦ -Hout (-t) y) none yout w)
    (hM : MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}))
    (hDw : ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w).IsFredholm) :
    ∀ᶠ R' in atTop,
      ((imInnerSymplecticForm F).floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd inf yout w (fun ζ : ℝ × ℝ ↦ yout ζ.2) R')).IsFredholm ∧
      ((imInnerSymplecticForm F).floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd inf yout w (fun ζ : ℝ × ℝ ↦ yout ζ.2) R')).index =
      ((imInnerSymplecticForm F).floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w).index := by
  have hR2 := le_max_right R 2
  have hRT := le_max_left R 2
  -- In the positive end chart the end Hamiltonian of the pair-of-pants datum with output
  -- Hamiltonian `Hout` is `t ↦ -Hout(-t)`.
  have hE := positiveEndHamiltonian_single_inf Hout
  have hv : ContDiff ℝ 1 (fun ζ : ℝ × ℝ ↦ yout ζ.2) :=
    ((contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) hHouts.uncurry_neg_comp_neg
      hyout).of_le (by norm_num)).comp contDiff_snd
  have hJp : Periodic Jout 1 := periodic_of_forall_comp_eq
    (fun t ↦ positiveEndChart_add_one inf T t) fun t ↦ hJoutq (T, t) (by simp; linarith)
  obtain ⟨hvF, ⟨Bv, hvB⟩, hDv⟩ :=
    floerOperator_eq_zero_and_exists_norm_floerJetCoeff_le_and_isInvertible_floerSobolevOperator
      (fun t ↦ by simp only [neg_add', hHout.sub_eq]) hHouts.uncurry_neg_comp_neg hXout hyout
      hyoutp hndout hJp
      (fun t ↦ hJoutc t _) hJoutx
  obtain ⟨C₀, κ, hκ, hux, hdux⟩ := hexp
  rw [movingEndChart_none] at hux hdux
  have hCe (s : ℝ) : C₀ * Real.exp (-(κ * s)) ≤ max C₀ 0 * Real.exp (-(κ * s)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hC₀ (s : ℝ) : 0 ≤ max C₀ 0 * Real.exp (κ * s) :=
    mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  -- Beyond the height `2` of the output end the datum is the pair-of-pants datum of `Hout`.
  have hK (ζ : ℝ × ℝ) (hζ : T + 1 ≤ ζ.1) :
      Ks (positiveEndChart inf ζ) = (fun y ↦ pairOfPantsPerturbation (Pi.single inf Hout)
        (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ) = fun y ↦ pairOfPantsPerturbation (Pi.single inf Hout)
        (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I := by
    have h2 : 2 ≤ inf.endSign * (inf.endCoord (equivRealProdCLM.symm (positiveEndChart inf ζ))).re
      := by rw [← fst_positiveEndCoord, fst_positiveEndCoord_positiveEndChart]; linarith
    rw [(hKout ζ (by linarith)).1, (hKout ζ (by linarith)).2,
      puncturedSpherePerturbation_eq_pairOfPantsPerturbation_single_inf hHout hout h2]
    exact ⟨rfl, rfl⟩
  have h := eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_movingEnds
    (imInnerSymplecticForm F) (H := Pi.single inf Hout) (hHout.piSingle_apply inf)
    (by simpa using hHouts.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) hJout ha hsep hout hJ
    (T₀ := T + 1) (by linarith) (fun ζ hζ ↦ hJoutq ζ (by linarith)) hKs hKt hK
    (by simpa only [hE] using hyout) hyoutp hw
    (fun ζ hζ ↦ by simpa only [movingEndChart_none] using hF ζ (by linarith)) hv
    (fun _ ↦ hyoutp) (by simpa only [hE] using hvF) (by simpa only [hE] using hvB) hκ
    (hux.mono fun s hs t ht ↦ (hs t ht).trans (hCe s))
    (by simpa only [hE] using hdux.mono fun s hs t ht ↦ (hs t ht).trans (hCe s))
    (.of_forall fun s t _ ↦ by rw [sub_self, norm_zero]; exact hC₀ s)
    (.of_forall fun s t _ ↦ by
      rw [hE, ((hyout t).hasFDerivAt_comp_snd (z := (s, t))).fderiv, sub_self, norm_zero]
      exact hC₀ s)
    hM hDw (by simpa only [hE] using hDv.isFredholm)
  simp only [hE] at h
  filter_upwards [h] with R' hR'
  rw [hR'.2, ContinuousLinearMap.index_eq_zero_of_bijective _ hDv.bijective, add_zero]
  exact ⟨hR'.1, rfl⟩

/-- **Closing one more end.** If `w` satisfies the closing invariant for the ends `P` beyond the
height `T > max R 2`, then gluing the stationary cylinder over the orbit of the end `e` into `w`
along a long neck gives a map satisfying the invariant for the ends `insert e P`, with the same
index, beyond a larger height. -/
private theorem exists_isClosing_insert (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {H : ι → ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i))) {Λ : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hyp : ∀ i, Periodic (y i) 1)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    {Je : ι → ℝ → F → AlmostComplexStructure F}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ i t x, (imInnerSymplecticForm F).Compatible (Je i t x))
    (hJx : ∀ i, ContDiff ℝ 2 fun t ↦ (Je i t (y i t)).toLinearMap.toContinuousLinearMap)
    {Jout : ℝ → F → AlmostComplexStructure F}
    (hJout : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutc : ∀ t x, (imInnerSymplecticForm F).Compatible (Jout t x))
    (hJoutx : ContDiff ℝ 2 fun t ↦ (Jout t (yout t)).toLinearMap.toContinuousLinearMap) {R : ℝ}
    (hJeq : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, R < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x,
      ContDiffAt ℝ 2 (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, ∀ x,
      ContDiffAt ℝ 2 (uncurry Kt) (z, x))
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    {n : ℤ} {P : Set (Option ι)} {T : ℝ} {w : ℝ × ℝ → F} (hT : max R 2 < T)
    (h : IsClosing c a H Hout y yout J Ks Kt n P T w) (e : Option ι) :
    ∃ T' w', max R 2 < T' ∧ IsClosing c a H Hout y yout J Ks Kt n (insert e P) T' w' := by
  have hR2 := le_max_right R 2
  have hRT := le_max_left R 2
  have hJeq' : ∀ e (ζ : ℝ × ℝ), R < ζ.1 → J (movingEndChart c a e ζ) = endDatum Je Jout e ζ.2
    | none, ζ, hζ => by rw [movingEndChart_none]; exact hJoutq ζ hζ
    | some i, ζ, hζ => by rw [movingEndChart_some]; exact hJeq i ζ hζ
  have hJec' : ∀ e t x, (imInnerSymplecticForm F).Compatible (endDatum Je Jout e t x)
    | none, t, x => hJoutc t x
    | some i, t, x => hJec i t x
  have hM := memLp_floerConformalJetCoeff_of_convergesExpAt hH (fun i ↦ (hHs i).of_le
    (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout hy hyout hJ hJe hJout hJeq' hKs
    hKt hK hKout (by linarith) h.contDiffOn h.floer h.convergesExpAt
  cases e with
  | none =>
    obtain ⟨R', hD, hR'⟩ := ((eventually_isFredholm_and_index_preglueEnd_inf_orbit hHout hHouts
      hXout hyout hyoutp hndout ha hsep hout hJ hJout hJoutc hJoutx hJoutq hKs hKt hKout hT
      h.contDiffOn (h.floer none) (h.convergesExpAt none) hM h.isFredholm).and
      (eventually_ge_atTop (T + 2))).exists
    have hv : ContDiff ℝ 1 yout :=
      (contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) hHouts.uncurry_neg_comp_neg
        hyout).of_le (by norm_num)
    refine ⟨R' + 2, _, by linarith, h.glue hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout
      (hHouts.of_le (by norm_num)) ha hsep hout hy hyout hJeq' hJec' hK hKout hT hR' none
      (contDiffOn_preglueEnd_inf hv hyoutp (hv.comp contDiff_snd)
      (fun _ ↦ hyoutp) (by linarith) (isOpen_movingEndsDomain c) h.contDiffOn)
      (fun ζ hζ ↦ ?_) (fun z _ hz ↦ ?_) hD.1 hD.2⟩
    · rw [movingEndChart_none]
      exact preglueEnd_positiveEndChart_of_add_one_le hyoutp (fun _ ↦ hyoutp) (by linarith) hζ _
    · rw [movingEndCoord_none] at hz
      exact preglueEnd_inf_eventuallyEq_of_lt (by linarith) hz
  | some i =>
    obtain ⟨R', hD, hR'⟩ := ((eventually_isFredholm_and_index_preglueAffineEnd_orbit hH hHs hX hy
      hyp hnd ha hsep hout hJ hJe hJec hJx hJeq hKs hKt hK i hT h.contDiffOn (h.floer (some i))
      (h.convergesExpAt (some i)) hM h.isFredholm).and (eventually_ge_atTop (T + 2))).exists
    have hv : ContDiff ℝ 1 (y i) :=
      (contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) (hHs i) (hy i)).of_le
        (by norm_num)
    refine ⟨R' + 2, _, by linarith, h.glue hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout
      (hHouts.of_le (by norm_num)) ha hsep hout hy hyout hJeq' hJec' hK hKout hT hR' (some i)
      (contDiffOn_preglueAffineEnd_movingEnds (ha i) (hv.comp contDiff_snd)
      (fun _ ↦ hyp i) (fun _ _ ↦ rfl) (by linarith) h.contDiffOn) (fun ζ hζ ↦ ?_)
      (fun z hz hlt ↦ ?_) hD.1 hD.2⟩
    · obtain ⟨s, t⟩ := ζ
      rw [movingEndChart_some, ← realChart_add_mul_positiveEndChart_zero]
      exact preglueAffineEnd_realChart_add_mul_positiveEndChart_of_add_one_le (ha i) (hyp i)
        (fun _ ↦ hyp i) (by linarith) hζ t
    · rw [movingEndCoord_some_eq_fst_positiveEndCoord] at hlt
      exact preglueAffineEnd_eventuallyEq_of_lt (ha i) (by simpa using hz i) hlt

/-- **The index formula on spheres with moving input ends, for converging ends and any end
structures.** Let the ends `(c, a)`, the Hamiltonians `H i` and `Hout` and their nondegenerate
orbits `y i` and `y_∞` be as in
`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure`. Let
`(J, K_s, K_t)` be data on `U = ℂ ∖ {c i}`, with `J` taming `ω` and `C¹`, and `(K_s, K_t)` `C²`, on
`U × F`, that agree beyond the height `R` of every end with the data of the moving input ends: `J`
is a `C¹` family `J_e i (t)` of structures compatible with `ω` in the chart
`ψ_i = realChart (z ↦ c i + a i φ₀(z))` of the input end `i`, `C²` along `y i`, and likewise
`J_out (t)` along `y_∞` in the positive end chart `φ'_∞` of the output end, and `(K_s, K_t)` is the
perturbation `TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. Let `u` be `C¹` on `U`, with
`J` compatible with `ω` along `u`, solve the Floer equation of `(J, K_s, K_t)` beyond the height
`R` of every end, and converge there to the orbits in `C¹` at an exponential rate, as in
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_of_movingEnds_of_exp`. If the
realization `D_u : W^{1,2}_0(U, F) → L²(U, F)` of the linearized Floer operator of `(J, K_s, K_t)`
along `u` is Fredholm, its index is `∑ i, CZ(H i, y i) + CZ(-Hout(-·), y_∞) - (|ι| - 1) n`.

The proof closes the ends one at a time, gluing into each the stationary cylinder over its orbit:
gluing keeps the index, as the linearized operator along a stationary cylinder at a nondegenerate
orbit is invertible, and once all ends are orbits the index is the one of
`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure`. -/
theorem index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure_of_exp
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {H : ι → ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i))) {Λ : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hyp : ∀ i, Periodic (y i) 1)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ι → ℝ → F → AlmostComplexStructure F}
    {Jout : ℝ → F → AlmostComplexStructure F} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ} {R : ℝ}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ∀ x, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    (hJt : ∀ z x, (imInnerSymplecticForm F).Tames (J z x))
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ i t x, (imInnerSymplecticForm F).Compatible (Je i t x))
    (hJx : ∀ i, ContDiff ℝ 2 fun t ↦ (Je i t (y i t)).toLinearMap.toContinuousLinearMap)
    (hJout : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutc : ∀ t x, (imInnerSymplecticForm F).Compatible (Jout t x))
    (hJoutx : ContDiff ℝ 2 fun t ↦ (Jout t (yout t)).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, R < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hJc : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (hKs : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ∀ x,
      ContDiffAt ℝ 2 (uncurry Ks) (z, x))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ∀ x,
      ContDiffAt ℝ 2 (uncurry Kt) (z, x))
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    (hF : ∀ i (ζ : ℝ × ℝ), R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] F))
    (hFout : ∀ ζ : ℝ × ℝ, R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) :
        ℝ × ℝ →ₗ[ℝ] F))
    {C κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    (hux : ∀ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t) - y i t‖ ≤
        C i * Real.exp (-(κ i * s)))
    (hdux : ∀ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          ((imInnerSymplecticForm F).hamiltonianVectorField (H i t) (y i t))‖ ≤
        C i * Real.exp (-(κ i * s)))
    {Cout κout : ℝ} (hκout : 0 < κout)
    (huxout : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - yout t‖ ≤ Cout * Real.exp (-(κout * s)))
    (hduxout : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t))‖ ≤
        Cout * Real.exp (-(κout * s)))
    (hDu : ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) :
    (((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      ∑ i, (imInnerSymplecticForm F).orbitConleyZehnderIndex ((hHs i).of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
          (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) -
        (Fintype.card ι - 1 : ℝ) * Module.finrank ℂ F := by
  classical
  have hRT := le_max_left R 2
  -- The ends of `u`, indexed by `Option ι`.
  have hF' : ∀ e (ζ : ℝ × ℝ), max R 2 + 1 < ζ.1 → IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J (movingEndChart c a e ζ) (u (movingEndChart c a e ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u (movingEndChart c a e ζ) :
        ℝ × ℝ →ₗ[ℝ] F)
    | none, ζ, hζ => by rw [movingEndChart_none]; exact hFout ζ (by linarith)
    | some i, ζ, hζ => by rw [movingEndChart_some]; exact hF i ζ (by linarith)
  have hexp : ∀ e, ConvergesExpAt c a (endDatum H (fun t y ↦ -Hout (-t) y) e) e
      (endDatum y yout e) u
    | none => ⟨Cout, κout, hκout, by rw [movingEndChart_none]; exact huxout,
        by rw [movingEndChart_none]; exact hduxout⟩
    | some i => ⟨C i, κ i, hκ i, by rw [movingEndChart_some]; exact hux i,
        by rw [movingEndChart_some]; exact hdux i⟩
  obtain ⟨n, h₀⟩ : ∃ n, IsClosing c a H Hout y yout J Ks Kt n ∅ (max R 2 + 1) u :=
    ⟨_, hu, hJc, hF', hexp, fun _ h ↦ h.elim, hDu, rfl⟩
  -- Close the ends one at a time.
  have hall (P : Finset (Option ι)) :
      ∃ T w, max R 2 < T ∧ IsClosing c a H Hout y yout J Ks Kt n (P : Set (Option ι)) T w := by
    induction P using Finset.induction_on with
    | empty => exact ⟨max R 2 + 1, u, by linarith, by simpa using h₀⟩
    | insert e P _ ih =>
      obtain ⟨T, w, hT, h⟩ := ih
      rw [Finset.coe_insert]
      exact exists_isClosing_insert ha hsep hout hH hHs hX hy hyp hnd hHout hHouts hXout hyout
        hyoutp hndout hJ hJe hJec hJx hJout hJoutc hJoutx hJeq hJoutq hKs hKt hK hKout hT h e
  obtain ⟨T, w, hT, h⟩ := hall Finset.univ
  rw [Finset.coe_univ] at h
  -- Once every end is an orbit, the index is the one of the exact ends.
  obtain ⟨-, hind⟩ :=
    isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure ha hsep
      hout hH hHs hX hy hyp hnd hHout hHouts hXout hyout hyoutp hndout (R := T)
      (fun z hz ↦ hJ z hz (w z)) hJt hJe hJout (fun i ζ hζ ↦ hJeq i ζ (by linarith))
      (fun ζ hζ ↦ hJoutq ζ (by linarith)) h.compatible h.contDiffOn
      (fun i ζ hζ ↦ by
        simpa only [movingEndChart_some, endDatum] using h.orbit (some i) trivial ζ hζ)
      (fun ζ hζ ↦ by simpa only [movingEndChart_none, endDatum] using h.orbit none trivial ζ hζ)
      (fun z hz ↦ hKs z hz (w z)) (fun z hz ↦ hKt z hz (w z)) (fun i ζ hζ ↦ hK i ζ (by linarith))
      (fun ζ hζ ↦ hKout ζ (by linarith))
  rw [h₀.index, ← h.index]
  exact hind

/-- **The linearized operator on a sphere with moving input ends, for converging ends and any end
structures, is Fredholm with the expected index.** Let the ends, the Hamiltonians, their orbits,
the data `(J, K_s, K_t)` and the map `u` be as in
`index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure_of_exp` at the height `2`, with
`J` `C³` and `(K_s, K_t)` `C⁴` on `U × F`, the end structures `C²` and `u` `C³` on `U`. Then the
realization `D_u : W^{1,2}_0(U, F) → L²(U, F)` of the linearized Floer operator of
`(J, K_s, K_t)` along `u` is Fredholm, of index
`∑ i, CZ(H i, y i) + CZ(-Hout(-·), y_∞) - (|ι| - 1) n`. -/
theorem isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure_of_exp
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {H : ι → ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i))) {Λ : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hyp : ∀ i, Periodic (y i) 1)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ι → ℝ → F → AlmostComplexStructure F}
    {Jout : ℝ → F → AlmostComplexStructure F} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ∀ x, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    (hJt : ∀ z x, (imInnerSymplecticForm F).Tames (J z x))
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × F ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ i t x, (imInnerSymplecticForm F).Compatible (Je i t x))
    (hJout : ContDiff ℝ 2 fun p : ℝ × F ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutc : ∀ t x, (imInnerSymplecticForm F).Compatible (Jout t x))
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hJc : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 3 u {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (hKs : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ∀ x,
      ContDiffAt ℝ 4 (uncurry Ks) (z, x))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ∀ x,
      ContDiffAt ℝ 4 (uncurry Kt) (z, x))
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] F))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) :
        ℝ × ℝ →ₗ[ℝ] F))
    {C κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    (hux : ∀ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t) - y i t‖ ≤
        C i * Real.exp (-(κ i * s)))
    (hdux : ∀ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          ((imInnerSymplecticForm F).hamiltonianVectorField (H i t) (y i t))‖ ≤
        C i * Real.exp (-(κ i * s)))
    {Cout κout : ℝ} (hκout : 0 < κout)
    (huxout : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - yout t‖ ≤ Cout * Real.exp (-(κout * s)))
    (hduxout : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t))‖ ≤
        Cout * Real.exp (-(κout * s))) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      ∑ i, (imInnerSymplecticForm F).orbitConleyZehnderIndex ((hHs i).of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
          (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) -
        (Fintype.card ι - 1 : ℝ) * Module.finrank ℂ F := by
  have hyc (i : ι) : ContDiff ℝ 2 (y i) :=
    (contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) (hHs i) (hy i)).of_le
      (by norm_num)
  have hyoutc : ContDiff ℝ 2 yout :=
    (contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) hHouts.uncurry_neg_comp_neg
      hyout).of_le (by norm_num)
  -- Exponential convergence makes the loops converge uniformly, with slice defects tending to
  -- zero, on every end.
  have hend (i : ι) := tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le
    ((imInnerSymplecticForm F).contDiff_hamiltonianVectorField_uncurry (n := 1)
      ((hHs i).of_le (by norm_num))).continuous
    (hy i) (tendsto_const_mul_exp_neg_mul_atTop (C i) (hκ i)) (hux i) (hdux i)
  have hendout := tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le
    ((imInnerSymplecticForm F).contDiff_hamiltonianVectorField_uncurry (n := 1)
      (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))).continuous
    hyout (tendsto_const_mul_exp_neg_mul_atTop Cout hκout) huxout hduxout
  have hDu := (imInnerSymplecticForm F).isFredholm_floerConformalSobolevOperator_of_movingEnds hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout hX hy
    hnd hJe (fun i t ↦ hJec i t _) hXout hyout hndout hJout (fun t ↦ hJoutc t _) hJeq hJoutq hK
    hKout (fun z hz ↦ hJ z hz (u z)) (fun z hz ↦ hKs z hz (u z)) (fun z hz ↦ hKt z hz (u z))
    (fun z hz ↦ hu.contDiffAt ((isOpen_movingEndsDomain c).mem_nhds hz)) hJc hF hFout
    (fun i ↦ (hend i).1) (fun i ↦ (hend i).2) hendout.1 hendout.2
  refine ⟨hDu, index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure_of_exp ha hsep
    hout hH hHs hX hy hyp hnd hHout hHouts hXout hyout hyoutp hndout
    (fun z hz x ↦ (hJ z hz x).of_le (by norm_num)) hJt (fun i ↦ (hJe i).of_le one_le_two) hJec
    (fun i ↦ (hJe i).comp (contDiff_id.prodMk (hyc i))) (hJout.of_le one_le_two) hJoutc
    (hJout.comp (contDiff_id.prodMk hyoutc)) hJeq hJoutq hJc (hu.of_le (by norm_num))
    (fun z hz x ↦ (hKs z hz x).of_le (by norm_num)) (fun z hz x ↦ (hKt z hz x).of_le (by norm_num))
    hK hKout hF hFout hκ hux hdux hκout huxout hduxout hDu⟩

end Closing

end TauCeti.SymplecticForm
