/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Invariance
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.MapInvariance
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ModelKernel
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Quadratic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian

/-!
# The index on spheres with moving input ends with the quadratic model ends

Let `F` be a finite-dimensional complex inner product space, a symplectic vector space for
`ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) with the compatible complex structure `i`. A
sphere with moving input ends has input ends with centers `c i` and nonzero scales `a i`, and an
output end at `∞`; it is the plane minus the centers, `U = ℂ ∖ {c i}`, with the Hamiltonian
perturbation `TauCeti.Floer.puncturedSpherePerturbation`. The members of the associativity family
of the pair-of-pants product are Floer data on such spheres. Put on the input end `i` the
quadratic Hamiltonian `-(b_i / 2) ‖y‖²` and on the output end `-(b_∞ / 2) ‖y‖²`. For slopes outside
`2πℤ` the origin is a nondegenerate one-periodic orbit at every end, and the constant map `0`
solves the Floer equation of these data. As for the Fredholm theory of these spheres, the input
discs `‖w - c i‖ < ‖a i‖ / 2` are taken pairwise disjoint and inside the disc `‖w‖ ≤ 2 exp (2π)`.
This file computes the index of the realization `D : W^{1,2}_0(U, F) → L²(U, F)` of the
linearized operator along `0` (`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the
weight `TauCeti.Floer.movingEndsWeight`), and of every operator of a sphere with moving input ends
that agrees with this model far out on the ends. These are the reference values of the index on
spheres with moving input ends, as the quadratic model pair of pants
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`) is
for the pair of pants, whose perturbation is the case of the two inputs `0` and `1`.

These results are in the namespace `TauCeti.SymplecticForm`.

* **The model operator is bijective.** It is injective when `b_i ≥ -2π` on the input ends and
  `b_∞ ≤ 0` on the output end
  (`injective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq`), and onto when
  `b_i ≤ 0`, `b_∞ ≥ -2π` and no slope lies in `2πℤ`
  (`surjective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq`). So for slopes in
  `(-2π, 0)` at every end it is bijective
  (`bijective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq`) and has index `0`
  (`index_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq`).
* **Operators with the model ends.** Let no slope lie in `2πℤ`, and let `(J, K_s, K_t, u)` be data
  on `U` that agree with the model beyond `s = 2` in the chart
  `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of every input end and in the positive end chart `φ'_∞`
  of the output end: there `J` is the complex structure `i`, `(K_s, K_t)` is the model
  perturbation, and `u` vanishes near every point. If `J` tames `ω`, is `C¹` along `u` and
  compatible with `ω` along `u`, `u` is `C¹` and `(K_s, K_t)` is `C²` along `u`, then the
  realization of the linearized operator of `(J, K_s, K_t)` along `u` is Fredholm, with the index
  of the model operator
  (`isFredholm_floerConformalSobolevOperator_and_index_eq_of_movingEnds_div_two_mul_norm_sq`).
  Neither `u` nor the data need solve or match anything over the core. For slopes in `(-2π, 0)`
  this index is `0`
  (`index_floerConformalSobolevOperator_eq_zero_of_movingEnds_div_two_mul_norm_sq`).

The second statement transports the model along the invariance of the index on spheres with moving
input ends over the core, applied twice: first to the map, from `0` to `u` with the model data
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_movingEnds_map`), then to the
data along `u`, from the model data to `(J, K_s, K_t)`
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_movingEnds_data`). On the ends
`u` vanishes near every point, so it inherits there the Floer equation of the model
(`isComplexLinearMap_perturbedFDeriv_movingEnds_div_two_mul_norm_sq_of_eventuallyEq_zero`) and its
convergence to the constant orbits.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  pair-of-pants product and its Fredholm theory.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the operators of punctured spheres and the associativity of
  the product through families of four-punctured spheres.
-/

public section

noncomputable section

open Complex Real Function Set Filter
open scoped Topology NNReal Manifold
open TauCeti.Complex (realChart contDiff_realChart)

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-! ### The model operator -/

/-- **The quadratic model on a sphere with moving input ends is bijective.** Let the input ends
have nonzero scales `a i`, with pairwise disjoint discs `‖w - c i‖ < ‖a i‖ / 2` inside the disc
`‖w‖ ≤ 2 exp (2π)`, and let the slopes satisfy `-2π < b_i < 0` on every input end and
`-2π < b_∞ < 0` on the output end. Along the constant map `0`, the realization
`D : W^{1,2}_0(U, F) → L²(U, F)`, `U = ℂ ∖ {c i}`, of the linearized operator of the perturbation
`TauCeti.Floer.puncturedSpherePerturbation` of the Hamiltonians `-(b_i / 2) ‖y‖²` and
`-(b_∞ / 2) ‖y‖²` is bijective. -/
theorem bijective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {b : ι → ℝ} {bout : ℝ}
    (hb₀ : ∀ i, -(2 * π) < b i) (hb : ∀ i, b i < 0) (hbout₀ : -(2 * π) < bout)
    (hbout : bout < 0) :
    Bijective ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) :=
  ⟨injective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq ha hsep hout
      (fun i ↦ (hb₀ i).le) hbout.le,
    surjective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq ha hsep hout
      (fun i ↦ (hb i).le) hbout₀.le
      (fun i ↦ ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1)
        ⟨by simpa using hb₀ i, by simpa using hb i⟩)
      (ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1)
        ⟨by simpa using hbout₀, by simpa using hbout⟩)⟩

/-- **The quadratic model on a sphere with moving input ends has index zero.** For slopes
`-2π < b_i < 0` on every input end and `-2π < b_∞ < 0` on the output end, the realization
`D : W^{1,2}_0(U, F) → L²(U, F)` of the linearized operator of the perturbation
`TauCeti.Floer.puncturedSpherePerturbation` of the Hamiltonians `-(b_i / 2) ‖y‖²` and
`-(b_∞ / 2) ‖y‖²` along the constant map `0` has index `0`. -/
theorem index_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {b : ι → ℝ} {bout : ℝ}
    (hb₀ : ∀ i, -(2 * π) < b i) (hb : ∀ i, b i < 0) (hbout₀ : -(2 * π) < bout)
    (hbout : bout < 0) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index = 0 :=
  ContinuousLinearMap.index_eq_zero_of_bijective _
    (bijective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq ha hsep hout hb₀ hb
      hbout₀ hbout)

/-! ### Operators with the model ends -/

/-- The model data along a map `u` vanishing near every point beyond `s = 2` of every end: the
realization of the linearized operator of the quadratic model along `u` is Fredholm, with the index
of the model operator along `0`. -/
private theorem isFredholm_and_index_eq_of_movingEnds_map_div_two_mul_norm_sq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {b : ι → ℝ} {bout : ℝ}
    (hb' : ∀ i (k : ℤ), b i ≠ 2 * π * k) (hbout' : ∀ k : ℤ, bout ≠ 2 * π * k)
    {u : ℝ × ℝ → F}
    (hu : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hur : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      u =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] fun _ ↦ 0)
    (hurout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → u =ᶠ[𝓝 (positiveEndChart inf ζ)] fun _ ↦ 0) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      u).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index := by
  -- The end data of the model: the Hamiltonians, their constant orbits `0`, nondegenerate, and the
  -- standard structure, compatible with `ω`.
  obtain ⟨⟨L, hX, hnd⟩, ⟨Lout, hXout, hndout⟩, hxout⟩ :=
    exists_endData_movingEnds_div_two_mul_norm_sq (F := F) hb' hbout'
  have hHs (k : ℝ) : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ k / 2 * ‖y‖ ^ 2) :=
    contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun _ : ℝ ↦ k) contDiff_const
  have hx (k t : ℝ) := hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (G := F) (k / 2) t
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hKm (v : ℂ) {z : ℝ × ℝ} (hz : ∀ i, equivRealProdCLM.symm z ≠ c i) (x : F) :=
    contDiffAt_uncurry_puncturedSpherePerturbation_div_two_mul_norm_sq (n := 2) ha b bout v hz x
  -- The constant map `0` solves the Floer equation of the model data and converges to its orbits.
  have hF (z : ℝ × ℝ) :=
    isComplexLinearMap_perturbedFDeriv_movingEnds_div_two_mul_norm_sq_of_eventuallyEq_zero
      (F := F) (c := c) ha b bout (z := z) EventuallyEq.rfl
  have h₀ (i : ι) := tendstoUniformly_and_sliceDefect_comp_of_eventuallyEq_const (hx (-b i))
    (contDiff_realChart (n := 1) (f := fun z ↦ c i + a i * zero.cylindricalEndLift z)
      (by fun_prop)).continuous (u := fun _ ↦ (0 : F)) (a := 2) fun _ _ ↦ EventuallyEq.rfl
  have h₀out := tendstoUniformly_and_sliceDefect_comp_of_eventuallyEq_const hxout
    (contDiff_positiveEndChart inf 1).continuous (u := fun _ ↦ (0 : F)) (a := 2)
    fun _ _ ↦ EventuallyEq.rfl
  have hF₀ := isFredholm_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq (F := F) ha
    hsep hout hb' hbout'
  exact ⟨(isFredholm_floerConformalSobolevOperator_iff_of_movingEnds_map _ (fun _ _ ↦ rfl)
    (fun i ↦ hHs (-b i)) (fun _ ↦ rfl) (hHs (-bout)) ha hsep hout hX (x := fun _ _ ↦ 0)
    (fun i ↦ hx (-b i)) hnd (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ ↦ contDiff_const) (fun _ _ ↦ hi) hXout hxout hndout
    (Jout := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const (fun _ ↦ hi)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) (u := fun _ ↦ 0) (u' := u)
    (fun _ _ _ _ ↦ contDiffAt_const) (fun _ hz y _ ↦ hKm 1 hz y) (fun _ hz y _ ↦ hKm I hz y)
    (fun _ _ ↦ contDiffAt_const) hu (fun _ _ _ _ ↦ hi) hur hurout (fun _ _ _ ↦ hF _)
    (fun _ _ ↦ hF _) (fun i ↦ (h₀ i).1.tendstoUniformlyOn) (fun i ↦ (h₀ i).2.tendstoUniformlyOn)
    h₀out.1.tendstoUniformlyOn h₀out.2.tendstoUniformlyOn).2 hF₀,
    index_floerConformalSobolevOperator_eq_of_movingEnds_map _ (fun _ _ ↦ rfl)
    (fun i ↦ hHs (-b i)) (fun _ ↦ rfl) (hHs (-bout)) ha hsep hout hX (x := fun _ _ ↦ 0)
    (fun i ↦ hx (-b i)) hnd (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ ↦ contDiff_const) (fun _ _ ↦ hi) hXout hxout hndout
    (Jout := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const (fun _ ↦ hi)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) (u := fun _ ↦ 0) (u' := u)
    (fun _ _ _ _ ↦ contDiffAt_const) (fun _ hz y _ ↦ hKm 1 hz y) (fun _ hz y _ ↦ hKm I hz y)
    (fun _ _ ↦ contDiffAt_const) hu (fun _ _ _ _ ↦ hi) hur hurout (fun _ _ _ ↦ hF _)
    (fun _ _ ↦ hF _) (fun i ↦ (h₀ i).1.tendstoUniformlyOn) (fun i ↦ (h₀ i).2.tendstoUniformlyOn)
    h₀out.1.tendstoUniformlyOn h₀out.2.tendstoUniformlyOn hF₀⟩

/-- The data along `u`: if the realization of the linearized operator of the quadratic model along
`u` is Fredholm, then so is that of data `(J, K_s, K_t)` agreeing with the model on the ends, with
the same index. -/
private theorem isFredholm_and_index_eq_of_movingEnds_data_div_two_mul_norm_sq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {b : ι → ℝ} {bout : ℝ}
    (hb' : ∀ i (k : ℤ), b i ≠ 2 * π * k) (hbout' : ∀ k : ℤ, bout ≠ 2 * π * k)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJc : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) =
        fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J (positiveEndChart inf ζ) = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hu : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hur : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      u =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] fun _ ↦ 0)
    (hurout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → u =ᶠ[𝓝 (positiveEndChart inf ζ)] fun _ ↦ 0)
    (hKs : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
            (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm
              (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
            (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm
              (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a
          (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2) (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a
          (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2) (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    (hFu : ((imInnerSymplecticForm F).floerConformalSobolevOperator
  {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
  (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
  (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
    (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
  (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
    (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
  u).IsFredholm) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      u).index := by
  -- The end data of the model: the Hamiltonians, their constant orbits `0`, nondegenerate, and the
  -- standard structure, compatible with `ω`.
  obtain ⟨⟨L, hX, hnd⟩, ⟨Lout, hXout, hndout⟩, hxout⟩ :=
    exists_endData_movingEnds_div_two_mul_norm_sq (F := F) hb' hbout'
  have hHs (k : ℝ) : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ k / 2 * ‖y‖ ^ 2) :=
    contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun _ : ℝ ↦ k) contDiff_const
  have hx (k t : ℝ) := hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (G := F) (k / 2) t
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hKm (v : ℂ) {z : ℝ × ℝ} (hz : ∀ i, equivRealProdCLM.symm z ≠ c i) (x : F) :=
    contDiffAt_uncurry_puncturedSpherePerturbation_div_two_mul_norm_sq (n := 2) ha b bout v hz x
  -- On the ends `u` vanishes near every point, so it solves there the Floer equation of the model
  -- and converges to its constant orbits.
  have hF (i : ι) (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) :=
    isComplexLinearMap_perturbedFDeriv_movingEnds_div_two_mul_norm_sq_of_eventuallyEq_zero
      (F := F) (c := c) ha b bout (hur i ζ hζ)
  have hFout (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) :=
    isComplexLinearMap_perturbedFDeriv_movingEnds_div_two_mul_norm_sq_of_eventuallyEq_zero
      (F := F) (c := c) ha b bout (hurout ζ hζ)
  have hlim (i : ι) := tendstoUniformly_and_sliceDefect_comp_of_eventuallyEq_const (hx (-b i))
    (contDiff_realChart (n := 1) (f := fun z ↦ c i + a i * zero.cylindricalEndLift z)
      (by fun_prop)).continuous (hur i)
  have hlimout := tendstoUniformly_and_sliceDefect_comp_of_eventuallyEq_const hxout
    (contDiff_positiveEndChart inf 1).continuous hurout
  exact ⟨(isFredholm_floerConformalSobolevOperator_iff_of_movingEnds_data _ (fun _ _ ↦ rfl)
    (fun i ↦ hHs (-b i)) (fun _ ↦ rfl) (hHs (-bout)) ha hsep hout hX (x := fun _ _ ↦ 0)
    (fun i ↦ hx (-b i)) hnd (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ ↦ contDiff_const) (fun _ _ ↦ hi) hXout hxout hndout
    (Jout := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const (fun _ ↦ hi)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (J' := J) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hJeq hJout (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) hK hKout
    (fun _ _ ↦ contDiffAt_const) (fun z hz ↦ hKm 1 hz (u z)) (fun z hz ↦ hKm I hz (u z)) hJ hKs
    hKt (fun _ _ ↦ hi.tames) hJt (fun _ _ ↦ hi) hJc hu hF hFout
    (fun i ↦ (hlim i).1.tendstoUniformlyOn) (fun i ↦ (hlim i).2.tendstoUniformlyOn)
    hlimout.1.tendstoUniformlyOn hlimout.2.tendstoUniformlyOn).1 hFu,
    index_floerConformalSobolevOperator_eq_of_movingEnds_data _ (fun _ _ ↦ rfl)
    (fun i ↦ hHs (-b i)) (fun _ ↦ rfl) (hHs (-bout)) ha hsep hout hX (x := fun _ _ ↦ 0)
    (fun i ↦ hx (-b i)) hnd (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ ↦ contDiff_const) (fun _ _ ↦ hi) hXout hxout hndout
    (Jout := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const (fun _ ↦ hi)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (J' := J) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hJeq hJout (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) hK hKout
    (fun _ _ ↦ contDiffAt_const) (fun z hz ↦ hKm 1 hz (u z)) (fun z hz ↦ hKm I hz (u z)) hJ hKs
    hKt (fun _ _ ↦ hi.tames) hJt (fun _ _ ↦ hi) hJc hu hF hFout
    (fun i ↦ (hlim i).1.tendstoUniformlyOn) (fun i ↦ (hlim i).2.tendstoUniformlyOn)
    hlimout.1.tendstoUniformlyOn hlimout.2.tendstoUniformlyOn hFu⟩

/-- **Spheres with moving input ends with the quadratic model ends have the index of the model.**
Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. Let the input ends have nonzero scales `a i`, with pairwise disjoint discs
`‖w - c i‖ < ‖a i‖ / 2` inside the disc `‖w‖ ≤ 2 exp (2π)`, and let no slope `b_i` or `b_∞` lie in
`2πℤ`. Let `(J, K_s, K_t, u)` be data on the plane minus the centers, `U = ℂ ∖ {c i}`, that agree
with the quadratic model beyond `s = 2` in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of
every input end and in the positive end chart `φ'_∞` of the output end: there `J` is the complex
structure `i`, `(K_s, K_t)` is the perturbation `TauCeti.Floer.puncturedSpherePerturbation` of the
Hamiltonians `-(b_i / 2) ‖y‖²` and `-(b_∞ / 2) ‖y‖²`, and `u` vanishes near every point. Let `J`
tame `ω`, be `C¹` along `u` and compatible with `ω` along `u`, let `u` be `C¹` and `(K_s, K_t)` be
`C²` along `u`. Then the realization `D_u : W^{1,2}_0(U, F) → L²(U, F)` of the linearized Floer
operator of `(J, K_s, K_t)` along `u` is Fredholm, of the index of the model operator along the
constant map `0`. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_of_movingEnds_div_two_mul_norm_sq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {b : ι → ℝ} {bout : ℝ}
    (hb' : ∀ i (k : ℤ), b i ≠ 2 * π * k) (hbout' : ∀ k : ℤ, bout ≠ 2 * π * k)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJc : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) =
        fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J (positiveEndChart inf ζ) = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hu : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hur : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      u =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] fun _ ↦ 0)
    (hurout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → u =ᶠ[𝓝 (positiveEndChart inf ζ)] fun _ ↦ 0)
    (hKs : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
            (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm
              (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
            (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm
              (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a
          (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2) (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a
          (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2) (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      fun _ ↦ 0).index := by
  -- First move the map from `0` to `u` for the model data, then the data along `u`.
  obtain ⟨hFu, hmap⟩ := isFredholm_and_index_eq_of_movingEnds_map_div_two_mul_norm_sq ha hsep hout
    hb' hbout' hu hur hurout
  obtain ⟨hF, hdata⟩ := isFredholm_and_index_eq_of_movingEnds_data_div_two_mul_norm_sq ha hsep
    hout hb' hbout' hJ hJt hJc hJeq hJout hu hur hurout hKs hKt hK hKout hFu
  exact ⟨hF, hdata.trans hmap⟩

/-- **Spheres with moving input ends with the quadratic model ends have index zero.** Let `F` be a
finite-dimensional complex inner product space with the symplectic form `ω = Im ⟪·, ·⟫`. Let the
input ends have nonzero scales `a i`, with pairwise disjoint discs `‖w - c i‖ < ‖a i‖ / 2` inside
the disc `‖w‖ ≤ 2 exp (2π)`, and let the slopes satisfy `-2π < b_i < 0` on every input end and
`-2π < b_∞ < 0` on the output end. Let `(J, K_s, K_t, u)` be data on `U = ℂ ∖ {c i}` that agree
with the quadratic model beyond `s = 2` on every end, with `J` tame, `C¹` along `u` and compatible
with `ω` along `u`, `u` of class `C¹` and `(K_s, K_t)` of class `C²` along `u`, as in
`isFredholm_floerConformalSobolevOperator_and_index_eq_of_movingEnds_div_two_mul_norm_sq`. Then the
realization `D_u : W^{1,2}_0(U, F) → L²(U, F)` of the linearized Floer operator of `(J, K_s, K_t)`
along `u`, which is Fredholm, has index `0`. -/
theorem index_floerConformalSobolevOperator_eq_zero_of_movingEnds_div_two_mul_norm_sq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {b : ι → ℝ} {bout : ℝ}
    (hb₀ : ∀ i, -(2 * π) < b i) (hb : ∀ i, b i < 0) (hbout₀ : -(2 * π) < bout)
    (hbout : bout < 0)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJc : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) =
        fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J (positiveEndChart inf ζ) = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hu : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hur : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      u =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] fun _ ↦ 0)
    (hurout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → u =ᶠ[𝓝 (positiveEndChart inf ζ)] fun _ ↦ 0)
    (hKs : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
            (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm
              (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2)
            (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm
              (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a
          (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2) (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a
          (fun i _ y ↦ -b i / 2 * ‖y‖ ^ 2) (fun _ y ↦ -bout / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index = 0 :=
  (isFredholm_floerConformalSobolevOperator_and_index_eq_of_movingEnds_div_two_mul_norm_sq ha hsep
    hout (fun i ↦ ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1)
      ⟨by simpa using hb₀ i, by simpa using hb i⟩)
    (ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1) ⟨by simpa using hbout₀, by simpa using hbout⟩)
    hJ hJt hJc hJeq hJout hu hur hurout hKs hKt hK hKout).2.trans
    (index_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq ha hsep hout hb₀ hb hbout₀
      hbout)

end TauCeti.SymplecticForm
