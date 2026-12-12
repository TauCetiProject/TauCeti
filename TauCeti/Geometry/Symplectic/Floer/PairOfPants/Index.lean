/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModelKernel
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Quadratic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Invariance
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.InnerProductSpace.Calculus

/-!
# The index of pairs of pants with the quadratic model ends

Let `F` be a finite-dimensional complex inner product space, a symplectic vector space for
`ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) with the compatible complex structure `i`. Put
on the three ends `q` of the pair of pants `S = ℂ ∖ {0, 1}` the quadratic Hamiltonians
`(c_q / 2) ‖y‖²`. For `c_q ∉ 2πℤ` the origin is a nondegenerate one-periodic orbit of each, and the
constant map `0` solves the Floer equation of the pair-of-pants perturbation
`TauCeti.Floer.pairOfPantsPerturbation` of these Hamiltonians. This file computes the index of the
realization `D : W^{1,2}_0(S, F) → L²(S, F)` of its linearized operator
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight
`TauCeti.Floer.cylindricalWeight`), and of every operator of a pair of pants that agrees with this
model far out on the three ends. These are the reference values of the index of the pair-of-pants
operator: along a pair of pants asymptotic to other orbits the index differs from them by the
indices of cylinder operators glued into the ends.

* **The model operator is bijective.** It is injective when `c_q ≥ -2π` on the input ends at `0`
  and `1` and `c_q ≤ 0` on the output end at `∞`
  (`injective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`, in the namespace
  `TauCeti.SymplecticForm`), and onto when `c_q ≤ 0` on the input ends, `c_q ≥ -2π` on the output
  end and no `c_q` lies in `2πℤ`
  (`surjective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`, in the same
  namespace). So for `-2π < c_q < 0` at all three ends it is bijective
  (`TauCeti.SymplecticForm.bijective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`)
  and has index `0`
  (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`).
* **Operators with the model ends.** Let `c_q ∉ 2πℤ`, and let `(J, K_s, K_t, u)` be data on `S`
  that agree with the model beyond the height `R` of every end, measured by the longitudinal
  positive end coordinate (`TauCeti.Floer.positiveEndCoord`): there `J = i`, `u = 0`, and
  `(K_s, K_t)` is the pair-of-pants perturbation of the Hamiltonians `(c_q / 2) ‖y‖²`. If `J`
  tames `ω`, is `C¹` along `u` and compatible with `ω` along `u` over the core, `u` is `C³` and
  `(K_s, K_t)` is `C²` along `u`, then the realization of the linearized operator of
  `(J, K_s, K_t)` along `u` is Fredholm, with the index of the model operator
  (`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_div_two_mul_norm_sq`,
  in the namespace `TauCeti.SymplecticForm`). Neither `u` nor the data need solve or match
  anything over the core. For `-2π < c_q < 0` at all three ends this index is `0`
  (`index_floerConformalSobolevOperator_eq_zero_of_pairOfPants_div_two_mul_norm_sq`).

The second statement transports the model along the invariance of the index of the pair-of-pants
operator over the core, applied twice: first to the map, from `0` to `u` with the model data
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_map`), then to the
data along `u`, from the model data to `(J, K_s, K_t)`
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_data`). On the ends
`u` vanishes near every point, so it inherits there the Floer equation of the model and its
convergence to the constant orbits.

## Main results

* `TauCeti.SymplecticForm.bijective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`:
  for `-2π < c_q < 0` the model operator is bijective.
* `TauCeti.SymplecticForm.index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`: for
  `-2π < c_q < 0` the model operator has index `0`.
* `isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_div_two_mul_norm_sq`,
  in the namespace `TauCeti.SymplecticForm`: every operator of a pair of pants whose data agree
  with the model on the ends is Fredholm, with the index of the model operator.
* `index_floerConformalSobolevOperator_eq_zero_of_pairOfPants_div_two_mul_norm_sq`,
  in the namespace `TauCeti.SymplecticForm`: for `-2π < c_q < 0` that index is `0`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  pair-of-pants product and its Fredholm theory.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator.
-/

public section

noncomputable section

open Complex Real Function Set Filter
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-! ### The model operator -/

/-- **The quadratic model pair of pants is bijective.** Let `F` be a finite-dimensional complex
inner product space with the symplectic form `Im ⟪·, ·⟫` and the complex structure `i`, and let
`-2π < c_q < 0` at the three ends `q`. Along the constant map `0`, the realization
`D : W^{1,2}_0(S, F) → L²(S, F)` of the linearized operator of the pair-of-pants perturbation of
the Hamiltonians `(c_q / 2) ‖y‖²` is bijective. -/
theorem bijective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc₀ : ∀ q, -(2 * π) < c q) (hc : ∀ q, c q < 0) :
    Bijective ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) :=
  ⟨injective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq (hc₀ zero).le
      (hc₀ one).le (hc inf).le,
    surjective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq (hc zero).le
      (hc one).le (hc₀ inf).le fun q ↦ ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1)
        ⟨by simpa using hc₀ q, by simpa using hc q⟩⟩

/-- **The quadratic model pair of pants has index zero.** For `-2π < c_q < 0` at the three ends
`q`, the realization `D : W^{1,2}_0(S, F) → L²(S, F)` of the linearized operator of the
pair-of-pants perturbation of the Hamiltonians `(c_q / 2) ‖y‖²` along the constant map `0` has
index `0`. -/
theorem index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc₀ : ∀ q, -(2 * π) < c q) (hc : ∀ q, c q < 0) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index = 0 :=
  ContinuousLinearMap.index_eq_zero_of_bijective _
    (bijective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq hc₀ hc)

/-! ### Maps vanishing on the ends -/

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- A map vanishing on `S` beyond the height `R` of the end `q` converges along the end, uniformly
in the angular coordinate, to the constant orbit `0`. -/
private theorem tendstoUniformlyOn_comp_positiveEndChart_zero {u : ℝ × ℝ → F} {R : ℝ}
    {q : Puncture}
    (hur : ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 → u z = 0) :
    TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (fun _ ↦ 0) atTop (Icc 0 1) := by
  refine ((tendsto_const_nhds (x := (0 : F))).tendstoUniformlyOn_const _).congr ?_
  filter_upwards [eventually_gt_atTop (max R 0)] with s hs t _
  exact ((comp_positiveEndChart_eventuallyEq_zero_of_max_lt hur (ζ := (s, t)) hs).eq_of_nhds).symm

/-- The slice defect of a map vanishing on `S` beyond the height `R` of the end `q`, for the end
Hamiltonian of the quadratic model, tends to `0` along the end, uniformly in the angular
coordinate. -/
private theorem tendstoUniformlyOn_sliceDefect_zero (c : Puncture → ℝ) {u : ℝ × ℝ → F} {R : ℝ}
    {q : Puncture}
    (hur : ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 → u z = 0) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField
        (positiveEndHamiltonian (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q t))
      (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1) := by
  refine ((tendsto_const_nhds (x := (0 : F))).tendstoUniformlyOn_const _).congr ?_
  filter_upwards [eventually_gt_atTop (max R 0)] with s hs t _
  exact (sliceDefect_positiveEndHamiltonian_div_two_mul_norm_sq_eq_zero_of_eventuallyEq_zero c q
    (comp_positiveEndChart_eventuallyEq_zero_of_max_lt hur (ζ := (s, t)) hs)).symm

/-! ### Operators with the model ends -/

omit [FiniteDimensional ℂ F] in
/-- **Compatibility along a map from the core.** If an almost complex structure `J` on the pair of
pants `S` is the complex structure `i` beyond the height `R` of every end, and compatible with
`ω = Im ⟪·, ·⟫` along a map `u` over the core, where every end coordinate is below `R`, then it is
compatible with `ω` along `u` on all of `S`. -/
theorem imInnerSymplecticForm_compatible_of_eq_ofComplexModule_on_ends
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hJr : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (∀ q, (positiveEndCoord q z).1 < R) →
      (imInnerSymplecticForm F).Compatible (J z (u z))) :
    ∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (u z)) := by
  intro z hz
  by_cases h : ∀ q, (positiveEndCoord q z).1 < R
  · exact hJc z hz h
  · obtain ⟨q, hq⟩ := not_forall.1 h
    rw [hJr q z hz (not_lt.1 hq)]
    exact imInnerSymplecticForm_compatible


/-- The model data along a map `u` vanishing beyond the height `R` of every end: the realization
of the linearized operator of the quadratic model along `u` is Fredholm, with the index of the
model operator along `0`. -/
private theorem isFredholm_and_index_eq_of_pairOfPants_map_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc' : ∀ q (k : ℤ), c q ≠ 2 * π * k) {R : ℝ} {u : ℝ × ℝ → F}
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 u z)
    (hur : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 → u z = 0) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      u).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index := by
  -- The end data of the model: the Hamiltonians, their constant orbits `0`, nondegenerate, and
  -- the standard structure, compatible with `ω`.
  have hH : ∀ q, Periodic (fun (_ : ℝ) (y : F) ↦ c q / 2 * ‖y‖ ^ 2) 1 := fun _ _ ↦ rfl
  have hHs (q : Puncture) : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ c q / 2 * ‖y‖ ^ 2) :=
    (contDiff_div_two_mul_norm_sq ℂ (c q)).comp contDiff_snd
  have hX :=
    lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian_div_two_mul_norm_sq
      (F := F) c
  have hx := hasDerivAt_zero_positiveEndHamiltonian_div_two_mul_norm_sq (F := F) c
  have hnd := isNondegenerateFixedPt_zero_positiveEndHamiltonian_div_two_mul_norm_sq (F := F) hc'
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hKm (v : ℂ) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : F) :=
    contDiffAt_uncurry_pairOfPantsPerturbation_div_two_mul_norm_sq (n := 2) c v hz x
  -- A map vanishing near a point solves there the Floer equation of the model data.
  have hFm (v : ℝ × ℝ → F) (z : ℝ × ℝ) (h : v =ᶠ[𝓝 z] fun _ ↦ 0) :=
    isComplexLinearMap_perturbedFDeriv_pairOfPants_div_two_mul_norm_sq_of_eventuallyEq_zero c h
  have hF₀ := isFredholm_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq (F := F) hc'
  exact ⟨(isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_map _ hH hHs hX hx hnd
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    (fun _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (R₁ := 0)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (u := fun _ ↦ 0) (u' := u) hur
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ contDiffAt_const) (fun _ hz ↦ hKm 1 hz 0)
    (fun _ hz ↦ hKm I hz 0) (fun z hz ↦ hKm 1 hz (u z)) (fun z hz ↦ hKm I hz (u z))
    (fun _ _ ↦ hi.tames) (fun _ _ ↦ hi) (fun _ _ ↦ hi) (fun _ _ ↦ contDiffAt_const)
    (fun z hz ↦ by simpa using hu z hz) (fun _ z _ _ ↦ hFm _ z EventuallyEq.rfl)
    (fun _ ↦ tendsto_const_nhds.tendstoUniformlyOn_const _)
    (fun q ↦ tendstoUniformlyOn_sliceDefect_zero c (u := fun _ ↦ 0) (R := 0) (q := q)
      fun _ _ _ ↦ rfl)).2 hF₀,
    index_floerConformalSobolevOperator_eq_of_pairOfPants_map _ hH hHs hX hx hnd
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    (fun _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (R₁ := 0)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (u := fun _ ↦ 0) (u' := u) hur
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ contDiffAt_const) (fun _ hz ↦ hKm 1 hz 0)
    (fun _ hz ↦ hKm I hz 0) (fun z hz ↦ hKm 1 hz (u z)) (fun z hz ↦ hKm I hz (u z))
    (fun _ _ ↦ hi.tames) (fun _ _ ↦ hi) (fun _ _ ↦ hi) (fun _ _ ↦ contDiffAt_const)
    (fun z hz ↦ by simpa using hu z hz) (fun _ z _ _ ↦ hFm _ z EventuallyEq.rfl)
    (fun _ ↦ tendsto_const_nhds.tendstoUniformlyOn_const _)
    (fun q ↦ tendstoUniformlyOn_sliceDefect_zero c (u := fun _ ↦ 0) (R := 0) (q := q)
      fun _ _ _ ↦ rfl) hF₀⟩

/-- The data along `u`: if the realization of the linearized operator of the quadratic model along
`u` is Fredholm, then so is that of data `(J, K_s, K_t)` agreeing with the model on the ends, with
the same index. -/
private theorem isFredholm_and_index_eq_of_pairOfPants_data_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc' : ∀ q (k : ℤ), c q ≠ 2 * π * k)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJeq : ∀ q (ζ : ℝ × ℝ), max R 1 ≤ ζ.1 →
      J (positiveEndChart q ζ) = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc' : ∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 u z)
    (hur : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 → u z = 0)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1) ∧
      Kt z = fun x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
    (hFu : ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      u).IsFredholm) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      u).index := by
  -- The end data of the model: the Hamiltonians, their constant orbits `0`, nondegenerate, and
  -- the standard structure, compatible with `ω`.
  have hH : ∀ q, Periodic (fun (_ : ℝ) (y : F) ↦ c q / 2 * ‖y‖ ^ 2) 1 := fun _ _ ↦ rfl
  have hHs (q : Puncture) : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ c q / 2 * ‖y‖ ^ 2) :=
    (contDiff_div_two_mul_norm_sq ℂ (c q)).comp contDiff_snd
  have hX :=
    lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian_div_two_mul_norm_sq
      (F := F) c
  have hx := hasDerivAt_zero_positiveEndHamiltonian_div_two_mul_norm_sq (F := F) c
  have hnd := isNondegenerateFixedPt_zero_positiveEndHamiltonian_div_two_mul_norm_sq (F := F) hc'
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hKm (v : ℂ) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : F) :=
    contDiffAt_uncurry_pairOfPantsPerturbation_div_two_mul_norm_sq (n := 2) c v hz x
  -- A map vanishing near a point solves there the Floer equation of the model data.
  have hFm (v : ℝ × ℝ → F) (z : ℝ × ℝ) (h : v =ᶠ[𝓝 z] fun _ ↦ 0) :=
    isComplexLinearMap_perturbedFDeriv_pairOfPants_div_two_mul_norm_sq_of_eventuallyEq_zero c h
  exact ⟨(isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data _ hH hHs hX hx hnd
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    (fun _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (J' := J)
    (R₁ := R + 1) (R₁' := max R 1) (fun _ _ _ ↦ rfl) hJeq (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun q z hz hzR ↦ hK q z hz ((le_max_left R 1).trans hzR)) (fun _ _ ↦ contDiffAt_const) hJ
    (fun z hz ↦ hKm 1 hz (u z)) (fun z hz ↦ hKm I hz (u z)) hKs hKt (fun _ _ ↦ hi.tames) hJt
    (fun _ _ ↦ hi) hJc' (fun z hz ↦ (hu z hz).of_le (by norm_num))
    (fun q z hz hzR ↦ hFm u z
      (eventuallyEq_zero_of_lt_fst_positiveEndCoord (hur q) hz (by linarith)))
    (fun q ↦ tendstoUniformlyOn_comp_positiveEndChart_zero (hur q))
    (fun q ↦ tendstoUniformlyOn_sliceDefect_zero c (hur q))).1 hFu,
    index_floerConformalSobolevOperator_eq_of_pairOfPants_data _ hH hHs hX hx hnd
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    (fun _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (J' := J)
    (R₁ := R + 1) (R₁' := max R 1) (fun _ _ _ ↦ rfl) hJeq (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun q z hz hzR ↦ hK q z hz ((le_max_left R 1).trans hzR)) (fun _ _ ↦ contDiffAt_const) hJ
    (fun z hz ↦ hKm 1 hz (u z)) (fun z hz ↦ hKm I hz (u z)) hKs hKt (fun _ _ ↦ hi.tames) hJt
    (fun _ _ ↦ hi) hJc' (fun z hz ↦ (hu z hz).of_le (by norm_num))
    (fun q z hz hzR ↦ hFm u z
      (eventuallyEq_zero_of_lt_fst_positiveEndCoord (hur q) hz (by linarith)))
    (fun q ↦ tendstoUniformlyOn_comp_positiveEndChart_zero (hur q))
    (fun q ↦ tendstoUniformlyOn_sliceDefect_zero c (hur q)) hFu⟩

/-- **Pairs of pants with the quadratic model ends have the index of the model.** Let `F` be a
finite-dimensional complex inner product space with the symplectic form `ω = Im ⟪·, ·⟫`, and let
no `c_q` lie in `2πℤ`. Let `(J, K_s, K_t, u)` be data on the pair of pants `S` that agree with the
quadratic model beyond the height `R` of every end `q`: there `J` is the complex structure `i`,
`u = 0`, and `(K_s, K_t)` is the pair-of-pants perturbation of the Hamiltonians `(c_q / 2) ‖y‖²`.
Let `J` tame `ω`, be `C¹` along `u` and compatible with `ω` along `u` over the core, where every
end coordinate is below `R`, let `u` be `C³` and `(K_s, K_t)` be `C²` along `u`. Then the
realization `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator of `(J, K_s, K_t)`
along `u` is Fredholm, of the index of the model operator along the constant map `0`. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc' : ∀ q (k : ℤ), c q ≠ 2 * π * k)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (∀ q, (positiveEndCoord q z).1 < R) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 u z)
    (hur : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 → u z = 0)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1) ∧
      Kt z = fun x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index := by
  -- On the ends the structure is `i`, so `J` is compatible with `ω` along `u` on all of `S`.
  have hJc' := imInnerSymplecticForm_compatible_of_eq_ofComplexModule_on_ends hJr hJc
  -- Read in the positive end chart beyond the height `max R 1`, the structure is `i`.
  have hJeq (q : Puncture) (ζ : ℝ × ℝ) (hζ : max R 1 ≤ ζ.1) :
      J (positiveEndChart q ζ) = fun _ ↦ AlmostComplexStructure.ofComplexModule F :=
    hJr q _ (positiveEndChart_mem_thricePuncturedSphereReal
      (zero_lt_one.trans_le ((le_max_right R 1).trans hζ)))
      (by rw [fst_positiveEndCoord_positiveEndChart]; exact (le_max_left R 1).trans hζ)
  -- First move the map from `0` to `u` for the model data, then the data along `u`.
  obtain ⟨hFu, hmap⟩ := isFredholm_and_index_eq_of_pairOfPants_map_div_two_mul_norm_sq hc' hu hur
  obtain ⟨hF, hdata⟩ := isFredholm_and_index_eq_of_pairOfPants_data_div_two_mul_norm_sq hc' hJ hJt
    hJeq hJc' hu hur hKs hKt hK hFu
  exact ⟨hF, hdata.trans hmap⟩

/-- **Pairs of pants with the quadratic model ends have index zero.** Let `F` be a
finite-dimensional complex inner product space with the symplectic form `ω = Im ⟪·, ·⟫`, and let
`-2π < c_q < 0` at the three ends `q`. Let `(J, K_s, K_t, u)` be data on the pair of pants `S`
that agree with the quadratic model beyond the height `R` of every end: there `J` is the complex
structure `i`, `u = 0`, and `(K_s, K_t)` is the pair-of-pants perturbation of the Hamiltonians
`(c_q / 2) ‖y‖²`. Let `J` tame `ω`, be `C¹` along `u` and compatible with `ω` along `u` over the
core, let `u` be `C³` and `(K_s, K_t)` be `C²` along `u`. Then the realization
`D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator of `(J, K_s, K_t)` along `u`,
which is Fredholm
(`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_div_two_mul_norm_sq`), has
index `0`. -/
theorem index_floerConformalSobolevOperator_eq_zero_of_pairOfPants_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc₀ : ∀ q, -(2 * π) < c q) (hc : ∀ q, c q < 0)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (∀ q, (positiveEndCoord q z).1 < R) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 u z)
    (hur : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 → u z = 0)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1) ∧
      Kt z = fun x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
      0 :=
  (isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_div_two_mul_norm_sq
    (fun q ↦ ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1)
      ⟨by simpa using hc₀ q, by simpa using hc q⟩) hJ hJt hJr hJc hu hur hKs hKt hK).2.trans
    (index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq hc₀ hc)

end TauCeti.SymplecticForm
