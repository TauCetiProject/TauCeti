/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm
public import TauCeti.Geometry.Symplectic.Floer.SpectralGap
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.Normed.Operator.Restrict
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# The linearized Floer operator on the Sobolev spaces of the cylinder

Let `(V, ω)` be a finite-dimensional symplectic vector space and let `D_u` be the linearized Floer
operator (`TauCeti.SymplecticForm.floerLinearization`) along a map `u : ℝ × ℝ → V` of period one
in `t`, a section-level differential operator

`D_u ξ = ∂s ξ + J(z, u z) ∂t ξ + A(z) ξ`,

with zeroth-order part `A = TauCeti.SymplecticForm.floerLinearizationCoeff`. This file realizes
`D_u` as a bounded operator `W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` for every exponent `1 ≤ p < ∞`
(at `p = ∞` its domain is `TauCeti.CylinderSobolev.W1p V ∞`, the closure of the test sections, not
`W^{1,∞}`), and for `p = 2` it proves that it has
finite-dimensional kernel and closed range, the Fredholm property of `D_u` minus the finiteness of
its cokernel, for Floer data that are cylindrical near the ends: equal to `(J₋_t, 0, H₋_t)` for
`s ≤ -R` and to `(J₊_t, 0, H₊_t)` for `s ≥ R`, with `u` asymptotic to nondegenerate one-periodic
orbits of `H₋` at `-∞` and of `H₊` at `+∞`. Floer trajectories (`K = H_t dt` with `J_t`
independent of `s`) are cylindrical near the ends for every `R`, and continuation cylinders are
treated in `TauCeti.Geometry.Symplectic.Floer.Continuation.SobolevRealization`.

* `TauCeti.SymplecticForm.floerJetCoeff` is the coefficient field of `D_u` on jets:
  `(v, v_s, v_t) ↦ v_s + J(z, u z) v_t + A(z) v`, so that on the jet `(ξ, ∂s ξ, ∂t ξ)` of a section
  it gives `D_u ξ` (`TauCeti.SymplecticForm.floerJetCoeff_jet`). At `z` it depends on the data only
  through their values at `z` (`TauCeti.SymplecticForm.floerJetCoeff_congr_data`), it
  translates with the data (`TauCeti.SymplecticForm.floerJetCoeff_comp_add_right`), so it is
  periodic in `t` when they are
  (`TauCeti.SymplecticForm.floerJetCoeff_add_snd_of_periodic`), and moving the
  map by `d` is moving the data: the coefficient field along `u + d` is that along `u` of the data
  read at `y + d(z)`, with `K_t` corrected by `-ω(∂t d(z), ·)`
  (`TauCeti.SymplecticForm.floerJetCoeff_fun_add_eq_comp_add_right`); for a constant
  complex structure `J₀` it is that of `∂s + J₀ ∂t - dX_{K_s}(u) - J₀ dX_{K_t}(u)`
  (`TauCeti.SymplecticForm.floerJetCoeff_const`); it is
  continuous for data that are `C¹` (with `C²` Hamiltonians `K_s`, `K_t`) along the graph of `u`
  (`TauCeti.SymplecticForm.continuous_floerJetCoeff`), and for the datum
  `H_t dt` it is bounded where `u` and the slice defect `∂t u - X_{H_t}(u)` are
  (`TauCeti.SymplecticForm.exists_forall_norm_floerJetCoeff_le`). Where `J(z, ·)` and the
  zeroth-order term `G = -X_{K_s} - J X_{K_t}` have derivatives `J'`, `G'` along `u` and the
  Hamiltonian vector fields are differentiable, it is `(J(z, u z), J'(·) ∂t u + G')`
  (`TauCeti.SymplecticForm.floerJetCoeff_eq_firstOrderJetCoeff`), hence essentially bounded when
  `J`, `J'`, `G'` and `∂t u` are (`TauCeti.SymplecticForm.memLp_top_floerJetCoeff`).
* `TauCeti.SymplecticForm.floerSobolevOperator p` is the resulting operator on the Sobolev space
  `TauCeti.CylinderSobolev.W1p V p` (`TauCeti.SymplecticForm.floerSobolevOperator_def`); for
  `p = 2` this is `TauCeti.CylinderSobolev.H1`, the setting of the Fredholm theory below, and for
  `2 < p < ∞` its elements are continuous sections (`TauCeti.CylinderSobolev.continuousValue`), so
  that the nonlinear Floer operator can be evaluated at `u + ξ`. It acts
  pointwise by the coefficient field (`TauCeti.SymplecticForm.coeFn_floerSobolevOperator`), and on
  the jet of a test section it is `D_u ξ`
  (`TauCeti.SymplecticForm.floerSobolevOperator_jetLp_ae_eq`), provided its coefficients are
  essentially bounded on the cylinder. Conversely, the coefficients of a realization with a right
  inverse are essentially bounded (`TauCeti.SymplecticForm.memLp_floerJetCoeff_of_comp_eq_id`).
  Along `u + d` it is the operator along `u` of the moved data
  (`TauCeti.SymplecticForm.floerSobolevOperator_fun_add_eq_comp_add_right`), and data with the same
  germs along `u` have the same operator along `u`
  (`TauCeti.SymplecticForm.floerSobolevOperator_congr_data_of_eventuallyEq`). In particular data
  that agree near a set have the same coefficients and the same operator along maps into it
  (`TauCeti.SymplecticForm.floerJetCoeff_congr_data_of_eventually_nhdsSet` and
  `TauCeti.SymplecticForm.floerSobolevOperator_congr_data_of_eventually_nhdsSet`).
* For data cylindrical near the ends (`TauCeti.Floer.IsCylindricalNearEnds`), if the loops of `u`
  converge uniformly at both ends and the slice defects `∂t u - X_{H±_t}(u)` of the end data tend
  uniformly to zero at the corresponding end, the coefficients are bounded
  (`TauCeti.SymplecticForm.memLp_floerJetCoeff_of_cylindrical`; for a Floer trajectory,
  `TauCeti.SymplecticForm.memLp_floerJetCoeff`).
* If moreover the asymptotic orbits are nondegenerate, the semi-Fredholm estimate
  `exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_cylindrical`
  holds (`TauCeti.SymplecticForm.exists_hasSemiFredholmEstimate_floerJetCoeff_of_cylindrical`),
  and Peetre's argument on the cylinder
  (`TauCeti.CylinderSobolev.finiteDimensional_ker_jetOperator_comp_subtypeL`,
  `TauCeti.CylinderSobolev.isClosed_range_jetOperator_comp_subtypeL`) gives finite-dimensional
  kernel (`TauCeti.SymplecticForm.finiteDimensional_ker_floerSobolevOperator_of_cylindrical`) and
  closed range (`TauCeti.SymplecticForm.isClosed_range_floerSobolevOperator_of_cylindrical`). For a
  Floer trajectory these are `TauCeti.SymplecticForm.finiteDimensional_ker_floerSobolevOperator`
  and `TauCeti.SymplecticForm.isClosed_range_floerSobolevOperator`. All of these are the case
  `c = 0` of the weighted results below. Along such a `u`, a `C²` section `ξ` of period one in
  `t` that solves `D_u ξ = 0` pointwise and is square integrable on the strip is the value of an
  element of the kernel
  (`TauCeti.SymplecticForm.exists_mem_ker_floerSobolevOperator_valueL_eq_of_floerJetCoeff_eq_zero`).
* For the stationary cylinder operator `D = ∂s + J_t (∂t - S_t)` at a nondegenerate orbit, the
  spectral gap estimate
  `TauCeti.Floer.exists_setIntegral_le_mul_setIntegral_stationaryCylinderOperator` bounds every
  test section in `L²` over the whole strip by `D`
  (`TauCeti.Floer.exists_integral_norm_sq_le_mul_integral_norm_sq_stationaryCylinderOperator`).

The same holds on Sobolev spaces with an exponential weight `e^{κ(s)}` whose slope `c = κ'` is
continuous and equal to constants `δ±` near `±∞`. Multiplication by `e^{κ}` identifies them with the
unweighted spaces, and turns `D_u` into `D_u - c(s)`
(`TauCeti.SymplecticForm.floerLinearization_exp_neg_smul`), realized on `W^{1,2}` as
`TauCeti.SymplecticForm.floerWeightedSobolevOperator`, which acts pointwise by the coefficient
field of `D_u - c(s)` (`TauCeti.SymplecticForm.coeFn_floerWeightedSobolevOperator`), that of
`∂s + J ∂t + (A - c(s))`
(`TauCeti.SymplecticForm.floerJetCoeff_sub_smul_fst_eq_firstOrderJetCoeff`); these coefficients
are bounded whenever those of `D_u` are and the slope is bounded
(`TauCeti.SymplecticForm.memLp_floerJetCoeff_sub_smul_fst`), and the operator depends
Lipschitz-continuously on the slope in operator norm
(`TauCeti.SymplecticForm.norm_floerWeightedSobolevOperator_sub_le`). A weight slope is a quadratic
Hamiltonian: if the inner product is the metric `ω(·, J ·)` of a constant structure `J`, then
`D_u - c(s)` for the data `(J, 0, H dt)` is the unweighted operator of the Hamiltonians
`H_z + (c(s) / 2) ‖·‖²` along `u`
(`floerWeightedSobolevOperator_eq_floerSobolevOperator_add_div_two_mul_norm_sq`, on coefficients
`TauCeti.SymplecticForm.floerJetCoeff_add_div_two_mul_norm_sq`). The weights need not be small:
for data cylindrical near the ends, with `c` constant beyond `±R`, if the fields
`dX_{H±_t}(x±(t)) - δ± J±_t(x±(t))` have nondegenerate return maps (for one-periodic `H±`, `J±`
and `x±`, if `δ±` are not eigenvalues of the asymptotic operators at `x±`), the weighted operator
has finite-dimensional kernel
(`TauCeti.SymplecticForm.finiteDimensional_ker_floerWeightedSobolevOperator_of_cylindrical`) and
closed range (`TauCeti.SymplecticForm.isClosed_range_floerWeightedSobolevOperator_of_cylindrical`);
for a Floer trajectory these are
`TauCeti.SymplecticForm.finiteDimensional_ker_floerWeightedSobolevOperator` and
`TauCeti.SymplecticForm.isClosed_range_floerWeightedSobolevOperator`. Here the asymptotic loops
need only be continuous, and their nondegeneracy as Hamiltonian orbits is replaced by that of the
shifted fields.

The Fredholm property and the index of `D_u` depend only on the asymptotic orbits and on the end
Hamiltonians of the Floer data, and in a unitary trivialization, for Floer data with a Hamiltonian
`H` with a nondegenerate one-periodic orbit `x` at both ends, `D_u` is Fredholm of index zero along
maps `u` from `x` to itself; both are proved by deformation in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm`, which proves
`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical`,
`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical_data`,
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_isNondegenerateFixedPt` and
`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_zero_of_isNondegenerateFixedPt_of_cylindrical`
among others.

The semi-Fredholm estimate for the formal adjoint `D_u^*` on `C²` covector fields is
`TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearizationAdjoint_add`
along a Floer trajectory, with a version for data cylindrical near the ends (suffix
`_of_cylindrical`). In a unitary trivialization the Fredholm property for distinct ends
`x₋ ≠ x₊` follows from a parametrix built from the invertible end models, without the adjoint
(`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical` in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Parametrix`), and for every compatible almost complex
structure it follows by deformation
(`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`). For
compatible data its index is the difference `CZ(H₊, x₊) - CZ(H₋, x₋)` of the Conley–Zehnder
indices of the asymptotic orbits
(`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub` in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.TrajectoryIndex`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm property of `∂s + J ∂t + S(s, t)` along a Floer
  trajectory.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on the semi-Fredholm estimate and Peetre's argument.
-/

public section

noncomputable section

open Filter Set Function MeasureTheory Topology ContinuousLinearMap
open scoped NNReal ENNReal Manifold RealInnerProductSpace

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (jet jet_apply stripMeasure jetLp jetLp_mem_jetClosure coeFn_jetLp)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The coefficient field of the linearized Floer operator on jets: at `z`, the linear map
`(v, v_s, v_t) ↦ v_s + J(z, u z) v_t + A(z) v` (`TauCeti.firstOrderJetCoeff`), where `A` is the
zeroth-order part `TauCeti.SymplecticForm.floerLinearizationCoeff`. -/
def floerJetCoeff (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V × V × V →L[ℝ] V :=
  firstOrderJetCoeff (J z (u z)) (ω.floerLinearizationCoeff J Ks Kt u z)

/-- The definition of the coefficient field of the linearized Floer operator on jets: the
coefficient field `TauCeti.firstOrderJetCoeff` of `∂s + J(z, u z) ∂t + A(z)`. -/
theorem floerJetCoeff_def (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerJetCoeff J Ks Kt u z =
      firstOrderJetCoeff (J z (u z)) (ω.floerLinearizationCoeff J Ks Kt u z) :=
  (rfl)

/-- The coefficient field of the linearized Floer operator, evaluated on a jet. -/
theorem floerJetCoeff_apply (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) (v : V × V × V) :
    ω.floerJetCoeff J Ks Kt u z v =
      v.2.1 + J z (u z) v.2.2 + ω.floerLinearizationCoeff J Ks Kt u z v.1 :=
  firstOrderJetCoeff_apply _ _ v

/-- On the jet `(ξ, ∂s ξ, ∂t ξ)` of a section, the coefficient field gives the linearized Floer
operator `D_u ξ`. -/
@[simp]
theorem floerJetCoeff_jet (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerJetCoeff J Ks Kt u z (jet ξ z) = ω.floerLinearization J Ks Kt u ξ z := by
  simp only [floerJetCoeff_apply, floerLinearization_eq_add, jet_apply, stdComplexLineReal_eq,
    stdComplexLineImag_eq]

/-- **The coefficients of the linearized operator for a constant almost complex structure.** For a
constant `J`, the perturbation `K = H dt` of Hamiltonians `H_z` depending on the domain point and
any map `u`, the coefficient field of the linearized Floer operator on jets at `z` is that of
`∂s + J ∂t - J dX_{H_z}(u)`. -/
theorem floerJetCoeff_const_eq (ω : SymplecticForm V) (J : AlmostComplexStructure V)
    (H : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerJetCoeff (fun _ _ ↦ J.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u z =
      firstOrderJetCoeff J.toLinearMap.toContinuousLinearMap
        (-(J.toLinearMap.toContinuousLinearMap.comp
          (fderiv ℝ (ω.hamiltonianVectorField (H z)) (u z)))) := by
  rw [floerJetCoeff_def]
  congr 1
  ext v
  simp [floerLinearizationCoeff_apply, hamiltonianVectorField_const]

/-- The linearized Floer operator `D_u` along `u`, as an operator from the Sobolev space
`W^{1,p}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.W1p`; for `p = ∞` only the closure of the test
sections, not `W^{1,∞}`) to `Lᵖ(ℝ × S¹, V)`. It is `0` by convention when the coefficients of
`D_u` are not essentially bounded on the cylinder. -/
def floerSobolevOperator (ω : SymplecticForm V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    W1p V p →L[ℝ] Lp V p stripMeasure :=
  (jetOperator p stripMeasure (ω.floerJetCoeff J Ks Kt u)).comp (W1p V p).subtypeL

/-- The definition of the Sobolev realization of the linearized Floer operator: the first-order
operator `TauCeti.jetOperator` of the coefficient field on jets, restricted to
`TauCeti.CylinderSobolev.W1p`. -/
theorem floerSobolevOperator_def (ω : SymplecticForm V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    ω.floerSobolevOperator p J Ks Kt u =
      (jetOperator p stripMeasure (ω.floerJetCoeff J Ks Kt u)).comp (W1p V p).subtypeL :=
  (rfl)

/-- The operator of the coefficient field along `u` has a finite-dimensional kernel when its
realization `D_u` does, by `TauCeti.SymplecticForm.floerSobolevOperator_def`. -/
theorem finiteDimensional_ker_jetOperator_floerJetCoeff {ω : SymplecticForm V} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    [FiniteDimensional ℝ (ω.floerSobolevOperator p J Ks Kt u).ker] :
    FiniteDimensional ℝ
      ((jetOperator p stripMeasure (ω.floerJetCoeff J Ks Kt u)).comp (W1p V p).subtypeL).ker := by
  rw [← floerSobolevOperator_def]
  infer_instance

/-- The operator of the coefficient field along `u`, stabilized by `ι`, is onto when the
stabilized realization `D_u` is, by `TauCeti.SymplecticForm.floerSobolevOperator_def`. -/
theorem surjective_jetOperator_floerJetCoeff_coprod {ω : SymplecticForm V} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {ι : S →L[ℝ] Lp V p stripMeasure}
    (h : Function.Surjective ((ω.floerSobolevOperator p J Ks Kt u).coprod ι)) :
    Function.Surjective
      (((jetOperator p stripMeasure (ω.floerJetCoeff J Ks Kt u)).comp (W1p V p).subtypeL).coprod
        ι) := by
  rwa [← floerSobolevOperator_def]

/-- When the coefficients of `D_u` are essentially bounded on the cylinder, the Sobolev realization
of the linearized Floer operator acts pointwise on an `Lᵖ` jet `x ∈ W^{1,p}` by the coefficient
field. -/
theorem coeFn_floerSobolevOperator (ω : SymplecticForm V) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure) (x : W1p V p) :
    ω.floerSobolevOperator p J Ks Kt u x =ᵐ[stripMeasure]
      fun z ↦ ω.floerJetCoeff J Ks Kt u z ((x : Lp (V × V × V) p stripMeasure) z) :=
  coeFn_jetOperator (p := p) hM x

/-- On the jet of a test section `ξ`, the Sobolev realization of the linearized Floer operator is
`D_u ξ`, when the coefficients of `D_u` are essentially bounded on the cylinder. -/
theorem floerSobolevOperator_jetLp_ae_eq (ω : SymplecticForm V) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure) (ξ : testSection V) :
    ω.floerSobolevOperator p J Ks Kt u
        ⟨jetLp p (testSection V) ξ, jetLp_mem_jetClosure ξ⟩ =ᵐ[stripMeasure]
      ω.floerLinearization J Ks Kt u ξ := by
  filter_upwards [coeFn_floerSobolevOperator ω hM
      ⟨jetLp p (testSection V) ξ, jetLp_mem_jetClosure ξ⟩, coeFn_jetLp p ξ] with z h₁ h₂
  rw [h₁, h₂, floerJetCoeff_jet]

/-- A Sobolev realization of the linearized Floer operator that has a right inverse has
essentially bounded coefficients, as soon as `Lᵖ(ℝ × S¹, V)` is nontrivial: otherwise the
realization is `0` by convention. -/
theorem memLp_floerJetCoeff_of_comp_eq_id (ω : SymplecticForm V) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Nontrivial (Lp V p stripMeasure)] {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} {Q : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQ : (ω.floerSobolevOperator p J Ks Kt u).comp Q = ContinuousLinearMap.id ℝ _) :
    MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure :=
  memLp_of_jetOperator_comp_comp_eq_id (by rwa [floerSobolevOperator_def] at hQ)

/-- The coefficient field of the linearized Floer operator at `z` depends on the Floer data only
through their values at `z`. -/
theorem floerJetCoeff_congr_data (ω : SymplecticForm V) {J J' : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Ks' Kt Kt' : ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V) {z : ℝ × ℝ} (hJ : J z = J' z)
    (hKs : Ks z = Ks' z) (hKt : Kt z = Kt' z) :
    ω.floerJetCoeff J Ks Kt u z = ω.floerJetCoeff J' Ks' Kt' u z :=
  ContinuousLinearMap.ext fun v ↦ by
    simp only [floerJetCoeff_apply, floerLinearizationCoeff_apply, hJ, hKs, hKt]

/-- The coefficient field of the linearized Floer operator at `z` depends on the Floer data only
through their germs at the target point `u z`. -/
theorem floerJetCoeff_congr_data_of_eventuallyEq (ω : SymplecticForm V)
    {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Ks' Kt Kt' : ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V)
    {z : ℝ × ℝ} (hJ : J z =ᶠ[𝓝 (u z)] J' z) (hKs : Ks z =ᶠ[𝓝 (u z)] Ks' z)
    (hKt : Kt z =ᶠ[𝓝 (u z)] Kt' z) :
    ω.floerJetCoeff J Ks Kt u z = ω.floerJetCoeff J' Ks' Kt' u z := by
  rw [floerJetCoeff_def, floerJetCoeff_def,
    ω.floerLinearizationCoeff_congr_data_of_eventuallyEq u hJ hKs hKt, hJ.eq_of_nhds]

/-- The coefficient field of the linearized Floer operator at `z` only depends on the germ of the
map at `z`. -/
theorem floerJetCoeff_congr_of_eventuallyEq (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u u' : ℝ × ℝ → V} {z : ℝ × ℝ}
    (h : u =ᶠ[nhds z] u') :
    ω.floerJetCoeff J Ks Kt u z = ω.floerJetCoeff J Ks Kt u' z := by
  rw [floerJetCoeff_def, floerJetCoeff_def,
    ω.floerLinearizationCoeff_congr_of_eventuallyEq J Ks Kt h, h.eq_of_nhds]

/-- **The linearized operator depends on the data only through their germs along the map.** If the
data `(J, K_s, K_t)` and `(J', K_s', K_t')` agree at every point `z` of the plane near `u z`, then
their linearized Floer operators along `u` are equal. -/
theorem floerSobolevOperator_congr_data_of_eventuallyEq (ω : SymplecticForm V) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Ks' Kt Kt' : ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V)
    (hJ : ∀ z, J z =ᶠ[𝓝 (u z)] J' z) (hKs : ∀ z, Ks z =ᶠ[𝓝 (u z)] Ks' z)
    (hKt : ∀ z, Kt z =ᶠ[𝓝 (u z)] Kt' z) :
    ω.floerSobolevOperator q J Ks Kt u = ω.floerSobolevOperator q J' Ks' Kt' u := by
  rw [floerSobolevOperator_def, floerSobolevOperator_def]
  congr 2
  exact funext fun z ↦ ω.floerJetCoeff_congr_data_of_eventuallyEq u (hJ z) (hKs z) (hKt z)

/-- **Data that agree near a set have the same coefficients along maps into it.** If `J'`, `H'`
agree with `J`, `H` near `K` for all `t`, and `u` takes values in `K`, then the coefficient fields
of the linearized Floer operators of the two data along `u` are equal. -/
theorem floerJetCoeff_congr_data_of_eventually_nhdsSet (ω : SymplecticForm V)
    {J J' : ℝ → V → V →L[ℝ] V} {H H' : ℝ → V → ℝ} {K : Set V}
    (h : ∀ᶠ y in 𝓝ˢ K, ∀ t, J' t y = J t y ∧ H' t y = H t y) {u : ℝ × ℝ → V}
    (hu : ∀ z, u z ∈ K) (z : ℝ × ℝ) :
    ω.floerJetCoeff (fun p ↦ J' p.2) (fun _ _ ↦ 0) (fun p ↦ H' p.2) u z =
      ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z := by
  have hz := (eventually_nhdsSet_iff_forall.1 h) (u z) (hu z)
  exact ω.floerJetCoeff_congr_data_of_eventuallyEq u (hz.mono fun _ hy ↦ (hy z.2).1) .rfl
    (hz.mono fun _ hy ↦ (hy z.2).2)

/-- **Data that agree near a set have the same linearized operator along maps into it.** If `J'`,
`H'` agree with `J`, `H` near `K` for all `t`, and `u` takes values in `K`, then the linearized
Floer operators of the two data along `u` are equal. -/
theorem floerSobolevOperator_congr_data_of_eventually_nhdsSet
    (ω : SymplecticForm V) (q : ℝ≥0∞) [Fact (1 ≤ q)] {J J' : ℝ → V → V →L[ℝ] V}
    {H H' : ℝ → V → ℝ} {K : Set V} (h : ∀ᶠ y in 𝓝ˢ K, ∀ t, J' t y = J t y ∧ H' t y = H t y)
    {u : ℝ × ℝ → V} (hu : ∀ z, u z ∈ K) :
    ω.floerSobolevOperator q (fun p ↦ J' p.2) (fun _ _ ↦ 0) (fun p ↦ H' p.2) u =
      ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u := by
  rw [floerSobolevOperator_def, floerSobolevOperator_def]
  congr 2
  exact funext (ω.floerJetCoeff_congr_data_of_eventually_nhdsSet h hu)

/-- **The coefficient field of a translate.** The coefficient field on jets of the data
`w ↦ (J, K_s, K_t, u) (w + v)` at `z` is that of the data `(J, K_s, K_t, u)` at `z + v`. -/
theorem floerJetCoeff_comp_add_right (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (v z : ℝ × ℝ) :
    ω.floerJetCoeff (fun w ↦ J (w + v)) (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v))
        (fun w ↦ u (w + v)) z =
      ω.floerJetCoeff J Ks Kt u (z + v) :=
  ContinuousLinearMap.ext fun x ↦ by
    simp only [floerJetCoeff_apply, floerLinearizationCoeff_apply, fderiv_comp_add_right]

/-- **The coefficient field is periodic when the data are.** For structures `J_t` and the datum
`H_t dt` of period `c` in `t`, along a map of period `c` in `t`, the coefficient field on jets has
period `c` in `t`. -/
theorem floerJetCoeff_add_snd_of_periodic (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V}
    {H : ℝ → V → ℝ} {u : ℝ × ℝ → V} {c : ℝ} (hJ : Periodic J c) (hH : Periodic H c)
    (hu : ∀ s, Periodic (fun t ↦ u (s, t)) c) (s t : ℝ) :
    ω.floerJetCoeff (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t + c) =
      ω.floerJetCoeff (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
  have h := ω.floerJetCoeff_comp_add_right (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u
    ((0 : ℝ), c) (s, t)
  have hu' : (fun w ↦ u (w + ((0 : ℝ), c))) = u := funext fun ⟨a, b⟩ ↦ by simpa using hu a b
  simp only [Prod.snd_add, add_zero, hJ _, hH _, hu', Prod.mk_add_mk] at h
  exact h.symm

/-- **Moving the map is moving the data.** The coefficient field on jets at `z` along the map
`u + d` is that along `u` of the data read at the moved target point `y + d(z)`, with `K_t`
corrected by the linear function `-ω(∂t d(z), ·)`
(`TauCeti.SymplecticForm.floerLinearizationCoeff_fun_add_eq_comp_add_right`). -/
theorem floerJetCoeff_fun_add_eq_comp_add_right (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u d : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u z) (hd : DifferentiableAt ℝ d z)
    (hKt : ∀ᶠ y in 𝓝 (u z + d z), DifferentiableAt ℝ (Kt z) y) :
    ω.floerJetCoeff J Ks Kt (fun w ↦ u w + d w) z =
      ω.floerJetCoeff (fun w y ↦ J w (y + d w)) (fun w y ↦ Ks w (y + d w))
        (fun w y ↦ Kt w (y + d w) - ω (fderiv ℝ d w stdComplexLineImag) y) u z := by
  rw [floerJetCoeff_def, floerJetCoeff_def,
    ω.floerLinearizationCoeff_fun_add_eq_comp_add_right J Ks Kt hu hd hKt]

/-- **Moving the map is moving the data.** Along a map `u + d`, with `u` and `d` differentiable
and each `K_t(z, ·)` differentiable near `u z + d z`, the Sobolev realization of the linearized
Floer operator is that along `u` of the data read at the moved target point `y + d(z)`, with `K_t`
corrected by the linear function `-ω(∂t d(z), ·)`
(`TauCeti.SymplecticForm.floerJetCoeff_fun_add_eq_comp_add_right`). -/
theorem floerSobolevOperator_fun_add_eq_comp_add_right (ω : SymplecticForm V) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u d : ℝ × ℝ → V}
    (hu : Differentiable ℝ u) (hd : Differentiable ℝ d)
    (hKt : ∀ z, ∀ᶠ y in 𝓝 (u z + d z), DifferentiableAt ℝ (Kt z) y) :
    ω.floerSobolevOperator p J Ks Kt (fun w ↦ u w + d w) =
      ω.floerSobolevOperator p (fun w y ↦ J w (y + d w)) (fun w y ↦ Ks w (y + d w))
        (fun w y ↦ Kt w (y + d w) - ω (fderiv ℝ d w stdComplexLineImag) y) u := by
  rw [floerSobolevOperator_def, floerSobolevOperator_def]
  congr 2
  exact funext fun z ↦ ω.floerJetCoeff_fun_add_eq_comp_add_right J Ks Kt (hu z) (hd z) (hKt z)

/-- For a constant complex structure `J₀`, the coefficient field of the linearized Floer operator
is that of `∂s + J₀ ∂t - dX_{K_s}(u) - J₀ dX_{K_t}(u)`: the term in the derivative of the complex
structure vanishes. -/
theorem floerJetCoeff_const (ω : SymplecticForm V) (J₀ : V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerJetCoeff (fun _ _ ↦ J₀) Ks Kt u z =
      firstOrderJetCoeff J₀ (-fderiv ℝ (ω.hamiltonianVectorField (Ks z)) (u z) -
        J₀.comp (fderiv ℝ (ω.hamiltonianVectorField (Kt z)) (u z))) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [floerJetCoeff_apply, floerLinearizationCoeff_apply, sub_eq_add_neg]

/-- For a constant complex structure `J₀`, the coefficient field of the linearized Floer operator
at `z` depends only on the values of the Hamiltonians `K_s`, `K_t` and of the map at `z`. -/
theorem floerJetCoeff_const_congr (ω : SymplecticForm V) (J₀ : V →L[ℝ] V)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {u u' : ℝ × ℝ → V} {z z' : ℝ × ℝ} (hKs : Ks z = Ks' z')
    (hKt : Kt z = Kt' z') (hu : u z = u' z') :
    ω.floerJetCoeff (fun _ _ ↦ J₀) Ks Kt u z = ω.floerJetCoeff (fun _ _ ↦ J₀) Ks' Kt' u' z' := by
  rw [floerJetCoeff_const, floerJetCoeff_const, hKs, hKt, hu]

/-- The coefficient field of the linearized Floer operator on jets is continuous when the data are
`C¹` (and the Hamiltonians `C²`) along the graph of a `C¹` map `u`. -/
theorem continuous_floerJetCoeff (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 1 u) :
    Continuous (ω.floerJetCoeff J Ks Kt u) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have hJu : ContinuousAt (fun z ↦ J z (u z)) z :=
    (hJ z).continuousAt.comp (f := fun z ↦ (z, u z))
      (continuousAt_id.prodMk hu.continuous.continuousAt)
  exact continuousAt_firstOrderJetCoeff hJu
    (ω.continuousAt_floerLinearizationCoeff (hJ z) (hKs z) (hKt z) hu.contDiffAt)

/-- **The Floer coefficient field in terms of derivatives.** Where `J(z, ·)` and the zeroth-order
term `G(z, ·) = -X_{K_s(z)} - J(z, ·) X_{K_t(z)}` have derivatives `J'` and `G'` at `u z`, and the
Hamiltonian vector fields are differentiable there, the coefficient field of the Sobolev
realization of the linearized Floer operator along `u` is `(J(z, u z), J'(·) ∂t u + G')` at `z`. -/
theorem floerJetCoeff_eq_firstOrderJetCoeff (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    {J'₀ : V →L[ℝ] V →L[ℝ] V} {G'₀ : V →L[ℝ] V} (hJ : HasFDerivAt (J z) J'₀ (u z))
    (hG : HasFDerivAt (ω.floerZerothOrder J Ks Kt z) G'₀ (u z))
    (hKs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (u z))
    (hKt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (u z)) :
    ω.floerJetCoeff J Ks Kt u z =
      firstOrderJetCoeff (J z (u z)) (J'₀.flip (fderiv ℝ u z (0, 1)) + G'₀) := by
  rw [floerJetCoeff_def, floerLinearizationCoeff_eq_flip_add_fderiv_floerZerothOrder ω
    hJ.differentiableAt hKs hKt, hJ.fderiv, hG.fderiv]

/-- **The Floer coefficient field is essentially bounded.** Let `J` be bounded and continuous, and
let `J'`, `G'` be bounded, continuous derivatives in `y` of `J` and of the zeroth-order term
`G = -X_{K_s} - J X_{K_t}` along an almost everywhere strongly measurable map `u`, the Hamiltonian
vector fields being differentiable along `u`. If `∂t u` is essentially bounded, the coefficient
field of the Sobolev realization of the linearized Floer operator along `u` is in `L^∞`. -/
theorem memLp_top_floerJetCoeff (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {μ : Measure (ℝ × ℝ)} (hJc : Continuous (uncurry J)) (hJ'c : Continuous (uncurry J'))
    (hG'c : Continuous (uncurry G')) {u : ℝ × ℝ → V} (hu : AEStronglyMeasurable u μ)
    {B C : ℝ} {K L : ℝ≥0}
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hJ : ∀ z, HasFDerivAt (J z) (J' z (u z)) (u z))
    (hG : ∀ z, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z (u z)) (u z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (u z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (u z))
    (huB : ∀ᵐ z ∂μ, ‖fderiv ℝ u z (0, 1)‖ ≤ B) :
    MemLp (ω.floerJetCoeff J Ks Kt u) ∞ μ := by
  have hcoeff (z : ℝ × ℝ) :=
    ω.floerJetCoeff_eq_firstOrderJetCoeff (hJ z) (hG z) (hKs z) (hKt z)
  rw [funext hcoeff]
  exact memLp_top_firstOrderJetCoeff_flip_add (.of_forall Set.mem_univ) hJc.continuousOn
    hJ'c.continuousOn hG'c.continuousOn hu (aestronglyMeasurable_fderiv_apply_const ℝ u (0, 1))
    (.of_forall fun z ↦ hJC z _) (.of_forall fun z ↦ hJ'K z _) (.of_forall fun z ↦ hG'K z _) huB

/-- For the datum `K = H_t dt`, the zeroth-order part of the linearized Floer operator is bounded
by `‖dJ(u)‖ ‖∂t u - X_{H_t}(u)‖ + ‖J(u)‖ ‖dX_{H_t}(u)‖`. -/
private theorem norm_floerLinearizationCoeff_le (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {J : ℝ × ℝ → V → V →L[ℝ] V} {u : ℝ × ℝ → V} (z : ℝ × ℝ) :
    ‖ω.floerLinearizationCoeff J (fun _ _ ↦ 0) (fun w ↦ H w.2) u z‖ ≤
      ‖fderiv ℝ (J z) (u z)‖ * ‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z‖ +
        ‖J z (u z)‖ * ‖fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (u z)‖ := by
  have hδ : fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (H z.2) (u z) =
      sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z := by
    rw [sliceDefect_def, stdComplexLineImag_eq]
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [floerLinearizationCoeff_apply, hamiltonianVectorField_const, fderiv_zero,
    Pi.zero_apply, zero_apply, sub_zero, hδ]
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ ‖fderiv ℝ (J z) (u z)‖ * ‖v‖ *
          ‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z‖ +
        ‖J z (u z)‖ * (‖fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (u z)‖ * ‖v‖) := by
        gcongr
        · exact (le_opNorm _ _).trans (by gcongr; exact le_opNorm _ _)
        · exact (le_opNorm _ _).trans (by gcongr; exact le_opNorm _ _)
    _ = _ := by ring


/-- For the datum `K = H_t dt` with `H` jointly `C²` and `J_t(y)` a `C¹` family, the coefficient
field of the linearized Floer operator on jets is bounded at the points of the strip where `u` and
its slice defect `∂t u - X_{H_t}(u)` are bounded. -/
theorem exists_forall_norm_floerJetCoeff_le (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (u : ℝ × ℝ → V) (Cu Cδ : ℝ) :
    ∃ B, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖u z‖ ≤ Cu →
      ‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z‖ ≤ Cδ →
        ‖ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) u z‖ ≤ B := by
  set J' : ℝ × ℝ → V → V →L[ℝ] V := fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap
  have hX := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (K := H) hH
  -- The data as continuous functions of `(t, y)`, bounded on the compact set `K`.
  have hdJ : Continuous fun p : ℝ × V ↦
      fderiv ℝ (fun y ↦ (J p.1 y).toLinearMap.toContinuousLinearMap) p.2 :=
    continuous_fderiv_slice_right (f := fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) hJ
  have hdX : Continuous fun p : ℝ × V ↦ fderiv ℝ (ω.hamiltonianVectorField (H p.1)) p.2 :=
    continuous_fderiv_slice_right (f := fun t ↦ ω.hamiltonianVectorField (H t)) hX
  set K : Set (ℝ × V) := Icc 0 1 ×ˢ Metric.closedBall 0 Cu
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 Cu)
  obtain ⟨BJ, hBJ⟩ := hK.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨BdJ, hBdJ⟩ := hK.exists_bound_of_continuousOn hdJ.continuousOn
  obtain ⟨BdX, hBdX⟩ := hK.exists_bound_of_continuousOn hdX.continuousOn
  refine ⟨1 + BJ + (BdJ * Cδ + BJ * BdX), fun ⟨s, t⟩ ht huz hδz ↦ ?_⟩
  have hp : (t, u (s, t)) ∈ K := ⟨ht, mem_closedBall_zero_iff.2 huz⟩
  have hJb : ‖J' (s, t) (u (s, t))‖ ≤ BJ := hBJ (t, u (s, t)) hp
  have hdJb : ‖fderiv ℝ (J' (s, t)) (u (s, t))‖ ≤ BdJ := hBdJ (t, u (s, t)) hp
  have hdXb : ‖fderiv ℝ (ω.hamiltonianVectorField (H t)) (u (s, t))‖ ≤ BdX :=
    hBdX (t, u (s, t)) hp
  have hA_le : ‖ω.floerLinearizationCoeff J' (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)‖ ≤
      BdJ * Cδ + BJ * BdX :=
    (norm_floerLinearizationCoeff_le ω (H := H) (J := J') (u := u) (s, t)).trans (add_le_add
      (mul_le_mul hdJb hδz (norm_nonneg _)
        ((norm_nonneg (fderiv ℝ (J' (s, t)) (u (s, t)))).trans hdJb))
      (mul_le_mul hJb hdXb (norm_nonneg _) ((norm_nonneg (J' (s, t) (u (s, t)))).trans hJb)))
  exact (norm_firstOrderJetCoeff_le _ _).trans (add_le_add (add_le_add le_rfl hJb) hA_le)

/-- If the loops of a map `v` converge uniformly on `[0, 1]` to a loop continuous on `[0, 1]` and
its slice defects for a jointly `C²` Hamiltonian `H` tend uniformly to zero, then far out, over
the band `t ∈ [0, 1]`, the coefficient field on jets of the cylindrical datum `H_t dt` along `v`,
with a `C¹` family `J_t` of structures, is bounded. -/
theorem exists_eventually_norm_floerJetCoeff_le (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} {x : ℝ → V} (hx : ContinuousOn x (Icc 0 1))
    (hvx : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) v
      (s, t)) 0 atTop (Icc 0 1)) :
    ∃ B, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v (s, t)‖ ≤ B := by
  -- Far out, `v` and its slice defect are bounded over the band, near their limits.
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hx
    (g := Prod.snd) continuous_snd hvx
  obtain ⟨Cδ, hCδ⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn
    continuousOn_const (g := Prod.snd) continuous_snd hδ
  obtain ⟨B, hB⟩ := ω.exists_forall_norm_floerJetCoeff_le hH hJ v Cu Cδ
  exact ⟨B, (hCu.and hCδ).mono fun s hs t ht ↦ hB (s, t) ht (hs.1 t ht) (hs.2 t ht)⟩

/-- **The coefficients of the linearized Floer operator are bounded for Floer data cylindrical
near the ends.** Let the data `(J, K_s, K_t)` be `C¹` (with `C²` Hamiltonians) along the graph of a
`C¹` map `u`, and equal to `(J₋_t, 0, H₋_t)` for `s ≤ -R` and to `(J₊_t, 0, H₊_t)` for `s ≥ R`,
for jointly `C²` Hamiltonians `H±` and `C¹` families `J±_t(y)` of almost complex structures, as for
a continuation cylinder. If the loops of `u` converge uniformly at both ends, and the slice defects
`∂t u - X_{H±_t}(u)` of the end data tend uniformly to zero at the corresponding end, then the
coefficient field of the linearized Floer operator on jets is essentially bounded on the
cylinder. -/
theorem memLp_floerJetCoeff_of_cylindrical (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) (hu : ContDiff ℝ 1 u)
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm))
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    {xm : ℝ → V} (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp))
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    {xp : ℝ → V} (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    MemLp (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
      stripMeasure := by
  set M := ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u
    with hM_def
  have hM : Continuous M := ω.continuous_floerJetCoeff hcyl.contDiffAt_almostComplex
    hcyl.contDiffAt_hamiltonianS hcyl.contDiffAt_hamiltonianT hu
  obtain ⟨Cu, hCu⟩ := exists_forall_norm_le_of_tendstoUniformlyOn isCompact_Icc
    hu.continuous.continuousOn huxm huxp
  -- Far out on each end the slice defect of the end data is at most `1`.
  obtain ⟨Sm, hSm⟩ := eventually_atBot.1 ((Metric.tendstoUniformlyOn_iff.1 hδm) 1 one_pos)
  obtain ⟨Sp, hSp⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hδp) 1 one_pos)
  obtain ⟨Bm, hBm⟩ := ω.exists_forall_norm_floerJetCoeff_le hHm hJm u Cu 1
  obtain ⟨Bp, hBp⟩ := ω.exists_forall_norm_floerJetCoeff_le hHp hJp u Cu 1
  obtain ⟨B₀, hB₀⟩ := ((isCompact_Icc (a := min Sm (-R)) (b := max Sp R)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hM.continuousOn
  refine memLp_top_of_bound hM.aestronglyMeasurable (max B₀ (max Bm Bp)) ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  obtain ⟨s, t⟩ := z
  have ht : t ∈ Icc (0 : ℝ) 1 := hz.2
  have hδ {H : ℝ → V → ℝ} (h : dist ((0 : ℝ → V) t)
      (sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) < 1) :
      ‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)‖ ≤ 1 := by
    rw [Pi.zero_apply, dist_zero_left] at h
    exact h.le
  rcases le_or_gt s (min Sm (-R)) with hs | hs
  · -- Beyond `-R` the coefficient field is that of the end data `(J₋_t, 0, H₋_t)`.
    have hsR : s ≤ -R := hs.trans (min_le_right _ _)
    rw [hM_def, ω.floerJetCoeff_congr_data u
      (J' := fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (Ks' := fun _ _ ↦ 0)
      (Kt' := fun w ↦ Hm w.2) (by simp only [hcyl.almostComplex_eq_of_le_neg (s, t) hsR])
      (hcyl.hamiltonianS_eq_zero (s, t) fun h ↦ absurd h.1 (not_lt.2 hsR))
      (hcyl.hamiltonianT_eq_of_le_neg (s, t) hsR)]
    exact le_max_of_le_right (le_max_of_le_left (hBm (s, t) ht (hCu s t ht)
      (hδ (hSm s (hs.trans (min_le_left _ _)) t ht))))
  rcases le_or_gt (max Sp R) s with hs' | hs'
  · -- Beyond `R` the coefficient field is that of the end data `(J₊_t, 0, H₊_t)`.
    have hsR : R ≤ s := (le_max_right _ _).trans hs'
    rw [hM_def, ω.floerJetCoeff_congr_data u
      (J' := fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (Ks' := fun _ _ ↦ 0)
      (Kt' := fun w ↦ Hp w.2) (by simp only [hcyl.almostComplex_eq_of_le (s, t) hsR])
      (hcyl.hamiltonianS_eq_zero (s, t) fun h ↦ absurd h.2 (not_lt.2 hsR))
      (hcyl.hamiltonianT_eq_of_le (s, t) hsR)]
    exact le_max_of_le_right (le_max_of_le_right (hBp (s, t) ht (hCu s t ht)
      (hδ (hSp s ((le_max_left _ _).trans hs') t ht))))
  · exact le_max_of_le_left (hB₀ (s, t) ⟨⟨hs.le, hs'.le⟩, ht⟩)

/-- **The coefficients of the linearized Floer operator along a Floer trajectory are bounded.**
Let `H` be a jointly `C²` Hamiltonian, `J_t(y)` a `C¹` family of almost complex structures and
`u` a `C¹` map whose loops converge uniformly to loops `xm` at `-∞` and `xp` at `+∞`, with slice
defect `∂t u - X_{H_t}(u)` tending uniformly to zero at both ends. Then the coefficient field of
the linearized Floer operator of the datum `K = H_t dt` is essentially bounded on the cylinder. -/
theorem memLp_floerJetCoeff (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {xm xp : ℝ → V}
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    MemLp (ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u) ∞ stripMeasure :=
  ω.memLp_floerJetCoeff_of_cylindrical
    (Floer.isCylindricalNearEnds_comp_snd hJ hH (R := 0) u) hu hH hJ huxm hδm hH hJ huxp hδp

/-! ### The operator on exponentially weighted Sobolev spaces -/

/-- The linearized Floer operator `D_u` along `u`, conjugated by an exponential weight `e^{κ(s)}`
of slope `c = κ'`, as an operator from `W^{1,2}(ℝ × S¹, V)` to `L²(ℝ × S¹, V)`: the first-order
operator `ξ ↦ D_u ξ - c(s) ξ`. Since `D_u (e^{-κ} ξ) = e^{-κ} (D_u ξ - κ' ξ)`
(`TauCeti.SymplecticForm.floerLinearization_exp_neg_smul`), it is `D_u` acting between the
Sobolev spaces with weight `e^{κ(s)}`, read through multiplication by `e^{κ(s)}`. It is `0` by
convention when its coefficients are not essentially bounded on the cylinder. -/
def floerWeightedSobolevOperator (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (c : ℝ → ℝ) : H1 V →L[ℝ] Lp V 2 stripMeasure :=
  (jetOperator 2 stripMeasure fun z ↦
    ω.floerJetCoeff J Ks Kt u z - c z.1 • fst ℝ V (V × V)).comp (H1 V).subtypeL

/-- The definition of `TauCeti.SymplecticForm.floerWeightedSobolevOperator`: the first-order
operator `TauCeti.jetOperator` of the coefficient field of `D_u - c(s)` on jets,
restricted to `TauCeti.CylinderSobolev.H1`. -/
theorem floerWeightedSobolevOperator_def (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (c : ℝ → ℝ) :
    ω.floerWeightedSobolevOperator J Ks Kt u c =
      (jetOperator 2 stripMeasure fun z ↦
        ω.floerJetCoeff J Ks Kt u z - c z.1 • fst ℝ V (V × V)).comp (H1 V).subtypeL :=
  (rfl)

/-- The coefficient field of `D_u - r` on jets is that of `∂s + J(z, u z) ∂t + (A(z) - r)`, for the
zeroth-order part `A = TauCeti.SymplecticForm.floerLinearizationCoeff`; for `r = 0` this is
`TauCeti.SymplecticForm.floerJetCoeff_def`. -/
theorem floerJetCoeff_sub_smul_fst_eq_firstOrderJetCoeff (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (r : ℝ) (z : ℝ × ℝ) :
    ω.floerJetCoeff J Ks Kt u z - r • fst ℝ V (V × V) = firstOrderJetCoeff (J z (u z))
      (ω.floerLinearizationCoeff J Ks Kt u z - r • ContinuousLinearMap.id ℝ V) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sub_apply, smul_apply, floerJetCoeff_apply, coe_fst', firstOrderJetCoeff_apply,
    coe_id', id_eq]
  abel

/-- Without weight, the weighted operator is the Sobolev realization of `D_u`. -/
@[simp]
theorem floerWeightedSobolevOperator_zero (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    ω.floerWeightedSobolevOperator J Ks Kt u 0 = ω.floerSobolevOperator 2 J Ks Kt u := by
  simp only [floerWeightedSobolevOperator_def, floerSobolevOperator_def, Pi.zero_apply, zero_smul,
    sub_zero]

section Quadratic

/-! ### A weight slope as a quadratic Hamiltonian -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ω : SymplecticForm E} {J : AlmostComplexStructure E} {H : ℝ × ℝ → E → ℝ}


/-- **A weight slope is a quadratic Hamiltonian, on coefficients.** If the inner product of `E` is
the metric `ω(·, J ·)`, then for the constant structure `J`, the perturbation `K = H dt` of
Hamiltonians `H_z` and any map `u`, the coefficient field at `z = (s, t)` of `D_u - c(s)` on jets
is that of the linearized operator of the Hamiltonians `H_z + (c(s) / 2) ‖·‖²`, as soon as `H_z`
is differentiable and `X_{H_z}` is differentiable at `u z`. -/
theorem floerJetCoeff_add_div_two_mul_norm_sq (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    {u : ℝ × ℝ → E} {z : ℝ × ℝ} (hH : Differentiable ℝ (H z))
    (hX : DifferentiableAt ℝ (ω.hamiltonianVectorField (H z)) (u z)) (c : ℝ → ℝ) :
    ω.floerJetCoeff (fun _ _ ↦ J.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun z x ↦ H z x + c z.1 / 2 * ‖x‖ ^ 2) u z =
      ω.floerJetCoeff (fun _ _ ↦ J.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u z -
        c z.1 • fst ℝ E (E × E) := by
  rw [floerJetCoeff_const_eq, floerJetCoeff_const_eq,
    neg_comp_fderiv_hamiltonianVectorField_add_div_two_mul_norm_sq hg hH hX (c z.1)]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [sub_eq_add_neg, add_assoc]

/-- **A weight slope is a quadratic Hamiltonian.** If the inner product of `E` is the metric
`ω(·, J ·)`, the Hamiltonians `H_z` are differentiable and their Hamiltonian vector fields are
differentiable along a map `u`, then the linearized Floer operator of the data `(J, 0, H dt)` along
`u`, conjugated by the exponential weight `e^{κ(s)}` of slope `c = κ'`, is the linearized operator
of the Hamiltonians `H_z + (c(s) / 2) ‖·‖²` along `u`, on `W^{1,2}(ℝ × S¹, E)`. -/
theorem floerWeightedSobolevOperator_eq_floerSobolevOperator_add_div_two_mul_norm_sq
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hH : ∀ z, Differentiable ℝ (H z)) {u : ℝ × ℝ → E}
    (hX : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (H z)) (u z)) (c : ℝ → ℝ) :
    ω.floerWeightedSobolevOperator (fun _ _ ↦ J.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        H u c =
      ω.floerSobolevOperator 2 (fun _ _ ↦ J.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun z x ↦ H z x + c z.1 / 2 * ‖x‖ ^ 2) u := by
  have hcoeff : (fun z ↦ ω.floerJetCoeff (fun _ _ ↦ J.toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) H u z - c z.1 • fst ℝ E (E × E)) =
      ω.floerJetCoeff (fun _ _ ↦ J.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun z x ↦ H z x + c z.1 / 2 * ‖x‖ ^ 2) u := by
    funext z
    exact (floerJetCoeff_add_div_two_mul_norm_sq hg (hH z) (hX z) c).symm
  rw [floerWeightedSobolevOperator_def, floerSobolevOperator_def, hcoeff]

end Quadratic

/-- The weighted operator acts pointwise by the coefficient field of `D_u - c(s)` on jets, when
these coefficients are essentially bounded on the cylinder. -/
theorem coeFn_floerWeightedSobolevOperator (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {c : ℝ → ℝ}
    (hM : MemLp (fun z ↦ ω.floerJetCoeff J Ks Kt u z - c z.1 • fst ℝ V (V × V)) ∞ stripMeasure)
    (x : H1 V) :
    ω.floerWeightedSobolevOperator J Ks Kt u c x =ᵐ[stripMeasure] fun z ↦
      (ω.floerJetCoeff J Ks Kt u z - c z.1 • fst ℝ V (V × V))
        ((x : Lp (V × V × V) 2 stripMeasure) z) :=
  coeFn_jetOperator (p := 2) hM x

/-- On the jet of a test section `ξ`, the weighted operator is `D_u ξ - c(s) ξ`, when its
coefficients are essentially bounded on the cylinder. -/
theorem floerWeightedSobolevOperator_jetLp_ae_eq (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {c : ℝ → ℝ}
    (hM : MemLp (fun z ↦ ω.floerJetCoeff J Ks Kt u z - c z.1 • fst ℝ V (V × V)) ∞ stripMeasure)
    (ξ : testSection V) :
    ω.floerWeightedSobolevOperator J Ks Kt u c
        ⟨jetLp 2 (testSection V) ξ, jetLp_mem_jetClosure ξ⟩ =ᵐ[stripMeasure]
      fun z ↦ ω.floerLinearization J Ks Kt u ξ z - c z.1 • (ξ : ℝ × ℝ → V) z := by
  filter_upwards [coeFn_floerWeightedSobolevOperator ω hM
      ⟨jetLp 2 (testSection V) ξ, jetLp_mem_jetClosure ξ⟩, coeFn_jetLp 2 ξ] with z h₁ h₂
  rw [h₁, h₂]
  simp only [sub_apply, smul_apply, coe_fst', floerJetCoeff_jet]
  simp only [jet_apply]

/-- **The coefficients of the weighted linearized Floer operator are bounded.** If the coefficient
field of `D_u` on jets is essentially bounded on the cylinder, for instance under the hypotheses of
`TauCeti.SymplecticForm.memLp_floerJetCoeff_of_cylindrical`, then so is that of `D_u - c(s)`, for a
measurable bounded `c : ℝ → ℝ`. -/
theorem memLp_floerJetCoeff_sub_smul_fst (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure) {c : ℝ → ℝ} (hc : Measurable c)
    {B : ℝ} (hB : ∀ s, ‖c s‖ ≤ B) :
    MemLp (fun z ↦ ω.floerJetCoeff J Ks Kt u z - c z.1 • fst ℝ V (V × V)) ∞ stripMeasure := by
  refine hM.sub (memLp_top_of_bound ((hc.comp measurable_fst).aestronglyMeasurable.smul
    aestronglyMeasurable_const) B (Eventually.of_forall fun z ↦ ?_))
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ V (V × V))
    (norm_nonneg _)).trans ((mul_one _).trans_le (hB z.1))

/-- **The coefficients of the weighted operator are essentially bounded for Floer data cylindrical
near the ends.** Under the hypotheses of `memLp_floerJetCoeff_of_cylindrical`, for a continuous
slope `c` equal to `δm` for `s ≤ -R` and to `δp` for `s ≥ R`, the coefficient field of `D_u - c(s)`
on jets is essentially bounded. -/
theorem memLp_floerJetCoeff_sub_smul_fst_of_cylindrical (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) (hu : ContDiff ℝ 1 u)
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm))
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    {xm : ℝ → V} (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp))
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    {xp : ℝ → V} (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {c : ℝ → ℝ} (hc : Continuous c) {δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp) :
    MemLp (fun z ↦ ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z -
      c z.1 • fst ℝ V (V × V)) ∞ stripMeasure := by
  obtain ⟨B, hB⟩ := hc.exists_forall_norm_le_of_eventually_eq
    (eventually_atBot.2 ⟨-R, hcm⟩) (eventually_atTop.2 ⟨R, hcp⟩)
  exact ω.memLp_floerJetCoeff_sub_smul_fst
    (ω.memLp_floerJetCoeff_of_cylindrical hcyl hu hHm hJm huxm hδm hHp hJp huxp hδp)
    hc.measurable hB

/-- **The weighted operator depends Lipschitz-continuously on the slope.** For measurable slopes
`c` and `c'` with `|c s - c' s| ≤ B` for every `s`, the operators `D_u - c(s)` and `D_u - c'(s)`
on `W^{1,2}(ℝ × S¹, V)` differ by at most `B` in operator norm. -/
theorem norm_floerWeightedSobolevOperator_sub_le (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {c c' : ℝ → ℝ}
    (hc : Measurable c) (hc' : Measurable c') {B : ℝ} (hB : ∀ s, |c s - c' s| ≤ B) :
    ‖ω.floerWeightedSobolevOperator J Ks Kt u c -
        ω.floerWeightedSobolevOperator J Ks Kt u c'‖ ≤ B := by
  -- The two coefficient fields differ by the bounded field `(c' - c)(s) • fst`.
  have hMD : ∀ z : ℝ × ℝ, ω.floerJetCoeff J Ks Kt u z - c z.1 • fst ℝ V (V × V) -
      (ω.floerJetCoeff J Ks Kt u z - c' z.1 • fst ℝ V (V × V)) =
        (c' z.1 - c z.1) • fst ℝ V (V × V) := fun z ↦ by module
  simp only [floerWeightedSobolevOperator_def]
  refine (norm_comp_subtypeL_sub_comp_subtypeL_le _ _ _).trans
    (norm_jetOperator_sub_le_of_ae_norm_sub_le ?_ ((abs_nonneg _).trans (hB 0))
      (Eventually.of_forall fun z ↦ ?_))
  · exact (((hc'.comp measurable_fst).sub (hc.comp measurable_fst)).aestronglyMeasurable.smul
      aestronglyMeasurable_const).congr (Eventually.of_forall fun z ↦ (hMD z).symm)
  · rw [hMD, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_fst_le ℝ V (V × V))).trans (hB z.1)

/-- **The weighted semi-Fredholm estimate for Floer data cylindrical near the ends**, in the form
`TauCeti.CylinderSobolev.HasSemiFredholmEstimate` consumed by Peetre's argument on the cylinder:
the estimate
`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_cylindrical` for
the coefficient field of `D_u - c(s)` on jets. -/
theorem exists_hasSemiFredholmEstimate_floerJetCoeff_sub_smul_fst_of_cylindrical
    (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) (hu : ContDiff ℝ 1 u)
    (hJu : ∀ z, ω.Compatible (J z (u z))) {c : ℝ → ℝ} (hc : Continuous c) {δm δp : ℝ}
    (hcm : ∀ s ≤ -R, c s = δm) (hcp : ∀ s, R ≤ s → c s = δp)
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm)) {xm : ℝ → V} (hxm : Continuous xm)
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (Jm t (xm t)))
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) -
        δm • (Jm t (xm t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp)) {xp : ℝ → V} (hxp : Continuous xp)
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxp : ∀ t, ω.Compatible (Jp t (xp t)))
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) -
        δp • (Jp t (xp t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ∃ C T : ℝ, HasSemiFredholmEstimate (fun z ↦ ω.floerJetCoeff
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z -
        c z.1 • fst ℝ V (V × V)) C T := by
  obtain ⟨C, -, T, hest⟩ :=
    ω.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_cylindrical
      hcyl hu hJu hc hcm hcp hHm hxm hJm hJxm hdetm huxm hδm hHp hxp hJp hJxp hdetp huxp hδp
  refine ⟨C, T, hasSemiFredholmEstimate_iff.2 fun ξ hξ hper a b hab hvan ↦ ?_⟩
  simp only [sub_apply, smul_apply, coe_fst', floerJetCoeff_jet]
  simpa only [jet_apply, stdComplexLineReal_eq, stdComplexLineImag_eq] using
    hest hξ hper hab hvan

/-- **The weighted linearized Floer operator for data cylindrical near the ends has
finite-dimensional kernel.** Let the Floer data be cylindrical near the ends, equal to
`(J₋_t, 0, H₋_t)` for `s ≤ -R` and to `(J₊_t, 0, H₊_t)` for `s ≥ R`, and let the loops of `u`
converge uniformly to continuous loops `xm` at `-∞` and `xp` at `+∞`, with the slice defects of
the end data tending to zero there, as in
`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_cylindrical`. Let
the slope `c` of the weight be continuous and equal to `δm` for `s ≤ -R` and to `δp` for `s ≥ R`,
where the shifted fields `dX_{H±_t}(x±(t)) - δ± J±_t(x±(t))` have nondegenerate return maps; for
one-periodic `H±`, `J±` and `x±` this says that `δ±` are not eigenvalues of the asymptotic
operators at `x±`. Then the realization `D_u - c(s) : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of `D_u`
conjugated by the weight `e^{κ(s)}`, `κ' = c`, has finite-dimensional kernel. -/
theorem finiteDimensional_ker_floerWeightedSobolevOperator_of_cylindrical
    (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) (hu : ContDiff ℝ 1 u)
    (hJu : ∀ z, ω.Compatible (J z (u z))) {c : ℝ → ℝ} (hc : Continuous c) {δm δp : ℝ}
    (hcm : ∀ s ≤ -R, c s = δm) (hcp : ∀ s, R ≤ s → c s = δp)
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm)) {xm : ℝ → V} (hxm : Continuous xm)
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (Jm t (xm t)))
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) -
        δm • (Jm t (xm t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp)) {xp : ℝ → V} (hxp : Continuous xp)
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxp : ∀ t, ω.Compatible (Jp t (xp t)))
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) -
        δp • (Jp t (xp t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    FiniteDimensional ℝ (ω.floerWeightedSobolevOperator
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u c).ker := by
  obtain ⟨C, T, hest⟩ :=
    ω.exists_hasSemiFredholmEstimate_floerJetCoeff_sub_smul_fst_of_cylindrical
      hcyl hu hJu hc hcm hcp hHm hxm hJm hJxm hdetm huxm hδm hHp hxp hJp hJxp hdetp huxp hδp
  exact finiteDimensional_ker_jetOperator_comp_subtypeL
    (ω.memLp_floerJetCoeff_sub_smul_fst_of_cylindrical hcyl hu hHm hJm huxm hδm hHp hJp huxp hδp
      hc hcm hcp) hest

/-- **The weighted linearized Floer operator for data cylindrical near the ends has closed
range.** Under the hypotheses of
`TauCeti.SymplecticForm.finiteDimensional_ker_floerWeightedSobolevOperator_of_cylindrical`, the
realization `D_u - c(s) : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of `D_u` conjugated by the weight
`e^{κ(s)}`, `κ' = c`, has closed range. -/
theorem isClosed_range_floerWeightedSobolevOperator_of_cylindrical
    (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) (hu : ContDiff ℝ 1 u)
    (hJu : ∀ z, ω.Compatible (J z (u z))) {c : ℝ → ℝ} (hc : Continuous c) {δm δp : ℝ}
    (hcm : ∀ s ≤ -R, c s = δm) (hcp : ∀ s, R ≤ s → c s = δp)
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm)) {xm : ℝ → V} (hxm : Continuous xm)
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (Jm t (xm t)))
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) -
        δm • (Jm t (xm t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp)) {xp : ℝ → V} (hxp : Continuous xp)
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxp : ∀ t, ω.Compatible (Jp t (xp t)))
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) -
        δp • (Jp t (xp t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    IsClosed ((ω.floerWeightedSobolevOperator
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u c).range :
        Set (Lp V 2 stripMeasure)) := by
  obtain ⟨C, T, hest⟩ :=
    ω.exists_hasSemiFredholmEstimate_floerJetCoeff_sub_smul_fst_of_cylindrical
      hcyl hu hJu hc hcm hcp hHm hxm hJm hJxm hdetm huxm hδm hHp hxp hJp hJxp hdetp huxp hδp
  exact isClosed_range_jetOperator_comp_subtypeL
    (ω.memLp_floerJetCoeff_sub_smul_fst_of_cylindrical hcyl hu hHm hJm huxm hδm hHp hJp huxp hδp
      hc hcm hcp) hest

/-- **The weighted linearized Floer operator along a Floer trajectory has finite-dimensional
kernel.** Let `u` be a Floer trajectory of `K = H_t dt`, with loops converging uniformly to
continuous loops `xm` at `-∞` and `xp` at `+∞` and slice defect tending to zero at both ends, as
in `exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add`, and let the
slope `c` of the weight be continuous and equal to `δm` near `-∞` and to `δp` near `+∞`, where
the shifted fields `dX_{H_t}(x±(t)) - δ± J_t(x±(t))` have nondegenerate return maps; for
one-periodic `H`, `J` and `x±` this says that `δ±` are not eigenvalues of the asymptotic operators
at `x±`. Then the realization
`D_u - c(s) : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of `D_u` conjugated by the weight `e^{κ(s)}`,
`κ' = c`, has finite-dimensional kernel. -/
theorem finiteDimensional_ker_floerWeightedSobolevOperator (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {xm xp : ℝ → V} (hxm : Continuous xm)
    (hxp : Continuous xp) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J t (xm t))) (hJxp : ∀ t, ω.Compatible (J t (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hJu : ∀ z, ω.Compatible (J z.2 (u z)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {c : ℝ → ℝ} (hc : Continuous c) {R δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (xm t) -
        δm • (J t (xm t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (xp t) -
        δp • (J t (xp t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    FiniteDimensional ℝ (ω.floerWeightedSobolevOperator
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        u c).ker :=
  ω.finiteDimensional_ker_floerWeightedSobolevOperator_of_cylindrical
    (Floer.isCylindricalNearEnds_comp_snd hJ hH (R := R) u) hu hJu hc hcm hcp hH hxm hJ hJxm hdetm
    huxm hδm hH hxp hJ hJxp hdetp huxp hδp

/-- **The weighted linearized Floer operator along a Floer trajectory has closed range.** Under
the hypotheses of `TauCeti.SymplecticForm.finiteDimensional_ker_floerWeightedSobolevOperator`,
the realization `D_u - c(s) : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of `D_u` conjugated by the
weight `e^{κ(s)}`, `κ' = c`, has closed range. -/
theorem isClosed_range_floerWeightedSobolevOperator (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {xm xp : ℝ → V} (hxm : Continuous xm)
    (hxp : Continuous xp) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J t (xm t))) (hJxp : ∀ t, ω.Compatible (J t (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hJu : ∀ z, ω.Compatible (J z.2 (u z)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {c : ℝ → ℝ} (hc : Continuous c) {R δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (xm t) -
        δm • (J t (xm t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (xp t) -
        δp • (J t (xp t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    IsClosed ((ω.floerWeightedSobolevOperator
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        u c).range : Set (Lp V 2 stripMeasure)) :=
  ω.isClosed_range_floerWeightedSobolevOperator_of_cylindrical
    (Floer.isCylindricalNearEnds_comp_snd hJ hH (R := R) u) hu hJu hc hcm hcp hH hxm hJ hJxm hdetm
    huxm hδm hH hxp hJ hJxp hdetp huxp hδp

/-! ### The unweighted operator -/

/-- **The semi-Fredholm estimate for Floer data cylindrical near the ends**, in the form consumed
by Peetre's argument on the cylinder: under the hypotheses of
`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_cylindrical`,
the coefficient field of the linearized Floer operator on jets satisfies
`TauCeti.CylinderSobolev.HasSemiFredholmEstimate`. -/
theorem exists_hasSemiFredholmEstimate_floerJetCoeff_of_cylindrical (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) (hu : ContDiff ℝ 1 u)
    (hJu : ∀ z, ω.Compatible (J z (u z))) {Km : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm)) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (Jm t (xm t)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1)) {Kp : ℝ≥0}
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxp : ∀ t, ω.Compatible (Jp t (xp t)))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ∃ C T : ℝ, HasSemiFredholmEstimate
      (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) C T := by
  obtain ⟨C, -, T, hest⟩ :=
    ω.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_cylindrical hcyl hu
      hJu hXm hHm hxm hndm hJm hJxm huxm hδm hXp hHp hxp hndp hJp hJxp huxp hδp
  refine ⟨C, T, hasSemiFredholmEstimate_iff.2 fun ξ hξ hper a b hab hvan ↦ ?_⟩
  simpa only [floerJetCoeff_jet, stdComplexLineReal_eq, stdComplexLineImag_eq] using
    hest hξ hper hab hvan

/-- **The linearized Floer operator for data cylindrical near the ends has finite-dimensional
kernel on `W^{1,2}`.** Under the hypotheses of the semi-Fredholm estimate
`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_cylindrical`
(Floer data equal to `(J₋_t, 0, H₋_t)` for `s ≤ -R` and to `(J₊_t, 0, H₊_t)` for `s ≥ R`, and a map
`u` asymptotic to nondegenerate one-periodic orbits of `H₋` at `-∞` and of `H₊` at `+∞`), the
realization `D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized Floer operator has
finite-dimensional kernel. This is the case `c = 0` of
`TauCeti.SymplecticForm.finiteDimensional_ker_floerWeightedSobolevOperator_of_cylindrical`. -/
theorem finiteDimensional_ker_floerSobolevOperator_of_cylindrical (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) (hu : ContDiff ℝ 1 u)
    (hJu : ∀ z, ω.Compatible (J z (u z))) {Km : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm)) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (Jm t (xm t)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1)) {Kp : ℝ≥0}
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxp : ∀ t, ω.Compatible (Jp t (xp t)))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker := by
  obtain ⟨C, T, hest⟩ := ω.exists_hasSemiFredholmEstimate_floerJetCoeff_of_cylindrical hcyl hu
    hJu hXm hHm hxm hndm hJm hJxm huxm hδm hXp hHp hxp hndp hJp hJxp huxp hδp
  exact finiteDimensional_ker_jetOperator_comp_subtypeL
    (ω.memLp_floerJetCoeff_of_cylindrical hcyl hu hHm hJm huxm hδm hHp hJp huxp hδp) hest

/-- **The linearized Floer operator for data cylindrical near the ends has closed range on
`W^{1,2}`.** Under the hypotheses of
`TauCeti.SymplecticForm.finiteDimensional_ker_floerSobolevOperator_of_cylindrical`, the realization
`D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized Floer operator has closed range.
This is the case `c = 0` of
`TauCeti.SymplecticForm.isClosed_range_floerWeightedSobolevOperator_of_cylindrical`. -/
theorem isClosed_range_floerSobolevOperator_of_cylindrical (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) (hu : ContDiff ℝ 1 u)
    (hJu : ∀ z, ω.Compatible (J z (u z))) {Km : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm)) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (Jm t (xm t)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1)) {Kp : ℝ≥0}
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxp : ∀ t, ω.Compatible (Jp t (xp t)))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    IsClosed ((ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).range :
        Set (Lp V 2 stripMeasure)) := by
  obtain ⟨C, T, hest⟩ := ω.exists_hasSemiFredholmEstimate_floerJetCoeff_of_cylindrical hcyl hu
    hJu hXm hHm hxm hndm hJm hJxm huxm hδm hXp hHp hxp hndp hJp hJxp huxp hδp
  exact isClosed_range_jetOperator_comp_subtypeL
    (ω.memLp_floerJetCoeff_of_cylindrical hcyl hu hHm hJm huxm hδm hHp hJp huxp hδp) hest

/-- **The semi-Fredholm estimate along a Floer trajectory**, in the form
`TauCeti.CylinderSobolev.HasSemiFredholmEstimate` consumed by Peetre's argument on the cylinder:
the estimate
`TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add`
for the coefficient field of the linearized Floer operator on jets. -/
theorem exists_hasSemiFredholmEstimate_floerJetCoeff (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J t (xm t))) (hJxp : ∀ t, ω.Compatible (J t (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hJu : ∀ z, ω.Compatible (J z.2 (u z)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ∃ C T : ℝ, HasSemiFredholmEstimate (ω.floerJetCoeff
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u)
      C T :=
  ω.exists_hasSemiFredholmEstimate_floerJetCoeff_of_cylindrical
    (Floer.isCylindricalNearEnds_comp_snd hJ hH (R := 0) u) hu hJu hX hH hxm hndm hJ hJxm huxm
    hδm hX hH hxp hndp hJ hJxp huxp hδp

/-- **The linearized Floer operator along a Floer trajectory has finite-dimensional kernel on
`W^{1,2}`.** Under the hypotheses of the semi-Fredholm estimate
`TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add`
(a Floer trajectory `u` of `K = H_t dt` between nondegenerate one-periodic orbits `xm` and `xp`),
the realization `D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized Floer operator has
finite-dimensional kernel. -/
theorem finiteDimensional_ker_floerSobolevOperator (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J t (xm t))) (hJxp : ∀ t, ω.Compatible (J t (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hJu : ∀ z, ω.Compatible (J z.2 (u z)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        u).ker :=
  ω.finiteDimensional_ker_floerSobolevOperator_of_cylindrical
    (Floer.isCylindricalNearEnds_comp_snd hJ hH (R := 0) u) hu hJu hX hH hxm hndm hJ hJxm huxm
    hδm hX hH hxp hndp hJ hJxp huxp hδp

/-- **A square-integrable classical solution of the linearized equation lies in the Sobolev
kernel.** Let `u` be a `C¹` map between nondegenerate one-periodic orbits `xm` and `xp` of
`K = H_t dt`, under the hypotheses of the semi-Fredholm estimate
`TauCeti.SymplecticForm.exists_hasSemiFredholmEstimate_floerJetCoeff`. If a `C²` section `ξ` of
period one in `t` solves the linearized equation `D_u ξ = 0` pointwise and is square integrable on
the strip, it is the value of an element of the kernel of the realization
`D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)`. -/
theorem exists_mem_ker_floerSobolevOperator_valueL_eq_of_floerJetCoeff_eq_zero
    (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J t (xm t))) (hJxp : ∀ t, ω.Compatible (J t (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hJu : ∀ z, ω.Compatible (J z.2 (u z)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {ξ : ℝ × ℝ → V} (hξd : ContDiff ℝ 2 ξ) (hξper : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    (hD0 : ∀ z, ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u z (jet ξ z) = 0)
    (hξ : MemLp ξ 2 stripMeasure) :
    ∃ x ∈ (ω.floerSobolevOperator 2 (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker,
      valueL 2 x = hξ.toLp ξ := by
  obtain ⟨C, T, hest⟩ := exists_hasSemiFredholmEstimate_floerJetCoeff ω hX hH hxm hndm hxp hndp
    hJ hJxm hJxp hu hJu huxm huxp hδm hδp
  have hM := ω.memLp_floerJetCoeff hH hJ hu huxm huxp hδm hδp
  have hD : MemLp (fun z ↦ ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u z (jet ξ z)) 2 stripMeasure := by
    simp only [hD0, MemLp.zero']
  have hj := memLp_jet_of_hasSemiFredholmEstimate hM hest hξd hξper hξ hD
  have hmem := toLp_jet_mem_W1p ENNReal.ofNat_ne_top hξd hξper hj
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · -- `D_u` sends the jet of `ξ` to the class of `D_u ξ = 0`.
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, floerSobolevOperator_def,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    refine Lp.ext ?_
    filter_upwards [coeFn_jetOperator hM (hj.toLp _), hj.coeFn_toLp,
      Lp.coeFn_zero V 2 stripMeasure] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    exact hD0 z
  · -- The value of the jet of `ξ` is `ξ`.
    refine Lp.ext ((coeFn_valueL _).trans ?_)
    filter_upwards [hj.coeFn_toLp, hξ.coeFn_toLp] with z h₁ h₂
    simp only [h₁, h₂, StripSobolev.jet_apply]

/-- **The linearized Floer operator along a Floer trajectory has closed range on `W^{1,2}`.**
Under the hypotheses of
`TauCeti.SymplecticForm.finiteDimensional_ker_floerSobolevOperator`, the realization
`D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized Floer operator has closed range. -/
theorem isClosed_range_floerSobolevOperator (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J t (xm t))) (hJxp : ∀ t, ω.Compatible (J t (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hJu : ∀ z, ω.Compatible (J z.2 (u z)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    IsClosed ((ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        u).range : Set (Lp V 2 stripMeasure)) :=
  ω.isClosed_range_floerSobolevOperator_of_cylindrical
    (Floer.isCylindricalNearEnds_comp_snd hJ hH (R := 0) u) hu hJu hX hH hxm hndm hJ hJxm huxm
    hδm hX hH hxp hndp hJ hJxp huxp hδp

end TauCeti.SymplecticForm

namespace TauCeti.Floer

open CylinderSobolev
open StripSobolev (jet jet_apply stripMeasure jetLp jetLp_mem_jetClosure coeFn_jetLp
  integrable_of_jet_eq_zero)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → AlmostComplexStructure V} {S : ℝ → V →L[ℝ] V}
  {ξ : ℝ × ℝ → V}

omit [FiniteDimensional ℝ V] in
/-- The stationary cylinder operator vanishes wherever the jet of the map vanishes. -/
private theorem stationaryCylinderOperator_eq_zero_of_jet_eq_zero {z : ℝ × ℝ} (h : jet ξ z = 0) :
    stationaryCylinderOperator J S ξ z = 0 := by
  rw [jet_apply, Prod.mk_eq_zero, Prod.mk_eq_zero] at h
  simp only [stationaryCylinderOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq, h.1,
    h.2.1, h.2.2, map_zero, sub_zero, add_zero]

/-- **The `L²` estimate of the stationary cylinder operator on test sections.** Let each `J_t` be
`ω`-compatible and depend continuously on `t`, let each `S_t` be infinitesimally symplectic and
depend continuously on `t`, and suppose that `det (1 - Ψ(1)) ≠ 0` for the return map `Ψ(1)` of
`ζ' = S_t ζ`. Then there is a constant `C` with `∫ ‖ξ‖² ≤ C ∫ ‖D ξ‖²` over the strip
`ℝ × [0, 1]` for every test section `ξ` of the cylinder, where `D = ∂s + J_t (∂t - S_t)`. This is
`TauCeti.Floer.exists_setIntegral_le_mul_setIntegral_stationaryCylinderOperator` with the forms
`g_t = ω(·, J_t ·)` replaced by the norm, to which they are uniformly equivalent for
`t ∈ [0, 1]`. -/
theorem exists_integral_norm_sq_le_mul_integral_norm_sq_stationaryCylinderOperator
    (hJ : ∀ t, ω.Compatible (J t))
    (hJc : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap)
    (hS : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) (hSc : Continuous S)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∃ C, ∀ ξ ∈ testSection V, ∫ z, ‖ξ z‖ ^ 2 ∂stripMeasure ≤
      C * ∫ z, ‖stationaryCylinderOperator J S ξ z‖ ^ 2 ∂stripMeasure := by
  have hJc' : Continuous fun p : ℝ × V ↦ J p.1 p.2 := by
    simpa using (hJc.comp continuous_fst).clm_apply continuous_snd
  obtain ⟨C, hC, hest⟩ :=
    exists_setIntegral_le_mul_setIntegral_stationaryCylinderOperator hJ hJc' hS hSc hdet
  -- The forms `g_t` are uniformly equivalent to the norm for `t ∈ [0, 1]`.
  obtain ⟨a, ha, b, -, hab⟩ := ω.exists_pos_forall_mul_norm_sq_le_associatedBilinForm
    isCompact_Icc hJc.continuousOn fun t _ ↦ (hJ t).tames
  refine ⟨a⁻¹ * C * b, fun ξ hξm ↦ ?_⟩
  obtain ⟨hξ, hper, R, hR⟩ := mem_testSection_iff.1 hξm
  set D := stationaryCylinderOperator J S ξ
  have hDc : Continuous D := continuous_stationaryCylinderOperator hJc hSc (hξ.of_le one_le_two)
  have hgD : Integrable (fun z ↦ ω.associatedBilinForm (J z.2) (D z) (D z)) stripMeasure :=
    integrable_of_jet_eq_zero hR (continuous_associatedBilinForm_apply_self hJc' hDc)
      fun z h ↦ by simp [D, stationaryCylinderOperator_eq_zero_of_jet_eq_zero h]
  have hdecay : Tendsto (fun z ↦ (ξ z, fderiv ℝ ξ z stdComplexLineImag))
      (comap Prod.fst (cocompact ℝ)) (𝓝 0) := by
    simpa [Function.comp_def, jet_apply, stdComplexLineImag_eq, Prod.mk_zero_zero] using
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto
        (0 : V × V × V)).comp (tendsto_jet_comap_fst_cocompact hξm)
  obtain ⟨hgξ, hle⟩ := hest ξ hξ hper hdecay hgD
  have hstrip : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    MeasurableSet.univ.prod measurableSet_Icc
  -- Compare the norms with the forms `g_t` on the strip.
  have h₁ : ∫ z in univ ×ˢ Icc 0 1, ‖ξ z‖ ^ 2 ≤
      a⁻¹ * ∫ z in univ ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2) (ξ z) (ξ z) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_of_jet_eq_zero hR (hξ.continuous.norm.pow 2)
      fun z h ↦ ?_) (hgξ.const_mul _) hstrip fun z hz ↦ ?_
    · rw [jet_apply, Prod.mk_eq_zero] at h
      simp [h.1]
    · rw [le_inv_mul_iff₀ ha]
      exact (hab z.2 hz.2 _).1
  have h₂ : ∫ z in univ ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2) (D z) (D z) ≤
      b * ∫ z in univ ×ˢ Icc 0 1, ‖D z‖ ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hgD ((integrable_of_jet_eq_zero hR (hDc.norm.pow 2) fun z h ↦ by
      simp [D, stationaryCylinderOperator_eq_zero_of_jet_eq_zero h]).const_mul b) hstrip
      fun z hz ↦ (hab z.2 hz.2 _).2
  calc ∫ z in univ ×ˢ Icc 0 1, ‖ξ z‖ ^ 2
      ≤ a⁻¹ * (C * (b * ∫ z in univ ×ˢ Icc 0 1, ‖D z‖ ^ 2)) :=
        h₁.trans (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left h₂ hC))
          (inv_nonneg.2 ha.le))
    _ = a⁻¹ * C * b * ∫ z in univ ×ˢ Icc 0 1, ‖D z‖ ^ 2 := by ring

end TauCeti.Floer
