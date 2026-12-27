/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Floer.Pullback
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.SemiFredholm
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The linearized Floer operator on the Sobolev space of a conformal metric

Let `U ⊆ ℝ × ℝ` be open with a conformal weight `ρ` (`TauCeti.ConformalSobolev.IsWeight`), such as
the pair of pants `ℂ ∖ {0, 1}` with the weight of its cylindrical metric. The Sobolev space
`W^{1,2}_0(U, V)` of the metric `ρ (ds² + dt²)` is `TauCeti.ConformalSobolev.H1 V U ρ`, the closure
of the jets `(√ρ ξ, ∂s ξ, ∂t ξ)` of test sections in `L²(U, V × V × V)`. This file realizes the
linearized Floer operator

`D_u ξ = ∂s ξ + J(z, u z) ∂t ξ + C(z) ξ`

along a map `u` (`TauCeti.SymplecticForm.floerLinearization`, with zeroth-order part
`C = TauCeti.SymplecticForm.floerLinearizationCoeff`) as an operator from this Sobolev space to
`L²(U, V)` for the Lebesgue measure of the coordinates.

Since the first component of a jet is `√ρ ξ` rather than `ξ`, the operator acts on jets through the
coefficient field

`M(z) (a, b, c) = b + J(z, u z) c + ρ(z)^(-1/2) C(z) a`

(`TauCeti.SymplecticForm.floerConformalJetCoeff`), so that `M(z)` applied to the jet of `ξ` at a
point of `U` is `D_u ξ (z)` (`TauCeti.SymplecticForm.floerConformalJetCoeff_jet`). The operator
realizes `D_u` when `M` is essentially bounded on `U` (and is `0` by convention otherwise). Its
first two terms are bounded where `J` is, so the condition is that `C(z)` grows at most like
`√ρ(z)` (`norm_floerConformalJetCoeff_le`): on a cylindrical end of `U`, where `ρ` is the conformal
factor of the metric `ds² + dt²`, this says that the zeroth-order part of `D_u` in the end
coordinates is bounded
(`norm_floerConformalJetCoeff_le_of_norm_floerJetCoeff_comp_le`). Conversely, an essentially
bounded coefficient field bounds `J` along `u` at every point of an open set on which `J` is
continuous along `u` (`exists_forall_norm_le_of_memLp_floerConformalJetCoeff`). The realization is
`TauCeti.SymplecticForm.floerConformalSobolevOperator`, which agrees with `D_u` on test sections
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_toLp_jet_ae_eq`), so that its norm on the jet
of a test section `ξ` is the `L²` norm of `D_u ξ`
(`TauCeti.SymplecticForm.norm_floerConformalSobolevOperator_sq`). It only depends on the
coefficient field over `U` (`TauCeti.SymplecticForm.floerConformalSobolevOperator_congr_of_eqOn`).
Moving the map `u` by `d` is moving the data: the realization along `u + d` is that along `u` of
the data read at the moved target point `y + d(z)`, with `K_t` corrected by the linear function
`-ω(∂t d(z), ·)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`). For a family
`d` of maps over `P × (ℝ × ℝ)`, these moved data are `TauCeti.SymplecticForm.movedAlmostComplex`,
`TauCeti.SymplecticForm.movedHamiltonian` and `TauCeti.SymplecticForm.movedTimeHamiltonian`, and
the realization along `u + d(μ, ·)` is that along `u` of the moved data at `μ`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_moved`). They are the original
data where `d(μ, ·)` vanishes near the domain point
(`TauCeti.SymplecticForm.movedAlmostComplex_eq_of_eq_zero`,
`TauCeti.SymplecticForm.movedHamiltonian_eq_of_eq_zero`,
`TauCeti.SymplecticForm.movedTimeHamiltonian_eq_of_eventuallyEq_zero`), so that there a solution
of the Floer equation of the original data solves that of the moved data
(`TauCeti.SymplecticForm.isComplexLinearMap_movedAlmostComplex_of_eq`). They are `C^n` when the
original data and `d` are, except that the moved `dt`-Hamiltonians need `d` to be `C^{n+1}`
(`TauCeti.SymplecticForm.contDiffAt_uncurry_comp_add_sub_fderiv`,
`TauCeti.SymplecticForm.contDiffAt_movedTimeHamiltonian`).

An estimate of the weighted energy of test sections by `∫ ‖D_u ξ‖²` and an `L²` norm on a compact
set gives the estimate of Peetre's argument
(`exists_forall_norm_le_mul_norm_floerConformalSobolevOperator_add_of_integral_le`).

For an `ω`-compatible complex structure `J₀`, an element `(√ρ ξ, ξ_s, ξ_t)` of `W^{1,2}_0(U, V)`
with `ξ_s + J₀ ξ_t = 0` has `ξ_s = ξ_t = 0`
(`TauCeti.SymplecticForm.ae_snd_eq_zero_of_mem_H1_of_ae_add_eq_zero`): its symplectic area
`∫_U ω(ξ_s, ξ_t)`, which vanishes on `W^{1,2}_0`, is then the energy `∫_U ω(ξ_t, J₀ ξ_t)`.

The coefficient field is continuous where the data are regular along `u`
(`continuousOn_floerConformalJetCoeff`), and for a family of data `(J_μ, K_{s,μ}, K_{t,μ})` along
a family of maps `u_μ` that are regular jointly in the parameter it is continuous jointly in the
parameter and the domain point (`continuousAt_floerConformalJetCoeff_family`). When the family only
changes over a compact set, its coefficient fields are therefore continuous in the parameter in
`L^∞` (`tendsto_eLpNorm_floerConformalJetCoeff_family`), and the realizations of the members depend
continuously on the parameter in operator norm
(`continuousOn_floerConformalSobolevOperator_family`); this is how the operators of a family of data
are compared. The field at `z` only depends on the germ of the map at `z`
(`floerConformalJetCoeff_congr_of_eventuallyEq`), and along the segment of maps `u + μ (u' - u)`
it is continuous jointly in `μ` and the domain point
(`continuousAt_floerConformalJetCoeff_add_smul_sub`). So when `u'` agrees with `u` near every
point off a compact set, the realizations along the members of the segment depend continuously on
the parameter in operator norm (`continuous_floerConformalSobolevOperator_add_projIcc_smul_sub`),
which compares the operators along two maps: when every member has finite-dimensional kernel and
closed range, the realization along `u'` is Fredholm exactly when that along `u` is, with the same
index (`isFredholm_floerConformalSobolevOperator_iff_and_index_eq_of_add_projIcc_smul_sub`).
Translating the data by `v` changes the coefficient field only through the point at which the
weight is read (`TauCeti.SymplecticForm.floerConformalJetCoeff_comp_add_right`), so at `w` with
`w + v = z` it differs from the coefficient field at `z` by at most `|1 - √ρ(z) / √ρ(w)|` times
the norm of the latter
(`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_comp_add_le`); where
that factor is at most `1`, the translated coefficient field is at most twice the original
(`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_comp_add_le_two_mul`).

For a constant structure `J₀` and the zero perturbation the zeroth-order part vanishes, so along
every map the coefficient field is that of the Cauchy–Riemann operator `∂s + J₀ ∂t`
(`TauCeti.SymplecticForm.floerConformalJetCoeff_const`), and the realization does not depend on the
map (`TauCeti.SymplecticForm.floerConformalSobolevOperator_const_eq`): it acts on an `L²` jet
`(a, b, c) ∈ W^{1,2}_0(U, V)` as `b + J₀ c`
(`TauCeti.SymplecticForm.coeFn_floerConformalSobolevOperator_const`).

The `L²` norm of `D_u ξ` for the Lebesgue measure of the coordinates is the `L²` norm of the
`(0, 1)`-form `(dξ + …)^(0,1)` for the conformal metric, since the conformal factors of a
one-form and of the area cancel; for the pair of pants this is the norm in which the energy and
the semi-Fredholm estimates are stated.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on the Sobolev realization of real Cauchy–Riemann operators on surfaces with
  cylindrical ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants operator.
-/

public section

noncomputable section

open MeasureTheory Set Function ContinuousLinearMap TauCeti.ConformalSobolev
open scoped ENNReal Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The coefficient field of the linearized Floer operator on the jets `(√ρ ξ, ∂s ξ, ∂t ξ)` of a
conformal weight `ρ`: at `z`, the linear map `(a, b, c) ↦ b + J(z, u z) c + ρ(z)^(-1/2) C(z) a`
(`TauCeti.firstOrderJetCoeff`), where `C` is the zeroth-order part
`TauCeti.SymplecticForm.floerLinearizationCoeff`. -/
def floerConformalJetCoeff (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V × V × V →L[ℝ] V :=
  firstOrderJetCoeff (J z (u z)) ((√(ρ z))⁻¹ • ω.floerLinearizationCoeff J Ks Kt u z)

/-- The definition of the coefficient field of the linearized Floer operator on conformal jets:
the coefficient field `TauCeti.firstOrderJetCoeff` of `∂s + J(z, u z) ∂t + ρ(z)^(-1/2) C(z)`. -/
theorem floerConformalJetCoeff_def (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerConformalJetCoeff ρ J Ks Kt u z =
      firstOrderJetCoeff (J z (u z)) ((√(ρ z))⁻¹ • ω.floerLinearizationCoeff J Ks Kt u z) :=
  (rfl)

/-- For the flat weight `ρ = 1`, the coefficient field on conformal jets is the coefficient field
`TauCeti.SymplecticForm.floerJetCoeff` of the linearized Floer operator on jets. -/
@[simp]
theorem floerConformalJetCoeff_one (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) :
    ω.floerConformalJetCoeff (fun _ ↦ 1) J Ks Kt = ω.floerJetCoeff J Ks Kt := by
  ext u z : 2
  rw [floerConformalJetCoeff_def, floerJetCoeff_def, Real.sqrt_one, inv_one, one_smul]

/-- The coefficient field of the linearized Floer operator on conformal jets, evaluated on a
jet. -/
theorem floerConformalJetCoeff_apply (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ)
    (v : V × V × V) :
    ω.floerConformalJetCoeff ρ J Ks Kt u z v =
      v.2.1 + J z (u z) v.2.2 + (√(ρ z))⁻¹ • ω.floerLinearizationCoeff J Ks Kt u z v.1 :=
  firstOrderJetCoeff_apply _ _ v

/-- The coefficient field on conformal jets at `z` depends on the Floer data `J`, `Ks`, `Kt` only
through their values at `z`, as functions of the target point. -/
theorem floerConformalJetCoeff_congr_data (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Ks' Kt Kt' : ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V)
    {z : ℝ × ℝ} (hJ : J z = J' z) (hKs : Ks z = Ks' z) (hKt : Kt z = Kt' z) :
    ω.floerConformalJetCoeff ρ J Ks Kt u z = ω.floerConformalJetCoeff ρ J' Ks' Kt' u z := by
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def,
    ω.floerLinearizationCoeff_congr_data u hJ hKs hKt, hJ]

/-- The coefficient field on conformal jets at `z` depends on the weight only through its value
at `z`. -/
theorem floerConformalJetCoeff_congr_weight (ω : SymplecticForm V) {ρ ρ' : ℝ × ℝ → ℝ}
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hρ : ρ z = ρ' z) :
    ω.floerConformalJetCoeff ρ J Ks Kt u z = ω.floerConformalJetCoeff ρ' J Ks Kt u z := by
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def, hρ]

/-- **The coefficient field for a larger weight is smaller.** If `0 < ρ'(z) ≤ ρ(z)`, the
coefficient field on conformal jets for the weight `ρ` at `z` has norm at most that for `ρ'`: the
two differ only in the factor `ρ^{-1/2}` of the zeroth-order part. -/
theorem norm_floerConformalJetCoeff_le_of_weight_le (ω : SymplecticForm V) {ρ ρ' : ℝ × ℝ → ℝ}
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hρ' : 0 < ρ' z) (hρ : ρ' z ≤ ρ z) :
    ‖ω.floerConformalJetCoeff ρ J Ks Kt u z‖ ≤ ‖ω.floerConformalJetCoeff ρ' J Ks Kt u z‖ := by
  have h : 0 < √(ρ z) := Real.sqrt_pos.2 (hρ'.trans_le hρ)
  have hl1 : √(ρ' z) / √(ρ z) ≤ 1 := div_le_one_of_le₀ (Real.sqrt_le_sqrt hρ) h.le
  refine opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  -- Rescaling the value of the jet by `√ρ' / √ρ` turns the weight `ρ'` into `ρ`.
  have hw : ω.floerConformalJetCoeff ρ J Ks Kt u z w =
      ω.floerConformalJetCoeff ρ' J Ks Kt u z ((√(ρ' z) / √(ρ z)) • w.1, w.2) := by
    rw [floerConformalJetCoeff_apply, floerConformalJetCoeff_apply, map_smul, smul_smul]
    congr 2
    field_simp [(Real.sqrt_pos.2 hρ').ne']
  have hn : ‖(((√(ρ' z) / √(ρ z)) • w.1, w.2) : V × V × V)‖ ≤ ‖w‖ := by
    rw [Prod.norm_def, Prod.norm_def w]
    refine max_le_max ?_ le_rfl
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) hl1
  rw [hw]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

/-- The coefficient field on conformal jets of the translate by `v` of Floer data is that of the
data at the translated point, with the weight still read at the original point. -/
theorem floerConformalJetCoeff_comp_add_right (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (v z : ℝ × ℝ) :
    ω.floerConformalJetCoeff ρ (fun w ↦ J (w + v)) (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v))
        (fun w ↦ u (w + v)) z =
      firstOrderJetCoeff (J (z + v) (u (z + v)))
        ((√(ρ z))⁻¹ • ω.floerLinearizationCoeff J Ks Kt u (z + v)) :=
  ContinuousLinearMap.ext fun a ↦ by
    simp only [floerConformalJetCoeff_apply, firstOrderJetCoeff_apply, smul_apply,
      floerLinearizationCoeff_apply, fderiv_comp_add_right]

/-- **Translating the data changes the coefficient field only through the weight.** If
`w + v = z`, the coefficient field on conformal jets at `w` of the data translated by `v` differs
from that of the data at `z` by at most `|1 - √ρ(z) / √ρ(w)|` times the norm of the latter: only
the weight in front of the zeroth-order term is read at a different point. -/
theorem norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_comp_add_le
    (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) {v z w : ℝ × ℝ} (hwz : w + v = z) (hρz : 0 < √(ρ z)) :
    ‖ω.floerConformalJetCoeff ρ J Ks Kt u z - ω.floerConformalJetCoeff ρ (fun z ↦ J (z + v))
        (fun z ↦ Ks (z + v)) (fun z ↦ Kt (z + v)) (fun z ↦ u (z + v)) w‖ ≤
      |1 - √(ρ z) / √(ρ w)| * ‖ω.floerConformalJetCoeff ρ J Ks Kt u z‖ := by
  rw [floerConformalJetCoeff_comp_add_right, hwz, floerConformalJetCoeff_def]
  -- The zeroth-order parts are `k L` and `k' L`, and `k L - k' L = (1 - k' / k) k L`.
  set L := ω.floerLinearizationCoeff J Ks Kt u z
  set k := (√(ρ z))⁻¹
  set k' := (√(ρ w))⁻¹
  have hkk : k • L - k' • L = (1 - k' / k) • (k • L) := by
    rw [smul_smul, ← sub_smul, sub_mul, one_mul, div_mul_cancel₀ _ (inv_ne_zero hρz.ne')]
  calc _ ≤ ‖k • L - k' • L‖ := norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le _ _ _
    _ = |1 - √(ρ z) / √(ρ w)| * ‖k • L‖ := by rw [hkk, norm_smul, Real.norm_eq_abs, inv_div_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_norm_firstOrderJetCoeff_right _ _) (abs_nonneg _)

/-- **Translating the data at most doubles the coefficient field** where the weights barely
differ: if `w + v = z` and `|1 - √ρ(z) / √ρ(w)| ≤ 1`, the coefficient field on conformal jets at
`w` of the data translated by `v` is at most twice that of the data at `z`. -/
theorem norm_floerConformalJetCoeff_comp_add_le_two_mul (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {v z w : ℝ × ℝ}
    (hwz : w + v = z) (hρz : 0 < √(ρ z)) (hr : |1 - √(ρ z) / √(ρ w)| ≤ 1) :
    ‖ω.floerConformalJetCoeff ρ (fun z ↦ J (z + v)) (fun z ↦ Ks (z + v)) (fun z ↦ Kt (z + v))
        (fun z ↦ u (z + v)) w‖ ≤ 2 * ‖ω.floerConformalJetCoeff ρ J Ks Kt u z‖ := by
  have h := (ω.norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_comp_add_le ρ J Ks Kt u
    hwz hρz).trans (mul_le_of_le_one_left (norm_nonneg _) hr)
  have h' := norm_le_norm_add_norm_sub' (ω.floerConformalJetCoeff ρ (fun z ↦ J (z + v))
    (fun z ↦ Ks (z + v)) (fun z ↦ Kt (z + v)) (fun z ↦ u (z + v)) w)
    (ω.floerConformalJetCoeff ρ J Ks Kt u z)
  rw [norm_sub_rev] at h'
  linarith

/-- The coefficient field on conformal jets at `z` only depends on the germ of the map at `z`. -/
theorem floerConformalJetCoeff_congr_of_eventuallyEq (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u u' : ℝ × ℝ → V} {z : ℝ × ℝ}
    (h : u =ᶠ[nhds z] u') :
    ω.floerConformalJetCoeff ρ J Ks Kt u z = ω.floerConformalJetCoeff ρ J Ks Kt u' z := by
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def,
    ω.floerLinearizationCoeff_congr_of_eventuallyEq J Ks Kt h, h.eq_of_nhds]

/-- The coefficient field on conformal jets at `y` of data read through a map `f`, along a map `u`,
only depends on the value of `f` at `y` and the germ of `u` at `y`. -/
theorem floerConformalJetCoeff_comp_congr_of_eventuallyEq (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {f g : ℝ × ℝ → ℝ × ℝ}
    {u u' : ℝ × ℝ → V} {y : ℝ × ℝ} (hf : f y = g y) (hu : u =ᶠ[𝓝 y] u') :
    ω.floerConformalJetCoeff ρ (fun z ↦ J (f z)) (fun z ↦ Ks (f z)) (fun z ↦ Kt (f z)) u y =
      ω.floerConformalJetCoeff ρ (fun z ↦ J (g z)) (fun z ↦ Ks (g z)) (fun z ↦ Kt (g z)) u' y := by
  rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq ρ _ _ _ hu]
  exact ω.floerConformalJetCoeff_congr_data ρ _ (congrArg J hf) (congrArg Ks hf) (congrArg Kt hf)

/-- **Moving the map is moving the data.** The coefficient field on conformal jets at `z` along the
map `u + d` is that along `u` of the data read at the moved target point `y + d(z)`, with `K_t`
corrected by the linear function `-ω(∂t d(z), ·)`
(`floerLinearizationCoeff_fun_add_eq_comp_add_right`). -/
theorem floerConformalJetCoeff_fun_add_eq_comp_add_right (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u d : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u z) (hd : DifferentiableAt ℝ d z)
    (hKt : ∀ᶠ y in 𝓝 (u z + d z), DifferentiableAt ℝ (Kt z) y) :
    ω.floerConformalJetCoeff ρ J Ks Kt (fun w ↦ u w + d w) z =
      ω.floerConformalJetCoeff ρ (fun w y ↦ J w (y + d w)) (fun w y ↦ Ks w (y + d w))
        (fun w y ↦ Kt w (y + d w) - ω (fderiv ℝ d w stdComplexLineImag) y) u z := by
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def,
    ω.floerLinearizationCoeff_fun_add_eq_comp_add_right J Ks Kt hu hd hKt]

/-- For a constant structure `J₀` and the zero perturbation the linearized operator has no
zeroth-order part, so along every map its coefficient field on conformal jets is that of the
Cauchy–Riemann operator `∂s + J₀ ∂t`, and the operator does not depend on the map. -/
@[simp]
theorem floerConformalJetCoeff_const (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ) (J₀ : V →L[ℝ] V)
    (u : ℝ × ℝ → V) :
    ω.floerConformalJetCoeff ρ (fun _ _ ↦ J₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u =
      fun _ ↦ firstOrderJetCoeff J₀ 0 := by
  funext z
  rw [floerConformalJetCoeff_def,
    ω.floerLinearizationCoeff_eq_zero_of_eq_base u (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl),
    smul_zero]

/-- At a point where the weight is positive, the coefficient field applied to the jet
`(√ρ ξ, ∂s ξ, ∂t ξ)` of a section `ξ` is the linearized Floer operator `D_u ξ`. -/
@[simp]
theorem floerConformalJetCoeff_jet (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ}
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u ξ : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : 0 < ρ z) :
    ω.floerConformalJetCoeff ρ J Ks Kt u z (jet ρ ξ z) = ω.floerLinearization J Ks Kt u ξ z := by
  rw [floerConformalJetCoeff_apply, jet_apply, floerLinearization_eq_add, map_smul, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 hz).ne', one_smul, stdComplexLineReal_eq,
    stdComplexLineImag_eq]

/-- The norm of the coefficient field on conformal jets is at most
`1 + ‖J(z, u z)‖ + ρ(z)^(-1/2) ‖C(z)‖`. -/
theorem norm_floerConformalJetCoeff_le (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ‖ω.floerConformalJetCoeff ρ J Ks Kt u z‖ ≤
      1 + ‖J z (u z)‖ + (√(ρ z))⁻¹ * ‖ω.floerLinearizationCoeff J Ks Kt u z‖ := by
  refine (norm_firstOrderJetCoeff_le _ _).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- For the same structures, the coefficient fields on conformal jets of two Hamiltonian
perturbations differ at `z` by at most `ρ(z)^(-1/2)` times the difference of the zeroth-order
parts: their principal parts agree. -/
theorem norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_le (ω : SymplecticForm V)
    (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ‖ω.floerConformalJetCoeff ρ J Ks Kt u z - ω.floerConformalJetCoeff ρ J Ks' Kt' u z‖ ≤
      (√(ρ z))⁻¹ *
        ‖ω.floerLinearizationCoeff J Ks Kt u z - ω.floerLinearizationCoeff J Ks' Kt' u z‖ := by
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def]
  refine (norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le _ _ _).trans_eq ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **The coefficient field on conformal jets on an end.** Let `φ` be a chart of an end with
`J(φ ζ, ·) = J_e(ζ, ·)`, let `C` be the zeroth-order part of `D_u` and let `C_e` be the
zeroth-order part for end data `K'`, with the structures `J ∘ φ`, along `u ∘ φ`. If `B` bounds the
coefficient field on jets of the end data, with the structures `J_e`, along `u ∘ φ` at `ζ`, and if
`r ‖C(φ ζ)‖ ≤ (1 + ‖J(φ ζ, u (φ ζ))‖) ‖C_e(ζ)‖` and `ρ(φ ζ)^(-1/2) ≤ κ r` with `κ ≥ 0`, then the
coefficient field on conformal jets is at most `1 + B + κ (1 + B) B` at `φ ζ`. -/
theorem norm_floerConformalJetCoeff_le_of_norm_floerJetCoeff_comp_le (ω : SymplecticForm V)
    {ρ : ℝ × ℝ → ℝ} {J Je : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} {φ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ} {B κ r : ℝ} (hJ : J (φ ζ) = Je ζ)
    (hB : ‖ω.floerJetCoeff Je Ks' Kt' (u ∘ φ) ζ‖ ≤ B)
    (hC : r * ‖ω.floerLinearizationCoeff J Ks Kt u (φ ζ)‖ ≤
      (1 + ‖J (φ ζ) (u (φ ζ))‖) * ‖ω.floerLinearizationCoeff (J ∘ φ) Ks' Kt' (u ∘ φ) ζ‖)
    (hρ : (√(ρ (φ ζ)))⁻¹ ≤ κ * r) (hκ : 0 ≤ κ) :
    ‖ω.floerConformalJetCoeff ρ J Ks Kt u (φ ζ)‖ ≤ 1 + B + κ * ((1 + B) * B) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  rw [floerJetCoeff_def] at hB
  -- The leading coefficient `J(φ ζ, u (φ ζ)) = J_e(ζ, u (φ ζ))` and the end coefficient `C_e(ζ)`
  -- are components of the coefficient field on jets of the end data.
  have hJb : ‖J (φ ζ) (u (φ ζ))‖ ≤ B := by
    rw [hJ]
    exact (norm_le_norm_firstOrderJetCoeff_left _ _).trans hB
  have hCe : ‖ω.floerLinearizationCoeff (J ∘ φ) Ks' Kt' (u ∘ φ) ζ‖ ≤ B := by
    have heq : ω.floerLinearizationCoeff (J ∘ φ) Ks' Kt' (u ∘ φ) ζ =
        ω.floerLinearizationCoeff Je Ks' Kt' (u ∘ φ) ζ := by
      ext v
      simp only [floerLinearizationCoeff_apply, Function.comp_apply, hJ]
    rw [heq]
    exact (norm_le_norm_firstOrderJetCoeff_right _ _).trans hB
  refine (ω.norm_floerConformalJetCoeff_le _ _ _ _ _ _).trans ?_
  calc _ ≤ 1 + B + κ * (r * ‖ω.floerLinearizationCoeff J Ks Kt u (φ ζ)‖) := by
        rw [← mul_assoc]
        gcongr
    _ ≤ 1 + B + κ * ((1 + B) * B) := by
        have h1 : 1 + ‖J (φ ζ) (u (φ ζ))‖ ≤ 1 + B := by linarith
        gcongr 1 + B + κ * ?_
        exact hC.trans (mul_le_mul h1 hCe (norm_nonneg _) (by linarith))

/-- **`J` is bounded along `u` when the coefficients are.** On an open set `U` on which `J` is
continuous along `u`, an essentially bounded coefficient field of `D_u` on conformal jets bounds
`‖J(z, u z)‖` at every point of `U`: `J(z, u z)` is the leading coefficient of `D_u`. -/
theorem exists_forall_norm_le_of_memLp_floerConformalJetCoeff (ω : SymplecticForm V)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} (hJ : ContinuousOn (fun z ↦ J z (u z)) U)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U)) :
    ∃ B, ∀ z ∈ U, ‖J z (u z)‖ ≤ B := by
  set B := (eLpNorm (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U)).toReal
  -- Almost everywhere on `U`, the leading coefficient is bounded by the essential supremum.
  have hae : ∀ᵐ z ∂volume.restrict U, ‖J z (u z)‖ ≤ B := by
    filter_upwards [ae_le_lpNorm_exponent_top hM] with z hz
    refine (norm_le_norm_firstOrderJetCoeff_left _
      ((√(ρ z))⁻¹ • ω.floerLinearizationCoeff J Ks Kt u z)).trans ?_
    rwa [← floerConformalJetCoeff_def]
  exact ⟨B, ContinuousOn.le_of_ae_le hU hJ.norm continuousOn_const hae⟩

/-- **The zeroth-order part in a holomorphic chart of an end.** Let `ψ` be differentiable at `ζ`
with complex-linear derivative of determinant `r²`, `(a, b) = dψ_ζ (1, 0)`, let the pulled-back
perturbation `ψ^*K` at `ζ` be the cylindrical datum `H_e(t) dt`, with `K_s` and `K_t` of class `C²`
at `ψ ζ`, and let `u` solve the Floer equation of `J` at `ψ ζ`. Then the zeroth-order part `C_e` of
the linearized operator of the end datum `(J ∘ ψ, 0, H_e(t))` along `u ∘ ψ` at `ζ` is
`C_e v = a C v - b J C v`, for the zeroth-order part `C` of the operator of `(J, K_s, K_t)` along
`u` at `ψ ζ` and `J = J(ψ ζ, u (ψ ζ))`, and `a² + b² = r²`. -/
theorem floerLinearizationCoeff_apply_and_sq_add_sq_of_perturbationPullback
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {He : ℝ → V → ℝ} {u : ℝ × ℝ → V} {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ} {r : ℝ}
    (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hdet : (fderiv ℝ ψ ζ).det = r ^ 2)
    (hKs : ContDiff ℝ 2 (Ks (ψ ζ))) (hKt : ContDiff ℝ 2 (Kt (ψ ζ)))
    (hKs₀ : Floer.perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKtH : Floer.perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    (hu : DifferentiableAt ℝ u (ψ ζ))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ψ ζ) (u (ψ ζ)))
      (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    (∀ v, ω.floerLinearizationCoeff (fun w y ↦ (J (ψ w) y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ He w.2) (u ∘ ψ) ζ v =
      (fderiv ℝ ψ ζ stdComplexLineReal).1 • ω.floerLinearizationCoeff
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (ψ ζ) v -
        (fderiv ℝ ψ ζ stdComplexLineReal).2 • J (ψ ζ) (u (ψ ζ)) (ω.floerLinearizationCoeff
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (ψ ζ) v)) ∧
    (fderiv ℝ ψ ζ stdComplexLineReal).1 ^ 2 + (fderiv ℝ ψ ζ stdComplexLineReal).2 ^ 2 = r ^ 2 := by
  have hXs := ((ω.contDiff_hamiltonianVectorField (n := 1) hKs).differentiable one_ne_zero)
    (u (ψ ζ))
  have hXt := ((ω.contDiff_hamiltonianVectorField (n := 1) hKt).differentiable one_ne_zero)
    (u (ψ ζ))
  -- The zeroth-order part of the operator of the pulled-back data is `a C - b J C`, and the
  -- pulled-back data at `ζ` are the end data `(0, H_e(t))`.
  have hcoef := ω.floerLinearizationCoeff_perturbationPullback (J := J) hψ hψJ hu
    (.of_forall fun y ↦ hKs.differentiable two_ne_zero y)
    (.of_forall fun y ↦ hKt.differentiable two_ne_zero y) hXs hXt
    ((floerOperator_eq_zero_iff ω J Ks Kt u (ψ ζ)).2 hF)
  rw [ω.floerLinearizationCoeff_congr_data (u ∘ ψ) (Ks' := fun _ _ ↦ 0) (Kt' := fun w ↦ He w.2)
    rfl hKs₀ hKtH] at hcoef
  refine ⟨fun v ↦ by simpa using congrArg (fun L : V →L[ℝ] V ↦ L v) hcoef, ?_⟩
  rw [← hdet, ContinuousLinearMap.det, hψJ.det_eq_sq_add_sq, ContinuousLinearMap.coe_coe]

/-- **The coefficient field on conformal jets in a holomorphic chart of an end.** Let `ψ` be
holomorphic at `ζ` with Jacobian `r²`, `r > 0`, and let the pulled-back perturbation `ψ^*K` at `ζ`
be the cylindrical datum `H_e(t) dt`, with `K_s` and `K_t` of class `C²` at `ψ ζ`, the structures
`J(ψ ζ, ·) = J_e(t)`, and `u` solve the Floer equation at `ψ ζ`. If `B` bounds the coefficient
field on jets of the end datum, with the structures `J_e`, along `u ∘ ψ` at `ζ`, and
`ρ(ψ ζ)^(-1/2) ≤ κ r` with `κ ≥ 0`, then the coefficient field on conformal jets is at most
`1 + B + κ (1 + B) B` at `ψ ζ`. -/
theorem norm_floerConformalJetCoeff_le_of_perturbationPullback (ω : SymplecticForm V)
    {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {He : ℝ → V → ℝ}
    {u : ℝ × ℝ → V} {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ} {r κ B : ℝ}
    (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hdet : (fderiv ℝ ψ ζ).det = r ^ 2) (hr : 0 < r) (hJζ : J (ψ ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 2 (Ks (ψ ζ))) (hKt : ContDiff ℝ 2 (Kt (ψ ζ)))
    (hKs₀ : Floer.perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKtH : Floer.perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    (hu : DifferentiableAt ℝ u (ψ ζ))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ψ ζ) (u (ψ ζ)))
      (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hB : ‖ω.floerJetCoeff (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ He w.2) (u ∘ ψ) ζ‖ ≤ B)
    (hρ : (√(ρ (ψ ζ)))⁻¹ ≤ κ * r) (hκ : 0 ≤ κ) :
    ‖ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
      (ψ ζ)‖ ≤ 1 + B + κ * ((1 + B) * B) := by
  obtain ⟨hcoef, hab⟩ := ω.floerLinearizationCoeff_apply_and_sq_add_sq_of_perturbationPullback hψ
    hψJ hdet hKs hKt hKs₀ hKtH hu hF
  refine ω.norm_floerConformalJetCoeff_le_of_norm_floerJetCoeff_comp_le
    (Je := fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (by simp only [hJζ]) hB ?_
    hρ hκ
  exact (J (ψ ζ) (u (ψ ζ))).mul_opNorm_le_of_eq_smul_sub_smul hcoef hab hr

/-- **Two maps in a holomorphic chart of an end, for a constant structure.** Let `ψ` be holomorphic
at `ζ` with Jacobian `r²`, `r > 0`, and let the pulled-back perturbation `ψ^*K` at `ζ` be the
cylindrical datum `H_e(t) dt`, with `K_s` and `K_t` of class `C²` at `ψ ζ`. For two maps `u` and
`w` differentiable at `ψ ζ`, if `ρ(ψ ζ)^(-1/2) ≤ κ r` with `κ ≥ 0`, then the coefficient fields on
conformal jets along `u` and `w` of the data `(J₀, K_s, K_t)` with a constant structure `J₀`
differ at `ψ ζ` by at most `κ (1 + ‖J₀‖)` times the difference of the coefficient fields on jets
of the end datum `(J₀, 0, H_e(t))` along `u ∘ ψ` and `w ∘ ψ` at `ζ`. This is the two-map
counterpart of `TauCeti.SymplecticForm.norm_floerConformalJetCoeff_le_of_perturbationPullback`;
since the structure is constant, no Floer equation is needed. -/
theorem norm_floerConformalJetCoeff_sub_le_of_perturbationPullback (ω : SymplecticForm V)
    {ρ : ℝ × ℝ → ℝ} {J₀ : AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {He : ℝ → V → ℝ}
    {u w : ℝ × ℝ → V} {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ} {r κ : ℝ} (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hdet : (fderiv ℝ ψ ζ).det = r ^ 2) (hr : 0 < r)
    (hKs : ContDiff ℝ 2 (Ks (ψ ζ))) (hKt : ContDiff ℝ 2 (Kt (ψ ζ)))
    (hKs₀ : Floer.perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKtH : Floer.perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    (hu : DifferentiableAt ℝ u (ψ ζ)) (hw : DifferentiableAt ℝ w (ψ ζ))
    (hρ : (√(ρ (ψ ζ)))⁻¹ ≤ κ * r) (hκ : 0 ≤ κ) :
    ‖ω.floerConformalJetCoeff ρ (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap) Ks Kt u (ψ ζ) -
      ω.floerConformalJetCoeff ρ (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap) Ks Kt w (ψ ζ)‖ ≤
      κ * ((1 + ‖J₀.toLinearMap.toContinuousLinearMap‖) *
        ‖ω.floerJetCoeff (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun z ↦ He z.2) (u ∘ ψ) ζ -
          ω.floerJetCoeff (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun z ↦ He z.2) (w ∘ ψ) ζ‖) := by
  set C := fun v ↦ ω.floerLinearizationCoeff (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap)
    Ks Kt v (ψ ζ)
  set Ce := fun v ↦ ω.floerLinearizationCoeff (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun z ↦ He z.2) (v ∘ ψ) ζ
  -- The zeroth-order part of the pulled-back data is `a C - b J₀ C`: the target derivative of the
  -- constant structure vanishes.
  have hcoef (v : ℝ × ℝ → V) (hv : DifferentiableAt ℝ v (ψ ζ)) : ∀ x, Ce v x =
      (fderiv ℝ ψ ζ stdComplexLineReal).1 • C v x -
        (fderiv ℝ ψ ζ stdComplexLineReal).2 • J₀ (C v x) := fun x ↦ by
    have h := ω.floerLinearizationCoeff_perturbationPullback_eq_sub (J := fun _ _ ↦ J₀) hψ hψJ hv
      (.of_forall fun y ↦ hKs.differentiable two_ne_zero y)
      (.of_forall fun y ↦ hKt.differentiable two_ne_zero y)
      (((ω.contDiff_hamiltonianVectorField (n := 1) hKs).differentiable one_ne_zero) _)
      (((ω.contDiff_hamiltonianVectorField (n := 1) hKt).differentiable one_ne_zero) _)
    rw [ω.floerLinearizationCoeff_congr_data (v ∘ ψ) (Ks' := fun _ _ ↦ 0)
      (Kt' := fun z ↦ He z.2) rfl hKs₀ hKtH] at h
    simpa [Ce, C] using congrArg (fun L : V →L[ℝ] V ↦ L x) h
  have hab : (fderiv ℝ ψ ζ stdComplexLineReal).1 ^ 2 + (fderiv ℝ ψ ζ stdComplexLineReal).2 ^ 2 =
      r ^ 2 := by
    rw [← hdet, ContinuousLinearMap.det, hψJ.det_eq_sq_add_sq, ContinuousLinearMap.coe_coe]
  -- So `r ‖C u - C w‖ ≤ (1 + ‖J₀‖) ‖Ce u - Ce w‖`.
  have hr' := J₀.mul_opNorm_le_of_eq_smul_sub_smul (A := C u - C w) (B := Ce u - Ce w)
    (fun x ↦ by simp only [sub_apply, hcoef u hu, hcoef w hw, map_sub, smul_sub]; abel) hab hr
  -- The zeroth-order parts are components of the coefficient fields on jets.
  have hCe : ‖Ce u - Ce w‖ ≤ ‖ω.floerJetCoeff (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ He z.2) (u ∘ ψ) ζ - ω.floerJetCoeff
        (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun z ↦ He z.2)
        (w ∘ ψ) ζ‖ := by
    rw [floerJetCoeff_def, floerJetCoeff_def]
    exact norm_sub_le_norm_firstOrderJetCoeff_sub_right _ _ _ _
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def]
  refine (norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le _ _ _).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc (√(ρ (ψ ζ)))⁻¹ * ‖C u - C w‖ ≤ κ * (r * ‖C u - C w‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hr'.trans (mul_le_mul_of_nonneg_left hCe
        (by positivity))) hκ

/-- The coefficient field on conformal jets of a family of Floer data `(J_μ, K_{s,μ}, K_{t,μ})`
along a family of maps `u_μ`, with parameter `μ` in a real normed space `P`, is continuous jointly
in `μ` and the domain point `z` at `(μ, z)` when the data are `C¹` (with `C²` Hamiltonians) jointly
in `μ`, `z` and the target point at `((μ, z), u_μ z)`, the maps are `C¹` jointly in `μ` and `z` at
`(μ, z)`, and the weight is continuous and positive at `z`. -/
theorem continuousAt_floerConformalJetCoeff_family {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ} {J : P × (ℝ × ℝ) → V → V →L[ℝ] V}
    {Ks Kt : P × (ℝ × ℝ) → V → ℝ} {u : P → ℝ × ℝ → V} {p : P × (ℝ × ℝ)}
    (hJ : ContDiffAt ℝ 1 (uncurry J) (p, u p.1 p.2))
    (hKs : ContDiffAt ℝ 2 (uncurry Ks) (p, u p.1 p.2))
    (hKt : ContDiffAt ℝ 2 (uncurry Kt) (p, u p.1 p.2))
    (hu : ContDiffAt ℝ 1 (uncurry u) p) (hρ : ContinuousAt ρ p.2) (hρp : 0 < ρ p.2) :
    ContinuousAt (fun q : P × (ℝ × ℝ) ↦ ω.floerConformalJetCoeff ρ (fun z ↦ J (q.1, z))
      (fun z ↦ Ks (q.1, z)) (fun z ↦ Kt (q.1, z)) (u q.1) q.2) p := by
  have hJu : ContinuousAt (fun q ↦ J q (uncurry u q)) p :=
    ContinuousAt.comp (f := fun q : P × (ℝ × ℝ) ↦ (q, uncurry u q)) hJ.continuousAt
      (continuousAt_id.prodMk hu.continuousAt)
  have hρq : ContinuousAt (fun q : P × (ℝ × ℝ) ↦ (√(ρ q.2))⁻¹) p :=
    ((hρ.comp continuousAt_snd).sqrt).inv₀ (Real.sqrt_pos.2 hρp).ne'
  simp only [floerConformalJetCoeff_def]
  exact continuousAt_firstOrderJetCoeff hJu
    (hρq.smul (ω.continuousAt_floerLinearizationCoeff_family hJ hKs hKt hu))

/-- **The coefficient fields of a family of data converge in `L^∞`.** Let
`(J_μ, K_{s,μ}, K_{t,μ})` be a family of Floer data with parameter `μ` in a real normed space `P`
which, for `μ` near `lam`, agrees on `U` off a compact set `K` with the data at `lam`. Suppose that
at every point `z` of `K` the family is `C¹` (with `C²` Hamiltonians) jointly in the parameter, the
domain point and the target point at `((lam, z), u z)`, `u` is `C¹` at `z`, and the weight is
continuous and positive at `z`. If the coefficient fields on conformal jets along `u` are almost
everywhere strongly measurable on `U` for `μ` near `lam`, then they converge in `L^∞(U)` to the
coefficient field at `lam` as `μ → lam`. -/
theorem tendsto_eLpNorm_floerConformalJetCoeff_family {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (ω : SymplecticForm V) {U K : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    (hK : IsCompact K) {ρ : ℝ × ℝ → ℝ} {J : P × (ℝ × ℝ) → V → V →L[ℝ] V}
    {Ks Kt : P × (ℝ × ℝ) → V → ℝ} {u : ℝ × ℝ → V} {lam : P}
    (hJ : ∀ z ∈ K, ContDiffAt ℝ 1 (uncurry J) ((lam, z), u z))
    (hKs : ∀ z ∈ K, ContDiffAt ℝ 2 (uncurry Ks) ((lam, z), u z))
    (hKt : ∀ z ∈ K, ContDiffAt ℝ 2 (uncurry Kt) ((lam, z), u z))
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) (hρ : ∀ z ∈ K, ContinuousAt ρ z)
    (hρp : ∀ z ∈ K, 0 < ρ z)
    (heq : ∀ᶠ μ in nhds lam, ∀ z ∈ U, z ∉ K →
      J (μ, z) = J (lam, z) ∧ Ks (μ, z) = Ks (lam, z) ∧ Kt (μ, z) = Kt (lam, z))
    (hmeas : ∀ᶠ μ in nhds lam, AEStronglyMeasurable (ω.floerConformalJetCoeff ρ
      (fun z ↦ J (μ, z)) (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) u) (volume.restrict U)) :
    Filter.Tendsto (fun μ ↦ eLpNorm (ω.floerConformalJetCoeff ρ (fun z ↦ J (μ, z))
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) u - ω.floerConformalJetCoeff ρ (fun z ↦ J (lam, z))
        (fun z ↦ Ks (lam, z)) (fun z ↦ Kt (lam, z)) u) ∞ (volume.restrict U)) (nhds lam)
      (nhds 0) :=
  tendsto_eLpNorm_top_sub_of_continuousAt_of_eq
    (M := fun μ ↦ ω.floerConformalJetCoeff ρ (fun z ↦ J (μ, z)) (fun z ↦ Ks (μ, z))
      (fun z ↦ Kt (μ, z)) u) hU hK hmeas
    (fun z hz ↦ ω.continuousAt_floerConformalJetCoeff_family (u := fun _ ↦ u) (p := (lam, z))
      (hJ z hz) (hKs z hz) (hKt z hz) ((hu z hz).comp _ contDiffAt_snd) (hρ z hz) (hρp z hz))
    (heq.mono fun _ hμ z hzU hzK ↦ by
      obtain ⟨hJz, hsz, htz⟩ := hμ z hzU hzK
      exact ω.floerConformalJetCoeff_congr_data ρ u hJz hsz htz)

/-- **Continuity of the coefficient field along a segment of maps.** Along the segment of maps
`u + μ (u' - u)`, the coefficient field on conformal jets is continuous jointly in `μ` and the
domain point at `(lam, z)` when `J` is `C¹` and `K_s`, `K_t` are `C²`, jointly in the domain and
target point, at `(z, u z + lam (u' z - u z))`, the maps `u` and `u'` are `C¹` at `z`, and the
weight is continuous and positive at `z`. -/
theorem continuousAt_floerConformalJetCoeff_add_smul_sub (ω : SymplecticForm V)
    {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u u' : ℝ × ℝ → V}
    {lam : ℝ} {z : ℝ × ℝ} (hJ : ContDiffAt ℝ 1 (uncurry J) (z, u z + lam • (u' z - u z)))
    (hKs : ContDiffAt ℝ 2 (uncurry Ks) (z, u z + lam • (u' z - u z)))
    (hKt : ContDiffAt ℝ 2 (uncurry Kt) (z, u z + lam • (u' z - u z)))
    (hu : ContDiffAt ℝ 1 u z) (hu' : ContDiffAt ℝ 1 u' z) (hρ : ContinuousAt ρ z)
    (hρp : 0 < ρ z) :
    ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦
      ω.floerConformalJetCoeff ρ J Ks Kt (u + q.1 • (u' - u)) q.2) (lam, z) := by
  -- The segment is a family of maps over the parameter `μ`, and the data form a constant family.
  have hus : ContDiffAt ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ u q.2) (lam, z) := hu.comp _ contDiffAt_snd
  have hu's : ContDiffAt ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ u' q.2) (lam, z) := hu'.comp _ contDiffAt_snd
  have hπ {m : WithTop ℕ∞} : ContDiffAt ℝ m (fun x : (ℝ × (ℝ × ℝ)) × V ↦ (x.1.2, x.2))
      ((lam, z), u z + lam • (u' z - u z)) :=
    (contDiff_fst.snd.prodMk contDiff_snd).contDiffAt
  exact ω.continuousAt_floerConformalJetCoeff_family (J := fun q ↦ J q.2) (Ks := fun q ↦ Ks q.2)
    (Kt := fun q ↦ Kt q.2) (u := fun μ : ℝ ↦ u + μ • (u' - u)) (p := (lam, z))
    (hJ.comp (x := ((lam, z), u z + lam • (u' z - u z))) hπ)
    (hKs.comp (x := ((lam, z), u z + lam • (u' z - u z))) hπ)
    (hKt.comp (x := ((lam, z), u z + lam • (u' z - u z))) hπ)
    (hus.add (contDiffAt_fst.smul (hu's.sub hus))) hρ hρp

/-- The coefficient field on conformal jets is continuous on `U` when the weight is a conformal
weight on `U`, the data are `C¹` (and the Hamiltonians `C²`) along the graph of `u` over `U`, and
`u` is `C¹` on `U`. -/
theorem continuousOn_floerConformalJetCoeff (ω : SymplecticForm V) {U : Set (ℝ × ℝ)}
    {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} (hJ : ∀ z ∈ U, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ContDiffOn ℝ 1 u U) :
    ContinuousOn (ω.floerConformalJetCoeff ρ J Ks Kt u) U := by
  intro z hz
  -- The data form a constant family over the parameter space `ℝ`.
  have hπ {m : WithTop ℕ∞} :
      ContDiffAt ℝ m (fun x : (ℝ × (ℝ × ℝ)) × V ↦ (x.1.2, x.2)) (((0 : ℝ), z), u z) :=
    (contDiff_fst.snd.prodMk contDiff_snd).contDiffAt
  have h := ω.continuousAt_floerConformalJetCoeff_family (P := ℝ) (J := fun q ↦ J q.2)
    (Ks := fun q ↦ Ks q.2) (Kt := fun q ↦ Kt q.2) (u := fun _ ↦ u) (p := (0, z))
    ((hJ z hz).comp (((0 : ℝ), z), u z) hπ) ((hKs z hz).comp (((0 : ℝ), z), u z) hπ)
    ((hKt z hz).comp (((0 : ℝ), z), u z) hπ)
    ((hu.contDiffAt (hρ.isOpen.mem_nhds hz)).comp _ contDiffAt_snd)
    (hρ.continuousOn.continuousAt (hρ.isOpen.mem_nhds hz)) (hρ.pos z hz)
  exact (h.comp (f := fun w : ℝ × ℝ ↦ ((0 : ℝ), w))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

/-- **The coefficient field on conformal jets is bounded when the data are constant near
infinity.** Let `ρ` be a conformal weight on the whole plane, and let the Floer data `J`, `K_s`,
`K_t` be a fixed `J₀` and the zero perturbation on `‖w‖ ≥ T`, with `J` `C¹` and `K_s`, `K_t` `C²`
along a `C¹` map `u`. Then the coefficient field of the linearized Floer operator on the conformal
jets of `ρ` is essentially bounded on the plane: on `‖w‖ ≥ T` it is that of `∂s + J₀ ∂t`. -/
theorem memLp_floerConformalJetCoeff_of_eq_base (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsWeight univ ρ) {J : ℝ × ℝ → V → V →L[ℝ] V} {J₀ : V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {T : ℝ}
    (hJ₀ : ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, J z y = J₀)
    (hKs₀ : ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Ks z y = 0)
    (hKt₀ : ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Kt z y = 0)
    (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 1 u) :
    MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict univ) := by
  have hcont := ω.continuousOn_floerConformalJetCoeff hρ (fun z _ ↦ hJ z) (fun z _ ↦ hKs z)
    (fun z _ ↦ hKt z) hu.contDiffOn
  -- On the compact square `‖w‖ ≤ T` the field is continuous, hence bounded.
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ × ℝ) T).exists_bound_of_continuousOn
    (hcont.mono (subset_univ _))
  refine memLp_top_of_bound (hcont.aestronglyMeasurable MeasurableSet.univ) (max B (1 + ‖J₀‖))
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rcases le_or_gt ‖z‖ T with hz | hz
  · exact (hB z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
  -- Beyond the square the field is that of the Cauchy–Riemann operator of `J₀`.
  refine le_max_of_le_right ((ω.norm_floerConformalJetCoeff_le _ _ _ _ _ z).trans_eq ?_)
  rw [ω.floerLinearizationCoeff_eq_zero_of_eq_base u (hJ₀ z hz.le) (hKs₀ z hz.le)
    (hKt₀ z hz.le), norm_zero, mul_zero, add_zero, hJ₀ z hz.le]

/-- **Essential boundedness of the coefficient field from pointwise closeness.** Let `ρ` be a
weight on a set `U` of the plane, let `J` be of class `C¹` and `K_s`, `K_t` of class `C²` on `U`,
let the map `w` be `C¹` on `U`, let `M` be essentially bounded by `B_M` on `U`, let `S` be a
function on `U`, and let `ε ≤ 1`. Suppose that at almost every point `z` of `U` the coefficient
field for `ρ` of `(J, K_s, K_t)` along `w` is within `ε` of `M z` if `S z < R`, and has norm at
most `B` if `S z ≥ R`. Then the coefficient field along `w` is essentially bounded on `U`, by
`max (B_M + 1) B`, and within `ε` of `M` where `S < R`. Each end at which a map is pre-glued
supplies the pointwise estimates, with `S` the coordinate of the end along it. -/
theorem memLp_and_ae_floerConformalJetCoeff_of_ae_norm_le (ω : SymplecticForm V)
    {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ U, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {Ks Kt : ℝ × ℝ → V → ℝ} (hKs : ∀ z ∈ U, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ U, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y)) {w : ℝ × ℝ → V}
    (hw : ContDiffOn ℝ 1 w U) {M : ℝ × ℝ → V × V × V →L[ℝ] V} {BM : ℝ}
    (hMae : ∀ᵐ z ∂volume.restrict U, ‖M z‖ ≤ BM) {S : ℝ × ℝ → ℝ} {R ε B : ℝ} (hε : ε ≤ 1)
    (hpt : ∀ᵐ z ∂volume.restrict U,
      (S z < R → ‖ω.floerConformalJetCoeff ρ
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z - M z‖ ≤ ε) ∧
      (R ≤ S z → ‖ω.floerConformalJetCoeff ρ
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z‖ ≤ B)) :
    MemLp (ω.floerConformalJetCoeff ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w) ∞ (volume.restrict U) ∧
    (∀ᵐ z ∂volume.restrict U, ‖ω.floerConformalJetCoeff ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z‖ ≤ max (BM + 1) B) ∧
    (∀ᵐ z ∂volume.restrict U, S z < R →
      ‖ω.floerConformalJetCoeff ρ
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z - M z‖ ≤ ε) := by
  -- The coefficient field along `w` is continuous on `U`, and bounded.
  have hM'B : ∀ᵐ z ∂volume.restrict U, ‖ω.floerConformalJetCoeff ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z‖ ≤ max (BM + 1) B := by
    filter_upwards [hMae, hpt] with z hMz hz
    rcases lt_or_ge (S z) R with h | h
    · refine le_max_of_le_left ?_
      linarith [norm_le_norm_add_norm_sub' (ω.floerConformalJetCoeff ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z) (M z), hz.1 h]
    · exact le_max_of_le_right (hz.2 h)
  have hM'c := ω.continuousOn_floerConformalJetCoeff hρ
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks := Ks) (Kt := Kt) (u := w)
    (fun z hz ↦ hJ z hz _) (fun z hz ↦ hKs z hz _) (fun z hz ↦ hKt z hz _) hw
  exact ⟨memLp_top_of_bound (hM'c.aestronglyMeasurable hρ.isOpen.measurableSet) _ hM'B, hM'B,
    hpt.mono fun z hz ↦ hz.1⟩

variable (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ)

/-- The linearized Floer operator `D_u` along `u`, as an operator from the Sobolev space
`W^{1,2}_0(U, V)` of the conformal metric `ρ (ds² + dt²)` (`TauCeti.ConformalSobolev.H1`) to
`L²(U, V)`. It is the first-order operator `TauCeti.jetOperator` of the coefficient
field on conformal jets, and it is `0` by convention when this field is not
essentially bounded on `U`. -/
def floerConformalSobolevOperator (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) : H1 V U ρ →L[ℝ] Lp V 2 (volume.restrict U) :=
  (jetOperator 2 (volume.restrict U) (ω.floerConformalJetCoeff ρ J Ks Kt u)).comp
    (H1 V U ρ).subtypeL

/-- The definition of the conformal Sobolev realization of the linearized Floer operator. -/
theorem floerConformalSobolevOperator_def (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    ω.floerConformalSobolevOperator U ρ J Ks Kt u =
      (jetOperator 2 (volume.restrict U) (ω.floerConformalJetCoeff ρ J Ks Kt u)).comp
        (H1 V U ρ).subtypeL :=
  (rfl)

/-- For a constant structure `J₀` and the zero perturbation, the realization of `D_u` is the
realization of the Cauchy–Riemann operator `∂s + J₀ ∂t` and does not depend on the map `u`
(`floerConformalJetCoeff_const`). -/
theorem floerConformalSobolevOperator_const_eq (ω : SymplecticForm V) (J₀ : V →L[ℝ] V)
    (u u' : ℝ × ℝ → V) :
    ω.floerConformalSobolevOperator U ρ (fun _ _ ↦ J₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u =
      ω.floerConformalSobolevOperator U ρ (fun _ _ ↦ J₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u' := by
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def,
    floerConformalJetCoeff_const, floerConformalJetCoeff_const]

/-- If the realization of `D_u` on `U` has a finite-dimensional kernel, so has the first-order
operator of its coefficient field, which is the same operator
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_def`). -/
theorem finiteDimensional_ker_jetOperator_floerConformalJetCoeff (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator U ρ J Ks Kt u).ker] :
    FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U)
      (ω.floerConformalJetCoeff ρ J Ks Kt u)).comp (H1 V U ρ).subtypeL).ker := by
  rw [← floerConformalSobolevOperator_def]
  infer_instance

variable {U ρ}

/-- If the realization of `D_u` on `U` is onto, so is the first-order operator of its coefficient
field stabilized by the zero map on `Unit`. -/
theorem surjective_jetOperator_floerConformalJetCoeff_coprod_zero (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator U ρ J Ks Kt u)) :
    Function.Surjective (((jetOperator 2 (volume.restrict U)
      (ω.floerConformalJetCoeff ρ J Ks Kt u)).comp (H1 V U ρ).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 (volume.restrict U))) := fun y ↦ by
  obtain ⟨ξ, hξ⟩ := hDu y
  rw [floerConformalSobolevOperator_def] at hξ
  exact ⟨(ξ, ()), by simpa using hξ⟩

/-- The conformal Sobolev realization of the linearized Floer operator only depends on the
coefficient field on conformal jets over `U`: two sets of Floer data and maps whose coefficient
fields agree on a measurable set `U` have the same realization on `U`. -/
theorem floerConformalSobolevOperator_congr_of_eqOn (ω : SymplecticForm V) (hU : MeasurableSet U)
    {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {u u' : ℝ × ℝ → V}
    (h : EqOn (ω.floerConformalJetCoeff ρ J Ks Kt u) (ω.floerConformalJetCoeff ρ J' Ks' Kt' u')
      U) :
    ω.floerConformalSobolevOperator U ρ J Ks Kt u =
      ω.floerConformalSobolevOperator U ρ J' Ks' Kt' u' := by
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def,
    jetOperator_congr_ae ((ae_restrict_iff' hU).2 (Filter.Eventually.of_forall h))]

/-- **Moving the map is moving the data.** On a measurable set `U` on which `u` and `d` are
differentiable and each `K_t(z)` is differentiable near `u(z) + d(z)`, the conformal Sobolev
realization of the linearized Floer operator along `u + d` is that along `u` of the data read at
the moved target point `y + d(z)`, with `K_t` corrected by the linear function `-ω(∂t d(z), ·)`
(`floerConformalJetCoeff_fun_add_eq_comp_add_right`). -/
theorem floerConformalSobolevOperator_fun_add_eq_comp_add_right (ω : SymplecticForm V)
    (hU : MeasurableSet U) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u d : ℝ × ℝ → V}
    (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) (hd : ∀ z ∈ U, DifferentiableAt ℝ d z)
    (hKt : ∀ z ∈ U, ∀ᶠ y in 𝓝 (u z + d z), DifferentiableAt ℝ (Kt z) y) :
    ω.floerConformalSobolevOperator U ρ J Ks Kt (fun w ↦ u w + d w) =
      ω.floerConformalSobolevOperator U ρ (fun w y ↦ J w (y + d w)) (fun w y ↦ Ks w (y + d w))
        (fun w y ↦ Kt w (y + d w) - ω (fderiv ℝ d w stdComplexLineImag) y) u :=
  ω.floerConformalSobolevOperator_congr_of_eqOn hU fun z hz ↦
    ω.floerConformalJetCoeff_fun_add_eq_comp_add_right ρ J Ks Kt (hu z hz) (hd z hz) (hKt z hz)

/-- **The moved `K_t` of a family is as regular as the original one along the moved map.** For
families `K` of Hamiltonians and `d` of maps on the plane depending on a parameter in `P`, the
Hamiltonians `(q, y) ↦ K q (y + d q) - ω(∂t d(q), y)` of
`floerConformalSobolevOperator_fun_add_eq_comp_add_right`, read along the family, are `C^n` at
`(p, y)` when `K` is `C^n` at `(p, y + d p)` and `d` is `C^m` at `p`, for `n + 1 ≤ m`. -/
theorem contDiffAt_uncurry_comp_add_sub_fderiv (ω : SymplecticForm V) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {K : P × (ℝ × ℝ) → V → ℝ} {d : P × (ℝ × ℝ) → V}
    {p : P × (ℝ × ℝ)} {y : V} {m n : WithTop ℕ∞} (hK : ContDiffAt ℝ n (uncurry K) (p, y + d p))
    (hd : ContDiffAt ℝ m d p) (hnm : n + 1 ≤ m) :
    ContDiffAt ℝ n (uncurry fun q x ↦
      K q (x + d q) - ω (fderiv ℝ (fun w ↦ d (q.1, w)) q.2 stdComplexLineImag) x) (p, y) :=
  (ContDiffAt.comp_prodMk_add (g := uncurry K) hK (hd.of_le (le_self_add.trans hnm))).sub
    (ω.contDiffAt_apply_clm_apply stdComplexLineImag y (hd.fderiv_slice hnm))

/-! ### Moved data along families of maps -/

section Moved

variable {X P : Type*}

/-- The almost complex structures of a family of data read at the target point moved by a family
`d` of maps: `(p, y) ↦ J p (y + d p)`. -/
def movedAlmostComplex (J : X → V → AlmostComplexStructure V) (d : X → V) :
    X → V → AlmostComplexStructure V :=
  fun p y ↦ J p (y + d p)

/-- The `ds`-Hamiltonians of a family of data read at the target point moved by a family `d` of
maps: `(p, y) ↦ K p (y + d p)`. -/
def movedHamiltonian (K : X → V → ℝ) (d : X → V) : X → V → ℝ :=
  fun p y ↦ K p (y + d p)

/-- The `dt`-Hamiltonians of a family of data over `P × (ℝ × ℝ)` read at the target point moved
by a family `d` of maps, corrected by the linear function `-ω(∂t d(μ, z), ·)`. Along `u`, these
are the `dt`-Hamiltonians whose operator is that of the original data along `u + d(μ, ·)`
(`floerConformalSobolevOperator_fun_add_eq_comp_add_right`). -/
def movedTimeHamiltonian (ω : SymplecticForm V) (K : P × (ℝ × ℝ) → V → ℝ)
    (d : P × (ℝ × ℝ) → V) : P × (ℝ × ℝ) → V → ℝ :=
  fun p y ↦ K p (y + d p) - ω (fderiv ℝ (fun w ↦ d (p.1, w)) p.2 stdComplexLineImag) y

omit [FiniteDimensional ℝ V] in
@[simp]
theorem movedAlmostComplex_apply (J : X → V → AlmostComplexStructure V) (d : X → V) (p : X)
    (y : V) :
    movedAlmostComplex J d p y = J p (y + d p) :=
  (rfl)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
@[simp]
theorem movedHamiltonian_apply (K : X → V → ℝ) (d : X → V) (p : X) (y : V) :
    movedHamiltonian K d p y = K p (y + d p) :=
  (rfl)

omit [FiniteDimensional ℝ V] in
@[simp]
theorem movedTimeHamiltonian_apply (ω : SymplecticForm V) (K : P × (ℝ × ℝ) → V → ℝ)
    (d : P × (ℝ × ℝ) → V) (p : P × (ℝ × ℝ)) (y : V) :
    ω.movedTimeHamiltonian K d p y =
      K p (y + d p) - ω (fderiv ℝ (fun w ↦ d (p.1, w)) p.2 stdComplexLineImag) y :=
  (rfl)

/-- **Moving the map is moving the data**, for a family `d` of maps at the parameter `μ`: on a
measurable set `U` on which `u` and `d(μ, ·)` are differentiable and each `K_t(μ, z)` is
differentiable near `u(z) + d(μ, z)`, the conformal Sobolev realization of the linearized Floer
operator along `u + d(μ, ·)` is that along `u` of the moved data at `μ`
(`floerConformalSobolevOperator_fun_add_eq_comp_add_right`). -/
theorem floerConformalSobolevOperator_fun_add_eq_moved (ω : SymplecticForm V)
    (hU : MeasurableSet U) (J : P × (ℝ × ℝ) → V → AlmostComplexStructure V)
    (Ks Kt : P × (ℝ × ℝ) → V → ℝ) {u : ℝ × ℝ → V} {d : P × (ℝ × ℝ) → V} (μ : P)
    (hu : ∀ z ∈ U, DifferentiableAt ℝ u z)
    (hd : ∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ d (μ, w)) z)
    (hKt : ∀ z ∈ U, ∀ᶠ y in 𝓝 (u z + d (μ, z)), DifferentiableAt ℝ (Kt (μ, z)) y) :
    ω.floerConformalSobolevOperator U ρ (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) (fun w ↦ u w + d (μ, w)) =
      ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (movedAlmostComplex J d (μ, z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ movedHamiltonian Ks d (μ, z)) (fun z ↦ ω.movedTimeHamiltonian Kt d (μ, z)) u :=
  ω.floerConformalSobolevOperator_fun_add_eq_comp_add_right hU _ _ _ hu hd hKt

omit [FiniteDimensional ℝ V] in
/-- Where a family `d` of maps vanishes at `p`, the moved almost complex structures at `p` are the
original ones. -/
theorem movedAlmostComplex_eq_of_eq_zero (J : X → V → AlmostComplexStructure V) {d : X → V}
    {p : X} (h : d p = 0) :
    movedAlmostComplex J d p = J p :=
  funext fun y ↦ by simp [h]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Where a family `d` of maps vanishes at `p`, the moved Hamiltonians at `p` are the original
ones. -/
theorem movedHamiltonian_eq_of_eq_zero (K : X → V → ℝ) {d : X → V} {p : X} (h : d p = 0) :
    movedHamiltonian K d p = K p :=
  funext fun y ↦ by simp [h]

omit [FiniteDimensional ℝ V] in
/-- Where a family `d` of maps and its derivative along the domain vanish at `p`, the moved
`dt`-Hamiltonians at `p` are the original ones. -/
theorem movedTimeHamiltonian_eq_of_eq_zero_of_fderiv_eq_zero (ω : SymplecticForm V)
    (K : P × (ℝ × ℝ) → V → ℝ) {d : P × (ℝ × ℝ) → V} {p : P × (ℝ × ℝ)} (h₀ : d p = 0)
    (h₁ : fderiv ℝ (fun w ↦ d (p.1, w)) p.2 = 0) :
    ω.movedTimeHamiltonian K d p = K p :=
  funext fun y ↦ by simp [h₀, h₁]

omit [FiniteDimensional ℝ V] in
/-- Where a family `d` of maps vanishes near `w` at the parameter `μ`, the moved `dt`-Hamiltonians
at `(μ, w)` are the original ones. -/
theorem movedTimeHamiltonian_eq_of_eventuallyEq_zero (ω : SymplecticForm V)
    (K : P × (ℝ × ℝ) → V → ℝ) {d : P × (ℝ × ℝ) → V} {μ : P} {w : ℝ × ℝ}
    (hd : (fun w' ↦ d (μ, w')) =ᶠ[𝓝 w] 0) :
    ω.movedTimeHamiltonian K d (μ, w) = K (μ, w) :=
  ω.movedTimeHamiltonian_eq_of_eq_zero_of_fderiv_eq_zero K hd.eq_of_nhds
    (hd.fderiv_eq.trans (by rw [Pi.zero_def, fderiv_const_apply]))

/-- Where the moved data at `(μ, w)` are the original data, a map `u` solving the Floer equation of
the original data at `w` solves that of the moved data. -/
theorem isComplexLinearMap_movedAlmostComplex_of_eq {ω : SymplecticForm V}
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : P × (ℝ × ℝ) → V → ℝ}
    {u : ℝ × ℝ → V} {d : P × (ℝ × ℝ) → V} {μ : P} {w : ℝ × ℝ}
    (hdata : movedAlmostComplex J d (μ, w) = J (μ, w) ∧
      movedHamiltonian Ks d (μ, w) = Ks (μ, w) ∧ ω.movedTimeHamiltonian Kt d (μ, w) = Kt (μ, w))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, w) (u w))
      (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u w : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (movedAlmostComplex J d (μ, w) (u w))
      (ω.perturbedFDeriv (fun w ↦ movedHamiltonian Ks d (μ, w))
        (fun w ↦ ω.movedTimeHamiltonian Kt d (μ, w)) u w : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨hJ', hKs', hKt'⟩ := hdata
  rw [hJ', ω.perturbedFDeriv_congr u (Ks' := fun w ↦ Ks (μ, w)) (Kt' := fun w ↦ Kt (μ, w)) hKs'
    hKt']
  exact hF

/-- Where a family `d` of maps vanishes near `w` at the parameter `μ`, a map `u` solving the Floer
equation of the original data at `w` solves that of the moved data. -/
theorem isComplexLinearMap_movedAlmostComplex_of_eventuallyEq_zero {ω : SymplecticForm V}
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : P × (ℝ × ℝ) → V → ℝ}
    {u : ℝ × ℝ → V} {d : P × (ℝ × ℝ) → V} {μ : P} {w : ℝ × ℝ}
    (hd : (fun w' ↦ d (μ, w')) =ᶠ[𝓝 w] 0)
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, w) (u w))
      (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u w : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (movedAlmostComplex J d (μ, w) (u w))
      (ω.perturbedFDeriv (fun w ↦ movedHamiltonian Ks d (μ, w))
        (fun w ↦ ω.movedTimeHamiltonian Kt d (μ, w)) u w : ℝ × ℝ →ₗ[ℝ] V) :=
  isComplexLinearMap_movedAlmostComplex_of_eq ⟨movedAlmostComplex_eq_of_eq_zero J hd.eq_of_nhds,
    movedHamiltonian_eq_of_eq_zero Ks hd.eq_of_nhds,
    ω.movedTimeHamiltonian_eq_of_eventuallyEq_zero Kt hd⟩ hF

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : WithTop ℕ∞}

/-- Where the almost complex structures are `C^n` at `(p, y + d p)` and `d` is `C^n` at `p`, the
moved almost complex structures are `C^n` at `(p, y)`. -/
theorem contDiffAt_movedAlmostComplex {J : X → V → AlmostComplexStructure V} {d : X → V} {p : X}
    {y : V}
    (hJ : ContDiffAt ℝ n (fun q : X × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
      (p, y + d p))
    (hd : ContDiffAt ℝ n d p) :
    ContDiffAt ℝ n
      (fun q : X × V ↦ (movedAlmostComplex J d q.1 q.2).toLinearMap.toContinuousLinearMap) (p, y) :=
  ContDiffAt.comp_prodMk_add
    (g := fun q : X × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) hJ hd

omit [FiniteDimensional ℝ V] in
/-- Where a family `K` of Hamiltonians is `C^n` at `(p, y + d p)` and `d` is `C^n` at `p`, the
moved Hamiltonians are `C^n` at `(p, y)`. -/
theorem contDiffAt_movedHamiltonian {K : X → V → ℝ} {d : X → V} {p : X} {y : V}
    (hK : ContDiffAt ℝ n (uncurry K) (p, y + d p)) (hd : ContDiffAt ℝ n d p) :
    ContDiffAt ℝ n (uncurry (movedHamiltonian K d)) (p, y) :=
  ContDiffAt.comp_prodMk_add (g := uncurry K) hK hd

/-- Where a family `K` of Hamiltonians is `C^n` at `((μ, z), y + d (μ, z))` and `d` is `C^{n+1}`
at `(μ, z)`, the moved `dt`-Hamiltonians are `C^n` at `((μ, z), y)`. -/
theorem contDiffAt_movedTimeHamiltonian (ω : SymplecticForm V) {K : P × (ℝ × ℝ) → V → ℝ}
    {d : P × (ℝ × ℝ) → V} {μ : P} {z : ℝ × ℝ} {y : V}
    (hK : ContDiffAt ℝ n (uncurry K) ((μ, z), y + d (μ, z))) (hd : ContDiffAt ℝ (n + 1) d (μ, z)) :
    ContDiffAt ℝ n (uncurry (ω.movedTimeHamiltonian K d)) ((μ, z), y) :=
  ω.contDiffAt_uncurry_comp_add_sub_fderiv hK hd le_rfl

end Moved

/-- When the coefficient field on conformal jets is essentially bounded on `U`, the conformal
Sobolev realization of the linearized Floer operator acts pointwise on an `L²` jet `x ∈ H1` by the
coefficient field. -/
theorem coeFn_floerConformalSobolevOperator (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U)) (x : H1 V U ρ) :
    ω.floerConformalSobolevOperator U ρ J Ks Kt u x =ᵐ[volume.restrict U]
      fun z ↦ ω.floerConformalJetCoeff ρ J Ks Kt u z
        ((x : Lp (V × V × V) 2 (volume.restrict U)) z) :=
  coeFn_jetOperator (p := 2) hM x

/-- On the jet of a test section `ξ`, the conformal Sobolev realization of the linearized Floer
operator is `D_u ξ`, when the coefficient field on conformal jets is essentially bounded on `U`. -/
theorem floerConformalSobolevOperator_toLp_jet_ae_eq (ω : SymplecticForm V) (hρ : IsWeight U ρ)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u ξ : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hξ : ξ ∈ testSection V U) :
    ω.floerConformalSobolevOperator U ρ J Ks Kt u
        ⟨(memLp_jet hρ hξ).toLp (jet ρ ξ), jetSubmodule_le_H1 (toLp_jet_mem_jetSubmodule hρ hξ)⟩
      =ᵐ[volume.restrict U] ω.floerLinearization J Ks Kt u ξ := by
  filter_upwards [jetOperator_toLp_jet_ae_eq hρ hM hξ,
    ae_restrict_mem hρ.isOpen.measurableSet] with z h hz
  rw [floerConformalSobolevOperator_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    h, floerConformalJetCoeff_jet ω J Ks Kt u ξ (hρ.pos z hz)]

/-- **The operator of constant data.** For a constant structure `J₀` and the zero perturbation,
the conformal Sobolev realization of the linearized Floer operator is the Cauchy–Riemann operator
`∂s + J₀ ∂t`: along every map `u`, it acts on an `L²` jet `(a, b, c) ∈ H1` as `b + J₀ c`. -/
theorem coeFn_floerConformalSobolevOperator_const (ω : SymplecticForm V) (J₀ : V →L[ℝ] V)
    (u : ℝ × ℝ → V) (x : H1 V U ρ) :
    ω.floerConformalSobolevOperator U ρ (fun _ _ ↦ J₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u x
      =ᵐ[volume.restrict U] fun z ↦
        ((x : Lp (V × V × V) 2 (volume.restrict U)) z).2.1 +
          J₀ ((x : Lp (V × V × V) 2 (volume.restrict U)) z).2.2 := by
  have hMl : MemLp (ω.floerConformalJetCoeff ρ (fun _ _ ↦ J₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) ∞
      (volume.restrict U) := by
    rw [floerConformalJetCoeff_const]
    exact memLp_top_const _
  filter_upwards [ω.coeFn_floerConformalSobolevOperator hMl x] with z hz
  rw [hz, floerConformalJetCoeff_const, firstOrderJetCoeff_apply]
  simp

/-- On the jet `x ∈ H1` of a test section `ξ`, the squared norm of the conformal Sobolev realization
of the linearized Floer operator is `∫ ‖D_u ξ‖²`, when the coefficient field on conformal jets is
essentially bounded on `U`. -/
theorem norm_floerConformalSobolevOperator_sq (ω : SymplecticForm V) (hρ : IsWeight U ρ)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u ξ : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hξ : ξ ∈ testSection V U) {x : H1 V U ρ}
    (hx : (x : Lp (V × V × V) 2 (volume.restrict U)) =ᵐ[volume.restrict U] jet ρ ξ) :
    ‖ω.floerConformalSobolevOperator U ρ J Ks Kt u x‖ ^ 2 =
      ∫ z, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2 := by
  have hxe : x = ⟨(memLp_jet hρ hξ).toLp (jet ρ ξ),
      jetSubmodule_le_H1 (toLp_jet_mem_jetSubmodule hρ hξ)⟩ :=
    Subtype.ext (Lp.ext (hx.trans (memLp_jet hρ hξ).coeFn_toLp.symm))
  have hae := floerConformalSobolevOperator_toLp_jet_ae_eq ω hρ hM hξ
  rw [← hxe] at hae
  rw [← Lp.integral_norm_sq_eq_norm_sq, integral_congr_ae (hae.mono fun z hz ↦
    congrArg (‖·‖ ^ 2) hz)]
  -- `D_u ξ` vanishes outside the support of `ξ`, which lies in `U`.
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    rw [ω.floerLinearization_of_notMem_tsupport J Ks Kt u
      fun h ↦ hz ((mem_testSection_iff.1 hξ).2.2 h), norm_zero, zero_pow two_ne_zero]

/-- **Continuity of the realizations along a family of data.** Let `(J_p, K_{s,p}, K_{t,p})`, for
`p` in a subset `s` of a normed space `P`, be a family of Floer data which do not depend on `p` on
`U` off a compact set `K`. Suppose that at every point `z` of `K` and every parameter of `s` the
family is `C¹` (with `C²` Hamiltonians) jointly in the parameter, the domain point and the target
point at `((p, z), u z)`, `u` is `C¹` at `z`, and the weight is continuous and positive at `z`. If
the coefficient fields on conformal jets of the members are essentially bounded on `U`, then the
realizations `D_u : W^{1,2}_0(U, V) → L²(U, V)` of the linearized Floer operators of the members
depend continuously on `p ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_family (ω : SymplecticForm V)
    {U K : Set (ℝ × ℝ)} (hU : MeasurableSet U) (hK : IsCompact K) {ρ : ℝ × ℝ → ℝ}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {J : P × (ℝ × ℝ) → V → V →L[ℝ] V} {Ks Kt : P × (ℝ × ℝ) → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ p ∈ s, ∀ z ∈ K, ContDiffAt ℝ 1 (uncurry J) ((p, z), u z))
    (hKs : ∀ p ∈ s, ∀ z ∈ K, ContDiffAt ℝ 2 (uncurry Ks) ((p, z), u z))
    (hKt : ∀ p ∈ s, ∀ z ∈ K, ContDiffAt ℝ 2 (uncurry Kt) ((p, z), u z))
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) (hρ : ∀ z ∈ K, ContinuousAt ρ z)
    (hρp : ∀ z ∈ K, 0 < ρ z)
    (heq : ∀ p ∈ s, ∀ p' ∈ s, ∀ z ∈ U, z ∉ K →
      J (p, z) = J (p', z) ∧ Ks (p, z) = Ks (p', z) ∧ Kt (p, z) = Kt (p', z))
    (hM : ∀ p ∈ s, MemLp (ω.floerConformalJetCoeff ρ (fun z ↦ J (p, z)) (fun z ↦ Ks (p, z))
      (fun z ↦ Kt (p, z)) u) ∞ (volume.restrict U)) :
    ContinuousOn (fun p ↦ ω.floerConformalSobolevOperator U ρ (fun z ↦ J (p, z))
      (fun z ↦ Ks (p, z)) (fun z ↦ Kt (p, z)) u) s := by
  simp only [floerConformalSobolevOperator_def]
  refine (continuousOn_jetOperator hM fun lam hlam ↦ ?_).clm_comp continuousOn_const
  -- Convergence within `s` is convergence along the subtype `s`.
  rw [tendsto_nhdsWithin_iff_subtype hlam]
  refine tendsto_eLpNorm_top_sub_of_continuousAt_of_eq
    (M := fun p : s ↦ ω.floerConformalJetCoeff ρ (fun z ↦ J (p.val, z)) (fun z ↦ Ks (p.val, z))
      (fun z ↦ Kt (p.val, z)) u)
    hU hK (.of_forall fun p ↦ (hM p p.property).aestronglyMeasurable) (fun z hzK ↦ ?_)
    (.of_forall fun p z hz hzK ↦ ?_)
  -- On the compact set `K` the coefficient field is jointly continuous in `(p, z)`.
  · have h := ω.continuousAt_floerConformalJetCoeff_family (u := fun _ ↦ u) (p := (lam, z))
      (hJ lam hlam z hzK) (hKs lam hlam z hzK) (hKt lam hlam z hzK)
      ((hu z hzK).comp _ contDiffAt_snd) (hρ z hzK) (hρp z hzK)
    exact h.comp (x := ((⟨lam, hlam⟩ : s), z))
      (f := fun q : s × (ℝ × ℝ) ↦ ((q.1.val, q.2) : P × (ℝ × ℝ)))
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).continuousAt
  -- Off `K` the data, hence the coefficient fields, do not depend on `p`.
  · obtain ⟨hJz, hsz, htz⟩ := heq p p.property lam hlam z hz hzK
    exact ω.floerConformalJetCoeff_congr_data _ u hJz hsz htz

/-- **Continuity of the realizations along a segment of maps.** Let `u'` be a map that agrees with
`u` near every point of `U` off a compact set `K`. Along the segment of maps `u + c(ν) (u' - u)`
from `u` to `u'`, reparametrized by `c = projIcc 0 1`, the realizations
`D : W^{1,2}_0(U, V) → L²(U, V)` of the linearized Floer operators depend continuously on `ν` in
operator norm. This holds when, at every point `z` of `K`, `J` is `C¹` and `K_s`, `K_t` are `C²` at
`(z, y)` for every `y` on the segment between `u z` and `u' z`, the maps `u` and `u'` are `C¹` at
`z`, and the weight is continuous and positive at `z`, provided the coefficient fields on conformal
jets of the members are essentially bounded on `U`. -/
theorem continuous_floerConformalSobolevOperator_add_projIcc_smul_sub (ω : SymplecticForm V)
    {U K : Set (ℝ × ℝ)} (hU : MeasurableSet U) (hK : IsCompact K) {ρ : ℝ × ℝ → ℝ}
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u u' : ℝ × ℝ → V}
    (hJ : ∀ z ∈ K, ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 1 (uncurry J) (z, y))
    (hKs : ∀ z ∈ K, ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ K, ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) (hu' : ∀ z ∈ K, ContDiffAt ℝ 1 u' z)
    (hρ : ∀ z ∈ K, ContinuousAt ρ z) (hρp : ∀ z ∈ K, 0 < ρ z)
    (hu'u : ∀ z ∈ U, z ∉ K → u' =ᶠ[𝓝 z] u)
    (hM : ∀ ν : ℝ, MemLp (ω.floerConformalJetCoeff ρ J Ks Kt
      (u + (projIcc 0 1 zero_le_one ν : ℝ) • (u' - u))) ∞ (volume.restrict U)) :
    Continuous fun ν : ℝ ↦ ω.floerConformalSobolevOperator U ρ J Ks Kt
      (u + (projIcc 0 1 zero_le_one ν : ℝ) • (u' - u)) := by
  set c : ℝ → ℝ := fun ν ↦ (projIcc 0 1 zero_le_one ν : ℝ)
  set M : ℝ → ℝ × ℝ → V × V × V →L[ℝ] V := fun ν ↦
    ω.floerConformalJetCoeff ρ J Ks Kt (u + c ν • (u' - u))
  have hseg (ν : ℝ) (z : ℝ × ℝ) := add_projIcc_smul_sub_mem_segment (u z) (u' z) ν
  -- On `K` the coefficient fields are jointly continuous in the parameter and the domain point.
  have hjoint (ν : ℝ) (z : ℝ × ℝ) (hz : z ∈ K) : ContinuousAt (uncurry M) (ν, z) :=
    ContinuousAt.comp (f := fun x : ℝ × (ℝ × ℝ) ↦ (c x.1, x.2)) (x := (ν, z))
      (ω.continuousAt_floerConformalJetCoeff_add_smul_sub (hJ z hz _ (hseg ν z))
        (hKs z hz _ (hseg ν z)) (hKt z hz _ (hseg ν z)) (hu z hz) (hu' z hz) (hρ z hz)
        (hρp z hz))
      (((continuous_subtypeVal.comp continuous_projIcc).continuousAt.comp
        continuousAt_fst).prodMk continuousAt_snd)
  -- Off `K` the members agree with `u` nearby, so the coefficient fields do not depend on `ν`.
  have hoff (ν ν' : ℝ) (z : ℝ × ℝ) (hz : z ∈ U) (hzK : z ∉ K) : M ν' z = M ν z := by
    have hvE (ν : ℝ) : u + c ν • (u' - u) =ᶠ[𝓝 z] u :=
      (hu'u z hz hzK).mono fun w hw ↦ by simp [hw]
    exact (ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _ (hvE ν')).trans
      (ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _ (hvE ν)).symm
  rw [← continuousOn_univ]
  simp only [floerConformalSobolevOperator_def]
  exact (continuousOn_jetOperator (fun ν _ ↦ hM ν) fun ν _ ↦
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_eLpNorm_top_sub_of_continuousAt_of_eq
      (μ := volume) (M := M) hU hK (.of_forall fun ν' ↦ (hM ν').aestronglyMeasurable)
      (fun z hz ↦ hjoint ν z hz) (.of_forall fun ν' z hz hzK ↦ hoff ν ν' z hz hzK))).clm_comp
    continuousOn_const

/-- **Peetre's estimate from an energy estimate.** Let the coefficient field of the linearized
Floer operator `D_u` on the conformal jets of `ρ` be essentially bounded on `U`, let `K ⊆ U` be
compact, and suppose that every test section `ξ` on `U` has weighted energy

`∫_U (ρ ‖ξ‖² + ‖∂s ξ‖² + ‖∂t ξ‖²) ≤ C (∫ ‖D_u ξ‖² + ∫_K ‖ξ‖²)`.

Then there is `A` such that the jet `x ∈ W^{1,2}_0(U, V)` of every test section `ξ` satisfies
`‖x‖ ≤ A (‖D_u x‖ + ‖√ρ ξ‖_{L²(K)})`, the estimate consumed by Peetre's argument
`TauCeti.ConformalSobolev.finiteDimensional_ker_of_estimate`. -/
theorem exists_forall_norm_le_mul_norm_floerConformalSobolevOperator_add_of_integral_le
    (ω : SymplecticForm V) (hρ : IsWeight U ρ) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) {C : ℝ}
    (hest : ∀ ⦃ξ : ℝ × ℝ → V⦄, ξ ∈ testSection V U →
      ∫ z in U, (ρ z * ‖ξ z‖ ^ 2 + ‖fderiv ℝ ξ z (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ z (0, 1)‖ ^ 2) ≤
        C * ((∫ z, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2) + ∫ z in K, ‖ξ z‖ ^ 2)) :
    ∃ A, ∀ x : H1 V U ρ, (x : Lp (V × V × V) 2 (volume.restrict U)) ∈ jetSubmodule V U ρ →
      ‖x‖ ≤ A * (‖ω.floerConformalSobolevOperator U ρ J Ks Kt u x‖ +
        ‖restrictWeightedValue V U K x‖) := by
  -- On `K` the `L²` norm of a section is controlled by its weighted value.
  obtain ⟨B, hB⟩ :=
    exists_setIntegral_norm_sq_le_mul_norm_restrictWeightedValue_sq (V := V) hρ hK hKU
  set k := max C 0 * (1 + |B|)
  refine ⟨√k, fun x hx ↦ ?_⟩
  obtain ⟨ξ, hξ, hxξ⟩ := mem_jetSubmodule_iff.1 hx
  set D := ω.floerConformalSobolevOperator U ρ J Ks Kt u
  set R := restrictWeightedValue V U K
  have hY : ∫ z in K, ‖ξ z‖ ^ 2 ≤ |B| * ‖R x‖ ^ 2 :=
    (hB (mem_testSection_iff.1 hξ).1.continuous.continuousOn hxξ).trans
      (by gcongr; exact le_abs_self B)
  -- Assemble: `‖x‖² ≤ k (‖D x‖ + ‖R x‖)²`.
  have hx2 : ‖x‖ ^ 2 ≤ k * (‖D x‖ + ‖R x‖) ^ 2 := by
    have h₁ : C * ((∫ z, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2) + ∫ z in K, ‖ξ z‖ ^ 2) ≤
        max C 0 * (‖D x‖ ^ 2 + |B| * ‖R x‖ ^ 2) := by
      rw [← norm_floerConformalSobolevOperator_sq ω hρ hM hξ hxξ]
      exact mul_le_mul (le_max_left C 0) (by linarith)
        (add_nonneg (sq_nonneg _) (setIntegral_nonneg hK.measurableSet fun _ _ ↦ sq_nonneg _))
        (le_max_right C 0)
    have h₂ : ‖D x‖ ^ 2 + |B| * ‖R x‖ ^ 2 ≤ (1 + |B|) * (‖D x‖ + ‖R x‖) ^ 2 := by
      nlinarith [norm_nonneg (D x), norm_nonneg (R x), abs_nonneg B,
        mul_nonneg (norm_nonneg (D x)) (norm_nonneg (R x)),
        mul_nonneg (abs_nonneg B) (mul_nonneg (norm_nonneg (D x)) (norm_nonneg (R x))),
        mul_nonneg (abs_nonneg B) (sq_nonneg ‖D x‖)]
    calc ‖x‖ ^ 2 ≤ max C 0 * (‖D x‖ ^ 2 + |B| * ‖R x‖ ^ 2) :=
          (sq_norm_le_integral hρ hξ hxξ).trans ((hest hξ).trans h₁)
      _ ≤ max C 0 * ((1 + |B|) * (‖D x‖ + ‖R x‖) ^ 2) := by gcongr
      _ = k * (‖D x‖ + ‖R x‖) ^ 2 := by ring
  calc ‖x‖ = √(‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(k * (‖D x‖ + ‖R x‖) ^ 2) := Real.sqrt_le_sqrt hx2
    _ = √k * (‖D x‖ + ‖R x‖) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **A `J₀`-holomorphic element of `W^{1,2}_0` has vanishing derivatives.** Let `J₀` be an
`ω`-compatible complex structure, and let the derivative components of an `L²` jet
`(√ρ ξ, ξ_s, ξ_t) ∈ W^{1,2}_0(U, V)` satisfy the Cauchy–Riemann equation `ξ_s + J₀ ξ_t = 0`. Then
`ξ_s = ξ_t = 0`: the symplectic area `∫_U ω(ξ_s, ξ_t)` of an element of `W^{1,2}_0` vanishes
(`TauCeti.ConformalSobolev.integral_bilinForm_eq_zero_of_mem_H1`), and here it is the energy
`∫_U ω(ξ_t, J₀ ξ_t)` of `ξ_t` for the metric `ω(·, J₀ ·)`. -/
theorem ae_snd_eq_zero_of_mem_H1_of_ae_add_eq_zero (ω : SymplecticForm V)
    {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀)
    {x : Lp (V × V × V) 2 (volume.restrict U)} (hx : x ∈ H1 V U ρ)
    (hD : ∀ᵐ z ∂(volume.restrict U), (x z).2.1 + J₀ (x z).2.2 = 0) :
    ∀ᵐ z ∂(volume.restrict U), (x z).2 = 0 := by
  have harea := integral_bilinForm_eq_zero_of_mem_H1 ω.isAlt hx
  -- Along the Cauchy–Riemann equation, `ω(ξ_s, ξ_t) = ω(ξ_t, J₀ ξ_t)`.
  have hg : (fun z ↦ ω.toBilinForm (x z).2.1 (x z).2.2) =ᵐ[volume.restrict U]
      fun z ↦ ω.associatedBilinForm J₀ (x z).2.2 (x z).2.2 := by
    filter_upwards [hD] with z hz
    rw [eq_neg_of_add_eq_zero_left hz, map_neg, LinearMap.neg_apply, ω.isAlt.neg_eq,
      associatedBilinForm_apply]
  rw [integral_congr_ae hg] at harea
  have hc : MemLp (fun z ↦ (x z).2.2) 2 (volume.restrict U) :=
    (memLp_congr_ae (((ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL x)).1 (Lp.memLp _)
  have hint : Integrable (fun z ↦ ω.associatedBilinForm J₀ (x z).2.2 (x z).2.2)
      (volume.restrict U) := by
    have := ((ω.associatedBilinForm J₀).toContinuousBilinearMap).memLp_of_bilin 1 hc hc
    simpa [LinearMap.toContinuousBilinearMap_apply, memLp_one_iff_integrable] using this
  -- The energy of `ξ_t` vanishes, so `ξ_t = 0`, and then `ξ_s = -J₀ ξ_t = 0`.
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun z ↦ by simpa using h₀.positive.nonneg (x z).2.2) hint).1 harea, hD] with z hz hz'
  have hc0 : (x z).2.2 = 0 := h₀.positive.anisotropic _ (by simpa using hz)
  rw [hc0, map_zero, add_zero] at hz'
  exact Prod.ext hz' hc0

end TauCeti.SymplecticForm

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Fredholm property and the index along a segment of maps.** Under the hypotheses of
`continuous_floerConformalSobolevOperator_add_projIcc_smul_sub`, let the realizations
`D : W^{1,2}_0(U, V) → L²(U, V)` along every member `u + c(ν) (u' - u)` of the segment from `u`
to `u'` have finite-dimensional kernel and closed range. Then `D_{u'}` is Fredholm exactly when
`D_u` is, and then the two have the same index: the realizations form a continuous family over the
connected parameter line. -/
theorem isFredholm_floerConformalSobolevOperator_iff_and_index_eq_of_add_projIcc_smul_sub
    (ω : SymplecticForm V) {U K : Set (ℝ × ℝ)} (hU : MeasurableSet U) (hK : IsCompact K)
    {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u u' : ℝ × ℝ → V}
    (hJ : ∀ z ∈ K, ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 1 (uncurry J) (z, y))
    (hKs : ∀ z ∈ K, ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ K, ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) (hu' : ∀ z ∈ K, ContDiffAt ℝ 1 u' z)
    (hρ : ∀ z ∈ K, ContinuousAt ρ z) (hρp : ∀ z ∈ K, 0 < ρ z)
    (hu'u : ∀ z ∈ U, z ∉ K → u' =ᶠ[𝓝 z] u)
    (hM : ∀ ν : ℝ, MemLp (ω.floerConformalJetCoeff ρ J Ks Kt
      (u + (projIcc 0 1 zero_le_one ν : ℝ) • (u' - u))) ∞ (volume.restrict U))
    (hker : ∀ ν : ℝ, FiniteDimensional ℝ (ω.floerConformalSobolevOperator U ρ J Ks Kt
      (u + (projIcc 0 1 zero_le_one ν : ℝ) • (u' - u))).ker)
    (hrange : ∀ ν : ℝ, IsClosed ((ω.floerConformalSobolevOperator U ρ J Ks Kt
      (u + (projIcc 0 1 zero_le_one ν : ℝ) • (u' - u))).range : Set (Lp V 2 (volume.restrict U)))) :
    ((ω.floerConformalSobolevOperator U ρ J Ks Kt u').IsFredholm ↔
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u).IsFredholm) ∧
    ((ω.floerConformalSobolevOperator U ρ J Ks Kt u).IsFredholm →
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u').index =
        (ω.floerConformalSobolevOperator U ρ J Ks Kt u).index) := by
  have hT := ω.continuous_floerConformalSobolevOperator_add_projIcc_smul_sub hU hK hJ hKs hKt hu
    hu' hρ hρp hu'u hM
  have hFred := hT.isFredholm_iff_of_preconnectedSpace hker hrange
  have h0 : u + (projIcc 0 1 zero_le_one (0 : ℝ) : ℝ) • (u' - u) = u := by simp
  have h1 : u + (projIcc 0 1 zero_le_one (1 : ℝ) : ℝ) • (u' - u) = u' := by simp
  refine ⟨by simpa only [h0, h1] using hFred 1 0, fun h ↦ ?_⟩
  have := hT.index_eq_of_preconnectedSpace (fun ν ↦ (hFred ν 0).2 (by rwa [h0])) 1 0
  rwa [h0, h1] at this

end TauCeti.SymplecticForm
