/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.QuasilinearSection.Newton
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Operator.Splitting.Basic

/-!
# Floer cylinders and Floer strips near an approximate solution

Let `(V, ω)` be a finite-dimensional symplectic vector space and `w` a map of the cylinder or of
the strip that approximately solves the Floer equation
`F(u) = ∂s u + J(z, u) ∂t u + G(z, u) = 0`, with `G = -X_{K_s} - J X_{K_t}`
(`TauCeti.SymplecticForm.floerOperator`, `TauCeti.SymplecticForm.floerZerothOrder`): its defect
`F(w)` is small in `Lᵖ`, `2 < p < ∞`. If the realization `D_w` of the linearized operator along `w`
on the Sobolev space `W^{1,p}` has a bounded right inverse `Q`, the Newton iteration finds an
actual solution nearby: there is `ξ ∈ W^{1,p}` in the range of `Q`, of norm at most
`2 ‖Q‖ ‖F(w)‖`, such that `w + ξ` solves the Floer equation weakly, with the weak derivatives of
`ξ`. The smallness condition is `2 ‖Q‖² Λ ‖F(w)‖ < 1`, where `Λ = ‖e‖ (2 K + M B + N)` is built
from a bound `B` on `∂t w`, a bound `K` and a Lipschitz constant `M` of the derivative `J'` of `J`
in the target point, a Lipschitz constant `N` of the derivative `G'` of `G`, and the norm of the
Sobolev embedding `e : W^{1,p} → C⁰_b` giving the continuous representatives of the values.

The solution in the range of `Q` is one among many when `D_w` has a kernel. All weak solutions
`w + ξ` with `ξ` small are described by their kernel components `ξ - Q (D_w ξ) ∈ ker D_w`. Two weak
solutions `w + ξ`, `w + η` with `‖ξ‖, ‖η‖ ≤ r` satisfy
`(1 - ‖Q‖ Λ r) ‖ξ - η‖ ≤ ‖(ξ - Q (D_w ξ)) - (η - Q (D_w η))‖`, with no smallness of the defect, and
every `k ∈ ker D_w` with `‖k‖ ≤ κ` is the kernel component of a weak solution `w + ξ` with
`‖ξ - k‖ ≤ ρ`, as soon as `2 ‖Q‖ Λ (κ + ρ) ≤ 1` and `2 ‖Q‖ ‖F(w)‖ + ‖Q‖ Λ κ² ≤ ρ`. Near an
approximate solution the Floer solutions thus form a Lipschitz graph over a ball in `ker D_w`.
Applied to pre-glued maps, these are the existence and local uniqueness halves of the gluing of
broken Floer trajectories.

**Any space of jets.** The three statements hold on every space `X` of `Lᵖ(μ)` jets
`(ξ, ξ_s, ξ_t)` whose values have continuous representatives `e`, complete for the two existence
statements, with `D_w` the linearization `TauCeti.quasilinearLinearization` of the Floer
coefficients at `0`
(`TauCeti.SymplecticForm.`
`exists_mem_range_norm_le_ae_floer_add_of_quasilinearLinearization_eq`,
`TauCeti.SymplecticForm.`
`one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add_of_quasilinearLinearization_eq`,
`TauCeti.SymplecticForm.`
`exists_norm_sub_le_ae_floer_add_and_sub_apply_eq_of_quasilinearLinearization_eq`).
They are `TauCeti.exists_mem_range_norm_le_add_quasilinearSection_eq_zero` and its companions for
the Floer section `TauCeti.SymplecticForm.floerSection`, with the zeros of the section unpacked
into the weak Floer equation (`TauCeti.SymplecticForm.add_floerSection_eq_zero_iff`). When a
bounded linear map `ℓ` completes `D_w` to a pair `(D_w, ℓ)` with a bounded left inverse, weak
solutions near `w` are determined by their values under `ℓ`, Lipschitz in them
(`TauCeti.SymplecticForm.`
`one_sub_mul_norm_sub_le_mul_norm_of_ae_floer_add_of_quasilinearLinearization_eq`). Existence and
uniqueness together say that exactly one small `ξ` in the range of a right inverse of `D_w` makes
`w + ξ` a weak solution
(`TauCeti.SymplecticForm.`
`exists_mem_range_forall_ae_floer_add_iff_eq_of_quasilinearLinearization_eq`). When `D_w` is
close to a fixed isomorphism `X → Lᵖ(μ)`, exactly one `ξ` in a ball of `X` makes `w + ξ` a weak
solution, and the ball and the allowed size of the defect depend only on bounds on the data, so a
solution with invertible linearization persists under small perturbations of `(J, K_s, K_t)`
(`TauCeti.SymplecticForm.`
`exists_pos_forall_exists_forall_ae_floer_add_iff_eq_of_isInvertible_jetOperator`). Weak
solutions near `w` are weak solutions near `w'` when `w - w'` is represented in `X`
(`TauCeti.SymplecticForm.ae_floer_add_of_ae_eq_jet_sub_of_fst_ae_eq`). The weak
Floer equation written with `G` is equivalent to the one with the Hamiltonian vector fields inside
the derivative terms (`TauCeti.SymplecticForm.ae_floer_add_iff`).

**The cylinder.** On `W^{1,p}(ℝ × S¹, V)`, with `e = TauCeti.CylinderSobolev.continuousValue p`,
the linearization at `0` is the realization `TauCeti.SymplecticForm.floerSobolevOperator` of the
linearized Floer operator
(`TauCeti.SymplecticForm.quasilinearLinearization_zero_eq_floerSobolevOperator`), which gives
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add`,
`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add` and
`TauCeti.SymplecticForm.exists_norm_sub_le_ae_floer_add_and_sub_apply_eq`, and likewise the
comparison through a constraint `ℓ` and the change of base map
(`TauCeti.SymplecticForm.`
`one_sub_mul_norm_sub_le_mul_norm_of_ae_floer_add_of_comp_prod_eq_id`,
`TauCeti.SymplecticForm.ae_floer_add_of_ae_eq_jet_sub`). Existence and uniqueness together say that
exactly one small `ξ` in the range of a right inverse of `D_w` makes `w + ξ` a weak solution
(`TauCeti.SymplecticForm.exists_mem_range_forall_ae_floer_add_iff_eq`).

When a bounded linear map `ℓ` makes `(D_w, ℓ)` invertible, exactly one small `ξ` with `ℓ ξ = 0`
makes `w + ξ` a weak solution. This holds more generally for an equation with a further term
`Φ(ξ, σ)` that depends on a parameter `σ` in a Banach space and vanishes at `(0, σ₀)`, as the
equation of a family of Floer data does. If `Φ` is close to a linear map `(ξ, σ) ↦ ι σ` near
`(0, σ₀)` and `(ξ, σ) ↦ (D_w ξ + ι σ, ℓ ξ)` is invertible, then exactly one small pair
`(ξ, σ - σ₀)` with `ℓ ξ = 0` gives a weak solution
(`TauCeti.SymplecticForm.exists_forall_ae_floer_add_add_iff_eq_of_inverse_prod`); the equation
without a further term is the case `Λ = 0`, `Φ = 0`. The nonlinear part
enters through the fact that the Floer section is close to `D_w` on small balls
(`TauCeti.SymplecticForm.approximatesLinearOn_floerSection`).

The continuity and
differentiability hypotheses of the iteration hold for data `(J, K_s, K_t)` with `J` jointly
`C^ℓ` and `K_s`, `K_t` jointly `C^(ℓ+1)`, `ℓ ≥ 1`
(`TauCeti.SymplecticForm.`
`continuous_uncurry_floerData_and_differentiableAt_hamiltonianVectorField_of_contDiff`).
When `w` and `J` are `C^ℓ`, `ℓ ≥ 1`, and `Ks`, `Kt` are `C^(ℓ+1)`, all of period one in `t`, and
`J(z, w + ξ)² = -1` almost everywhere on the strip, the weak solution `w + ξ` is a `C^ℓ` solution
(`TauCeti.SymplecticForm.floerOperator_add_continuousValue_eq_zero_of_ae_floer`).

**The strip.** On the Sobolev space `W^{1,p}_F(ℝ × [0, 1], V)` of sections with boundary values in
subspaces `F₀` at `t = 0` and `F₁` at `t = 1` (`TauCeti.StripSobolev.W1p F₀ F₁ p`), with
`e = TauCeti.StripSobolev.continuousValueIccExtend F₀ F₁ p`, the linearization at `0` is the
realization `TauCeti.SymplecticForm.floerStripSobolevOperator` of the linearized Floer operator of
the strip (`TauCeti.SymplecticForm.quasilinearLinearization_zero_eq_floerStripSobolevOperator`),
which gives the same three statements for Floer strips
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add_continuousValueIccExtend`,
`TauCeti.SymplecticForm.`
`one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add_continuousValueIccExtend`,
`TauCeti.SymplecticForm.`
`exists_norm_sub_le_ae_floer_add_continuousValueIccExtend_and_sub_apply_eq`), the comparison
through a constraint and the change of base map (`TauCeti.SymplecticForm.`
`one_sub_mul_norm_sub_le_mul_norm_of_ae_floer_add_continuousValueIccExtend_of_comp_prod_eq_id`,
`TauCeti.SymplecticForm.ae_floer_add_continuousValueIccExtend_of_ae_eq_jet_sub`), and the
uniqueness of the small solution in the range of a right inverse (`TauCeti.SymplecticForm.`
`exists_mem_range_forall_ae_floer_add_continuousValueIccExtend_iff_eq`).
For closed `F₀`, `F₁`, the increment `ξ` takes values in `F₀` on `ℝ × {0}` and in `F₁` on
`ℝ × {1}` (`TauCeti.StripSobolev.continuousValueIccExtend_apply_zero_mem`,
`TauCeti.StripSobolev.continuousValueIccExtend_apply_one_mem`), so when `w` has boundary values
in `F₀` and `F₁`, for instance two Lagrangian subspaces, so do the solutions `w + ξ`. When `w`
and `J` are `C^ℓ` and `Ks`, `Kt` are `C^(ℓ+1)` on the open strip `ℝ × (0, 1)`, and
`J(z, w + ξ)² = -1` almost everywhere on the strip, such a weak solution `w + ξ` is `C^ℓ` on the
open strip (`TauCeti.SymplecticForm.contDiffOn_add_continuousValueIccExtend_of_ae_floer`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.5,
  on the zeros of the nonlinear Cauchy–Riemann section near an approximate solution.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
* D. Auroux, *A beginner's introduction to Fukaya categories*, in *Contact and Symplectic
  Topology*, Bolyai Soc. Math. Stud. 26 (2014), §1.2, on Floer strips with Lagrangian boundary.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

open StripSobolev (stripMeasure jet jet_apply)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
  {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-! ### Any space of jets -/

section Jets

variable {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}

/-- **The two forms of the weak Floer equation.** Along `w + ξ`, with the continuous
representative `e ξ` of the value of `ξ` and its weak derivatives `ξ_s`, `ξ_t`, the weak Floer
equation written with the zeroth-order term `G = -X_{K_s} - J X_{K_t}`,
`∂s w + ξ_s + J(w + ξ) (∂t w + ξ_t) + G(w + ξ) = 0`, is equivalent to the one written with the
Hamiltonian vector fields inside the derivative terms,
`∂s w + ξ_s - X_{K_s}(w + ξ) + J(w + ξ) (∂t w + ξ_t - X_{K_t}(w + ξ)) = 0`, almost everywhere. -/
theorem ae_floer_add_iff (ξ : X) :
    (∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e ξ z) (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p μ) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + e ξ z) = 0) ↔
      ∀ᵐ z ∂μ,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p μ) z).2.1 -
            ω.hamiltonianVectorField (Ks z) (w z + e ξ z) +
          J z (w z + e ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p μ) z).2.2 -
              ω.hamiltonianVectorField (Kt z) (w z + e ξ z)) = 0 := by
  refine Filter.eventually_congr (.of_forall fun z ↦ ?_)
  rw [floerZerothOrder_def, map_sub]
  constructor <;> intro h <;> rw [← h] <;> abel

/-- The Floer section around `w` at a weak solution `w + ξ` of the Floer equation is `-F(w)`. -/
private theorem floerSection_ae_eq_neg_floerOperator_of_ae_floer
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z)) (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    {ξ : X}
    (hξ : ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e ξ z) (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p μ) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + e ξ z) = 0) :
    ω.floerSection e J Ks Kt w ξ =ᵐ[μ] fun z ↦ -ω.floerOperator J Ks Kt w z := by
  filter_upwards [quasilinearSection_apply_ae he (.of_forall mem_univ) hJc.continuousOn
    hGc.continuousOn hw (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1)) hwB hJC hJL hGL ξ,
    hξ] with z h₁ h₂
  rw [floerSection_def, h₁, floerOperator_eq_add_floerZerothOrder, ← sub_eq_zero, ← h₂]
  abel

/-- **Floer solutions near an approximate solution, on any space of jets.** Let `e` give continuous
representatives of the values of the elements of a complete space `X` of `Lᵖ(μ)` jets, let `w` be a
measurable map with `∂t w` bounded by `B`, and let `J` be bounded and continuous, with derivative
`J'` in the target point bounded by `K` and `M`-Lipschitz, and let the zeroth-order term
`G = -X_{K_s} - J X_{K_t}` be continuous, with derivative `G'` in the target point bounded and
`N`-Lipschitz, uniformly in the domain point. Let `D` be the linearization of the Floer
coefficients at `0`, let `Q` be a right inverse of `D`, and let the defect `F(w)` lie in `Lᵖ(μ)`
with `2 ‖Q‖² Λ ‖F(w)‖ < 1`, `Λ = ‖e‖ (2 K + M B + N)`. Then some `ξ` in the range of `Q`, of norm
at most `2 ‖Q‖ ‖F(w)‖`, makes `w + ξ` a weak solution of the Floer equation: with the continuous
representative `e ξ` of the value of `ξ` and its weak derivatives `ξ_s`, `ξ_t`, almost everywhere,
`∂s w + ξ_s + J(w + ξ) (∂t w + ξ_t) + G(w + ξ) = 0`. -/
theorem exists_mem_range_norm_le_ae_floer_add_of_quasilinearLinearization_eq [CompleteSpace X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z)) {D : X →L[ℝ] Lp V p μ}
    (hD : quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) 0 = D)
    {Q : Lp V p μ →L[ℝ] X} (hQ : D.comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (ω.floerOperator J Ks Kt w) p μ)
    (hsmall : 2 * ‖Q‖ ^ 2 * (‖e‖ * (2 * K + M * B + N)) *
      (eLpNorm (ω.floerOperator J Ks Kt w) p μ).toReal < 1) :
    ∃ ξ ∈ range Q,
      ‖ξ‖ ≤ 2 * ‖Q‖ * (eLpNorm (ω.floerOperator J Ks Kt w) p μ).toReal ∧
      ∀ᵐ z ∂μ,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p μ) z).2.1 +
            J z (w z + e ξ z) (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p μ) z).2.2) +
          ω.floerZerothOrder J Ks Kt z (w z + e ξ z) = 0 := by
  subst hD
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerZerothOrder J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  obtain ⟨ξ, hξQ, hξn, hξc⟩ := exists_mem_range_norm_le_add_quasilinearSection_eq_zero he
    (.of_forall mem_univ) hJc.continuousOn hGc.continuousOn hJ'c.continuousOn hG'c.continuousOn hw
    (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1)) hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hQ
    (c := hF.toLp) (by rwa [Lp.norm_toLp])
  -- The zero of `F(w) + S ξ` is the weak Floer equation for `w + ξ`.
  refine ⟨ξ, hξQ, by rwa [Lp.norm_toLp] at hξn, (ae_floer_add_iff ξ).2
    ((add_floerSection_eq_zero_iff he hJc hGc hw hwB hJC hJL hGL hF.coeFn_toLp ξ).1
      (by rwa [floerSection_def]))⟩

/-- **Floer solutions near an approximate solution are determined by their kernel components, on
any space of jets.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add_of_quasilinearLinearization_eq`,
without completeness of `X`, let `D` be the linearization of the Floer coefficients at `0`, let
`Q` be any bounded linear map `Lᵖ(μ) → X`, typically a right inverse of `D`, and let
`Λ = ‖e‖ (2 K + M B + N)`. If `w + ξ` and `w + η` are weak solutions of the Floer equation with
`‖ξ‖, ‖η‖ ≤ r`, then `(1 - ‖Q‖ Λ r) ‖ξ - η‖ ≤ ‖(ξ - Q (D ξ)) - (η - Q (D η))‖`. When `Q` is a right
inverse of `D`, `ξ - Q (D ξ)` is the component of `ξ` in the kernel of `D`, so for `‖Q‖ Λ r < 1` a
weak solution `w + ξ` with `‖ξ‖ ≤ r` is determined by it, Lipschitz in it. No smallness of the
defect `F(w)` is assumed. -/
theorem one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add_of_quasilinearLinearization_eq
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z)) {D : X →L[ℝ] Lp V p μ}
    (hD : quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) 0 = D)
    (Q : Lp V p μ →L[ℝ] X) {r : ℝ} {ξ η : X} (hξ : ‖ξ‖ ≤ r) (hη : ‖η‖ ≤ r)
    (hξF : ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e ξ z) (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p μ) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + e ξ z) = 0)
    (hηF : ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e η z) (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p μ) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + e η z) = 0) :
    (1 - ‖Q‖ * (‖e‖ * (2 * K + M * B + N)) * r) * ‖ξ - η‖ ≤ ‖(ξ - Q (D ξ)) - (η - Q (D η))‖ := by
  subst hD
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerZerothOrder J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  -- Both sections equal `-F(w)`, so `ξ` and `η` are zeros of `-S ξ + S`.
  have hS : ω.floerSection e J Ks Kt w ξ = ω.floerSection e J Ks Kt w η :=
    Lp.ext ((floerSection_ae_eq_neg_floerOperator_of_ae_floer he hJc hGc hw hwB hJC hJL hGL
      hξF).trans (floerSection_ae_eq_neg_floerOperator_of_ae_floer he hJc hGc hw hwB hJC hJL hGL
        hηF).symm)
  exact one_sub_mul_norm_sub_le_norm_sub_sub_of_add_quasilinearSection_eq_zero he
    (.of_forall mem_univ) hJc.continuousOn hGc.continuousOn hJ'c.continuousOn hG'c.continuousOn hw
    (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1)) hwB hJC hJ hJ'K hJ'L hG hG'K hG'L Q
    (c := -ω.floerSection e J Ks Kt w ξ) hξ hη (by rw [← floerSection_def]; exact neg_add_cancel _)
    (by rw [← floerSection_def, hS]; exact neg_add_cancel _)

/-- **Floer solutions near one map are compared through a constraint, on any space of jets.** Under
the hypotheses of
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add_of_quasilinearLinearization_eq`,
without completeness of `X`, let `D` be the linearization of the Floer coefficients at `0`, let `ℓ`
be a bounded linear map on `X` such that the pair `(D, ℓ)` has a bounded left inverse `S`, and let
`Λ = ‖e‖ (2 K + M B + N)`. If `w + ξ` and `w + η` are weak solutions of the Floer equation with
`‖ξ‖, ‖η‖ ≤ r`, then `(1 - ‖S‖ Λ r) ‖ξ - η‖ ≤ ‖S‖ ‖ℓ (ξ - η)‖`. So for `‖S‖ Λ r < 1` a weak solution
`w + ξ` with `‖ξ‖ ≤ r` is determined by the value `ℓ ξ`. -/
theorem one_sub_mul_norm_sub_le_mul_norm_of_ae_floer_add_of_quasilinearLinearization_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z)) {D : X →L[ℝ] Lp V p μ}
    (hD : quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) 0 = D)
    {ℓ : X →L[ℝ] F} {S : Lp V p μ × F →L[ℝ] X}
    (hS : S.comp (D.prod ℓ) = ContinuousLinearMap.id ℝ _)
    {r : ℝ} {ξ η : X} (hξ : ‖ξ‖ ≤ r) (hη : ‖η‖ ≤ r)
    (hξF : ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e ξ z) (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p μ) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + e ξ z) = 0)
    (hηF : ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e η z) (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p μ) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + e η z) = 0) :
    (1 - ‖S‖ * (‖e‖ * (2 * K + M * B + N)) * r) * ‖ξ - η‖ ≤ ‖S‖ * ‖ℓ (ξ - η)‖ := by
  -- The map `Q y = S (y, 0)` inverts `D` up to the kernel component `S (0, ℓ ·)`.
  have h := one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add_of_quasilinearLinearization_eq he
    hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hD
    (S.comp (ContinuousLinearMap.inl ℝ (Lp V p μ) F)) hξ hη hξF hηF
  have hr : 0 ≤ r := (norm_nonneg ξ).trans hξ
  have hB : 0 ≤ B := (norm_nonneg _).trans (hwB 0)
  refine le_trans ?_
    (h.trans (ContinuousLinearMap.norm_sub_comp_inl_sub_le_of_comp_prod_eq_id hS ξ η))
  gcongr
  exact S.opNorm_comp_inl_le

/-- **Floer solutions near an approximate solution, on the range of a right inverse, on any space
of jets.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add_of_quasilinearLinearization_eq`,
let `D` be the linearization of the Floer coefficients at `0`, let `Q` be a right inverse of `D` of
norm at most `A`, and let `Λ = ‖e‖ (2 K + M B + N)`. If the defect `F(w)` has `Lᵖ(μ)` norm at most
`c`, and `2 A² Λ c < 1` and `A Λ r < 1`, then some `ξ` in the range of `Q` with `‖ξ‖ ≤ 2 A c` makes
`w + ξ` a weak solution of the Floer equation, and it is the only `η` in the range of `Q` with
`‖η‖ ≤ r` that does. -/
theorem exists_mem_range_forall_ae_floer_add_iff_eq_of_quasilinearLinearization_eq
    [CompleteSpace X] (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z)) {D : X →L[ℝ] Lp V p μ}
    (hD : quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) 0 = D)
    {Q : Lp V p μ →L[ℝ] X} (hQ : D.comp Q = ContinuousLinearMap.id ℝ _) {A c r : ℝ}
    (hQA : ‖Q‖ ≤ A) (hF : MemLp (ω.floerOperator J Ks Kt w) p μ)
    (hFc : (eLpNorm (ω.floerOperator J Ks Kt w) p μ).toReal ≤ c)
    (h₁ : 2 * A ^ 2 * (‖e‖ * (2 * K + M * B + N)) * c < 1)
    (h₃ : A * (‖e‖ * (2 * K + M * B + N)) * r < 1) :
    ∃ ξ ∈ range Q, ‖ξ‖ ≤ 2 * A * c ∧ ∀ η ∈ range Q, ‖η‖ ≤ r →
      ((∀ᵐ z ∂μ,
        fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p μ) z).2.1 +
            J z (w z + e η z) (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p μ) z).2.2) +
          ω.floerZerothOrder J Ks Kt z (w z + e η z) = 0) ↔ η = ξ) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hwB 0)
  have hA : 0 ≤ A := (norm_nonneg Q).trans hQA
  have hc : 0 ≤ c := ENNReal.toReal_nonneg.trans hFc
  -- A section in the range of `Q` has no component in the kernel of `D`.
  have hker {η : X} (hη : η ∈ range Q) : η - Q (D η) = 0 := by
    obtain ⟨a, rfl⟩ := hη
    rw [← ContinuousLinearMap.comp_apply D, hQ, ContinuousLinearMap.id_apply, sub_self]
  obtain ⟨ξ, hξQ, hξn, hξF⟩ := exists_mem_range_norm_le_ae_floer_add_of_quasilinearLinearization_eq
    he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hD hQ hF
    (lt_of_le_of_lt (by gcongr) h₁)
  replace hξn : ‖ξ‖ ≤ 2 * A * c := hξn.trans (by gcongr)
  refine ⟨ξ, hξQ, hξn, fun η hη hηr ↦ ⟨fun hηF ↦ ?_, fun h ↦ h ▸ hξF⟩⟩
  -- Compare `η` with `ξ` in the ball of radius `max r (2 A c)`, where `h₁` and `h₃` give the
  -- contraction.
  have h := one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add_of_quasilinearLinearization_eq he
    hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hD Q
    (hηr.trans (le_max_left r (2 * A * c))) (hξn.trans (le_max_right _ _)) hηF hξF
  rw [hker hη, hker hξQ, sub_zero, norm_zero] at h
  have hmax : ‖Q‖ * (‖e‖ * (2 * K + M * B + N)) * max r (2 * A * c) < 1 := by
    rcases le_total r (2 * A * c) with hrc | hrc
    · rw [max_eq_right hrc]
      calc ‖Q‖ * (‖e‖ * (2 * K + M * B + N)) * (2 * A * c)
          ≤ A * (‖e‖ * (2 * K + M * B + N)) * (2 * A * c) := by gcongr
        _ = 2 * A ^ 2 * (‖e‖ * (2 * K + M * B + N)) * c := by ring
        _ < 1 := h₁
    · have hr : 0 ≤ r := (by positivity : 0 ≤ 2 * A * c).trans hrc
      rw [max_eq_left hrc]
      exact lt_of_le_of_lt (by gcongr) h₃
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h (sub_pos.2 hmax)))

variable (ω) in
/-- **A rigid Floer solution persists under small perturbations of the data, as exactly one
solution, on any space of jets.** Let `e` give continuous representatives of the values of the
elements of a complete space `X` of `Lᵖ(μ)` jets, and let `M₀` be a measurable coefficient field on
jets whose first-order operator `X → Lᵖ(μ)` is an isomorphism. Given bounds `B`, `K`, `M`, `N`,
there are `A`, `δ`, `r > 0` such that the following holds for all Floer data `(J, K_s, K_t)` and all
measurable maps `w`. Let `J` be `C¹` and bounded and `K_s`, `K_t` be `C²`, let the derivatives in
the target point of `J` and of the zeroth-order term `G = -X_{K_s} - J X_{K_t}` be bounded, the
first by `K`, and `M`- and `N`-Lipschitz, and let `∂t w` be bounded by `B`. If the coefficient field
of the linearized Floer operator along `w` is within `δ` of `M₀` almost everywhere, and the defect
`F(w)` is in `Lᵖ(μ)` of norm at most `δ`, then some `ξ ∈ X` with `‖ξ‖ ≤ A ‖F(w)‖` and `‖ξ‖ ≤ r`
makes `w + ξ` a weak solution of the Floer equation, and it is the only `η ∈ X` with `‖η‖ ≤ r` that
does. -/
theorem exists_pos_forall_exists_forall_ae_floer_add_iff_eq_of_isInvertible_jetOperator
    [CompleteSpace X] (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {M₀ : ℝ × ℝ → V × V × V →L[ℝ] V} (hM₀m : AEStronglyMeasurable M₀ μ)
    (hM₀ : ((jetOperator p μ M₀).comp X.subtypeL).IsInvertible) (B : ℝ) (K M N : ℝ≥0) :
    ∃ A > 0, ∃ δ > 0, ∃ r > 0, ∀ {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
      {w : ℝ × ℝ → V} {C : ℝ} {L : ℝ≥0}, ContDiff ℝ 1 (Function.uncurry J) →
      ContDiff ℝ 2 (Function.uncurry Ks) → ContDiff ℝ 2 (Function.uncurry Kt) →
      AEStronglyMeasurable w μ → (∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) →
      (∀ z y, ‖J z y‖ ≤ C) → (∀ z y, ‖fderiv ℝ (J z) y‖ ≤ K) →
      (∀ z, LipschitzWith M (fderiv ℝ (J z))) →
      (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J Ks Kt z) y‖ ≤ L) →
      (∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder J Ks Kt z))) →
      (∀ᵐ z ∂μ, ‖ω.floerJetCoeff J Ks Kt w z - M₀ z‖ ≤ δ) →
      MemLp (ω.floerOperator J Ks Kt w) p μ →
      (eLpNorm (ω.floerOperator J Ks Kt w) p μ).toReal ≤ δ →
      ∃ ξ : X, ‖ξ‖ ≤ A * (eLpNorm (ω.floerOperator J Ks Kt w) p μ).toReal ∧
        ‖ξ‖ ≤ r ∧ ∀ η : X, ‖η‖ ≤ r →
          ((∀ᵐ z ∂μ,
            fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p μ) z).2.1 -
                ω.hamiltonianVectorField (Ks z) (w z + e η z) +
              J z (w z + e η z)
                (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p μ) z).2.2 -
                  ω.hamiltonianVectorField (Kt z) (w z + e η z)) = 0) ↔ η = ξ) := by
  -- `a` bounds the inverses of the linearized operators, and `Λ` is the constant of the iteration.
  set D₀ := (jetOperator p μ M₀).comp X.subtypeL
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * ‖D₀.inverse‖ + 1 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ‖e‖ * (2 * K + M * |B| + N) := ⟨_, rfl⟩
  have hinv : 0 ≤ ‖D₀.inverse‖ := ContinuousLinearMap.opNorm_nonneg _
  have ha0 : 0 < a := by linarith
  have hΛ0 : 0 ≤ Λ := hΛ ▸ mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / (a * Λ + 1) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ by positivity
  have hr1 : a * Λ * r < 1 := by
    rw [hr, mul_one_div, div_lt_one (by positivity)]
    linarith
  refine ⟨2 * a, by positivity, min (1 / (2 * a)) (r / (2 * a)), by positivity, r, hr0, ?_⟩
  intro J Ks Kt w C L hJ hKs hKt hw hwB hJC hJ'K hJ'M hG'L hG'N hδ hF hFδ
  have hB : |B| = B := abs_of_nonneg ((norm_nonneg _).trans (hwB 0))
  rw [hB] at hΛ
  -- The linearized operator along `w` is a small perturbation of `D₀`, hence invertible.
  obtain ⟨hJd, hGd, ⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ := ω.floerData_of_contDiff_uncurry hJ hKs hKt
  have hM := ω.memLp_top_floerJetCoeff (μ := μ) hJc hJ'c hG'c hw hJC hJ'K hG'L
    (fun z ↦ hJd z _) (fun z ↦ hGd z _) (fun z ↦ (hX z _).1) (fun z ↦ (hX z _).2) (.of_forall hwB)
  have hP : MemLp (ω.floerJetCoeff J Ks Kt w - M₀) ∞ μ :=
    memLp_top_of_bound (hM.aestronglyMeasurable.sub hM₀m) _ hδ
  obtain ⟨hDw, hQa⟩ := isInvertible_jetOperator_add_comp_subtypeL_and_norm_inverse_le
    (by simpa only [sub_sub_cancel] using hM.sub hP) hP hM₀ (ε := 1 / (2 * a)) (by positivity)
    (hδ.mono fun z hz ↦ hz.trans (min_le_left _ _)) (by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith)
  rw [add_sub_cancel] at hDw hQa
  replace hQa := hQa.trans (show 2 * ‖D₀.inverse‖ ≤ a by linarith)
  -- The defect is small enough for the Newton iteration, whose range condition is vacuous.
  have hc : 2 * a * (eLpNorm (ω.floerOperator J Ks Kt w) p μ).toReal ≤ r := by
    have h := hFδ.trans (min_le_right _ _)
    rwa [le_div_iff₀' (by positivity)] at h
  obtain ⟨ξ, -, hξ, hξη⟩ :=
    exists_mem_range_forall_ae_floer_add_iff_eq_of_quasilinearLinearization_eq he hJc hGc hJ'c
      hG'c hw hwB hJC hJd hJ'K hJ'M hGd hG'L hG'N
      (quasilinearLinearization_zero_eq_jetOperator_floerJetCoeff he hJc hJ'c hG'c hw hwB hJC hJ'K
        hG'L (fun z ↦ hJd z _) (fun z ↦ hGd z _) (fun z ↦ (hX z _).1) (fun z ↦ (hX z _).2))
      hDw.self_comp_inverse hQa hF le_rfl
      (by
        rw [← hΛ]
        calc 2 * a ^ 2 * Λ * (eLpNorm (ω.floerOperator J Ks Kt w) p μ).toReal
            = a * Λ * (2 * a * (eLpNorm (ω.floerOperator J Ks Kt w) p μ).toReal) := by ring
          _ ≤ a * Λ * r := by gcongr
          _ < 1 := hr1) (r := r) (by rwa [← hΛ])
  refine ⟨ξ, hξ, hξ.trans hc, fun η hη ↦ ?_⟩
  rw [← ae_floer_add_iff]
  exact hξη η ⟨_, DFunLike.congr_fun hDw.inverse_comp_self η⟩ hη

/-- **Moving the base map of a weak solution, on any space of jets.** Let `e` give continuous
representatives of the values of the elements of a space `X` of `Lᵖ(μ)` jets. If `δ ∈ X` represents
the difference `w - w'` of two differentiable maps, then `w' + (ξ + δ)` is a weak solution of the
Floer equation when `w + ξ` is. -/
theorem ae_floer_add_of_ae_eq_jet_sub_of_fst_ae_eq
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) {w' : ℝ × ℝ → V}
    (hw : Differentiable ℝ w) (hw' : Differentiable ℝ w') {δ ξ : X}
    (hδ : (δ : Lp (V × V × V) p μ) =ᵐ[μ] jet fun z ↦ w z - w' z)
    (hξF : ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e ξ z) (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p μ) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + e ξ z) = 0) :
    ∀ᵐ z ∂μ,
      fderiv ℝ w' z (1, 0) + (((ξ + δ : X) : Lp (V × V × V) p μ) z).2.1 +
          J z (w' z + e (ξ + δ) z)
            (fderiv ℝ w' z (0, 1) + (((ξ + δ : X) : Lp (V × V × V) p μ) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w' z + e (ξ + δ) z) = 0 := by
  filter_upwards [hξF, hδ, he δ, Lp.coeFn_add (ξ : Lp (V × V × V) p μ) δ] with z hz hδz heδ hadd
  have h0 : w' z + e (ξ + δ) z = w z + e ξ z := by
    rw [map_add, add_apply, ← heδ, hδz, jet_apply]
    dsimp only
    abel
  rw [h0, Submodule.coe_add, hadd, Pi.add_apply, hδz, jet_apply]
  simp only [fderiv_fun_sub (hw z) (hw' z), sub_apply, Prod.snd_add, Prod.fst_add]
  have hadd' (a b c : V) : a + (b + (c - a)) = c + b := by abel
  rw [hadd', hadd', hz]

/-- **A Floer solution near an approximate solution with a prescribed kernel component, on any
space of jets.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add_of_quasilinearLinearization_eq`,
let `D` be the linearization of the Floer coefficients at `0`, let `Q` be a right inverse of `D`,
let `Λ = ‖e‖ (2 K + M B + N)`, and let `k` lie in the kernel of `D` with `‖k‖ ≤ κ`. If
`2 ‖Q‖ Λ (κ + ρ) ≤ 1` and `2 ‖Q‖ ‖F(w)‖ + ‖Q‖ Λ κ² ≤ ρ`, then some `ξ ∈ X` with `‖ξ - k‖ ≤ ρ` and
kernel component `ξ - Q (D ξ) = k` makes `w + ξ` a weak solution of the Floer equation. -/
theorem exists_norm_sub_le_ae_floer_add_and_sub_apply_eq_of_quasilinearLinearization_eq
    [CompleteSpace X] (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z)) {D : X →L[ℝ] Lp V p μ}
    (hD : quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) 0 = D)
    {Q : Lp V p μ →L[ℝ] X} (hQ : D.comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (ω.floerOperator J Ks Kt w) p μ) {k : X} (hk : D k = 0) {κ ρ : ℝ}
    (hkκ : ‖k‖ ≤ κ) (hκρ : 2 * ‖Q‖ * (‖e‖ * (2 * K + M * B + N)) * (κ + ρ) ≤ 1)
    (hρ : 2 * ‖Q‖ * (eLpNorm (ω.floerOperator J Ks Kt w) p μ).toReal +
      ‖Q‖ * (‖e‖ * (2 * K + M * B + N)) * κ ^ 2 ≤ ρ) :
    ∃ ξ : X, ‖ξ - k‖ ≤ ρ ∧
      (∀ᵐ z ∂μ,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p μ) z).2.1 +
            J z (w z + e ξ z) (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p μ) z).2.2) +
          ω.floerZerothOrder J Ks Kt z (w z + e ξ z) = 0) ∧
      ξ - Q (D ξ) = k := by
  subst hD
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerZerothOrder J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  obtain ⟨ξ, hξk, hξc, hξ⟩ := exists_norm_sub_le_add_quasilinearSection_eq_zero_and_sub_apply_eq he
    (.of_forall mem_univ) hJc.continuousOn hGc.continuousOn hJ'c.continuousOn hG'c.continuousOn hw
    (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1)) hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hQ
    (c := hF.toLp) hk hkκ hκρ (by rwa [Lp.norm_toLp])
  refine ⟨ξ, hξk, (ae_floer_add_iff ξ).2 ((add_floerSection_eq_zero_iff he hJc hGc hw hwB hJC hJL
    hGL hF.coeFn_toLp ξ).1 (by rwa [floerSection_def])), hξ⟩

end Jets

/-! ### The cylinder -/

section Cylinder

open CylinderSobolev (W1p continuousValue fst_ae_eq_continuousValue)

/-- **The Floer section is close to the linearized operator.** Let `2 < p < ∞`, let `w` be an almost
everywhere strongly measurable map of the cylinder with `∂t w` bounded by `B`, and let the data
`(J, K_s, K_t)` be `C¹`, `C²`, `C²`, with `J` bounded and the derivatives in the target point of `J`
and of the zeroth-order term bounded by `K` and `L` and `M`- and `N`-Lipschitz, uniformly in the
domain point. Then on the ball of radius `r` in `W^{1,p}(ℝ × S¹, V)` the Floer section around `w`
differs from `D_w` by a Lipschitz map with constant `‖e‖ (2 K + M B + N) r`. -/
theorem approximatesLinearOn_floerSection (hp : 2 < p) (hpt : p ≠ ∞)
    (hJ : ContDiff ℝ 1 (Function.uncurry J)) (hKs : ContDiff ℝ 2 (Function.uncurry Ks))
    (hKt : ContDiff ℝ 2 (Function.uncurry Kt)) (hw : AEStronglyMeasurable w stripMeasure)
    {B C : ℝ} {K L M N : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖fderiv ℝ (J z) y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (fderiv ℝ (J z)))
    (hG'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J Ks Kt z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder J Ks Kt z))) {r : ℝ} {c : ℝ≥0}
    (hc : ‖continuousValue (V := V) p‖ * (2 * K + M * B + N) * r ≤ c) :
    ApproximatesLinearOn (ω.floerSection (continuousValue p) J Ks Kt w)
      (ω.floerSobolevOperator p J Ks Kt w) (Metric.closedBall 0 r) c := by
  obtain ⟨hJd, hGd, ⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ := ω.floerData_of_contDiff_uncurry hJ hKs hKt
  rw [floerSection_def, ← quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c
    hw hwB hJC hJ'K hG'K (fun z ↦ hJd z _) (fun z ↦ hGd z _) (fun z ↦ (hX z _).1)
    fun z ↦ (hX z _).2]
  exact approximatesLinearOn_quasilinearSection (fst_ae_eq_continuousValue hp hpt)
    (.of_forall mem_univ) hJc.continuousOn hGc.continuousOn hJ'c.continuousOn hG'c.continuousOn hw
    (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1)) hwB hJC hJd hJ'K hJ'L hGd hG'K hG'L hc

/-- **Floer cylinders near an approximate solution.** Let `2 < p < ∞`, let `w` be a measurable map
of the cylinder with `∂t w` bounded by `B`, and let `J` be bounded and continuous, with
derivative `J'` in the target point bounded by `K` and `M`-Lipschitz, and let the zeroth-order term
`G = -X_{K_s} - J X_{K_t}` be continuous, with derivative `G'` in the target point bounded and
`N`-Lipschitz, uniformly in the domain point, the Hamiltonian vector fields being differentiable
along `w`. Let `Q` be a right inverse of `D_w : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)`, and let the
defect `F(w)` lie in `Lᵖ` with `2 ‖Q‖² Λ ‖F(w)‖ < 1`, `Λ = ‖e‖ (2 K + M B + N)`. Then some `ξ`
in the range of `Q`, of norm at most `2 ‖Q‖ ‖F(w)‖`, makes `w + ξ` a weak solution of the Floer
equation: with the continuous value of `ξ` and its weak derivatives `ξ_s`, `ξ_t`, almost
everywhere on the strip, `∂s w + ξ_s + J(w + ξ) (∂t w + ξ_t) + G(w + ξ) = 0`. -/
theorem exists_mem_range_norm_le_ae_floer_add (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQ : (ω.floerSobolevOperator p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure)
    (hsmall : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) *
      (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal < 1) :
    ∃ ξ ∈ range Q,
      ‖ξ‖ ≤ 2 * ‖Q‖ * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z (w z + continuousValue p ξ z)
              (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
          ω.floerZerothOrder J Ks Kt z (w z + continuousValue p ξ z) = 0 :=
  exists_mem_range_norm_le_ae_floer_add_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K hG'L
    (quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC hJ'K
      hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt) hQ hF hsmall

/-- **Floer cylinders near an approximate solution are determined by their kernel components.**
Under the hypotheses of `TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add`, let `Q` be
any bounded linear map `Lᵖ → W^{1,p}(ℝ × S¹, V)`, typically a right inverse of `D_w`, and let
`Λ = ‖e‖ (2 K + M B + N)`. If `w + ξ` and `w + η` are weak solutions of the Floer equation with
`‖ξ‖, ‖η‖ ≤ r`, then `(1 - ‖Q‖ Λ r) ‖ξ - η‖ ≤ ‖(ξ - Q (D_w ξ)) - (η - Q (D_w η))‖`. When `Q` is a
right inverse of `D_w`, `ξ - Q (D_w ξ)` is the component of `ξ` in the kernel of `D_w`, so for
`‖Q‖ Λ r < 1` a weak solution `w + ξ` with `‖ξ‖ ≤ r` is determined by it, Lipschitz in it. No
smallness of the defect `F(w)` is assumed. -/
theorem one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (Q : Lp V p stripMeasure →L[ℝ] W1p V p) {r : ℝ} {ξ η : W1p V p} (hξ : ‖ξ‖ ≤ r)
    (hη : ‖η‖ ≤ r)
    (hξF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValue p ξ z) = 0)
    (hηF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValue p η z)
            (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValue p η z) = 0) :
    (1 - ‖Q‖ * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * r) * ‖ξ - η‖ ≤
      ‖(ξ - Q (ω.floerSobolevOperator p J Ks Kt w ξ)) -
        (η - Q (ω.floerSobolevOperator p J Ks Kt w η))‖ :=
  one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K hG'L
    (quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC hJ'K
      hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt) Q hξ hη hξF hηF

/-- **Floer cylinders near one map are compared through a constraint.** Under the hypotheses of
`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add`, let `ℓ` be a bounded
linear map on `W^{1,p}(ℝ × S¹, V)` such that the pair `(D_w, ℓ)` has a bounded left inverse `S`, and
let `Λ = ‖e‖ (2 K + M B + N)`. If `w + ξ` and `w + η` are weak solutions of the Floer equation with
`‖ξ‖, ‖η‖ ≤ r`, then `(1 - ‖S‖ Λ r) ‖ξ - η‖ ≤ ‖S‖ ‖ℓ (ξ - η)‖`. So for `‖S‖ Λ r < 1` a weak solution
`w + ξ` with `‖ξ‖ ≤ r` is determined by the value `ℓ ξ`. -/
theorem one_sub_mul_norm_sub_le_mul_norm_of_ae_floer_add_of_comp_prod_eq_id
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {ℓ : W1p V p →L[ℝ] F} {S : Lp V p stripMeasure × F →L[ℝ] W1p V p}
    (hS : S.comp ((ω.floerSobolevOperator p J Ks Kt w).prod ℓ) = ContinuousLinearMap.id ℝ _)
    {r : ℝ} {ξ η : W1p V p} (hξ : ‖ξ‖ ≤ r) (hη : ‖η‖ ≤ r)
    (hξF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValue p ξ z) = 0)
    (hηF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValue p η z)
            (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValue p η z) = 0) :
    (1 - ‖S‖ * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * r) * ‖ξ - η‖ ≤
      ‖S‖ * ‖ℓ (ξ - η)‖ :=
  one_sub_mul_norm_sub_le_mul_norm_of_ae_floer_add_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K hG'L
    (quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC hJ'K
      hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt) hS hξ hη hξF hηF

/-- **Floer cylinders near an approximate solution, on the range of a right inverse.** Let
`2 < p < ∞`, let `w` be an almost everywhere strongly measurable map of the cylinder with `∂t w`
bounded by `B`, and let the data `(J, K_s, K_t)` be `C¹`, `C²`, `C²`, with `J` bounded and the
derivatives in the target point of `J` and of the zeroth-order term bounded by `K` and `L` and `M`-
and `N`-Lipschitz, uniformly in the domain point. Let `Q` be a right inverse of `D_w` on
`W^{1,p}(ℝ × S¹, V)` of norm at most `A`, and let `Λ = ‖e‖ (2 K + M B + N)`. If the defect `F(w)`
lies in `Lᵖ` with norm at most `c`, and `2 A² Λ c < 1` and `A Λ r < 1`, then some `ξ` in the range
of `Q` with `‖ξ‖ ≤ 2 A c` makes `w + ξ` a weak solution of the Floer equation, and it is the only
`η` in the range of `Q` with `‖η‖ ≤ r` that does. -/
theorem exists_mem_range_forall_ae_floer_add_iff_eq (hp : 2 < p) (hpt : p ≠ ∞)
    (hJ : ContDiff ℝ 1 (Function.uncurry J)) (hKs : ContDiff ℝ 2 (Function.uncurry Ks))
    (hKt : ContDiff ℝ 2 (Function.uncurry Kt)) (hw : AEStronglyMeasurable w stripMeasure)
    {A B C c r : ℝ} {K L M N : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖fderiv ℝ (J z) y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (fderiv ℝ (J z)))
    (hG'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J Ks Kt z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder J Ks Kt z)))
    {Q : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQ : (ω.floerSobolevOperator p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hQA : ‖Q‖ ≤ A) (hF : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure)
    (hFc : (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal ≤ c)
    (h₁ : 2 * A ^ 2 * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * c < 1)
    (h₃ : A * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * r < 1) :
    ∃ ξ ∈ range Q, ‖ξ‖ ≤ 2 * A * c ∧ ∀ η ∈ range Q, ‖η‖ ≤ r →
      ((∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z (w z + continuousValue p η z)
              (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p stripMeasure) z).2.2) +
          ω.floerZerothOrder J Ks Kt z (w z + continuousValue p η z) = 0) ↔ η = ξ) := by
  obtain ⟨hJd, hGd, ⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ := ω.floerData_of_contDiff_uncurry hJ hKs hKt
  exact exists_mem_range_forall_ae_floer_add_iff_eq_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJd hJ'K hJ'L hGd hG'K hG'L
    (quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC hJ'K
      hG'K (fun z ↦ hJd z _) (fun z ↦ hGd z _) (fun z ↦ (hX z _).1) (fun z ↦ (hX z _).2))
    hQ hQA hF hFc h₁ h₃

/-- The zeros of the Floer section plus the defect `F(w)` and a further term `c ∈ Lᵖ`, as the weak
solutions of the equation with this term. -/
private theorem toLp_add_floerSection_add_eq_zero_iff (hp : 2 < p) (hpt : p ≠ ∞)
    (hJ : ContDiff ℝ 1 (Function.uncurry J)) (hKs : ContDiff ℝ 2 (Function.uncurry Ks))
    (hKt : ContDiff ℝ 2 (Function.uncurry Kt)) (hw : AEStronglyMeasurable w stripMeasure)
    {B C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖fderiv ℝ (J z) y‖ ≤ K)
    (hG'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J Ks Kt z) y‖ ≤ L)
    (hF : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure) (ξ : W1p V p)
    (c : Lp V p stripMeasure) :
    hF.toLp _ + ω.floerSection (continuousValue p) J Ks Kt w ξ + c = 0 ↔ ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValue p ξ z) + c z = 0 := by
  obtain ⟨hJd, hGd, ⟨hJc, hGc, -, -⟩, -⟩ := ω.floerData_of_contDiff_uncurry hJ hKs hKt
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine Filter.eventually_congr ?_
  filter_upwards [Lp.coeFn_add (hF.toLp _ + ω.floerSection (continuousValue p) J Ks Kt w ξ) c,
    Lp.coeFn_add (hF.toLp _) (ω.floerSection (continuousValue p) J Ks Kt w ξ), hF.coeFn_toLp,
    floerSection_apply_ae (fst_ae_eq_continuousValue hp hpt) hJc hGc hw hwB hJC
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJd z) (hJ'K z))
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGd z) (hG'K z)) ξ] with z h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, h₄, floerOperator_eq_add_floerZerothOrder,
    Pi.zero_apply]
  refine iff_of_eq (congrArg (· = 0) ?_)
  abel

/-- **Solutions near an approximate solution, for an equation with a further term and under a linear
condition.** Let `2 < p < ∞`, let `w` be an almost everywhere strongly measurable map of the
cylinder with `∂t w` bounded by `B`, and let the data `(J, K_s, K_t)` be `C¹`, `C²`, `C²`, with `J`
bounded and the derivatives in the target point of `J` and of the zeroth-order term bounded by `K`
and `L` and `M`- and `N`-Lipschitz, uniformly in the domain point, and with the Floer operator
`F(w)` in `Lᵖ`. Let `Φ` be a map from `W^{1,p}(ℝ × S¹, V) × Λ` to `Lᵖ` with `Φ (0, σ₀) = 0`, for a
Banach space `Λ` of parameters, which on the ball of radius `r` around `(0, σ₀)` approximates the
linear map `(ξ, σ) ↦ ι σ` up to `c`. Let `ℓ` be a bounded linear map on `W^{1,p}(ℝ × S¹, V)` such
that `(ξ, σ) ↦ (D_w ξ + ι σ, ℓ ξ)` has a two-sided inverse of norm at most `A`, and let `4 A c ≤ 1`,
`‖e‖ (2 K + M B + N) r ≤ c` and `2 A ‖F(w)‖ ≤ r`.

Then some pair `(ξ, σ)` with `ℓ ξ = 0` and `‖(ξ, σ - σ₀)‖ ≤ 2 A ‖F(w)‖` solves
`F(w + ξ) + Φ(ξ, σ) = 0` weakly, and it is the only such pair in the ball of radius `r`. -/
theorem exists_forall_ae_floer_add_add_iff_eq_of_inverse_prod {F Λ : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] (hp : 2 < p)
    (hpt : p ≠ ∞) (hJ : ContDiff ℝ 1 (Function.uncurry J))
    (hKs : ContDiff ℝ 2 (Function.uncurry Ks)) (hKt : ContDiff ℝ 2 (Function.uncurry Kt))
    (hw : AEStronglyMeasurable w stripMeasure)
    {A B C r : ℝ} {K L M N c : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖fderiv ℝ (J z) y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (fderiv ℝ (J z)))
    (hG'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J Ks Kt z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder J Ks Kt z)))
    {Φ : W1p V p × Λ → Lp V p stripMeasure} {ι : Λ →L[ℝ] Lp V p stripMeasure} {σ₀ : Λ}
    (hΦ0 : Φ (0, σ₀) = 0)
    (hΦ : ApproximatesLinearOn Φ ((0 : W1p V p →L[ℝ] Lp V p stripMeasure).coprod ι)
      (Metric.closedBall (0, σ₀) r) c)
    {ℓ : W1p V p →L[ℝ] F} {S : Lp V p stripMeasure × F →L[ℝ] W1p V p × Λ}
    (hS : (((ω.floerSobolevOperator p J Ks Kt w).coprod ι).prod
      (ℓ.comp (ContinuousLinearMap.fst ℝ _ _))).comp S = ContinuousLinearMap.id ℝ _)
    (hS' : S.comp (((ω.floerSobolevOperator p J Ks Kt w).coprod ι).prod
      (ℓ.comp (ContinuousLinearMap.fst ℝ _ _))) = ContinuousLinearMap.id ℝ _)
    (hSA : ‖S‖ ≤ A) (hF : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure)
    (hAc : 4 * A * c ≤ 1) (hc : ‖continuousValue (V := V) p‖ * (2 * K + M * B + N) * r ≤ c)
    (hr : 2 * A * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal ≤ r) :
    ∃ y₀ : W1p V p × Λ, ℓ y₀.1 = 0 ∧
      ‖y₀ - (0, σ₀)‖ ≤ 2 * A * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal ∧
      ∀ y : W1p V p × Λ, ℓ y.1 = 0 → ‖y - (0, σ₀)‖ ≤ r →
        ((∀ᵐ z ∂stripMeasure,
          fderiv ℝ w z (1, 0) + ((y.1 : Lp (V × V × V) p stripMeasure) z).2.1 +
              J z (w z + continuousValue p y.1 z)
                (fderiv ℝ w z (0, 1) + ((y.1 : Lp (V × V × V) p stripMeasure) z).2.2) +
            ω.floerZerothOrder J Ks Kt z (w z + continuousValue p y.1 z) + Φ y z = 0) ↔
          y = y₀) := by
  have hS₁ := approximatesLinearOn_floerSection hp hpt hJ hKs hKt hw hwB hJC hJ'K hJ'L hG'K hG'L hc
  set f : W1p V p × Λ → Lp V p stripMeasure × F := fun y ↦
    (hF.toLp _ + ω.floerSection (continuousValue p) J Ks Kt w y.1 + Φ y, ℓ y.1)
  -- The equation with the condition is close to its linearization.
  have hf : ApproximatesLinearOn f (((ω.floerSobolevOperator p J Ks Kt w).coprod ι).prod
      (ℓ.comp (ContinuousLinearMap.fst ℝ _ _))) (Metric.closedBall (0, σ₀) r) (c + c) := by
    intro y hy y' hy'
    have hball {y : W1p V p × Λ} (hy : y ∈ Metric.closedBall ((0 : W1p V p), σ₀) r) :
        y.1 ∈ Metric.closedBall (0 : W1p V p) r :=
      (closedBall_prod_same (0 : W1p V p) σ₀ r ▸ hy).1
    have hid : f y - f y' - ((ω.floerSobolevOperator p J Ks Kt w).coprod ι).prod
        (ℓ.comp (ContinuousLinearMap.fst ℝ _ _)) (y - y') =
        ((ω.floerSection (continuousValue p) J Ks Kt w y.1 -
            ω.floerSection (continuousValue p) J Ks Kt w y'.1 -
              ω.floerSobolevOperator p J Ks Kt w (y.1 - y'.1)) +
          (Φ y - Φ y' - ((0 : W1p V p →L[ℝ] _).coprod ι) (y - y')), 0) := by
      refine Prod.ext ?_ (by simp [f])
      simp only [f, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply, Prod.fst_sub,
        Prod.snd_sub, zero_apply, zero_add]
      abel
    rw [hid, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), NNReal.coe_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hS₁ _ (hball hy) _ (hball hy')).trans ?_)
      (hΦ _ hy _ hy'))
    gcongr
    exact norm_fst_le (y - y')
  have hf0 : ‖f (0, σ₀)‖ = (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal := by
    simp [f, hΦ0]
  obtain ⟨y₀, hy₀, hy₀0, huniq⟩ := ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le
    (f' := ContinuousLinearEquiv.ofContinuousLinearMap _ S hS hS') hf (C := A) hSA
    (by push_cast; linarith) (hf0 ▸ hr)
  rw [hf0, mem_closedBall_iff_norm] at hy₀
  refine ⟨y₀, congrArg Prod.snd hy₀0, hy₀, fun y hy hyr ↦ ?_⟩
  rw [← toLp_add_floerSection_add_eq_zero_iff hp hpt hJ hKs hKt hw hwB hJC hJ'K hG'K hF]
  exact ⟨fun h ↦ huniq y (mem_closedBall_iff_norm.2 hyr) (Prod.ext h hy),
    fun h ↦ h ▸ congrArg Prod.fst hy₀0⟩

/-- **Moving the base map of a weak solution.** If `δ ∈ W^{1,p}(ℝ × S¹, V)`, `2 < p < ∞`, represents
the difference `w - w'` of two differentiable maps, then `w' + (ξ + δ)` is a weak solution of the
Floer equation when `w + ξ` is. -/
theorem ae_floer_add_of_ae_eq_jet_sub (hp : 2 < p) (hpt : p ≠ ∞)
    {w' : ℝ × ℝ → V} (hw : Differentiable ℝ w) (hw' : Differentiable ℝ w') {δ ξ : W1p V p}
    (hδ : (δ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet fun z ↦ w z - w' z)
    (hξF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValue p ξ z) = 0) :
    ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w' z (1, 0) + (((ξ + δ : W1p V p) : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w' z + continuousValue p (ξ + δ) z)
            (fderiv ℝ w' z (0, 1) +
              (((ξ + δ : W1p V p) : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w' z + continuousValue p (ξ + δ) z) = 0 :=
  ae_floer_add_of_ae_eq_jet_sub_of_fst_ae_eq (fst_ae_eq_continuousValue hp hpt) hw hw' hδ hξF

/-- **A Floer cylinder near an approximate solution with a prescribed kernel component.** Under
the hypotheses of `TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add`, let `Q` be a
right inverse of `D_w`, let `Λ = ‖e‖ (2 K + M B + N)`, and let `k` lie in the kernel of `D_w` with
`‖k‖ ≤ κ`. If `2 ‖Q‖ Λ (κ + ρ) ≤ 1` and `2 ‖Q‖ ‖F(w)‖ + ‖Q‖ Λ κ² ≤ ρ`, then some
`ξ ∈ W^{1,p}` with `‖ξ - k‖ ≤ ρ` and kernel component `ξ - Q (D_w ξ) = k` makes `w + ξ` a weak
solution of the Floer equation. -/
theorem exists_norm_sub_le_ae_floer_add_and_sub_apply_eq (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQ : (ω.floerSobolevOperator p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure) {k : W1p V p}
    (hk : ω.floerSobolevOperator p J Ks Kt w k = 0) {κ ρ : ℝ} (hkκ : ‖k‖ ≤ κ)
    (hκρ : 2 * ‖Q‖ * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * (κ + ρ) ≤ 1)
    (hρ : 2 * ‖Q‖ * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal +
      ‖Q‖ * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * κ ^ 2 ≤ ρ) :
    ∃ ξ : W1p V p, ‖ξ - k‖ ≤ ρ ∧
      (∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z (w z + continuousValue p ξ z)
              (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
          ω.floerZerothOrder J Ks Kt z (w z + continuousValue p ξ z) = 0) ∧
      ξ - Q (ω.floerSobolevOperator p J Ks Kt w ξ) = k :=
  exists_norm_sub_le_ae_floer_add_and_sub_apply_eq_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K hG'L
    (quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC hJ'K
      hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt) hQ hF hk hkκ hκρ hρ

end Cylinder

/-! ### The strip -/

section Strip

open StripSobolev (W1p continuousValueIccExtend fst_ae_eq_continuousValueIccExtend)

variable {F₀ F₁ : Submodule ℝ V}

/-- **Floer strips near an approximate solution.** Let `2 < p < ∞`, let `F₀` and `F₁` be subspaces
of `V`, let `w` be a measurable map of the strip `ℝ × [0, 1]` with `∂t w` bounded by `B`, and let
`J` be bounded and continuous, with derivative `J'` in the target point bounded by `K` and
`M`-Lipschitz, and let the zeroth-order term `G = -X_{K_s} - J X_{K_t}` be continuous, with
derivative `G'` in the target point bounded and `N`-Lipschitz, uniformly in the domain point, the
Hamiltonian vector fields being differentiable along `w`. Let `Q` be a right inverse of the
linearized Floer operator `D_w : W^{1,p}_F(ℝ × [0, 1], V) → Lᵖ(ℝ × [0, 1], V)` on sections with
boundary values in `F₀` and `F₁`, and let the defect `F(w)` lie in `Lᵖ` with
`2 ‖Q‖² Λ ‖F(w)‖ < 1`, `Λ = ‖e‖ (2 K + M B + N)` for the Sobolev embedding `e` of the strip. Then
some `ξ` in the range of `Q`, of norm at most `2 ‖Q‖ ‖F(w)‖`, makes `w + ξ` a weak solution of the
Floer equation: with the continuous value of `ξ` and its weak derivatives `ξ_s`, `ξ_t`, almost
everywhere on the strip, `∂s w + ξ_s + J(w + ξ) (∂t w + ξ_t) + G(w + ξ) = 0`. -/
theorem exists_mem_range_norm_le_ae_floer_add_continuousValueIccExtend (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p stripMeasure →L[ℝ] W1p F₀ F₁ p}
    (hQ : (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure)
    (hsmall : 2 * ‖Q‖ ^ 2 * (‖continuousValueIccExtend F₀ F₁ p‖ * (2 * K + M * B + N)) *
      (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal < 1) :
    ∃ ξ ∈ range Q,
      ‖ξ‖ ≤ 2 * ‖Q‖ * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z (w z + continuousValueIccExtend F₀ F₁ p ξ z)
              (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
          ω.floerZerothOrder J Ks Kt z (w z + continuousValueIccExtend F₀ F₁ p ξ z) = 0 :=
  exists_mem_range_norm_le_ae_floer_add_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValueIccExtend hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K
    hG'L (quasilinearLinearization_zero_eq_floerStripSobolevOperator hp hpt hJc hJ'c hG'c hw hwB
      hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt) hQ hF hsmall

/-- **Floer strips near an approximate solution are determined by their kernel components.** Under
the hypotheses of
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add_continuousValueIccExtend`, let `Q`
be any bounded linear map `Lᵖ → W^{1,p}_F(ℝ × [0, 1], V)`, typically a right inverse of the
linearized Floer operator `D_w` of the strip, and let `Λ = ‖e‖ (2 K + M B + N)`. If `w + ξ` and
`w + η` are weak solutions of the Floer equation with `‖ξ‖, ‖η‖ ≤ r`, then
`(1 - ‖Q‖ Λ r) ‖ξ - η‖ ≤ ‖(ξ - Q (D_w ξ)) - (η - Q (D_w η))‖`. When `Q` is a right inverse of
`D_w`, `ξ - Q (D_w ξ)` is the component of `ξ` in the kernel of `D_w`, so for `‖Q‖ Λ r < 1` a weak
solution `w + ξ` with `‖ξ‖ ≤ r` is determined by it, Lipschitz in it. No smallness of the defect
`F(w)` is assumed. -/
theorem one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add_continuousValueIccExtend
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (Q : Lp V p stripMeasure →L[ℝ] W1p F₀ F₁ p) {r : ℝ} {ξ η : W1p F₀ F₁ p} (hξ : ‖ξ‖ ≤ r)
    (hη : ‖η‖ ≤ r)
    (hξF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValueIccExtend F₀ F₁ p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValueIccExtend F₀ F₁ p ξ z) = 0)
    (hηF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValueIccExtend F₀ F₁ p η z)
            (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValueIccExtend F₀ F₁ p η z) = 0) :
    (1 - ‖Q‖ * (‖continuousValueIccExtend F₀ F₁ p‖ * (2 * K + M * B + N)) * r) * ‖ξ - η‖ ≤
      ‖(ξ - Q (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w ξ)) -
        (η - Q (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w η))‖ :=
  one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValueIccExtend hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K
    hG'L (quasilinearLinearization_zero_eq_floerStripSobolevOperator hp hpt hJc hJ'c hG'c hw hwB
      hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt) Q hξ hη hξF hηF

/-- **Floer strips near one map are compared through a constraint.** Under the hypotheses of
`TauCeti.SymplecticForm.`
`one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add_continuousValueIccExtend`, let `ℓ` be a
bounded linear map on `W^{1,p}_F(ℝ × [0, 1], V)` such that the pair `(D_w, ℓ)` has a bounded left
inverse `S`, and let `Λ = ‖e‖ (2 K + M B + N)`. If `w + ξ` and `w + η` are weak solutions of the
Floer equation with `‖ξ‖, ‖η‖ ≤ r`, then `(1 - ‖S‖ Λ r) ‖ξ - η‖ ≤ ‖S‖ ‖ℓ (ξ - η)‖`. So for
`‖S‖ Λ r < 1` a weak solution `w + ξ` with `‖ξ‖ ≤ r` is determined by the value `ℓ ξ`. -/
theorem one_sub_mul_norm_sub_le_mul_norm_of_ae_floer_add_continuousValueIccExtend_of_comp_prod_eq_id
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {ℓ : W1p F₀ F₁ p →L[ℝ] F} {S : Lp V p stripMeasure × F →L[ℝ] W1p F₀ F₁ p}
    (hS : S.comp ((ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w).prod ℓ) =
      ContinuousLinearMap.id ℝ _)
    {r : ℝ} {ξ η : W1p F₀ F₁ p} (hξ : ‖ξ‖ ≤ r) (hη : ‖η‖ ≤ r)
    (hξF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValueIccExtend F₀ F₁ p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValueIccExtend F₀ F₁ p ξ z) = 0)
    (hηF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValueIccExtend F₀ F₁ p η z)
            (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValueIccExtend F₀ F₁ p η z) = 0) :
    (1 - ‖S‖ * (‖continuousValueIccExtend F₀ F₁ p‖ * (2 * K + M * B + N)) * r) * ‖ξ - η‖ ≤
      ‖S‖ * ‖ℓ (ξ - η)‖ :=
  one_sub_mul_norm_sub_le_mul_norm_of_ae_floer_add_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValueIccExtend hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K
    hG'L (quasilinearLinearization_zero_eq_floerStripSobolevOperator hp hpt hJc hJ'c hG'c hw hwB
      hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt) hS hξ hη hξF hηF

/-- **Floer strips near an approximate solution, on the range of a right inverse.** Let
`2 < p < ∞`, let `F₀` and `F₁` be subspaces of `V`, let `w` be an almost everywhere strongly
measurable map of the strip with `∂t w` bounded by `B`, and let the data `(J, K_s, K_t)` be `C¹`,
`C²`, `C²`, with `J` bounded and the derivatives in the target point of `J` and of the zeroth-order
term bounded by `K` and `L` and `M`- and `N`-Lipschitz, uniformly in the domain point. Let `Q` be a
right inverse of `D_w` on `W^{1,p}_F(ℝ × [0, 1], V)` of norm at most `A`, and let
`Λ = ‖e‖ (2 K + M B + N)` for the Sobolev embedding `e` of the strip. If the defect `F(w)` lies in
`Lᵖ` with norm at most `c`, and `2 A² Λ c < 1` and `A Λ r < 1`, then some `ξ` in the range of `Q`
with `‖ξ‖ ≤ 2 A c` makes `w + ξ` a weak solution of the Floer equation, and it is the only `η` in
the range of `Q` with `‖η‖ ≤ r` that does. -/
theorem exists_mem_range_forall_ae_floer_add_continuousValueIccExtend_iff_eq (hp : 2 < p)
    (hpt : p ≠ ∞) (hJ : ContDiff ℝ 1 (Function.uncurry J))
    (hKs : ContDiff ℝ 2 (Function.uncurry Ks)) (hKt : ContDiff ℝ 2 (Function.uncurry Kt))
    (hw : AEStronglyMeasurable w stripMeasure) {A B C c r : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖fderiv ℝ (J z) y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (fderiv ℝ (J z)))
    (hG'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J Ks Kt z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder J Ks Kt z)))
    {Q : Lp V p stripMeasure →L[ℝ] W1p F₀ F₁ p}
    (hQ : (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hQA : ‖Q‖ ≤ A) (hF : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure)
    (hFc : (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal ≤ c)
    (h₁ : 2 * A ^ 2 * (‖continuousValueIccExtend F₀ F₁ p‖ * (2 * K + M * B + N)) * c < 1)
    (h₃ : A * (‖continuousValueIccExtend F₀ F₁ p‖ * (2 * K + M * B + N)) * r < 1) :
    ∃ ξ ∈ range Q, ‖ξ‖ ≤ 2 * A * c ∧ ∀ η ∈ range Q, ‖η‖ ≤ r →
      ((∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z (w z + continuousValueIccExtend F₀ F₁ p η z)
              (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p stripMeasure) z).2.2) +
          ω.floerZerothOrder J Ks Kt z (w z + continuousValueIccExtend F₀ F₁ p η z) = 0) ↔
        η = ξ) := by
  obtain ⟨hJd, hGd, ⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ := ω.floerData_of_contDiff_uncurry hJ hKs hKt
  exact exists_mem_range_forall_ae_floer_add_iff_eq_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValueIccExtend hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJd hJ'K hJ'L hGd
    hG'K hG'L (quasilinearLinearization_zero_eq_floerStripSobolevOperator hp hpt hJc hJ'c hG'c hw
      hwB hJC hJ'K hG'K (fun z ↦ hJd z _) (fun z ↦ hGd z _) (fun z ↦ (hX z _).1)
      (fun z ↦ (hX z _).2)) hQ hQA hF hFc h₁ h₃

/-- **Moving the base map of a weak solution on the strip.** If `δ ∈ W^{1,p}_F(ℝ × [0, 1], V)`,
`2 < p < ∞`, represents the difference `w - w'` of two differentiable maps, then `w' + (ξ + δ)` is a
weak solution of the Floer equation when `w + ξ` is. -/
theorem ae_floer_add_continuousValueIccExtend_of_ae_eq_jet_sub (hp : 2 < p) (hpt : p ≠ ∞)
    {w' : ℝ × ℝ → V} (hw : Differentiable ℝ w) (hw' : Differentiable ℝ w') {δ ξ : W1p F₀ F₁ p}
    (hδ : (δ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet fun z ↦ w z - w' z)
    (hξF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValueIccExtend F₀ F₁ p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValueIccExtend F₀ F₁ p ξ z) = 0) :
    ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w' z (1, 0) + (((ξ + δ : W1p F₀ F₁ p) : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w' z + continuousValueIccExtend F₀ F₁ p (ξ + δ) z)
            (fderiv ℝ w' z (0, 1) +
              (((ξ + δ : W1p F₀ F₁ p) : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w' z + continuousValueIccExtend F₀ F₁ p (ξ + δ) z) = 0 :=
  ae_floer_add_of_ae_eq_jet_sub_of_fst_ae_eq (fst_ae_eq_continuousValueIccExtend hp hpt) hw hw'
    hδ hξF

/-- **A Floer strip near an approximate solution with a prescribed kernel component.** Under the
hypotheses of
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add_continuousValueIccExtend`, let `Q`
be a right inverse of the linearized Floer operator `D_w` of the strip, let
`Λ = ‖e‖ (2 K + M B + N)`, and let `k` lie in the kernel of `D_w` with `‖k‖ ≤ κ`. If
`2 ‖Q‖ Λ (κ + ρ) ≤ 1` and `2 ‖Q‖ ‖F(w)‖ + ‖Q‖ Λ κ² ≤ ρ`, then some `ξ ∈ W^{1,p}_F` with
`‖ξ - k‖ ≤ ρ` and kernel component `ξ - Q (D_w ξ) = k` makes `w + ξ` a weak solution of the Floer
equation. -/
theorem exists_norm_sub_le_ae_floer_add_continuousValueIccExtend_and_sub_apply_eq (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p stripMeasure →L[ℝ] W1p F₀ F₁ p}
    (hQ : (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure) {k : W1p F₀ F₁ p}
    (hk : ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w k = 0) {κ ρ : ℝ} (hkκ : ‖k‖ ≤ κ)
    (hκρ : 2 * ‖Q‖ * (‖continuousValueIccExtend F₀ F₁ p‖ * (2 * K + M * B + N)) * (κ + ρ) ≤ 1)
    (hρ : 2 * ‖Q‖ * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal +
      ‖Q‖ * (‖continuousValueIccExtend F₀ F₁ p‖ * (2 * K + M * B + N)) * κ ^ 2 ≤ ρ) :
    ∃ ξ : W1p F₀ F₁ p, ‖ξ - k‖ ≤ ρ ∧
      (∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z (w z + continuousValueIccExtend F₀ F₁ p ξ z)
              (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
          ω.floerZerothOrder J Ks Kt z (w z + continuousValueIccExtend F₀ F₁ p ξ z) = 0) ∧
      ξ - Q (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w ξ) = k :=
  exists_norm_sub_le_ae_floer_add_and_sub_apply_eq_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValueIccExtend hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K
    hG'L (quasilinearLinearization_zero_eq_floerStripSobolevOperator hp hpt hJc hJ'c hG'c hw hwB
      hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt) hQ hF hk hkκ hκρ hρ

end Strip

end TauCeti.SymplecticForm
