/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.GlobalParametric
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Group.Lipschitz
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The Floer section over finitely many Hamiltonian variations

Let `(V, ω)` be a finite-dimensional symplectic vector space, `(J, K_s, K_t)` Floer data and `w`
a reference map of the cylinder. The Floer cylinders near `w` are the zeros of the Floer section
`TauCeti.SymplecticForm.floerSection` around `w`, defined on `W^{1,p}(ℝ × S¹, V)` for
`2 < p < ∞`. Transversality perturbs the data: for finitely many Hamiltonian variations
`δK₁, …, δK_N` and weights `c ∈ ℝᴺ`, the perturbed data are `(J, K_s + ∑ cᵢ δKᵢ, K_t)`. This file
studies the perturbed Floer sections as one map of the increment and the weights together, and
proves that for weights outside a nowhere dense set every zero near `w` is regular, and that for
weights in a residual set every zero is regular on any set where the universal operator is onto
and the linearized operator Fredholm of index below the regularity of the Floer sections.

**The perturbed Floer section.** For classes `dᵢ` in `Lᵖ`, the **perturbed Floer section**
(`TauCeti.SymplecticForm.perturbedFloerSection`) sends `(x, c)` to

`S_c(x) + ∑ cᵢ dᵢ`,

where `S_c` is the Floer section of the perturbed data around `w`. When `w` is a Floer cylinder of
the unperturbed data and `dᵢ` is the class of the Hamiltonian variation
`F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer operator `F` at `w`, as in
`TauCeti.SymplecticForm.hamiltonianVariations`, then `∑ cᵢ dᵢ` is the Floer operator of the
perturbed data at `w`. So the zeros of the parametric section at `c` are the weak Floer cylinders
`w + ξ` of the perturbed data (`TauCeti.SymplecticForm.perturbedFloerSection_eq_zero_iff`).

* **Affine in the weights.** The zeroth-order term `G = -X_{K_s} - J X_{K_t}` of the Floer
  operator is affine in `K_s`, since the Hamiltonian vector field is linear in the Hamiltonian
  (`TauCeti.SymplecticForm.floerZerothOrder_add_sum_mul` in
  `TauCeti.Geometry.Symplectic.Floer.Linearization.Basic`). The quasilinear section is affine in
  its zeroth-order term (`TauCeti.quasilinearSection_add_sum_smul_sub`). Hence
  `S_c = S_0 + ∑ cᵢ (Sᵢ - S_0)`, where `Sᵢ` is the Floer section of `(J, K_s + δKᵢ, K_t)`
  (`TauCeti.SymplecticForm.perturbedFloerSection_eq_add_sum`).
* **Regularity.** The parametric section is a `Cⁿ` map of `(x, c)` as soon as `S_0` and every
  `Sᵢ` are `Cⁿ` (`TauCeti.SymplecticForm.contDiff_perturbedFloerSection_of_contDiff`). Each of them
  is `C¹` (`TauCeti.SymplecticForm.contDiff_floerSection`), so the parametric section is always
  `C¹` (`TauCeti.SymplecticForm.contDiff_perturbedFloerSection`). When, along `w`, `J` is
  uniformly `C^(n+1)` in the value and the derivatives `J'` and `G'` entering the linearization are
  uniformly `Cⁿ`, the Floer sections are `C^(n+1)`
  (`TauCeti.SymplecticForm.contDiff_floerSection_of_uniformContDiffOn`).
* **The derivative at the reference map.** At `(0, 0)` its derivative is
  `(h, k) ↦ D_w h + ∑ kᵢ dᵢ`, the linearized Floer operator `D_w` along `w` together with the
  variation classes, as a strict derivative
  (`TauCeti.SymplecticForm.hasStrictFDerivAt_perturbedFloerSection_zero`). This is the universal
  linearized operator of the family. It is onto exactly when the range of `D_w` and
  the span of the `dᵢ` together exhaust `Lᵖ`. When `D_w` has closed range of finite codimension,
  finitely many Hamiltonian variations achieve this, by
  `exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top` in the
  namespace `TauCeti.SymplecticForm`.
* **The derivative at other points.** Wherever the parametric section is differentiable, its
  derivative at `(x, c)` in the increment is that of the Floer section of the perturbed data
  (`TauCeti.SymplecticForm.fderiv_perturbedFloerSection_comp_inl`), and in the weights it is
  `k ↦ ∑ kᵢ (Sᵢ(x) - S(x) + dᵢ)` (`TauCeti.SymplecticForm.fderiv_perturbedFloerSection_comp_inr`).
  So the universal operator at `(x, c)` is onto exactly when these directions span `Lᵖ` together
  with the range of the first
  (`TauCeti.SymplecticForm.surjective_fderiv_perturbedFloerSection_iff`). At `x = 0` the
  directions are the `dᵢ`, since every Floer section vanishes at the reference map. When `dᵢ`
  represents `-X_{δKᵢ}(w)`, the direction at `x = (ξ, ξ_s, ξ_t)` represents `-X_{δKᵢ}(w + ξ)`, the
  change of the Floer operator at `w + ξ`
  (`TauCeti.SymplecticForm.floerSection_sub_floerSection_add_ae_eq`).
* **Local parametric transversality.**
  If moreover `D_w` is Fredholm, and `S_0` and every `Sᵢ` are `Cⁿ` with `n > max (index D_w, 0)`,
  there are a neighbourhood `U` of `(0, 0)` and a nowhere dense set `N` of weights such that, for
  every `c ∉ N`, every zero `x` of the parametric section at `c` with `(x, c) ∈ U` is regular: the
  derivative at `x` of the Floer section of the perturbed data is onto
  (`exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection_of_contDiff`, in the
  namespace `TauCeti.SymplecticForm`). This is the local Sard–Smale theorem
  `TauCeti.exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl` applied to the
  parametric section, whose threshold asks a `Cⁿ` map with `n` greater than the index. Since the
  Floer sections are always `C¹`, no regularity hypothesis is needed for index at most `0`
  (`TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection`):
  this covers the rigid problems, such as continuation cylinders. The index-one problems of the
  Floer differential ask for `C²` Floer sections, and the index-two problems behind `d² = 0` for
  `C³` ones, as supplied by `TauCeti.SymplecticForm.contDiff_floerSection_of_uniformContDiffOn`.
* **Residual regular weights.** The local statement describes the zeros near `(0, 0)` only. On a
  complete and second countable space of increments, such as `W^{1,p}` of the cylinder for
  `p < ∞` (`MeasureTheory.Lp.SecondCountableTopology`), the zeros in any set `U` form a Lindelöf
  set, so countably many of the local exceptional sets cover them. Hence if at every zero
  `(x, c) ∈ U` the universal operator is onto and the derivative of the perturbed Floer section is
  Fredholm, of index below the regularity of the Floer sections, then for weights `c` in a residual,
  hence dense, subset of `ℝᴺ` every zero `(x, c) ∈ U` is regular
  (`mem_residual_setOf_forall_surjective_fderiv_floerSection_of_contDiff`, in the namespace
  `TauCeti.SymplecticForm`, and
  `TauCeti.SymplecticForm.mem_residual_setOf_forall_surjective_fderiv_floerSection` for index at
  most `0`). This is the parametric transversality theorem
  `TauCeti.mem_residual_setOf_isRegularParameterOn` applied to the parametric section, whose
  derivative in the increment at `(x, c)` is that of the perturbed Floer section
  (`TauCeti.SymplecticForm.fderiv_perturbedFloerSection_comp_inl`). Since finitely many
  variations make the universal operator onto only near the reference map, `U` is where the
  selection takes place.

The Fredholm property of `D_w` on `W^{1,p}` is a hypothesis, as in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.ZeroSet`.

## Main definitions

* `TauCeti.SymplecticForm.perturbedFloerSection`: the Floer section of the data
  `(J, K_s + ∑ cᵢ δKᵢ, K_t)` around `w`, plus `∑ cᵢ dᵢ`, as a map of `(x, c)`.

## Main results

* `TauCeti.SymplecticForm.perturbedFloerSection_eq_add_sum`: the parametric section is affine in
  the weights.
* `TauCeti.SymplecticForm.perturbedFloerSection_eq_zero_iff`: its zeros are the weak Floer
  cylinders of the perturbed data.
* `TauCeti.SymplecticForm.contDiff_perturbedFloerSection_of_contDiff`: it is `Cⁿ` when the Floer
  sections of the data and of the varied data are.
* `TauCeti.SymplecticForm.contDiff_perturbedFloerSection`: it is `C¹`.
* `TauCeti.SymplecticForm.hasStrictFDerivAt_perturbedFloerSection_zero`: its strict derivative at
  `(0, 0)` is the universal operator `(h, k) ↦ D_w h + ∑ kᵢ dᵢ`.
* `exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection_of_contDiff`, in the
  namespace `TauCeti.SymplecticForm`: local parametric transversality for Floer sections of class
  `Cⁿ`, `n > max (index D_w, 0)`.
* `TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection`:
  local parametric transversality for index at most `0`.
* `TauCeti.SymplecticForm.fderiv_perturbedFloerSection_comp_inl`: the derivative of the
  parametric section in the increment is that of the perturbed Floer section.
* `TauCeti.SymplecticForm.fderiv_perturbedFloerSection_comp_inr`: its derivative in the weights
  is `k ↦ ∑ kᵢ (Sᵢ(x) - S(x) + dᵢ)`.
* `TauCeti.SymplecticForm.floerSection_sub_floerSection_add_ae_eq`: when `dᵢ` represents
  `-X_{δKᵢ}(w)`, the direction `Sᵢ(x) - S(x) + dᵢ` represents `-X_{δKᵢ}(w + ξ)`.
* `TauCeti.SymplecticForm.surjective_fderiv_perturbedFloerSection_iff`: the universal operator at
  `(x, c)` is onto exactly when the range of the derivative of the perturbed Floer section and the
  directions `Sᵢ(x) - S(x) + dᵢ` span `Lᵖ`.
* `mem_residual_setOf_forall_surjective_fderiv_floerSection_of_contDiff`, in the namespace
  `TauCeti.SymplecticForm`: the weights at which every zero in a set `U` is regular form a residual
  set, for Floer sections of class `Cⁿ` and index below `n` at the zeros in `U`.
* `TauCeti.SymplecticForm.mem_residual_setOf_forall_surjective_fderiv_floerSection`: the same for
  index at most `0`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Appendix A.5 (the Sard–Smale theorem).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}

/-- **The perturbed Floer section.** For Floer data `(J, K_s, K_t)`, variations `δKᵢ` of `K_s`,
a reference map `w` and classes `dᵢ ∈ Lᵖ`, the map sending an increment `x` and weights `c` to
`S_c(x) + ∑ cᵢ dᵢ`, where `S_c` is the Floer section around `w` of the data
`(J, K_s + ∑ cᵢ δKᵢ, K_t)`. When `w` is a Floer cylinder of `(J, K_s, K_t)` and `dᵢ` is the class
of `F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)`, the term `∑ cᵢ dᵢ` is the Floer operator of the
perturbed data at `w`, and the zeros at `c` are the weak Floer cylinders of the perturbed data near
`w`. -/
def perturbedFloerSection (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (δK : ι → ℝ × ℝ → V → ℝ)
    (w : ℝ × ℝ → V) (d : ι → Lp V p μ) (xc : X × (ι → ℝ)) : Lp V p μ :=
  ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, xc.2 i * δK i z y) Kt w xc.1 + ∑ i, xc.2 i • d i

variable {ω : SymplecticForm V} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {δK : ι → ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {d : ι → Lp V p μ}

/-- The parametric Floer section at `(x, c)` is the Floer section of the perturbed data at `x`
plus `∑ cᵢ dᵢ`. -/
theorem perturbedFloerSection_apply (x : X) (c : ι → ℝ) :
    ω.perturbedFloerSection e J Ks Kt δK w d (x, c) =
      ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w x + ∑ i, c i • d i :=
  (rfl)

/-- The parametric Floer section vanishes at the reference map with zero weights. -/
@[simp]
theorem perturbedFloerSection_zero : ω.perturbedFloerSection e J Ks Kt δK w d 0 = 0 := by
  simp [perturbedFloerSection]

/-- **The parametric Floer section is affine in the weights.** Under the hypotheses of
`TauCeti.SymplecticForm.floerSection_apply_ae` for the data `(J, K_s, K_t)` and for every
`(J, K_s + δKᵢ, K_t)`, and with `K_s(z)` and `δKᵢ(z)` differentiable, the parametric section at
`(x, c)` is `S(x) + ∑ cᵢ (Sᵢ(x) - S(x) + dᵢ)`, where `S` and `Sᵢ` are the Floer sections of
`(J, K_s, K_t)` and of `(J, K_s + δKᵢ, K_t)` around `w`. -/
theorem perturbedFloerSection_eq_add_sum
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (hGsL : ∀ i z,
      LipschitzWith (Ls i) (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) (x : X)
    (c : ι → ℝ) :
    ω.perturbedFloerSection e J Ks Kt δK w d (x, c) =
      ω.floerSection e J Ks Kt w x + ∑ i, c i •
        (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
          ω.floerSection e J Ks Kt w x + d i) := by
  have hG : ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt =
      fun z y ↦ ω.floerZerothOrder J Ks Kt z y + ∑ i, c i •
        (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z y -
          ω.floerZerothOrder J Ks Kt z y) :=
    funext₂ fun z y ↦ ω.floerZerothOrder_add_sum_mul J Kt c (hKs z y) fun i ↦ hδK i z y
  have hb : AEStronglyMeasurable (fun z ↦ fderiv ℝ w z (0, 1)) μ := by
    borelize V
    exact (measurable_fderiv_apply_const ℝ w (0, 1)).aestronglyMeasurable
  rw [perturbedFloerSection_apply, floerSection_def, hG,
    quasilinearSection_add_sum_smul_sub he (.of_forall Set.mem_univ) hJc.continuousOn
      hGc.continuousOn (fun i ↦ (hGsc i).continuousOn) hw hb hwB hJC hJL hGL hGsL c x]
  simp only [floerSection_def, smul_add, Finset.sum_add_distrib, add_assoc]

/-- **The zeros of the parametric Floer section are the perturbed Floer cylinders.** Under the
hypotheses of `TauCeti.SymplecticForm.perturbedFloerSection_eq_add_sum`, let `w` solve the Floer
equation of `(J, K_s, K_t)` almost everywhere, and let each `dᵢ` represent the Hamiltonian
variation `F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer operator at `w`. Then the
parametric section vanishes at `(x, c)` exactly when `u = w + ξ`, with `ξ` the value of
`x = (ξ, ξ_s, ξ_t)`, solves the Floer equation of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)`
almost everywhere, with the weak derivatives `∂s w + ξ_s` and `∂t w + ξ_t` in place of `∂s u` and
`∂t u`. -/
theorem perturbedFloerSection_eq_zero_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (hGsL : ∀ i z,
      LipschitzWith (Ls i) (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hw₀ : ∀ᵐ z ∂μ, ω.floerOperator J Ks Kt w z = 0)
    (hd : ∀ i, d i =ᵐ[μ] fun z ↦
      ω.floerOperator J (fun z y ↦ Ks z y + δK i z y) Kt w z - ω.floerOperator J Ks Kt w z)
    (x : X) (c : ι → ℝ) :
    ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0 ↔ ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (fun y ↦ Ks z y + ∑ i, c i * δK i z y) (w z + e x z) +
        J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e x z)) = 0 := by
  set G := ω.floerZerothOrder J Ks Kt
  set Gs := fun i ↦ ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt
  have hG : ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt =
      fun z y ↦ G z y + ∑ i, c i • (Gs i z y - G z y) :=
    funext₂ fun z y ↦ ω.floerZerothOrder_add_sum_mul J Kt c (hKs z y) fun i ↦ hδK i z y
  -- The perturbed zeroth-order term is continuous and Lipschitz in `y`.
  have hGcc : Continuous (uncurry (ω.floerZerothOrder J
      (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt)) := by
    rw [hG]
    exact hGc.add (continuous_finsetSum _ fun i _ ↦ continuous_const.smul ((hGsc i).sub hGc))
  have hGcL (z : ℝ × ℝ) : LipschitzWith (L + ∑ i, ‖c i‖₊ * (Ls i + L))
      (ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt z) := by
    rw [hG]
    exact (hGL z).add (LipschitzWith.fun_sum fun i _ ↦
      (lipschitzWith_smul (c i)).comp ((hGsL i z).sub (hGL z)))
  -- `∑ cᵢ dᵢ` is the Floer operator of the perturbed data at `w`.
  have hdc : (∑ i, c i • d i : Lp V p μ) =ᵐ[μ]
      ω.floerOperator J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w := by
    filter_upwards [hw₀, ae_all_iff.2 hd, Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ c i • d i,
      ae_all_iff.2 fun i ↦ Lp.coeFn_smul (c i) (d i)] with z h₀ hdz hsum hsmul
    rw [hsum]
    simp only [hsmul, Pi.smul_apply, hdz, floerOperator_eq_add_floerZerothOrder, hG,
      add_sub_add_left_eq_sub]
    rw [floerOperator_eq_add_floerZerothOrder] at h₀
    rw [← add_assoc, h₀, zero_add]
  rw [perturbedFloerSection_apply, add_comm]
  exact add_floerSection_eq_zero_iff he hJc hGcc hw hwB hJC hJL hGcL hdc x

/-- The affine formula `TauCeti.SymplecticForm.perturbedFloerSection_eq_add_sum` as an identity of
maps, with the Lipschitz bounds read off from bounded derivatives. -/
private theorem perturbedFloerSection_eq_fun
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i)
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) :
    ω.perturbedFloerSection e J Ks Kt δK w d = fun xc ↦
      ω.floerSection e J Ks Kt w xc.1 + ∑ i, xc.2 i •
        (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w xc.1 -
          ω.floerSection e J Ks Kt w xc.1 + d i) :=
  funext fun xc ↦ perturbedFloerSection_eq_add_sum he hJc hGc hGsc hw hwB hJC
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z))
    (fun i z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGs i z) (hGs'K i z)) hKs hδK xc.1 xc.2

/-- **The parametric Floer section is as regular as the Floer sections.** Let `K_s(z)` and
`δKᵢ(z)` be differentiable, and let the data `(J, K_s, K_t)` and every `(J, K_s + δKᵢ, K_t)` satisfy
the hypotheses of `TauCeti.SymplecticForm.perturbedFloerSection_eq_add_sum`, with Lipschitz bounds
coming from bounded derivatives `J'`, `G'` and `Gᵢ'` of `J` and of the zeroth-order terms. If the
Floer sections around `w` of `(J, K_s, K_t)` and of every `(J, K_s + δKᵢ, K_t)` are `Cⁿ`, then the
parametric Floer section is a `Cⁿ` map of the increment and the weights together. -/
theorem contDiff_perturbedFloerSection_of_contDiff {n : WithTop ℕ∞}
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i)
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hS : ContDiff ℝ n (ω.floerSection e J Ks Kt w))
    (hSs : ∀ i, ContDiff ℝ n (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w)) :
    ContDiff ℝ n (ω.perturbedFloerSection e J Ks Kt δK w d) := by
  rw [perturbedFloerSection_eq_fun he hJc hGc hGsc hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK]
  fun_prop

/-- **The parametric Floer section is `C¹`.** Under the hypotheses of
`TauCeti.SymplecticForm.contDiff_floerSection` for the data `(J, K_s, K_t)`, with zeroth-order
derivative `G'`, and for every `(J, K_s + δKᵢ, K_t)`, with zeroth-order derivative `Gᵢ'`, and with
`K_s(z)` and `δKᵢ(z)` differentiable, the parametric Floer section is a `C¹` map of the increment
and the weights together. -/
theorem contDiff_perturbedFloerSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGs'c : ∀ i, Continuous (uncurry (Gs' i)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) :
    ContDiff ℝ 1 (ω.perturbedFloerSection e J Ks Kt δK w d) :=
  contDiff_perturbedFloerSection_of_contDiff he hJc hGc hGsc hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K
    hKs hδK (contDiff_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u)
    fun i ↦ contDiff_floerSection he hJc (hGsc i) hJ'c (hGs'c i) hw hwB hJC hJ hJ'K hJ'u (hGs i)
      (hGs'K i) (hGs'u i)

/-- **The derivative in the increment.** Wherever the parametric Floer section is differentiable at
`(x, c)`, its derivative in the increment `x` is the derivative at `x` of the Floer section around
`w` of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)`: at fixed weights the two sections differ by
the constant `∑ cᵢ dᵢ`. -/
theorem fderiv_perturbedFloerSection_comp_inl {x : X} {c : ι → ℝ}
    (h : DifferentiableAt ℝ (ω.perturbedFloerSection e J Ks Kt δK w d) (x, c)) :
    (fderiv ℝ (ω.perturbedFloerSection e J Ks Kt δK w d) (x, c)).comp
        (ContinuousLinearMap.inl ℝ X (ι → ℝ)) =
      fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x := by
  rw [← fderiv_slice_left h]
  simp only [perturbedFloerSection_apply, fderiv_add_const]

/-- **The derivative in the weights.** Under the hypotheses of
`TauCeti.SymplecticForm.perturbedFloerSection_eq_add_sum`, wherever the parametric Floer section
is differentiable at `(x, c)`, its derivative in the weights is `k ↦ ∑ kᵢ (Sᵢ(x) - S(x) + dᵢ)`,
where `S` and `Sᵢ` are the Floer sections around `w` of `(J, K_s, K_t)` and of
`(J, K_s + δKᵢ, K_t)`: the section is affine in the weights. The direction `Sᵢ(x) - S(x) + dᵢ`
does not depend on `c`. -/
theorem fderiv_perturbedFloerSection_comp_inr
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (hGsL : ∀ i z,
      LipschitzWith (Ls i) (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) {x : X}
    {c : ι → ℝ} (h : DifferentiableAt ℝ (ω.perturbedFloerSection e J Ks Kt δK w d) (x, c)) :
    (fderiv ℝ (ω.perturbedFloerSection e J Ks Kt δK w d) (x, c)).comp
        (ContinuousLinearMap.inr ℝ X (ι → ℝ)) =
      (Fintype.linearCombination ℝ fun i ↦
        ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
          ω.floerSection e J Ks Kt w x + d i).toContinuousLinearMap := by
  rw [← fderiv_slice_right h]
  have hslice : (fun c' ↦ ω.perturbedFloerSection e J Ks Kt δK w d (x, c')) = fun c' ↦
      ω.floerSection e J Ks Kt w x + (Fintype.linearCombination ℝ fun i ↦
        ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
          ω.floerSection e J Ks Kt w x + d i).toContinuousLinearMap c' := by
    funext c'
    rw [perturbedFloerSection_eq_add_sum he hJc hGc hGsc hw hwB hJC hJL hGL hGsL hKs hδK]
    simp [Fintype.linearCombination_apply]
  rw [hslice, fderiv_const_add, ContinuousLinearMap.fderiv]

/-- **When the universal operator is onto.** Under the hypotheses of
`TauCeti.SymplecticForm.perturbedFloerSection_eq_add_sum`, wherever the parametric Floer section
is differentiable at `(x, c)`, its derivative there, the universal linearized operator
`(h, k) ↦ D_x h + ∑ kᵢ (Sᵢ(x) - S(x) + dᵢ)`, is onto exactly when the range of the derivative
`D_x` at `x` of the Floer section of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` and the
directions `Sᵢ(x) - S(x) + dᵢ` together span `Lᵖ`. -/
theorem surjective_fderiv_perturbedFloerSection_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (hGsL : ∀ i z,
      LipschitzWith (Ls i) (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) {x : X}
    {c : ι → ℝ} (h : DifferentiableAt ℝ (ω.perturbedFloerSection e J Ks Kt δK w d) (x, c)) :
    Surjective (fderiv ℝ (ω.perturbedFloerSection e J Ks Kt δK w d) (x, c)) ↔
      LinearMap.range (fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w)
          x : X →ₗ[ℝ] Lp V p μ) ⊔
        Submodule.span ℝ (Set.range fun i ↦
          ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
            ω.floerSection e J Ks Kt w x + d i) = ⊤ := by
  -- `D (h, k) = D (h, 0) + D (0, k)`, so its range is spanned by its two restrictions.
  rw [← ContinuousLinearMap.coprod_comp_inl_inr
      (fderiv ℝ (ω.perturbedFloerSection e J Ks Kt δK w d) (x, c)),
    ContinuousLinearMap.surjective_coprod_iff, fderiv_perturbedFloerSection_comp_inl h,
    fderiv_perturbedFloerSection_comp_inr he hJc hGc hGsc hw hwB hJC hJL hGL hGsL hKs hδK h,
    LinearMap.coe_toContinuousLinearMap, Fintype.range_linearCombination]

/-- **The direction of a variation away from the reference map.** Under the hypotheses of
`TauCeti.SymplecticForm.floerSection_apply_ae` for the data `(J, K_s, K_t)` and
`(J, K_s + δK, K_t)`, with `K_s(z)` and `δK(z)` differentiable, let `d` represent `-X_{δK}(w)`.
Then at every increment `x = (ξ, ξ_s, ξ_t)` the direction `S_δ(x) - S(x) + d` of the variation,
with `S` and `S_δ` the Floer sections of the two data around `w`, represents `-X_{δK}(w + ξ)`: the
change of the Floer operator at `w + ξ` when `K_s` is replaced by `K_s + δK`. -/
theorem floerSection_sub_floerSection_add_ae_eq
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) {δK : ℝ × ℝ → V → ℝ}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGδc : Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L Lδ : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (hGδL : ∀ z, LipschitzWith Lδ (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ z, Differentiable ℝ (δK z)) {d : Lp V p μ}
    (hd : d =ᵐ[μ] fun z ↦ -ω.hamiltonianVectorField (δK z) (w z)) (x : X) :
    ⇑(ω.floerSection e J (fun z y ↦ Ks z y + δK z y) Kt w x - ω.floerSection e J Ks Kt w x + d)
      =ᵐ[μ] fun z ↦ -ω.hamiltonianVectorField (δK z) (w z + e x z) := by
  filter_upwards [Lp.coeFn_add (ω.floerSection e J (fun z y ↦ Ks z y + δK z y) Kt w x -
      ω.floerSection e J Ks Kt w x) d,
    Lp.coeFn_sub (ω.floerSection e J (fun z y ↦ Ks z y + δK z y) Kt w x)
      (ω.floerSection e J Ks Kt w x),
    floerSection_apply_ae he hJc hGδc hw hwB hJC hJL hGδL x,
    floerSection_apply_ae he hJc hGc hw hwB hJC hJL hGL x, hd] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.add_apply, h₂, Pi.sub_apply, h₃, h₄, h₅,
    ω.floerZerothOrder_add_apply J Kt (hKs z _) (hδK z _),
    ω.floerZerothOrder_add_apply J Kt (hKs z _) (hδK z _)]
  abel

/-! ### Residual sets of regular weights -/

/-- **Residual regular weights for Floer cylinders of every index.** Let `X` be complete and second
countable, as `W^{1,p}` of the cylinder is for `p < ∞`, and let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.contDiff_perturbedFloerSection_of_contDiff`, with the Floer sections
around `w` of `(J, K_s, K_t)` and of every `(J, K_s + δKᵢ, K_t)` of class `Cⁿ`. Let `U` be a set
of increments and weights such that at every zero `(x, c) ∈ U` of the parametric Floer section
the universal operator, its derivative at `(x, c)`, is onto, and the derivative at `x` of the Floer
section of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is Fredholm of index less than `n`. Then
for all weights `c` in a residual subset of `ℝᴺ` every zero `(x, c) ∈ U` is regular: that
derivative is onto.

Nothing is asked of `U` beyond these conditions at its zeros: second countability makes the zeros
in `U` a Lindelöf set, so countably many of the local nowhere dense exceptional sets of
`exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection_of_contDiff`, in the
namespace `TauCeti.SymplecticForm`, cover all non-regular weights. Since `ℝᴺ` is complete, the
regular weights are dense. -/
theorem mem_residual_setOf_forall_surjective_fderiv_floerSection_of_contDiff
    [CompleteSpace X] [SecondCountableTopology X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i)
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) {n : ℕ}
    (hS : ContDiff ℝ n (ω.floerSection e J Ks Kt w))
    (hSs : ∀ i, ContDiff ℝ n (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w))
    {U : Set (X × (ι → ℝ))}
    (htotal : ∀ x c, (x, c) ∈ U → ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0 →
      Surjective (fderiv ℝ (ω.perturbedFloerSection e J Ks Kt δK w d) (x, c)))
    (hFred : ∀ x c, (x, c) ∈ U → ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0 →
      (fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x).IsFredholm)
    (hind : ∀ x c, (x, c) ∈ U → ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0 →
      (fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w)
        x).index.toNat < n) :
    {c : ι → ℝ | ∀ x, (x, c) ∈ U → ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0 →
      Surjective (fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w)
        x)} ∈ residual (ι → ℝ) := by
  set f := ω.perturbedFloerSection e J Ks Kt δK w d
  have hf : ContDiff ℝ n f := contDiff_perturbedFloerSection_of_contDiff he hJc hGc hGsc hw hwB
    hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK hS hSs
  -- At a zero in `U` the order `n` is positive, so `f` is differentiable there, and its derivative
  -- in the increment is that of the Floer section of the perturbed data.
  have hinl : ∀ z ∈ U, f z = 0 → (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X (ι → ℝ)) =
      fderiv ℝ (ω.floerSection e J (fun z' y ↦ Ks z' y + ∑ i, z.2 i * δK i z' y) Kt w) z.1 :=
    fun z hz h0 ↦ fderiv_perturbedFloerSection_comp_inl (hf.differentiable
      (by exact_mod_cast (Nat.zero_lt_of_lt (hind z.1 z.2 hz h0)).ne') z)
  refine Filter.mem_of_superset (mem_residual_setOf_isRegularParameterOn (U := U) (c := 0)
    (n := n) (fun _ _ _ ↦ hf.contDiffAt) (fun z hz h0 ↦ ?_) (fun z hz h0 ↦ htotal z.1 z.2 hz h0)
    fun z hz h0 ↦ ?_) fun c hc x hxc h0 ↦ ?_
  · rw [hinl z hz h0]
    exact hFred z.1 z.2 hz h0
  · rw [hinl z hz h0]
    exact_mod_cast hind z.1 z.2 hz h0
  · rw [← hinl (x, c) hxc h0]
    exact isRegularParameterOn_iff.1 hc x hxc h0

/-- **Residual regular weights for Floer cylinders of index at most `0`.** Let `X` be complete and
second countable, as `W^{1,p}` of the cylinder is for `p < ∞`, and let the data satisfy the
hypotheses of `TauCeti.SymplecticForm.contDiff_perturbedFloerSection`. Let `U` be a set of
increments and weights such that at every zero `(x, c) ∈ U` of the parametric Floer section the
universal operator is onto, and the derivative at `x` of the Floer section of the perturbed data
`(J, K_s + ∑ cᵢ δKᵢ, K_t)` is Fredholm of index at most `0`. Then for all weights `c` in a residual
subset of `ℝᴺ` every zero `(x, c) ∈ U` is regular: that derivative is onto.

The Floer sections are `C¹`, so Smale's threshold `1 > max (index, 0)` holds with no further
regularity hypothesis: this covers the rigid problems, such as continuation cylinders. -/
theorem mem_residual_setOf_forall_surjective_fderiv_floerSection
    [CompleteSpace X] [SecondCountableTopology X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGs'c : ∀ i, Continuous (uncurry (Gs' i)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    {U : Set (X × (ι → ℝ))}
    (htotal : ∀ x c, (x, c) ∈ U → ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0 →
      Surjective (fderiv ℝ (ω.perturbedFloerSection e J Ks Kt δK w d) (x, c)))
    (hFred : ∀ x c, (x, c) ∈ U → ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0 →
      (fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x).IsFredholm)
    (hind : ∀ x c, (x, c) ∈ U → ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0 →
      (fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w)
        x).index ≤ 0) :
    {c : ι → ℝ | ∀ x, (x, c) ∈ U → ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0 →
      Surjective (fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w)
        x)} ∈ residual (ι → ℝ) :=
  mem_residual_setOf_forall_surjective_fderiv_floerSection_of_contDiff he hJc hGc hGsc hw hwB hJC
    hJ hJ'K hG hG'K hGs hGs'K hKs hδK (n := 1)
    (contDiff_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u)
    (fun i ↦ contDiff_floerSection he hJc (hGsc i) hJ'c (hGs'c i) hw hwB hJC hJ hJ'K hJ'u (hGs i)
      (hGs'K i) (hGs'u i)) htotal hFred fun x c hxc h0 ↦ by
    rw [Int.toNat_eq_zero.2 (hind x c hxc h0)]
    exact Nat.one_pos

/-! ### The universal operator and local parametric transversality on the cylinder -/

section Cylinder

open CylinderSobolev (W1p continuousValue fst_ae_eq_continuousValue)
open StripSobolev (stripMeasure)

variable {d : ι → Lp V p stripMeasure}

/-- **The derivative of the parametric Floer section at the reference map is the universal
operator.** Let `2 < p < ∞`. Under the hypotheses of
`TauCeti.SymplecticForm.contDiff_perturbedFloerSection` on `W^{1,p}` of the cylinder, and with the
Hamiltonian vector fields of `K_s` and `K_t` differentiable along `w`, the parametric Floer section
is strictly differentiable at `(0, 0)`, with derivative `(h, k) ↦ D_w h + ∑ kᵢ dᵢ`, where `D_w` is
the Sobolev realization of the linearized Floer operator along `w`. -/
theorem hasStrictFDerivAt_perturbedFloerSection_zero (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGs'c : ∀ i, Continuous (uncurry (Gs' i)))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    HasStrictFDerivAt (ω.perturbedFloerSection (continuousValue p) J Ks Kt δK w d)
      ((ω.floerSobolevOperator p J Ks Kt w).coprod
        (Fintype.linearCombination ℝ d).toContinuousLinearMap) 0 := by
  have he := fst_ae_eq_continuousValue (V := V) hp hpt
  -- The section is `C¹`, so its derivative at `0` is strict.
  refine (contDiff_perturbedFloerSection he hJc hGc hGsc hJ'c hG'c hGs'c hw hwB hJC hJ hJ'K hJ'u
    hG hG'K hG'u hGs hGs'K hGs'u hKs hδK).contDiffAt.hasStrictFDerivAt ?_ one_ne_zero
  have h0 : (0 : W1p V p × (ι → ℝ)).1 = 0 := rfl
  have hS : HasFDerivAt (fun xc : W1p V p × (ι → ℝ) ↦
      ω.floerSection (continuousValue p) J Ks Kt w xc.1)
      ((ω.floerSobolevOperator p J Ks Kt w).comp (ContinuousLinearMap.fst ℝ _ _)) 0 := by
    refine HasFDerivAt.comp (0 : W1p V p × (ι → ℝ)) ?_ hasFDerivAt_fst
    rw [h0]
    exact (hasStrictFDerivAt_floerSection_zero hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K
      hJ'u hG hG'K hG'u hXs hXt).hasFDerivAt
  -- The coefficient `Sᵢ - S + dᵢ` of the weight `cᵢ` is `C¹` and takes the value `dᵢ` at `0`.
  have hS₀ := contDiff_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u
  have hTd (i : ι) : ContDiff ℝ 1 fun x ↦
      ω.floerSection (continuousValue p) J (fun z y ↦ Ks z y + δK i z y) Kt w x -
        ω.floerSection (continuousValue p) J Ks Kt w x + d i := by
    have := contDiff_floerSection he hJc (hGsc i) hJ'c (hGs'c i) hw hwB hJC hJ hJ'K hJ'u (hGs i)
      (hGs'K i) (hGs'u i)
    fun_prop
  have hT (i : ι) := (((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (W1p V p) (ι → ℝ))).hasFDerivAt (x := 0)).smul
      (((hTd i).differentiable one_ne_zero ((0 : W1p V p × (ι → ℝ)).1)).hasFDerivAt.comp
        (0 : W1p V p × (ι → ℝ)) hasFDerivAt_fst)
  rw [perturbedFloerSection_eq_fun he hJc hGc hGsc hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK]
  convert hS.add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hT i) using 1
  · funext xc
    simp
  · refine ContinuousLinearMap.ext fun ⟨h, k⟩ ↦ ?_
    simp [Fintype.linearCombination_apply]

/-- **Local parametric transversality for Floer cylinders of every index.** Let `2 < p < ∞`, and
let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_perturbedFloerSection_zero`. Suppose that the linearized
Floer operator `D_w` on `W^{1,p}` of the cylinder is Fredholm, that its range together with the
classes `dᵢ` spans `Lᵖ`, and that the Floer sections around `w` of the data `(J, K_s, K_t)` and of
every `(J, K_s + δKᵢ, K_t)` are `Cⁿ` with `n > max (index D_w, 0)`. Then there are a neighbourhood
`U` of `(0, 0)` and a nowhere dense set `N` of weights such that for every `c ∉ N`, every zero `x`
of the parametric Floer section at `c` with `(x, c) ∈ U` is regular: the derivative at `x` of the
Floer section around `w` of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is onto.

The Floer sections are `C^(m+1)` when, along `w`, `J` is uniformly `C^(m+1)` in the value and the
derivatives of the coefficients entering the linearization are uniformly `C^m`
(`TauCeti.SymplecticForm.contDiff_floerSection_of_uniformContDiffOn`). -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection_of_contDiff
    (hp : 2 < p) (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGs'c : ∀ i, Continuous (uncurry (Gs' i)))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFred : (ω.floerSobolevOperator p J Ks Kt w).IsFredholm)
    (hd : (ω.floerSobolevOperator p J Ks Kt w).range ⊔ Submodule.span ℝ (Set.range d) = ⊤)
    {n : ℕ} (hS : ContDiff ℝ n (ω.floerSection (continuousValue p) J Ks Kt w))
    (hSs : ∀ i,
      ContDiff ℝ n (ω.floerSection (continuousValue p) J (fun z y ↦ Ks z y + δK i z y) Kt w))
    (hind : (ω.floerSobolevOperator p J Ks Kt w).index.toNat < n) :
    ∃ U ∈ 𝓝 (0 : W1p V p × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧
      ∀ x c, (x, c) ∈ U →
        ω.perturbedFloerSection (continuousValue p) J Ks Kt δK w d (x, c) = 0 → c ∉ N →
          Surjective (fderiv ℝ (ω.floerSection (continuousValue p) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) := by
  set f := ω.perturbedFloerSection (continuousValue p) J Ks Kt δK w d
  set D := ω.floerSobolevOperator p J Ks Kt w
  set T : (ι → ℝ) →L[ℝ] Lp V p stripMeasure := (Fintype.linearCombination ℝ d).toContinuousLinearMap
  have he := fst_ae_eq_continuousValue (V := V) hp hpt
  have hf : ContDiff ℝ n f := contDiff_perturbedFloerSection_of_contDiff he hJc hGc hGsc hw hwB
    hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK hS hSs
  have hf0 : fderiv ℝ f 0 = D.coprod T :=
    (hasStrictFDerivAt_perturbedFloerSection_zero hp hpt hJc hGc hGsc hJ'c hG'c hGs'c hw hwB hJC hJ
      hJ'K hJ'u hG hG'K hG'u hGs hGs'K hGs'u hKs hδK hXs hXt).hasFDerivAt.fderiv
  have hinl : (D.coprod T).comp (ContinuousLinearMap.inl ℝ (W1p V p) (ι → ℝ)) = D := by
    ext h : 1
    simp
  -- The universal operator `(h, k) ↦ D_w h + ∑ kᵢ dᵢ` is onto.
  have hsurj : Surjective (D.coprod T) := by
    refine (LinearMap.range_eq_top (f := (D.coprod T).toLinearMap)).1 ?_
    rwa [ContinuousLinearMap.coe_coprod, LinearMap.range_coprod,
      LinearMap.coe_toContinuousLinearMap, Fintype.range_linearCombination]
  -- Smale's threshold: the section is `Cⁿ` with `n > max (index D_w, 0)`.
  have hn : (((((fderiv ℝ f ((⟨0, perturbedFloerSection_zero⟩ : {z | f z = 0}) :
      W1p V p × (ι → ℝ))).comp (ContinuousLinearMap.inl ℝ (W1p V p) (ι → ℝ))).index.toNat + 1 :
        ℕ) : WithTop ℕ∞) ≤ n) := by
    simp only [hf0, hinl]
    exact_mod_cast hind
  obtain ⟨Q, hQ, N, hN, hQN⟩ := exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl
    (⟨0, perturbedFloerSection_zero⟩ : {z | f z = 0}) hf.contDiffAt
    (by simpa [hf0, hinl] using hFred) (by simpa [hf0] using hsurj) hn
  obtain ⟨U, hU, hUQ⟩ := (mem_nhds_subtype _ _ _).1 hQ
  refine ⟨U, hU, N, hN, fun x c hxc hzero hcN ↦ ?_⟩
  by_contra hns
  refine hcN (hQN ⟨(x, c), hzero⟩ (hUQ hxc) fun hs ↦ hns ?_)
  -- The derivative of `f` in the increment at `(x, c)` is that of the perturbed Floer section.
  rwa [← fderiv_perturbedFloerSection_comp_inl
    (hf.differentiable (by exact_mod_cast (Nat.zero_lt_of_lt hind).ne') (x, c))]

/-- **Local parametric transversality for Floer cylinders of index at most `0`.** Let `2 < p < ∞`,
and let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_perturbedFloerSection_zero`. Suppose that the linearized
Floer operator `D_w` on `W^{1,p}` of the cylinder is Fredholm of index at most `0`, and that its
range together with the classes `dᵢ` spans `Lᵖ`. Then there are a neighbourhood `U` of `(0, 0)` and
a nowhere dense set `N` of weights such that for every `c ∉ N`, every zero `x` of the parametric
Floer section at `c` with `(x, c) ∈ U` is regular: the derivative at `x` of the Floer section around
`w` of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is onto.

The Floer sections are `C¹`, so Smale's threshold `1 > max (index D_w, 0)` holds with no further
regularity hypothesis. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection (hp : 2 < p)
    (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGs'c : ∀ i, Continuous (uncurry (Gs' i)))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFred : (ω.floerSobolevOperator p J Ks Kt w).IsFredholm)
    (hind : (ω.floerSobolevOperator p J Ks Kt w).index ≤ 0)
    (hd : (ω.floerSobolevOperator p J Ks Kt w).range ⊔ Submodule.span ℝ (Set.range d) = ⊤) :
    ∃ U ∈ 𝓝 (0 : W1p V p × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧
      ∀ x c, (x, c) ∈ U →
        ω.perturbedFloerSection (continuousValue p) J Ks Kt δK w d (x, c) = 0 → c ∉ N →
          Surjective (fderiv ℝ (ω.floerSection (continuousValue p) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) := by
  have he := fst_ae_eq_continuousValue (V := V) hp hpt
  refine exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection_of_contDiff hp hpt
    hJc hGc hGsc hJ'c hG'c hGs'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hGs hGs'K hGs'u hKs hδK hXs
    hXt hFred hd (n := 1)
    (contDiff_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u)
    (fun i ↦ contDiff_floerSection he hJc (hGsc i) hJ'c (hGs'c i) hw hwB hJC hJ hJ'K hJ'u (hGs i)
      (hGs'K i) (hGs'u i)) ?_
  rw [Int.toNat_eq_zero.2 hind]
  exact Nat.one_pos

end Cylinder

end TauCeti.SymplecticForm
