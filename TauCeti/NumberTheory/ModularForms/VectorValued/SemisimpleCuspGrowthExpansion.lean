/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
import TauCeti.LinearAlgebra.Eigenspace.Split.Complex
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.InjOn
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Semisimple vector-valued Laurent expansions at a cusp

For a vector-valued function satisfying the cusp translation law, the chosen product
coordinates give scalar components (eigenbasis components when the index type is finite).
Multiplying the `j`-th component by `exp (-2π i r_j τ / w)`, where
`r_j` is its normalized logarithmic shift and `w` is the cusp width, gives a periodic gauge.
If the component is holomorphic sufficiently high in the upper half-plane and the gauge
has exponential growth there, its descended cusp function is meromorphic at zero and its
Laurent expansion converges to the gauge sufficiently high. Undoing the exponential factor
gives the shifted expansion of the component.

The stored shifts can be complex. A monodromy-invariant definite function with norm-square
scaling implies that these shifts are real. The diagonal of an invariant positive-definite
Hermitian form supplies such a function.

The expansion convention follows Knopp–Mason, §2.2, Lemma 2.1, Theorem 2.2, and Lemma 2.3. Their
general formulas include Jordan-polynomial terms, which semisimplicity removes here. The
exponential-growth hypothesis used here to obtain finite lower support is an additional assumption.

## References

* Marvin Knopp and Geoffrey Mason, *Logarithmic vector-valued modular forms*,
  [arXiv:0910.3976v1](https://arxiv.org/abs/0910.3976v1), §2.2, Lemma 2.1 (p. 4),
  Theorem 2.2 and Lemma 2.3 (p. 5), and equations (12)–(13) (p. 6).

## Main declarations

* `TauCeti.SemisimpleCuspData`: diagonal monodromy in product coordinates with normalized shifts.
* `TauCeti.SemisimpleCuspData.ofBasis`: constructs finite cusp data from an eigenvector basis.
* `TauCeti.SemisimpleCuspData.exists_of_isSemisimple`: prescribed positive width and monodromy
  admit cusp data for a finite-dimensional semisimple complex automorphism.
* `TauCeti.SemisimpleCuspData.monodromy_eigenbasis_symm_single`: coordinate eigenvectors.
* `TauCeti.SemisimpleCuspData.shift_eq_iff`: the normalized shift is determined by its eigenvalue.
* `TauCeti.SemisimpleCuspData.periodic_exponentGauge_component`: the actual monodromy cancellation.
* `TauCeti.SemisimpleCuspData.meromorphicAt_cuspFunction_exponentGauge_component`:
  meromorphy at zero from the translation law, eventual component holomorphy, and exponential
  growth of the gauge.
* `TauCeti.SemisimpleCuspData.coeff`: the native Laurent coefficients of the gauge.
* `TauCeti.SemisimpleCuspData.coeff_unique_of_eventually_hasSum_component`: a lower-supported
  shifted series representing the component eventually has these coefficients.
* `TauCeti.SemisimpleCuspData.eventually_hasSum_coeff`: Laurent convergence under the same
  translation, holomorphy, and growth hypotheses.
* `TauCeti.SemisimpleCuspData.eventually_hasSum_component_of_isBigO_exp_strip_component`:
  the shifted expansion under the translation law, eventual component holomorphy,
  and exponential growth of the component on one standard period strip.
* `TauCeti.SemisimpleCuspData.exists_coeff_eq_zero_of_lt`: a common finite lower support bound for
  all components when `ι` is finite, including repeated eigenvalues and the zero-dimensional case.
-/

public noncomputable section

open Asymptotics Filter Function Set UpperHalfPlane
open scoped Manifold Topology

namespace TauCeti

/-- Translation data at a cusp of positive width with diagonal monodromy in product coordinates
`V ≃ₗ[ℂ] (ι → ℂ)`. When `ι` is finite, these are eigenbasis coordinates and the monodromy
is semisimple. For infinite `ι`, the coordinate space is a product, not an algebraic basis. -/
structure SemisimpleCuspData (ι V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The positive translation width of the cusp. -/
  width : ℝ
  width_pos : 0 < width
  /-- The translation monodromy, a linear automorphism of the representation space `V`. -/
  monodromy : V ≃ₗ[ℂ] V
  /-- Product coordinates in which the monodromy acts diagonally; eigenbasis coordinates
  when the index type is finite. -/
  eigenbasis : V ≃ₗ[ℂ] (ι → ℂ)
  /-- The normalized complex logarithmic shift of each eigenvalue. -/
  shift : ι → ℂ
  shift_re_nonneg : ∀ j, 0 ≤ (shift j).re
  shift_re_lt_one : ∀ j, (shift j).re < 1
  eigenbasis_monodromy : ∀ v j,
    eigenbasis (monodromy v) j = Complex.exp (2 * Real.pi * Complex.I * shift j) * eigenbasis v j

namespace SemisimpleCuspData

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V] (D : SemisimpleCuspData ι V)

/-- Construct cusp data from a finite eigenvector basis and normalized shifts. -/
def ofBasis [Finite ι] (w : ℝ) (hw : 0 < w) (M : V ≃ₗ[ℂ] V)
    (b : Module.Basis ι ℂ V) (r : ι → ℂ)
    (hr : ∀ j, (r j).re ∈ Ico 0 1)
    (hb : ∀ j, M (b j) = Complex.exp (2 * Real.pi * Complex.I * r j) • b j) :
    SemisimpleCuspData ι V where
  width := w
  width_pos := hw
  monodromy := M
  eigenbasis := b.equivFun
  shift := r
  shift_re_nonneg j := (hr j).1
  shift_re_lt_one j := (hr j).2
  eigenbasis_monodromy v j := by
    classical
    let := Fintype.ofFinite ι
    rw [← b.sum_equivFun v]
    simp only [map_sum, map_smul, hb, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp [Module.Basis.equivFun_self, mul_comm]

/-- The basis constructor preserves the prescribed cusp width. -/
@[simp] theorem ofBasis_width [Finite ι] (w : ℝ) (hw : 0 < w) (M : V ≃ₗ[ℂ] V)
    (b : Module.Basis ι ℂ V) (r : ι → ℂ) (hr : ∀ j, (r j).re ∈ Ico 0 1)
    (hb : ∀ j, M (b j) = Complex.exp (2 * Real.pi * Complex.I * r j) • b j) :
    (ofBasis w hw M b r hr hb).width = w := by rfl

/-- The basis constructor preserves the prescribed monodromy. -/
@[simp] theorem ofBasis_monodromy [Finite ι] (w : ℝ) (hw : 0 < w) (M : V ≃ₗ[ℂ] V)
    (b : Module.Basis ι ℂ V) (r : ι → ℂ) (hr : ∀ j, (r j).re ∈ Ico 0 1)
    (hb : ∀ j, M (b j) = Complex.exp (2 * Real.pi * Complex.I * r j) • b j) :
    (ofBasis w hw M b r hr hb).monodromy = M := by rfl

/-- The basis constructor uses the supplied coordinates. -/
@[simp] theorem ofBasis_eigenbasis [Finite ι] (w : ℝ) (hw : 0 < w) (M : V ≃ₗ[ℂ] V)
    (b : Module.Basis ι ℂ V) (r : ι → ℂ) (hr : ∀ j, (r j).re ∈ Ico 0 1)
    (hb : ∀ j, M (b j) = Complex.exp (2 * Real.pi * Complex.I * r j) • b j) :
    (ofBasis w hw M b r hr hb).eigenbasis = b.equivFun := by rfl

/-- The basis constructor preserves the supplied normalized shifts. -/
@[simp] theorem ofBasis_shift [Finite ι] (w : ℝ) (hw : 0 < w) (M : V ≃ₗ[ℂ] V)
    (b : Module.Basis ι ℂ V) (r : ι → ℂ) (hr : ∀ j, (r j).re ∈ Ico 0 1)
    (hb : ∀ j, M (b j) = Complex.exp (2 * Real.pi * Complex.I * r j) • b j) :
    (ofBasis w hw M b r hr hb).shift = r := by rfl

/-- Every finite-dimensional semisimple complex automorphism admits cusp data at a prescribed
positive width. This packages the normalized eigenbasis supplied by
`Module.End.exists_basis_apply_eq_exp_smul_iff`. -/
theorem exists_of_isSemisimple [FiniteDimensional ℂ V] (w : ℝ) (hw : 0 < w)
    (M : V ≃ₗ[ℂ] V) (hM : Module.End.IsSemisimple M.toLinearMap) :
    ∃ D : SemisimpleCuspData (Fin (Module.finrank ℂ V)) V,
      D.width = w ∧ D.monodromy = M := by
  obtain ⟨b, r, hr, hb⟩ := Module.End.exists_basis_apply_eq_exp_smul_iff.mpr
    ⟨(Module.End.isUnit_iff _).2 M.bijective, hM⟩
  exact ⟨ofBasis w hw M b r hr hb, rfl, rfl⟩

/-- A normalized candidate equals the stored shift exactly when it gives the same eigenvalue. -/
theorem shift_eq_iff (j : ι) {s : ℂ} (h₀ : 0 ≤ s.re) (h₁ : s.re < 1) :
    D.shift j = s ↔ Complex.exp (2 * Real.pi * Complex.I * D.shift j) =
      Complex.exp (2 * Real.pi * Complex.I * s) :=
  ⟨congrArg (fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * z)),
    fun h ↦ (Complex.existsUnique_re_mem_Ico_exp_two_pi_I_mul_eq (Complex.exp_ne_zero _)).unique
      ⟨⟨D.shift_re_nonneg j, D.shift_re_lt_one j⟩, h⟩ ⟨⟨h₀, h₁⟩, rfl⟩⟩

/-- The monodromy eigenvalue is one exactly when its normalized shift is zero. -/
@[simp] theorem exp_shift_eq_one_iff (j : ι) :
    Complex.exp (2 * Real.pi * Complex.I * D.shift j) = 1 ↔ D.shift j = 0 := by
  simpa only [Complex.zero_re, mul_zero, Complex.exp_zero] using
    (D.shift_eq_iff (s := 0) j (by simp) (by simp)).symm

/-- A coordinate unit vector transported back to `V` is a monodromy eigenvector. -/
theorem monodromy_eigenbasis_symm_single [DecidableEq ι] (j : ι) :
    D.monodromy (D.eigenbasis.symm (Pi.single j 1)) =
      Complex.exp (2 * Real.pi * Complex.I * D.shift j) •
        D.eigenbasis.symm (Pi.single j 1) := by
  classical
  apply D.eigenbasis.injective
  funext k
  rw [D.eigenbasis_monodromy, map_smul]
  simp only [LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst k
    simp
  · simp [hjk]

/-- The `j`-th component after applying the chosen eigenbasis. -/
def component (F : ℍ → V) (j : ι) (τ : ℍ) : ℂ := D.eigenbasis (F τ) j

/-- The actual vector-valued translation law at the cusp. -/
def HasMonodromy (F : ℍ → V) : Prop :=
  ∀ τ : ℍ, F (D.width +ᵥ τ) = D.monodromy (F τ)

/-- Evaluation of an eigenbasis component. -/
@[simp] theorem component_apply (F : ℍ → V) (j : ι) (τ : ℍ) :
    D.component F j τ = D.eigenbasis (F τ) j := by rfl

/-- The monodromy predicate is precisely the vector-valued translation law. -/
theorem hasMonodromy_iff {F : ℍ → V} :
    D.HasMonodromy F ↔ ∀ τ : ℍ, F (D.width +ᵥ τ) = D.monodromy (F τ) := Iff.rfl

/-- The gauge of a component of a function satisfying the cusp translation law
is periodic of period `D.width`. -/
theorem periodic_exponentGauge_component {F : ℍ → V} (hF : D.HasMonodromy F) (j : ι) :
    Periodic (UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j) ∘ ofComplex)
      D.width := by
  apply (UpperHalfPlane.periodic_exponentGauge_comp_ofComplex_iff D.width_pos.ne').2
  intro τ
  simp only [component_apply]
  rw [(D.hasMonodromy_iff.mp hF) τ, D.eigenbasis_monodromy]

/-- Under the cusp translation law, eventual holomorphy of the component and
exponential growth of its gauge give meromorphy at zero of the descended cusp function. -/
theorem meromorphicAt_cuspFunction_exponentGauge_component {F : ℍ → V}
    (hmon : D.HasMonodromy F)
    (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ) {C : ℝ}
    (hgrowth : UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j)
      =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    MeromorphicAt (cuspFunction D.width
      (UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j))) 0 :=
  UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp D.width_pos
    (D.periodic_exponentGauge_component hmon j)
    (hhol.mono fun _ hτ ↦
      UpperHalfPlane.mdifferentiableAt_exponentGauge D.width (D.shift j) hτ) hgrowth

/-- Under the cusp translation law, eventual holomorphy of the component and an exponential
bound on its gauge on the standard strip give meromorphy at zero after cusp descent. -/
theorem meromorphicAt_cuspFunction_exponentGauge_component_of_isBigO_exp_strip {F : ℍ → V}
    (hmon : D.HasMonodromy F) (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ) {C : ℝ}
    (hgrowth : UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j) =O[atImInfty ⊓
      𝓟 {τ : ℍ | τ.re ∈ Ico 0 D.width}] fun τ ↦ Real.exp (C * τ.im)) :
    MeromorphicAt (cuspFunction D.width
      (UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j))) 0 :=
  D.meromorphicAt_cuspFunction_exponentGauge_component hmon j hhol
    (UpperHalfPlane.isBigO_exp_of_isBigO_exp_strip D.width_pos
      (D.periodic_exponentGauge_component hmon j) hgrowth)

/-- The coefficient at integer index `n` of the canonical scalar Laurent series of the gauge.
The definition takes no monodromy, holomorphy, or growth hypotheses. -/
def coeff (F : ℍ → V) (j : ι) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion D.width
    (UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j))).coeff n

/-- The coefficient API agrees with the canonical scalar Laurent expansion. -/
@[simp] theorem coeff_eq (F : ℍ → V) (j : ι) (n : ℤ) :
    D.coeff F j n =
      (UpperHalfPlane.laurentQExpansion D.width
        (UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j))).coeff n := by rfl

/-- Under the cusp translation law, eventual component holomorphy and exponential
gauge growth give convergence of the Laurent series to the gauge sufficiently high. -/
theorem eventually_hasSum_coeff {F : ℍ → V} (hmon : D.HasMonodromy F)
    (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ)
    (hgrowth : ∃ C : ℝ,
      UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j) =O[atImInfty]
        fun τ ↦ Real.exp (C * τ.im)) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦ D.coeff F j n * Function.Periodic.qParam D.width τ ^ n)
        (UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j) τ) := by
  obtain ⟨C, hC⟩ := hgrowth
  exact UpperHalfPlane.hasSum_laurentQExpansion D.width_pos
    (D.periodic_exponentGauge_component hmon j)
    (D.meromorphicAt_cuspFunction_exponentGauge_component hmon j hhol hC)

/-- Under the cusp translation law, eventual component holomorphy and exponential
gauge growth give convergence of the shifted Laurent series to the component sufficiently high. -/
theorem eventually_hasSum_component {F : ℍ → V} (hmon : D.HasMonodromy F)
    (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ)
    (hgrowth : ∃ C : ℝ,
      UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j) =O[atImInfty]
        fun τ ↦ Real.exp (C * τ.im)) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) := by
  filter_upwards [D.eventually_hasSum_coeff hmon j hhol hgrowth] with τ hτ
  simpa only [UpperHalfPlane.exp_mul_exponentGauge] using
    hτ.mul_left (Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width))

/-- A lower-supported shifted series representing the transformed component sufficiently high
in the upper half-plane has the native Laurent coefficients of its periodic gauge. -/
theorem coeff_unique_of_eventually_hasSum_component {F : ℍ → V} (j : ι)
    {k : ℕ} {c : ℤ → ℂ} (hc : ∀ n < -(k : ℤ), c n = 0)
    (hsum : ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (c n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ)) (n : ℤ) : c n = D.coeff F j n := by
  rw [coeff_eq]
  exact UpperHalfPlane.laurentQExpansion_exponentGauge_coeff_unique_of_eventually
    D.width_pos (D.shift j) hc hsum n

/-- Under the cusp translation law, eventual holomorphy of the component and an exponential
bound on its gauge on the standard strip give the shifted expansion sufficiently high. -/
theorem eventually_hasSum_component_of_isBigO_exp_strip_exponentGauge {F : ℍ → V}
    (hmon : D.HasMonodromy F) (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ)
    (hgrowth : ∃ C : ℝ,
      UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j) =O[atImInfty ⊓
        𝓟 {τ : ℍ | τ.re ∈ Ico 0 D.width}] fun τ ↦ Real.exp (C * τ.im)) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) := by
  obtain ⟨C, hC⟩ := hgrowth
  exact D.eventually_hasSum_component hmon j hhol
    ⟨C, UpperHalfPlane.isBigO_exp_of_isBigO_exp_strip D.width_pos
      (D.periodic_exponentGauge_component hmon j) hC⟩

/-- Under the cusp translation law, eventual holomorphy and an exponential bound on the
component on the standard strip give its shifted expansion sufficiently high. -/
theorem eventually_hasSum_component_of_isBigO_exp_strip_component {F : ℍ → V}
    (hmon : D.HasMonodromy F) (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ) {C : ℝ}
    (hgrowth : D.component F j =O[atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Ico 0 D.width}]
      fun τ ↦ Real.exp (C * τ.im)) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) :=
  D.eventually_hasSum_component_of_isBigO_exp_strip_exponentGauge hmon j hhol
    ⟨C + 2 * Real.pi * (D.shift j).re / D.width,
      UpperHalfPlane.isBigO_exponentGauge_strip (D.shift j) hgrowth⟩

/-- A proof-specific common lower support witness, also valid for an empty index type. -/
private def commonLowerBound [Fintype ι] (F : ℍ → V) : ℤ :=
  -∑ j, |(UpperHalfPlane.laurentQExpansion D.width
    (UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j))).order|

/-- Every coefficient below `commonLowerBound` vanishes. -/
private theorem coeff_eq_zero_of_lt_commonLowerBound [Fintype ι] (F : ℍ → V) (j : ι) {n : ℤ}
    (hn : n < D.commonLowerBound F) : D.coeff F j n = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_order
  apply lt_of_lt_of_le hn
  simp only [commonLowerBound]
  have hj : |(UpperHalfPlane.laurentQExpansion D.width
      (UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j))).order| ≤
      ∑ k, |(UpperHalfPlane.laurentQExpansion D.width
        (UpperHalfPlane.exponentGauge D.width (D.shift k) (D.component F k))).order| :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg
      (UpperHalfPlane.laurentQExpansion D.width
        (UpperHalfPlane.exponentGauge D.width (D.shift k) (D.component F k))).order)
      (Finset.mem_univ j)
  calc
    -∑ k, |(UpperHalfPlane.laurentQExpansion D.width
        (UpperHalfPlane.exponentGauge D.width (D.shift k) (D.component F k))).order| ≤
        -|(UpperHalfPlane.laurentQExpansion D.width
          (UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j))).order| :=
          neg_le_neg hj
    _ ≤ (UpperHalfPlane.laurentQExpansion D.width
        (UpperHalfPlane.exponentGauge D.width (D.shift j) (D.component F j))).order :=
      neg_abs_le _

/-- The finite family has a common lower Laurent support bound. -/
theorem exists_coeff_eq_zero_of_lt [Finite ι] (F : ℍ → V) :
    ∃ N : ℤ, ∀ j n, n < N → D.coeff F j n = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  exact ⟨D.commonLowerBound F, fun j _ hn ↦ D.coeff_eq_zero_of_lt_commonLowerBound F j hn⟩

/-- Every normalized shift stored in `D` has zero imaginary part. -/
def HasRealShifts : Prop := ∀ j, (D.shift j).im = 0

/-- There exists a nonnegative real-valued function `H` that vanishes exactly at zero, is
invariant under monodromy, and satisfies `H (c • v) = ‖c‖² * H v`. The real diagonal
of a monodromy-invariant positive-definite Hermitian form is one example. -/
def HasInvariantDefiniteNormSq : Prop :=
  ∃ H : V → ℝ,
    (∀ v, 0 ≤ H v) ∧
    (∀ v, H v = 0 ↔ v = 0) ∧
    (∀ c : ℂ, ∀ v, H (c • v) = ‖c‖ ^ 2 * H v) ∧
    (∀ v, H (D.monodromy v) = H v)

/-- The real-shift predicate is coordinatewise vanishing of imaginary parts. -/
theorem hasRealShifts_iff : D.HasRealShifts ↔ ∀ j, (D.shift j).im = 0 := Iff.rfl

/-- Characterization by the existence of a nonnegative definite real-valued function
with norm-square scaling and monodromy invariance. -/
theorem hasInvariantDefiniteNormSq_iff :
    D.HasInvariantDefiniteNormSq ↔ ∃ H : V → ℝ,
      (∀ v, 0 ≤ H v) ∧ (∀ v, H v = 0 ↔ v = 0) ∧
      (∀ c : ℂ, ∀ v, H (c • v) = ‖c‖ ^ 2 * H v) ∧
      (∀ v, H (D.monodromy v) = H v) := Iff.rfl

/-- A norm-one eigenvalue condition on every eigenspace supplies real normalized shifts. -/
theorem hasRealShifts_of_norm_exp_eq_one
    (hunitary : ∀ j, ‖Complex.exp (2 * Real.pi * Complex.I * D.shift j)‖ = 1) :
    D.HasRealShifts := fun j ↦ Complex.norm_exp_two_pi_mul_I_mul_eq_one_iff.mp (hunitary j)

/-- A monodromy-invariant definite function with norm-square scaling forces the stored
shifts to be real. -/
theorem hasRealShifts_of_hasInvariantDefiniteNormSq
    (hunitary : D.HasInvariantDefiniteNormSq) : D.HasRealShifts := by
  classical
  rcases hunitary with ⟨H, hnonneg, hdef, hsmul, hinv⟩
  apply D.hasRealShifts_of_norm_exp_eq_one
  intro j
  let e : ι → ℂ := Pi.single j 1
  let v : V := D.eigenbasis.symm e
  have he_ne : e ≠ 0 := by simp [e]
  have hv_ne : v ≠ 0 := D.eigenbasis.symm.map_ne_zero_iff.mpr he_ne
  have heigen : D.monodromy v =
      Complex.exp (2 * Real.pi * Complex.I * D.shift j) • v :=
    D.monodromy_eigenbasis_symm_single j
  have hH_ne : H v ≠ 0 := fun h ↦ hv_ne ((hdef v).mp h)
  have hH_pos : 0 < H v := lt_of_le_of_ne (hnonneg v) (Ne.symm hH_ne)
  have hsq : ‖Complex.exp (2 * Real.pi * Complex.I * D.shift j)‖ ^ 2 = 1 := by
    have h := hinv v
    rw [heigen, hsmul] at h
    nlinarith
  nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * D.shift j))]

end SemisimpleCuspData

end TauCeti
