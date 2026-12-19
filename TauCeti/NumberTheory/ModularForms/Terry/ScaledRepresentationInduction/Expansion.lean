/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ScaledRepresentationInduction
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Semisimple cusp expansion of scaled induced forms

This companion constructs eigen-coordinates for the actual induced translation operator.  It
derives monodromy, holomorphy and exponential strip bounds from the scaled induced form, then uses
the native Laurent and power-series APIs to give the normally convergent shifted Laurent
expansion with a finite common principal part, and retains the identity block `F(Mτ)` together
with the exact local-parameter scaling `q ↦ q^M`.
-/

public noncomputable section

open Asymptotics Filter Function Matrix Matrix.SpecialLinearGroup Set UpperHalfPlane
open scoped Manifold MatrixGroups Topology

namespace TauCeti.ScaledRepresentationInduction.Expansion

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- The vectors lying in some eigenspace of `f`.  Zero is harmless here: `Basis.ofSpan` later
selects a linearly independent subset. -/
def eigenvectorSet (f : Module.End ℂ E) : Set E :=
  {v | ∃ μ : ℂ, f v = μ • v}

/-- A semisimple complex endomorphism is spanned by honest eigenvectors. -/
theorem top_le_span_eigenvectorSet (f : Module.End ℂ E) (hf : f.IsSemisimple) :
    ⊤ ≤ Submodule.span ℂ (eigenvectorSet f) := by
  rw [← hf.iSup_eigenspace_eq_top]
  refine iSup_le fun μ v hv ↦ Submodule.subset_span ?_
  exact ⟨μ, Module.End.mem_eigenspace_iff.mp hv⟩

/-- The index selected by extending the empty independent set inside the spanning set of
eigenvectors. -/
noncomputable abbrev EigenbasisIndex (f : Module.End ℂ E) :=
  (linearIndepOn_empty ℂ (id : E → E)).extend (empty_subset (eigenvectorSet f))

/-- A basis all of whose vectors are eigenvectors of a semisimple endomorphism. -/
noncomputable def eigenbasis (f : Module.End ℂ E) (hf : f.IsSemisimple) :
    Module.Basis (EigenbasisIndex f) ℂ E :=
  Module.Basis.extendLe (linearIndependent_empty ℂ E)
    (empty_subset (eigenvectorSet f)) (top_le_span_eigenvectorSet f hf)

noncomputable instance eigenbasisIndexFintype (f : Module.End ℂ E) :
    Fintype (EigenbasisIndex f) := Fintype.ofFinite _

theorem eigenbasis_mem (f : Module.End ℂ E) (hf : f.IsSemisimple)
    (i : EigenbasisIndex f) : eigenbasis f hf i ∈ eigenvectorSet f := by
  exact Module.Basis.extendLe_subset (linearIndependent_empty ℂ E)
    (empty_subset (eigenvectorSet f)) (top_le_span_eigenvectorSet f hf)
    (Set.mem_range_self i)

/-- The eigenvalue attached to the chosen eigenvector basis. -/
noncomputable def eigenvalue (f : Module.End ℂ E) (hf : f.IsSemisimple)
    (i : EigenbasisIndex f) : ℂ :=
  Classical.choose (eigenbasis_mem f hf i)

theorem eigenbasis_apply (f : Module.End ℂ E) (hf : f.IsSemisimple)
    (i : EigenbasisIndex f) :
    f (eigenbasis f hf i) = eigenvalue f hf i • eigenbasis f hf i :=
  Classical.choose_spec (eigenbasis_mem f hf i)

/-- An injective semisimple endomorphism has no zero eigenvalue in the chosen basis. -/
theorem eigenvalue_ne_zero (f : Module.End ℂ E) (hf : f.IsSemisimple)
    (hinj : Function.Injective f) (i : EigenbasisIndex f) : eigenvalue f hf i ≠ 0 := by
  intro hi
  have hzero : eigenbasis f hf i = 0 := hinj (by
    simpa [hi] using eigenbasis_apply f hf i)
  exact (eigenbasis f hf).ne_zero i hzero

/-- Coordinate equivalence associated to the eigenvector basis. -/
noncomputable def eigenbasisEquiv (f : Module.End ℂ E) (hf : f.IsSemisimple) :
    E ≃ₗ[ℂ] EigenbasisIndex f → ℂ := by
  letI : Fintype (EigenbasisIndex f) := Fintype.ofFinite _
  exact (eigenbasis f hf).repr ≪≫ₗ Finsupp.linearEquivFunOnFinite ℂ ℂ (EigenbasisIndex f)

theorem eigenbasisEquiv_basis (f : Module.End ℂ E) (hf : f.IsSemisimple)
    [DecidableEq (EigenbasisIndex f)] (i j : EigenbasisIndex f) :
    eigenbasisEquiv f hf (eigenbasis f hf i) j = if i = j then 1 else 0 := by
  classical
  letI : Fintype (EigenbasisIndex f) := Fintype.ofFinite _
  rw [eigenbasisEquiv, LinearEquiv.trans_apply, Module.Basis.repr_self,
    Finsupp.linearEquivFunOnFinite_single, Pi.single_apply]
  by_cases hij : i = j
  · simp [hij]
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp [hij, hji]

/-- The diagonal endomorphism with the chosen basis eigenvalues. -/
@[expose] noncomputable def eigenvalueDiagonal (f : Module.End ℂ E) (hf : f.IsSemisimple) :
    Module.End ℂ (EigenbasisIndex f → ℂ) :=
  LinearMap.pi fun i ↦
    LinearMap.lsmul ℂ ℂ (eigenvalue f hf i) ∘ₗ LinearMap.proj i

@[simp]
theorem eigenvalueDiagonal_apply (f : Module.End ℂ E) (hf : f.IsSemisimple)
    (x : EigenbasisIndex f → ℂ) (i : EigenbasisIndex f) :
    eigenvalueDiagonal f hf x i = eigenvalue f hf i * x i := rfl

/-- Conjugating by the chosen coordinate equivalence really diagonalizes `f`. -/
theorem eigenbasisEquiv_comp (f : Module.End ℂ E) (hf : f.IsSemisimple) :
    (eigenbasisEquiv f hf).toLinearMap ∘ₗ f =
      eigenvalueDiagonal f hf ∘ₗ (eigenbasisEquiv f hf).toLinearMap := by
  classical
  letI : Fintype (EigenbasisIndex f) := Fintype.ofFinite _
  apply (eigenbasis f hf).ext
  intro j
  ext i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, eigenbasis_apply]
  by_cases hji : j = i
  · subst i
    simp [eigenbasisEquiv_basis]
  · simp [eigenbasisEquiv_basis, hji]

/-- The invertible monodromy obtained by transporting an injective endomorphism to the chosen
finite coordinate space. -/
@[expose] noncomputable def coordinateMonodromy (f : Module.End ℂ E) (hf : f.IsSemisimple)
    (hinj : Function.Injective f) :
    (EigenbasisIndex f → ℂ) ≃ₗ[ℂ] (EigenbasisIndex f → ℂ) :=
  (eigenbasisEquiv f hf).symm ≪≫ₗ LinearEquiv.ofInjectiveEndo f hinj ≪≫ₗ
    eigenbasisEquiv f hf

/-- In the selected coordinates the transported monodromy acts by the selected eigenvalue in
each component.  This is the exact diagonalization field required by `SemisimpleCuspData`. -/
theorem coordinateMonodromy_apply (f : Module.End ℂ E) (hf : f.IsSemisimple)
    (hinj : Function.Injective f) (x : EigenbasisIndex f → ℂ) (i : EigenbasisIndex f) :
    coordinateMonodromy f hf hinj x i = eigenvalue f hf i * x i := by
  let e := eigenbasisEquiv f hf
  obtain ⟨v, rfl⟩ := e.surjective x
  have h := LinearMap.congr_fun (eigenbasisEquiv_comp f hf) v
  simpa [coordinateMonodromy, e] using congrFun h i

/-- The unnormalised logarithmic exponent of a nonzero eigenvalue. -/
def rawShift (z : ℂ) : ℂ :=
  Complex.log z / (2 * Real.pi * Complex.I)

/-- Normalize the real part of a logarithmic exponent into `[0,1)`.  Its imaginary part is left
unchanged, as required for arbitrary (not assumed unitary) semisimple monodromy. -/
def normalizedShift (z : ℂ) : ℂ :=
  rawShift z - (⌊(rawShift z).re⌋ : ℤ)

theorem normalizedShift_re_nonneg (z : ℂ) : 0 ≤ (normalizedShift z).re := by
  change 0 ≤ (rawShift z).re - (⌊(rawShift z).re⌋ : ℝ)
  simpa only [Int.fract] using Int.fract_nonneg (rawShift z).re

theorem normalizedShift_re_lt_one (z : ℂ) : (normalizedShift z).re < 1 := by
  change (rawShift z).re - (⌊(rawShift z).re⌋ : ℝ) < 1
  simpa only [Int.fract] using Int.fract_lt_one (rawShift z).re

/-- Normalization does not change the exponential eigenvalue. -/
theorem exp_two_pi_I_normalizedShift {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * normalizedShift z) = z := by
  have hperiod :
      Complex.exp (2 * Real.pi * Complex.I * (⌊(rawShift z).re⌋ : ℤ)) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    exact ⟨⌊(rawShift z).re⌋, by ring⟩
  have hraw : 2 * Real.pi * Complex.I * rawShift z = Complex.log z := by
    rw [rawShift]
    field_simp [Complex.two_pi_I_ne_zero]
  rw [normalizedShift, mul_sub, Complex.exp_sub, hraw, Complex.exp_log hz, hperiod, div_one]

/-- The diagonal monodromy formula expressed with the normalized logarithmic shifts. -/
theorem coordinateMonodromy_apply_exp (f : Module.End ℂ E) (hf : f.IsSemisimple)
    (hinj : Function.Injective f) (x : EigenbasisIndex f → ℂ) (i : EigenbasisIndex f) :
    coordinateMonodromy f hf hinj x i =
      Complex.exp (2 * Real.pi * Complex.I * normalizedShift (eigenvalue f hf i)) * x i := by
  rw [coordinateMonodromy_apply]
  congr 1
  exact (exp_two_pi_I_normalizedShift (eigenvalue_ne_zero f hf hinj i)).symm

/-- Semisimple cusp data attached to the induced translation operator. -/
structure InducedSemisimpleCuspData (ι : Type*) [Fintype ι] where
  /-- The positive real translation width of the cusp. -/
  width : ℝ
  width_pos : 0 < width
  /-- The linear monodromy induced by translation through one cusp width. -/
  monodromy : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)
  /-- A linear eigenbasis for the cusp monodromy. -/
  eigenbasis : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)
  /-- The normalized logarithmic monodromy shift in each eigencomponent. -/
  shift : ι → ℂ
  shift_re_nonneg : ∀ j, 0 ≤ (shift j).re
  shift_re_lt_one : ∀ j, (shift j).re < 1
  eigenbasis_monodromy : ∀ v j,
    eigenbasis (monodromy v) j =
      Complex.exp (2 * Real.pi * Complex.I * shift j) * eigenbasis v j

namespace InducedSemisimpleCuspData

variable {ι : Type*} [Fintype ι] (D : InducedSemisimpleCuspData ι)

/-- The `j`-th component in the selected eigenbasis. -/
def component (F : ℍ → ι → ℂ) (j : ι) (τ : ℍ) : ℂ := D.eigenbasis (F τ) j

/-- The exponential gauge removing the `j`-th monodromy eigenvalue. -/
def gauge (F : ℍ → ι → ℂ) (j : ι) (τ : ℍ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width)) *
    D.component F j τ

/-- The vector-valued function transforms by the selected monodromy under cusp translation. -/
def HasMonodromy (F : ℍ → ι → ℂ) : Prop :=
  ∀ τ : ℍ, F (D.width +ᵥ τ) = D.monodromy (F τ)

/-- Exponential boundedness on a fundamental cusp strip above some height. -/
def IsExpBoundedOnStrip (f : ℍ → ℂ) (C : ℝ) : Prop :=
  ∃ A Y : ℝ, 0 ≤ A ∧ ∀ τ : ℍ, Y ≤ τ.im → τ.re ∈ Set.Ico 0 D.width →
    ‖f τ‖ ≤ A * Real.exp (C * τ.im)

/-- Uniform exponential boundedness of all eigenbasis components on a fundamental cusp strip. -/
def AreComponentsExpBoundedOnStrip (F : ℍ → ι → ℂ) (C : ℝ) : Prop :=
  ∃ A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Set.Ico 0 D.width →
    ‖D.component F j τ‖ ≤ A * Real.exp (C * τ.im)

/-- Multiplication by the normalized exponential gauge transports the common component strip
bound without requiring real or unitary shifts. -/
theorem isExpBoundedOnStrip_gauge_of_components {F : ℍ → ι → ℂ} {C : ℝ}
    (hbound : D.AreComponentsExpBoundedOnStrip F C) (j : ι) :
    D.IsExpBoundedOnStrip (D.gauge F j)
      (C + 2 * Real.pi * (D.shift j).re / D.width) := by
  rcases hbound with ⟨A, Y, hA, hbound⟩
  refine ⟨A * Real.exp (2 * Real.pi * |(D.shift j).im|), Y,
    mul_nonneg hA (Real.exp_pos _).le, fun τ hY hτ ↦ ?_⟩
  have hx0 : 0 ≤ τ.re := hτ.1
  have hx1 : τ.re / D.width ≤ 1 := (div_le_one D.width_pos).2 hτ.2.le
  have hxdiv : 0 ≤ τ.re / D.width := div_nonneg hx0 D.width_pos.le
  have him : (D.shift j).im * (τ.re / D.width) ≤ |(D.shift j).im| := by
    calc
      (D.shift j).im * (τ.re / D.width) ≤
          |(D.shift j).im| * (τ.re / D.width) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hxdiv
      _ ≤ |(D.shift j).im| := by nlinarith [abs_nonneg (D.shift j).im]
  have hre : (-(2 * (Real.pi : ℂ) * Complex.I * D.shift j * (τ : ℂ) / D.width)).re =
      2 * Real.pi * ((D.shift j).re * τ.im / D.width +
        (D.shift j).im * (τ.re / D.width)) := by
    simp
    ring
  rw [gauge, norm_mul, Complex.norm_exp, hre]
  calc
    Real.exp (2 * Real.pi * ((D.shift j).re * τ.im / D.width +
        (D.shift j).im * (τ.re / D.width))) * ‖D.component F j τ‖ ≤
        Real.exp (2 * Real.pi * ((D.shift j).re * τ.im / D.width +
          |(D.shift j).im|)) * (A * Real.exp (C * τ.im)) := by
      gcongr
      exact hbound j τ hY hτ
    _ = A * Real.exp (2 * Real.pi * ((D.shift j).re * τ.im / D.width +
        |(D.shift j).im|) + C * τ.im) := by
      rw [Real.exp_add]
      ring
    _ = A * Real.exp (2 * Real.pi * |(D.shift j).im| +
        (C + 2 * Real.pi * (D.shift j).re / D.width) * τ.im) := by
      congr 2
      ring
    _ = (A * Real.exp (2 * Real.pi * |(D.shift j).im|)) *
        Real.exp ((C + 2 * Real.pi * (D.shift j).re / D.width) * τ.im) := by
      rw [Real.exp_add]
      ring

/-- Periodicity propagates a strip exponential bound over the whole high half-plane. -/
theorem isBigO_exp_of_isExpBoundedOnStrip {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) D.width) {C : ℝ}
    (hbound : D.IsExpBoundedOnStrip f C) :
    f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  rcases hbound with ⟨A, Y, hA, hbound⟩
  refine IsBigO.of_bound A ((atImInfty_mem _).mpr ⟨Y, fun τ hτ ↦ ?_⟩)
  let φ : ℝ → ℂ := fun x ↦ f (UpperHalfPlane.ofComplex ((x : ℂ) + τ.im * Complex.I))
  have hφ : Function.Periodic φ D.width := by
    intro x
    change f (UpperHalfPlane.ofComplex (((x + D.width : ℝ) : ℂ) + τ.im * Complex.I)) =
      f (UpperHalfPlane.ofComplex ((x : ℂ) + τ.im * Complex.I))
    rw [show (((x + D.width : ℝ) : ℂ) + τ.im * Complex.I) =
      ((x : ℂ) + τ.im * Complex.I) + D.width by push_cast; ring]
    exact hper ((x : ℂ) + τ.im * Complex.I)
  obtain ⟨x, hx, hxval⟩ := hφ.exists_mem_Ico₀ D.width_pos τ.re
  have hzpos : 0 < (((x : ℂ) + τ.im * Complex.I).im) := by simpa using τ.im_pos
  let τ' : ℍ := ⟨(x : ℂ) + τ.im * Complex.I, hzpos⟩
  have hre : τ'.re = x := by simp [τ']
  have him : τ'.im = τ.im := by simp [τ']
  have hself : UpperHalfPlane.ofComplex ((τ.re : ℂ) + τ.im * Complex.I) = τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using τ.im_pos)]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp
  have hrep : UpperHalfPlane.ofComplex ((x : ℂ) + τ.im * Complex.I) = τ' := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  have heq : f τ = f τ' := by
    simpa only [φ, hself, hrep] using hxval
  change ‖f τ‖ ≤ A * ‖Real.exp (C * τ.im)‖
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), heq]
  exact (hbound τ' (by simpa [him] using hτ) (by simpa [hre] using hx)).trans_eq (by rw [him])

theorem gauge_periodic {F : ℍ → ι → ℂ} (hF : D.HasMonodromy F) (j : ι) :
    Function.Periodic (D.gauge F j ∘ UpperHalfPlane.ofComplex) D.width := by
  rw [UpperHalfPlane.periodic_comp_ofComplex_iff]
  intro τ
  simp only [gauge, component, coe_vadd]
  rw [hF τ, D.eigenbasis_monodromy]
  rw [← mul_assoc, ← Complex.exp_add]
  have hw : (D.width : ℂ) ≠ 0 := by exact_mod_cast D.width_pos.ne'
  congr 2
  field_simp [hw]
  ring

theorem mdiff_gauge {F : ℍ → ι → ℂ} {j : ι} (hF : MDiff (D.component F j)) :
    MDiff (D.gauge F j) := by
  have hinner : MDiff fun τ : ℍ ↦
      -(2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) := by
    exact ((mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe).div
      mdifferentiable_const (fun _ ↦ by exact_mod_cast D.width_pos.ne')).neg
  exact (Complex.differentiable_exp.comp_mdifferentiable hinner).mul hF

theorem meromorphicAt_cuspFunction_gauge {F : ℍ → ι → ℂ} (hmon : D.HasMonodromy F)
    (hhol : ∀ j, MDiff (D.component F j)) (j : ι) {C : ℝ}
    (hgrowth : D.gauge F j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0 :=
  UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp D.width_pos
    (D.gauge_periodic hmon j) (.of_forall (D.mdiff_gauge (hhol j))) hgrowth

theorem meromorphicAt_cuspFunction_gauge_of_strip {F : ℍ → ι → ℂ}
    (hmon : D.HasMonodromy F) (hhol : ∀ j, MDiff (D.component F j)) (j : ι) {C : ℝ}
    (hgrowth : D.IsExpBoundedOnStrip (D.gauge F j) C) :
    MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0 :=
  D.meromorphicAt_cuspFunction_gauge hmon hhol j
    (D.isBigO_exp_of_isExpBoundedOnStrip (D.gauge_periodic hmon j) hgrowth)

/-- The `n`-th Laurent coefficient of the gauged `j`-th eigencomponent. -/
def coeff (F : ℍ → ι → ℂ) (j : ι) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).coeff n

theorem eventually_hasSum_coeff {F : ℍ → ι → ℂ} (hmon : D.HasMonodromy F)
    (hhol : ∀ j, MDiff (D.component F j)) (hgrowth : ∀ j, ∃ C : ℝ,
      D.gauge F j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (j : ι) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦ D.coeff F j n * Function.Periodic.qParam D.width τ ^ n)
        (D.gauge F j τ) := by
  obtain ⟨C, hC⟩ := hgrowth j
  exact UpperHalfPlane.hasSum_laurentQExpansion D.width_pos (D.gauge_periodic hmon j)
    (D.meromorphicAt_cuspFunction_gauge hmon hhol j hC)

theorem eventually_hasSum_component {F : ℍ → ι → ℂ} (hmon : D.HasMonodromy F)
    (hhol : ∀ j, MDiff (D.component F j)) (hgrowth : ∀ j, ∃ C : ℝ,
      D.gauge F j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (j : ι) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) := by
  filter_upwards [D.eventually_hasSum_coeff hmon hhol hgrowth j] with τ hτ
  convert hτ.mul_left
    (Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width)) using 1
  simp only [gauge]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem eventually_hasSum_component_of_componentsStrip {F : ℍ → ι → ℂ}
    (hmon : D.HasMonodromy F) (hhol : ∀ j, MDiff (D.component F j)) {C : ℝ}
    (hgrowth : D.AreComponentsExpBoundedOnStrip F C) (j : ι) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) := by
  apply D.eventually_hasSum_component hmon hhol
  intro q
  refine ⟨C + 2 * Real.pi * (D.shift q).re / D.width, ?_⟩
  exact D.isBigO_exp_of_isExpBoundedOnStrip (D.gauge_periodic hmon q)
    (D.isExpBoundedOnStrip_gauge_of_components hgrowth q)

/-- A common lower index below which every component Laurent coefficient vanishes. -/
def commonLowerBound (F : ℍ → ι → ℂ) : ℤ :=
  -∑ j, |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order|

theorem coeff_eq_zero_of_lt_commonLowerBound (F : ℍ → ι → ℂ) (j : ι) {n : ℤ}
    (hn : n < D.commonLowerBound F) : D.coeff F j n = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_order
  apply lt_of_lt_of_le hn
  simp only [commonLowerBound]
  have hj : |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order| ≤
      ∑ q, |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F q)).order| :=
    Finset.single_le_sum (fun q _ ↦ abs_nonneg
      (UpperHalfPlane.laurentQExpansion D.width (D.gauge F q)).order) (Finset.mem_univ j)
  calc
    -∑ q, |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F q)).order| ≤
        -|(UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order| := neg_le_neg hj
    _ ≤ (UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order := neg_abs_le _

theorem exists_common_lowerBound (F : ℍ → ι → ℂ) :
    ∃ N : ℤ, ∀ j n, n < N → D.coeff F j n = 0 :=
  ⟨D.commonLowerBound F, fun j _ hn ↦ D.coeff_eq_zero_of_lt_commonLowerBound F j hn⟩

theorem exists_locallyUniform_twistedExpansion {F : ℍ → ι → ℂ} (j : ι)
    (hmero : MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0) {k : ℕ}
    (hk : ((-k : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction D.width (D.gauge F j)) 0) :
    ∃ (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ENNReal),
      HasFPowerSeriesOnBall
        (cuspFunction D.width fun τ ↦ Function.Periodic.qParam D.width τ ^ k * D.gauge F j τ)
        p 0 r ∧
      UpperHalfPlane.laurentQExpansion D.width (D.gauge F j) =
        HahnSeries.single (-(k : ℤ)) 1 *
          (UpperHalfPlane.qExpansion D.width fun τ ↦
            Function.Periodic.qParam D.width τ ^ k * D.gauge F j τ : LaurentSeries ℂ) ∧
      TendstoLocallyUniformlyOn (fun n q ↦ p.partialSum n q)
        (cuspFunction D.width fun τ ↦
          Function.Periodic.qParam D.width τ ^ k * D.gauge F j τ)
        atTop (Metric.eball 0 r) := by
  have han := UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmero hk
  rcases han with ⟨p, r, hr⟩
  refine ⟨p, r, hr, UpperHalfPlane.laurentQExpansion_eq D.width_pos hmero hk, ?_⟩
  simpa using hr.tendstoLocallyUniformlyOn

end InducedSemisimpleCuspData

/-- A genuine translation law on the original carrier transports to the diagonal coordinate
monodromy; no translation law is postulated on the coordinate function itself. -/
theorem eigenbasisEquiv_monodromy {α : Type*} (f : Module.End ℂ E) (hf : f.IsSemisimple)
    (hinj : Function.Injective f) (F : α → E) (translate : α → α)
    (hF : ∀ x, F (translate x) = f (F x)) (x : α) :
    eigenbasisEquiv f hf (F (translate x)) =
      coordinateMonodromy f hf hinj (eigenbasisEquiv f hf (F x)) := by
  rw [hF x]
  ext i
  rw [coordinateMonodromy_apply]
  have hdiag := LinearMap.congr_fun (eigenbasisEquiv_comp f hf) (F x)
  exact congrFun hdiag i

section FiniteGrowth

open Asymptotics Filter

variable {α ι : Type*} [Fintype ι] {l : Filter α}

/-- Finitely many coordinatewise exponential bounds can be dominated by one exponential rate.
The sum of the absolute values of the individual rates is a canonical choice that also covers
negative rates and an empty index type. -/
theorem finite_pi_isBigO_exp_of_each (height : α → ℝ) (hheight : ∀ x, 0 ≤ height x)
    {W : Type*} [NormedAddCommGroup W] (F : α → ι → W)
    (hF : ∀ i, ∃ C : ℝ, (fun x ↦ F x i) =O[l] fun x ↦ Real.exp (C * height x)) :
    ∃ C : ℝ, F =O[l] fun x ↦ Real.exp (C * height x) := by
  choose C hC using hF
  let B : ℝ := ∑ i, |C i|
  refine ⟨B, isBigO_pi.mpr fun i ↦ (hC i).trans ?_⟩
  refine isBigO_iff.mpr ⟨1, .of_forall fun x ↦ ?_⟩
  have hiB : C i ≤ B := (le_abs_self (C i)).trans <|
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i)
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul] using
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hiB (hheight x))

/-- A finite-dimensional coordinate equivalence preserves an already assembled asymptotic
bound.  This is an application of Mathlib's general bounded-linear-map `IsBigO` theorem. -/
theorem isBigO_linearEquiv_comp {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : (ι → W) ≃ₗ[ℂ] Z) {F : α → ι → W} {g : α → ℝ}
    (hF : F =O[l] g) : (fun x ↦ e (F x)) =O[l] g := by
  let ec : (ι → W) ≃L[ℂ] Z := e.toContinuousLinearEquiv
  exact (ec.toContinuousLinearMap.isBoundedLinearMap.isBigO_comp l).trans hF

/-- The actual form's coordinatewise strip bounds therefore yield a single exponential bound
after changing to the semisimple translation eigenbasis. -/
theorem finite_pi_linearEquiv_isBigO_exp_of_each {W Z : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : (ι → W) ≃ₗ[ℂ] Z) (height : α → ℝ) (hheight : ∀ x, 0 ≤ height x)
    (F : α → ι → W)
    (hF : ∀ i, ∃ C : ℝ, (fun x ↦ F x i) =O[l] fun x ↦ Real.exp (C * height x)) :
    ∃ C : ℝ, (fun x ↦ e (F x)) =O[l] fun x ↦ Real.exp (C * height x) := by
  obtain ⟨C, hC⟩ := finite_pi_isBigO_exp_of_each height hheight F hF
  exact ⟨C, isBigO_linearEquiv_comp e hC⟩

end FiniteGrowth

section FiniteHolomorphy

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A map into a finite coordinate carrier is holomorphic once every genuine coordinate is.
This packages the coordinatewise result proved for the native induced form without assuming
holomorphy of that form as a new premise. -/
theorem mdifferentiable_pi_of_each (F : ℍ → ι → W)
    (hF : ∀ i, MDiff fun τ ↦ F τ i) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ι → W) F :=
  mdifferentiable_pi_space_iff.mpr hF

/-- A finite-dimensional change of coordinates preserves the assembled holomorphy.  In the
eventual source, `e` is the eigenbasis coordinate equivalence for the semisimple translation
operator, so this transports the already-proved native induced coordinates without introducing
a new analytic hypothesis. -/
theorem mdifferentiable_linearEquiv_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [FiniteDimensional ℂ W] (e : (ι → W) ≃ₗ[ℂ] Z) (F : ℍ → ι → W)
    (hF : ∀ i, MDiff fun τ ↦ F τ i) : MDiff fun τ ↦ e (F τ) := by
  let ec : (ι → W) ≃L[ℂ] Z := e.toContinuousLinearEquiv
  have hec : MDiff fun _ : ℍ ↦ (ec : (ι → W) →L[ℂ] Z) := mdifferentiable_const
  convert hec.clm_apply (mdifferentiable_pi_of_each F hF) using 1
  rfl

end FiniteHolomorphy

section LiteralGrowth

open Asymptotics Filter UpperHalfPlane

variable {W : Type*} [SeminormedAddCommGroup W]

/-- Turn an asymptotic exponential bound at `i∞` into a literal high-half-plane inequality.  The
nonnegative leading constant is obtained without strengthening the asymptotic hypothesis. -/
theorem literal_exp_bound_of_isBigO {F : ℍ → W} {C : ℝ}
    (hF : F =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ A Y : ℝ, 0 ≤ A ∧ ∀ τ : ℍ, Y ≤ τ.im →
      ‖F τ‖ ≤ A * Real.exp (C * τ.im) := by
  rw [isBigO_iff] at hF
  rcases hF with ⟨c, hc⟩
  obtain ⟨Y, hY⟩ := (UpperHalfPlane.atImInfty_mem _).mp hc
  refine ⟨max c 0, Y, le_max_right _ _, fun τ hτ ↦ ?_⟩
  calc
    ‖F τ‖ ≤ c * ‖Real.exp (C * τ.im)‖ := hY τ hτ
    _ ≤ max c 0 * ‖Real.exp (C * τ.im)‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ = max c 0 * Real.exp (C * τ.im) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- A vector-valued exponential bound in the finite product norm supplies one uniform literal
bound for every component. -/
theorem finite_pi_components_literal_exp_bound {ι : Type*} [Fintype ι]
    {F : ℍ → ι → ℂ} {C : ℝ}
    (hF : F =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im →
      ‖F τ j‖ ≤ A * Real.exp (C * τ.im) := by
  obtain ⟨A, Y, hA, hbound⟩ := literal_exp_bound_of_isBigO hF
  exact ⟨A, Y, hA, fun j τ hτ ↦ (norm_le_pi_norm (F τ) j).trans (hbound τ hτ)⟩

end LiteralGrowth

end TauCeti.ScaledRepresentationInduction.Expansion

namespace TauCeti.ScaledRepresentationInduction.Expansion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Full covariance of the actual native induced form specializes to its genuine translation
law.  The weight factor is one because the lower row of `T` is `(0,1)`. -/
theorem inducedForm_translation (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    inducedForm M k ρ F hF ((1 : ℝ) +ᵥ τ) =
      inducedRepresentation M ρ ModularGroup.T (inducedForm M k ρ F hF τ) := by
  have hfull := inducedForm_covariant M k ρ F hF
  unfold Covariant at hfull
  have hcov := congrFun
    (hfull
      (⟨ModularGroup.T, Subgroup.mem_top _⟩ : (⊤ : Subgroup SL(2, ℤ)))) τ
  have hT : (SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.T) • τ =
      (1 : ℝ) +ᵥ τ := UpperHalfPlane.modular_T_smul τ
  simpa [vslash, UpperHalfPlane.denom, hT, inducedTopRepresentation] using hcov

/-- Native induced translation is injective, with left inverse supplied by `T⁻¹`. -/
theorem inducedRepresentation_translation_injective (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Function.Injective (inducedRepresentation M ρ ModularGroup.T) :=
  Function.LeftInverse.injective
      (g := inducedRepresentation M ρ ModularGroup.T⁻¹) fun x ↦ by
        have h := congrArg (fun L : Module.End ℂ (InducedCarrier M ρ) ↦ L x)
          (map_mul (inducedRepresentation M ρ) ModularGroup.T⁻¹ ModularGroup.T)
        simpa using h.symm

/-- Translation on the native induced carrier is an actual linear equivalence.  Its inverse is
the representation action of `T⁻¹`; no finite-image or unitarity hypothesis is used. -/
noncomputable def inducedTranslationEquiv (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    InducedCarrier M ρ ≃ₗ[ℂ] InducedCarrier M ρ :=
  LinearEquiv.ofLinearMap (inducedRepresentation M ρ ModularGroup.T)
    (inducedRepresentation M ρ ModularGroup.T⁻¹)
    (by
      apply LinearMap.ext
      intro x
      have h := congrArg (fun L : Module.End ℂ (InducedCarrier M ρ) ↦ L x)
        (map_mul (inducedRepresentation M ρ) ModularGroup.T ModularGroup.T⁻¹)
      simpa using h)
    (by
      apply LinearMap.ext
      intro x
      have h := congrArg (fun L : Module.End ℂ (InducedCarrier M ρ) ↦ L x)
        (map_mul (inducedRepresentation M ρ) ModularGroup.T⁻¹ ModularGroup.T)
      simpa using h)

/-- The actual induced form expressed in any finite eigen-coordinate equivalence. -/
@[expose] noncomputable def inducedEigenCoordinateForm {ι : Type*} (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) : ℍ → (ι → ℂ) :=
  fun τ ↦ e (inducedForm M k ρ F hF τ)

/-- Translation transported to the chosen finite eigen-coordinate carrier. -/
@[expose] noncomputable def inducedCoordinateMonodromy {ι : Type*} (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  e.symm ≪≫ₗ inducedTranslationEquiv M ρ ≪≫ₗ e

/-- The width-one monodromy equation follows from actual induced-form covariance after
transporting by the chosen eigen-coordinate equivalence. -/
theorem inducedEigenCoordinateForm_monodromy {ι : Type*} (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (τ : ℍ) :
    inducedEigenCoordinateForm M k ρ F hF e ((1 : ℝ) +ᵥ τ) =
      inducedCoordinateMonodromy M ρ e (inducedEigenCoordinateForm M k ρ F hF e τ) := by
  rw [inducedEigenCoordinateForm, inducedForm_translation]
  change e _ = e ((inducedRepresentation M ρ ModularGroup.T)
    (e.symm (e (inducedForm M k ρ F hF τ))))
  rw [e.symm_apply_apply]

/-- Evaluation of the canonical finite-coordinate equivalence is exactly the already-proved
native induced coordinate at the canonical right-coset representative. -/
@[simp]
theorem inducedFiniteCoordinateEquiv_apply (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (x : InducedCarrier M ρ)
    (q : RightCosetIndex M) :
    inducedFiniteCoordinateEquiv M ρ x q = inducedCoordinate M ρ (Quotient.out q) x := rfl

/-- The actual native coordinatewise holomorphy assembles into holomorphy of the complete finite
right-coset coordinate vector. -/
theorem inducedFiniteCoordinateForm_mdifferentiable (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, RightCosetIndex M → V)
      (fun τ ↦ inducedFiniteCoordinateEquiv M ρ (inducedForm M k ρ F hF τ)) := by
  exact mdifferentiable_pi_space_iff.mpr fun q ↦ by
    simpa only [inducedFiniteCoordinateEquiv_apply] using
      inducedForm_coordinate_mdifferentiable M k ρ F hF hhol (Quotient.out q)

/-- Any finite eigen-coordinate equivalence therefore preserves holomorphy of the actual induced
form.  Continuity is obtained from finite-dimensionality, not added as a hypothesis. -/
theorem inducedEigenCoordinateForm_mdifferentiable {ι : Type*} [Fintype ι]
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ι → ℂ)
      (inducedEigenCoordinateForm M k ρ F hF e) := by
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let c : (RightCosetIndex M → V) ≃ₗ[ℂ] (ι → ℂ) :=
    (inducedFiniteCoordinateEquiv M ρ).symm.trans e
  let cc : (RightCosetIndex M → V) ≃L[ℂ] (ι → ℂ) := c.toContinuousLinearEquiv
  have hcc : MDiff fun _ : ℍ ↦
      (cc : (RightCosetIndex M → V) →L[ℂ] (ι → ℂ)) := mdifferentiable_const
  convert hcc.clm_apply (inducedFiniteCoordinateForm_mdifferentiable M k ρ F hF hhol) using 1
  funext τ
  simp [inducedEigenCoordinateForm, c, cc]

/-- The genuine rational-cusp bounds of all native induced coordinates combine into one
whole-vector exponential bound in canonical finite right-coset coordinates. -/
theorem inducedFiniteCoordinateForm_exponentialGrowth_of_original
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) :
    ∃ C : ℝ, (fun τ ↦ inducedFiniteCoordinateEquiv M ρ
      (inducedForm M k ρ F (scale_covariant M k ρ F hF) τ))
        =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  choose C hC using fun q : RightCosetIndex M ↦
    inducedForm_coordinate_exponentialGrowth_of_original M k ρ F hF hgrowth (Quotient.out q)
  let B : ℝ := ∑ q, |C q|
  refine ⟨B, isBigO_pi.mpr fun q ↦ (hC q).trans ?_⟩
  refine isBigO_iff.mpr ⟨1, .of_forall fun τ ↦ ?_⟩
  have hqB : C q ≤ B := (le_abs_self (C q)).trans <|
    Finset.single_le_sum (fun r _ ↦ abs_nonneg (C r)) (Finset.mem_univ q)
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul] using
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hqB τ.im_pos.le)

/-- The same whole-vector bound after passing to the semisimple translation eigen-coordinates.
The coordinate change is bounded automatically by finite-dimensionality. -/
theorem inducedEigenCoordinateForm_exponentialGrowth_of_original
    {ι : Type*} [Fintype ι] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    ∃ C : ℝ, inducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) e
      =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ :=
    inducedFiniteCoordinateForm_exponentialGrowth_of_original M k ρ F hF hgrowth
  let c : (RightCosetIndex M → V) ≃ₗ[ℂ] (ι → ℂ) :=
    (inducedFiniteCoordinateEquiv M ρ).symm.trans e
  let cc : (RightCosetIndex M → V) ≃L[ℂ] (ι → ℂ) := c.toContinuousLinearEquiv
  refine ⟨C, ?_⟩
  convert (cc.toContinuousLinearMap.isBoundedLinearMap.isBigO_comp atImInfty).trans hC using 1
  funext τ
  simp [inducedEigenCoordinateForm, c, cc]

/-- The preceding whole-vector bound yields the exact uniform literal component bound on the
width-one standard strip required by `SemisimpleCuspData.AreComponentsExpBoundedOnStrip`.
The strip membership is a restriction of a bound already valid on the full high half-plane. -/
theorem inducedEigenCoordinateForm_components_expBoundedOnStrip_of_original
    {ι : Type*} [Fintype ι] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    ∃ C A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Set.Ico 0 1 →
      ‖inducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) e τ j‖ ≤
        A * Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ :=
    inducedEigenCoordinateForm_exponentialGrowth_of_original M k ρ F hF hgrowth e
  rw [isBigO_iff] at hC
  rcases hC with ⟨c, hc⟩
  obtain ⟨Y, hY⟩ := (UpperHalfPlane.atImInfty_mem _).mp hc
  refine ⟨C, max c 0, Y, le_max_right _ _, fun j τ hτ _ ↦ ?_⟩
  calc
    ‖inducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) e τ j‖ ≤
        ‖inducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) e τ‖ :=
      norm_le_pi_norm _ j
    _ ≤ c * ‖Real.exp (C * τ.im)‖ := hY τ hτ
    _ ≤ max c 0 * ‖Real.exp (C * τ.im)‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ = max c 0 * Real.exp (C * τ.im) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

end TauCeti.ScaledRepresentationInduction.Expansion

namespace TauCeti.ScaledRepresentationInduction.Expansion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The identity block remains exactly `F(Mτ)`, and its width-one local parameter is exactly
`q(τ)^M`.  This records the original level-raising scaling independently of the later eigenbasis
change, which may mix the finite induced coordinates. -/
theorem inducedForm_identityBlock_and_qParam_scale
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    ((Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).hom.hom
        (inducedForm M k ρ F hF τ)) 1 = F (TauCeti.scaleGL M • τ) ∧
      Function.Periodic.qParam 1 (((TauCeti.scaleGL M • τ : ℍ) : ℂ)) =
        Function.Periodic.qParam 1 (τ : ℂ) ^ M := by
  exact ⟨inducedForm_one M k ρ F hF τ, qParam_scaleGL_smul 1 τ⟩

/-- The actual induced translation endomorphism. -/
noncomputable abbrev inducedTranslationEnd (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) : Module.End ℂ (InducedCarrier M ρ) :=
  inducedRepresentation M ρ ModularGroup.T

/-- Canonical eigen-coordinates for the actual induced form. -/
noncomputable def canonicalInducedEigenCoordinateForm
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    ℍ → EigenbasisIndex (inducedTranslationEnd M ρ) → ℂ :=
  inducedEigenCoordinateForm M k ρ F hF
    (eigenbasisEquiv (inducedTranslationEnd M ρ)
      (inducedRepresentation_translation_isSemisimple M ρ hT))

/-- Exact width-one semisimple cusp data for native induced translation. -/
noncomputable def inducedSemisimpleCuspData
    (M : ℕ) [NeZero M] (ρ : Representation ℂ SL(2, ℤ) V)
    [FiniteDimensional ℂ V] (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    InducedSemisimpleCuspData (EigenbasisIndex (inducedTranslationEnd M ρ)) := by
  let f := inducedTranslationEnd M ρ
  let hf := inducedRepresentation_translation_isSemisimple M ρ hT
  let hinj := inducedRepresentation_translation_injective M ρ
  exact
    { width := 1
      width_pos := one_pos
      monodromy := coordinateMonodromy f hf hinj
      eigenbasis := LinearEquiv.refl ℂ _
      shift := normalizedShift ∘ eigenvalue f hf
      shift_re_nonneg := fun j ↦ normalizedShift_re_nonneg (eigenvalue f hf j)
      shift_re_lt_one := fun j ↦ normalizedShift_re_lt_one (eigenvalue f hf j)
      eigenbasis_monodromy := by
        intro v j
        simpa only [LinearEquiv.refl_apply, Function.comp_apply] using
          coordinateMonodromy_apply_exp f hf hinj v j }

/-- The monodromy premise is discharged by actual full-group covariance. -/
theorem canonicalInducedEigenCoordinateForm_hasMonodromy
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    (inducedSemisimpleCuspData M ρ hT).HasMonodromy
      (canonicalInducedEigenCoordinateForm M k ρ F hF hT) := by
  intro τ
  let f := inducedTranslationEnd M ρ
  let hf := inducedRepresentation_translation_isSemisimple M ρ hT
  let hinj := inducedRepresentation_translation_injective M ρ
  have hmon : inducedCoordinateMonodromy M ρ (eigenbasisEquiv f hf) =
      coordinateMonodromy f hf hinj := by
    ext x
    rfl
  simpa [inducedSemisimpleCuspData, canonicalInducedEigenCoordinateForm, f, hf, hinj, hmon]
    using inducedEigenCoordinateForm_monodromy M k ρ F hF (eigenbasisEquiv f hf) τ

/-- Every transformed actual component is holomorphic. -/
theorem canonicalInducedEigenCoordinateForm_component_mdifferentiable
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : EigenbasisIndex (inducedTranslationEnd M ρ)) :
    MDiff ((inducedSemisimpleCuspData M ρ hT).component
      (canonicalInducedEigenCoordinateForm M k ρ F hF hT) j) := by
  have hwhole := inducedEigenCoordinateForm_mdifferentiable M k ρ F hF hhol
    (eigenbasisEquiv (inducedTranslationEnd M ρ)
      (inducedRepresentation_translation_isSemisimple M ρ hT))
  change MDiff fun τ ↦ canonicalInducedEigenCoordinateForm M k ρ F hF hT τ j
  simpa [canonicalInducedEigenCoordinateForm] using mdifferentiable_pi_space_iff.mp hwhole j

/-- One uniform standard-strip bound for every transformed actual component. -/
theorem canonicalInducedEigenCoordinateForm_componentsExpBounded
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    ∃ C : ℝ, (inducedSemisimpleCuspData M ρ hT).AreComponentsExpBoundedOnStrip
      (canonicalInducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) hT) C := by
  obtain ⟨C, A, Y, hA, hbound⟩ :=
    inducedEigenCoordinateForm_components_expBoundedOnStrip_of_original M k ρ F hF hgrowth
      (eigenbasisEquiv (inducedTranslationEnd M ρ)
        (inducedRepresentation_translation_isSemisimple M ρ hT))
  refine ⟨C, A, Y, hA, fun j τ hY hstrip ↦ ?_⟩
  simpa [InducedSemisimpleCuspData.component, inducedSemisimpleCuspData,
    canonicalInducedEigenCoordinateForm] using hbound j τ hY hstrip

/-- Actual normally convergent shifted Laurent expansion of every induced eigen-component. -/
theorem canonicalInducedEigenCoordinateForm_eventually_hasSum_component
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : EigenbasisIndex (inducedTranslationEnd M ρ)) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I *
          (inducedSemisimpleCuspData M ρ hT).shift j * (τ : ℂ) /
          (inducedSemisimpleCuspData M ρ hT).width) *
        ((inducedSemisimpleCuspData M ρ hT).coeff
            (canonicalInducedEigenCoordinateForm M k ρ F
              (scale_covariant M k ρ F hF) hT) j n *
          Function.Periodic.qParam (inducedSemisimpleCuspData M ρ hT).width τ ^ n))
      ((inducedSemisimpleCuspData M ρ hT).component
        (canonicalInducedEigenCoordinateForm M k ρ F
          (scale_covariant M k ρ F hF) hT) j τ) := by
  obtain ⟨C, hbound⟩ := canonicalInducedEigenCoordinateForm_componentsExpBounded
    M k ρ F hF hgrowth hT
  exact (inducedSemisimpleCuspData M ρ hT).eventually_hasSum_component_of_componentsStrip
    (canonicalInducedEigenCoordinateForm_hasMonodromy M k ρ F
      (scale_covariant M k ρ F hF) hT)
    (fun q ↦ canonicalInducedEigenCoordinateForm_component_mdifferentiable M k ρ F
      (scale_covariant M k ρ F hF) hhol hT q)
    hbound j

/-- The actual gauge descended to the punctured disc is meromorphic. -/
theorem canonicalInducedEigenCoordinateForm_gauge_meromorphic
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : EigenbasisIndex (inducedTranslationEnd M ρ)) :
    MeromorphicAt
      (cuspFunction (inducedSemisimpleCuspData M ρ hT).width
        ((inducedSemisimpleCuspData M ρ hT).gauge
          (canonicalInducedEigenCoordinateForm M k ρ F
            (scale_covariant M k ρ F hF) hT) j)) 0 := by
  obtain ⟨C, hbound⟩ := canonicalInducedEigenCoordinateForm_componentsExpBounded
    M k ρ F hF hgrowth hT
  exact (inducedSemisimpleCuspData M ρ hT).meromorphicAt_cuspFunction_gauge_of_strip
    (canonicalInducedEigenCoordinateForm_hasMonodromy M k ρ F
      (scale_covariant M k ρ F hF) hT)
    (fun q ↦ canonicalInducedEigenCoordinateForm_component_mdifferentiable M k ρ F
      (scale_covariant M k ρ F hF) hhol hT q) j
    ((inducedSemisimpleCuspData M ρ hT).isExpBoundedOnStrip_gauge_of_components hbound j)

/-- Every `WithTop ℤ` order admits a finite Laurent twist below it. -/
private theorem exists_nat_neg_le_withTop (w : WithTop ℤ) :
    ∃ k : ℕ, ((-k : ℤ) : WithTop ℤ) ≤ w := by
  by_cases hw : w = ⊤
  · exact ⟨0, by simp [hw]⟩
  obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp hw
  cases n with
  | ofNat n => exact ⟨0, by simp⟩
  | negSucc n =>
      refine ⟨n + 1, ?_⟩
      norm_cast

/-- The finite Laurent twist has an actual locally uniformly convergent power-series
certificate on a disc at the cusp. -/
theorem canonicalInducedEigenCoordinateForm_exists_locallyUniform_twistedExpansion
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : EigenbasisIndex (inducedTranslationEnd M ρ)) :
    ∃ (twist : ℕ) (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ENNReal),
      HasFPowerSeriesOnBall
        (cuspFunction (inducedSemisimpleCuspData M ρ hT).width fun τ ↦
          Function.Periodic.qParam (inducedSemisimpleCuspData M ρ hT).width τ ^ twist *
            (inducedSemisimpleCuspData M ρ hT).gauge
              (canonicalInducedEigenCoordinateForm M k ρ F
                (scale_covariant M k ρ F hF) hT) j τ) p 0 r ∧
      UpperHalfPlane.laurentQExpansion (inducedSemisimpleCuspData M ρ hT).width
          ((inducedSemisimpleCuspData M ρ hT).gauge
            (canonicalInducedEigenCoordinateForm M k ρ F
              (scale_covariant M k ρ F hF) hT) j) =
        HahnSeries.single (-(twist : ℤ)) 1 *
          (UpperHalfPlane.qExpansion (inducedSemisimpleCuspData M ρ hT).width fun τ ↦
            Function.Periodic.qParam (inducedSemisimpleCuspData M ρ hT).width τ ^ twist *
              (inducedSemisimpleCuspData M ρ hT).gauge
                (canonicalInducedEigenCoordinateForm M k ρ F
                  (scale_covariant M k ρ F hF) hT) j τ : LaurentSeries ℂ) ∧
      TendstoLocallyUniformlyOn (fun n q ↦ p.partialSum n q)
        (cuspFunction (inducedSemisimpleCuspData M ρ hT).width fun τ ↦
          Function.Periodic.qParam (inducedSemisimpleCuspData M ρ hT).width τ ^ twist *
            (inducedSemisimpleCuspData M ρ hT).gauge
              (canonicalInducedEigenCoordinateForm M k ρ F
                (scale_covariant M k ρ F hF) hT) j τ)
        atTop (Metric.eball 0 r) := by
  let D := inducedSemisimpleCuspData M ρ hT
  let G := canonicalInducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) hT
  have hmero : MeromorphicAt (cuspFunction D.width (D.gauge G j)) 0 :=
    canonicalInducedEigenCoordinateForm_gauge_meromorphic M k ρ F hF hhol hgrowth hT j
  obtain ⟨twist, htwist⟩ :=
    exists_nat_neg_le_withTop (meromorphicOrderAt (cuspFunction D.width (D.gauge G j)) 0)
  obtain ⟨p, r, hp, hLaurent, hunif⟩ :=
    D.exists_locallyUniform_twistedExpansion j hmero htwist
  exact ⟨twist, p, r, hp, hLaurent, hunif⟩

/-- All actual eigen-components have one finite lower Laurent support bound. -/
theorem canonicalInducedEigenCoordinateForm_exists_common_lowerBound
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    ∃ N : ℤ, ∀ j n, n < N →
      (inducedSemisimpleCuspData M ρ hT).coeff
        (canonicalInducedEigenCoordinateForm M k ρ F hF hT) j n = 0 :=
  (inducedSemisimpleCuspData M ρ hT).exists_common_lowerBound
    (canonicalInducedEigenCoordinateForm M k ρ F hF hT)

/-! ### Linearity and injectivity of the actual induction construction -/

/-- Coinduction is additive in the original form. -/
theorem coinducedForm_add (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G)) :
    coinducedForm M k ρ (F + G)
        (by simpa only [scale_add] using covariant_add k _ _ _ _ hF hG) =
      coinducedForm M k ρ F hF + coinducedForm M k ρ G hG := by
  funext τ
  apply Subtype.ext
  funext g
  simp [coinducedForm_apply, scale_add, add_vslash]

/-- Coinduction is complex-linear in the original form. -/
theorem coinducedForm_smul (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (c : ℂ) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    coinducedForm M k ρ (c • F)
        (by simpa only [scale_smul] using covariant_smul k _ _ c _ hF) =
      c • coinducedForm M k ρ F hF := by
  funext τ
  apply Subtype.ext
  funext g
  simp [coinducedForm_apply, scale_smul, smul_vslash, smul_smul, mul_comm]

/-- The actual level-raising/coinduction construction is injective. -/
theorem coinducedForm_injective (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G))
    (h : coinducedForm M k ρ F hF = coinducedForm M k ρ G hG) : F = G := by
  apply scale_injective M
  funext τ
  have hτ := congrFun h τ
  have h₁ := congrArg (fun x : CoinducedCarrier M ρ ↦ x 1) hτ
  simpa [coinducedForm] using h₁

/-- The native induced construction is additive. -/
theorem inducedForm_add (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G)) :
    inducedForm M k ρ (F + G)
        (by simpa only [scale_add] using covariant_add k _ _ _ _ hF hG) =
      inducedForm M k ρ F hF + inducedForm M k ρ G hG := by
  classical
  funext τ
  change (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ (F + G) _ τ) =
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ F hF τ) +
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ G hG τ)
  rw [congrFun (coinducedForm_add M k ρ F G hF hG) τ, Pi.add_apply, map_add]

/-- The native induced construction is complex-linear. -/
theorem inducedForm_smul (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (c : ℂ) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    inducedForm M k ρ (c • F)
        (by simpa only [scale_smul] using covariant_smul k _ _ c _ hF) =
      c • inducedForm M k ρ F hF := by
  classical
  funext τ
  change (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ (c • F) _ τ) =
    c • (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ F hF τ)
  rw [congrFun (coinducedForm_smul M k ρ c F hF) τ, Pi.smul_apply, map_smul]

/-- The native induced construction is injective. -/
theorem inducedForm_injective (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G))
    (h : inducedForm M k ρ F hF = inducedForm M k ρ G hG) : F = G := by
  classical
  apply coinducedForm_injective M k ρ F G hF hG
  funext τ
  rw [← inducedForm_toCoinduced M k ρ F hF τ,
    ← inducedForm_toCoinduced M k ρ G hG τ, h]

end TauCeti.ScaledRepresentationInduction.Expansion
