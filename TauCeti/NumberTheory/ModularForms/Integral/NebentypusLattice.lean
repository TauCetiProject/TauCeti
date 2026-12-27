/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.NumberTheory.ModularForms.Integral.Hecke.Pairing

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientFormula
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.RingTheory.MvPowerSeries.BaseChange

/-!
# The coefficient-integral cusp lattice with nebentypus

For a subring `R` of a coefficient field `K ⊆ ℂ`, the `q`-integral cusp forms of a fixed
weight and nebentypus are the forms in `charDefinedOver` whose coefficients at infinity
lie in `R`. Finitely many Sturm coefficients detect a cusp form, so this submodule is finite
over a Noetherian `R` and free over a PID. If `K` is the fraction field of `R`, the submodule
spans the coefficient-rational space: the Fourier coefficient module is finitely generated
over `ℤ`, so a single denominator suffices for all coefficients of each form.

The integral character values and the divisor-sum formula give stability under all
classical Hecke operators, including those at primes dividing the level. Reduction modulo
a principal ideal, including the maximal ideal of a DVR, embeds the reduced lattice into
formal Fourier series.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*,
  Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §2.6 and Proposition 2.7.
-/

public noncomputable section

open CongruenceSubgroup HeckeRing.GL2 Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Pointwise TensorProduct

namespace TauCeti.CuspForm

variable {N : ℕ} {K : IntermediateField ℚ ℂ} {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}

variable (R : Subring K)

/-- The coefficient-integral cusp forms of character `χ`, as an `R`-submodule of the
coefficient-rational cusp space. Only the expansion at infinity enters the definition. -/
def charIntegral (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) : Submodule R (charDefinedOver K k χ) :=
  ⨅ n, (⊥ : Subalgebra R K).toSubmodule.comap
    ((qExpansionCoeffCharDefinedOverₗ n).restrictScalars R)

/-- An element belongs to the coefficient-integral lattice exactly when all its Fourier
coefficients belong to the coefficient ring. -/
@[simp]
theorem mem_charIntegral_iff {f : charDefinedOver K k χ} :
    f ∈ charIntegral R k χ ↔ ∀ n, qExpansionCoeffCharDefinedOverₗ n f ∈ R := by
  simp only [charIntegral, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.restrictScalars_apply, Subalgebra.mem_toSubmodule, Subalgebra.mem_bot_subring]

/-- The Fourier coefficients of a form in the integral lattice, valued in `R`. -/
def qExpansionCoeffCharIntegralₗ (n : ℕ) : charIntegral R k χ →ₗ[R] R :=
  LinearMap.restrictScalarsRange (charIntegral R k χ).subtype (Algebra.linearMap R K)
    R.subtype_injective (qExpansionCoeffCharDefinedOverₗ n)
    fun f ↦ ⟨⟨_, (mem_charIntegral_iff R).mp f.property n⟩, rfl⟩

/-- The coefficient over `R` maps to the coefficient over `K`. -/
@[simp]
theorem coe_qExpansionCoeffCharIntegralₗ_apply (n : ℕ) (f : charIntegral R k χ) :
    ((qExpansionCoeffCharIntegralₗ R n f : R) : K) = qExpansionCoeffCharDefinedOverₗ n f.val := by
  unfold qExpansionCoeffCharIntegralₗ
  exact LinearMap.restrictScalarsRange_apply (charIntegral R k χ).subtype
    (Algebra.linearMap R K) R.subtype_injective _ _ f

/-- The constant coefficient of an integral cusp form vanishes in the coefficient ring. -/
@[simp]
theorem qExpansionCoeffCharIntegralₗ_zero (f : charIntegral R k χ) :
    qExpansionCoeffCharIntegralₗ R 0 f = 0 := by
  apply Subtype.ext
  simp only [coe_qExpansionCoeffCharIntegralₗ_apply, qExpansionCoeffCharDefinedOverₗ_zero,
    ZeroMemClass.coe_zero]

/-- The integral Fourier coefficients at infinity determine an integral cusp form. -/
theorem charIntegral_ext {f g : charIntegral R k χ}
    (h : ∀ n, qExpansionCoeffCharIntegralₗ R n f = qExpansionCoeffCharIntegralₗ R n g) :
    f = g := by
  apply Subtype.ext
  exact charDefinedOver_ext fun n ↦ by simpa using congrArg ((↑) : R → K) (h n)

section Lattice

variable [NeZero N]

/-- Over a Noetherian coefficient ring the integral cusp module is finite. -/
instance finite_charIntegral [IsNoetherianRing R] : Module.Finite R (charIntegral R k χ) := by
  let c : charIntegral R k χ →ₗ[R] Fin
      (ModularForm.sturmBound ((Gamma1 N).map (mapGL ℝ)) k) → R :=
    LinearMap.pi fun i ↦ qExpansionCoeffCharIntegralₗ R (i.val + 1)
  apply Module.Finite.of_injective c
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  apply CuspForm.sturmCoeffsₗ_injective
  funext i
  have hi := congrArg (fun a ↦ ((a i : R) : K) : _ → ℂ) h
  simpa [c, strictWidthInfty_Gamma1] using hi

/-- Over a principal ideal domain the integral cusp module is free. -/
instance free_charIntegral [IsPrincipalIdealRing R] : Module.Free R (charIntegral R k χ) := by
  have : FaithfulSMul R K :=
    (faithfulSMul_iff_algebraMap_injective R K).mpr R.subtype_injective
  have : Module.IsTorsionFree R (charDefinedOver K k χ) :=
    Module.IsTorsionFree.trans_faithfulSMul R K _
  exact Module.free_of_finite_type_torsion_free' (R := R) (M := charIntegral R k χ)

/-- For a form defined over the fraction field, a single nonzero denominator clears every
Fourier coefficient. -/
theorem exists_ne_zero_smul_mem_charIntegral [IsFractionRing R K] (f : charDefinedOver K k χ) :
    ∃ r : R, r ≠ 0 ∧ r • f ∈ charIntegral R k χ := by
  let g := Submodule.inclusion charDefinedOver_le_definedOver f
  obtain ⟨r, hr, hclear⟩ := exists_ne_zero_smul_qExpansionCoeffDefinedOverₗ_mem R g
  refine ⟨r, hr, (mem_charIntegral_iff R).mpr fun n ↦ ?_⟩
  have hc : qExpansionCoeffCharDefinedOverₗ n f = qExpansionCoeffDefinedOverₗ n g := by
    apply Subtype.ext
    simp only [coe_qExpansionCoeffCharDefinedOverₗ_apply, coe_qExpansionCoeffDefinedOverₗ_apply,
      g, Submodule.coe_inclusion]
  rw [LinearMap.map_smul_of_tower, hc]
  exact hclear n

/-- The integral cusp lattice spans the coefficient-rational cusp space over the fraction
field. -/
theorem span_charIntegral_eq_top [IsFractionRing R K] :
    Submodule.span K (charIntegral R k χ : Set (charDefinedOver K k χ)) = ⊤ := by
  refine (Submodule.span_eq_top_iff_forall_exists_smul_mem (nonZeroDivisors R)).mpr fun f ↦ ?_
  obtain ⟨r, hr, hrf⟩ := exists_ne_zero_smul_mem_charIntegral R f
  exact ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr, hrf⟩

/-- Over a Noetherian coefficient ring the coefficient-integral submodule is a full lattice
in the rational cusp space over its fraction field. -/
instance isFullLattice_charIntegral [IsNoetherianRing R] [IsFractionRing R K] :
    (charIntegral R k χ).IsFullLattice K where
  toIsLattice := Submodule.IsLattice.of_fg K (Module.Finite.iff_fg.mp inferInstance)
  span_eq_top := span_charIntegral_eq_top R

end Lattice

/-- Membership in the integral lattice can be tested on the complex expansion at infinity
by viewing the coefficient ring as a subring of `ℂ`. -/
theorem mem_charIntegral_iff_qExpansion_coeff_mem {f : charDefinedOver K k χ} :
    f ∈ charIntegral R k χ ↔ ∀ n, (qExpansion 1 f.val).coeff n ∈ R.map K.subtype := by
  rw [mem_charIntegral_iff R]
  refine forall_congr' fun n ↦ ?_
  rw [← coe_qExpansionCoeffCharDefinedOverₗ_apply]
  exact K.subtype_injective.mem_set_image.symm

section Hecke

variable [NeZero N]

/-- Every `T_n` preserves the integral cusp lattice when the character has values in the
coefficient ring. At a prime dividing the level this is the usual bad-prime operator. -/
theorem heckeTCharDefinedOver_mem_charIntegral
    (hχ : ∀ u, (χ u : ℂ) ∈ R.map K.subtype) (n : ℕ)
    {f : charDefinedOver K k χ} (hf : f ∈ charIntegral R k χ) :
    heckeTCharDefinedOver K k χ n f ∈ charIntegral R k χ := by
  obtain rfl | hn := eq_or_ne n 0
  · simpa using hf
  refine (mem_charIntegral_iff_qExpansion_coeff_mem R).mpr fun m ↦ ?_
  by_cases hk : k ≤ 0
  · rw [_root_.CuspForm.qExpansion_eq_zero_of_weight_nonpos hk, map_zero]
    exact zero_mem _
  rw [coe_heckeTCharDefinedOver_apply,
    qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0 hn]
  have hχ' (d : ℕ) : (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) d ∈ R.map K.subtype :=
    MulChar.apply_mem_of_forall_unit _ _ (by simpa only [MulChar.ofUnitHom_coe] using hχ) _
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
  simp only [hj, zpow_natCast, coe_charDefinedOverInclusion_apply]
  exact sum_mem fun d _ ↦ mul_mem (mul_mem (hχ' d) (pow_mem (natCast_mem _ d) j))
    ((mem_charIntegral_iff_qExpansion_coeff_mem R).mp hf _)

/-- The restriction of `T_n` to the coefficient-integral cusp lattice.
At index `0` it is the identity. -/
def heckeTCharIntegral (hχ : ∀ u, (χ u : ℂ) ∈ R.map K.subtype) (n : ℕ) :
    Module.End R (charIntegral R k χ) :=
  ((heckeTCharDefinedOver K k χ n).restrictScalars R).restrict fun _ hf ↦
    heckeTCharDefinedOver_mem_charIntegral R hχ n hf

/-- Inclusion into the rational cusp space intertwines the integral and rational Hecke actions. -/
@[simp]
theorem coe_heckeTCharIntegral_apply
    (hχ : ∀ u, (χ u : ℂ) ∈ R.map K.subtype) (n : ℕ) (f : charIntegral R k χ) :
    (heckeTCharIntegral R hχ n f : charDefinedOver K k χ) =
      heckeTCharDefinedOver K k χ n f.val :=
  (rfl)

/-- The integral Hecke operator at index `0` is the identity. -/
@[simp]
theorem heckeTCharIntegral_zero (hχ : ∀ u, (χ u : ℂ) ∈ R.map K.subtype) :
    heckeTCharIntegral (k := k) R hχ 0 = 1 := by
  unfold heckeTCharIntegral
  apply LinearMap.restrict_eq_one_of_forall_apply_eq
  intro f _
  simp only [LinearMap.restrictScalars_apply, heckeTCharDefinedOver_zero, one_apply_eq_self]

/-- The integral Hecke operator at index `1` is the identity. -/
@[simp]
theorem heckeTCharIntegral_one (hχ : ∀ u, (χ u : ℂ) ∈ R.map K.subtype) :
    heckeTCharIntegral (k := k) R hχ 1 = 1 := by
  unfold heckeTCharIntegral
  apply LinearMap.restrict_eq_one_of_forall_apply_eq
  intro f _
  simp only [LinearMap.restrictScalars_apply, heckeTCharDefinedOver_one, one_apply_eq_self]

/-- For coprime indices `m` and `n`, the `m`-th coefficient of `T_n f` is the
`(m * n)`-th coefficient of `f`. -/
theorem qExpansionCoeffCharIntegralₗ_heckeTCharIntegral_of_coprime
    (hχ : ∀ u, (χ u : ℂ) ∈ R.map K.subtype) {m n : ℕ} (hn : n ≠ 0) (hmn : m.Coprime n)
    (f : charIntegral R k χ) :
    qExpansionCoeffCharIntegralₗ R m (heckeTCharIntegral R hχ n f) =
      qExpansionCoeffCharIntegralₗ R (m * n) f := by
  apply Subtype.ext
  apply Subtype.ext
  simpa only [coe_qExpansionCoeffCharIntegralₗ_apply, coe_qExpansionCoeffCharDefinedOverₗ_apply,
    coe_heckeTCharIntegral_apply, coe_heckeTCharDefinedOver_apply,
    coe_charDefinedOverInclusion_apply] using
    qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_of_coprime hn
      (charDefinedOverInclusion K k χ f.val) hmn

/-- The first integral coefficient of `T_n f` is the `n`-th coefficient of `f` for `n ≠ 0`. -/
theorem qExpansionCoeffCharIntegralₗ_one_heckeTCharIntegral
    (hχ : ∀ u, (χ u : ℂ) ∈ R.map K.subtype) {n : ℕ} (hn : n ≠ 0) (f : charIntegral R k χ) :
    qExpansionCoeffCharIntegralₗ R 1 (heckeTCharIntegral R hχ n f) =
      qExpansionCoeffCharIntegralₗ R n f := by
  simpa only [one_mul] using
    qExpansionCoeffCharIntegralₗ_heckeTCharIntegral_of_coprime R hχ hn (Nat.coprime_one_left n) f

/-- The integral Hecke endomorphisms commute pairwise. -/
theorem commute_heckeTCharIntegral
    (hχ : ∀ u, (χ u : ℂ) ∈ R.map K.subtype) (m n : ℕ) :
    Commute (heckeTCharIntegral (k := k) R hχ m) (heckeTCharIntegral R hχ n) := by
  have hmem := heckeTCharDefinedOver_mem_charDefinedOverHeckeAlgebra K k χ
  have h : Commute (heckeTCharDefinedOver K k χ m) (heckeTCharDefinedOver K k χ n) :=
    setLike_mul_comm (hmem m) (hmem n)
  have hR : Commute ((heckeTCharDefinedOver K k χ m).restrictScalars R)
      ((heckeTCharDefinedOver K k χ n).restrictScalars R) := by
    simpa only [Module.End.restrictScalarsRingHom_apply] using
      h.map (Module.End.restrictScalarsRingHom R K (charDefinedOver K k χ))
  exact LinearMap.restrict_commute hR _ _

end Hecke

section Reduction

open IsLocalRing

/-- The Fourier series of an integral cusp form with coefficients in the coefficient ring. -/
private def qExpansionCharIntegralₗ : charIntegral R k χ →ₗ[R] PowerSeries R :=
  LinearMap.pi fun d : Unit →₀ ℕ ↦ qExpansionCoeffCharIntegralₗ R (d ())

/-- The coefficient map to power series over an `R`-algebra, extended linearly to the
base-changed cusp lattice. For the residue field this realizes the classical reduction
as an image in formal power series. -/
def qExpansionCharBaseChangeₗ (A : Type*) [CommSemiring A] [Algebra R A] :
    A ⊗[R] charIntegral R k χ →ₗ[A] PowerSeries A :=
  (MvPowerSeries.baseChange Unit R A).toLinearMap.comp ((qExpansionCharIntegralₗ R).baseChange A)

/-- The coefficients of a pure tensor are the images of the integral coefficients multiplied
by the tensor's scalar. -/
@[simp]
theorem coeff_qExpansionCharBaseChangeₗ_tmul {A : Type*} [CommSemiring A] [Algebra R A]
    (a : A) (f : charIntegral R k χ) (n : ℕ) :
    (qExpansionCharBaseChangeₗ R A (a ⊗ₜ[R] f)).coeff n =
      a * algebraMap R A (qExpansionCoeffCharIntegralₗ R n f) := by
  have hcoeff : MvPowerSeries.coeff (Finsupp.single () n) (qExpansionCharIntegralₗ R f) =
      qExpansionCoeffCharIntegralₗ R n f := by
    -- Extracting a coefficient from the series is evaluation of the underlying function.
    exact (LinearMap.pi_apply (fun d : Unit →₀ ℕ ↦ qExpansionCoeffCharIntegralₗ R (d ()))
      f (Finsupp.single () n)).trans (by rw [Finsupp.single_eq_same])
  rw [qExpansionCharBaseChangeₗ, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    AlgHom.toLinearMap_apply, ← PowerSeries.coeff_coeToMvPowerSeries,
    MvPowerSeries.coeff_baseChange_tmul, hcoeff]

/-- The Fourier series of a base-changed integral cusp form has zero constant coefficient. -/
@[simp]
theorem constantCoeff_qExpansionCharBaseChangeₗ {A : Type*} [CommSemiring A] [Algebra R A]
    (x : A ⊗[R] charIntegral R k χ) :
    PowerSeries.constantCoeff (qExpansionCharBaseChangeₗ R A x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul a f => simp

/-- Extending scalars on the cusp lattice maps its Fourier series coefficientwise. -/
theorem map_qExpansionCharBaseChangeₗ {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (f : A ⊗[R] charIntegral R k χ) :
    PowerSeries.map (φ : A →+* B) (qExpansionCharBaseChangeₗ R A f) =
      qExpansionCharBaseChangeₗ R B (TensorProduct.map φ.toLinearMap LinearMap.id f) := by
  induction f using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
    ext n
    simp [φ.commutes]

/-- Divisibility of an integral form by a scalar in the cusp lattice is equivalent
to divisibility of all its coefficients by that scalar in the coefficient ring. -/
theorem mem_smul_top_charIntegral_iff (f : charIntegral R k χ) {r : R} :
    f ∈ r • (⊤ : Submodule R (charIntegral R k χ)) ↔
      ∀ n, r ∣ qExpansionCoeffCharIntegralₗ R n f := by
  rw [Submodule.mem_smul_top_iff_exists]
  refine ⟨fun ⟨g, h⟩ n ↦ ⟨qExpansionCoeffCharIntegralₗ R n g, by
    rw [← h, map_smul, smul_eq_mul]⟩, fun h ↦ ?_⟩
  obtain rfl | hr := eq_or_ne r 0
  · have hf : f = 0 := charIntegral_ext R fun n ↦ by simpa using h n
    exact ⟨0, by simp [hf]⟩
  have hrK : (r : K) ≠ 0 := by exact_mod_cast hr
  let g : charDefinedOver K k χ := (r : K)⁻¹ • f.val
  have hg : g ∈ charIntegral R k χ := (mem_charIntegral_iff R).mpr fun n ↦ by
    obtain ⟨a, ha⟩ := h n
    have hc := congrArg (fun x : R ↦ (x : K)) ha
    rw [coe_qExpansionCoeffCharIntegralₗ_apply, Subring.coe_mul] at hc
    dsimp only [g]
    rw [map_smul, smul_eq_mul, hc, ← mul_assoc, inv_mul_cancel₀ hrK, one_mul]
    exact a.property
  exact ⟨⟨g, hg⟩, Subtype.ext (smul_inv_smul₀ hrK f.val)⟩

/-- Reduction modulo a principal ideal embeds the quotient tensor of the cusp lattice
into formal power series over the quotient ring. -/
theorem qExpansionCharBaseChangeₗ_injective_quotient (I : Ideal R) [I.IsPrincipal] :
    Function.Injective (qExpansionCharBaseChangeₗ (k := k) (χ := χ) R (R ⧸ I)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨f, rfl⟩ := TensorProduct.exists_one_tmul_eq (M := charIntegral R k χ) I x
  have hdvd (n : ℕ) : Submodule.IsPrincipal.generator I ∣ qExpansionCoeffCharIntegralₗ R n f := by
    apply (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
    have hc := congrArg (PowerSeries.coeff n) hx
    simpa only [coeff_qExpansionCharBaseChangeₗ_tmul, one_mul, map_zero,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] using hc
  rw [← Ideal.span_singleton_generator I]
  exact (TensorProduct.one_tmul_eq_zero_iff_exists_smul_eq _ f).mpr
    (Submodule.mem_smul_top_iff_exists.mp ((mem_smul_top_charIntegral_iff R f).mpr hdvd))

/-- Over a local coefficient ring with principal maximal ideal, the residue-field tensor
of the cusp lattice embeds into formal power series by coefficient reduction. -/
theorem qExpansionCharBaseChangeₗ_injective_residueField [IsLocalRing R]
    [(maximalIdeal R).IsPrincipal] :
    Function.Injective (qExpansionCharBaseChangeₗ (k := k) (χ := χ) R (ResidueField R)) :=
  qExpansionCharBaseChangeₗ_injective_quotient R (maximalIdeal R)

end Reduction

end TauCeti.CuspForm
