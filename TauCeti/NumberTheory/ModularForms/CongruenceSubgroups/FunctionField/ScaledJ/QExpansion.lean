/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.ScaledJ.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
public import TauCeti.RingTheory.LaurentSeries.Ramified
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine

/-!
# The Laurent expansion of the second modular invariant at infinity

At the cusp at infinity of the compactified Γ₀(n) curve, the Laurent expansion of the
function `j(nτ)` is the expansion of `j` with the parameter `q` replaced by `q ^ n`. Since `j`
has integer coefficients, so does `j(nτ)`: it has Laurent coefficients in every subfield of the
complex numbers.
-/

public noncomputable section

open Matrix.GeneralLinearGroup
open CongruenceSubgroup Subgroup.CompactifiedQuotient UpperHalfPlane
open TauCeti.RiemannSurface
open scoped MatrixGroups

namespace TauCeti.ModularGroup

variable (n : ℕ) [NeZero n]

/-- At infinity, the second modular invariant `j(nτ)` substitutes the `n`-th power of the
parameter in the Laurent expansion of the modular invariant. -/
theorem laurentQExpansion_scaledJMeromorphicFunction :
    laurentQExpansion (cuspDatumGamma0 n 1) (scaledJMeromorphicFunction n) =
      LaurentSeries.expand ℂ ⟨n, NeZero.pos n⟩
        (UpperHalfPlane.laurentQExpansion 1 ModularForm.j) := by
  let c : {x : ℝ // 0 < x} := ⟨n, Nat.cast_pos.mpr (NeZero.pos n)⟩
  have hs (τ : ℍ) : scaleGL n • τ = c • τ := by
    apply _root_.UpperHalfPlane.ext
    simp [coe_scaleGL_smul, _root_.UpperHalfPlane.coe_pos_real_smul, Complex.real_smul, c]
  have hper := UpperHalfPlane.periodic_pos_real_smul_comp_ofComplex
    ModularForm.periodic_j_comp_ofComplex c
  have hmer := UpperHalfPlane.meromorphicAt_cuspFunction_pos_real_smul one_pos c
    ModularForm.meromorphicAt_cuspFunction_j
  have he := UpperHalfPlane.laurentQExpansion_pnat_mul hper hmer (⟨n, NeZero.pos n⟩ : ℕ+)
  rw [UpperHalfPlane.laurentQExpansion_pos_real_smul one_pos c
    ModularForm.meromorphicAt_cuspFunction_j] at he
  convert he using 1
  rw [laurentQExpansion_apply, cuspDatumGamma0_width, cuspWidthGamma0_one]
  have hc : (n : ℝ) * (c : ℝ)⁻¹ = 1 := by
    simp [c, (NeZero.ne n)]
  simp [hc, cuspDatumGamma0_scaling, MeromorphicFunction.finitePart_of_eq_coe
    (scaledJMeromorphicFunction_ofQuotient_mk n _), hs]

/-- The second modular invariant `j(nτ)` has Laurent coefficients at infinity in every subfield
of the complex numbers. -/
theorem scaledJMeromorphicFunction_mem_coeffSubfield (K : Subfield ℂ) :
    scaledJMeromorphicFunction n ∈ coeffSubfield (cuspDatumGamma0 n 1) K := by
  refine (mem_coeffSubfield _).mpr fun i ↦ ?_
  rw [laurentQExpansion_scaledJMeromorphicFunction]
  set d : ℕ+ := ⟨n, NeZero.pos n⟩
  by_cases hi : (d : ℤ) ∣ i
  · obtain ⟨m, rfl⟩ := hi
    obtain ⟨z, hz⟩ := ModularForm.exists_laurentQExpansion_j_coeff_eq_intCast m
    rw [LaurentSeries.coeff_expand_mul, hz]
    exact intCast_mem K z
  · rw [LaurentSeries.coeff_expand_of_not_dvd d _ hi]
    exact K.zero_mem

end TauCeti.ModularGroup
