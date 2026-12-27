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
import TauCeti.NumberTheory.ModularForms.QExpansion.Scale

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
@[simp]
theorem laurentQExpansion_scaledJMeromorphicFunction :
    laurentQExpansion (cuspDatumGamma0 n 1) (scaledJMeromorphicFunction n) =
      LaurentSeries.expand ℂ ⟨n, NeZero.pos n⟩
        (UpperHalfPlane.laurentQExpansion 1 ModularForm.j) := by
  rw [← UpperHalfPlane.laurentQExpansion_scaleGL_of_mul_eq (d := ⟨n, NeZero.pos n⟩) one_pos
    ModularForm.periodic_j_comp_ofComplex ModularForm.meromorphicAt_cuspFunction_j rfl,
    laurentQExpansion_apply, cuspDatumGamma0_width, cuspWidthGamma0_one]
  simp [cuspDatumGamma0_scaling, MeromorphicFunction.finitePart_of_eq_coe
    (scaledJMeromorphicFunction_ofQuotient_mk n _)]

/-- The second modular invariant `j(nτ)` has Laurent coefficients at infinity in every subfield
of the complex numbers. -/
theorem scaledJMeromorphicFunction_mem_coeffSubfield (K : Subfield ℂ) :
    scaledJMeromorphicFunction n ∈ coeffSubfield (cuspDatumGamma0 n 1) K := by
  have hj := jMeromorphicFunction_mem_coeffSubfield K
  rw [mem_coeffSubfield, ← LaurentSeries.mem_coeffSubfield,
    LaurentSeries.mem_coeffSubfield_iff_mem_coeffSubring] at hj ⊢
  rw [laurentQExpansion_jMeromorphicFunction] at hj
  rw [laurentQExpansion_scaledJMeromorphicFunction]
  exact (LaurentSeries.expand_mem_coeffSubring_iff _).mpr hj

end TauCeti.ModularGroup
