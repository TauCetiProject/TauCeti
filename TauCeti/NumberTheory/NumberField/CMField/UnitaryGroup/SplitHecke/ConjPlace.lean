/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Adjoint
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.CentralScalar

/-!
# Duality of the split Hecke operators at a place and at its conjugate

Let `w` be a split finite place of a CM field `E` (`conj w ≠ w`), `ρ` a representation of the
finite adelic unitary group `G_f` of rank `n`, and `T_{w,j}` its Hecke operators at `w`
(`Representation.splitHeckeOperator`). On vectors spherical at `w`, the operator `T_{conj w, j}` is
the operator of the inverse double coset `K η_j⁻¹ K` at `w`
(`Representation.splitHeckeOperator_conjPlace_apply`), and `K η_j⁻¹ K = η_n⁻¹ K η_{n-j} K` with
`η_n` central, so that `T_{w,n}` acts as `ι_w(η_n)`
(`Representation.splitHeckeOperator_apply_of_le`). This gives the inversion formula
`T_{conj w, j} = T_{w,n}⁻¹ T_{w,n-j}`, in the form `T_{w,n} T_{conj w, j} = T_{w,n-j}`, which needs
no inverse.

## Main results

* `Representation.splitHeckeOperator_conjPlace_apply_eq_inv`:
  `T_{conj w, j} = ρ(ι_w(η_n))⁻¹ T_{w,n-j}`.
* `Representation.splitHeckeOperator_apply_conjPlace_apply`: `T_{w,n} T_{conj w, j} = T_{w,n-j}`.

## Attribution

Adapted from `New.Selmer.coeff_zero_mul_coeff_star` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn
open Matrix NumberField.IsCMField TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {v : W}

/-- **Inversion of the Hecke operators at `conj w`.** On vectors spherical at `w`,
`T_{conj w, j} = ρ(ι_w(η_n))⁻¹ ∘ T_{w, n-j}`, where `η_n = diag(π, …, π)` for the image `π` of a
uniformizer `ϖ` of `E_w`. -/
theorem splitHeckeOperator_conjPlace_apply_eq_inv {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (hv : v ∈ ρ.splitSphericalVectors w hw)
    (j : ℕ) :
    ρ.splitHeckeOperator w.conjPlace (conjPlace_conjPlace_ne hw) j v =
      ρ (ofSplitPlace E (Fin n) w hw (minusculeDiag π n n))⁻¹
        (ρ.splitHeckeOperator w hw (n - j) v) := by
  rw [splitHeckeOperator_conjPlace_apply hw hϖ hπ j hv, splitHeckeOperator_eq hw ρ hϖ hπ,
    ← map_inv]
  exact doubleCosetOperator_inv_minusculeDiag_apply _ π j
    ((mem_splitSphericalVectors_iff_mem_weightSpace hw).1 hv)

/-- **`T_{w,n} ∘ T_{conj w, j} = T_{w, n-j}`** on vectors spherical at `w`. -/
theorem splitHeckeOperator_apply_conjPlace_apply (hv : v ∈ ρ.splitSphericalVectors w hw)
    (j : ℕ) :
    ρ.splitHeckeOperator w hw n
        (ρ.splitHeckeOperator w.conjPlace (conjPlace_conjPlace_ne hw) j v) =
      ρ.splitHeckeOperator w hw (n - j) v := by
  have hw' := conjPlace_conjPlace_ne hw
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers E)
  let π := Units.mk0 (algebraMap _ (w.adicCompletion E) ϖ)
    ((IsFractionRing.injective _ _).ne hϖ.ne_zero)
  have hx : ρ.splitHeckeOperator w.conjPlace hw' j v ∈ ρ.splitSphericalVectors w hw := by
    rw [← splitSphericalVectors_conjPlace hw hw']
    exact splitHeckeOperator_apply_mem_splitSphericalVectors hw'
      (by rwa [splitSphericalVectors_conjPlace hw hw']) j
  rw [splitHeckeOperator_apply_of_le hϖ (π := π) rfl le_rfl hx,
    splitHeckeOperator_conjPlace_apply_eq_inv hw hϖ (π := π) rfl hv, minusculeDiag_of_le π le_rfl,
    ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

end Representation
