/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
public import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField
public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.Spans.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Basic
import TauCeti.NumberTheory.ModularForms.WeakForm.FunctionField

/-!
# The congruence span `M₂N` inside the function field of `X(2 N)`

Each generator of the congruence span `M₂N` (`TauCeti.ModularForm.congruenceSpan N`) is a
weight-zero weak form on `Γ(2 N)`, so it descends to a meromorphic function on the compactified
modular curve `X(2 N)` (`TauCeti.IsWeakForm.meromorphicFunction`) with the same Laurent expansion
at the cusp `∞` of width `2 N`, read in the identity scaling. Its coefficients are rational, so
it lies in the subfield `Subgroup.CompactifiedQuotient.coeffSubfield D (algebraMap ℚ ℂ).fieldRange`
of the function field, where `D` is the cusp datum at `∞`: the functions whose expansion at `D` has
coefficients in the copy of `ℚ` in `ℂ`. The image of this subfield under the Laurent expansion is
a field containing the expansion of `λ`, hence `ℚ(λ)`, and the expansions of all generators. So it
contains `M₂N`.

## Main results

* `TauCeti.ModularForm.mem_map_coeffSubfield_of_mem_congruenceSpan`: every element of `M₂N` is
  the Laurent expansion at `∞` of a meromorphic function on `X(2 N)` with rational expansion.
-/

public noncomputable section

open UpperHalfPlane Subgroup.CompactifiedQuotient TauCeti.RiemannSurface OnePoint
open scoped MatrixGroups

namespace TauCeti.ModularForm

variable {N : ℕ+}

/-- **`M₂N` lies in the function field of `X(2 N)`.** Every element of the congruence span is the
Laurent expansion at the cusp `∞` of width `2 N`, in the identity scaling, of a meromorphic
function on the compactified modular curve `X(2 N)` whose expansion has rational coefficients. -/
theorem mem_map_coeffSubfield_of_mem_congruenceSpan {x : LaurentSeries ℂ}
    (hx : x ∈ congruenceSpan N) :
    x ∈ (coeffSubfield (cuspDatumInftyGamma (2 * (N : ℕ))) (algebraMap ℚ ℂ).fieldRange).map
      (laurentQExpansion (cuspDatumInftyGamma (2 * (N : ℕ))) :
        MeromorphicFunction ((CongruenceSubgroup.Gamma (2 * (N : ℕ))).map
          sl2zToPSL2R).CompactifiedQuotient →+* LaurentSeries ℂ) := by
  set D := cuspDatumInftyGamma (2 * (N : ℕ))
  set S := (coeffSubfield D (algebraMap ℚ ℂ).fieldRange).map
    (laurentQExpansion D : MeromorphicFunction ((CongruenceSubgroup.Gamma (2 * (N : ℕ))).map
      sl2zToPSL2R).CompactifiedQuotient →+* LaurentSeries ℂ)
  have hgen (f : ℍ → ℂ) (hf : IsCongruenceGenerator N f) :
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f ∈ S := by
    have hexp : laurentQExpansion D hf.isWeakForm.meromorphicFunction =
        TauCeti.UpperHalfPlane.laurentQExpansion (2 * N) f := by
      rw [laurentQExpansion_cuspDatumInftyGamma]
      push_cast
      congr 1
      funext τ
      exact hf.isWeakForm.finitePart_meromorphicFunction_ofQuotient_mk τ
    refine Subfield.mem_map.mpr
      ⟨hf.isWeakForm.meromorphicFunction, (mem_coeffSubfield D).mpr fun n ↦ ?_, hexp⟩
    rw [hexp]
    exact RingHom.mem_fieldRange.mpr (RingHom.mem_range.mp (hf.coeff_mem_range n))
  have hlam : lambdaField N ≤ S :=
    lambdaField_le_iff.mpr (hgen _ (isCongruenceGenerator_modularLambda N))
  let K : IntermediateField (lambdaField N) (LaurentSeries ℂ) :=
    S.toIntermediateField fun c ↦ by
      rw [Subfield.algebraMap_ofSubfield, Subfield.subtype_apply]
      exact hlam c.property
  have hmem {y : LaurentSeries ℂ} : y ∈ K.toSubalgebra.toSubmodule ↔ y ∈ S := by
    rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra, ← SetLike.mem_coe,
      Subfield.coe_toIntermediateField, SetLike.mem_coe]
  exact hmem.mp <| congruenceSpan_le_iff.mpr (fun f hf ↦ hmem.mpr (hgen f hf)) hx

end TauCeti.ModularForm
