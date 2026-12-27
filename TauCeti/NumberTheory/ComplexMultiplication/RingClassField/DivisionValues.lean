/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.ComplexMultiplication
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.Generators

/-!
# Division values at the exceptional CM points

At `τ_(-4) = i` and `τ_(-3) = (3 + √(-3)) / 2`, all Fricke functions vanish. To generate the
field of holomorphic modular-function values one instead uses the regularized products
`f_a f_b / (j - 1728)` at the first point and `f_a f_b² / j` at the second. These products are
interpreted by their holomorphic continuations, not by division of their values.

Together with `TauCeti.modularFunctionValueField_eq_adjoin_insert_frickeFunction`, the two
equalities here express modular value fields using finite families of division values at the
exceptional invariants. Their comparison with class fields can consequently be checked on
these explicit generators.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Chapter II, §5.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, §6.1.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite OnePoint Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface IntermediateField TauCeti.BinaryQuadraticForm

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-- At the Gaussian CM point, the regularized pair values generate the field of values of
level-`N` arithmetic modular functions without poles on the upper half-plane. This holds over
every subfield of `ℂ`, since the elliptic invariant is the rational integer `1728`. -/
theorem modularFunctionValueField_cmPoint_neg_four_eq_adjoin (k : Subfield ℂ) :
    modularFunctionValueField N (cmPoint (-4) (by decide)) k =
      adjoin k (Set.range fun ab : (Fin 2 → ZMod N) × (Fin 2 → ZMod N) ↦
        frickePairFunction ab.1 ab.2 (cmPoint (-4) (by decide))) := by
  apply le_antisymm
  · apply modularFunctionValueField_le_iff.mpr
    intro F hF z hz
    let L := adjoin k (Set.range fun ab : (Fin 2 → ZMod N) × (Fin 2 → ZMod N) ↦
      frickePairFunction ab.1 ab.2 (cmPoint (-4) (by decide)))
    obtain ⟨w, hw⟩ := (IsAlgClosed.mem_range_algebraMap_iff_fixed (K := L) z).mpr fun σ ↦ by
      have h := unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickePairFunction
        (N := N) (cmPoint_quadratic (by decide : (-4 : ℤ) < 0) (by decide))
        ((ModularForm.j_eq_1728_iff _).mp j_cmPoint_neg_four)
        (σ := σ.toRingEquiv.toRingHom) (M := 1)
        (fun a b _ _ ↦ by simpa using σ.commutes ⟨_, subset_adjoin k _ ⟨(a, b), rfl⟩⟩)
        hF hz
      simpa [hz] using h.symm
    exact hw ▸ w.property
  · apply adjoin_le_iff.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact mem_modularFunctionValueField k (frickePairModularFunction a b) (by simp) (by simp)

/-- At the Eisenstein CM point, the regularized values `f_a f_b² / j` generate the field of
values of level-`N` arithmetic modular functions without poles on the upper half-plane. This
holds over every subfield of `ℂ`, since the elliptic invariant is zero. -/
theorem modularFunctionValueField_cmPoint_neg_three_eq_adjoin (k : Subfield ℂ) :
    modularFunctionValueField N (cmPoint (-3) (by decide)) k =
      adjoin k (Set.range fun ab : (Fin 2 → ZMod N) × (Fin 2 → ZMod N) ↦
        frickeTripleFunction ab.1 ab.2 ab.2 (cmPoint (-3) (by decide))) := by
  apply le_antisymm
  · apply modularFunctionValueField_le_iff.mpr
    intro F hF z hz
    let L := adjoin k (Set.range fun ab : (Fin 2 → ZMod N) × (Fin 2 → ZMod N) ↦
      frickeTripleFunction ab.1 ab.2 ab.2 (cmPoint (-3) (by decide)))
    obtain ⟨w, hw⟩ := (IsAlgClosed.mem_range_algebraMap_iff_fixed (K := L) z).mpr fun σ ↦ by
      have h := unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeTripleFunction
        (N := N) (cmPoint_quadratic (by decide : (-3 : ℤ) < 0) (by decide))
        ((ModularForm.j_eq_zero_iff _).mp j_cmPoint_neg_three)
        (σ := σ.toRingEquiv.toRingHom) (M := 1)
        (fun a b _ _ ↦ by simpa using σ.commutes ⟨_, subset_adjoin k _ ⟨(a, b), rfl⟩⟩)
        hF hz
      simpa [hz] using h.symm
    exact hw ▸ w.property
  · apply adjoin_le_iff.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact mem_modularFunctionValueField k (frickeTripleModularFunction a b b) (by simp) (by simp)

end TauCeti
