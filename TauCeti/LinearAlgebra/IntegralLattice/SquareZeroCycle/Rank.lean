/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Splitting
import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

/-!
# Ranks and saturation of square-zero cycles

The cycle span projects to rank `n - 1` for any ambient lattice. In a nondegenerate lattice
this bounds the length of the cycle. At equality the saturation is the full null hyperplane.
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice.SquareZeroCycle

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

/-! ## Ranks, evenness, and definiteness of cycle sublattices -/

/-- In a nondegenerate lattice, `δ^⊥` has rank one less than `L`. -/
theorem finrank_nullOrthogonal_add_one [L.IsNondegenerate] :
    Module.finrank ℤ C.nullOrthogonal + 1 = Module.finrank ℤ L :=
  C.nullOrthogonal_def ▸ L.finrank_orthogonal_span_singleton_add_one C.nullClass fun h ↦
    C.nullClass_ne_zero <| ((nondegenerate_integralForm_iff L).mpr L.form_nondegenerate).1
      C.nullClass fun y ↦ by simpa using DFunLike.congr_fun h y

/-- In a nondegenerate lattice, `rank K + n = rank L`. -/
theorem finrank_cycleOrthogonal_add [L.IsNondegenerate] :
    Module.finrank ℤ C.cycleOrthogonal + n = Module.finrank ℤ L := by
  rw [C.cycleOrthogonal_def]
  simpa only [C.finrank_spanSubmodule] using L.finrank_orthogonal_add C.spanSubmodule

/-- The projected cycle span has rank `n - 1` even if the ambient lattice is degenerate. -/
@[simp]
theorem finrank_isotropicQuotientCycle :
    Module.finrank ℤ C.isotropicQuotientCycle = n - 1 := by
  let P := L.integralForm.orthogonal (ℤ ∙ C.nullClass)
  have hle : C.spanSubmodule ≤ P := by
    dsimp only [P]; rw [← C.nullOrthogonal_def]
    exact C.spanSubmodule_le_nullOrthogonal
  let f := (L.isotropicQuotientMap C.nullClass).comp (Submodule.inclusion hle)
  have hr : LinearMap.range f = C.isotropicQuotientCycle := by
    rw [C.isotropicQuotientCycle_eq_map, LinearMap.range_comp, Submodule.range_inclusion]
  have hk : LinearMap.ker f = LinearMap.ker C.toCycleQuotient := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hx
      by_contra hn
      have hlt := C.cycleQuotientLattice.isNegDef_iff.mp C.isNegDef_cycleQuotientLattice
        _ (Submodule.coe_eq_zero.not.mpr hn)
      have he : C.cycleQuotientLattice.integralForm (C.toCycleQuotient x)
          (C.toCycleQuotient x) = (L.isotropicQuotient C.nullClass).integralForm (f x) (f x) :=
        (L.integralForm_restrictRadicalQuotientMap _ x x).trans
          (L.integralForm_restrictRadicalQuotientMap P (Submodule.inclusion hle x)
            (Submodule.inclusion hle x)).symm
      rw [← C.cycleQuotientLattice.integralForm_cast, he, hx, map_zero,
        Int.cast_zero] at hlt
      exact lt_irrefl _ hlt
    · intro hx
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp ((C.toCycleQuotient_eq_zero_iff x).mp hx)
      have he : Submodule.inclusion hle x = k • (⟨C.nullClass,
          L.integralForm.self_mem_orthogonal_span_singleton C.integralForm_nullClass_self⟩ : P) :=
        Subtype.ext hk.symm
      rw [LinearMap.comp_apply, he, map_smul,
        L.isotropicQuotientMap_self C.integralForm_nullClass_self, smul_zero]
  rw [← hr, ← f.quotKerEquivRange.finrank_eq, hk,
    (C.toCycleQuotient.quotKerEquivOfSurjective
      (L.restrictRadicalQuotientMap_surjective C.spanSubmodule)).finrank_eq]
  exact C.finrank_cycleQuotientLattice

/-- The orthogonal complement of the projected cycle has codimension `n - 1`. -/
theorem finrank_isotropicQuotientOrthogonal_add :
    Module.finrank ℤ C.isotropicQuotientOrthogonal + (n - 1) =
      Module.finrank ℤ (L.isotropicQuotient C.nullClass) := by
  rw [C.isotropicQuotientOrthogonal_eq_orthogonal, ← C.finrank_isotropicQuotientCycle]
  exact (L.isotropicQuotient C.nullClass).finrank_orthogonal_add _

/-- In a nondegenerate lattice, `rank R + n + 1 = rank L`. -/
theorem finrank_isotropicQuotientOrthogonal_add_succ [L.IsNondegenerate] :
    Module.finrank ℤ C.isotropicQuotientOrthogonal + n + 1 = Module.finrank ℤ L := by
  have := C.finrank_isotropicQuotientOrthogonal_add
  have := L.finrank_isotropicQuotient_add_two C.nullClass_ne_zero C.integralForm_nullClass_self
  have : 1 ≤ n := NeZero.pos n; omega

include C in
/-- A square-zero cycle of length `n` in a nondegenerate lattice forces `n + 1 ≤ rank L`. -/
theorem add_one_le_finrank [L.IsNondegenerate] : n + 1 ≤ Module.finrank ℤ L := by
  have := C.finrank_isotropicQuotientOrthogonal_add_succ; omega

/-- If `E = L.isotropicQuotient δ` is even, then `M^sat / ℤδ` is even. -/
theorem isEven_saturatedCycleQuotientLattice_of_isEven_isotropicQuotient
    (heven : (L.isotropicQuotient C.nullClass).IsEven) :
    C.saturatedCycleQuotientLattice.IsEven := by
  refine ((L.isEven_restrict_iff C.saturationSubmodule).mpr fun x ↦ ?_).radicalQuotient
  have hx : (x : L) ∈ L.integralForm.orthogonal (ℤ ∙ C.nullClass) :=
    C.nullOrthogonal_def ▸ C.saturationSubmodule_le_nullOrthogonal x.property
  rw [show L.integralNorm (x : L) = (L.isotropicQuotient C.nullClass).integralNorm
    (L.isotropicQuotientMap C.nullClass ⟨x.val, hx⟩) by
    rw [integralNorm_apply, integralNorm_apply, L.integralForm_restrictRadicalQuotientMap]]
  exact ((L.isotropicQuotient C.nullClass).even_integralNorm_iff _).mpr
    (heven.exists_norm_eq_two_mul _)

/-- If `E = L.isotropicQuotient δ` is even, then the restricted orthogonal complement `R` is
even. -/
theorem isEven_restrict_isotropicQuotientOrthogonal
    (heven : (L.isotropicQuotient C.nullClass).IsEven) :
    ((L.isotropicQuotient C.nullClass).restrict C.isotropicQuotientOrthogonal).IsEven :=
  ((L.isotropicQuotient C.nullClass).isEven_restrict_iff _).mpr fun x ↦
    ((L.isotropicQuotient C.nullClass).even_integralNorm_iff x.val).mpr
      (heven.exists_norm_eq_two_mul x.val)

/-- In a nondegenerate lattice of positive index `1`, the restricted orthogonal complement `R` is
negative definite. -/
theorem isNegDef_restrict_isotropicQuotientOrthogonal [L.IsNondegenerate]
    (hsig : L.sigPos = 1) :
    ((L.isotropicQuotient C.nullClass).restrict C.isotropicQuotientOrthogonal).IsNegDef :=
  (L.isNegDef_isotropicQuotient_of_sigPos_eq_one hsig
    C.nullClass_ne_zero C.integralForm_nullClass_self).restrict _
/-! ## Full-rank saturation (`n + 1 = rank L`) -/
/-- In a nondegenerate lattice with `n + 1 = rank L`, `R` is trivial. -/
theorem isotropicQuotientOrthogonal_eq_bot_of_finrank_eq [L.IsNondegenerate]
    (h : n + 1 = Module.finrank ℤ L) : C.isotropicQuotientOrthogonal = ⊥ := by
  have hr : Module.finrank ℤ C.isotropicQuotientOrthogonal = 0 := by
    have := C.finrank_isotropicQuotientOrthogonal_add_succ; omega
  exact Submodule.finrank_eq_zero.mp hr

/-- In a nondegenerate lattice with `n + 1 = rank L`, `K = ℤδ`. -/
theorem cycleOrthogonal_eq_span_nullClass_of_finrank_eq [L.IsNondegenerate]
    (h : n + 1 = Module.finrank ℤ L) : C.cycleOrthogonal = ℤ ∙ C.nullClass := by
  refine le_antisymm (fun x hx ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr C.nullClass_mem_cycleOrthogonal)
  have hxP : x ∈ L.integralForm.orthogonal (ℤ ∙ C.nullClass) :=
    C.nullOrthogonal_def ▸ C.cycleOrthogonal_le_nullOrthogonal hx
  have hmem : L.isotropicQuotientMap C.nullClass ⟨x, hxP⟩ ∈ C.isotropicQuotientOrthogonal :=
    C.isotropicQuotientOrthogonal_eq_map ▸ ⟨⟨x, hxP⟩, hx, rfl⟩
  rw [C.isotropicQuotientOrthogonal_eq_bot_of_finrank_eq h, Submodule.mem_bot] at hmem
  exact (L.isotropicQuotientMap_eq_zero_iff C.isPrimitive_nullClass ⟨x, hxP⟩).mp hmem

/-- In a nondegenerate lattice with `n + 1 = rank L`, `M^sat` equals `δ^⊥`. -/
theorem saturationSubmodule_eq_nullOrthogonal_of_finrank_eq [L.IsNondegenerate]
    (h : n + 1 = Module.finrank ℤ L) : C.saturationSubmodule = C.nullOrthogonal := by
  rw [C.saturationSubmodule_def, ← L.orthogonal_orthogonal_eq_saturation,
    ← C.cycleOrthogonal_def, C.cycleOrthogonal_eq_span_nullClass_of_finrank_eq h,
    C.nullOrthogonal_def]

private theorem isUnimodular_radicalQuotient_restrict_of_eq {S T : Submodule ℤ L} (h : S = T)
    (hT : (L.restrict T).radicalQuotient.IsUnimodular) :
    (L.restrict S).radicalQuotient.IsUnimodular := h ▸ hT

/-- When `L` is unimodular and `n + 1 = rank L`, `M^sat / ℤδ` is unimodular. -/
theorem isUnimodular_saturatedCycleQuotientLattice_of_finrank_eq (hL : L.IsUnimodular)
    (h : n + 1 = Module.finrank ℤ L) : C.saturatedCycleQuotientLattice.IsUnimodular := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  exact isUnimodular_radicalQuotient_restrict_of_eq
    ((C.saturationSubmodule_eq_nullOrthogonal_of_finrank_eq h).trans C.nullOrthogonal_def)
    (L.isUnimodular_isotropicQuotient hL C.integralForm_nullClass_self)

/-- When `L` is unimodular and `n + 1 = rank L`, the saturation index satisfies `s ^ 2 = n`. -/
theorem saturationIndex_sq_eq_of_finrank_eq (hL : L.IsUnimodular)
    (h : n + 1 = Module.finrank ℤ L) : C.saturationIndex ^ 2 = n := by
  have hdisc := C.saturatedCycleQuotientLattice.isUnimodular_iff_discriminant_eq_one.mp
    (C.isUnimodular_saturatedCycleQuotientLattice_of_finrank_eq hL h)
  have hmul := C.discriminant_saturatedCycleQuotientLattice_mul_saturationIndex_sq
  rwa [hdisc, one_mul] at hmul

end TauCeti.IntegralLattice.SquareZeroCycle
