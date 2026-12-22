/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Extension
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation

/-!
# Extending isometries of the orthogonal complement of a projected cycle

Write `E` for the isotropic quotient and `R` for the orthogonal complement of the
projected components. If `E` is unimodular, an isometry of `R` extends to `E` fixing
the saturation of the projected cycle pointwise exactly when its action on the
discriminant group is trivial. The extension is unique.
-/

public section

namespace TauCeti.IntegralLattice.SquareZeroCycle

open TauCeti.IntegralLattice.Isometry Submodule

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)
local notation "E" => L.isotropicQuotient C.nullClass
local notation "R" => C.isotropicQuotientOrthogonal

/-- The orthogonal complement of the projected cycle embeds primitively in the quotient. -/
theorem isPrimitiveEmbedding_isotropicQuotientOrthogonal :
    IsPrimitiveEmbedding ((E).restrict R) E ((E).restrictMap R) := by
  apply isPrimitiveEmbedding_restrictMap
  rw [C.isotropicQuotientOrthogonal_eq_orthogonal, Submodule.isClosed_saturation_iff]
  have h : Module.IsTorsionFree ℤ (E ⧸ (E).integralForm.orthogonal C.isotropicQuotientCycle) :=
    inferInstance
  intro r hr x
  exact Submodule.isTorsionFree_quotient_iff.mp h r x (.of_ne_zero
    (mem_nonZeroDivisors_iff_ne_zero.mp hr))

/-- Extension fixing the saturation of the projected cycle is equivalent to trivial action
on the discriminant group of the orthogonal complement when the quotient is unimodular. -/
theorem existsUnique_extension_fixing_isotropicQuotientSaturation_iff
    (hE : (E).IsUnimodular) (g : Isometry ((E).restrict R) ((E).restrict R)) :
    (∃! u : Isometry E E,
      (∀ x, u ((E).restrictMap R x) = (E).restrictMap R (g x)) ∧
        ∀ y ∈ C.isotropicQuotientSaturation, u.carrierEquiv y = y) ↔
      g ∈ discriminantKernel ((E).restrict R) := by
  rw [← C.isPrimitiveEmbedding_isotropicQuotientOrthogonal.existsUnique_extension_iff hE]
  apply existsUnique_congr
  intro u
  rw [C.isotropicQuotientSaturation_eq_orthogonal_isotropicQuotientOrthogonal,
    ← (E).range_restrictMap_orthogonal, (E).range_restrictMap]
  apply and_congr_right
  intro _
  constructor
  · intro h y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, hx, rfl⟩
      simpa only [Isometry.coe_carrierEquiv_apply, coe_subtype] using congrArg Subtype.val (h x hx)
    · exact map_zero _
    · intro x y _ _ hx hy
      rw [map_add, hx, hy]
    · intro a x _ hx
      rw [map_smul, hx]
  · intro h y hy
    apply Subtype.ext
    rw [Isometry.coe_carrierEquiv_apply]
    exact h _ (Submodule.subset_span ⟨y, hy, rfl⟩)

end TauCeti.IntegralLattice.SquareZeroCycle
