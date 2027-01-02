/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
import TauCeti.Analysis.CStarAlgebra.Completion
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Module-compact operators in the range of a `⋆`-homomorphism

A `⋆`-homomorphism `f : C → L_A(E)` out of a C⋆-algebra has closed range, and is isometric when it
is injective, also when `E` is not complete: `L_A(E)` embeds isometrically in its completion, which
is a C⋆-algebra. If the range of `f` contains every rank-one operator `θ_{x,y}`, it therefore
contains every module-compact operator. An injective `f` whose image is `K_A(E)` is a
`⋆`-isomorphism of `C` onto `K_A(E)`.

## Main declarations

* `NonUnitalStarAlgHom.isClosed_setRange_adjointableMap`: the range of `f` is closed.
* `NonUnitalStarAlgHom.isometry_adjointableMap`: an injective `f` is isometric.
* `NonUnitalStarAlgHom.exists_apply_eq_of_mem_compactOperator`: every module-compact operator
  is in the range of `f` when every rank-one operator is.
* `NonUnitalStarAlgHom.compactOperatorIdealEquivOfInjective`: the `⋆`-isomorphism
  `C ≃⋆ₐ[ℂ] K_A(E)` given by an injective `f` with image `K_A(E)`.
-/

public section

namespace TauCeti

open AdjointableMap UniformSpace

variable {A E C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NonUnitalCStarAlgebra C] (f : C →⋆ₙₐ[ℂ] AdjointableMap A E E)

/-- The completion of `L_A(E)` is a C⋆-algebra, also when `E` is not complete. -/
private noncomputable local instance :
    NonUnitalCStarAlgebra (Completion (AdjointableMap A E E)) where
  toCStarRing := Completion.cstarRing fun T ↦ (CStarRing.norm_star_mul_self (x := T)).ge

/-- A `⋆`-homomorphism `f : C → L_A(E)` out of a C⋆-algebra has closed range, also when `E` is not
complete. -/
theorem _root_.NonUnitalStarAlgHom.isClosed_setRange_adjointableMap : IsClosed (Set.range f) := by
  have h := ((Completion.coeNonUnitalStarAlgHom ℂ).comp f).isClosed_setRange.preimage
    (Completion.continuous_coe _)
  rwa [NonUnitalStarAlgHom.coe_comp, Completion.coe_coeNonUnitalStarAlgHom, Set.range_comp,
    Set.preimage_image_eq _ (Completion.coe_injective _)] at h

/-- An injective `⋆`-homomorphism `f : C → L_A(E)` out of a C⋆-algebra is isometric, also when `E`
is not complete. -/
theorem _root_.NonUnitalStarAlgHom.isometry_adjointableMap (hf : Function.Injective f) :
    Isometry f :=
  AddMonoidHomClass.isometry_of_norm f fun c ↦ by
    have h := NonUnitalStarAlgHom.norm_map ((Completion.coeNonUnitalStarAlgHom ℂ).comp f)
      (by
        rw [NonUnitalStarAlgHom.coe_comp, Completion.coe_coeNonUnitalStarAlgHom]
        exact (Completion.coe_injective _).comp hf) c
    rwa [NonUnitalStarAlgHom.comp_apply, Completion.coe_coeNonUnitalStarAlgHom,
      Completion.norm_coe] at h

/-- If the range of a `⋆`-homomorphism `f : C → L_A(E)` out of a C⋆-algebra contains every
rank-one operator, it contains every module-compact operator. -/
theorem _root_.NonUnitalStarAlgHom.exists_apply_eq_of_mem_compactOperator
    (hθ : ∀ x y : E, rankOne A x y ∈ Set.range f) {T : AdjointableMap A E E}
    (hT : T ∈ compactOperator A E E) : ∃ c, f c = T := by
  have hc : IsClosed ((LinearMap.ofClass f : C →ₗ[ℂ] AdjointableMap A E E).range :
      Set (AdjointableMap A E E)) := by
    rw [LinearMap.coe_range, LinearMap.coe_ofClass]
    exact f.isClosed_setRange_adjointableMap
  have h := (compactOperator_le_iff hc).2 (fun x y ↦ by
    rw [LinearMap.mem_range', LinearMap.coe_ofClass]
    exact hθ x y) hT
  rwa [LinearMap.mem_range', LinearMap.coe_ofClass] at h

/-- **`K_A(E)` as the image of a C⋆-algebra.** An injective `⋆`-homomorphism `f : C → L_A(E)`
with module-compact values, whose range contains every module-compact operator, is a
`⋆`-isomorphism of `C` onto `K_A(E)`. -/
noncomputable def _root_.NonUnitalStarAlgHom.compactOperatorIdealEquivOfInjective [CompleteSpace E]
    (hf : Function.Injective f) (hK : ∀ c, f c ∈ compactOperator A E E)
    (hsurj : ∀ T ∈ compactOperator A E E, ∃ c, f c = T) :
    C ≃⋆ₐ[ℂ] compactOperatorIdeal A E :=
  (compactOperatorIdeal A E).equivOfInjective f hf fun T ↦
    mem_compactOperatorIdeal.trans ⟨hsurj T, by rintro ⟨c, rfl⟩; exact hK c⟩

@[simp]
theorem _root_.NonUnitalStarAlgHom.coe_compactOperatorIdealEquivOfInjective_apply [CompleteSpace E]
    (hf : Function.Injective f) (hK : ∀ c, f c ∈ compactOperator A E E)
    (hsurj : ∀ T ∈ compactOperator A E E, ∃ c, f c = T) (c : C) :
    (f.compactOperatorIdealEquivOfInjective hf hK hsurj c : AdjointableMap A E E) = f c :=
  TwoSidedIdeal.coe_equivOfInjective_apply ..

end TauCeti
