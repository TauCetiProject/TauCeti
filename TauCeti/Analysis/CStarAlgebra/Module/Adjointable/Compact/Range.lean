/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Module-compact operators in the range of a `⋆`-homomorphism

A `⋆`-homomorphism `f : C → L_A(E)` out of a C⋆-algebra has closed range, also when `E` is not
complete (`NonUnitalStarAlgHom.isClosed_setRange_of_cstarRing`). If the range of `f` contains every
rank-one operator `θ_{x,y}`, or only those with `x` and `y` in sets spanning dense subspaces, it
therefore contains every module-compact operator. An injective `f`
whose image is `K_A(E)` is a `⋆`-isomorphism of `C` onto `K_A(E)`; for this `C` can be any complex
`⋆`-algebra.

## Main declarations

* `NonUnitalStarAlgHom.exists_apply_eq_of_mem_compactOperator_of_dense_span`: every
  module-compact operator is in the range of `f` when the rank-one operators `θ_{x,y}` with `x`
  and `y` in sets with dense spans are; `NonUnitalStarAlgHom.exists_apply_eq_of_mem_compactOperator`
  is the case of all rank-one operators.
* `NonUnitalStarAlgHom.compactOperatorIdealEquivOfInjective`: the `⋆`-isomorphism
  `C ≃⋆ₐ[ℂ] K_A(E)` given by an injective `f` with image `K_A(E)`, with
  `coe_compactOperatorIdealEquivOfInjective_apply` and, for its inverse,
  `apply_compactOperatorIdealEquivOfInjective_symm`.
-/

public section

namespace TauCeti

open AdjointableMap

variable {A E C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- If the range of a `⋆`-homomorphism `f : C → L_A(E)` out of a C⋆-algebra contains the rank-one
operators `θ_{x,y}` for `x ∈ s` and `y ∈ t`, where `s` and `t` span dense subspaces, it contains
every module-compact operator. -/
theorem _root_.NonUnitalStarAlgHom.exists_apply_eq_of_mem_compactOperator_of_dense_span
    [NonUnitalCStarAlgebra C] (f : C →⋆ₙₐ[ℂ] AdjointableMap A E E) {s t : Set E}
    (hs : Dense (Submodule.span ℂ s : Set E)) (ht : Dense (Submodule.span ℂ t : Set E))
    (hθ : ∀ x ∈ s, ∀ y ∈ t, rankOne A x y ∈ Set.range f) {T : AdjointableMap A E E}
    (hT : T ∈ compactOperator A E E) : ∃ c, f c = T := by
  have hc : IsClosed ((LinearMap.ofClass f : C →ₗ[ℂ] AdjointableMap A E E).range :
      Set (AdjointableMap A E E)) := by
    rw [LinearMap.coe_range, LinearMap.coe_ofClass]
    exact f.isClosed_setRange_of_cstarRing
  have h := compactOperator_le_of_dense_span hc hs ht (fun x hx y hy ↦ by
    rw [LinearMap.mem_range', LinearMap.coe_ofClass]
    exact hθ x hx y hy) hT
  rwa [LinearMap.mem_range', LinearMap.coe_ofClass] at h

/-- If the range of a `⋆`-homomorphism `f : C → L_A(E)` out of a C⋆-algebra contains every
rank-one operator, it contains every module-compact operator. -/
theorem _root_.NonUnitalStarAlgHom.exists_apply_eq_of_mem_compactOperator [NonUnitalCStarAlgebra C]
    (f : C →⋆ₙₐ[ℂ] AdjointableMap A E E) (hθ : ∀ x y : E, rankOne A x y ∈ Set.range f)
    {T : AdjointableMap A E E} (hT : T ∈ compactOperator A E E) : ∃ c, f c = T :=
  f.exists_apply_eq_of_mem_compactOperator_of_dense_span (s := Set.univ) (t := Set.univ)
    (by simp) (by simp) (fun x _ y _ ↦ hθ x y) hT

variable [NonUnitalNonAssocSemiring C] [Module ℂ C] [Star C] (f : C →⋆ₙₐ[ℂ] AdjointableMap A E E)

/-- **`K_A(E)` as the image of a `⋆`-algebra.** An injective `⋆`-homomorphism `f : C → L_A(E)`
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

/-- `f` sends the preimage of `T ∈ K_A(E)` under `compactOperatorIdealEquivOfInjective` to `T`. -/
@[simp]
theorem _root_.NonUnitalStarAlgHom.apply_compactOperatorIdealEquivOfInjective_symm
    [CompleteSpace E] (hf : Function.Injective f) (hK : ∀ c, f c ∈ compactOperator A E E)
    (hsurj : ∀ T ∈ compactOperator A E E, ∃ c, f c = T) (T : compactOperatorIdeal A E) :
    f ((f.compactOperatorIdealEquivOfInjective hf hK hsurj).symm T) = T := by
  rw [← f.coe_compactOperatorIdealEquivOfInjective_apply hf hK hsurj,
    StarAlgEquiv.apply_symm_apply]

end TauCeti
