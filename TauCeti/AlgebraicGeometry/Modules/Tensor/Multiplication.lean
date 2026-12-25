/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Surjectivity of the multiplication of sections

Let `F` and `G` be sheaves of modules on a scheme `X` and `U` an open of `X`. The tensor map of the
sections functor is the multiplication `Γ(U, F) ⊗ Γ(U, G) ⟶ Γ(U, F ⊗ G)`; it is surjective when
every section of `F ⊗ G` over `U` is a sum of products `a ⊗ b`. This file gives the formal rules for
this property: it can be tested on generators, is inherited by the multiplication
`f_* F ⊗ f_* G ⟶ f_* (F ⊗ G)` of direct images, and is transitive in the factors.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.Scheme.Modules`:

* `surjective_sectionsFunctor_μ_iff_span_image2_eq_top`: for a commutative semiring `R` acting
  compatibly with the functions on `U`, the multiplication of sections over `U` is surjective if and
  only if the products of generators generate.
* `surjective_sectionsFunctor_μ_tensor_right`: if `Γ(F) ⊗ Γ(G) ⟶ Γ(F ⊗ G)` and
  `Γ(F ⊗ G) ⊗ Γ(H) ⟶ Γ((F ⊗ G) ⊗ H)` are surjective, so is `Γ(F) ⊗ Γ(G ⊗ H) ⟶ Γ(F ⊗ (G ⊗ H))`.

In the namespace `AlgebraicGeometry.Scheme.Hom`:

* `pushforward_μ_app_tmulRight` and `surjective_pushforward_μ_app`: the multiplication of direct
  images on products of sections, and its surjectivity.

## References

* D. Mumford, *Varieties defined by quadratic equations*, in: Questions on Algebraic Varieties
  (C.I.M.E., 1969), Cremonese, 1970, pp. 29–100, §2, where the kernel and the cokernel of
  these multiplication maps are studied for line bundles.
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {F G : X.Modules}

/-- The multiplication of sections takes its values in every additive submonoid that contains the
products `a ⊗ b`. -/
theorem sectionsFunctor_μ_apply_mem {U : X.Opens} {P : AddSubmonoid Γ(F ⊗ G, U)}
    (h : ∀ (a : Γ(F, U)) (b : Γ(G, U)), tmulRight F b a ∈ P)
    (w : ((sectionsFunctor U).obj F ⊗ (sectionsFunctor U).obj G : ModuleCat Γ(X, U))) :
    Functor.LaxMonoidal.μ (sectionsFunctor U) F G w ∈ P := by
  let φ : Γ(F, U) ⊗[Γ(X, U)] Γ(G, U) →ₗ[Γ(X, U)] Γ(F ⊗ G, U) :=
    (Functor.LaxMonoidal.μ (sectionsFunctor U) F G).hom
  suffices H : ∀ w, φ w ∈ P from H w
  intro w
  induction w with
  | tmul a b => exact tmulRight_apply F b a ▸ h a b
  | add a b ha hb => exact (map_add φ a b).symm ▸ add_mem ha hb

/-- **Multiplication of sections on generators.** Let `U` be an open of a scheme `X`, and let the
commutative semiring `R` act on the functions on `U` and on the sections over `U` of `F`, `G` and
`F ⊗ G`, compatibly with the action of the functions; if `X` is a scheme over a commutative ring
`R`, these can be the actions `Scheme.algebraOfOver` and `Scheme.Modules.sectionsBaseModule`. Let
`A` and `B` generate the `R`-modules `Γ(U, F)` and `Γ(U, G)`. The multiplication
`Γ(U, F) ⊗ Γ(U, G) ⟶ Γ(U, F ⊗ G)` is surjective if and only if the products `a ⊗ b` with `a ∈ A`
and `b ∈ B` generate the `R`-module `Γ(U, F ⊗ G)`. -/
theorem surjective_sectionsFunctor_μ_iff_span_image2_eq_top (R : Type*) [CommSemiring R]
    {U : X.Opens} [Algebra R Γ(X, U)] [Module R Γ(F, U)] [IsScalarTower R Γ(X, U) Γ(F, U)]
    [Module R Γ(G, U)] [IsScalarTower R Γ(X, U) Γ(G, U)]
    [Module R Γ(F ⊗ G, U)] [IsScalarTower R Γ(X, U) Γ(F ⊗ G, U)]
    {A : Set Γ(F, U)} {B : Set Γ(G, U)}
    (hA : Submodule.span R A = ⊤) (hB : Submodule.span R B = ⊤) :
    Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor U) F G) ↔
      Submodule.span R (Set.image2 (fun a b ↦ tmulRight F b a) A B) = ⊤ := by
  let φ : Γ(F, U) ⊗[Γ(X, U)] Γ(G, U) →ₗ[Γ(X, U)] Γ(F ⊗ G, U) :=
    (Functor.LaxMonoidal.μ (sectionsFunctor U) F G).hom
  -- The products `a ⊗ b` are the values of an `R`-bilinear map `β`.
  let β : Γ(F, U) →ₗ[R] Γ(G, U) →ₗ[R] Γ(F ⊗ G, U) :=
    (TensorProduct.curry φ).restrictScalars₁₂ R R
  have hβ (a : Γ(F, U)) (b : Γ(G, U)) : β a b = tmulRight F b a := (tmulRight_apply F b a).symm
  -- They generate the image of the multiplication.
  have hP : Submodule.span R (Set.image2 (fun a b ↦ tmulRight F b a) A B) =
      (LinearMap.range φ).restrictScalars R := by
    simp only [← hβ]
    rw [← Submodule.map₂_span_span, hA, hB]
    refine le_antisymm (Submodule.map₂_le.mpr fun a _ b _ ↦
      ⟨a ⊗ₜ b, (tmulRight_apply F b a).symm.trans (hβ a b).symm⟩) ?_
    rintro _ ⟨w, rfl⟩
    exact sectionsFunctor_μ_apply_mem (P := (Submodule.map₂ β ⊤ ⊤).toAddSubmonoid)
      (fun a b ↦ hβ a b ▸ Submodule.apply_mem_map₂ β Submodule.mem_top Submodule.mem_top) w
  rw [hP, Submodule.restrictScalars_eq_top_iff]
  exact (LinearMap.range_eq_top (f := φ)).symm

/-- The multiplication `f_* F ⊗ f_* G ⟶ f_* (F ⊗ G)` of direct images sends the product `a ⊗ b` of
sections over `V` to the product `a ⊗ b` of sections over `f⁻¹ V`. -/
@[simp↓] -- Evaluate before `pushforward_obj_obj` rewrites the groups of sections.
theorem _root_.AlgebraicGeometry.Scheme.Hom.pushforward_μ_app_tmulRight (f : X ⟶ Y)
    (F G : X.Modules) {V : Y.Opens}
    (b : Γ((pushforward f).obj G, V)) (a : Γ((pushforward f).obj F, V)) :
    (Functor.LaxMonoidal.μ (pushforward f) F G).app V (tmulRight ((pushforward f).obj F) b a) =
      tmulRight F (L := G) (U := f ⁻¹ᵁ V) b a := by
  refine (congrArg _ (tmulRight_apply ((pushforward f).obj F) b a)).trans
    (.trans ?_ (tmulRight_apply (U := f ⁻¹ᵁ V) F b a).symm)
  exact SheafOfModules.pushforward_μ_app_tmul f.toRingCatSheafHom F G (op V) a b

/-- **Multiplication of direct images.** If the multiplication of the sections of `F` and `G` over
`f⁻¹ V` is surjective, then `f_* F ⊗ f_* G ⟶ f_* (F ⊗ G)` is surjective on sections over `V`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.surjective_pushforward_μ_app (f : X ⟶ Y) {V : Y.Opens}
    (h : Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor (f ⁻¹ᵁ V)) F G)) :
    Function.Surjective ((Functor.LaxMonoidal.μ (pushforward f) F G).app V) := by
  let ψ : Γ((pushforward f).obj F ⊗ (pushforward f).obj G, V) →+ Γ(F ⊗ G, f ⁻¹ᵁ V) :=
    ((Functor.LaxMonoidal.μ (pushforward f) F G).app V).hom
  have hψ (a : Γ(F, f ⁻¹ᵁ V)) (b : Γ(G, f ⁻¹ᵁ V)) : tmulRight F b a ∈ ψ.range :=
    ⟨tmulRight ((pushforward f).obj F) b a, f.pushforward_μ_app_tmulRight F G b a⟩
  intro z
  obtain ⟨w, rfl⟩ := h z
  exact sectionsFunctor_μ_apply_mem (P := ψ.range.toAddSubmonoid) hψ w

/-- **Transitivity of surjective multiplication.** If the multiplications
`Γ(U, F) ⊗ Γ(U, G) ⟶ Γ(U, F ⊗ G)` and `Γ(U, F ⊗ G) ⊗ Γ(U, H) ⟶ Γ(U, (F ⊗ G) ⊗ H)` are surjective,
then so is `Γ(U, F) ⊗ Γ(U, G ⊗ H) ⟶ Γ(U, F ⊗ (G ⊗ H))`. -/
theorem surjective_sectionsFunctor_μ_tensor_right {U : X.Opens} {H : X.Modules}
    (h₁ : Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor U) F G))
    (h₂ : Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor U) (F ⊗ G) H)) :
    Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor U) F (G ⊗ H)) := by
  rw [← ModuleCat.epi_iff_surjective] at h₁ h₂ ⊢
  exact Functor.LaxMonoidal.epi_μ_tensor_right (sectionsFunctor U) F G H

end TauCeti.AlgebraicGeometry.Scheme.Modules
