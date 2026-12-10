/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Pulling back smooth functions into an abelian Lie group

Let `f : M → P` be a smooth map of manifolds and `A` an abelian Lie group. Composing with `f` sends
a smooth function `g : U → A` on an open `U ⊆ P` to the smooth function `g ∘ f` on `f⁻¹(U)`, and
this is a group homomorphism for the pointwise product. These homomorphisms form a morphism
`ContMDiff.smoothSheafCommGroupHom` from Mathlib's sheaf of abelian groups
`smoothSheafCommGroup IP I P A` to the pushforward along `f` of `smoothSheafCommGroup IM I M A`,
and additively `ContMDiff.smoothSheafAddCommGroupHom` for `smoothSheafAddCommGroup`. This is the
group-valued version of Mathlib's `ContMDiff.smoothSheafHom`, which pulls back the sheaf of types
of smooth functions. It is the coefficient map of the pullback of Čech cohomology with
coefficients in the sheaf of smooth functions to `A`.

## Main definitions

* `ContMDiff.smoothSheafCommGroupHom`, `ContMDiff.smoothSheafAddCommGroupHom`: composition with a
  smooth map `f`, from the sheaf of smooth functions to `A` on the target to the pushforward along
  `f` of the sheaf of smooth functions to `A` on the source.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners 𝕜 EM HM)
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] {HP : Type*} [TopologicalSpace HP]
  (IP : ModelWithCorners 𝕜 EP HP)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace HM M]
  {P : Type u} [TopologicalSpace P] [ChartedSpace HP P]
  (A : Type u) [TopologicalSpace A] [ChartedSpace H A] [CommGroup A] [LieGroup I ∞ A]
  {f : M → P}

namespace ContMDiff

/-- **Pulling back smooth functions to an abelian Lie group.** For a smooth map `f : M → P`, the
morphism from the sheaf of smooth functions to `A` on `P` to the pushforward along `f` of the
sheaf of smooth functions to `A` on `M`, sending a smooth function `g` on an open `U ⊆ P` to
`g ∘ f` on `f⁻¹(U)`. -/
@[expose, to_additive /-- **Pulling back smooth functions to an additive abelian Lie group.** For
a smooth map `f : M → P`, the morphism from the sheaf of smooth functions to `A` on `P` to the
pushforward along `f` of the sheaf of smooth functions to `A` on `M`, sending a smooth function
`g` on an open `U ⊆ P` to `g ∘ f` on `f⁻¹(U)`. -/]
def smoothSheafCommGroupHom (hf : ContMDiff IM IP ∞ f) :
    smoothSheafCommGroup IP I P A ⟶
      (TopCat.Sheaf.pushforward CommGrpCat.{u} (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (smoothSheafCommGroup IM I M A) :=
  ObjectProperty.homMk
    { app U := CommGrpCat.ofHom
        { toFun g := ContMDiffMap.comp (show C^∞⟮IP, (unop U : Opens P); I, A⟯ from g)
            ⟨((unop U : Opens P) : Set P).restrictPreimage f, hf.restrictPreimage (unop U)⟩
          map_one' := rfl
          map_mul' _ _ := rfl }
      naturality _ _ _ := rfl }

variable {IM IP I A}

/-- The pullback of a smooth function `g` on an open `U ⊆ P` along `f` is `g ∘ f`, pointwise. Not
a simp lemma: `simp` rewrites the type of its left-hand side first, so use it with `rw`. -/
@[to_additive /-- The pullback of a smooth function `g` on an open `U ⊆ P` along `f` is `g ∘ f`,
pointwise. Not a simp lemma: `simp` rewrites the type of its left-hand side first, so use it with
`rw`. -/]
theorem smoothSheafCommGroupHom_hom_app_apply (hf : ContMDiff IM IP ∞ f) {U : Opens P}
    (g : C^∞⟮IP, U; I, A⟯) (x : f ⁻¹' (U : Set P)) :
    @DFunLike.coe (no_index C^∞⟮IM, (⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩ : Opens M); I, A⟯)
        (no_index ↥(f ⁻¹' (U : Set P))) (fun _ ↦ A) _
        (no_index ((hf.smoothSheafCommGroupHom IM IP I A).hom.app (op U) g)) x =
      g ⟨f x, x.property⟩ :=
  (rfl)

end ContMDiff
