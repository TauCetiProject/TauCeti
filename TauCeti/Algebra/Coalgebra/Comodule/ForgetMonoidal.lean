/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful

/-!
# The underlying module of a tensor product of comodules

Over a commutative ring `R`, the forgetful functor from right comodules over a bialgebra to
`R`-modules is strong monoidal.

## Main results

* `TauCeti.ComoduleCat.monoidalForget₂ModuleCat`: the monoidal structure.
* `TauCeti.ComoduleCat.forget₂_moduleCat_ε_hom`, `TauCeti.ComoduleCat.forget₂_moduleCat_μ_hom`
  and their inverses `forget₂_moduleCat_η_hom`, `forget₂_moduleCat_δ_hom`: the comparison maps are
  the identities of `R` and `M ⊗[R] N`. The lemmas ending in `_apply` state this on elements.
-/

public section

noncomputable section

universe u v

open CategoryTheory MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.ComoduleCat

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C]

/-- The forgetful functor from comodules over a bialgebra to modules is monoidal. The comparison
maps are the identities of `R` and `M ⊗[R] N` on elements. -/
instance monoidalForget₂ModuleCat :
    (forget₂ (ComoduleCat.{u, v, u} R C) (ModuleCat.{u} R)).Monoidal :=
  let F := forget₂ (ComoduleCat.{u, v, u} R C) (ModuleCat.{u} R)
  let G := forget₂ (ComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)
  -- Both functors retain the underlying semimodule and linear map by definition.
  let i : F ⋙ ModuleCat.equivalenceSemimoduleCat.functor ≅ G := Iso.refl _
  let e : 𝟙_ (ModuleCat.{u} R) ≅ F.obj (𝟙_ _) :=
    LinearEquiv.toModuleIso (g₂ := Module.addCommMonoidToAddCommGroup R) (LinearEquiv.refl R R)
  let m (M N : ComoduleCat.{u, v, u} R C) : F.obj M ⊗ F.obj N ≅ F.obj (M ⊗ N) :=
    (LinearEquiv.refl R (M ⊗[R] N)).toModuleIso
  -- Copy the comparison maps so that both directions compute on elements by definition.
  -- In semimodules the comparisons are identities, leaving the tensor of two identities.
  (Functor.CoreMonoidal.ofFaithful i e m (by rfl) (fun M N ↦
    (congrArg (· ≫ μ G M N) (id_tensorHom_id (G.obj M) (G.obj N))).symm)).toMonoidal.copy
    e.hom (fun M N ↦ (m M N).hom) e.inv (fun M N ↦ (m M N).inv)
    (congrArg Iso.hom (Functor.CoreMonoidal.ofFaithful_εIso _ _ _ _ _)).symm
    (funext fun M ↦ funext fun N ↦
      (congrArg Iso.hom (Functor.CoreMonoidal.ofFaithful_μIso _ _ _ _ _ M N)).symm)
    (congrArg Iso.inv (Functor.CoreMonoidal.ofFaithful_εIso _ _ _ _ _)).symm
    (funext fun M ↦ funext fun N ↦
      (congrArg Iso.inv (Functor.CoreMonoidal.ofFaithful_μIso _ _ _ _ _ M N)).symm)

/-- The unit comparison of the forgetful functor to `ModuleCat R` is the identity of `R`. -/
@[simp]
theorem forget₂_moduleCat_ε_apply (r : R) :
    ε (forget₂ (ComoduleCat.{u, v, u} R C) (ModuleCat.{u} R)) r = r :=
  (rfl)

/-- The inverse unit comparison of the forgetful functor to `ModuleCat R` is the identity
of `R`. -/
@[simp]
theorem forget₂_moduleCat_η_apply (r : R) :
    η (forget₂ (ComoduleCat.{u, v, u} R C) (ModuleCat.{u} R)) r = r :=
  (rfl)

/-- The tensor comparison of the forgetful functor to `ModuleCat R` is the identity on pure
tensors. -/
@[simp]
theorem forget₂_moduleCat_μ_apply (M N : ComoduleCat.{u, v, u} R C) (m : M) (n : N) :
    μ (forget₂ (ComoduleCat.{u, v, u} R C) (ModuleCat.{u} R)) M N (m ⊗ₜ[R] n) = m ⊗ₜ[R] n :=
  (rfl)

/-- The inverse tensor comparison of the forgetful functor to `ModuleCat R` is the identity on pure
tensors. -/
@[simp]
theorem forget₂_moduleCat_δ_apply (M N : ComoduleCat.{u, v, u} R C) (m : M) (n : N) :
    δ (forget₂ (ComoduleCat.{u, v, u} R C) (ModuleCat.{u} R)) M N (m ⊗ₜ[R] n) = m ⊗ₜ[R] n :=
  (rfl)

-- The four lemmas below are not `simp` lemmas. After such a rewrite `simp` cannot evaluate the map
-- on elements, since the types of `LinearMap.id` and of its argument agree only after unfolding the
-- forgetful functor. The `_apply` lemmas above are the ones for `simp`.

variable (R C) in
/-- The linear map of the unit comparison of the forgetful functor to `ModuleCat R` is the identity
of `R`. -/
theorem forget₂_moduleCat_ε_hom :
    (ε (forget₂ (ComoduleCat.{u, v, u} R C) (ModuleCat.{u} R))).hom =
      (LinearMap.id : R →ₗ[R] R) :=
  (rfl)

variable (R C) in
/-- The linear map of the inverse unit comparison of the forgetful functor to `ModuleCat R` is the
identity of `R`. -/
theorem forget₂_moduleCat_η_hom :
    (η (forget₂ (ComoduleCat.{u, v, u} R C) (ModuleCat.{u} R))).hom =
      (LinearMap.id : R →ₗ[R] R) :=
  (rfl)

/-- The linear map of the tensor comparison of the forgetful functor to `ModuleCat R` is the
identity of `M ⊗[R] N`. -/
theorem forget₂_moduleCat_μ_hom (M N : ComoduleCat.{u, v, u} R C) :
    (μ (forget₂ (ComoduleCat.{u, v, u} R C) (ModuleCat.{u} R)) M N).hom =
      (LinearMap.id : M ⊗[R] N →ₗ[R] M ⊗[R] N) :=
  (rfl)

/-- The linear map of the inverse tensor comparison of the forgetful functor to `ModuleCat R` is the
identity of `M ⊗[R] N`. -/
theorem forget₂_moduleCat_δ_hom (M N : ComoduleCat.{u, v, u} R C) :
    (δ (forget₂ (ComoduleCat.{u, v, u} R C) (ModuleCat.{u} R)) M N).hom =
      (LinearMap.id : M ⊗[R] N →ₗ[R] M ⊗[R] N) :=
  (rfl)

end TauCeti.ComoduleCat
