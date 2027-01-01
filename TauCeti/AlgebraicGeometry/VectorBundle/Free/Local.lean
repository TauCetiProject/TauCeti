/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Modules.Restriction.Tensor
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal

/-!
# Tensor products with a vector bundle, locally

A finite locally free sheaf `E` on a scheme `X` is isomorphic to `𝒪_X^r` near every point at which
its rank is `r`. So near such a point `E ⊗ M` is isomorphic to `𝒪_X^r ⊗ M`, for every sheaf of
modules `M` on `X`. This extends
`AlgebraicGeometry.Scheme.Modules.exists_restrict_iso_tensor`, the case of a line bundle.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_mem_nonempty_restrict_tensor_iso`:
  near a point at which `E` has rank `r`, the tensor product `E ⊗ M` is `𝒪_X^r ⊗ M`.
-/

public section

open CategoryTheory MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

/-- **Tensor products with a vector bundle, locally.** Let `E` be a finite locally free sheaf on `X`
of rank `r` at a point `x`, and `M` any sheaf of modules. Then `x` has an open neighbourhood on
which `E ⊗ M` is isomorphic to `𝒪_X^r ⊗ M`. -/
theorem exists_mem_nonempty_restrict_tensor_iso {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    (x : X) (M : X.Modules) {r : ℕ} (hr : E.rank x = r) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty ((E.obj ⊗ M).restrict U.ι ≅
      ((free X (ULift.{u} (Fin r))).obj ⊗ M).restrict U.ι) := by
  -- A finite locally free sheaf of rank `r` at `x` is free near `x`, by the theorem for the finite
  -- morphism `𝟙 X`.
  obtain ⟨U, hU, ⟨e⟩⟩ := exists_mem_nonempty_pullback_iso_free (𝟙 X) E x (n := r) fun y hy ↦ by
    obtain rfl : y = x := by simpa using hy
    exact hr
  let V : X.Opens := 𝟙 X ⁻¹ᵁ U
  let F := free X (ULift.{u} (Fin r))
  let i : E.obj.restrict V.ι ≅ F.obj.restrict V.ι :=
    (restrictFunctorIsoPullback V.ι).app E.obj ≪≫ eqToIso (pullback_obj_obj V.ι E).symm ≪≫
      eqToIso (ObjectProperty.ι_obj _).symm ≪≫
      (isFiniteLocallyFree _).ι.mapIso (e ≪≫ (pullbackFreeIso V.ι _).symm) ≪≫
      eqToIso (ObjectProperty.ι_obj _) ≪≫ eqToIso (pullback_obj_obj V.ι F) ≪≫
      ((restrictFunctorIsoPullback V.ι).app F.obj).symm
  exact ⟨V, hU, ⟨(asIso (Functor.LaxMonoidal.μ (restrictFunctor V.ι) _ M)).symm ≪≫
    whiskerRightIso i _ ≪≫ asIso (Functor.LaxMonoidal.μ (restrictFunctor V.ι) _ M)⟩⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
