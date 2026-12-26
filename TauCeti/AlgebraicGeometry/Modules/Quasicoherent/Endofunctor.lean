/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction

/-!
# Functors of modules that preserve quasi-coherence

Let `F` be a family of endofunctors of the categories `X.Modules`, one for each scheme `X`, that
commutes with restriction along open immersions. If `F` sends the sheaves `M~` on spectra to
quasi-coherent sheaves, then it preserves quasi-coherence on every scheme
(`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_obj_of_restrictFunctorIso`). This is the
criterion used for the symmetric and exterior powers of modules.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- **Quasi-coherence of the values of a local construction.** Let `F X` be an endofunctor of
`X.Modules` for every scheme `X`, commuting with restriction along open immersions. If
`F (Spec R)` sends every `M~` to a quasi-coherent module, then `F X` sends quasi-coherent modules
to quasi-coherent modules, for every scheme `X`. -/
theorem isQuasicoherent_obj_of_restrictFunctorIso (F : ∀ X : Scheme.{u}, X.Modules ⥤ X.Modules)
    (e : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f],
      restrictFunctor f ⋙ F X ≅ F Y ⋙ restrictFunctor f)
    (hF : ∀ {R : CommRingCat.{u}} (M : ModuleCat.{u} R),
      ((F (Spec R)).obj (tilde M)).IsQuasicoherent)
    {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] : ((F X).obj M).IsQuasicoherent := by
  refine (isQuasicoherent_iff_forall_affineOpens _).2 fun U ↦ ?_
  have : IsAffine U.val.toScheme := U.property
  let i := U.val.toScheme.isoSpec.inv
  let N := (M.restrict U.val.ι).restrict i
  let eN := @asIso _ _ _ _ N.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent N)
  refine (isQuasicoherent_restrict_iff_of_isIso _ i).1 ?_
  exact (SheafOfModules.isQuasicoherent (Spec Γ(U.val.toScheme, ⊤)).ringCatSheaf).prop_of_iso
    ((F _).mapIso eN ≪≫ (e i).app (M.restrict U.val.ι) ≪≫
      (restrictFunctor i).mapIso ((e U.val.ι).app M)) (hF _)

end AlgebraicGeometry.Scheme.Modules
