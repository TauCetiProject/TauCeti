/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# The additive group on the small étale site

Restricting the big-site additive structure sheaf gives the sheaf
`𝔾_a : U ↦ Γ(U, 𝒪_U)` used in the Artin–Schreier sequence. Restriction along
an étale morphism preserves this description of sections.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- The additive group of the structure sheaf on the small étale site. -/
noncomputable abbrev GaEtale : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (restrictSmallEtale S).obj (Ga S)

/-- Sections of the additive sheaf over an étale object are its global functions. -/
lemma GaEtale_obj (U : S.Etale) :
    (GaEtale S).obj.obj (op U) = AddCommGrpCat.of Γ(U.left, ⊤) := rfl

/-- Restriction of additive sections is pullback of global functions. -/
@[simp↓]
lemma GaEtale_map_apply {U V : S.Etale} (f : U ⟶ V) (a : Γ(V.left, ⊤)) :
    (GaEtale S).obj.map f.op a = f.left.appTop a := (rfl)

namespace Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]

/-- Restricting the additive sheaf along an étale morphism gives the additive sheaf
of the source, since postcomposition leaves the underlying scheme unchanged. -/
noncomputable def smallEtaleMapGaEtaleIso :
    (f.smallEtaleMap.sheafPushforwardContinuous AddCommGrpCat.{u}
      (smallEtaleTopology X) (smallEtaleTopology Y)).obj (GaEtale Y) ≅ GaEtale X :=
  Iso.refl _

@[simp]
lemma smallEtaleMapGaEtaleIso_hom_hom_app (U : X.Etaleᵒᵖ) :
    f.smallEtaleMapGaEtaleIso.hom.hom.app U = 𝟙 _ := (rfl)

@[simp]
lemma smallEtaleMapGaEtaleIso_inv_hom_app (U : X.Etaleᵒᵖ) :
    f.smallEtaleMapGaEtaleIso.inv.hom.app U = 𝟙 _ := (rfl)

end Hom

end AlgebraicGeometry.Scheme
