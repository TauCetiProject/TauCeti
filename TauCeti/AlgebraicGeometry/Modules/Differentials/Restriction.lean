/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Affine
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Restriction of relative differentials

The sheaf of relative differentials commutes with restriction along an open immersion over
an affine base. The canonical isomorphism sends the differential of a local function to the
differential of its restriction. This permits affine computations of differentials to be used
on arbitrary schemes. The isomorphism is `relativeDifferentialsRestrictIso`, characterized by
`relativeDifferentialsRestrictIso_hom_app_d` and `relativeDifferentialsRestrictIso_inv_app_d`.

## References

* The Stacks Project, Section 29.33, Lemma 29.33.3 (Tag 01UM).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  (f : X ⟶ Y) [hf : f.IsOver (Spec (.of R))]

/-- A derivation of the structure sheaf of `X` induces a derivation into its pushforward on
`Y`, by differentiating the pullbacks of local functions. -/
def pushforwardDerivation {M : X.Modules} (d : M.Derivation R) :
    ((Scheme.Modules.pushforward f).obj M).Derivation R :=
  f.pushforwardDerivationOfPresheaf (Y.baseRingToStructurePresheaf R) d fun U r ↦ by
    rw [Scheme.Modules.app_baseRingToStructurePresheaf]
    exact d.d_app r

/-- The pushed derivation differentiates the pullback of a local function. -/
@[simp]
lemma pushforwardDerivation_d {M : X.Modules} (d : M.Derivation R)
    (U : Y.Opens) (a : Γ(Y, U)) :
    (pushforwardDerivation R f d).d a = d.d (f.app U a) := by
  unfold pushforwardDerivation
  exact f.pushforwardDerivationOfPresheaf_d _ d _ U a

private lemma derivation_congr_d {S : Scheme.{u}} {g h : X ⟶ S} (e : g = h)
    {M : X.Modules}
    (D : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val
      g.inverseImageStructurePresheafHom) {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (e ▸ D : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val
      h.inverseImageStructurePresheafHom).d a = D.d a := by
  subst h
  rfl

/-- On an open immersion, a derivation restricts by identifying the functions on each open
with the functions on its image. -/
def restrictDerivation [IsOpenImmersion f] {M : Y.Modules} (d : M.Derivation R) :
    (M.restrict f).Derivation R :=
  Scheme.relativeDerivationEquiv R _
    (hf.comp_over ▸ (Y ↘ Spec (.of R)).relativeRestrictDerivation f
      ((Scheme.relativeDerivationEquiv R M).symm d))

/-- A restricted derivation differentiates the corresponding function on the image open. -/
@[simp]
lemma restrictDerivation_d [IsOpenImmersion f] {M : Y.Modules} (d : M.Derivation R)
    (U : X.Opens) (a : Γ(X, U)) :
    (restrictDerivation R f d).d a = d.d ((f.appIso U).inv a) := by
  unfold restrictDerivation
  rw [Scheme.relativeDerivationEquiv_apply_d, derivation_congr_d,
    Scheme.Hom.relativeRestrictDerivation_d, Scheme.relativeDerivationEquiv_symm_apply_d]

variable [IsOpenImmersion f]

/-- Relative differentials commute with restriction along an open immersion over `Spec R`.
This is the restriction comparison for scheme morphisms, transported through the affine-base
comparison.
-/
def relativeDifferentialsRestrictIso : (Y.relativeDifferentials R).restrict f ≅
    X.relativeDifferentials R :=
  (Scheme.Modules.restrictFunctor f).mapIso (Scheme.relativeDifferentialsOverSpecIso R).symm ≪≫
    (Y ↘ Spec (.of R)).relativeDifferentialsRestrictIso f ≪≫
    eqToIso (congrArg Scheme.Hom.relativeDifferentials hf.comp_over) ≪≫
    Scheme.relativeDifferentialsOverSpecIso R

/-- The restriction comparison carries the differential of a function on `Y` to the
differential of that function on `X`. -/
lemma relativeDifferentialsRestrictIso_hom_app_d (U : X.Opens) (a : Γ(Y, f ''ᵁ U)) :
    (relativeDifferentialsRestrictIso R f).hom.app U ((Y.universalDerivation R).d a) =
      (X.universalDerivation R).d ((f.appIso U).hom a) := by
  unfold relativeDifferentialsRestrictIso
  -- Evaluate the four maps on sections of the image open and the source open, respectively.
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
  simp only [Scheme.Modules.Hom.comp_app]
  change (Scheme.relativeDifferentialsOverSpecIso R).hom.val.app (op U)
    ((eqToIso (congrArg Scheme.Hom.relativeDifferentials hf.comp_over)).hom.val.app (op U)
      (((Y ↘ Spec (.of R)).relativeDifferentialsRestrictIso f).hom.val.app (op U)
        ((Scheme.relativeDifferentialsOverSpecIso R).inv.val.app (op (f ''ᵁ U))
          ((Y.universalDerivation R).d a)))) = _
  rw [Scheme.relativeDifferentialsOverSpecIso_inv_app_d,
    Scheme.Hom.relativeDifferentialsRestrictIso_hom_app_d,
    Scheme.Hom.relativeDifferentials_congr_hom_app_d _ hf.comp_over,
    Scheme.relativeDifferentialsOverSpecIso_hom_app_d]

/-- The inverse restriction comparison sends `d a` to the differential of the corresponding
function on the image open. -/
@[simp]
lemma relativeDifferentialsRestrictIso_inv_app_d (U : X.Opens) (a : Γ(X, U)) :
    (relativeDifferentialsRestrictIso R f).inv.app U ((X.universalDerivation R).d a) =
      (Y.universalDerivation R).d ((f.appIso U).inv a) := by
  have h := relativeDifferentialsRestrictIso_hom_app_d R f U ((f.appIso U).inv a)
  rw [Iso.inv_hom_id_apply] at h
  rw [← h]
  exact congr($((relativeDifferentialsRestrictIso R f).hom_inv_id).val.app (op U) _)

end

end TauCeti.AlgebraicGeometry
