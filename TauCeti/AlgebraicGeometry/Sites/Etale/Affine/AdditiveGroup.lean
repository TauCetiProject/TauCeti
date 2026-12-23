/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.AdditiveGroup
public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Effacement
import TauCeti.AlgebraicGeometry.Cohomology.Cech.AffineAmitsur
import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Product
import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Cohomology
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Detection

/-!
# Étale cohomology of the additive group on affine schemes

On the small étale site of any scheme, the additive structure sheaf has vanishing
cohomology in every positive degree at each affine étale object. A single
surjective étale cover with affine source kills a given class. Exactness of
the associated Amitsur complex then gives vanishing by induction on degree.

See Stacks Project, Theorem 59.22.4 (03P2).
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

universe u

private lemma subsingleton_gaEtale_of_spec {X : Scheme.{u}} (V : X.Etale) [IsAffine V.left]
    (n : ℕ) (h : ∀ R : CommRingCat.{u},
      Subsingleton ((GaEtale (Spec R)).H' n (Etale.mk (𝟙 (Spec R))))) :
    Subsingleton ((GaEtale X).H' n V) := by
  let W := Etale.mk (V.left.isoSpec.inv ≫ V.hom)
  let e : W ≅ V := MorphismProperty.Over.isoMk V.left.isoSpec.symm rfl
  let i := ((GaEtale X).cohomologyPresheaf n).mapIso e.op ≪≫
    W.cohomologyPresheafObjIsoSmallEtaleMap (GaEtale X) n ≪≫
    ((Sheaf.cohomologyPresheafFunctor (smallEtaleTopology W.left) n).mapIso
      W.hom.smallEtaleMapGaEtaleIso).app (op (Etale.mk (𝟙 W.left)))
  exact i.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr (h Γ(V.left, ⊤))

private lemma subsingleton_gaEtale_spec (n : ℕ) (R : CommRingCat.{u}) :
    Subsingleton ((GaEtale (Spec R)).H' (n + 1) (Etale.mk (𝟙 (Spec R)))) := by
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have : CompactSpace (Etale.mk (𝟙 (Spec R))).left := inferInstanceAs (CompactSpace (Spec R))
    obtain ⟨V, f, hV, hf, hx⟩ := Sheaf.exists_affine_surjective_etale_restriction_eq_zero
      (GaEtale (Spec R)) n x
    have hfv : f.left = V.hom := (Category.comp_id f.left).symm.trans
      (MorphismProperty.Over.w f)
    have : Surjective V.hom := hfv ▸ hf
    let U : PUnit.{u + 1} → (Spec R).Etale := fun _ ↦ V
    have hU : (smallEtaleTopology (Spec R)).CoversTop U :=
      (coversTop_smallEtaleTopology_iff U).mpr fun s ↦ ⟨PUnit.unit, V.hom.surjective s⟩
    have hT := Etale.mkIdTerminal (Spec R)
    refine TauCeti.CategoryTheory.cohomologyPresheaf_eq_zero_of_cechExactAt U hT hU n
      (F := GaEtale (Spec R)) ?_ (singletonSmallEtaleGaCech_exactAt_succ_of_isAffine R V n)
      x (fun i ↦ ?_)
    · intro m _ k hk
      exact subsingleton_gaEtale_of_spec (∏ᶜ fun _ : Fin (m + 1) ↦ V) _ (ih k hk)
    · rw [hT.hom_ext (hT.from (U i)) f]
      exact hx

/-- The additive structure sheaf has no positive cohomology at an affine étale object. -/
instance subsingleton_gaEtale_H' {X : Scheme.{u}} (V : X.Etale) [IsAffine V.left] (n : ℕ) :
    Subsingleton ((GaEtale X).H' (n + 1) V) :=
  subsingleton_gaEtale_of_spec V _ (subsingleton_gaEtale_spec n)

/-- The additive structure sheaf has no positive étale cohomology on an affine scheme. -/
instance subsingleton_gaEtale_H (X : Scheme.{u}) [IsAffine X] (n : ℕ) :
    Subsingleton ((GaEtale X).H (n + 1)) :=
  letI : IsAffine (Etale.mk (𝟙 X)).left := ‹IsAffine X›
  (Sheaf.subsingleton_H_iff_subsingleton_H' _ _ (Etale.mkIdTerminal X)).mpr
    (subsingleton_gaEtale_H' (Etale.mk (𝟙 X)) n)

end AlgebraicGeometry.Scheme
