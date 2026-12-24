/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BigSheaf
import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Effacement
import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Sheafify
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Detection
import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
import TauCeti.CategoryTheory.Sites.SheafCohomology.Over

/-!
# Étale cohomology of quasi-coherent modules on affine schemes

Let `F` be a quasi-coherent `𝒪_S`-module. Restricting the big fpqc sheaf
`F^a : (T, h) ↦ Γ(T, h^* F)` to the small étale site of `S` gives the abelian sheaf
`AlgebraicGeometry.Scheme.Modules.etaleSheaf F : W ↦ Γ(W, W.hom^* F)` of the étale topology. This
file proves that it has no cohomology in positive degrees on affine objects of the small étale site
(`AlgebraicGeometry.Scheme.Modules.subsingleton_H'_etaleSheaf_succ_of_isAffine`); in particular,
for an affine scheme `S`, `Hⁿ(S_ét, F^a) = 0` for all `n > 0`
(`AlgebraicGeometry.Scheme.Modules.subsingleton_H_etaleSheaf_succ_of_isAffine`). This is the
input from affine schemes to the comparison `Hⁿ(S_Zar, F) = Hⁿ(S_ét, F^a)` of the cohomology of a
quasi-coherent module for the Zariski and étale topologies.

The restriction of `F^a` to the small étale site of an étale `S`-scheme `U` is the étale sheaf of
the pullback of `F` to `U` (`AlgebraicGeometry.Scheme.Modules.etaleSheafRestrictIso`), so the
cohomology of `F^a` at an affine object `U` is the cohomology of the étale sheaf of a
quasi-coherent module on the small étale site of the affine scheme `U.left`. It therefore suffices
to treat the terminal object of the small étale site of `Spec R`, by induction on the degree, as in
Cartan's criterion for the vanishing of cohomology on a family of objects stable under fibre
products. A positive-degree class is killed by a single surjective étale map `W ⟶ Spec R` with `W`
affine (`CategoryTheory.Sheaf.exists_affine_surjective_etale_restriction_eq_zero`). The singleton
Čech complex of `F^a` for `W` is the Amitsur complex of a faithfully flat algebra, hence exact in
positive degrees (`AlgebraicGeometry.singletonSmallEtaleBigPresheafCech_exactAt_succ_of_isAffine`).
The terms of the Čech nerve of `W` are again affine, so by induction they carry no cohomology in
lower positive degrees, and then Čech exactness detects that the class is zero
(`TauCeti.CategoryTheory.cohomologyPresheaf_eq_zero_of_cechExactAt`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.etaleSheaf F`: the abelian sheaf `F^a` on the small étale site.
* `AlgebraicGeometry.Scheme.Modules.etaleSheafRestrictIso U F`: its restriction to the small étale
  site of `U.left` is the étale sheaf of the pullback of `F` along `U.hom`.
* `AlgebraicGeometry.Scheme.Modules.subsingleton_H'_etaleSheaf_succ_of_isAffine`:
  `Hⁿ⁺¹(U, F^a) = 0` for every étale `S`-scheme `U` with `U.left` affine.
* `AlgebraicGeometry.Scheme.Modules.subsingleton_H_etaleSheaf_succ_of_isAffine`:
  `Hⁿ⁺¹(S_ét, F^a) = 0` for an affine scheme `S`.

## References

* The Stacks Project, Theorem 59.22.4 (tag 03P2), *Cohomology of quasi-coherent sheaves* on the
  étale site, and Proposition 35.9.3 (tag 03DW), *Quasi-coherent sheaves and topologies*, whose
  proofs reduce to this vanishing on affine objects.
* The Stacks Project, Section 21.10 (tag 03AV), *Čech cohomology and cohomology*, for the
  induction over a family of objects and coverings with vanishing higher Čech cohomology.
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

universe u

namespace Modules

variable {S : Scheme.{u}}

/-- The abelian sheaf `F^a : W ↦ Γ(W, W.hom^* F)` on the small étale site of `S` attached to a
quasi-coherent `𝒪_S`-module `F`: the restriction of the big fpqc sheaf `bigSheaf F` to the étale
`S`-schemes. -/
abbrev etaleSheaf (F : S.Modules) [F.IsQuasicoherent] :
    Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (restrictSmallEtale S).obj ((SheafOfModules.toSheaf _).obj (bigSheaf F))

/-- The underlying presheaf of `etaleSheaf F` is `bigPresheaf F` restricted to the étale
`S`-schemes. -/
lemma etaleSheaf_obj (F : S.Modules) [F.IsQuasicoherent] :
    (etaleSheaf F).obj = (Etale.forget S).op ⋙ F.bigPresheaf.presheaf :=
  rfl

/-- **Restriction of `F^a` to an étale `S`-scheme.** For an étale `S`-scheme `U`, the restriction
of `F^a` to the small étale site of `U.left` is the étale sheaf of the pullback of `F` along
`U.hom`: over an étale `U.left`-scheme `W`, the sections are `Γ(W, (W.hom ≫ U.hom)^* F)` and
`Γ(W, W.hom^* U.hom^* F)`, identified by the composition isomorphism of pullbacks
(`AlgebraicGeometry.Scheme.Modules.bigPresheafPullbackIso`). -/
def etaleSheafRestrictIso (U : S.Etale) (F : S.Modules) [F.IsQuasicoherent] :
    (Etale.sheafRestrict U AddCommGrpCat.{u}).obj (etaleSheaf F) ≅
      etaleSheaf ((pullback U.hom).obj F) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerLeft (Etale.forget U.left).op
      ((PresheafOfModules.toPresheaf _).mapIso (bigPresheafPullbackIso U.hom F)))

/-- Over an étale `U.left`-scheme `W`, the restriction isomorphism is the composition isomorphism
`(W.hom ≫ U.hom)^* F ≅ W.hom^* U.hom^* F` on global sections. -/
@[simp]
lemma etaleSheafRestrictIso_hom_hom_app_apply (U : S.Etale) (F : S.Modules) [F.IsQuasicoherent]
    (W : U.left.Etale) (s : ((Etale.sheafRestrict U AddCommGrpCat.{u}).obj (etaleSheaf F)).obj.obj
      (op W)) :
    (etaleSheafRestrictIso U F).hom.hom.app (op W) s =
      ((pullbackComp W.hom U.hom).inv.app F).app ⊤ s :=
  bigPresheafPullbackIso_hom_app_apply U.hom F (Over.mk W.hom) s

/-- Over an étale `U.left`-scheme `W`, the inverse restriction isomorphism is the composition
isomorphism `W.hom^* U.hom^* F ≅ (W.hom ≫ U.hom)^* F` on global sections. -/
@[simp]
lemma etaleSheafRestrictIso_inv_hom_app_apply (U : S.Etale) (F : S.Modules) [F.IsQuasicoherent]
    (W : U.left.Etale) (s : (etaleSheaf ((pullback U.hom).obj F)).obj.obj (op W)) :
    (etaleSheafRestrictIso U F).inv.hom.app (op W) s =
      ((pullbackComp W.hom U.hom).hom.app F).app ⊤ s :=
  bigPresheafPullbackIso_inv_app_apply U.hom F (Over.mk W.hom) s

/-- Reduction to spectra: if the étale sheaves of quasi-coherent modules on spectra have no
cohomology of degree `n` at the terminal object, then the étale sheaf of a quasi-coherent module
on any scheme has no cohomology of degree `n` at an affine étale object `V`. Replacing `V` by the
isomorphic étale scheme with underlying scheme `Spec Γ(V.left, ⊤)`, its cohomology is that of the
restricted sheaf on the localized site at `V`, that is on the small étale site of `V.left`, where
the restriction is the étale sheaf of the pullback of `F`. -/
private theorem subsingleton_H'_etaleSheaf_of_forall_spec (n : ℕ)
    (h : ∀ (R : CommRingCat.{u}) (F : (Spec R).Modules) [F.IsQuasicoherent],
      Subsingleton ((etaleSheaf F).H'.{u} n (Etale.mk (𝟙 (Spec R)))))
    (F : S.Modules) [F.IsQuasicoherent] (V : S.Etale) [IsAffine V.left] :
    Subsingleton ((etaleSheaf F).H'.{u} n V) := by
  let V' : S.Etale := Etale.mk (V.left.isoSpec.inv ≫ V.hom)
  let e : V' ≅ V := MorphismProperty.Over.isoMk V.left.isoSpec.symm rfl
  let e' : (Etale.mk (𝟙 V'.left ≫ V'.hom) : S.Etale) ≅ V' :=
    MorphismProperty.Over.isoMk (Iso.refl V'.left) (Category.id_comp _)
  have : IsGrothendieckAbelian.{u} (Sheaf ((smallEtaleTopology S).over V') AddCommGrpCat.{u}) :=
    .of_equivalence (Etale.sheafEquivOver V' AddCommGrpCat.{u}).symm
  -- Cohomology at `V'` is cohomology at the terminal object of the localized site `Over V'`,
  -- which the equivalence `Etale.overEquivalence V'` identifies with the small étale site of
  -- `V'.left = Spec Γ(V.left, ⊤)`.
  let φ : (etaleSheaf F).H'.{u} n V ≅
      (etaleSheaf ((pullback V'.hom).obj F)).H'.{u} n (Etale.mk (𝟙 V'.left)) :=
    ((etaleSheaf F).cohomologyPresheaf n).mapIso (e.op ≪≫ e'.op) ≪≫
      (((smallEtaleTopology S).cohomologyPresheafFunctorOverIso V' n).app (etaleSheaf F)).app
        (op ((Etale.overBackward V').obj (Etale.mk (𝟙 V'.left)))) ≪≫
      (TauCeti.CategoryTheory.cohomologyPresheafObjIsoSheafCongr _ _ (Etale.overEquivalence V')
        (((smallEtaleTopology S).overPullback AddCommGrpCat.{u} V').obj (etaleSheaf F)) n
        (Etale.mk (𝟙 V'.left))).symm ≪≫
      ((Sheaf.cohomologyPresheafFunctor _ n).mapIso (etaleSheafRestrictIso V' F)).app _
  have : Subsingleton ((etaleSheaf ((pullback V'.hom).obj F)).H'.{u} n
      (Etale.mk (𝟙 V'.left))) := h Γ(V.left, ⊤) _
  exact (ConcreteCategory.bijective_of_isIso φ.hom).injective.subsingleton

/-- A finite product, in the small étale site of an affine scheme `S`, of étale `S`-schemes with
affine underlying schemes has an affine underlying scheme: it is the wide fibre product over `S`,
a limit of affine schemes. -/
private theorem isAffine_pi_left [IsAffine S] {ι : Type*} [Finite ι] (V : ι → S.Etale)
    [∀ i, IsAffine (V i).left] : IsAffine (∏ᶜ V).left := by
  let F := Discrete.functor V ⋙ Etale.forget S
  let e := Over.ConstructProducts.conesEquiv S F
  have hc : IsLimit ((Etale.forget S).mapCone (limit.cone (Discrete.functor V))) :=
    isLimitOfPreserves (Etale.forget S) (limit.isLimit _)
  have hc' : IsLimit (e.inverse.obj ((Etale.forget S).mapCone (limit.cone (Discrete.functor V)))) :=
    (Cone.isLimitEquivIsTerminal _).symm
      ((Cone.isLimitEquivIsTerminal _ hc).isTerminalObj e.inverse)
  have : ∀ j, IsAffine ((Over.ConstructProducts.widePullbackDiagramOfDiagramOver S F).obj j) := by
    rintro (_ | j)
    · exact ‹IsAffine S›
    · exact ‹∀ i, IsAffine (V i).left› j
  exact Scheme.isAffine_of_isLimit _ hc'

/-- **Étale cohomology of a quasi-coherent module vanishes on affine objects.** For a
quasi-coherent `𝒪_S`-module `F` and an étale `S`-scheme `V` with `V.left` affine, the cohomology
`Hⁿ⁺¹(V, F^a)` of the étale sheaf `F^a : W ↦ Γ(W, W.hom^* F)` vanishes. -/
theorem subsingleton_H'_etaleSheaf_succ_of_isAffine (n : ℕ) (F : S.Modules) [F.IsQuasicoherent]
    (V : S.Etale) [IsAffine V.left] :
    Subsingleton ((etaleSheaf F).H'.{u} (n + 1) V) := by
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  refine subsingleton_H'_etaleSheaf_of_forall_spec (n + 1) (fun R F _ ↦ ?_) F V
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  let T : (Spec R).Etale := Etale.mk (𝟙 (Spec R))
  have hT : IsTerminal T := Etale.mkIdTerminal _
  have : CompactSpace T.left := inferInstanceAs (CompactSpace (Spec R))
  -- A single surjective étale map `W ⟶ Spec R` with `W` affine kills `x`.
  obtain ⟨W, f, hWa, hWs, hx⟩ :=
    Sheaf.exists_affine_surjective_etale_restriction_eq_zero (U := T) (etaleSheaf F) n x
  have hf : f = hT.from W := hT.hom_ext _ _
  have hW : Surjective W.hom := by
    rw [show W.hom = f.left from (MorphismProperty.Over.w f).symm.trans (Category.comp_id _)]
    exact hWs
  -- The singleton Čech complex of `F^a` for `W` is the Amitsur complex of a faithfully flat
  -- algebra.
  have hC : ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ W)).obj
      (etaleSheaf F).obj).ExactAt (n + 1) := by
    rw [etaleSheaf_obj]
    exact singletonSmallEtaleBigPresheafCech_exactAt_succ_of_isAffine R F W n
  refine TauCeti.CategoryTheory.cohomologyPresheaf_eq_zero_of_cechExactAt
    (fun _ : PUnit.{u + 1} ↦ W) hT ?_ n ?_ hC x (fun _ ↦ hf ▸ hx)
  · refine (coversTop_smallEtaleTopology_iff _).mpr fun s ↦ ?_
    obtain ⟨w, hw⟩ := hW.surj s
    exact ⟨PUnit.unit, w, hw⟩
  · -- The terms of the Čech nerve of `W` are affine, so the induction hypothesis applies.
    intro m a k hk
    have := isAffine_pi_left (fun j : Fin (m + 1) ↦ (fun _ : PUnit.{u + 1} ↦ W) (a j))
    exact ih k hk F _

/-- **Étale cohomology of a quasi-coherent module on an affine scheme.** For an affine scheme `S`
and a quasi-coherent `𝒪_S`-module `F`, the étale cohomology `Hⁿ⁺¹(S_ét, F^a)` vanishes. -/
theorem subsingleton_H_etaleSheaf_succ_of_isAffine [IsAffine S] (n : ℕ) (F : S.Modules)
    [F.IsQuasicoherent] :
    Subsingleton ((etaleSheaf F).H.{u} (n + 1)) := by
  have : IsAffine (Etale.mk (𝟙 S)).left := ‹IsAffine S›
  exact ((etaleSheaf F).subsingleton_H_iff_subsingleton_H' (n + 1) (Etale.mkIdTerminal S)).mpr
    (subsingleton_H'_etaleSheaf_succ_of_isAffine n F _)

end Modules

end AlgebraicGeometry.Scheme
