/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.IdealTorsion
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.PowerHomology

/-!
# Cohomology of ideal décalage

For an invertible ideal `I`, cohomology in degree `n` is the `n`-th twist of
`Hⁿ(C) / Hⁿ(C)[I]`, naturally in a termwise ideal-torsion-free complex `C`.
This is the module version of Bhatt–Morrow–Scholze, Lemma 6.4.
-/

public section

open CategoryTheory HomologicalComplex Submodule

universe u

namespace CochainComplex

open DecalageFiltration

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The morphism on quotients by ideal torsion induced by a linear map. -/
noncomputable def idealTorsionQuotientMap {X Y : ModuleCat.{u} R} (g : X ⟶ Y) :
    ModuleCat.of R (X ⧸ torsionBySet R X I) ⟶ ModuleCat.of R (Y ⧸ torsionBySet R Y I) :=
  ModuleCat.ofHom ((torsionBySet R X I).mapQ _ g.hom (by
    intro x hx
    rw [mem_comap, mem_torsionBySet_iff]
    intro a
    rw [← map_smul, (mem_torsionBySet_iff _ _).mp hx a, map_zero]))

@[reassoc]
lemma idealTorsionπ_naturality {X Y : ModuleCat.{u} R} (g : X ⟶ Y) :
    idealTorsionπ I X ≫ idealTorsionQuotientMap I g = g ≫ idealTorsionπ I Y := by
  ext x
  rfl

variable [Module.Invertible R I] {C D : CochainComplex (ModuleCat.{u} R) ℤ}
  (hC : ∀ n, torsionBySet R (C.X n) I = ⊥)
  (hD : ∀ n, torsionBySet R (D.X n) I = ⊥)

/-- Degree-`n` cohomology modulo ideal torsion, twisted by the `n`-th power. -/
noncomputable abbrev twistedHomologyQuotient (C : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :=
  (idealTwist I ^ n).functor.obj
    (ModuleCat.of R (C.homology n ⧸ torsionBySet R (C.homology n) I))

private noncomputable def levelProjection (n : ℤ) :
    ((idealFiltration I hC).level n).homology n ⟶ twistedHomologyQuotient I C n :=
  (powerHomologyIso (idealTwist I) (idealTwistMul I)
    (fun i ↦ mono_idealTwistMul I (C.X i) (hC i)) n n).hom ≫
      (idealTwist I ^ n).functor.map (idealTorsionπ I (C.homology n))

private lemma exists_homologyIdealDecalageEquiv (n : ℤ) :
    ∃ e : (idealDecalage I hC).homology n ≃ₗ[R] twistedHomologyQuotient I C n,
      ∀ x, e ((idealFiltration I hC).fromLevel n x) = levelProjection I hC n x := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  let h := fun j ↦ mono_idealTwistMul I (C.X j) (hC j)
  exact ⟨homologyPowerEquiv (idealTwist I) (idealTwistMul I) h i
    (idealTorsionπ I _) (idealTwistQuotientι I _) (idealTwistQuotient_fac I _),
    homologyPowerEquiv_fromLevel _ _ _ _ _ _ _⟩

/-- Cohomology of décalage is cohomology modulo ideal torsion with its natural twist. -/
noncomputable def homologyIdealDecalageEquiv (n : ℤ) :
    (idealDecalage I hC).homology n ≃ₗ[R] twistedHomologyQuotient I C n :=
  (exists_homologyIdealDecalageEquiv I hC n).choose

lemma homologyIdealDecalageEquiv_fromLevel (n : ℤ)
    (x : ((idealFiltration I hC).level n).homology n) :
    homologyIdealDecalageEquiv I hC n ((idealFiltration I hC).fromLevel n x) =
      (idealTwist I ^ n).functor.map (idealTorsionπ I (C.homology n))
        ((powerHomologyIso (idealTwist I) (idealTwistMul I)
          (fun i ↦ mono_idealTwistMul I (C.X i) (hC i)) n n).hom x) :=
  (exists_homologyIdealDecalageEquiv I hC n).choose_spec x

private lemma levelProjection_naturality (φ : C ⟶ D) (n : ℤ) :
    homologyMap (((idealTwist I ^ n).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) n ≫
      levelProjection I hD n = levelProjection I hC n ≫
        (idealTwist I ^ n).functor.map (idealTorsionQuotientMap I (homologyMap φ n)) := by
  let F := (idealTwist I ^ n).functor
  have h : homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) n ≫
      ((D.sc n).mapHomologyIso F).hom =
      ((C.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap φ n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map φ) F
  unfold levelProjection powerHomologyIso
  erw [← Category.assoc, h, Category.assoc, ← Functor.map_comp]
  conv_rhs => erw [Category.assoc, ← Functor.map_comp, idealTorsionπ_naturality]
  rfl

lemma homologyIdealDecalageEquiv_naturality (φ : C ⟶ D) (n : ℤ)
    (x : (idealDecalage I hC).homology n) :
    homologyIdealDecalageEquiv I hD n (homologyMap (idealDecalageMap I hC hD φ) n x) =
      (idealTwist I ^ n).functor.map (idealTorsionQuotientMap I (homologyMap φ n))
        (homologyIdealDecalageEquiv I hC n x) := by
  obtain ⟨z, rfl⟩ := (idealFiltration I hC).fromLevel_surjective n x
  unfold idealDecalageMap powersMap
  erw [fromLevel_naturality, homologyIdealDecalageEquiv_fromLevel,
    homologyIdealDecalageEquiv_fromLevel]
  exact ConcreteCategory.congr_hom (levelProjection_naturality I hC hD φ n) z

end CochainComplex
