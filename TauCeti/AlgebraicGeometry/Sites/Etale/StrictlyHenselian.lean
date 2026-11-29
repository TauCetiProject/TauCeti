/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Sites.GlobalSections
public import TauCeti.RingTheory.Henselian.Strict

import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Étale stalks over a strictly henselian local ring

The geometric closed-point stalk is computed by sections over the whole spectrum.
An étale neighbourhood of the closed point has a unique section through that point.
The comparison makes global sections exact on abelian sheaves and gives vanishing in positive
derived degrees.

## Main declarations

* AlgebraicGeometry.Scheme.existsUnique_lift_localClosedPoint gives the section through a
  residue-field point, already over a henselian local base.
* AlgebraicGeometry.Scheme.localClosedPointSheafFiberIso identifies sections with the stalk.
* AlgebraicGeometry.Scheme.isZero_rightDerived_sheafSections_localClosedPoint_succ gives vanishing.

## References

* [Stacks Project, Lemma 59.55.1](https://stacks.math.columbia.edu/tag/03QO)
-/

public section

open CategoryTheory Limits Opposite IsLocalRing

namespace AlgebraicGeometry.Scheme

universe u

section ClosedPoint

variable (R : CommRingCat.{u}) [IsLocalRing R]

/-- The residue-field point of the spectrum of a local ring. -/
noncomputable def localClosedPoint : Spec (.of (ResidueField R)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

/-- The residue-field point sends the unique point of its source to the closed point. -/
theorem localClosedPoint_apply :
    localClosedPoint R default = closedPoint R :=
  PrimeSpectrum.comap_residue _ _

end ClosedPoint

section Lifting

variable {R : CommRingCat.{u}} [HenselianLocalRing R]

private lemma existsUnique_lift_localClosedPoint_affine {B : CommRingCat.{u}} (f : R ⟶ B)
    [Etale (Spec.map f)] (s : Spec (.of (ResidueField R)) ⟶ Spec B)
    (hs : s ≫ Spec.map f = localClosedPoint R) :
    ∃! g : Spec R ⟶ Spec B, g ≫ Spec.map f = 𝟙 _ ∧ localClosedPoint R ≫ g = s := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective s
  have hψ : f ≫ ψ = CommRingCat.ofHom (IsLocalRing.residue R) :=
    Spec.map_injective (by simpa only [Spec.map_comp, localClosedPoint] using hs)
  let : Algebra R B := f.hom.toAlgebra
  have : Algebra.Etale R B := RingHom.etale_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @Etale)).1 inferInstance)
  let a : B →ₐ[R] ResidueField R :=
    { toRingHom := ψ.hom
      commutes' := by
        intro r
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hψ) r }
  obtain ⟨g, hg, hg_unique⟩ := TauCeti.HenselianLocalRing.existsUnique_algHom_comp_eq a
  have hg₁ : f ≫ CommRingCat.ofHom g.toRingHom = 𝟙 R :=
    CommRingCat.hom_ext (RingHom.ext g.commutes)
  have hg₂ : CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom (IsLocalRing.residue R) = ψ :=
    CommRingCat.hom_ext (RingHom.ext (AlgHom.congr_fun hg))
  refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom), ⟨?_, ?_⟩, ?_⟩
  · rw [← Spec.map_comp, hg₁, Spec.map_id]
  · rw [localClosedPoint, ← Spec.map_comp, hg₂]
  rintro t ⟨ht₁, ht₂⟩
  obtain ⟨k, rfl⟩ := Spec.map_surjective t
  have hk₁ : f ≫ k = 𝟙 R := Spec.map_injective (by simpa only [Spec.map_comp, Spec.map_id])
  have hk₂ : k ≫ CommRingCat.ofHom (IsLocalRing.residue R) = ψ :=
    Spec.map_injective (by simpa only [Spec.map_comp, localClosedPoint] using ht₂)
  let b : B →ₐ[R] R :=
    { toRingHom := k.hom
      commutes' := by
        intro r
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hk₁) r }
  have hbg := hg_unique b (AlgHom.ext fun r ↦ DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom hk₂) r)
  exact congrArg (fun h : B →ₐ[R] R ↦ Spec.map (CommRingCat.ofHom h.toRingHom)) hbg

/-- A residue-field point of an étale scheme over a henselian local ring determines a unique
section through that point. -/
theorem existsUnique_lift_localClosedPoint {U : Scheme.{u}} (f : U ⟶ Spec R) [Etale f]
    (s : Spec (.of (ResidueField R)) ⟶ U) (hs : s ≫ f = localClosedPoint R) :
    ∃! g : Spec R ⟶ U, g ≫ f = 𝟙 _ ∧ localClosedPoint R ≫ g = s := by
  obtain ⟨B, j, _, hj, _⟩ := exists_affine_mem_range_and_range_subset
    (x := s default) (U := ⊤) (by simp)
  have hsRange : Set.range s ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x default]
  let s' := IsOpenImmersion.lift j s hsRange
  have hs' : s' ≫ j = s := IsOpenImmersion.lift_fac j s hsRange
  have hEt : Etale (j ≫ f) := inferInstance
  obtain ⟨f', hf'⟩ := Spec.map_surjective (j ≫ f)
  have : Etale (Spec.map f') := hf'.symm ▸ hEt
  have hs'' : s' ≫ Spec.map f' = localClosedPoint R := by
    rw [hf', ← Category.assoc, hs', hs]
  obtain ⟨g, ⟨hg₁, hg₂⟩, hg_unique⟩ := existsUnique_lift_localClosedPoint_affine f' s' hs''
  refine ⟨g ≫ j, ⟨?_, ?_⟩, ?_⟩
  · rwa [Category.assoc, ← hf']
  · rwa [← Category.assoc, hg₂]
  rintro t ⟨ht₁, ht₂⟩
  have htClosed : t (closedPoint R) = s default := by
    simpa only [Hom.comp_apply, localClosedPoint_apply] using
      congrArg (fun a : Spec (.of (ResidueField R)) ⟶ U ↦ a default) ht₂
  -- An open subset of a local spectrum containing the closed point is the whole spectrum.
  have htRange : Set.range t ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    apply (IsLocalRing.specializes_closedPoint x).mem_open
      (j.isOpenEmbedding.isOpen_range.preimage t.continuous)
    change t (closedPoint R) ∈ Set.range j
    rwa [htClosed]
  let t' := IsOpenImmersion.lift j t htRange
  have ht' : t' ≫ j = t := IsOpenImmersion.lift_fac j t htRange
  have ht'₁ : t' ≫ Spec.map f' = 𝟙 _ := by rwa [hf', ← Category.assoc, ht']
  have ht'₂ : localClosedPoint R ≫ t' = s' := by
    rw [← cancel_mono j, Category.assoc, ht', hs', ht₂]
  rw [← ht', hg_unique t' ⟨ht'₁, ht'₂⟩]

end Lifting

section Stalk

variable (R : CommRingCat.{u}) [TauCeti.IsStrictlyHenselianLocalRing R]

local instance : IsSepClosed (ResidueField R) :=
  TauCeti.IsStrictlyHenselianLocalRing.isSepClosed_residueField

/-- The point of the small étale site corresponding to the closed point of a strictly
henselian local spectrum. -/
noncomputable def localClosedPointEtalePoint : (smallEtaleTopology (Spec R)).Point :=
  pointSmallEtale (localClosedPoint R)

private noncomputable abbrev localClosedPointSiteObj : (Spec R).Etale :=
  Etale.mk (𝟙 (Spec R))

/-- The residue-field point as an element in the fibre of the identity étale neighbourhood. -/
noncomputable def localClosedPointFiber :
    (localClosedPointEtalePoint R).fiber.obj (Etale.mk (𝟙 (Spec R))) :=
  Over.homMk (localClosedPoint R) (Category.comp_id _)

private theorem existsUnique_map_localClosedPointFiber (U : (Spec R).Etale)
    (s : (localClosedPointEtalePoint R).fiber.obj U) :
    ∃! g : localClosedPointSiteObj R ⟶ U,
      (localClosedPointEtalePoint R).fiber.map g (localClosedPointFiber R) = s := by
  have hs : s.left ≫ U.hom = localClosedPoint R := Over.w s
  obtain ⟨g, ⟨hg₁, hg₂⟩, hg_unique⟩ := existsUnique_lift_localClosedPoint U.hom s.left hs
  refine ⟨MorphismProperty.Over.homMk g hg₁, Over.OverMorphism.ext hg₂, fun f hf ↦ ?_⟩
  apply MorphismProperty.Over.Hom.ext
  exact hg_unique f.left ⟨MorphismProperty.Over.w f, congrArg Over.Hom.left hf⟩

private noncomputable def localClosedPointSection (U : (Spec R).Etale)
    (s : (localClosedPointEtalePoint R).fiber.obj U) :
    localClosedPointSiteObj R ⟶ U :=
  (existsUnique_map_localClosedPointFiber R U s).exists.choose

private theorem localClosedPointSection_spec (U : (Spec R).Etale)
    (s : (localClosedPointEtalePoint R).fiber.obj U) :
    (localClosedPointEtalePoint R).fiber.map
      (localClosedPointSection R U s) (localClosedPointFiber R) = s :=
  (existsUnique_map_localClosedPointFiber R U s).exists.choose_spec

private theorem localClosedPointSection_unique (U : (Spec R).Etale)
    (s : (localClosedPointEtalePoint R).fiber.obj U)
    (g : localClosedPointSiteObj R ⟶ U)
    (hg : (localClosedPointEtalePoint R).fiber.map g (localClosedPointFiber R) = s) :
    localClosedPointSection R U s = g :=
  (existsUnique_map_localClosedPointFiber R U s).unique
    (localClosedPointSection_spec R U s) hg

variable (A : Type*) [Category* A] [HasColimitsOfSize.{u, u} A]

private theorem isIso_toPresheafFiber_localClosedPoint (P : (Spec R).Etaleᵒᵖ ⥤ A) :
    IsIso ((localClosedPointEtalePoint R).toPresheafFiber
      (localClosedPointSiteObj R) (localClosedPointFiber R) P) := by
  let Φ := localClosedPointEtalePoint R
  let W := localClosedPointSiteObj R
  let x := localClosedPointFiber R
  let i (U : (Spec R).Etale) (s : Φ.fiber.obj U) := localClosedPointSection R U s
  have hi (U : (Spec R).Etale) (s : Φ.fiber.obj U) : Φ.fiber.map (i U s) x = s :=
    localClosedPointSection_spec R U s
  have hcomp {U V : (Spec R).Etale} (f : U ⟶ V) (s : Φ.fiber.obj U) :
      i U s ≫ f = i V (Φ.fiber.map f s) :=
    (localClosedPointSection_unique R V _ _ (by rw [Functor.map_comp, types_comp_apply, hi])).symm
  let φ (U : (Spec R).Etale) (s : Φ.fiber.obj U) := P.map (i U s).op
  have hφ ⦃U V : (Spec R).Etale⦄ (f : U ⟶ V) (s : Φ.fiber.obj U) :
      P.map f.op ≫ φ U s = φ V (Φ.fiber.map f s) := by
    dsimp only [φ]
    rw [← P.map_comp, ← op_comp, hcomp]
  let p := Φ.presheafFiberDesc (P := P) (T := P.obj (op W)) φ hφ
  have hW : i W x = 𝟙 W := localClosedPointSection_unique R W x (𝟙 W)
    (Φ.fiber.map_id_apply W x)
  refine ⟨⟨p, ?_, ?_⟩⟩
  · dsimp only [p]
    rw [Φ.toPresheafFiber_presheafFiberDesc _ hφ]
    dsimp only [φ]
    rw [hW, op_id, P.map_id]
  · apply Φ.presheafFiber_hom_ext
    intro U s
    rw [Category.comp_id]
    dsimp only [p]
    rw [Φ.toPresheafFiber_presheafFiberDesc_assoc _ hφ]
    exact (Φ.toPresheafFiber_w (i U s) x P).trans
      (congrArg (fun v ↦ Φ.toPresheafFiber U v P) (hi U s))

/-- Over a strictly henselian local ring, the geometric closed-point stalk of a small étale
presheaf is its value on the entire spectrum. The comparison sends a section to its germ. -/
@[stacks 03QO]
noncomputable def localClosedPointPresheafFiberIso :
    (CategoryTheory.evaluation (Spec R).Etaleᵒᵖ A).obj (op (Etale.mk (𝟙 (Spec R)))) ≅
      (localClosedPointEtalePoint R).presheafFiber := by
  let η := (localClosedPointEtalePoint R).toPresheafFiberNatTrans
    (localClosedPointSiteObj R) (localClosedPointFiber R) (A := A)
  have (P : (Spec R).Etaleᵒᵖ ⥤ A) : IsIso (η.app P) :=
    isIso_toPresheafFiber_localClosedPoint R A P
  exact @asIso _ _ _ _ η ((NatTrans.isIso_iff_isIso_app η).2 this)

/-- The comparison from sections to the stalk takes the germ in the identity neighbourhood. -/
theorem localClosedPointPresheafFiberIso_hom_app (P : (Spec R).Etaleᵒᵖ ⥤ A) :
    (localClosedPointPresheafFiberIso R A).hom.app P =
      (localClosedPointEtalePoint R).toPresheafFiber (Etale.mk (𝟙 (Spec R)))
        (localClosedPointFiber R) P :=
  (rfl)

/-- Global sections on the spectrum of a strictly henselian local ring are naturally
isomorphic to the geometric closed-point stalk. -/
noncomputable def localClosedPointSheafFiberIso :
    (sheafSections (smallEtaleTopology (Spec R)) A).obj (op (Etale.mk (𝟙 (Spec R)))) ≅
      (localClosedPointEtalePoint R).sheafFiber :=
  sheafSectionsNatIsoEvaluation _ _ ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf _ _) (localClosedPointPresheafFiberIso R A) ≪≫
      (localClosedPointEtalePoint R).sheafToPresheafCompPresheafFiberIso

/-- Global sections on the small étale site of a strictly henselian local spectrum are exact
for abelian sheaves. The section functor already preserves limits. -/
instance preservesFiniteColimits_localClosedPointSheafSections :
    PreservesFiniteColimits ((sheafSections (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}).obj
      (op (Etale.mk (𝟙 (Spec R))))) :=
  preservesFiniteColimits_of_natIso (localClosedPointSheafFiberIso R AddCommGrpCat.{u}).symm

/-- The global sections functor preserves homology of short complexes of abelian sheaves. -/
instance preservesHomology_localClosedPointSheafSections :
    ((sheafSections (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}).obj
      (op (Etale.mk (𝟙 (Spec R))))).PreservesHomology := by
  let Γ := (sheafSections (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}).obj
    (op (Etale.mk (𝟙 (Spec R))))
  have : PreservesFiniteLimits Γ :=
    preservesFiniteLimits_of_natIso (localClosedPointSheafFiberIso R AddCommGrpCat.{u}).symm
  have : PreservesFiniteColimits Γ := preservesFiniteColimits_localClosedPointSheafSections R
  exact inferInstanceAs Γ.PreservesHomology

/-- Higher derived global sections on a strictly henselian local spectrum vanish. -/
theorem isZero_rightDerived_sheafSections_localClosedPoint_succ
    (F : Sheaf (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}) (n : ℕ) :
    IsZero (((sheafSections (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}).obj
      (op (Etale.mk (𝟙 (Spec R))))).rightDerived (n + 1) |>.obj F) :=
  ((sheafSections (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}).obj
    (op (Etale.mk (𝟙 (Spec R))))).isZero_rightDerived_succ F n

end Stalk

end AlgebraicGeometry.Scheme
