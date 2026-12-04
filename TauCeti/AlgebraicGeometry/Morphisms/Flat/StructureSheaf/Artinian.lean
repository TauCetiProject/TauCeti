/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Artinian.Ring
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
import TauCeti.RingTheory.Flat.FiniteLength
import TauCeti.RingTheory.Flat.Pi
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Global functions over an Artinian local ring

For a flat, quasi-compact, separated scheme with a section over an Artinian local base,
global functions are scalars whenever the same holds on the residue fibre. The difference
of the two restrictions to each pairwise intersection in a finite affine cover, together
with evaluation on the section, detects whether a family of local functions is zero.
Flatness lets injectivity of this map lift from the residue field.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

attribute [local instance] Scheme.algebraOfOver

section AffineCover

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]

private def restrictSections {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →ₗ[R] Γ(X, V) :=
  AlgHom.toLinearMap
    { toRingHom := (X.presheaf.map (homOfLE h).op).hom
      commutes' := X.presheaf_map_algebraMap (homOfLE h) }

private def evaluateSections (s : Spec (.of R) ⟶ X) (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    {U : X.Opens} (hU : (⊤ : (Spec (.of R)).Opens) ≤ s ⁻¹ᵁ U) : Γ(X, U) →ₗ[R] R :=
  AlgHom.toLinearMap
    { toRingHom := (Scheme.ΓSpecIso (.of R)).hom.hom.comp (s.appLE U ⊤ hU).hom
      commutes' := fun r ↦ by
        let f := X ↘ Spec (.of R)
        have hw : U ≤ f ⁻¹ᵁ ⊤ := by simp
        have hUcomp : s ≫ f = 𝟙 _ := hs
        have hc : f.appLE ⊤ U hw ≫ s.appLE U ⊤ hU = 𝟙 Γ(Spec (.of R), ⊤) := by
          calc
            _ = (s ≫ f).appLE ⊤ ⊤ _ := appLE_comp_appLE s f ⊤ U ⊤ hw hU
            _ = (𝟙 _ : Spec (.of R) ⟶ Spec (.of R)).appLE ⊤ ⊤ (by simp) :=
              Scheme.Hom.congr_appLE _ hUcomp _ _ _ _
            _ = (𝟙 _ : Spec (.of R) ⟶ Spec (.of R)).appTop := Scheme.Hom.appLE_eq_app _
            _ = _ := Scheme.Hom.id_appTop
        have h : (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U hw ≫
            s.appLE U ⊤ hU ≫ (Scheme.ΓSpecIso (.of R)).hom = 𝟙 _ := by
          rw [← Category.assoc (f.appLE ⊤ U hw), hc]
          simp
        rw [Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
          Scheme.baseRingToStructurePresheaf_app_eq_appLE]
        exact ConcreteCategory.congr_hom h r }

private lemma evaluateSections_restrict (s : Spec (.of R) ⟶ X)
    (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _) {U : X.Opens}
    (hU : (⊤ : (Spec (.of R)).Opens) ≤ s ⁻¹ᵁ U) (a : Γ(X, ⊤)) :
    evaluateSections s hs hU (restrictSections (R := R) le_top a) =
      (Scheme.ΓSpecIso (.of R)).hom (s.appTop a) := by
  unfold evaluateSections restrictSections
  simp only [AlgHom.toLinearMap_apply, AlgHom.coe_mk, RingHom.comp_apply]
  congr 1
  rw [← CommRingCat.comp_apply, s.map_appLE]
  exact ConcreteCategory.congr_hom (s.appLE_eq_app (U := ⊤)) a

variable {ι : Type u} (U : ι → X.Opens) (i₀ : ι)
  (s : Spec (.of R) ⟶ X) (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _)
  (hU₀ : (⊤ : (Spec (.of R)).Opens) ≤ s ⁻¹ᵁ U i₀)

private def sectionsDifference :
    (∀ i, Γ(X, U i)) →ₗ[R] (∀ ij : ι × ι, Γ(X, U ij.1 ⊓ U ij.2)) × R :=
  (LinearMap.pi fun ij : ι × ι ↦
    (restrictSections inf_le_left).comp (LinearMap.proj ij.1) -
      (restrictSections inf_le_right).comp (LinearMap.proj ij.2)).prod
    ((evaluateSections s hs hU₀).comp (LinearMap.proj i₀))

private lemma sectionsDifference_apply (a : ∀ i, Γ(X, U i)) :
    sectionsDifference U i₀ s hs hU₀ a =
      (fun ij : ι × ι ↦ restrictSections (R := R) inf_le_left (a ij.1) -
        restrictSections (R := R) inf_le_right (a ij.2), evaluateSections s hs hU₀ (a i₀)) :=
  rfl

private lemma injective_sectionsDifference_of_isIso_appTop
    (hcover : ⨆ i, U i = ⊤) [IsIso (X ↘ Spec (.of R)).appTop] :
    Function.Injective (sectionsDifference U i₀ s hs hU₀) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf U a := by
    intro i j
    have h := congrArg (fun w : (∀ ij : ι × ι, Γ(X, U ij.1 ⊓ U ij.2)) × R ↦ w.1 (i, j)) ha
    exact sub_eq_zero.mp h
  obtain ⟨b, hb, -⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun i ↦ (U i).leTop)
    hcover.ge a hcompat
  have he := congrArg Prod.snd ha
  -- The second coordinate is evaluation of the restriction of the glued function.
  have he : evaluateSections s hs hU₀ (a i₀) = 0 := he
  rw [← hb i₀] at he
  have he' : (Scheme.ΓSpecIso (.of R)).hom (s.appTop b) = 0 := by
    simpa [restrictSections] using (evaluateSections_restrict s hs hU₀ b).symm.trans he
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (X ↘ Spec (.of R)).appTop).2 b
  have hc : c = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1
    rw [map_zero]
    have hsplit : (X ↘ Spec (.of R)).appTop ≫ s.appTop = 𝟙 _ :=
      ((⟨s, hs⟩ : SplitEpi (X ↘ Spec (.of R))).op.map Scheme.Γ).id
    have hsc : s.appTop ((X ↘ Spec (.of R)).appTop c) = c :=
      ConcreteCategory.congr_hom hsplit c
    rwa [hsc] at he'
  subst c
  funext i
  rw [Pi.zero_apply]
  simpa using (hb i).symm

private lemma isIso_appTop_of_injective_sectionsDifference
    (hcover : ⨆ i, U i = ⊤) (hinj : Function.Injective (sectionsDifference U i₀ s hs hU₀)) :
    IsIso (X ↘ Spec (.of R)).appTop := by
  let split : SplitMono (X ↘ Spec (.of R)).appTop :=
    (⟨s, hs⟩ : SplitEpi (X ↘ Spec (.of R))).op.map Scheme.Γ
  suffices hzero : ∀ a, s.appTop a = 0 → a = 0 by
    have : Mono split.retraction :=
      ConcreteCategory.mono_of_injective _ ((injective_iff_map_eq_zero s.appTop.hom).mpr hzero)
    exact IsIso.of_mono_retraction' split
  intro a ha
  have hA : sectionsDifference U i₀ s hs hU₀
      (fun i ↦ restrictSections (R := R) le_top a) = 0 := by
    rw [sectionsDifference_apply]
    ext
    · simp only [restrictSections, AlgHom.toLinearMap_apply, AlgHom.coe_mk]
      rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp, ← CommRingCat.comp_apply,
        ← X.presheaf.map_comp]
      exact sub_self _
    · simp only [evaluateSections_restrict, ha, map_zero, Prod.snd_zero]
  refine X.sheaf.eq_of_locally_eq' U ⊤ (fun i ↦ (U i).leTop) hcover.ge a 0 (fun i ↦ ?_)
  have h := congrFun (hinj (hA.trans (map_zero _).symm)) i
  rw [map_zero]
  exact h

section BaseChange

variable {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

private def baseChangedSections {W : X.Opens} (hW : IsAffineOpen W) :
    {e : (Γ(X, W) ⊗[R] S) ≃+ Γ(Y, g ⁻¹ᵁ W) //
      ∀ a b, e (a ⊗ₜ b) = algebraMap S Γ(Y, g ⁻¹ᵁ W) b * g.app W a} := by
  let : Algebra Γ(X, W) Γ(Y, g ⁻¹ᵁ W) := (g.app W).hom.toAlgebra
  let : Algebra R Γ(Y, g ⁻¹ᵁ W) :=
    ((g.app W).hom.comp (algebraMap R Γ(X, W))).toAlgebra
  have : IsScalarTower R Γ(X, W) Γ(Y, g ⁻¹ᵁ W) := .of_algebraMap_eq' rfl
  have : IsScalarTower R S Γ(Y, g ⁻¹ᵁ W) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g W H.toCommSq
  have := Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hW
  refine ⟨(TensorProduct.comm R Γ(X, W) S).toAddEquiv.trans
    (Algebra.IsPushout.equiv R S Γ(X, W) Γ(Y, g ⁻¹ᵁ W)).toAddEquiv, fun a b ↦ ?_⟩
  -- The additive equivalence uses the same underlying map as the pushout algebra equivalence.
  simpa only [AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
    TensorProduct.comm_tmul, RingHom.algebraMap_toAlgebra] using!
    Algebra.IsPushout.equiv_tmul R S Γ(X, W) Γ(Y, g ⁻¹ᵁ W) b a

private lemma baseChangedSections_tmul {W : X.Opens} (hW : IsAffineOpen W) (a : Γ(X, W)) (b : S) :
    (baseChangedSections H hW).val (a ⊗ₜ b) = algebraMap S Γ(Y, g ⁻¹ᵁ W) b * g.app W a :=
  (baseChangedSections H hW).property a b

private lemma baseChangedSections_tmul_restrictSections {V W : X.Opens} (h : V ≤ W)
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (a : Γ(X, W)) (b : S) :
    (baseChangedSections H hV).val (restrictSections (R := R) h a ⊗ₜ b) =
      restrictSections (R := S) (g.preimage_mono h) ((baseChangedSections H hW).val (a ⊗ₜ b)) := by
  simp only [baseChangedSections_tmul, ← Algebra.smul_def, map_smul]
  exact congrArg (b • ·) (ConcreteCategory.congr_hom (g.naturality (homOfLE h).op) a)

variable (s' : Spec (.of S) ⟶ Y) (hs' : s' ≫ (Y ↘ Spec (.of S)) = 𝟙 _)
  (hcomm : s' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ s)
  (hU₀' : (⊤ : (Spec (.of S)).Opens) ≤ s' ⁻¹ᵁ (g ⁻¹ᵁ U i₀))

include hcomm in
private lemma evaluateSections_pullback (x : Γ(X, U i₀)) :
    evaluateSections s' hs' hU₀' (g.app (U i₀) x) =
      algebraMap R S (evaluateSections s hs hU₀ x) := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have h : g.app (U i₀) ≫ s'.appLE _ ⊤ hU₀' =
      s.appLE (U i₀) ⊤ hU₀ ≫ q.appTop := by
    have hq : (⊤ : (Spec (.of S)).Opens) ≤ q ⁻¹ᵁ ⊤ := by simp
    calc
      _ = (s' ≫ g).appLE (U i₀) ⊤ hU₀' := (comp_appLE s' g (U i₀) ⊤ hU₀').symm
      _ = (q ≫ s).appLE (U i₀) ⊤ _ := Scheme.Hom.congr_appLE _ hcomm _ _ _ _
      _ = s.appLE (U i₀) ⊤ hU₀ ≫ q.appLE ⊤ ⊤ hq :=
        (appLE_comp_appLE q s (U i₀) ⊤ ⊤ hU₀ hq).symm
      _ = _ := congrArg (_ ≫ ·) (q.appLE_eq_app (U := ⊤))
  have e : (g.app (U i₀) ≫ s'.appLE _ ⊤ hU₀') ≫ (Scheme.ΓSpecIso (.of S)).hom =
      s.appLE (U i₀) ⊤ hU₀ ≫ (Scheme.ΓSpecIso (.of R)).hom ≫
        CommRingCat.ofHom (algebraMap R S) := by
    rw [h, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact ConcreteCategory.congr_hom e x

include H hcomm in
private lemma injective_rTensor_sectionsDifference [Finite ι]
    (hV : ∀ i, IsAffineOpen (U i)) (hV' : ∀ i j, IsAffineOpen (U i ⊓ U j))
    (hinj : Function.Injective (sectionsDifference (fun i ↦ g ⁻¹ᵁ U i) i₀ s' hs' hU₀')) :
    Function.Injective ((sectionsDifference U i₀ s hs hU₀).rTensor S) := by
  classical
  let := Fintype.ofFinite ι
  let E : ((∀ i, Γ(X, U i)) ⊗[R] S) ≃+ (∀ i, Γ(Y, g ⁻¹ᵁ U i)) :=
    (TensorProduct.piLeft R S (fun i ↦ Γ(X, U i))).toAddEquiv.trans
      (AddEquiv.piCongrRight fun i ↦ (baseChangedSections H (hV i)).val)
  let e (ij : ι × ι) : (Γ(X, U ij.1 ⊓ U ij.2) ⊗[R] S) ≃+
      Γ(Y, (g ⁻¹ᵁ U ij.1) ⊓ (g ⁻¹ᵁ U ij.2)) :=
    (baseChangedSections H (hV' ij.1 ij.2)).val
  let F : (((∀ ij : ι × ι, Γ(X, U ij.1 ⊓ U ij.2)) × R) ⊗[R] S) ≃+
      (∀ ij : ι × ι, Γ(Y, (g ⁻¹ᵁ U ij.1) ⊓ (g ⁻¹ᵁ U ij.2))) × S :=
    (TensorProduct.prodLeft R R _ _ S).toAddEquiv.trans
      (((TensorProduct.piLeft R S (fun ij : ι × ι ↦ Γ(X, U ij.1 ⊓ U ij.2))).toAddEquiv.trans
        (AddEquiv.piCongrRight e)).prodCongr (TensorProduct.lid R S).toAddEquiv)
  have hE (a : ∀ i, Γ(X, U i)) (b : S) :
      E (a ⊗ₜ b) = fun i ↦ (baseChangedSections H (hV i)).val (a i ⊗ₜ b) := by
    funext i
    simp [E, AddEquiv.piCongrRight_apply, LinearEquiv.piCongrRight_apply]
  have hF (a : (∀ ij : ι × ι, Γ(X, U ij.1 ⊓ U ij.2)) × R) (b : S) :
      F (a ⊗ₜ b) = (fun ij ↦ e ij (a.1 ij ⊗ₜ b), a.2 • b) := by
    obtain ⟨c, r⟩ := a
    unfold F
    rw [AddEquiv.trans_apply]
    simp only [LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
      TensorProduct.prodLeft_tmul]
    dsimp only [AddEquiv.prodCongr, AddEquiv.coe_mk, Equiv.prodCongr_apply]
    apply Prod.ext
    · funext ij
      simp [AddEquiv.piCongrRight_apply, LinearEquiv.piCongrRight_apply]
    · exact TensorProduct.lid_tmul b r
  have h (z : (∀ i, Γ(X, U i)) ⊗[R] S) :
      F ((sectionsDifference U i₀ s hs hU₀).rTensor S z) =
        sectionsDifference (fun i ↦ g ⁻¹ᵁ U i) i₀ s' hs' hU₀' (E z) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      -- The comparison is local on the affine charts and their intersections.
      rw [LinearMap.rTensor_tmul, hE, hF, sectionsDifference_apply, sectionsDifference_apply]
      apply Prod.ext
      · funext ij
        simp only [sub_tmul, map_sub]
        exact congrArg₂ (· - ·)
          (baseChangedSections_tmul_restrictSections H inf_le_left (hV' ij.1 ij.2) (hV ij.1) _ b)
          (baseChangedSections_tmul_restrictSections H inf_le_right (hV' ij.1 ij.2) (hV ij.2) _ b)
      · -- Project to evaluation on the chart containing the section.
        simp only [baseChangedSections_tmul]
        rw [← Algebra.smul_def, map_smul,
          evaluateSections_pullback U i₀ s hs hU₀ s' hs' hcomm hU₀', Algebra.smul_def, smul_eq_mul,
          mul_comm]
  intro x y hxy
  exact E.injective (hinj ((h x).symm.trans ((congrArg F hxy).trans (h y))))

end BaseChange

end AffineCover

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- A flat, quasi-compact separated scheme with a section over an Artinian local ring has only
constant global functions if its residue fibre does. -/
theorem isIso_appTop_of_isArtinianRing_of_isIso_appTop_pullback_residue
    [IsLocalRing R] [IsArtinianRing R] (f : X ⟶ Spec (.of R)) [Flat f]
    [CompactSpace X] [IsSeparated f] (s : Spec (.of R) ⟶ X) (hs : s ≫ f = 𝟙 _)
    [IsIso (pullback.snd f (Spec.map
      (CommRingCat.ofHom (IsLocalRing.residue R)))).appTop] :
    IsIso f.appTop := by
  classical
  let : X.Over (Spec (.of R)) := ⟨f⟩
  let k := IsLocalRing.ResidueField R
  let q : Spec (.of k) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let Y := pullback f q
  let : Y.Over (Spec (.of k)) := ⟨pullback.snd f q⟩
  let hf : SplitEpi f := ⟨s, hs⟩
  let s' := (hf.pullback q).section_
  let V := X.affineCover.finiteSubcover
  let U : V.I₀ → X.Opens := fun i ↦ (V.f i).opensRange
  let i₀ := V.idx (s (IsLocalRing.closedPoint R))
  have hU₀ : (⊤ : (Spec (.of R)).Opens) ≤ s ⁻¹ᵁ U i₀ :=
    (Scheme.preimage_eq_top_of_closedPoint_mem s (V.covers _)).ge
  have hU₀' : (⊤ : (Spec (.of k)).Opens) ≤ s' ⁻¹ᵁ (pullback.fst f q ⁻¹ᵁ U i₀) := by
    rw [← Scheme.Hom.comp_preimage, hf.pullback_section_fst q, Scheme.Hom.comp_preimage,
      top_le_iff.mp hU₀, Scheme.Hom.preimage_top]
  have hcover : ⨆ i, U i = ⊤ := V.isOpenCover_opensRange.iSup_eq_top
  have hV (i : V.I₀) : IsAffineOpen (U i) := isAffineOpen_opensRange (V.f i)
  have : Scheme.IsSeparated X := Scheme.IsSeparated.of_isSeparated f
  have hV' (i j : V.I₀) : IsAffineOpen (U i ⊓ U j) := (hV i).inf (hV j)
  have hsection : s' ≫ (Y ↘ Spec (.of k)) = 𝟙 _ := (hf.pullback q).id
  have hcover' : ⨆ i, pullback.fst f q ⁻¹ᵁ U i = ⊤ :=
    (pullback.fst f q).iSup_preimage_eq_top hcover
  have : IsIso (Y ↘ Spec (.of k)).appTop := inferInstanceAs (IsIso (pullback.snd f q).appTop)
  have hinj := injective_sectionsDifference_of_isIso_appTop _ i₀ s' hsection hU₀' hcover'
  have hκ := injective_rTensor_sectionsDifference U i₀ s hs hU₀ (IsPullback.of_hasPullback f q)
    s' hsection (hf.pullback_section_fst q) hU₀' hV hV' hinj
  have (ij : V.I₀ × V.I₀) : Module.Flat R Γ(X, U ij.1 ⊓ U ij.2) := by
    rw [← RingHom.flat_algebraMap_iff, Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
      Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    apply RingHom.Flat.comp
    · exact RingHom.Flat.of_bijective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)
    · exact f.flat_appLE (isAffineOpen_top _) (hV' _ _) _
  have hR := Module.Flat.injective_rTensor_of_isFiniteLength hκ
    ((isArtinianRing_iff_isFiniteLength (R := R)).mp inferInstance)
  refine isIso_appTop_of_injective_sectionsDifference U i₀ s hs hU₀ hcover ?_
  intro a b hab
  apply (TensorProduct.rid R _).symm.injective
  apply hR
  simpa using congrArg (fun w ↦ w ⊗ₜ[R] (1 : R)) hab

end

end AlgebraicGeometry.Scheme.Hom
