/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
import TauCeti.RingTheory.LocalProperties.Fiber
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-!
# The seesaw principle over an affine base

On a geometrically integral fibre universally closed over its field, a section of a trivial
line bundle is either zero or a basis. For a family with a section, this detects whether a
global section generates the line bundle once its restrictions to the fibres are trivial.

Over a reduced Noetherian affine base, the canonical degree-zero Grauert comparison lifts a basis
along the section to a global section. It therefore proves triviality for a fibrewise trivial
line bundle with finite cohomology and a trivialization along the section. For a flat projective
family this gives the seesaw equality: the class of a line bundle trivial on all geometric fibres
is the pullback of its class along the section.

## References

* B. Conrad, *Abelian Varieties* (notes by T. Feng), Theorem 3.1.1 and Exercise 3.1.4.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- Triviality on all residue fibres implies triviality on every field-valued fibre. -/
theorem pullback_eq_one_of_fiberwise_trivial
    (c : LineBundleClass X) (f : X ⟶ S)
    (hc : ∀ t, LineBundleClass.pullback (f.fiberι t) c = 1)
    {K : Type u} [Field K] (b : Spec (.of K) ⟶ S) :
    LineBundleClass.pullback (pullback.fst f b) c = 1 := by
  let t := b (IsLocalRing.closedPoint K)
  let k := Spec.map (S.descResidueField (Scheme.stalkClosedPointTo b))
  have hk : k ≫ S.fromSpecResidueField t = b :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S b
  let q : Limits.pullback f b ⟶ f.fiber t :=
    pullback.lift (pullback.fst f b) (pullback.snd f b ≫ k) (by
      rw [Category.assoc, hk, pullback.condition])
  have hq : q ≫ f.fiberι t = pullback.fst f b := pullback.lift_fst _ _ _
  rw [← hq, ← LineBundleClass.pullback_comp, hc t, LineBundleClass.pullback_one]

/-- For a universally closed, quasi-separated morphism with geometrically integral fibres,
triviality on the residue fibres is equivalent to triviality on all geometric fibres. -/
theorem fiberwise_trivial_iff_geometrically_fiberwise_trivial
    (c : LineBundleClass X) (f : X ⟶ S) [UniversallyClosed f]
    [QuasiSeparated f] [GeometricallyIntegral f] :
    (∀ t, pullback (f.fiberι t) c = 1) ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ S),
        pullback (Limits.pullback.fst f b) c = 1 := by
  refine ⟨fun hc _ _ _ b ↦ c.pullback_eq_one_of_fiberwise_trivial f hc b, fun hc t ↦ ?_⟩
  let p := f.fiberToSpecResidueField t
  let k := S.residueField t
  let K := AlgebraicClosure k
  let b : Spec (.of K) ⟶ Spec k := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let i := Limits.pullback.fst p b
  let j := Limits.pullback.snd p b
  have H : IsPullback i j p b := IsPullback.of_hasPullback p b
  have : UniversallyClosed p :=
    universallyClosed_snd f (S.fromSpecResidueField t)
  have : QuasiSeparated p :=
    inferInstanceAs (QuasiSeparated (Limits.pullback.snd f (S.fromSpecResidueField t)))
  let e : Limits.pullback p b ⟶ Limits.pullback f (b ≫ S.fromSpecResidueField t) :=
    Limits.pullback.lift (i ≫ f.fiberι t) j (by
      rw [Category.assoc, f.fiber_fac, ← Category.assoc, H.w, Category.assoc])
  have he : e ≫ Limits.pullback.fst f (b ≫ S.fromSpecResidueField t) = i ≫ f.fiberι t :=
    Limits.pullback.lift_fst _ _ _
  apply LineBundleClass.pullback_injective (k := k) (fX := p) H
  rw [pullback_one, pullback_comp, ← he, ← pullback_comp, hc, pullback_one]

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A trivial line bundle on a geometrically integral scheme universally closed over a field has
a one-dimensional space of global sections. -/
theorem finrank_cohomology_zero_eq_one_of_mk_eq_one (L : InvertibleSheaf X)
    (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [UniversallyClosed (X ↘ Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))]
    (hL : LineBundleClass.mk L = 1) : Module.finrank K (Scheme.Modules.Cohomology L.obj 0) = 1 := by
  have h : LineBundleClass.mk L = LineBundleClass.mk (InvertibleSheaf.trivial X) := by
    simpa only [LineBundleClass.mk_trivial] using hL
  obtain ⟨i⟩ := LineBundleClass.mk_eq_mk_iff.mp h
  rw [Scheme.Modules.finrank_cohomology_congr K i 0]
  exact finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral K

/-- A global section of a fibrewise trivial line bundle over a universally closed, geometrically
integral family generates the line bundle if it generates along a section of the family. -/
theorem nonvanishingLocus_eq_top_of_section_of_fiberwise_trivial (L : InvertibleSheaf X)
    (f : X ⟶ S) [UniversallyClosed f] [GeometricallyIntegral f] {e : S ⟶ X} (he : e ≫ f = 𝟙 S)
    (hL : ∀ t, LineBundleClass.pullback (f.fiberι t) (LineBundleClass.mk L) = 1)
    (s : Γ(L.obj, ⊤)) (hs : e ⁻¹ᵁ L.obj.nonvanishingLocus s = ⊤) :
    L.obj.nonvanishingLocus s = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  let t := f x
  let F := f.fiber t
  let i := f.fiberι t
  let p := f.fiberToSpecResidueField t
  let : F.Over (Spec (S.residueField t)) := f.fiberOverSpecResidueField t
  have : UniversallyClosed (F ↘ Spec (S.residueField t)) :=
    universallyClosed_snd f (S.fromSpecResidueField t)
  have : IsIntegral F := GeometricallyIntegral.isIntegral_of_subsingleton p
  let M := (InvertibleSheaf.pullback i).obj L
  have hM : LineBundleClass.mk M = 1 := by
    simpa only [LineBundleClass.pullback_mk] using hL t
  have hfield : IsField Γ(F, ⊤) :=
    F.isField_globalSections_of_isReduced_of_connectedSpace (S.residueField t)
  have hpre : i ⁻¹ᵁ L.obj.nonvanishingLocus s = ⊥ ∨
      i ⁻¹ᵁ L.obj.nonvanishingLocus s = ⊤ := by
    rw [← i.nonvanishingLocus_pullbackSections s]
    exact nonvanishingLocus_eq_bot_or_eq_top_of_isField_of_mk_eq_one hfield hM _
  have he_mem : e t ∈ L.obj.nonvanishingLocus s :=
    (e.mem_preimage (x := t)).mp (by rw [hs]; trivial)
  have het : f (e t) = t := by
    simpa using congrArg (fun g : S ⟶ S ↦ g t) he
  have hq : (f.fiberHomeo t).symm ⟨e t, het⟩ ∈ i ⁻¹ᵁ L.obj.nonvanishingLocus s := by
    rw [Scheme.Hom.mem_preimage, f.fiberι_fiberHomeo_symm]
    exact he_mem
  have htop := hpre.resolve_left fun h ↦ (h ▸ hq : _ ∈ (⊥ : F.Opens)).elim
  have hx : f.asFiber x ∈ i ⁻¹ᵁ L.obj.nonvanishingLocus s := by
    rw [htop]
    trivial
  exact (f.fiberι_asFiber x) ▸ (i.mem_preimage.mp hx)

section Affine

open Opposite TensorProduct TopologicalSpace
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

private noncomputable abbrev residueMap (p : PrimeSpectrum R) :
    Spec (.of p.asIdeal.ResidueField) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))

private theorem exists_pullbackSections_comp_ne_zero_of_surjective_cohomologyBaseChange_zero
    {K : Type u} [Field K] [Algebra R K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] {i : Y ⟶ X}
    (H : IsPullback i (Y ↘ Spec (.of K)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (L : InvertibleSheaf X) (j : Spec (.of K) ⟶ Y)
    (hL : LineBundleClass.mk ((InvertibleSheaf.pullback i).obj L) = 1)
    (hBC : Function.Surjective (cohomologyBaseChange H L.obj 0)) :
    ∃ s : Γ(L.obj, ⊤),
      j.pullbackSections ((Scheme.Modules.pullback i).obj L.obj) ⊤
        (i.pullbackSections L.obj ⊤ s) ≠ 0 := by
  by_contra! hzero
  let N := (Scheme.Modules.pullback i).obj L.obj
  obtain ⟨t, ht⟩ := (mk_eq_one_iff_exists_nonvanishingLocus_eq_top _).mp hL
  let e : ((InvertibleSheaf.pullback i).obj L).obj ≅ N :=
    eqToIso (InvertibleSheaf.pullback_obj_obj i L)
  let v : Γ(N, ⊤) := e.hom.app ⊤ t
  have hv : j.pullbackSections N ⊤ v ≠ 0 := by
    intro h
    have hh := j.nonvanishingLocus_pullbackSections (M := N) v
    have htop : N.nonvanishingLocus v = ⊤ := (nonvanishingLocus_hom_app e t).trans ht
    rw [h, nonvanishingLocus_zero, htop, Scheme.Hom.preimage_top] at hh
    have : Nonempty (Spec (.of K)) := inferInstance
    have hp : this.some ∈ (⊥ : (Spec (.of K)).Opens) := hh.symm ▸ Opens.mem_top this.some
    exact hp
  -- A section that vanishes after every ordinary pullback still vanishes on their scalar span.
  have hall (z : K ⊗[R] Cohomology L.obj 0) :
      j.pullbackSections N ⊤ (cohomologyZeroEquiv N (cohomologyBaseChange H L.obj 0 z)) = 0 := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | tmul c x =>
      rw [cohomologyBaseChange_tmul, base_smul_cohomology, ← cohomologyZeroLinearEquiv_apply,
        LinearEquiv.map_smul, cohomologyZeroLinearEquiv_apply,
        Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback]
      exact ((j.pullbackSections N ⊤).map_smulₛₗ _ _).trans (by rw [hzero, smul_zero])
  obtain ⟨z, hz⟩ := hBC ((cohomologyZeroEquiv N).symm v)
  apply hv
  simpa only [hz, AddEquiv.apply_symm_apply] using hall z

private theorem exists_sectionPullbackLinear (L : InvertibleSheaf X) {e : Spec (.of R) ⟶ X}
    (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _) :
    ∃ F : Γ(L.obj, ⊤) →ₗ[R] Γ((Scheme.Modules.pullback e).obj L.obj, ⊤),
      ∀ s, F s = e.pullbackSections L.obj ⊤ s := by
  have he' : CommSq e ((Spec (.of R)) ↘ Spec (.of R)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) := ⟨by simpa [specOverSpec_over] using he⟩
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let : IsScalarTower R Γ(X, ⊤) Γ(L.obj, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun r s ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R X L.obj r s).symm
  let N := (Scheme.Modules.pullback e).obj L.obj
  let : Algebra R Γ(Spec (.of R), e ⁻¹ᵁ ⊤) :=
    (((Spec (.of R)).baseRingToStructurePresheaf R).app (op (e ⁻¹ᵁ ⊤))).hom.toAlgebra
  let : Module R Γ(N, e ⁻¹ᵁ ⊤) := inferInstanceAs (Module R Γ(N, ⊤))
  let : IsScalarTower R Γ(Spec (.of R), e ⁻¹ᵁ ⊤) Γ(N, e ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun r s ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R (Spec (.of R)) N r s).symm
  refine ⟨e.pullbackSectionsBaseLinear L.obj ⊤ he', ?_⟩
  exact e.pullbackSectionsBaseLinear_apply L.obj ⊤ he'

private theorem exists_residueFieldSectionsEquiv (N : InvertibleSheaf (Spec (.of R)))
    (p : PrimeSpectrum R) :
    let t := residueMap p
    ∃ E : p.asIdeal.ResidueField ⊗[R] Γ(N.obj, ⊤) ≃ₗ[p.asIdeal.ResidueField]
        Γ((Scheme.Modules.pullback t).obj N.obj, ⊤),
      ∀ v : Γ(N.obj, ⊤), E (1 ⊗ₜ v) = t.pullbackSections N.obj ⊤ v := by
  let k := p.asIdeal.ResidueField
  let t := residueMap p
  let T := (Scheme.Modules.pullback t).obj N.obj
  let : Algebra R Γ(Spec (.of R), ⊤) :=
    (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let : IsScalarTower R Γ(Spec (.of R), ⊤) Γ(N.obj, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun r s ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R (Spec (.of R))
        N.obj r s).symm
  let : Algebra k Γ(Spec (.of k), t ⁻¹ᵁ ⊤) :=
    (((Spec (.of k)).baseRingToStructurePresheaf k).app (op (t ⁻¹ᵁ ⊤))).hom.toAlgebra
  let : Module k Γ(T, t ⁻¹ᵁ ⊤) := inferInstanceAs (Module k Γ(T, ⊤))
  let : IsScalarTower k Γ(Spec (.of k), t ⁻¹ᵁ ⊤) Γ(T, t ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun r s ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul k (Spec (.of k)) T r s).symm
  let : Module R Γ(T, t ⁻¹ᵁ ⊤) := Module.compHom _ (algebraMap R k)
  let : IsScalarTower R k Γ(T, t ⁻¹ᵁ ⊤) := IsScalarTower.of_compHom R k Γ(T, t ⁻¹ᵁ ⊤)
  have H : IsPullback t (Spec (.of k) ↘ Spec (.of k))
      (Spec (.of R) ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R k))) := by
    simpa [specOverSpec_over] using (IsPullback.id_horiz t).flip
  have h := t.isBaseChange_pullbackSections N.obj ⊤ H (isAffineOpen_top _)
  refine ⟨h.equiv, fun v ↦ ?_⟩
  have hv := h.equiv_tmul (1 : k) v
  rw [one_smul] at hv
  exact hv.trans (t.pullbackSectionsBaseLinear_apply N.obj ⊤ H.toCommSq v)

private theorem exists_nonzero_residueEvaluation (L : InvertibleSheaf X)
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (p : PrimeSpectrum R)
    (hL : LineBundleClass.mk
      ((InvertibleSheaf.pullback (pullback.fst (X ↘ Spec (.of R)) (residueMap p))).obj L) = 1)
    (hBC : Function.Surjective
      (cohomologyBaseChange (R := R) (R' := p.asIdeal.ResidueField)
        (IsPullback.of_hasPullback (X ↘ Spec (.of R)) (residueMap p)) L.obj 0)) :
    ∃ s : Γ(L.obj, ⊤), (residueMap p).pullbackSections ((Scheme.Modules.pullback e).obj L.obj) ⊤
      (e.pullbackSections L.obj ⊤ s) ≠ 0 := by
  let f := X ↘ Spec (.of R)
  let t := residueMap p
  let Y := Limits.pullback f t
  let i := pullback.fst f t
  let j : Spec (.of p.asIdeal.ResidueField) ⟶ Y :=
    pullback.lift (t ≫ e) (𝟙 _) (by simp [f, Category.assoc, he])
  have hj : j ≫ i = t ≫ e := pullback.lift_fst _ _ _
  obtain ⟨s, hs⟩ := exists_pullbackSections_comp_ne_zero_of_surjective_cohomologyBaseChange_zero
    (IsPullback.of_hasPullback f t) L j hL hBC
  refine ⟨s, fun hz ↦ hs ?_⟩
  -- Compare the two composites through the base-changed section.
  have hz' : (t ≫ e).pullbackSections L.obj ⊤ s = 0 := by
    apply (ConcreteCategory.bijective_of_isIso
      ((Scheme.Modules.pullbackComp t e).inv.app L.obj |>.app ⊤)).1
    have h := e.pullbackSections_comp L.obj ⊤ t s
    have h0 := ((Scheme.Modules.pullbackComp t e).inv.app L.obj |>.app ⊤).hom.map_zero
    exact h.trans (hz.trans h0.symm)
  have h₁ := ((Scheme.Modules.pullbackCongr hj).inv.app L.obj |>.app ⊤).hom.map_zero
  have h₂ := ((Scheme.Modules.pullbackComp j i).inv.app L.obj |>.app ⊤).hom.map_zero
  exact (i.pullbackSections_comp_of_eq L.obj j hj s).symm.trans
    ((congrArg _ ((congrArg _ hz').trans h₁)).trans h₂)

private theorem surjective_lTensor_sectionPullbackLinear (L : InvertibleSheaf X)
    {e : Spec (.of R) ⟶ X} (p : PrimeSpectrum R)
    (h : ∃ s : Γ(L.obj, ⊤),
      (residueMap p).pullbackSections ((Scheme.Modules.pullback e).obj L.obj) ⊤
        (e.pullbackSections L.obj ⊤ s) ≠ 0) :
    ∀ (F : Γ(L.obj, ⊤) →ₗ[R] Γ((Scheme.Modules.pullback e).obj L.obj, ⊤)),
      (∀ s, F s = e.pullbackSections L.obj ⊤ s) →
      Function.Surjective (F.lTensor p.asIdeal.ResidueField) := by
  let k := p.asIdeal.ResidueField
  let t := residueMap p
  let N : InvertibleSheaf (Spec (.of R)) := ⟨(Scheme.Modules.pullback e).obj L.obj, inferInstance⟩
  let T : InvertibleSheaf (Spec (.of k)) := ⟨(Scheme.Modules.pullback t).obj N.obj, inferInstance⟩
  intro F hF
  obtain ⟨E, hE⟩ := exists_residueFieldSectionsEquiv N p
  obtain ⟨s, hs⟩ := h
  let V := (AlgebraicGeometry.moduleSpecΓFunctor (R := .of k)).obj T.obj
  have : Module.Invertible k V := T.invertible_moduleSpecΓ_of
  have hdim : Module.finrank k Γ(T.obj, ⊤) = 1 :=
    T.obj.globalSectionsModuleSpecΓLinearEquiv.finrank_eq.trans
      (Module.Invertible.finrank_eq_one k V)
  have hs' : (E.toLinearMap.comp (F.baseChange k)) (1 ⊗ₜ s) ≠ 0 := by
    rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
      hE (F s), hF s]
    exact hs
  have hs'' : E.toLinearMap.comp (F.baseChange k) ≠ 0 :=
    fun hz ↦ hs' (by rw [hz, LinearMap.zero_apply])
  have hsurj := surjective_of_ne_zero_of_finrank_eq_one hdim hs''
  rw [← LinearMap.baseChange_eq_lTensor]
  intro z
  obtain ⟨w, hw⟩ := hsurj (E z)
  exact ⟨w, E.injective hw⟩

/-- For a line bundle trivial on each fibre over an affine base, surjective degree-zero
base change ensures that sections along a section of the family extend to global sections. -/
theorem pullbackSections_surjective_of_fiberwise_trivial (L : InvertibleSheaf X)
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (hL : ∀ p : PrimeSpectrum R, LineBundleClass.mk
      ((InvertibleSheaf.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj L) = 1)
    (hBC : ∀ p : PrimeSpectrum R, Function.Surjective
      (cohomologyBaseChange (R := R) (R' := p.asIdeal.ResidueField)
        (IsPullback.of_hasPullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) L.obj 0)) :
    Function.Surjective (e.pullbackSections L.obj ⊤) := by
  let N : InvertibleSheaf (Spec (.of R)) := ⟨(Scheme.Modules.pullback e).obj L.obj, inferInstance⟩
  obtain ⟨F, hF⟩ := exists_sectionPullbackLinear L he
  let V := (AlgebraicGeometry.moduleSpecΓFunctor (R := .of R)).obj N.obj
  have : Module.Invertible R V := N.invertible_moduleSpecΓ_of
  have hfin : Module.Finite R Γ(N.obj, ⊤) :=
    Module.Finite.equiv N.obj.globalSectionsModuleSpecΓLinearEquiv.symm
  have hsurj := (F.surjective_iff_forall_surjective_lTensor_residueField).mpr fun p ↦
    surjective_lTensor_sectionPullbackLinear L p
      (exists_nonzero_residueEvaluation L he p (hL p) (hBC p)) F hF
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨x, (hF x).symm.trans hx⟩

end

end Affine

section AffineSeesaw

open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsReduced R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- On a proper, flat, geometrically integral family over a reduced Noetherian affine base,
a line bundle with finite cohomology is trivial if it is trivial on each fibre and along
a section of the family. -/
theorem mk_eq_one_of_fiberwise_trivial (L : InvertibleSheaf X)
    [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    [GeometricallyIntegral (X ↘ Spec (.of R))]
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (hfin : ∀ n, Module.Finite R (Cohomology L.obj n))
    (hL : ∀ p, LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι p) (LineBundleClass.mk L) = 1)
    (heL : LineBundleClass.pullback e (LineBundleClass.mk L) = 1) :
    LineBundleClass.mk L = 1 := by
  let f := X ↘ Spec (.of R)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from f]
    infer_instance
  have hflat (x : X) : Module.Flat R (L.obj.presheaf.stalk x) :=
    L.obj.flat_stalk_over_base R x
  have hclass (p : PrimeSpectrum R) :
      LineBundleClass.mk ((InvertibleSheaf.pullback (Limits.pullback.fst f (residueMap p))).obj L) =
        1 := by
    simpa only [LineBundleClass.pullback_mk] using
      (LineBundleClass.mk L).pullback_eq_one_of_fiberwise_trivial f hL (residueMap p)
  have hrank (p : PrimeSpectrum R) :
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (Limits.pullback.fst f (residueMap p))).obj L.obj)
          0) = 1 := by
    let K := p.asIdeal.ResidueField
    let F := Limits.pullback f (residueMap p)
    let i := Limits.pullback.fst f (residueMap p)
    let M : InvertibleSheaf F := ⟨(Scheme.Modules.pullback i).obj L.obj, inferInstance⟩
    have : UniversallyClosed (F ↘ Spec (.of K)) := universallyClosed_snd f (residueMap p)
    have : GeometricallyIntegral (F ↘ Spec (.of K)) :=
      inferInstanceAs (GeometricallyIntegral (Limits.pullback.snd f (residueMap p)))
    have hM : LineBundleClass.mk M = LineBundleClass.mk ((InvertibleSheaf.pullback i).obj L) :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨(eqToIso (InvertibleSheaf.pullback_obj_obj i L)).symm⟩
    exact M.finrank_cohomology_zero_eq_one_of_mk_eq_one K (hM.trans (hclass p))
  have H := L.pullbackSections_surjective_of_fiberwise_trivial he hclass fun p ↦
    (bijective_cohomologyBaseChange_zero_of_isLocallyConstant L.obj hflat hfin
      (IsLocallyConstant.of_constant _ fun p q ↦ (hrank p).trans (hrank q).symm)
      (IsPullback.of_hasPullback f (residueMap p))).surjective
  have hE : LineBundleClass.mk ((InvertibleSheaf.pullback e).obj L) = 1 := by
    simpa only [LineBundleClass.pullback_mk] using heL
  obtain ⟨v, hv⟩ := (mk_eq_one_iff_exists_nonvanishingLocus_eq_top _).mp hE
  let i : ((InvertibleSheaf.pullback e).obj L).obj ≅ (Scheme.Modules.pullback e).obj L.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj e L)
  obtain ⟨s, hs⟩ := H (i.hom.app ⊤ v)
  refine (mk_eq_one_iff_exists_nonvanishingLocus_eq_top L).mpr ⟨s, ?_⟩
  apply L.nonvanishingLocus_eq_top_of_section_of_fiberwise_trivial f he hL
  rw [← e.nonvanishingLocus_pullbackSections, hs]
  exact (Scheme.Modules.nonvanishingLocus_hom_app i v).trans hv

end AffineSeesaw

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsReduced R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **Affine seesaw for projective families.** On a flat projective family with geometrically
integral fibres over a reduced Noetherian affine base, any line bundle trivial on all
geometric fibres is pulled back from its restriction along a section. -/
theorem eq_pullback_of_geometrically_fiberwise_trivial
    (c : LineBundleClass X) [X.IsProjectiveOver R] [Flat (X ↘ Spec (.of R))]
    [GeometricallyIntegral (X ↘ Spec (.of R))]
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (hC : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of R)),
      LineBundleClass.pullback (Limits.pullback.fst (X ↘ Spec (.of R)) b) c = 1) :
    c = LineBundleClass.pullback (X ↘ Spec (.of R)) (LineBundleClass.pullback e c) := by
  let f := X ↘ Spec (.of R)
  have hC' := (c.fiberwise_trivial_iff_geometrically_fiberwise_trivial f).mpr hC
  let d := c / LineBundleClass.pullback f (LineBundleClass.pullback e c)
  have hd (p : Spec (.of R)) : LineBundleClass.pullback (f.fiberι p) d = 1 := by
    have hbase : LineBundleClass.pullback ((Spec (.of R)).fromSpecResidueField p)
        (LineBundleClass.pullback e c) = 1 := Subsingleton.elim _ _
    simp only [d, div_eq_mul_inv, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv]
    rw [hC' p, LineBundleClass.pullback_comp, Scheme.Hom.fiber_fac,
      ← LineBundleClass.pullback_comp, hbase, LineBundleClass.pullback_one, inv_one, mul_one]
  have hde : LineBundleClass.pullback e d = 1 := by
    simp only [d, div_eq_mul_inv, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv]
    rw [LineBundleClass.pullback_comp e f, he, LineBundleClass.pullback_id, mul_inv_cancel]
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective d
  have hfin (n : ℕ) : Module.Finite R (Cohomology L.obj n) := inferInstance
  have hL' := L.mk_eq_one_of_fiberwise_trivial he hfin
    (by simpa only [hL] using hd) (by simpa only [hL] using hde)
  have hd' : d = 1 := hL.symm ▸ hL'
  exact div_eq_one.mp hd'

end TauCeti.AlgebraicGeometry.LineBundleClass
