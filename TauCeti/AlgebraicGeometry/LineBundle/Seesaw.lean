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
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.RingTheory.LocalProperties.Fiber
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

/-!
# The seesaw principle

Let `f : X ⟶ S` be universally closed with geometrically integral fibres, let `e` be a section of
`f`, and let `L` be a line bundle on `X` that is trivial on every fibre of `f`. A global section
of `L` that generates `L` along `e` generates `L` everywhere
(`InvertibleSheaf.nonvanishingLocus_eq_top_of_section_of_fiberwise_trivial`).
The input, imported from `TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus`, is that on an
integral fibre universally closed over its residue field a section of a trivial line bundle is
either zero or nowhere vanishing.

Over an affine base `Spec R`, let `L` be trivial on every residue fibre. If the degree-zero base
change maps of `L` to the residue fields are surjective, every section of `L` along `e` lifts to a
global section
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackSections_surjective_of_fiberwise_trivial`).
When `R` is reduced and Noetherian and `X ⟶ Spec R` is proper, flat and geometrically integral,
fibrewise triviality makes the degree-zero cohomology of every residue fibre one-dimensional, so
for a line bundle with finite cohomology the canonical degree-zero Grauert comparison gives this
surjectivity. Such a line bundle is therefore trivial once it is moreover trivial along `e`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_one_of_fiberwise_trivial`); the cohomology of
a line bundle on a proper scheme over a Noetherian ring is finite. For a flat proper family with
geometrically integral fibres this gives the seesaw equality
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_pullback_of_geometrically_fiberwise_trivial`): the
class of a line bundle trivial on all geometric fibres is the pullback of its class along `e`.

Over a non-affine base the affine statements are glued. Let `π : X ⟶ S` have a section `e` and
satisfy `π_* 𝒪_X = 𝒪_S`, in the form that every `π.app V : Γ(S, V) ⟶ Γ(X, π⁻¹ V)` is surjective.
Then a section of a line bundle `L` over `π⁻¹ W`, on which `L` is trivial, is determined by its
pullback along `e` (`TauCeti.AlgebraicGeometry.InvertibleSheaf.eq_of_pullbackSectionsLE_eq`): the
difference of two such sections is a function on `π⁻¹ W`, hence pulled back from `W`, where `e`
recovers it. So if `L` is trivial over `π⁻¹ U` for every member `U` of an open cover of `S`, and
along `e`, then local sections pulling back to a fixed generator of `e^* L` glue to a nowhere
vanishing global section, and `L` is trivial
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_one_of_pullback_ι_eq_one`). Combined with the
affine seesaw over the affine opens of `S`, this proves the seesaw over every reduced locally
Noetherian base for a proper flat family with geometrically integral fibres and `π_* 𝒪_X = 𝒪_S`
(`LineBundleClass.eq_pullback_of_geometrically_fiberwise_trivial_of_surjective_app`, in the
namespace `TauCeti.AlgebraicGeometry`).

Over a field `K`, `π_* 𝒪 = 𝒪` holds for the projection `S ×_K X ⟶ S` whenever `X` is proper and
geometrically integral with a rational point
(`TauCeti.AlgebraicGeometry.isIso_app_pullback_fst_of_section`), so the seesaw holds for this
projection over every reduced locally Noetherian `K`-scheme `S`
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_pullback_fst_of_geometrically_fiberwise_trivial`).
This is the seesaw principle used to prove the theorem of the cube over a field.

## References

* B. Conrad, *Abelian Varieties* (notes by T. Feng), Theorem 3.1.1 and Exercise 3.1.4.
* D. Mumford, *Abelian Varieties*, §5, Corollary 6 (the seesaw theorem).
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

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
  -- By surjectivity the pullbacks of the classes on `X` span `H⁰(Y, N)` over `K`, and a section
  -- that vanishes after every such pullback still vanishes on their span.
  have hspan : Submodule.span K (Set.range (i.cohomologyPullback L.obj 0)) = ⊤ :=
    (range_cohomologyBaseChange H L.obj 0).symm.trans (LinearMap.range_eq_top.mpr hBC)
  have hall (y : Cohomology N 0) : j.pullbackSections N ⊤ (cohomologyZeroEquiv N y) = 0 := by
    induction hspan ▸ Submodule.mem_top (x := y) using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x, rfl⟩ := hx
      rw [Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback]
      exact hzero _
    | zero => rw [map_zero, map_zero]
    | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul c x _ hx =>
      rw [base_smul_cohomology, ← cohomologyZeroLinearEquiv_apply, LinearEquiv.map_smul,
        cohomologyZeroLinearEquiv_apply]
      exact ((j.pullbackSections N ⊤).map_smulₛₗ _ _).trans (by rw [hx, smul_zero])
  apply hv
  simpa only [AddEquiv.apply_symm_apply] using hall ((cohomologyZeroEquiv N).symm v)

private theorem exists_sectionPullbackLinear (L : InvertibleSheaf X) {e : Spec (.of R) ⟶ X}
    (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _) :
    ∃ F : Γ(L.obj, ⊤) →ₗ[R] Γ((Scheme.Modules.pullback e).obj L.obj, ⊤),
      ∀ s, F s = e.pullbackSections L.obj ⊤ s := by
  have : e.IsOver (Spec (.of R)) := ⟨by simpa [specOverSpec_over] using he⟩
  refine ⟨{ toFun := e.pullbackSections L.obj ⊤, map_add' := map_add _, map_smul' := ?_ },
    fun _ ↦ rfl⟩
  -- `R` acts on both sides through global functions, which `e` preserves as it lies over `Spec R`.
  intro r s
  exact ((e.pullbackSections L.obj ⊤).map_smulₛₗ _ s).trans
    (congrArg (· • e.pullbackSections L.obj ⊤ s) (e.appTop_baseRingToGlobalSections r))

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
  let := sectionsBaseModule k T (t ⁻¹ᵁ ⊤)
  have : IsScalarTower k Γ(Spec (.of k), t ⁻¹ᵁ ⊤) Γ(T, t ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module R Γ(T, t ⁻¹ᵁ ⊤) := Module.compHom _ (algebraMap R k)
  have : IsScalarTower R k Γ(T, t ⁻¹ᵁ ⊤) := IsScalarTower.of_compHom R k Γ(T, t ⁻¹ᵁ ⊤)
  have H : IsPullback t (Spec (.of k) ↘ Spec (.of k))
      (Spec (.of R) ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R k))) := by
    simpa [specOverSpec_over] using (IsPullback.id_horiz t).flip
  have h := t.isBaseChange_pullbackSections N.obj ⊤ H (isAffineOpen_top _)
  refine ⟨h.equiv.trans (globalSectionsLinearEquivSectionsBaseTop k T).symm, fun v ↦ ?_⟩
  have hv := h.equiv_tmul (1 : k) v
  rw [one_smul] at hv
  exact (globalSectionsLinearEquivSectionsBaseTop_symm_apply k T _).trans
    (hv.trans (t.pullbackSectionsBaseLinear_apply N.obj ⊤ H.toCommSq v))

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
    pullbackSection f t (t ≫ e) (by simp [f, Category.assoc, he])
  have hj : j ≫ i = t ≫ e := pullbackSection_fst _ _ _ _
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

section LocalToGlobal

open _root_.AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} {π : X ⟶ S} {e : S ⟶ X}

/-- A section `e` of `π` maps every open `W` of `S` into `π⁻¹ W`. -/
private lemma le_preimage_preimage_of_comp_eq_id (he : e ≫ π = 𝟙 S) (W : S.Opens) :
    W ≤ e ⁻¹ᵁ π ⁻¹ᵁ W := by
  intro x hx
  rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, he]
  exact hx

/-- Along a section `e` of `π`, the pullback of a function pulled back along `π` is the function
itself. -/
private lemma appLE_app_of_comp_eq_id (he : e ≫ π = 𝟙 S) (W : S.Opens)
    (h : W ≤ e ⁻¹ᵁ π ⁻¹ᵁ W) (g : Γ(S, W)) : e.appLE (π ⁻¹ᵁ W) W h (π.app W g) = g := by
  have key : ∀ (f : S ⟶ S) (_ : f = 𝟙 S) (h' : W ≤ f ⁻¹ᵁ W), f.appLE W W h' g = g := by
    rintro f rfl h'
    change (S.presheaf.map (𝟙 (Opposite.op W))) g = g
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appLE e π W W h]
  exact key _ he h

/-- **The restriction of a line bundle to an open is trivial exactly when the line bundle has a
section over that open vanishing nowhere on it.** -/
theorem pullback_ι_mk_eq_one_iff (L : InvertibleSheaf X) (V : X.Opens) :
    LineBundleClass.pullback V.ι (LineBundleClass.mk L) = 1 ↔
      ∃ t : Γ(L.obj, V), V ≤ L.obj.nonvanishingLocus t := by
  let i := eqToIso (InvertibleSheaf.pullback_obj_obj V.ι L)
  have hι (t : Γ(L.obj, V)) : ((Scheme.Modules.pullback V.ι).obj L.obj).nonvanishingLocus
      (V.ι.pullbackSectionsLE L.obj V ⊤ (by simp) t) = V.ι ⁻¹ᵁ L.obj.nonvanishingLocus t := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
  rw [LineBundleClass.pullback_mk, mk_eq_one_iff_exists_nonvanishingLocus_eq_top]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht⟩ := (bijective_pullbackSectionsLE_ι L.obj V ⊤ rfl).surjective (i.hom.app ⊤ s)
    refine ⟨t, fun x hx ↦ ?_⟩
    have hx' : (⟨x, hx⟩ : V.toScheme) ∈ V.ι ⁻¹ᵁ L.obj.nonvanishingLocus t := by
      rw [← hι, ht, nonvanishingLocus_hom_app, hs]
      trivial
    exact hx'
  · rintro ⟨t, ht⟩
    refine ⟨i.inv.app ⊤ (V.ι.pullbackSectionsLE L.obj V ⊤ (by simp) t), ?_⟩
    rw [← Iso.symm_hom, nonvanishingLocus_hom_app, hι, eq_top_iff]
    rintro ⟨x, hx⟩ -
    exact ht hx

/-- **Sections are determined along a section of the base.** Let `π : X ⟶ S` have a section `e`,
and let `W` be an open of `S` over which every function on `π⁻¹ W` is pulled back from `W`. If a
line bundle `L` on `X` is trivial over `π⁻¹ W`, two of its sections over `π⁻¹ W` with the same
pullback along `e` are equal. -/
theorem eq_of_pullbackSectionsLE_eq (he : e ≫ π = 𝟙 S) {W : S.Opens}
    (hπ : Function.Surjective (π.app W)) {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    (hW : W ≤ e ⁻¹ᵁ π ⁻¹ᵁ W) {t : Γ(L, π ⁻¹ᵁ W)} (ht : π ⁻¹ᵁ W ≤ L.nonvanishingLocus t)
    {s s' : Γ(L, π ⁻¹ᵁ W)}
    (h : e.pullbackSectionsLE L (π ⁻¹ᵁ W) W hW s = e.pullbackSectionsLE L (π ⁻¹ᵁ W) W hW s') :
    s = s' := by
  -- The difference `s - s'` is a function `f` times the generator `t`, and `f` comes from `S`.
  obtain ⟨f, hf⟩ := surjective_smul_of_le_nonvanishingLocus ht (s - s')
  obtain ⟨g, rfl⟩ := hπ f
  beta_reduce at hf
  have hzero : g • e.pullbackSectionsLE L (π ⁻¹ᵁ W) W hW t = 0 := by
    have h1 := congrArg (e.pullbackSectionsLE L (π ⁻¹ᵁ W) W hW) hf
    rw [map_sub, h, sub_self, map_smulₛₗ, appLE_app_of_comp_eq_id he W hW] at h1
    exact h1
  have hnv : W ≤ ((Scheme.Modules.pullback e).obj L).nonvanishingLocus
      (e.pullbackSectionsLE L (π ⁻¹ᵁ W) W hW t) := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
    exact le_inf le_rfl (hW.trans (Scheme.Hom.preimage_mono _ ht))
  have hg : g = 0 := injective_smul_of_le_nonvanishingLocus hnv (hzero.trans (zero_smul _ _).symm)
  rw [← sub_eq_zero, ← hf, hg, map_zero, zero_smul]

/-- **Trivializations along a section extend over the preimage.** Let `π : X ⟶ S` have a section
`e`, and let `L` be a line bundle on `X` trivial over `π⁻¹ W`. Every section of `e^* L` over `W`
vanishing nowhere on `W` is the pullback along `e` of a section of `L` over `π⁻¹ W` vanishing
nowhere on `π⁻¹ W`. -/
theorem exists_pullbackSectionsLE_eq_of_le_nonvanishingLocus (he : e ≫ π = 𝟙 S) {W : S.Opens}
    (hW : W ≤ e ⁻¹ᵁ π ⁻¹ᵁ W) {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L] {t : Γ(L, π ⁻¹ᵁ W)}
    (ht : π ⁻¹ᵁ W ≤ L.nonvanishingLocus t) {σ : Γ((Scheme.Modules.pullback e).obj L, W)}
    (hσ : W ≤ ((Scheme.Modules.pullback e).obj L).nonvanishingLocus σ) :
    ∃ s : Γ(L, π ⁻¹ᵁ W), π ⁻¹ᵁ W ≤ L.nonvanishingLocus s ∧
      e.pullbackSectionsLE L (π ⁻¹ᵁ W) W hW s = σ := by
  -- Rescale `t` by the function from `W` comparing its pullback with `σ`.
  have hgen : W ≤ ((Scheme.Modules.pullback e).obj L).nonvanishingLocus
      (e.pullbackSectionsLE L _ W hW t) := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
    exact le_inf le_rfl (hW.trans (Scheme.Hom.preimage_mono _ ht))
  obtain ⟨c, hc⟩ := surjective_smul_of_le_nonvanishingLocus hgen σ
  beta_reduce at hc
  refine ⟨π.app W c • t, ?_, by rw [map_smulₛₗ, appLE_app_of_comp_eq_id he, hc]⟩
  have hbasic : W ≤ S.basicOpen c := by
    have h1 := congrArg ((Scheme.Modules.pullback e).obj L).nonvanishingLocus hc
    rw [nonvanishingLocus_smul] at h1
    exact hσ.trans (h1.symm.le.trans inf_le_left)
  rw [nonvanishingLocus_smul, ← Scheme.preimage_basicOpen]
  exact le_inf (Scheme.Hom.preimage_mono _ hbasic) ht

end LocalToGlobal

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsReduced R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **Affine seesaw.** On a flat proper family with geometrically integral fibres over a reduced
Noetherian affine base, any line bundle trivial on all geometric fibres is pulled back from its
restriction along a section. -/
theorem eq_pullback_of_geometrically_fiberwise_trivial
    (c : LineBundleClass X) [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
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
  have hL' := L.mk_eq_one_of_fiberwise_trivial he
    (fun n ↦ _root_.AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper R L.obj n)
    (by simpa only [hL] using hd) (by simpa only [hL] using hde)
  have hd' : d = 1 := hL.symm ▸ hL'
  exact div_eq_one.mp hd'

section Global

variable {S X : Scheme.{u}}

/-- A line-bundle class pulled back from the base is trivial on every fibre over a field. -/
private lemma pullback_fst_pullback_eq_one (π : X ⟶ S) (c : LineBundleClass S) (K : Type u)
    [Field K] (s : Spec (.of K) ⟶ S) :
    LineBundleClass.pullback (Limits.pullback.fst π s) (LineBundleClass.pullback π c) = 1 := by
  rw [LineBundleClass.pullback_comp, Limits.pullback.condition, ← LineBundleClass.pullback_comp,
    Subsingleton.elim (LineBundleClass.pullback s c) 1, LineBundleClass.pullback_one]

/-- **Triviality along a section is local on the base.** Let `π : X ⟶ S` have a section `e` and
satisfy `π_* 𝒪_X = 𝒪_S`, in the form that every `π.app V` is surjective. If a line-bundle class
`c` on `X` is trivial over `π⁻¹ Uᵢ` for every member of an open cover `(Uᵢ)` of `S`, and its
pullback along `e` is trivial, then `c` is trivial. -/
theorem eq_one_of_pullback_ι_eq_one {π : X ⟶ S} {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (hπ : ∀ V, Function.Surjective (π.app V)) (c : LineBundleClass X) {ι : Type*}
    (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤)
    (hloc : ∀ i, LineBundleClass.pullback (π ⁻¹ᵁ U i).ι c = 1)
    (hec : LineBundleClass.pullback e c = 1) : c = 1 := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  choose t ht using fun i ↦ (InvertibleSheaf.pullback_ι_mk_eq_one_iff L _).mp (hloc i)
  rw [LineBundleClass.pullback_mk] at hec
  obtain ⟨σ₀, hσ₀⟩ := (InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top _).mp hec
  -- Fix a generator `σ` of `e^* L`, and lift its restrictions to generators over the `π⁻¹ Uᵢ`.
  let E := (Scheme.Modules.pullback e).obj L.obj
  let σ : Γ(E, ⊤) := (eqToIso (InvertibleSheaf.pullback_obj_obj e L)).hom.app ⊤ σ₀
  have hσ : E.nonvanishingLocus σ = ⊤ := by
    rw [nonvanishingLocus_hom_app]
    exact hσ₀
  have hW (W : S.Opens) := InvertibleSheaf.le_preimage_preimage_of_comp_eq_id he W
  choose s hsgen hs using fun i ↦
    InvertibleSheaf.exists_pullbackSectionsLE_eq_of_le_nonvanishingLocus he (hW (U i)) (ht i)
      (σ := E.presheaf.map (homOfLE le_top : U i ⟶ ⊤).op σ)
      (by rw [nonvanishingLocus_map, hσ, inf_top_eq])
  -- The local lifts agree on overlaps, since they all pull back to `σ`.
  have key (W : S.Opens) (k : ι) (hk : W ≤ U k) :
      e.pullbackSectionsLE L.obj (π ⁻¹ᵁ W) W (hW W)
        (L.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π hk)).op (s k)) =
        E.presheaf.map (homOfLE le_top : W ⟶ ⊤).op σ := by
    rw [Scheme.Hom.pullbackSectionsLE_map _ _ _ _ (hk.trans (hW (U k))),
      ← Scheme.Hom.presheaf_map_pullbackSectionsLE _ _ _ _ (hW (U k)) (homOfLE hk), hs k,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hcompat : TopCat.Presheaf.IsCompatible L.obj.presheaf (fun i ↦ π ⁻¹ᵁ U i) s := by
    intro i j
    have hij : U i ⊓ U j ≤ U i := inf_le_left
    have htij : π ⁻¹ᵁ (U i ⊓ U j) ≤ L.obj.nonvanishingLocus
        (L.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π hij)).op (t i)) := by
      rw [nonvanishingLocus_map]
      exact le_inf le_rfl ((Scheme.Hom.preimage_mono _ hij).trans (ht i))
    exact InvertibleSheaf.eq_of_pullbackSectionsLE_eq he (hπ _) _ htij
      ((key _ i inf_le_left).trans (key _ j inf_le_right).symm)
  -- The glued section vanishes nowhere.
  have hcover : (⊤ : X.Opens) ≤ ⨆ i, π ⁻¹ᵁ U i := by
    rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) (fun i ↦ π ⁻¹ᵁ U i) ⊤
    (fun i ↦ homOfLE le_top) hcover s hcompat
  refine LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus g
    (hcover.trans (iSup_le fun i ↦ ?_))
  have h1 := nonvanishingLocus_map (M := L.obj) (homOfLE le_top : π ⁻¹ᵁ U i ⟶ ⊤) g
  rw [hg i] at h1
  exact (hsgen i).trans (h1.le.trans inf_le_right)

/-- Over an affine open `U` of a reduced locally Noetherian base, a line-bundle class trivial on
the geometric fibres and along a section is trivial over `π⁻¹ U`: this is the affine seesaw for
`π⁻¹ U ⟶ U`. -/
private lemma pullback_ι_eq_one_of_isAffineOpen [IsReduced S] [IsLocallyNoetherian S]
    (π : X ⟶ S) [IsProper π] [Flat π] [GeometricallyIntegral π] {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (c : LineBundleClass X)
    (hC : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      LineBundleClass.pullback (Limits.pullback.fst π s) c = 1)
    (hec : LineBundleClass.pullback e c = 1) {U : S.Opens} (hU : IsAffineOpen U) :
    LineBundleClass.pullback (π ⁻¹ᵁ U).ι c = 1 := by
  let R := Γ(S, U)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let Y := (π ⁻¹ᵁ U).toScheme
  let : Y.Over (Spec (.of R)) := ⟨π ∣_ U ≫ hU.isoSpec.hom⟩
  -- `change` unfolds the structure morphism of `Y` over `Spec R` given just above.
  have : IsProper (Y ↘ Spec (.of R)) := by
    change IsProper (π ∣_ U ≫ hU.isoSpec.hom)
    infer_instance
  have : Flat (Y ↘ Spec (.of R)) := by
    change Flat (π ∣_ U ≫ hU.isoSpec.hom)
    infer_instance
  have : GeometricallyIntegral (Y ↘ Spec (.of R)) := by
    change GeometricallyIntegral (π ∣_ U ≫ hU.isoSpec.hom)
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso
      (P := (@GeometricallyIntegral : MorphismProperty Scheme.{u}))
    exact MorphismProperty.RespectsIso.postcomp
      (@GeometricallyIntegral : MorphismProperty Scheme.{u}) _ _ inferInstance
  have hUe := InvertibleSheaf.le_preimage_preimage_of_comp_eq_id he U
  let eU : Spec (.of R) ⟶ Y := hU.isoSpec.inv ≫ e.resLE (π ⁻¹ᵁ U) U hUe
  have hres : e.resLE (π ⁻¹ᵁ U) U hUe ≫ π ∣_ U = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι_assoc, he,
      Category.comp_id, Category.id_comp]
  have heU : eU ≫ (Y ↘ Spec (.of R)) = 𝟙 _ := by
    change hU.isoSpec.inv ≫ e.resLE (π ⁻¹ᵁ U) U hUe ≫ π ∣_ U ≫ hU.isoSpec.hom = 𝟙 _
    rw [reassoc_of% hres, Iso.inv_hom_id]
  have hcU := eq_pullback_of_geometrically_fiberwise_trivial
    (LineBundleClass.pullback (π ⁻¹ᵁ U).ι c) heU (fun K _ _ b ↦ ?_)
  · rw [hcU, LineBundleClass.pullback_comp eU, show eU ≫ (π ⁻¹ᵁ U).ι = (hU.isoSpec.inv ≫ U.ι) ≫ e
      by simp [eU], ← LineBundleClass.pullback_comp, hec, LineBundleClass.pullback_one,
      LineBundleClass.pullback_one]
  · -- A geometric fibre of `π⁻¹ U ⟶ Spec R` maps to the geometric fibre of `π` at the same point.
    let b' : Spec (.of K) ⟶ S := b ≫ hU.isoSpec.inv ≫ U.ι
    have hw : (Limits.pullback.fst (Y ↘ Spec (.of R)) b ≫ (π ⁻¹ᵁ U).ι) ≫ π =
        Limits.pullback.snd _ b ≫ b' := by
      have hc : Limits.pullback.fst (Y ↘ Spec (.of R)) b ≫ π ∣_ U ≫ hU.isoSpec.hom =
          Limits.pullback.snd _ b ≫ b := Limits.pullback.condition
      simp only [b', Category.assoc, ← morphismRestrict_ι]
      rw [← reassoc_of% hc, Iso.hom_inv_id_assoc]
    rw [LineBundleClass.pullback_comp, ← Limits.pullback.lift_fst _ _ hw,
      ← LineBundleClass.pullback_comp, hC K b', LineBundleClass.pullback_one]

/-- **The seesaw principle over a reduced locally Noetherian base.** Let `π : X ⟶ S` be proper
and flat with geometrically integral fibres over a reduced locally Noetherian scheme `S`, with a
section `e`, and suppose `π_* 𝒪_X = 𝒪_S`, in the form that every `π.app V` is surjective. Then a
line-bundle class on `X` trivial on all geometric fibres of `π` is pulled back from its
restriction along `e`. -/
theorem eq_pullback_of_geometrically_fiberwise_trivial_of_surjective_app [IsReduced S]
    [IsLocallyNoetherian S] (π : X ⟶ S) [IsProper π] [Flat π] [GeometricallyIntegral π]
    {e : S ⟶ X} (he : e ≫ π = 𝟙 S) (hπ : ∀ V, Function.Surjective (π.app V))
    (c : LineBundleClass X)
    (hC : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      LineBundleClass.pullback (Limits.pullback.fst π s) c = 1) :
    c = LineBundleClass.pullback π (LineBundleClass.pullback e c) := by
  let d := c / LineBundleClass.pullback π (LineBundleClass.pullback e c)
  have hdC (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) :
      LineBundleClass.pullback (Limits.pullback.fst π s) d = 1 := by
    simp only [d, div_eq_mul_inv, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
      hC K s, pullback_fst_pullback_eq_one, inv_one, mul_one]
  have hde : LineBundleClass.pullback e d = 1 := by
    simp only [d, div_eq_mul_inv, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv]
    rw [LineBundleClass.pullback_comp e π, he, LineBundleClass.pullback_id, mul_inv_cancel]
  refine div_eq_one.mp (eq_one_of_pullback_ι_eq_one he hπ d (fun U : S.affineOpens ↦ U)
    (iSup_affineOpens_eq_top S) (fun U ↦ ?_) hde)
  exact pullback_ι_eq_one_of_isAffineOpen π he d hdC hde U.property

variable {K : Type u} [Field K] [X.Over (Spec (.of K))] [S.Over (Spec (.of K))]

/-- **The seesaw principle over a field.** Let `X` be a proper geometrically integral scheme over
a field `K` with a rational point `x₀`, and `S` a reduced locally Noetherian scheme over `K`. A
line-bundle class on `S ×_K X` trivial on all geometric fibres of the projection to `S` is pulled
back from `S`, namely from its restriction along the section `s ↦ (s, x₀)`. -/
theorem eq_pullback_fst_of_geometrically_fiberwise_trivial [IsReduced S] [IsLocallyNoetherian S]
    [IsProper (X ↘ Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))]
    {x₀ : Spec (.of K) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (c : LineBundleClass (Limits.pullback (S ↘ Spec (.of K)) (X ↘ Spec (.of K))))
    (hC : ∀ (L : Type u) [Field L] [IsAlgClosed L] (s : Spec (.of L) ⟶ S),
      LineBundleClass.pullback (Limits.pullback.fst
        (Limits.pullback.fst (S ↘ Spec (.of K)) (X ↘ Spec (.of K))) s) c = 1) :
    c = LineBundleClass.pullback (Limits.pullback.fst (S ↘ Spec (.of K)) (X ↘ Spec (.of K)))
      (LineBundleClass.pullback (Limits.pullback.lift (𝟙 S) ((S ↘ Spec (.of K)) ≫ x₀)
        (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) c) := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of K))
  refine eq_pullback_of_geometrically_fiberwise_trivial_of_surjective_app _
    (Limits.pullback.lift_fst _ _ _) (fun V ↦ ?_) c hC
  exact ((ConcreteCategory.isIso_iff_bijective _).mp
    (isIso_app_pullback_fst_of_section (X ↘ Spec (.of K)) hx₀ (S ↘ Spec (.of K)) V)).surjective

end Global

end TauCeti.AlgebraicGeometry.LineBundleClass
