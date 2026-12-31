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
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.TensorProduct
import TauCeti.AlgebraicGeometry.BaseChangeSection
import TauCeti.AlgebraicGeometry.LineBundle.AlongSection
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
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
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackSections_surjective_of_fiberwise_trivial`),
and if `L` is moreover trivial along `e`, then `L` is trivial
(`InvertibleSheaf.mk_eq_one_of_fiberwise_trivial_of_surjective_cohomologyBaseChange`).
When `R` is reduced and Noetherian and `X ⟶ Spec R` is proper, flat and geometrically integral,
fibrewise triviality makes the degree-zero cohomology of every residue fibre one-dimensional.
Properness gives finite cohomology, so the canonical degree-zero Grauert comparison gives this
surjectivity. Such a line bundle is therefore trivial once it is moreover trivial along `e`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_one_of_fiberwise_trivial`).

Over a possibly nonreduced Noetherian affine base, the same triviality conclusion holds for a
proper, flat family with geometrically integral fibres if the first cohomology of `L` vanishes on
every closed fibre
(`InvertibleSheaf.mk_eq_one_of_fiberwise_trivial_of_subsingleton_cohomology_one_fiber`).

Over a non-affine base the affine statements are glued. Let `π : X ⟶ S` be proper, flat and
geometrically integral over a reduced locally Noetherian base `S`, with a section `e`. Over every
affine open `U` of `S`, a class trivial on the geometric fibres and along `e` is trivial over
`π⁻¹ U`, by the affine triviality criterion
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_one_of_fiberwise_trivial`) for `π⁻¹ U ⟶ U`. Since
`π_* 𝒪_X = 𝒪_S`
(`Scheme.Hom.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected`, imported from
`TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf`), such local trivializations glue
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_one_of_pullback_ι_eq_one`, imported from
`TauCeti.AlgebraicGeometry.LineBundle.AlongSection`). This gives the seesaw principle
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_pullback_of_geometrically_fiberwise_trivial`): a
line-bundle class on `X` trivial on all geometric fibres of `π` is the pullback of its restriction
along `e`. Equivalently, two classes that agree on all geometric fibres and along `e` are equal
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_of_geometrically_fiberwise_eq`), which is the
classical form of the seesaw theorem. For a class rigidified along `e`, the conclusion is that the
rigidified class is trivial
(`TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass.eq_one_of_geometrically_fiberwise_trivial`).

Over a field `K`, the projection `S ×_K X ⟶ S` is such a family whenever `X` is proper and
geometrically integral with a rational point and `S` is reduced and locally Noetherian, so the
seesaw holds for it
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
  -- The structure map `F ↘ Spec κ(t)` is `p`, but instance search does not unfold it.
  have : UniversallyClosed (F ↘ Spec (S.residueField t)) := inferInstanceAs (UniversallyClosed p)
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
    {K : Type u} [CommRing K] [Algebra R K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] {i : Y ⟶ X}
    (H : CommSq i (Y ↘ Spec (.of K)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (L : InvertibleSheaf X) {Z : Scheme.{u}} [Nonempty Z] (j : Z ⟶ Y)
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
  have hv : j.pullbackSections N ⊤ v ≠ 0 :=
    j.pullbackSections_ne_zero_of_nonvanishingLocus_eq_top
      ((nonvanishingLocus_hom_app e t).trans ht)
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
        (IsPullback.of_hasPullback (X ↘ Spec (.of R)) (residueMap p)).toCommSq L.obj 0)) :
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
    (IsPullback.of_hasPullback f t).toCommSq L j hL hBC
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
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))).toCommSq L.obj 0)) :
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

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]

omit [IsNoetherianRing R] in
/-- On a universally closed, geometrically integral family over an affine base, a line bundle
trivial on each fibre and along a section of the family is trivial, provided its degree-zero base
change maps to the residue fields are surjective: a generating section along the section of the
family then lifts to a global section. The base may be nonreduced. -/
theorem mk_eq_one_of_fiberwise_trivial_of_surjective_cohomologyBaseChange (L : InvertibleSheaf X)
    [UniversallyClosed (X ↘ Spec (.of R))] [GeometricallyIntegral (X ↘ Spec (.of R))]
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (hL : ∀ p, LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι p)
      (LineBundleClass.mk L) = 1)
    (heL : LineBundleClass.pullback e (LineBundleClass.mk L) = 1)
    (hBC : ∀ p : PrimeSpectrum R, Function.Surjective
      (cohomologyBaseChange (R := R) (R' := p.asIdeal.ResidueField)
        (IsPullback.of_hasPullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))).toCommSq L.obj 0)) :
    LineBundleClass.mk L = 1 := by
  have hE : LineBundleClass.mk ((InvertibleSheaf.pullback e).obj L) = 1 := by
    simpa only [LineBundleClass.pullback_mk] using heL
  obtain ⟨v, hv⟩ := (mk_eq_one_iff_exists_nonvanishingLocus_eq_top _).mp hE
  let i : ((InvertibleSheaf.pullback e).obj L).obj ≅ (Scheme.Modules.pullback e).obj L.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj e L)
  obtain ⟨s, hs⟩ := L.pullbackSections_surjective_of_fiberwise_trivial he (fun p ↦ by
    simpa only [LineBundleClass.pullback_mk] using
      (LineBundleClass.mk L).pullback_eq_one_of_fiberwise_trivial _ hL (residueMap p)) hBC
    (i.hom.app ⊤ v)
  refine (mk_eq_one_iff_exists_nonvanishingLocus_eq_top L).mpr ⟨s, ?_⟩
  apply L.nonvanishingLocus_eq_top_of_section_of_fiberwise_trivial _ he hL
  rw [← e.nonvanishingLocus_pullbackSections, hs]
  exact (Scheme.Modules.nonvanishingLocus_hom_app i v).trans hv

variable [IsReduced R] in
/-- On a proper, flat, geometrically integral family over a reduced Noetherian affine base,
a line bundle is trivial if it is trivial on each fibre and along a section of the family. -/
theorem mk_eq_one_of_fiberwise_trivial (L : InvertibleSheaf X)
    [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    [GeometricallyIntegral (X ↘ Spec (.of R))]
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _)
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
  exact L.mk_eq_one_of_fiberwise_trivial_of_surjective_cohomologyBaseChange he hL heL fun p ↦
    (bijective_cohomologyBaseChange_of_isLocallyConstant (n := 0) L.obj hflat
      (L.obj.finite_cohomology_of_isProper R)
      (IsLocallyConstant.of_constant _ fun p q ↦ by
        rw [fiberCohomologyFinrank_eq_finrank_cohomology_pullback,
          fiberCohomologyFinrank_eq_finrank_cohomology_pullback]
        exact (hrank p).trans (hrank q).symm)
      (IsPullback.of_hasPullback f (residueMap p))).surjective

/-- On a proper, flat, geometrically integral family over a Noetherian affine base, a line bundle
trivial on each fibre and along a section is trivial if its first cohomology vanishes on all
closed fibres. The base may be nonreduced. -/
theorem mk_eq_one_of_fiberwise_trivial_of_subsingleton_cohomology_one_fiber (L : InvertibleSheaf X)
    [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    [GeometricallyIntegral (X ↘ Spec (.of R))]
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (hL : ∀ p, LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι p) (LineBundleClass.mk L) = 1)
    (heL : LineBundleClass.pullback e (LineBundleClass.mk L) = 1)
    (h₁ : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))))).obj L.obj) 1)) :
    LineBundleClass.mk L = 1 := by
  let f := X ↘ Spec (.of R)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from f]
    infer_instance
  exact L.mk_eq_one_of_fiberwise_trivial_of_surjective_cohomologyBaseChange he hL heL fun p ↦
    (bijective_cohomologyBaseChange_of_forall_subsingleton_cohomology_succ_fiber
      L.obj (fun x ↦ L.obj.flat_stalk_over_base R x) (L.obj.finite_cohomology_of_isProper R) h₁
      (IsPullback.of_hasPullback f (residueMap p))).surjective

end AffineSeesaw

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

section Global

variable {S X : Scheme.{u}}

/-- **The seesaw over an affine open of the base.** Let `π : X ⟶ S` be proper, flat and
geometrically integral over a reduced locally Noetherian base, with a section `e`. Over every
affine open `U` of `S`, a line-bundle class trivial on the geometric fibres of `π` and along `e` is
trivial over `π⁻¹ U`: this is the affine triviality criterion
`TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_one_of_fiberwise_trivial` for `π⁻¹ U ⟶ U`. -/
private theorem pullback_ι_eq_one_of_isAffineOpen [IsReduced S] [IsLocallyNoetherian S]
    (π : X ⟶ S) [IsProper π] [Flat π] [GeometricallyIntegral π] {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (c : LineBundleClass X)
    (hC : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      LineBundleClass.pullback (Limits.pullback.fst π s) c = 1)
    (hec : LineBundleClass.pullback e c = 1) {U : S.Opens} (hU : IsAffineOpen U) :
    LineBundleClass.pullback (π ⁻¹ᵁ U).ι c = 1 := by
  let R := Γ(S, U)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let Y := (π ⁻¹ᵁ U).toScheme
  let := π.preimageOverAffineOpen hU
  have hY := π.preimageOverAffineOpen_over hU
  have : IsProper (Y ↘ Spec (.of R)) :=
    π.property_preimageOverAffineOpen hU @IsProper inferInstance
  have : Flat (Y ↘ Spec (.of R)) :=
    π.property_preimageOverAffineOpen hU @Flat inferInstance
  have : GeometricallyIntegral (Y ↘ Spec (.of R)) := by
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso
      (P := (@GeometricallyIntegral : MorphismProperty Scheme.{u}))
    exact π.property_preimageOverAffineOpen hU @GeometricallyIntegral inferInstance
  have hUe := (preimage_preimage_of_comp_eq_id π he U).ge
  let eU : Spec (.of R) ⟶ Y := hU.isoSpec.inv ≫ e.resLE (π ⁻¹ᵁ U) U hUe
  have hres : e.resLE (π ⁻¹ᵁ U) U hUe ≫ π ∣_ U = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι_assoc, he,
      Category.comp_id, Category.id_comp]
  have heU : eU ≫ (Y ↘ Spec (.of R)) = 𝟙 _ := by
    rw [hY, Category.assoc, reassoc_of% hres, Iso.inv_hom_id]
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (LineBundleClass.pullback (π ⁻¹ᵁ U).ι c)
  rw [← hL]
  refine L.mk_eq_one_of_fiberwise_trivial heU
    ((fiberwise_trivial_iff_geometrically_fiberwise_trivial _ (Y ↘ Spec (.of R))).mpr
      fun K _ _ b ↦ ?_) ?_
  · -- A geometric fibre of `π⁻¹ U ⟶ Spec R` maps to the geometric fibre of `π` at the same point.
    let b' : Spec (.of K) ⟶ S := b ≫ hU.fromSpec
    have H : IsPullback (π ⁻¹ᵁ U).ι (Y ↘ Spec (.of R)) π hU.fromSpec := by
      rw [hY]
      exact hU.isPullback_morphismRestrict_isoSpec π
    have hw : (Limits.pullback.fst (Y ↘ Spec (.of R)) b ≫ (π ⁻¹ᵁ U).ι) ≫ π =
        Limits.pullback.snd _ b ≫ b' :=
      ((IsPullback.of_hasPullback (Y ↘ Spec (.of R)) b).paste_horiz H).w
    rw [hL, LineBundleClass.pullback_comp, ← Limits.pullback.lift_fst _ _ hw,
      ← LineBundleClass.pullback_comp, hC K b', LineBundleClass.pullback_one]
  · rw [hL, LineBundleClass.pullback_comp eU, show eU ≫ (π ⁻¹ᵁ U).ι = (hU.isoSpec.inv ≫ U.ι) ≫ e
      by simp [eU], ← LineBundleClass.pullback_comp, hec, LineBundleClass.pullback_one]

/-- **The seesaw principle.** Let `π : X ⟶ S` be proper and flat with geometrically integral
fibres over a reduced locally Noetherian base, and let `e` be a section of `π`. A line-bundle class
on `X` that is trivial on every geometric fibre of `π` is pulled back from `S`, namely from its
restriction along `e`. -/
theorem eq_pullback_of_geometrically_fiberwise_trivial [IsReduced S] [IsLocallyNoetherian S]
    (π : X ⟶ S) [IsProper π] [Flat π] [GeometricallyIntegral π] {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (c : LineBundleClass X)
    (hC : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      LineBundleClass.pullback (Limits.pullback.fst π s) c = 1) :
    c = LineBundleClass.pullback π (LineBundleClass.pullback e c) := by
  -- `π_* 𝒪 = 𝒪`: every function on `π⁻¹ V` comes from `V`.
  have hπ (V : S.Opens) : Function.Surjective (π.app V) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp
      (π.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected V)).surjective
  -- The quotient `d` of `c` by `π^* e^* c` is trivial on geometric fibres and along `e`, so it is
  -- trivial over the preimage of every affine open, and these trivializations glue.
  let d := c / LineBundleClass.pullback π (LineBundleClass.pullback e c)
  have hdC (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) :
      LineBundleClass.pullback (Limits.pullback.fst π s) d = 1 := by
    simp only [d, div_eq_mul_inv, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
      hC K s, pullback_fst_pullback_eq_one, inv_one, mul_one]
  have hde : LineBundleClass.pullback e d = 1 := pullback_div_pullback_pullback_eq_one he c
  refine div_eq_one.mp (eq_one_of_pullback_ι_eq_one he hπ d (fun U : S.affineOpens ↦ U)
    (iSup_affineOpens_eq_top S) (fun U ↦ ?_) hde)
  exact pullback_ι_eq_one_of_isAffineOpen π he d hdC hde U.property

/-- **The seesaw principle, comparing two classes.** Let `π : X ⟶ S` be proper and flat with
geometrically integral fibres over a reduced locally Noetherian base, with a section `e`. Two
line-bundle classes on `X` that agree on every geometric fibre of `π` and along `e` are equal. -/
theorem eq_of_geometrically_fiberwise_eq [IsReduced S] [IsLocallyNoetherian S]
    (π : X ⟶ S) [IsProper π] [Flat π] [GeometricallyIntegral π] {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    {c c' : LineBundleClass X}
    (hC : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      LineBundleClass.pullback (Limits.pullback.fst π s) c =
        LineBundleClass.pullback (Limits.pullback.fst π s) c')
    (hec : LineBundleClass.pullback e c = LineBundleClass.pullback e c') : c = c' := by
  have h := eq_pullback_of_geometrically_fiberwise_trivial π he (c / c') fun K _ _ s ↦ by
    rw [LineBundleClass.pullback_div, hC K s, div_self']
  rwa [LineBundleClass.pullback_div, hec, div_self', LineBundleClass.pullback_one,
    div_eq_one] at h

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
        (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) c) :=
  eq_pullback_of_geometrically_fiberwise_trivial _ (Limits.pullback.lift_fst _ _ _) c hC

end Global

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass

open _root_.AlgebraicGeometry

variable {S X : Scheme.{u}}

/-- **The seesaw principle for rigidified classes.** Let `π : X ⟶ S` be proper and flat with
geometrically integral fibres over a reduced locally Noetherian base, with a section `e`. A class
of line bundles rigidified along `e` whose underlying line bundle is trivial on every geometric
fibre of `π` is the trivial rigidified class. -/
theorem eq_one_of_geometrically_fiberwise_trivial [IsReduced S] [IsLocallyNoetherian S]
    {π : X ⟶ S} [IsProper π] [Flat π] [GeometricallyIntegral π] {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (a : RigidifiedLineBundleClass e)
    (ha : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      LineBundleClass.pullback (Limits.pullback.fst π s) a.toLineBundleClass = 1) :
    a = 1 := by
  refine toLineBundleClass_injective_of_comp_eq_id he ?_
  rw [toLineBundleClass_one,
    LineBundleClass.eq_pullback_of_geometrically_fiberwise_trivial π he _ ha,
    lineBundleClassPullback_toLineBundleClass_eq_one, LineBundleClass.pullback_one]

end TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass
