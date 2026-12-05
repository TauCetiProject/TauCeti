/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# The finite separable spectra in an unramified fibre

A formally unramified morphism locally of finite type is locally quasi-finite. Over a field its
source is a disjoint union of spectra of finite separable extensions, with compatibility of the
structure maps. Applying the existing criterion of formal unramifiedness on residue-field fibres
gives the corresponding equivalence over an arbitrary base.

## References

* The Stacks Project, Tag 02G7.
* Axiom Math, `Stacks`,
  [`Unramified/Fibers.lean`](https://github.com/AxiomMath/Stacks/blob/ea58435651f8d008abd1b5ec5e534e75a56957bb/StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/Fibers.lean#L191-L285)
  (adapted decomposition argument).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace TauCeti

/-- A formally unramified morphism locally of finite type is locally quasi-finite. -/
theorem locallyQuasiFinite_of_formallyUnramified {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [FormallyUnramified f] : LocallyQuasiFinite f := by
  constructor
  intro U hU V hV h
  have hfinite := f.finiteType_appLE hU hV h
  have hunramified := f.formallyUnramified_appLE hU hV h
  algebraize [(f.appLE U V h).hom]
  exact RingHom.quasiFinite_algebraMap.mpr inferInstance

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A disjoint union of spectra of finite separable field extensions, with its given map
    to `Spec k`. The index type is allowed to be infinite. -/
abbrev IsCoproductOfFiniteSeparableSpectra (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra k (K i))
    (_ : ∀ i, Module.Finite k (K i)) (_ : ∀ i, Algebra.IsSeparable k (K i))
    (e : (∐ fun i ↦ Spec (.of (K i))) ≅ X),
    e.hom ≫ f = Sigma.desc (fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap k (K i))))

private theorem isField_sections_singleton_of_formallyUnramified (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [FormallyUnramified f] [DiscreteTopology X] (x : X) :
    IsField Γ(X, (⟨{x}, isOpen_discrete _⟩ : X.Opens)) := by
  let U : X.Opens := ⟨{x}, isOpen_discrete _⟩
  have hU : IsAffineOpen U := IsAffineOpen.of_subsingleton Set.subsingleton_singleton
  have hr : Set.range hU.fromSpec = ({x} : Set X) := by simp [U, hU.range_fromSpec]
  obtain ⟨y, -⟩ : x ∈ Set.range hU.fromSpec := by simp [hr]
  let : Nontrivial Γ(X, U) := y.nontrivial
  have hs : Subsingleton (PrimeSpectrum Γ(X, U)) := by
    constructor
    intro a b
    have ha : hU.fromSpec a = x := by
      simpa only [hr, Set.mem_singleton_iff] using
        (show hU.fromSpec a ∈ Set.range hU.fromSpec from ⟨a, rfl⟩)
    have hb : hU.fromSpec b = x := by
      simpa only [hr, Set.mem_singleton_iff] using
        (show hU.fromSpec b ∈ Set.range hU.fromSpec from ⟨b, rfl⟩)
    exact hU.fromSpec.isOpenEmbedding.injective (ha.trans hb.symm)
  let φ := Spec.preimage (hU.fromSpec ≫ f)
  have hcomp : Spec.map φ = hU.fromSpec ≫ f := Spec.map_preimage _
  have hft : LocallyOfFiniteType (Spec.map φ) := by
    rw [hcomp]
    infer_instance
  have hfu : FormallyUnramified (Spec.map φ) := by
    rw [hcomp]
    exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance inferInstance
  have hfinite := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft
  have hφ := (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mp hfu
  algebraize [φ.hom]
  let : IsReduced Γ(X, U) := Algebra.FormallyUnramified.isReduced_of_field k _
  exact PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp hs

private theorem finite_separable_of_spec_map {K : Type u} [Field K] (φ : k →+* K)
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ))]
    [FormallyUnramified (Spec.map (CommRingCat.ofHom φ))] :
    letI : Algebra k K := φ.toAlgebra
    Module.Finite k K ∧ Algebra.IsSeparable k K := by
  have hfinite := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom φ)).mp inferInstance
  have hφ := (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)
    (φ := CommRingCat.ofHom φ)).mp inferInstance
  simp only [CommRingCat.hom_ofHom] at hfinite hφ
  algebraize [φ]
  exact ⟨Algebra.FormallyUnramified.finite_of_free k K, Algebra.FormallyUnramified.isSeparable k K⟩

/-- Over a field, formal unramifiedness and local finite type give a coproduct decomposition
    by spectra of finite separable field extensions. -/
theorem isCoproductOfFiniteSeparableSpectra_of_formallyUnramified (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [FormallyUnramified f] : IsCoproductOfFiniteSeparableSpectra f := by
  let := locallyQuasiFinite_of_formallyUnramified f
  let : IsLocallyArtinian X := IsLocallyArtinian.of_locallyQuasiFinite f
  let U (x : X) : X.Opens := ⟨{x}, isOpen_discrete _⟩
  have hU (x : X) : IsAffineOpen (U x) := IsAffineOpen.of_subsingleton Set.subsingleton_singleton
  let K (x : X) : Type u := Γ(X, U x)
  let g (x : X) : Spec (.of (K x)) ⟶ X := (hU x).fromSpec
  let φ (x : X) : CommRingCat.of k ⟶ CommRingCat.of (K x) := Spec.preimage (g x ≫ f)
  have hφ (x : X) : Spec.map (φ x) = g x ≫ f := Spec.map_preimage _
  let hField (x : X) : Field (K x) := (isField_sections_singleton_of_formallyUnramified f x).toField
  let hAlg (x : X) : Algebra k (K x) := (φ x).hom.toAlgebra
  have hFS (x : X) : Module.Finite k (K x) ∧ Algebra.IsSeparable k (K x) := by
    have hmap : Spec.map (CommRingCat.ofHom (φ x).hom) = g x ≫ f := by simpa using hφ x
    let (x : X) : IsOpenImmersion (g x) := (hU x).isOpenImmersion_fromSpec
    let : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (φ x).hom)) := by
      rw [hmap]
      infer_instance
    let : FormallyUnramified (Spec.map (CommRingCat.ofHom (φ x).hom)) := by
      rw [hmap]
      exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance inferInstance
    exact finite_separable_of_spec_map (φ x).hom
  have (x : X) : IsOpenImmersion (g x) := (hU x).isOpenImmersion_fromSpec
  have hRange (x : X) : (g x).opensRange = U x := (hU x).opensRange_fromSpec
  have hcov : ⨆ x, (g x).opensRange = ⊤ := by
    simp_rw [hRange]
    ext y
    simp [U]
  have hdisj : Pairwise (fun i j ↦ Disjoint (g i).opensRange (g j).opensRange) := by
    intro i j hij
    rw [hRange i, hRange j]
    simp [U, disjoint_iff, hij]
  let : IsIso (Sigma.desc g) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk X g)).mp
      (nonempty_isColimit_cofanMk_of g hcov hdisj)
  refine ⟨X, K, hField, hAlg, fun x ↦ (hFS x).1, fun x ↦ (hFS x).2, asIso (Sigma.desc g), ?_⟩
  change Sigma.desc g ≫ f = Sigma.desc _
  apply Sigma.hom_ext
  intro x
  rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  simpa [hAlg, RingHom.algebraMap_toAlgebra] using (hφ x).symm

/-- A coproduct of spectra of finite separable field extensions is formally unramified
    over the base field. -/
theorem IsCoproductOfFiniteSeparableSpectra.formallyUnramified {f : X ⟶ Spec (.of k)}
    (hf : IsCoproductOfFiniteSeparableSpectra f) : FormallyUnramified f := by
  obtain ⟨I, K, hK, hAlg, _, hSep, e, he⟩ := hf
  let (i : I) : Field (K i) := hK i
  let (i : I) : Algebra k (K i) := hAlg i
  let (i : I) : Algebra.IsSeparable k (K i) := hSep i
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @FormallyUnramified.{u}) e.hom f).mp
  rw [he]
  let g (i : I) := Spec (.of (K i))
  let U := sigmaOpenCover g
  let (i : U.I₀) : IsAffine (U.X i) := by
    let j : I := i
    change IsAffine (g j)
    exact inferInstanceAs (IsAffine (Spec (.of (K j))))
  refine HasRingHomProperty.of_source_openCover (P := @FormallyUnramified) U ?_
  intro i
  rw [← HasRingHomProperty.iff_of_isAffine (P := @FormallyUnramified)]
  let j : I := i
  let maps (i : I) : g i ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k (K i)))
  change FormallyUnramified (Sigma.ι g j ≫ Sigma.desc maps)
  have hj : FormallyUnramified (maps j) := by
    change FormallyUnramified (Spec.map (CommRingCat.ofHom (algebraMap k (K j))))
    rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]
    exact RingHom.formallyUnramified_algebraMap.mpr
      (Algebra.FormallyUnramified.of_isSeparable k (K j))
  exact (Sigma.ι_comp_desc maps j).symm ▸ hj

/-- Over a base field, formal unramifiedness of a locally finite-type morphism is equivalent to
    being a disjoint union of spectra of finite separable field extensions. -/
theorem formallyUnramified_iff_isCoproductOfFiniteSeparableSpectra (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] : FormallyUnramified f ↔ IsCoproductOfFiniteSeparableSpectra f :=
  ⟨fun _ ↦ isCoproductOfFiniteSeparableSpectra_of_formallyUnramified f,
    IsCoproductOfFiniteSeparableSpectra.formallyUnramified⟩

/-- A locally finite-type morphism is formally unramified exactly when every residue-field fibre
    is a disjoint union of spectra of finite separable extensions of that residue field. -/
theorem formallyUnramified_iff_fiber_isCoproductOfFiniteSeparableSpectra {Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] :
    FormallyUnramified f ↔
      ∀ y : Y, IsCoproductOfFiniteSeparableSpectra (f.fiberToSpecResidueField y) := by
  rw [FormallyUnramified.iff_formallyUnramified_fiberToSpecResidueField f]
  refine forall_congr' fun y ↦ ?_
  have hfinite : LocallyOfFiniteType (f.fiberToSpecResidueField y) := by
    change LocallyOfFiniteType (pullback.snd f (Y.fromSpecResidueField y))
    infer_instance
  exact @formallyUnramified_iff_isCoproductOfFiniteSeparableSpectra _ _ _
    (f.fiberToSpecResidueField y) hfinite

end TauCeti
