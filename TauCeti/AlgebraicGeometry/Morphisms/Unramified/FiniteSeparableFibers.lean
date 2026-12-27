/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# The finite separable spectra in an unramified fibre

Over a field, a formally unramified morphism locally of finite type has source a disjoint union
of spectra of finite separable extensions, with compatibility of the structure maps. The proof
uses the local quasi-finiteness instance `LocallyQuasiFinite.of_formallyUnramified`. Applying the
criterion of formal unramifiedness on residue-field fibres gives the corresponding equivalence
over an arbitrary base.

## References

* The Stacks Project, Tag 02G7.
* Axiom Math, `Stacks`,
  [`Unramified/Fibers.lean`](https://github.com/AxiomMath/Stacks/blob/ea58435651f8d008abd1b5ec5e534e75a56957bb/StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/Fibers.lean#L191-L285)
  (adapted decomposition argument).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A disjoint union of spectra of finite separable field extensions, with its given map
    to `Spec k`. The index type is allowed to be infinite. -/
def IsCoproductOfFiniteSeparableSpectra (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra k (K i))
    (_ : ∀ i, Module.Finite k (K i)) (_ : ∀ i, Algebra.IsSeparable k (K i))
    (e : (∐ fun i ↦ Spec (.of (K i))) ≅ X),
    e.hom ≫ f = Sigma.desc (fun i ↦ Spec.algebraMap k (K i))

/-- The data exhibiting a morphism to `Spec k` as a coproduct of finite separable spectra. -/
theorem isCoproductOfFiniteSeparableSpectra_def (f : X ⟶ Spec (.of k)) :
    IsCoproductOfFiniteSeparableSpectra f ↔
      ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra k (K i))
        (_ : ∀ i, Module.Finite k (K i)) (_ : ∀ i, Algebra.IsSeparable k (K i))
        (e : (∐ fun i ↦ Spec (.of (K i))) ≅ X),
        e.hom ≫ f = Sigma.desc (fun i ↦ Spec.algebraMap k (K i)) :=
  Iff.rfl

namespace IsCoproductOfFiniteSeparableSpectra

/-- A coproduct presentation by spectra of finite separable extensions gives the predicate
when the isomorphism respects the maps to the base field. -/
theorem mk {f : X ⟶ Spec (.of k)} {I : Type u} (K : I → Type u)
    [hK : ∀ i, Field (K i)] [hAlg : ∀ i, Algebra k (K i)] [hFin : ∀ i, Module.Finite k (K i)]
    [hSep : ∀ i, Algebra.IsSeparable k (K i)] (e : (∐ fun i ↦ Spec (.of (K i))) ≅ X)
    (he : e.hom ≫ f = Sigma.desc (fun i ↦ Spec.algebraMap k (K i))) :
    IsCoproductOfFiniteSeparableSpectra f :=
  (isCoproductOfFiniteSeparableSpectra_def f).mpr ⟨I, K, hK, hAlg, hFin, hSep, e, he⟩

/-- The predicate is preserved by precomposition with an isomorphism. -/
theorem of_iso {X' : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    (hf : IsCoproductOfFiniteSeparableSpectra f) (e : X' ≅ X) :
    IsCoproductOfFiniteSeparableSpectra (e.hom ≫ f) := by
  obtain ⟨I, K, hK, hAlg, hFin, hSep, i, hi⟩ := (isCoproductOfFiniteSeparableSpectra_def f).mp hf
  exact mk K (i ≪≫ e.symm) (by simpa using hi)

/-- A coproduct of spectra of finite separable field extensions is formally unramified
over the base field. -/
theorem formallyUnramified {f : X ⟶ Spec (.of k)}
    (hf : IsCoproductOfFiniteSeparableSpectra f) : FormallyUnramified f := by
  obtain ⟨I, K, hK, hAlg, hFin, hSep, e, he⟩ := (isCoproductOfFiniteSeparableSpectra_def f).mp hf
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @FormallyUnramified.{u}) e.hom f).mp
  rw [he]
  have : IsZariskiLocalAtSource @FormallyUnramified.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @FormallyUnramified.{u})
      (Q := @RingHom.FormallyUnramified)
  exact IsZariskiLocalAtSource.sigmaDesc fun i ↦
    ((Spec.locallyOfFiniteType_and_formallyUnramified_algebraMap_iff k (K i)).mpr
      ⟨hFin i, hSep i⟩).2

end IsCoproductOfFiniteSeparableSpectra

/-- Over a field, formal unramifiedness and local finite type give a coproduct decomposition
    by spectra of finite separable field extensions. -/
theorem Scheme.Hom.isCoproductOfFiniteSeparableSpectra_of_formallyUnramified (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [FormallyUnramified f] : IsCoproductOfFiniteSeparableSpectra f := by
  have : IsLocallyArtinian X := IsLocallyArtinian.of_locallyQuasiFinite f
  let U (x : X) : X.Opens := ⟨{x}, isOpen_discrete _⟩
  have hU (x : X) : IsAffineOpen (U x) := IsAffineOpen.of_subsingleton Set.subsingleton_singleton
  let K (x : X) : Type u := Γ(X, U x)
  let g (x : X) : Spec (.of (K x)) ⟶ X := (hU x).fromSpec
  let φ (x : X) : CommRingCat.of k ⟶ CommRingCat.of (K x) := Spec.preimage (g x ≫ f)
  have hφ (x : X) : Spec.map (φ x) = g x ≫ f := Spec.map_preimage _
  choose hField hFS using fun x : X ↦
    f.exists_isField_sections_singleton_of_formallyUnramified (hU x) (x := x) rfl
  let (x : X) : Field (K x) := (hField x).toField
  let hAlg (x : X) : Algebra k (K x) := (φ x).hom.toAlgebra
  have (x : X) : Module.Finite k (K x) := (hFS x).1
  have (x : X) : Algebra.IsSeparable k (K x) := (hFS x).2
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
  have : IsIso (Sigma.desc g) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk X g)).mp
      (nonempty_isColimit_cofanMk_of g hcov hdisj)
  refine IsCoproductOfFiniteSeparableSpectra.mk K (asIso (Sigma.desc g)) ?_
  rw [asIso_hom]
  apply Sigma.hom_ext
  intro x
  rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  simpa [Spec.algebraMap, hAlg, RingHom.algebraMap_toAlgebra] using (hφ x).symm

/-- The spectrum map of a finite separable field extension satisfies the coproduct criterion. -/
theorem IsCoproductOfFiniteSeparableSpectra.Spec_algebraMap (K : Type u) [Field K] [Algebra k K]
    [Module.Finite k K] [Algebra.IsSeparable k K] :
    IsCoproductOfFiniteSeparableSpectra (Spec.algebraMap k K) := by
  have h := (Spec.locallyOfFiniteType_and_formallyUnramified_algebraMap_iff k K).mpr
    ⟨inferInstance, inferInstance⟩
  have := h.1
  have := h.2
  exact Scheme.Hom.isCoproductOfFiniteSeparableSpectra_of_formallyUnramified _

/-- Over a base field, formal unramifiedness of a locally finite-type morphism is equivalent to
    being a disjoint union of spectra of finite separable field extensions. -/
theorem Scheme.Hom.formallyUnramified_iff_isCoproductOfFiniteSeparableSpectra (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] : FormallyUnramified f ↔ IsCoproductOfFiniteSeparableSpectra f :=
  ⟨fun _ ↦ f.isCoproductOfFiniteSeparableSpectra_of_formallyUnramified,
    IsCoproductOfFiniteSeparableSpectra.formallyUnramified⟩

namespace Scheme.Hom

/-- A locally finite-type morphism is formally unramified exactly when every residue-field fibre
    is a disjoint union of spectra of finite separable extensions of that residue field. -/
theorem formallyUnramified_iff_forall_isCoproductOfFiniteSeparableSpectra_fiberToSpecResidueField
    {Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] :
    FormallyUnramified f ↔
      ∀ y : Y, IsCoproductOfFiniteSeparableSpectra (f.fiberToSpecResidueField y) := by
  rw [FormallyUnramified.iff_formallyUnramified_fiberToSpecResidueField f]
  refine forall_congr' fun y ↦ ?_
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType.{u})
      (.of_hasPullback f (Y.fromSpecResidueField y)) ‹_›
  exact (f.fiberToSpecResidueField y).formallyUnramified_iff_isCoproductOfFiniteSeparableSpectra
    (k := Y.residueField y)

end Scheme.Hom

end AlgebraicGeometry
