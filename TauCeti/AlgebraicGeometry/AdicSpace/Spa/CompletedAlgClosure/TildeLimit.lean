/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.CompletedAlgClosure
public import TauCeti.AlgebraicGeometry.AdicSpace.TildeLimit
public import TauCeti.RingTheory.Huber.Integers

/-!
# The geometric point as a tilde-limit of finite separable extensions

Let `K` be a complete nontrivially normed ultrametric field, `Kˢ` its separable closure inside
`SpectralAlgClosure K` and `C = CompletedAlgClosure K` its completed algebraic closure. Each finite
subextension `E` of `Kˢ/K` is a complete normed field, and these fields, ordered by inclusion,
give a cofiltered diagram of adic spectra `Spa(E, E°)` with the maps induced by the inclusions.
The inclusions `E ⊆ Kˢ ⊆ C` make `Spa(C, C°)` a cone over it, lying over `Spa(K, K°)`.

This cone is a tilde-limit in Huber's sense, `Spa(C, C°) ∼ lim_E Spa(E, E°)`. Each of these
adic spaces has a single point, so the point map is a homeomorphism; and the union of the images
of the finite subextensions is `Kˢ`, which is dense in `C` also when `K` is imperfect
(`TauCeti.CompletedAlgClosure.denseRange_separableClosure`). The affinoid criterion
`TauCeti.AdicSpace.IsTildeLimit.affinoid` applies to the whole affinoids.

On the integral side, the integer rings of the finite subextensions have colimit the integers
of `Kˢ`, whose completion is the integer ring of `C`, with finite-stage detection of principal
ideals (`TauCeti.CompletedAlgClosure.separableClosurePowerBoundedCompletionEquiv`,
`TauCeti.CompletedAlgClosure.comap_span_singleton_finiteSubextensionPowerBoundedHom`).

## Main definitions

* `TauCeti.CompletedAlgClosure.finiteSubextensionHom`: the embedding of a finite subextension
  of `Kˢ/K` into `C`.
* `TauCeti.CompletedAlgClosure.finiteSubextensionSpaDiagram`: the diagram `E ↦ Spa(E, E°)`.
* `TauCeti.CompletedAlgClosure.finiteSubextensionSpaCone`: the cone from `Spa(C, C°)`.

## Main results

* `TauCeti.CompletedAlgClosure.isTildeLimit_finiteSubextensionSpaCone`:
  `Spa(C, C°) ∼ lim_E Spa(E, E°)`.
* `TauCeti.CompletedAlgClosure.finiteSubextensionSpaCone_π_app_comp_normedFieldMap`: the cone
  lies over `Spa(K, K°)`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Definition 2.4.2.
* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*,
  Documenta Math. 1 (1996), §3.6.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite UniformSpace

namespace TauCeti.CompletedAlgClosure

open TauCeti.AdicSpace Huber
open TauCeti.IntermediateField (FiniteSubextension)

universe u

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

variable {K} in
/-- The embedding of a finite subextension `E` of `Kˢ/K` into the completed algebraic closure,
through `E ⊆ Kˢ ⊆ SpectralAlgClosure K ⊆ C`. -/
def finiteSubextensionHom (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K))) :
    E.val →+* CompletedAlgClosure K :=
  (Completion.coeRingHom.comp (separableClosure K (SpectralAlgClosure K)).val.toRingHom).comp
    (algebraMap E.val (separableClosure K (SpectralAlgClosure K)))

variable {K} in
@[simp]
theorem finiteSubextensionHom_apply
    (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K))) (x : E.val) :
    finiteSubextensionHom E x = ((x.val.val : SpectralAlgClosure K) : CompletedAlgClosure K) :=
  (rfl)

variable {K} in
/-- The embedding of a finite subextension into `C` preserves norms. -/
theorem isometry_finiteSubextensionHom
    (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K))) :
    Isometry (finiteSubextensionHom E) :=
  (Completion.coe_isometry.comp isometry_subtypeVal).comp isometry_subtypeVal

/-- The adic spectra `Spa(E, E°)` of the finite subextensions `E` of `Kˢ/K`, with the maps
`Spa(F, F°) ⟶ Spa(E, E°)` induced by the inclusions `E ⊆ F`.

This is reducible, like `ofNormedField`, so that its objects are `ofNormedField E` when typing
morphisms and complete affinoid opens of them. -/
abbrev finiteSubextensionSpaDiagram :
    (FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))ᵒᵖ ⥤ AdicSpace.{u} where
  obj E := ofNormedField E.unop.val
  map f := comapOfNormedField (_root_.IntermediateField.inclusion (leOfHom f.unop)).toRingHom
    (_root_.IntermediateField.isometry_inclusion (leOfHom f.unop)).continuous
  map_id _ := comapOfNormedField_id
  map_comp {X Y Z} _ _ := comapOfNormedField_comp (L := Z.unop.val) (E := Y.unop.val)
    (Ω := X.unop.val) _ _ _ _ _ _ fun _ ↦ rfl

/-- The diagram sends a finite subextension `E` to `Spa(E, E°)`. -/
theorem finiteSubextensionSpaDiagram_obj
    (E : (FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))ᵒᵖ) :
    (finiteSubextensionSpaDiagram K).obj E = ofNormedField E.unop.val :=
  (rfl)

/-- The diagram sends an inclusion `E ⊆ F` to the map it induces. -/
theorem finiteSubextensionSpaDiagram_map
    {E F : (FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))ᵒᵖ} (f : E ⟶ F) :
    (finiteSubextensionSpaDiagram K).map f =
      comapOfNormedField (_root_.IntermediateField.inclusion (leOfHom f.unop)).toRingHom
        (_root_.IntermediateField.isometry_inclusion (leOfHom f.unop)).continuous :=
  (rfl)

/-- The cone from `Spa(C, C°)` over the adic spectra of the finite subextensions of `Kˢ/K`, with
the maps induced by the embeddings `finiteSubextensionHom`. It is reducible for the same reason
as `finiteSubextensionSpaDiagram`. -/
abbrev finiteSubextensionSpaCone : Cone (finiteSubextensionSpaDiagram K) where
  pt := ofNormedField (CompletedAlgClosure K)
  π.app E := (comapOfNormedField (finiteSubextensionHom E.unop)
    (isometry_finiteSubextensionHom E.unop).continuous :
      ofNormedField (CompletedAlgClosure K) ⟶ ofNormedField E.unop.val)
  π.naturality E F _ := (Category.id_comp _).trans (comapOfNormedField_comp (L := F.unop.val)
    (E := E.unop.val) (Ω := CompletedAlgClosure K) _ _ _ _ _ _ fun _ ↦ by simp)

/-- The vertex of the cone is `Spa(C, C°)`. -/
theorem finiteSubextensionSpaCone_pt :
    (finiteSubextensionSpaCone K).pt = ofNormedField (CompletedAlgClosure K) :=
  (rfl)

/-- The projection to `Spa(E, E°)` is induced by the embedding of `E` in `C`. -/
theorem finiteSubextensionSpaCone_π_app
    (E : (FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))ᵒᵖ) :
    (finiteSubextensionSpaCone K).π.app E =
      comapOfNormedField (finiteSubextensionHom E.unop)
        (isometry_finiteSubextensionHom E.unop).continuous :=
  (rfl)

/-- The cone lies over `Spa(K, K°)`: each projection `Spa(C, C°) ⟶ Spa(E, E°)`, followed by the
structure map of `E`, is the structure map `adicPoint K` of `C`. -/
@[reassoc]
theorem finiteSubextensionSpaCone_π_app_comp_normedFieldMap
    (E : (FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))ᵒᵖ) :
    (finiteSubextensionSpaCone K).π.app E ≫ normedFieldMap K E.unop.val = adicPoint K := by
  rw [normedFieldMap_eq_comapOfNormedField, adicPoint, normedFieldMap_eq_comapOfNormedField,
    finiteSubextensionSpaCone_π_app]
  exact (comapOfNormedField_comp _ _ _ _ _ _ fun _ ↦ by
    simp [UniformSpace.Completion.algebraMap_def]).symm

/-- **The geometric point is a tilde-limit of finite separable extensions.** For a complete
nontrivially normed ultrametric field `K`, `Spa(C, C°) ∼ lim_E Spa(E, E°)` over the finite
subextensions `E` of `Kˢ/K`, in any characteristic. -/
theorem isTildeLimit_finiteSubextensionSpaCone :
    IsTildeLimit (finiteSubextensionSpaCone K) := by
  have : Unique (finiteSubextensionSpaCone K).pt.obj :=
    inferInstanceAs (Unique (ofNormedField (CompletedAlgClosure K)).obj)
  refine IsTildeLimit.affinoid
    (isHomeomorph_pointMap_of_subsingleton _ fun E ↦
      inferInstanceAs (Subsingleton (ofNormedField E.unop.val).obj))
    (normedFieldCompleteAffinoidOpen (CompletedAlgClosure K))
    (surjective_ofPairCompleteAffinoidOpen_hom_base _ _)
    (fun E ↦ normedFieldCompleteAffinoidOpen E.unop.val)
    (fun E ↦ Pair.powerBoundedHom (finiteSubextensionHom E.unop)
      (isometry_finiteSubextensionHom E.unop).continuous)
    (fun E ↦ pairComap_normedFieldCompleteAffinoidOpen_comp_hom _ _) ?_
  -- Every element of `Kˢ` lies in the finite subextension it generates, and `Kˢ` is dense.
  refine (denseRange_separableClosure K).mono ?_
  rintro _ ⟨x, rfl⟩
  let E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K)) :=
    ⟨_root_.IntermediateField.adjoin K {x},
      _root_.IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩
  refine Set.mem_iUnion.mpr ⟨op E, _root_.IntermediateField.AdjoinSimple.gen K x, ?_⟩
  simpa only [Pair.Hom.toRingHom_powerBoundedHom,
    _root_.IntermediateField.AdjoinSimple.coe_gen] using
    finiteSubextensionHom_apply E (_root_.IntermediateField.AdjoinSimple.gen K x)

end TauCeti.CompletedAlgClosure
