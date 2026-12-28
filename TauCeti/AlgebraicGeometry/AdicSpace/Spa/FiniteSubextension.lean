/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.NormedField
public import TauCeti.AlgebraicGeometry.AdicSpace.TildeLimit
public import TauCeti.Analysis.Normed.Field.IntermediateField

/-!
# Adic spectra of finite subextensions as a tilde-limit

Let `K` be a complete nontrivially normed field and `L/K` a normed ultrametric extension. Each
finite subextension `E` of `L/K` is a complete normed field, and these fields, ordered by
inclusion, give a cofiltered diagram of adic spectra `Spa(E, E°)` with the maps induced by the
inclusions. A continuous ring map `f : L →+* Ω` into a complete nontrivially normed ultrametric
field makes `Spa(Ω, Ω°)` a cone over it.

If `L/K` is algebraic and `f` has dense range, this cone is a tilde-limit in Huber's sense,
`Spa(Ω, Ω°) ∼ lim_E Spa(E, E°)`. Each of these adic spaces has a single point, so the point map
is a homeomorphism; and every element of `L` lies in the finite subextension it generates, so the
union of the images of the finite subextensions is the image of `L`, which is dense in `Ω`. The
affinoid criterion `TauCeti.AdicSpace.IsTildeLimit.affinoid` applies to the whole affinoids.

## Main definitions

* `TauCeti.AdicSpace.finiteSubextensionSpaDiagram`: the diagram `E ↦ Spa(E, E°)`.
* `TauCeti.AdicSpace.finiteSubextensionSpaCone`: the cone from `Spa(Ω, Ω°)` induced by `f`.

## Main results

* `TauCeti.AdicSpace.isTildeLimit_finiteSubextensionSpaCone`: `Spa(Ω, Ω°) ∼ lim_E Spa(E, E°)`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Definition 2.4.2.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti.AdicSpace

open Huber
open TauCeti.IntermediateField (FiniteSubextension)

universe u

variable (K L : Type u) [NontriviallyNormedField K] [CompleteSpace K] [NormedField L]
  [NormedAlgebra K L] [IsUltrametricDist L]
  {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]

/-- The adic spectra `Spa(E, E°)` of the finite subextensions `E` of `L/K`, with the maps
`Spa(F, F°) ⟶ Spa(E, E°)` induced by the inclusions `E ⊆ F`.

This is reducible, like `ofNormedField`, so that its objects are `ofNormedField E` when typing
morphisms and complete affinoid opens of them. -/
abbrev finiteSubextensionSpaDiagram : (FiniteSubextension K L)ᵒᵖ ⥤ AdicSpace.{u} where
  obj E := ofNormedField E.unop.val
  map f := comapOfNormedField (_root_.IntermediateField.inclusion (leOfHom f.unop)).toRingHom
    (_root_.IntermediateField.isometry_inclusion (leOfHom f.unop)).continuous
  map_id _ := comapOfNormedField_id
  map_comp {X Y Z} _ _ := comapOfNormedField_comp (L := Z.unop.val) (E := Y.unop.val)
    (Ω := X.unop.val) _ _ _ _ _ _ fun _ ↦ rfl

/-- The diagram sends a finite subextension `E` to `Spa(E, E°)`. -/
theorem finiteSubextensionSpaDiagram_obj (E : (FiniteSubextension K L)ᵒᵖ) :
    (finiteSubextensionSpaDiagram K L).obj E = ofNormedField E.unop.val :=
  (rfl)

/-- The diagram sends an inclusion `E ⊆ F` to the map it induces. -/
theorem finiteSubextensionSpaDiagram_map {E F : (FiniteSubextension K L)ᵒᵖ} (f : E ⟶ F) :
    (finiteSubextensionSpaDiagram K L).map f =
      comapOfNormedField (_root_.IntermediateField.inclusion (leOfHom f.unop)).toRingHom
        (_root_.IntermediateField.isometry_inclusion (leOfHom f.unop)).continuous :=
  (rfl)

variable {L} (f : L →+* Ω) (hf : Continuous f)

/-- The cone from `Spa(Ω, Ω°)` over the adic spectra of the finite subextensions of `L/K`, with
the maps induced by the composites `E ⊆ L → Ω` of the inclusions with `f`. It is reducible for
the same reason as `finiteSubextensionSpaDiagram`. -/
abbrev finiteSubextensionSpaCone : Cone (finiteSubextensionSpaDiagram K L) where
  pt := ofNormedField Ω
  π.app E := (comapOfNormedField (f.comp (algebraMap E.unop.val L))
    (hf.comp continuous_subtypeVal) : ofNormedField Ω ⟶ ofNormedField E.unop.val)
  π.naturality E F _ := (Category.id_comp _).trans (comapOfNormedField_comp (L := F.unop.val)
    (E := E.unop.val) (Ω := Ω) _ _ _ _ _ _ fun _ ↦ rfl)

/-- The vertex of the cone is `Spa(Ω, Ω°)`. -/
theorem finiteSubextensionSpaCone_pt : (finiteSubextensionSpaCone K f hf).pt = ofNormedField Ω :=
  (rfl)

/-- The projection to `Spa(E, E°)` is induced by the composite `E ⊆ L → Ω`. -/
theorem finiteSubextensionSpaCone_π_app (E : (FiniteSubextension K L)ᵒᵖ) :
    (finiteSubextensionSpaCone K f hf).π.app E =
      comapOfNormedField (f.comp (algebraMap E.unop.val L))
        (hf.comp continuous_subtypeVal) :=
  (rfl)

/-- **Adic spectra of finite subextensions as a tilde-limit.** If `L/K` is algebraic and the
continuous ring map `f : L →+* Ω` has dense range, then `Spa(Ω, Ω°) ∼ lim_E Spa(E, E°)` over
the finite subextensions `E` of `L/K`. -/
theorem isTildeLimit_finiteSubextensionSpaCone [Algebra.IsAlgebraic K L] (hd : DenseRange f) :
    IsTildeLimit (finiteSubextensionSpaCone K f hf) := by
  have : Unique (finiteSubextensionSpaCone K f hf).pt.obj :=
    inferInstanceAs (Unique (ofNormedField Ω).obj)
  refine IsTildeLimit.affinoid
    (isHomeomorph_pointMap_of_subsingleton _ fun E ↦
      inferInstanceAs (Subsingleton (ofNormedField E.unop.val).obj))
    (normedFieldCompleteAffinoidOpen Ω)
    (surjective_ofPairCompleteAffinoidOpen_hom_base _ _)
    (fun E ↦ normedFieldCompleteAffinoidOpen E.unop.val)
    (fun E ↦ Pair.powerBoundedHom (f.comp (algebraMap E.unop.val L))
      (hf.comp continuous_subtypeVal))
    (fun E ↦ pairComap_normedFieldCompleteAffinoidOpen_comp_hom _ _) ?_
  -- Every element of `L` lies in the finite subextension it generates, and `f` has dense range.
  refine hd.mono ?_
  rintro _ ⟨x, rfl⟩
  let E : FiniteSubextension K L :=
    ⟨_root_.IntermediateField.adjoin K {x},
      _root_.IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩
  refine Set.mem_iUnion.mpr ⟨op E, _root_.IntermediateField.AdjoinSimple.gen K x, ?_⟩
  exact RingHom.congr_fun (Pair.Hom.toRingHom_powerBoundedHom _ _) _

end TauCeti.AdicSpace
