/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Relative
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Ample
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.DimensionOne

/-!
# The nonspecial locus of a family of vector bundles

Let `g : Z ⟶ S` be a morphism of schemes and `E` a finite locally free sheaf on `Z`. The *nonspecial
locus* of `E` is the set of points `s` of `S` with `H¹(Z_s, E_s) = 0`, where `Z_s` is the fibre of
`g` at `s` and `E_s` is the restriction of `E` to it. The name is that of nonspecial divisors on a
curve, those whose line bundle has no first cohomology.

If `g` is quasi-compact and quasi-separated, then the nonspecial locus is compatible with base
change. If `g` is proper, flat and locally of finite presentation, then it is open. If moreover `P`
is a line bundle ample relatively to `g` and `S` is quasi-compact, then the nonspecial locus of
`E ⊗ P^m` is all of `S` for all large `m`, by uniform Serre vanishing on the fibres.

If `g` is quasi-compact and quasi-separated with fibres of dimension at most one, then the
nonspecial locus grows when `E` is twisted by a line bundle `P` which is globally generated
relatively to `g`. On a fibre, `E_s ⊗ P_s` receives a surjective morphism from a direct sum of
copies of `E_s`, and `H¹` is right exact.

## Main definitions

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.nonspecialLocus`: the points of the base over
  which the first cohomology of the fibre vanishes.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf`:

* `nonspecialLocus_pullback_of_isPullback`: compatibility with base change, for a quasi-compact and
  quasi-separated morphism.
* `isOpen_nonspecialLocus`: openness in proper flat families locally of finite presentation, over
  any base.
* `nonspecialLocus_subset_nonspecialLocus_tensor`: the locus grows under twisting by a relatively
  globally generated line bundle, for a quasi-compact and quasi-separated morphism of relative
  dimension at most one.
* `eventually_nonspecialLocus_tensor_objTensorPow_eq_univ`: in a proper flat family locally of
  finite presentation over a quasi-compact base, the locus is everything after twisting by a large
  power of a relatively ample line bundle.
-/

public section

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {Z Z' S S' : Scheme.{u}}

/-- The nonspecial locus of a finite locally free sheaf `E` on `Z` relatively to `g : Z ⟶ S`: the
set of the points `s` of `S` such that `H¹` of the restriction of `E` to the fibre `Z_s`
vanishes. -/
def nonspecialLocus (E : FiniteLocallyFreeSheaf Z) (g : Z ⟶ S) : Set S :=
  {s | Subsingleton (Cohomology ((Scheme.Modules.pullback (g.fiberι s)).obj E.obj) 1)}

/-- A point `s` lies in the nonspecial locus of `E` when `H¹(Z_s, E_s) = 0`. -/
@[simp]
theorem mem_nonspecialLocus {g : Z ⟶ S} {E : FiniteLocallyFreeSheaf Z} {s : S} :
    s ∈ E.nonspecialLocus g ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback (g.fiberι s)).obj E.obj) 1) :=
  Iff.rfl

/-- Isomorphic finite locally free sheaves have the same nonspecial locus. -/
theorem nonspecialLocus_congr {E F : FiniteLocallyFreeSheaf Z} (e : E ≅ F) (g : Z ⟶ S) :
    E.nonspecialLocus g = F.nonspecialLocus g :=
  Set.ext fun s ↦ subsingleton_cohomology_congr
    ((ObjectProperty.ι _ ⋙ Scheme.Modules.pullback (g.fiberι s)).mapIso e) 1

/-- If `g` is quasi-compact and quasi-separated, the nonspecial locus is compatible with base
change: the nonspecial locus of the pullback of `E`
to `Z' = Z ×_S S'` is the inverse image in `S'` of the nonspecial locus of `E`. -/
theorem nonspecialLocus_pullback_of_isPullback {g : Z ⟶ S} {g' : Z' ⟶ S'} {φ : S' ⟶ S}
    {h : Z' ⟶ Z} (H : IsPullback h g' g φ) [QuasiCompact g] [QuasiSeparated g]
    (E : FiniteLocallyFreeSheaf Z) :
    ((pullback h).obj E).nonspecialLocus g' = φ ⁻¹' E.nonspecialLocus g := by
  ext s
  rw [mem_nonspecialLocus, pullback_obj_obj]
  exact H.subsingleton_cohomology_fiber_baseChange_iff E.obj 1 s

/-- In a proper flat family, locally of finite presentation, the nonspecial locus of a finite
locally free sheaf is open. -/
theorem isOpen_nonspecialLocus (E : FiniteLocallyFreeSheaf Z) (g : Z ⟶ S) [IsProper g] [Flat g]
    [LocallyOfFinitePresentation g] : IsOpen (E.nonspecialLocus g) :=
  g.isOpen_setOf_subsingleton_cohomology_fiber_of_finiteLocallyFreeSheaf E 1

/-- Over the spectrum of a field, the only point lies in the nonspecial locus of `E` exactly when
`H¹(Z, E) = 0`. -/
theorem mem_nonspecialLocus_iff_of_field {k : Type u} [Field k] [Z.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf Z) (s : Spec (.of k)) :
    s ∈ E.nonspecialLocus (Z ↘ Spec (.of k)) ↔ Subsingleton (Cohomology E.obj 1) :=
  subsingleton_cohomology_fiber_iff_of_field E.obj s 1

/-- The nonspecial locus of a twist `E ⊗ P` by a line bundle, in terms of the restrictions of `E`
and `P` to the fibres. -/
theorem mem_nonspecialLocus_tensor_toFiniteLocallyFree {g : Z ⟶ S} {E : FiniteLocallyFreeSheaf Z}
    {P : InvertibleSheaf Z} {s : S} :
    s ∈ (E ⊗ (InvertibleSheaf.toFiniteLocallyFree Z).obj P).nonspecialLocus g ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback (g.fiberι s)).obj E.obj ⊗
        ((InvertibleSheaf.pullback (g.fiberι s)).obj P).obj) 1) := by
  rw [mem_nonspecialLocus, InvertibleSheaf.pullback_obj_obj, ObjectProperty.tensorObj_obj,
    ObjectProperty.ιOfLE_obj_obj]
  exact subsingleton_cohomology_congr
    (Functor.Monoidal.μIso (Scheme.Modules.pullback (g.fiberι s)) E.obj P.obj).symm 1

/-- The nonspecial locus depends only on the class of the line bundle in a twist. -/
theorem nonspecialLocus_tensor_congr (E : FiniteLocallyFreeSheaf Z) {P Q : InvertibleSheaf Z}
    (h : LineBundleClass.mk P = LineBundleClass.mk Q) (g : Z ⟶ S) :
    (E ⊗ (InvertibleSheaf.toFiniteLocallyFree Z).obj P).nonspecialLocus g =
      (E ⊗ (InvertibleSheaf.toFiniteLocallyFree Z).obj Q).nonspecialLocus g := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.1 h
  exact nonspecialLocus_congr
    (E ◁ᵢ (InvertibleSheaf.toFiniteLocallyFree Z).mapIso (ObjectProperty.isoMk _ e)) g

/-- If `g` is quasi-compact and quasi-separated with fibres of dimension at most one, twisting by a
line bundle globally generated relatively to `g` enlarges the nonspecial locus. -/
theorem nonspecialLocus_subset_nonspecialLocus_tensor {g : Z ⟶ S} [QuasiCompact g]
    [QuasiSeparated g] [RelativeDimensionLE 1 g] (E : FiniteLocallyFreeSheaf Z)
    {P : InvertibleSheaf Z} (hP : (LineBundleClass.mk P).IsRelativelyGloballyGenerated g) :
    E.nonspecialLocus g ⊆
      (E ⊗ (InvertibleSheaf.toFiniteLocallyFree Z).obj P).nonspecialLocus g := by
  intro s hs
  have : Subsingleton (Cohomology ((Scheme.Modules.pullback (g.fiberι s)).obj E.obj) 1) := hs
  have hPs := hP.isGloballyGenerated_pullback_fiberι s
  rw [LineBundleClass.pullback_mk, LineBundleClass.isGloballyGenerated_mk_iff] at hPs
  exact mem_nonspecialLocus_tensor_toFiniteLocallyFree.2
    (hPs.subsingleton_cohomology_one_tensorObj
      (RelativeDimensionLE.topologicalKrullDim_fiber_le s) _)

/-- Let `g : Z ⟶ S` be proper, flat and locally of finite presentation over a quasi-compact base,
and let `P` be a line bundle ample relatively to `g`. Then for all large `m`, the first cohomology
of `E ⊗ P^m` vanishes on every fibre of `g`. -/
theorem eventually_nonspecialLocus_tensor_objTensorPow_eq_univ [CompactSpace S] {g : Z ⟶ S}
    [IsProper g] [Flat g] [LocallyOfFinitePresentation g] (E : FiniteLocallyFreeSheaf Z)
    {P : InvertibleSheaf Z} (hP : (LineBundleClass.mk P).IsRelativelyAmple g) :
    ∀ᶠ m in Filter.atTop,
      (E ⊗ (InvertibleSheaf.toFiniteLocallyFree Z).obj (P.objTensorPow m)).nonspecialLocus g =
        Set.univ := by
  filter_upwards [g.eventually_forall_subsingleton_cohomology_fiber_tensor_objTensorPow E hP]
    with m hm
  exact Set.eq_univ_of_forall fun s ↦ mem_nonspecialLocus.2 (hm s 1 one_pos)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
