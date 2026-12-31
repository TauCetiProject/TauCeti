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
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.DimensionOne
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.AmpleLocus
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.GlobalGeneration

/-!
# The nonspecial locus of a family of vector bundles

Let `g : Z ⟶ S` be a morphism of schemes and `E` a finite locally free sheaf on `Z`. The *nonspecial
locus* of `E` is the set of points `s` of `S` with `H¹(Z_s, E_s) = 0`, where `Z_s` is the fibre of
`g` at `s` and `E_s` is the restriction of `E` to it. The name is that of nonspecial divisors on a
curve, those whose line bundle has no first cohomology.

The nonspecial locus is compatible with base change, and it is open if `g` is proper, flat and
locally of finite presentation. Suppose moreover that the fibres of `g` have dimension at most one.
Then the nonspecial locus grows when `E` is twisted by a line bundle which is globally generated
relatively to `g`. If `P` is a line bundle ample relatively to `g` and `S` is quasi-compact, then
the nonspecial locus of `E ⊗ P^m` is all of `S` for all large `m`: each point lies in the locus of
some twist by Serre vanishing, and finitely many of these open loci cover `S`.

## Main definitions

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.nonspecialLocus`: the points of the base over
  which the first cohomology of the fibre vanishes.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf`:

* `nonspecialLocus_pullback_of_isPullback`: compatibility with base change.
* `isOpen_nonspecialLocus`: openness in proper flat families, over any base.
* `nonspecialLocus_subset_nonspecialLocus_tensor`: the locus grows under twisting by a relatively
  globally generated line bundle, in relative dimension at most one.
* `eventually_nonspecialLocus_tensor_objTensorPow_eq_univ`: over a quasi-compact base, the locus is
  everything after twisting by a large power of a relatively ample line bundle.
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

/-- The nonspecial locus is compatible with base change: the nonspecial locus of the pullback of `E`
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
  rw [InvertibleSheaf.pullback_obj_obj]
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

/-- In relative dimension at most one, twisting by a line bundle globally generated relatively to
`g` enlarges the nonspecial locus: on a fibre, `E_s ⊗ P_s` receives a morphism from a direct sum of
copies of `E_s` which is surjective, and `H¹` is right exact. -/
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

/-- If `P` is a line bundle ample relatively to the proper morphism `g`, then every point of the
base lies in the nonspecial locus of `E ⊗ P^m` for all large `m`, depending on the point. This is
Serre vanishing on the fibre. -/
theorem eventually_mem_nonspecialLocus_tensor_objTensorPow {g : Z ⟶ S} [IsProper g]
    (E : FiniteLocallyFreeSheaf Z) {P : InvertibleSheaf Z}
    (hP : (LineBundleClass.mk P).IsRelativelyAmple g) (s : S) :
    ∀ᶠ m in Filter.atTop, s ∈
      (E ⊗ (InvertibleSheaf.toFiniteLocallyFree Z).obj (P.objTensorPow m)).nonspecialLocus g := by
  have hPs := hP.isAmple_pullback_fiberι s
  rw [LineBundleClass.pullback_mk] at hPs
  let p : g.fiber s ⟶ Spec (.of (S.residueField s)) := g.fiberToSpecResidueField s
  have : IsProper p := inferInstanceAs (IsProper (pullback.snd _ _))
  filter_upwards [InvertibleSheaf.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple
    _ hPs p ((Scheme.Modules.pullback (g.fiberι s)).obj E.obj)] with m hm
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.1
    (show LineBundleClass.mk ((InvertibleSheaf.pullback (g.fiberι s)).obj (P.objTensorPow m)) =
      LineBundleClass.mk (((InvertibleSheaf.pullback (g.fiberι s)).obj P).objTensorPow m) by
        simp only [← LineBundleClass.pullback_mk, LineBundleClass.mk_objTensorPow,
          LineBundleClass.pullback_pow])
  exact mem_nonspecialLocus_tensor_toFiniteLocallyFree.2
    ((subsingleton_cohomology_congr (_ ◁ᵢ e) 1).2 (hm 1 one_pos))

/-- Let `g : Z ⟶ S` be proper, flat and locally of finite presentation with fibres of dimension at
most one, over a quasi-compact base, and let `P` be a line bundle ample relatively to `g`. Then for
all large `m`, the first cohomology of `E ⊗ P^m` vanishes on every fibre of `g`. -/
theorem eventually_nonspecialLocus_tensor_objTensorPow_eq_univ [CompactSpace S] {g : Z ⟶ S}
    [IsProper g] [Flat g] [LocallyOfFinitePresentation g] [RelativeDimensionLE 1 g]
    (E : FiniteLocallyFreeSheaf Z) {P : InvertibleSheaf Z}
    (hP : (LineBundleClass.mk P).IsRelativelyAmple g) :
    ∀ᶠ m in Filter.atTop,
      (E ⊗ (InvertibleSheaf.toFiniteLocallyFree Z).obj (P.objTensorPow m)).nonspecialLocus g =
        Set.univ := by
  let U (m : ℕ) :=
    (E ⊗ (InvertibleSheaf.toFiniteLocallyFree Z).obj (P.objTensorPow m)).nonspecialLocus g
  -- Beyond some `r`, multiplication by `P ^ r` enlarges the loci.
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.1
    (hP.eventually_isRelativelyGloballyGenerated_mul_pow 1)
  have hU {m m' : ℕ} (h : m + r ≤ m') : U m ⊆ U m' := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ m' by omega)
    have hl := hr l (by omega)
    rw [one_mul, ← LineBundleClass.mk_objTensorPow] at hl
    refine (nonspecialLocus_subset_nonspecialLocus_tensor _ hl).trans ?_
    rw [nonspecialLocus_congr (α_ _ _ _ ≪≫ E ◁ᵢ Functor.Monoidal.μIso _ _ _) g,
      nonspecialLocus_tensor_congr E (Q := P.objTensorPow (m + l)) (by
        simp only [LineBundleClass.mk_tensorObj, LineBundleClass.mk_objTensorPow, pow_add])]
  choose N hN using fun s ↦
    (E.eventually_mem_nonspecialLocus_tensor_objTensorPow hP s).exists
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun s ↦ U (N s))
    (fun s ↦ isOpen_nonspecialLocus _ g) fun s _ ↦ Set.mem_iUnion.2 ⟨s, hN s⟩
  filter_upwards [Filter.eventually_ge_atTop (t.sup N + r)] with m hm
  refine Set.eq_univ_of_univ_subset (ht.trans (Set.iUnion₂_subset fun s hs ↦ hU ?_))
  have := Finset.le_sup (f := N) hs
  omega

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
