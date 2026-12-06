/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Strict normal crossings supports

A closed subset `Z` of a scheme `X` is a *strict normal crossings support* if it is the support of
a strict normal crossings divisor
(`AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings`).
The empty divisor is allowed, so `∅` is a strict normal crossings support of every scheme. This is
the form in which boundaries enter desingularization theorems: one asks that the reduced inverse
image of a prescribed nowhere dense closed subset under a resolving alteration be such a support,
without fixing a scheme structure or a decomposition into components.

A nonempty strict normal crossings support has pure codimension one: its maximal points, the
generic points of its irreducible components, have coheight one. So the origin of the affine plane
is not a strict normal crossings support, although it lies on the strict normal crossings divisor
`V(xy)`. Strict normal crossings divisors, and hence their supports, restrict to open subschemes:
the inverse image of a transverse datum along an open immersion is transverse.

## Main definitions

* `AlgebraicGeometry.Scheme.SNCData.comap`: the inverse image of a strict normal crossings datum
  along a morphism, componentwise.
* `AlgebraicGeometry.Scheme.IsSNCSupport`: `Z` is the support of a strict normal crossings divisor.

## Main results

* `AlgebraicGeometry.Scheme.SNCData.IsTransverse.comap`: the inverse image of a transverse datum
  along an open immersion is transverse.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings.comap`: the inverse image of a
  strict normal crossings divisor along an open immersion is a strict normal crossings divisor.
* `AlgebraicGeometry.Scheme.isSNCSupport_empty`: the empty set is a strict normal crossings
  support.
* `AlgebraicGeometry.Scheme.IsSNCSupport.preimage`: restriction to an open subscheme preserves
  strict normal crossings supports.
* `AlgebraicGeometry.Scheme.IsSNCSupport.coheight_eq_one_of_isGenericPoint`: every irreducible
  component of a strict normal crossings support has codimension one.

## References

* L. Illusie, Y. Laszlo, F. Orgogozo (eds.), *Travaux de Gabber sur l'uniformisation locale et la
  cohomologie étale des schémas quasi-excellents*, Astérisque 363–364 (2014), Exposé X, §3.3.3.
* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), §1.2.
-/

public section

open CategoryTheory Limits Order

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

namespace SNCData

/-- The inverse image of a datum along a morphism `f`: its components are the inverse images
`D_i.comap f` of the components `D_i`. -/
-- A reducible definition, so that the inverse image is indexed by the components of the original
-- datum up to reducible unfolding.
noncomputable abbrev comap (C : Y.SNCData) (f : X ⟶ Y) : X.SNCData where
  ι := C.ι
  comp i := (C.comp i).comap f

@[simp]
theorem comp_comap (C : Y.SNCData) (f : X ⟶ Y) (i : C.ι) :
    (C.comap f).comp i = (C.comp i).comap f :=
  rfl

/-- The strata of the inverse image are the inverse images of the strata. -/
@[simp]
theorem stratum_comap (C : Y.SNCData) (f : X ⟶ Y) (J : Finset (C.comap f).ι) :
    (C.comap f).stratum J = (C.stratum J).comap f := by
  rw [stratum_def, stratum_def]
  exact ((IdealSheafData.map_gc f).l_iSup₂ (f := fun j (_ : j ∈ J) ↦ C.comp j)).symm

/-- The divisor of the inverse image is the inverse image of the divisor. -/
@[simp]
theorem divisor_comap (C : Y.SNCData) (f : X ⟶ Y) : (C.comap f).divisor = C.divisor.comap f := by
  rw [divisor_def, divisor_def, IdealSheafData.comap_prod]

/-- **Transversality restricts to open subschemes.** The inverse image of a transverse datum along
an open immersion is transverse: each stratum of the inverse image is an open subscheme of the
corresponding stratum, and open immersions preserve regularity and the dimensions of local
rings. -/
theorem IsTransverse.comap {C : Y.SNCData} (hC : C.IsTransverse) (f : X ⟶ Y)
    [IsOpenImmersion f] : (C.comap f).IsTransverse := by
  refine (isTransverse_iff _).mpr fun J hJ ↦ ?_
  rw [stratum_comap]
  set I := C.stratum J
  obtain ⟨_, hdim⟩ := (isTransverse_iff C).mp hC J hJ
  let g := IdealSheafData.subschemeMap (I.comap f) I f (I.le_map_comap f)
  -- `g` is the base change of `f` along the stratum, up to the isomorphism `comapIso`.
  have hgsnd : (I.comapIso f).hom ≫ pullback.snd _ _ = g := IdealSheafData.comapIso_hom_snd I f
  have : IsOpenImmersion g := by
    rw [← hgsnd]
    infer_instance
  have hg (y : (I.comap f).subscheme) : f ((I.comap f).subschemeι y) = I.subschemeι (g y) := by
    rw [← Scheme.Hom.comp_apply, ← IdealSheafData.subschemeMap_subschemeι, Scheme.Hom.comp_apply]
  refine ⟨TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion g, fun y ↦ ?_⟩
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
    ← coheight_eq_of_isOpenImmersion f, hg, ← coheight_eq_of_isOpenImmersion g,
    ← ringKrullDim_stalk_eq_coheight, ← ringKrullDim_stalk_eq_coheight]
  exact hdim (g y)

end SNCData

namespace IdealSheafData

/-- **Strict normal crossings divisors restrict to open subschemes.** The inverse image of a strict
normal crossings divisor along an open immersion is a strict normal crossings divisor. -/
theorem IsStrictNormalCrossings.comap {D : Y.IdealSheafData} (hD : D.IsStrictNormalCrossings)
    (f : X ⟶ Y) [IsOpenImmersion f] : (D.comap f).IsStrictNormalCrossings := by
  obtain ⟨C, rfl, hreg, hC⟩ := isStrictNormalCrossings_iff.mp hD
  refine isStrictNormalCrossings_iff.mpr
    ⟨C.comap f, (C.divisor_comap f).symm, fun x hx ↦ ?_, hC.comap f⟩
  rw [support_comap] at hx
  exact (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion f x).mp
    (hreg _ hx)

end IdealSheafData

/-- A subset `Z` of a scheme `X` is a *strict normal crossings support* if it is the support of a
strict normal crossings divisor on `X`. The empty divisor is allowed, so `Z` may be empty. -/
def IsSNCSupport (X : Scheme.{u}) (Z : Set X) : Prop :=
  ∃ D : X.IdealSheafData, D.IsStrictNormalCrossings ∧ (D.support : Set X) = Z

theorem isSNCSupport_iff {Z : Set X} :
    X.IsSNCSupport Z ↔
      ∃ D : X.IdealSheafData, D.IsStrictNormalCrossings ∧ (D.support : Set X) = Z :=
  Iff.rfl

/-- The support of a strict normal crossings divisor is a strict normal crossings support. -/
theorem IdealSheafData.IsStrictNormalCrossings.isSNCSupport {D : X.IdealSheafData}
    (hD : D.IsStrictNormalCrossings) : X.IsSNCSupport D.support :=
  ⟨D, hD, rfl⟩

/-- **The empty set is a strict normal crossings support**, the support of the empty divisor. -/
@[simp]
theorem isSNCSupport_empty (X : Scheme.{u}) : X.IsSNCSupport ∅ :=
  ⟨⊤, IdealSheafData.isStrictNormalCrossings_top, by simp⟩

namespace IsSNCSupport

variable {Z : Set X}

/-- A strict normal crossings support is closed. -/
theorem isClosed (hZ : X.IsSNCSupport Z) : IsClosed Z := by
  obtain ⟨D, -, rfl⟩ := hZ
  exact D.support.isClosed

/-- A scheme is regular at every point of a strict normal crossings support. -/
theorem isRegularLocalRing (hZ : X.IsSNCSupport Z) {x : X} (hx : x ∈ Z) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨D, hD, rfl⟩ := hZ
  obtain ⟨C, rfl, hreg, -⟩ := IdealSheafData.isStrictNormalCrossings_iff.mp hD
  exact hreg x hx

/-- **Strict normal crossings supports restrict to open subschemes.** The inverse image of a
strict normal crossings support along an open immersion is a strict normal crossings support. -/
theorem preimage {Z : Set Y} (hZ : Y.IsSNCSupport Z) (f : X ⟶ Y) [IsOpenImmersion f] :
    X.IsSNCSupport (f ⁻¹' Z) := by
  obtain ⟨D, hD, rfl⟩ := hZ
  exact ⟨D.comap f, hD.comap f, by simp⟩

/-- **The maximal points of a strict normal crossings support have codimension one.** A point of
a strict normal crossings support that has no proper generization in it has coheight one. -/
theorem coheight_eq_one_of_maximal (hZ : X.IsSNCSupport Z) {x : X} (hx : Maximal (· ∈ Z) x) :
    coheight x = 1 := by
  obtain ⟨D, hD, rfl⟩ := hZ
  obtain ⟨C, rfl, -, hC⟩ := IdealSheafData.isStrictNormalCrossings_iff.mp hD
  -- `x` lies on some component `D_i`, at a point `y` of its subscheme.
  obtain ⟨i, hi⟩ : ∃ i, x ∈ (C.comp i).support := by
    by_contra! h
    refine (C.divisor.mem_support_iff_stalkIdeal_ne_top x).mp hx.prop ?_
    simp_all [IdealSheafData.stalkIdeal_eq_top_of_notMem_support]
  obtain ⟨y, rfl⟩ : x ∈ Set.range (C.stratum {i}).subschemeι := by
    rwa [IdealSheafData.range_subschemeι, SNCData.stratum_singleton]
  -- `y` is a maximal point of the subscheme, since its generizations stay in the support.
  have hy : IsMax y := fun b hb ↦ by
    have hemb := (C.stratum {i}).subschemeι.isEmbedding
    rw [Scheme.le_iff_specializes, ← hemb.specializes_iff, ← Scheme.le_iff_specializes] at hb ⊢
    refine hx.2 ?_ hb
    have hb' : (C.stratum {i}).subschemeι b ∈ (C.comp i).support := by
      rw [← SNCData.stratum_singleton, ← SetLike.mem_coe, ← IdealSheafData.range_subschemeι]
      exact ⟨b, rfl⟩
    rw [SNCData.support_divisor]
    exact (le_iSup (fun i ↦ (C.comp i).support) i) hb'
  have h := ((SNCData.isTransverse_iff C).mp hC {i} (Finset.singleton_nonempty i)).2 y
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, coheight_eq_zero.mpr hy,
    Finset.card_singleton] at h
  exact_mod_cast h

/-- **The irreducible components of a strict normal crossings support have codimension one.**
Let `T` be an irreducible component of a strict normal crossings support `Z`, that is, a maximal
irreducible subset of `Z`. Its generic point has coheight one. -/
theorem coheight_eq_one_of_isGenericPoint (hZ : X.IsSNCSupport Z) {T : Set X}
    (hT : Maximal (fun T ↦ IsIrreducible T ∧ T ⊆ Z) T) {η : X} (hη : IsGenericPoint η T) :
    coheight η = 1 := by
  refine hZ.coheight_eq_one_of_maximal ⟨hT.prop.2 hη.mem, fun z hz hηz ↦ ?_⟩
  -- The closure of a generization `z` of `η` in `Z` is irreducible, lies in `Z` and contains `T`.
  rw [Scheme.le_iff_specializes] at hηz ⊢
  have hsub : closure {z} ⊆ Z := hZ.isClosed.closure_subset_iff.mpr (by simpa using hz)
  have hTz : T ⊆ closure {z} := by
    rw [← hη.def]
    exact closure_minimal (by simpa [specializes_iff_mem_closure] using hηz) isClosed_closure
  exact specializes_iff_mem_closure.mpr
    (hη.def ▸ hT.2 ⟨isIrreducible_singleton.closure, hsub⟩ hTz (subset_closure rfl))

end IsSNCSupport

/-- **A closed point of affine `n`-space is not a strict normal crossings support for `n ≠ 1`.**
Its coheight is the number of variables `n`, not one. For `n = 2` this says that the origin of the
affine plane is not a strict normal crossings support, although it lies on the strict normal
crossings divisor `V(xy)`. -/
theorem not_isSNCSupport_singleton_of_isMaximal {k ι : Type u} [Field k] [Finite ι]
    (hι : Nat.card ι ≠ 1) {x : Spec (.of (MvPolynomial ι k))} (hx : x.asIdeal.IsMaximal) :
    ¬(Spec (.of (MvPolynomial ι k))).IsSNCSupport {x} := fun hZ ↦ by
  have h := hZ.coheight_eq_one_of_maximal (x := x) ⟨rfl, fun y hy _ ↦ hy ▸ le_rfl⟩
  rw [← idealHeight_eq_coheight, MvPolynomial.height_eq_natCard_of_isMaximal] at h
  exact hι (by exact_mod_cast h)

end AlgebraicGeometry.Scheme
