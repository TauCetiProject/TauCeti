/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.Topology.Homotopy.TopCat.ToSSet
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.Geometry.Manifold.SmoothSingular.Basic
public import TauCeti.Topology.Homotopy.RealProd

import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Homotopy invariance of smooth singular homology

Let `f g : M → N` be smooth maps of manifolds and let `F : ℝ × M → N` be a smooth map with
`F (0, x) = f x` and `F (1, x) = g x`, so that its restriction to `[0, 1] × M` is a homotopy `H`
from `f` to `g`. The singular simplicial set functor turns `H` into a simplicial homotopy
`H.toSSet : Sing M ⊗ Δ[1] ⟶ Sing N` (Mathlib's `TopCat.Homotopy.toSSet`), whose value on a pair
of an `n`-simplex `σ` and a vertex map `α : ⦋n⦌ ⟶ ⦋1⦌` is the singular simplex
`w ↦ H (t_α w, σ w)`, where `t_α w` is the total barycentric weight of the vertices that `α` sends
to `1`. The coordinate `t_α` is affine, so when `σ` is smooth this simplex is the composite of the
smooth map `F` with a pair of smooth maps on the standard simplex, and it is smooth again
(`TauCeti.range_whiskerRight_ι_comp_toSSet_h_le_smoothSingularSubcomplex`).

Thus `H.toSSet` restricts to a simplicial homotopy between the maps of smooth singular subcomplexes
induced by `f` and `g` (`TauCeti.smoothSingularSubcomplexHomotopy`). Mathlib's homotopy invariance
of simplicial homology (`SSet.Homotopy.chainComplexMap`) turns it into a chain homotopy of smooth
singular chain complexes, the smooth prism operator (`TauCeti.smoothSingularChainHomotopy`, and
directly from `F` as `ContMDiff.smoothSingularChainHomotopyOfRealProd`), requiring only a
preadditive coefficient category with coproducts (`[Preadditive C]`, `[HasCoproducts.{u} C]`).
Assuming in addition a coefficient category with homology (`[CategoryWithHomology C]`), smoothly
homotopic maps induce the same maps on smooth singular homology
(`TauCeti.homologyMap_smoothSingularSubcomplexMap_eq`,
`TauCeti.homologyMap_smoothSingularSubcomplexMap_eq_of_contMDiff`). The homotopy of smooth
subcomplexes is the restriction of the homotopy of singular simplicial sets
(`TauCeti.smoothSingularSubcomplexHomotopy_h_ι`); it sends a pair `(σ, α)` to the smooth simplex
`x ↦ F (t_α x, σ x)` (`TauCeti.toContinuousMap_smoothSingularSubcomplexHomotopy_h_app`).

The prism is natural: postcomposing `F` with a smooth map `φ` postcomposes the simplicial homotopy
and the chain homotopy with the maps induced by `φ`
(`TauCeti.smoothSingularSubcomplexHomotopy_h_comp`, `TauCeti.smoothSingularChainHomotopy_comp_hom`,
`ContMDiff.smoothSingularChainHomotopyOfRealProd_comp_hom`). A homotopy constant in time,
`F (t, x) = f x`, induces the constant simplicial homotopy, whose prism simplices are degenerate
(`TauCeti.smoothSingularSubcomplexHomotopy_h_eq_fst_comp`).

The homotopy is required to be the restriction of a smooth map on all of `ℝ × M`
(`TauCeti.homotopyOfRealProd`), not merely smooth on `[0, 1] × M`: a smooth simplex is locally the
restriction of a smooth map on an open subset of `ℝⁿ`, and the affine coordinate `t_α` takes values
outside `[0, 1]` off the simplex.

The comparison of smooth with singular chains passes to smooth homotopy retracts. Let
`f : M → N` and `g : N → M` be smooth maps such that a smooth map `F : ℝ × M → M` joins
`F (0, ·) = id` to `F (1, ·) = g ∘ f`. Assuming `[CategoryWithHomology C]`, smooth and singular
homology are both homotopy invariant, so in every degree `f` and `g` exhibit the comparison map of
`M` as a retract, in the arrow category, of that of `N`. A retract of an isomorphism is an
isomorphism, so if the comparison is a quasi-isomorphism for `N` then it is one for `M`
(`TauCeti.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_homotopy`). This needs no
inverse of `f`, only a smooth homotopy from the identity to `g ∘ f`; for mutually inverse smooth
maps, take the constant homotopy `Prod.snd`.

On a smoothly contractible manifold `M` with a smooth contraction `F : ℝ × M → M` from the identity
to a constant map `c`, the inclusion is likewise a chain homotopy equivalence (requiring only
`[Preadditive C] [HasCoproducts.{u} C]`) with inverse induced by collapsing `M` to `c`
(`TauCeti.smoothSingularChainHomotopyEquivOfContMDiff`,
`TauCeti.ι_smoothSingularChainHomotopyEquivOfContMDiff_inv_f_zero`), and hence a quasi-isomorphism
under `[CategoryWithHomology C]`
(`TauCeti.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_contMDiff`).

Homotopy invariance is an input of the comparison of smooth with continuous singular homology by a
Mayer–Vietoris induction; positive-degree smooth homology vanishing and the empty and star-convex
open-set applications are in `TauCeti.Geometry.Manifold.SmoothSingular.Contractible`.

## Main definitions and results

* `TauCeti.smoothSingularSubcomplexHomotopy`: a smooth homotopy induces a simplicial homotopy of
  the maps of smooth singular subcomplexes, restricting the homotopy of singular simplicial sets.
* `TauCeti.toContinuousMap_smoothSingularSubcomplexHomotopy_h_app`: the prism simplices.
* `TauCeti.smoothSingularChainHomotopy`: the induced chain homotopy of smooth singular chains.
* `TauCeti.smoothSingularChainHomotopy_comp_hom`,
  `ContMDiff.smoothSingularChainHomotopyOfRealProd_comp_hom`: naturality of the prism operator.
* `TauCeti.smoothSingularSubcomplexHomotopy_h_eq_fst_comp`: the prism of a homotopy constant in
  time.
* `ContMDiff.smoothSingularChainHomotopyOfRealProd`: the smooth singular chain homotopy obtained
  directly from a jointly smooth map `F : ℝ × M → N` with prescribed endpoint slices
  `F (0, ·) = f` and `F (1, ·) = g`.
* `TauCeti.homologyMap_smoothSingularSubcomplexMap_eq`,
  `TauCeti.homologyMap_smoothSingularSubcomplexMap_eq_of_contMDiff`: under
  `[CategoryWithHomology C]`, smoothly homotopic maps induce the same map on smooth singular
  homology.
* `TauCeti.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_homotopy`: under
  `[CategoryWithHomology C]`, the inclusion of smooth singular chains into singular chains stays a
  quasi-isomorphism on smooth homotopy retracts.
* `TauCeti.smoothSingularChainHomotopyEquivOfContMDiff`,
  `TauCeti.ι_smoothSingularChainHomotopyEquivOfContMDiff_inv_f_zero`,
  `TauCeti.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_contMDiff`: chain homotopy
  equivalence, `0`-simplex inverse evaluation, and (under `[CategoryWithHomology C]`)
  quasi-isomorphism for a smoothly contractible charted space.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18, *Smooth Singular Homology*,
  proof of Theorem 18.7.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial Opposite Set Convexity
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

section Homotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
  {f g : M → N} {F : ℝ × M → N}

/-- **The prism simplex of a smooth simplex.** Let `H` be a homotopy from `f` to `g` that is the
restriction to `[0, 1] × M` of a map `F : ℝ × M → N`. The simplicial homotopy `H.toSSet` of
singular simplicial sets sends the pair of a smooth `n`-simplex `σ` and a vertex map
`α : ⦋n⦌ ⟶ ⦋1⦌` to the singular simplex `x ↦ F (t_α x, σ x)` on `Δⁿ`, where the time coordinate
`t_α` is the affine map of `α` followed by the coordinate of `Δ¹`. -/
theorem toSSetObjEquiv_whiskerRight_ι_comp_toSSet_h_app {f g : TopCat.of M ⟶ TopCat.of N}
    (H : TopCat.Homotopy f g) (hFH : ∀ p : unitInterval × M, F (p.1, p.2) = H p) {n : ℕ}
    (σ : SmoothSimplex I M n) (α : Δ[1] _⦋n⦌) (x : fullSimplex n) :
    (TopCat.of N).toSSetObjEquiv _
        ((((smoothSingularSubcomplex I M).ι ▷ Δ[1]) ≫ H.toSSet.h).app _ (σ, α))
        (fullSimplexEquivStdSimplex n x) =
      F (simplexMapAmbient (SSet.stdSimplex.objEquiv α) x.val 0, σ.toContinuousMap x) := by
  rw [simplexMapAmbient_coe_apply, Fin.succ_zero_eq_one,
    ← SSet.stdSimplex.coe_homeomorph_toSSetObjEquiv_toSSetObjI_app,
    SmoothSimplex.toContinuousMap_apply]
  refine Eq.trans ?_ (hFH (TopCat.I.homeomorph _, _)).symm
  -- The value of the image of `(σ, α)` under `toSSet.map H.h` is that of `H.h` on the pair of
  -- simplices assembled by `μ`, whose components are `σ` and the interval simplex of `α`
  -- (`simplexMap_μ_apply`). Then `H.h (a, b) = H (I.homeomorph b, a)` holds by definition
  -- (`TopCat.Homotopy.h_hom_apply`), and `simplexMap` is `toSSetObjEquiv` read on `ULift`.
  exact congrArg (ConcreteCategory.hom H.h) (TauCeti.TopCat.simplexMap_μ_apply σ.val
    (SSet.stdSimplex.toSSetObjI.app _ α) (ULift.up (fullSimplexEquivStdSimplex n x)))

/-- **The prism of a smooth simplex under a smooth homotopy is smooth.** Let `H` be a homotopy from
`f` to `g` that is the restriction to `[0, 1] × M` of a smooth map `F : ℝ × M → N`. The simplicial
homotopy `H.toSSet` of singular simplicial sets sends the pairs of a smooth simplex and a vertex map
`⦋n⦌ ⟶ ⦋1⦌` to smooth simplices. -/
theorem range_whiskerRight_ι_comp_toSSet_h_le_smoothSingularSubcomplex
    {f g : TopCat.of M ⟶ TopCat.of N} (H : TopCat.Homotopy f g)
    (hF : ContMDiff (𝓘(ℝ).prod I) J ∞ F) (hFH : ∀ p : unitInterval × M, F (p.1, p.2) = H p) :
    SSet.Subcomplex.range (((smoothSingularSubcomplex I M).ι ▷ Δ[1]) ≫ H.toSSet.h) ≤
      smoothSingularSubcomplex J N := by
  rintro ⟨k⟩ _ ⟨⟨σ, α⟩, rfl⟩
  induction k using SimplexCategory.rec with | _ n => ?_
  -- The prism simplex is `F` composed with the affine time coordinate of `α` and with `σ`.
  have hval : (TopCat.of N).toSSetObjEquiv _
      ((((smoothSingularSubcomplex I M).ι ▷ Δ[1]) ≫ H.toSSet.h).app _ (σ, α)) ∘
        fullSimplexEquivStdSimplex n = fun x ↦
      F (simplexMapAmbient (SSet.stdSimplex.objEquiv α) x.val 0,
        SmoothSimplex.toContinuousMap (I := I) σ x) :=
    funext (toSSetObjEquiv_whiskerRight_ι_comp_toSSet_h_app (I := I) H hFH σ α)
  rw [mem_smoothSingularSubcomplex_iff, hval]
  have hA : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞
      fun y ↦ simplexMapAmbient (SSet.stdSimplex.objEquiv α) y 0 :=
    ((EuclideanSpace.proj (0 : Fin 1)).contDiff.comp
      (simplexMapAmbient (SSet.stdSimplex.objEquiv α)).contDiff).contMDiff
  exact hF.comp_contMDiffOnSubset
    ((hA.contMDiffOnSubset (s := fullSimplex n)).prodMk
      (SmoothSimplex.contMDiffOnSubset_toContinuousMap (I := I) σ))

variable (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
  (H : TopCat.Homotopy (TopCat.ofHom ⟨f, hf.continuous⟩) (TopCat.ofHom ⟨g, hg.continuous⟩))
  (hF : ContMDiff (𝓘(ℝ).prod I) J ∞ F) (hFH : ∀ p : unitInterval × M, F (p.1, p.2) = H p)

/-- **A smooth homotopy induces a homotopy of smooth singular subcomplexes.** A homotopy `H` from
`f` to `g` that is the restriction to `[0, 1] × M` of a smooth map `F : ℝ × M → N` induces a
simplicial homotopy between the maps of smooth singular subcomplexes induced by `f` and `g`: the
restriction of the simplicial homotopy `H.toSSet` of singular simplicial sets. -/
def smoothSingularSubcomplexHomotopy :
    SSet.Homotopy (smoothSingularSubcomplexMap f hf) (smoothSingularSubcomplexMap g hg) where
  h := SSet.Subcomplex.lift (((smoothSingularSubcomplex I M).ι ▷ Δ[1]) ≫ H.toSSet.h)
    (range_whiskerRight_ι_comp_toSSet_h_le_smoothSingularSubcomplex H hF hFH)
  h₀ := by
    rw [← cancel_mono (smoothSingularSubcomplex J N).ι, Category.assoc, SSet.Subcomplex.lift_ι,
      SSet.ι₀_comp_assoc, H.toSSet.h₀]
    exact (smoothSingularSubcomplexMap_ι hf).symm
  h₁ := by
    rw [← cancel_mono (smoothSingularSubcomplex J N).ι, Category.assoc, SSet.Subcomplex.lift_ι,
      SSet.ι₁_comp_assoc, H.toSSet.h₁]
    exact (smoothSingularSubcomplexMap_ι hg).symm
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

/-- The homotopy of smooth singular subcomplexes induced by a smooth homotopy is the restriction of
the homotopy of singular simplicial sets. -/
@[reassoc (attr := simp)]
theorem smoothSingularSubcomplexHomotopy_h_ι :
    (smoothSingularSubcomplexHomotopy hf hg H hF hFH).h ≫ (smoothSingularSubcomplex J N).ι =
      ((smoothSingularSubcomplex I M).ι ▷ Δ[1]) ≫ H.toSSet.h :=
  SSet.Subcomplex.lift_ι _
    (range_whiskerRight_ι_comp_toSSet_h_le_smoothSingularSubcomplex H hF hFH)

/-- **The prism simplices of a smooth homotopy.** The simplicial homotopy of smooth singular
subcomplexes induced by a smooth homotopy `F` sends the pair of a smooth `n`-simplex `σ` and a
vertex map `α : ⦋n⦌ ⟶ ⦋1⦌` to the smooth simplex `x ↦ F (t_α x, σ x)` on `Δⁿ`, where the time
coordinate `t_α` is the affine map of `α` followed by the coordinate of `Δ¹`. -/
theorem toContinuousMap_smoothSingularSubcomplexHomotopy_h_app {n : ℕ} (σ : SmoothSimplex I M n)
    (α : Δ[1] _⦋n⦌) (x : fullSimplex n) :
    SmoothSimplex.toContinuousMap (I := J)
        ((smoothSingularSubcomplexHomotopy hf hg H hF hFH).h.app _ (σ, α)) x =
      F (simplexMapAmbient (SSet.stdSimplex.objEquiv α) x.val 0, σ.toContinuousMap x) := by
  rw [SmoothSimplex.toContinuousMap_apply, ← toSSetObjEquiv_whiskerRight_ι_comp_toSSet_h_app H hFH,
    ← smoothSingularSubcomplexHomotopy_h_ι hf hg H hF hFH, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Subfunctor.ι_app, TypeCat.ofHom_apply]

/-- Two maps of simplicial sets into a smooth singular subcomplex are equal if they send every
`n`-simplex to smooth simplices agreeing on `Δⁿ`. -/
private theorem hom_ext_smoothSingularSubcomplex {X : SSet.{u}}
    {a b : X ⟶ (smoothSingularSubcomplex J N : SSet.{u})}
    (h : ∀ (n : ℕ) (x : X _⦋n⦌) (y : fullSimplex n),
      SmoothSimplex.toContinuousMap (a.app _ x) y = SmoothSimplex.toContinuousMap (b.app _ x) y) :
    a = b := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ n => ?_
  exact congrArg Subtype.val (SmoothSimplex.ext (h n x))

/-- **Naturality of the smooth prism.** Postcomposing a smooth homotopy `F` with a smooth map `φ`
postcomposes the induced simplicial homotopy of smooth singular subcomplexes with the map of smooth
singular subcomplexes induced by `φ`. -/
theorem smoothSingularSubcomplexHomotopy_h_comp {E'' H'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {P : Type u}
    [TopologicalSpace P] [ChartedSpace H'' P] {φ : N → P} (hφ : ContMDiff J K ∞ φ)
    (H' : TopCat.Homotopy (TopCat.ofHom ⟨φ ∘ f, (hφ.comp hf).continuous⟩)
      (TopCat.ofHom ⟨φ ∘ g, (hφ.comp hg).continuous⟩))
    (hFH' : ∀ p : unitInterval × M, φ (F (p.1, p.2)) = H' p) :
    (smoothSingularSubcomplexHomotopy (hφ.comp hf) (hφ.comp hg) H' (hφ.comp hF) hFH').h =
      (smoothSingularSubcomplexHomotopy hf hg H hF hFH).h ≫ smoothSingularSubcomplexMap φ hφ := by
  refine hom_ext_smoothSingularSubcomplex fun n ⟨σ, α⟩ y ↦ ?_
  -- Both prism simplices are `y ↦ φ (F (t_α y, σ y))` on `Δⁿ`.
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    toContinuousMap_smoothSingularSubcomplexHomotopy_h_app,
    SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app, ContinuousMap.comp_apply,
    toContinuousMap_smoothSingularSubcomplexHomotopy_h_app, ContinuousMap.coe_mk φ,
    Function.comp_apply]

/-- **The prism of a homotopy constant in time.** If the smooth homotopy `F` does not depend on
time, `F (t, x) = f x`, then the induced simplicial homotopy of smooth singular subcomplexes is the
constant one: it sends the pair of a smooth simplex `σ` and a vertex map `α` to `f ∘ σ`. -/
theorem smoothSingularSubcomplexHomotopy_h_eq_fst_comp (hFf : ∀ p, F p = f p.2) :
    (smoothSingularSubcomplexHomotopy hf hg H hF hFH).h =
      SemiCartesianMonoidalCategory.fst _ _ ≫ smoothSingularSubcomplexMap f hf := by
  refine hom_ext_smoothSingularSubcomplex fun n ⟨σ, α⟩ y ↦ ?_
  -- Both simplices are `y ↦ f (σ y)` on `Δⁿ`.
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    toContinuousMap_smoothSingularSubcomplexHomotopy_h_app,
    SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app, ContinuousMap.comp_apply,
    hFf, ContinuousMap.coe_mk f]
  -- The projection `fst` of the cartesian product of simplicial sets sends `(σ, α)` to `σ` by
  -- definition.
  rfl

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- **The smooth prism operator.** A smooth homotopy from `f` to `g` induces a chain homotopy
between the maps of smooth singular chain complexes induced by `f` and `g`, with coefficients in
`R`. -/
def smoothSingularChainHomotopy :
    Homotopy (SSet.chainComplexMap (smoothSingularSubcomplexMap f hf) R)
      (SSet.chainComplexMap (smoothSingularSubcomplexMap g hg) R) :=
  (smoothSingularSubcomplexHomotopy hf hg H hF hFH).chainComplexMap R

/-- The smooth prism operator is the chain homotopy that Mathlib's homotopy invariance of
simplicial homology attaches to the simplicial homotopy of smooth singular subcomplexes. -/
theorem smoothSingularChainHomotopy_def :
    smoothSingularChainHomotopy hf hg H hF hFH R =
      (smoothSingularSubcomplexHomotopy hf hg H hF hFH).chainComplexMap R :=
  (rfl)

/-- **Naturality of the smooth prism operator.** Postcomposing a smooth homotopy `F` with a smooth
map `φ` postcomposes the induced chain homotopy of smooth singular chains with the chain map induced
by `φ`. -/
theorem smoothSingularChainHomotopy_comp_hom {E'' H'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {P : Type u}
    [TopologicalSpace P] [ChartedSpace H'' P] {φ : N → P} (hφ : ContMDiff J K ∞ φ)
    (H' : TopCat.Homotopy (TopCat.ofHom ⟨φ ∘ f, (hφ.comp hf).continuous⟩)
      (TopCat.ofHom ⟨φ ∘ g, (hφ.comp hg).continuous⟩))
    (hFH' : ∀ p : unitInterval × M, φ (F (p.1, p.2)) = H' p) (p q : ℕ) :
    (smoothSingularChainHomotopy (hφ.comp hf) (hφ.comp hg) H' (hφ.comp hF) hFH' R).hom p q =
      (smoothSingularChainHomotopy hf hg H hF hFH R).hom p q ≫
        (SSet.chainComplexMap (smoothSingularSubcomplexMap φ hφ) R).f q := by
  have h := SSet.Homotopy.chainComplexMap_hom_comm (u := 𝟙 _)
    (smoothSingularSubcomplexHomotopy hf hg H hF hFH)
    (smoothSingularSubcomplexHomotopy (hφ.comp hf) (hφ.comp hg) H' (hφ.comp hF) hFH')
    (by rw [id_whiskerRight, Category.id_comp,
      smoothSingularSubcomplexHomotopy_h_comp hf hg H hF hFH hφ H' hFH']) R p q
  rw [smoothSingularChainHomotopy_def, smoothSingularChainHomotopy_def]
  simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.id_f, Category.id_comp] using h

include hF hFH in
/-- **Homotopy invariance of smooth singular homology.** Maps that are homotopic through a homotopy
which is the restriction of a smooth map `ℝ × M → N` induce the same map on smooth singular
homology. -/
theorem homologyMap_smoothSingularSubcomplexMap_eq [CategoryWithHomology C] (n : ℕ) :
    SSet.homologyMap (smoothSingularSubcomplexMap f hf) R n =
      SSet.homologyMap (smoothSingularSubcomplexMap g hg) R n :=
  (smoothSingularSubcomplexHomotopy hf hg H hF hFH).congr_homologyMap R n

end Homotopy

end TauCeti

namespace ContMDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
  {f g : M → N} {F : ℝ × M → N}

/-- **The smooth prism homotopy from a jointly smooth map on `ℝ × M`.** A smooth map
`F : ℝ × M → N` with `F (0, ·) = f` and `F (1, ·) = g` induces a chain homotopy between the maps
on smooth singular chain complexes induced by `f` and `g`. -/
def smoothSingularChainHomotopyOfRealProd {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{u} C] (hF : ContMDiff (𝓘(ℝ).prod I) J ∞ F) (h₀ : ∀ x, F (0, x) = f x)
    (h₁ : ∀ x, F (1, x) = g x) (R : C) :
    Homotopy
      (SSet.chainComplexMap
        (TauCeti.smoothSingularSubcomplexMap f
          ((hF.comp (contMDiff_const.prodMk contMDiff_id)).congr fun x ↦ (h₀ x).symm)) R)
      (SSet.chainComplexMap
        (TauCeti.smoothSingularSubcomplexMap g
          ((hF.comp (contMDiff_const.prodMk contMDiff_id)).congr fun x ↦ (h₁ x).symm)) R) :=
  let hf : ContMDiff I J ∞ f :=
    (hF.comp (contMDiff_const.prodMk contMDiff_id)).congr fun x ↦ (h₀ x).symm
  let hg : ContMDiff I J ∞ g :=
    (hF.comp (contMDiff_const.prodMk contMDiff_id)).congr fun x ↦ (h₁ x).symm
  TauCeti.smoothSingularChainHomotopy hf hg
    (TauCeti.homotopyOfRealProd hF.continuous h₀ h₁)
    hF (fun p ↦ (TauCeti.homotopyOfRealProd_apply hF.continuous h₀ h₁ p).symm) R

/-- The components of `ContMDiff.smoothSingularChainHomotopyOfRealProd` are those of
`TauCeti.smoothSingularChainHomotopy` applied to the restricted homotopy
`TauCeti.homotopyOfRealProd`. -/
theorem smoothSingularChainHomotopyOfRealProd_hom {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{u} C] (hF : ContMDiff (𝓘(ℝ).prod I) J ∞ F) (h₀ : ∀ x, F (0, x) = f x)
    (h₁ : ∀ x, F (1, x) = g x) (R : C) (p q : ℕ) :
    (hF.smoothSingularChainHomotopyOfRealProd h₀ h₁ R).hom p q =
      (TauCeti.smoothSingularChainHomotopy
        ((hF.comp (contMDiff_const.prodMk contMDiff_id)).congr fun x ↦ (h₀ x).symm)
        ((hF.comp (contMDiff_const.prodMk contMDiff_id)).congr fun x ↦ (h₁ x).symm)
        (TauCeti.homotopyOfRealProd hF.continuous h₀ h₁)
        hF (fun r ↦ (TauCeti.homotopyOfRealProd_apply hF.continuous h₀ h₁ r).symm) R).hom p q :=
  (rfl)

/-- **Naturality of the smooth prism homotopy from a map on `ℝ × M`.** The chain homotopy of
`φ ∘ F` is that of `F` followed by the chain map induced by `φ`. -/
theorem smoothSingularChainHomotopyOfRealProd_comp_hom {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{u} C] {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {P : Type u} [TopologicalSpace P]
    [ChartedSpace H'' P] {φ : N → P} (hF : ContMDiff (𝓘(ℝ).prod I) J ∞ F)
    (hφ : ContMDiff J K ∞ φ) (h₀ : ∀ x, F (0, x) = f x)
    (h₁ : ∀ x, F (1, x) = g x) (R : C) (p q : ℕ) :
    ((hφ.comp hF).smoothSingularChainHomotopyOfRealProd (f := φ ∘ f) (g := φ ∘ g)
        (fun x ↦ congrArg φ (h₀ x)) (fun x ↦ congrArg φ (h₁ x)) R).hom p q =
      (hF.smoothSingularChainHomotopyOfRealProd h₀ h₁ R).hom p q ≫
        (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap φ hφ) R).f q := by
  rw [smoothSingularChainHomotopyOfRealProd_hom, smoothSingularChainHomotopyOfRealProd_hom]
  exact TauCeti.smoothSingularChainHomotopy_comp_hom _ _ _ hF _ R hφ _ _ p q

end ContMDiff

namespace TauCeti

section HomotopyRealProd

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
  {f g : M → N} {F : ℝ × M → N}
  {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- Smooth maps `f` and `g` joined by a smooth map `F : ℝ × M → N`, with `F (0, ·) = f` and
`F (1, ·) = g`, induce the same map on smooth singular homology. -/
theorem homologyMap_smoothSingularSubcomplexMap_eq_of_contMDiff [CategoryWithHomology C]
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g) (hF : ContMDiff (𝓘(ℝ).prod I) J ∞ F)
    (h₀ : ∀ x, F (0, x) = f x) (h₁ : ∀ x, F (1, x) = g x) (n : ℕ) :
    SSet.homologyMap (smoothSingularSubcomplexMap f hf) R n =
      SSet.homologyMap (smoothSingularSubcomplexMap g hg) R n :=
  (hF.smoothSingularChainHomotopyOfRealProd h₀ h₁ R).homologyMap_eq n

end HomotopyRealProd

/-! ### Smooth homotopy retracts -/

section Retract

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
  {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C] [CategoryWithHomology C] (R : C)

/-- **The comparison passes to smooth homotopy retracts.** Let `f : M → N` and `g : N → M` be
smooth maps, and let a smooth map `F : ℝ × M → M` join `F (0, ·) = id` to `F (1, ·) = g ∘ f`. If
the inclusion of smooth singular chains into singular chains of `N` is a quasi-isomorphism, then
so is that of `M`. -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_homotopy {f : M → N} {g : N → M}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g) {F : ℝ × M → M}
    (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F) (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = g (f x))
    (hN : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R)) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hNn : IsIso (SSet.homologyMap (smoothSingularSubcomplex J N).ι R n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  let tf : TopCat.of M ⟶ TopCat.of N := TopCat.ofHom ⟨f, hf.continuous⟩
  let tg : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨g, hg.continuous⟩
  -- The restriction of `F` to `[0, 1] × M` is a homotopy from the identity to `g ∘ f`.
  let K : TopCat.Homotopy (𝟙 (TopCat.of M)) (tf ≫ tg) := homotopyOfRealProd hF.continuous h₀ h₁
  have hsing : SSet.homologyMap (TopCat.toSSet.map tf) R n ≫
      SSet.homologyMap (TopCat.toSSet.map tg) R n = 𝟙 _ := by
    rw [← SSet.homologyMap_comp, ← Functor.map_comp, ← K.toSSet.congr_homologyMap R n,
      TopCat.toSSet.map_id, SSet.homologyMap_id]
  have hsmooth : SSet.homologyMap (smoothSingularSubcomplexMap f hf) R n ≫
      SSet.homologyMap (smoothSingularSubcomplexMap g hg) R n = 𝟙 _ := by
    rw [← SSet.homologyMap_comp, ← smoothSingularSubcomplexMap_comp,
      ← homologyMap_smoothSingularSubcomplexMap_eq_of_contMDiff R contMDiff_id (hg.comp hf) hF h₀
        h₁ n, smoothSingularSubcomplexMap_id, SSet.homologyMap_id]
  -- In degree `n`, `f` and `g` make the comparison of `M` a retract of the comparison of `N`.
  let h : RetractArrow (SSet.homologyMap (smoothSingularSubcomplex I M).ι R n)
      (SSet.homologyMap (smoothSingularSubcomplex J N).ι R n) :=
    { i := Arrow.homMk (SSet.homologyMap (smoothSingularSubcomplexMap f hf) R n)
        (SSet.homologyMap (TopCat.toSSet.map tf) R n) (by
          simp only [Arrow.mk_hom, ← SSet.homologyMap_comp, smoothSingularSubcomplexMap_ι, tf])
      r := Arrow.homMk (SSet.homologyMap (smoothSingularSubcomplexMap g hg) R n)
        (SSet.homologyMap (TopCat.toSSet.map tg) R n) (by
          simp only [Arrow.mk_hom, ← SSet.homologyMap_comp, smoothSingularSubcomplexMap_ι, tg])
      retract := Arrow.hom_ext _ _ hsmooth hsing }
  exact (MorphismProperty.isomorphisms C).of_retract h hNn

end Retract

/-! ### Chain homotopy equivalence for smoothly contractible spaces -/

section Contractible

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

private def homotopy_ι_comp_constToSmoothSingularSubcomplex
    {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)
    {F : ℝ × M → M} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F) (c : M)
    (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = c) :
    Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R ≫
        SSet.chainComplexMap (constToSmoothSingularSubcomplex I (TopCat.of M) c) R)
      (𝟙 _) := by
  refine (Homotopy.ofEq ?_).trans
    ((hF.smoothSingularChainHomotopyOfRealProd (f := id) (g := fun _ ↦ c) h₀ h₁ R).symm.trans
      (Homotopy.ofEq ?_))
  · rw [← Functor.map_comp, ι_comp_constToSmoothSingularSubcomplex]
  · rw [smoothSingularSubcomplexMap_id]
    exact ((SSet.chainComplexFunctor C).obj R).map_id _

private def homotopy_constToSmoothSingularSubcomplex_comp_ι
    {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)
    {F : ℝ × M → M} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F) (c : M)
    (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = c) :
    Homotopy
      (SSet.chainComplexMap (constToSmoothSingularSubcomplex I (TopCat.of M) c) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
      (𝟙 _) := by
  let K : TopCat.Homotopy (𝟙 (TopCat.of M)) (TopCat.ofHom (ContinuousMap.const M c)) :=
    homotopyOfRealProd hF.continuous h₀ h₁
  refine (Homotopy.ofEq ?_).trans ((K.toSSet.chainComplexMap R).symm.trans (Homotopy.ofEq ?_))
  · rw [← Functor.map_comp, constToSmoothSingularSubcomplex_ι]
  · rw [TopCat.toSSet.map_id]
    exact ((SSet.chainComplexFunctor C).obj R).map_id _

/-- **Chain homotopy equivalence on a smoothly contractible charted space.** If `F : ℝ × M → M` is
a smooth homotopy from the identity `F (0, ·) = id` to a constant map `F (1, ·) = c`, then the
inclusion of smooth singular chains into singular chains is a chain homotopy equivalence, with
inverse induced by collapsing `M` to the constant smooth `0`-simplex at `c`. -/
def smoothSingularChainHomotopyEquivOfContMDiff
    {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)
    {F : ℝ × M → M} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F) (c : M)
    (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = c) :
    HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) where
  hom := SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R
  inv := SSet.chainComplexMap (constToSmoothSingularSubcomplex I (TopCat.of M) c) R
  homotopyHomInvId := homotopy_ι_comp_constToSmoothSingularSubcomplex R hF c h₀ h₁
  homotopyInvHomId := homotopy_constToSmoothSingularSubcomplex_comp_ι R hF c h₀ h₁

/-- The forward map of `smoothSingularChainHomotopyEquivOfContMDiff` is the chain map induced by the
inclusion of smooth singular simplices. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfContMDiff_hom
    {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)
    {F : ℝ × M → M} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F) (c : M)
    (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = c) :
    (smoothSingularChainHomotopyEquivOfContMDiff R hF c h₀ h₁).hom =
      SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R := by
  rfl

/-- The inverse map of `smoothSingularChainHomotopyEquivOfContMDiff` is the chain map induced by
collapsing `M` to the constant smooth `0`-simplex at `c`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfContMDiff_inv
    {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)
    {F : ℝ × M → M} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F) (c : M)
    (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = c) :
    (smoothSingularChainHomotopyEquivOfContMDiff R hF c h₀ h₁).inv =
      SSet.chainComplexMap (constToSmoothSingularSubcomplex I (TopCat.of M) c) R := by
  rfl

/-- On a smoothly contractible charted space with contraction centre `c`, the homotopy inverse of
`smoothSingularChainHomotopyEquivOfContMDiff` sends the summand of every singular `0`-simplex to
the summand of the smooth `0`-simplex at `c`. -/
@[reassoc]
theorem ι_smoothSingularChainHomotopyEquivOfContMDiff_inv_f_zero
    {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)
    {F : ℝ × M → M} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F) (c : M)
    (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = c)
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋0⦌) :
    (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ ≫
        (smoothSingularChainHomotopyEquivOfContMDiff R hF c h₀ h₁).inv.f 0 =
      (smoothSingularSubcomplex I M : SSet).ιChainComplex ((SmoothSimplex.equiv₀ I M).symm c) := by
  rw [smoothSingularChainHomotopyEquivOfContMDiff_inv, SSet.ι_chainComplexMap_f,
    constToSmoothSingularSubcomplex_app_zero]

/-- On a smoothly contractible charted space, the inclusion of smooth singular chains into singular
chains is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_contMDiff
    {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C]
    [CategoryWithHomology C] (R : C)
    {F : ℝ × M → M} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F) (c : M)
    (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = c) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) := by
  rw [← smoothSingularChainHomotopyEquivOfContMDiff_hom R hF c h₀ h₁]
  exact (smoothSingularChainHomotopyEquivOfContMDiff R hF c h₀ h₁).quasiIso_hom

end Contractible

end TauCeti
