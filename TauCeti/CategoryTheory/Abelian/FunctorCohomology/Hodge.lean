/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TauCeti.Algebra.Category.CommAlgCat.HodgePair
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction

/-!
# Hodge cohomology of functors on algebras

Let `k` be a commutative ring and `N` a functor from commutative `k`-algebras to abelian groups.
Its *Hodge cohomology* in degree `q` is
```
  H^q_Hdg(N) = Ext^q((A, A^ι) ↦ N(A ⊕ A^ι), (A, A^ι) ↦ ⋀_A A^ι),
```
the `Ext` group, in the abelian category of functors from Hodge pairs over `k`
(`TauCeti.CommAlgCat.HodgePair`) to abelian groups, from `N` evaluated on the square-zero
extensions `A ⊕ A^ι` to the exterior algebras `⋀_A A^ι`. It is a `k`-module through the action
of `k` on the exterior algebras. For a set-valued functor `X` on `k`-algebras one writes
`H^q_Hdg(X)` for the Hodge cohomology of the free abelian group functor `X ⋙ AddCommGrpCat.free`;
this file works with `N` directly.

These groups stand in for the coherent cohomology groups `H^q(X, Ωᵖ)` of a smooth variety, the
scaling `s_t` playing the part of the grading by `p`; no comparison with coherent cohomology is
made here.

## Main definitions

* `CategoryTheory.Functor.HodgeCohomology N q`: the Hodge cohomology `H^q_Hdg(N)`, a `k`-module.
* `CategoryTheory.Functor.HodgeCohomology.pullback α q`: the `k`-linear pull-back
  `H^q_Hdg(N) → H^q_Hdg(N')` along a natural transformation `α : N' ⟶ N`.
* `CategoryTheory.Functor.HodgeCohomology.scale t N q`: the scaling `s_t` of `H^q_Hdg(N)`, induced
  by the scaling `(a, m) ↦ (a, t • m)` of Hodge pairs (`TauCeti.CommAlgCat.HodgePair.scaleEnd`)
  on the square-zero extensions.

## Main results

* `CategoryTheory.Functor.HodgeCohomology.pullback_comp`,
  `CategoryTheory.Functor.HodgeCohomology.scale_mul`,
  `CategoryTheory.Functor.HodgeCohomology.pullback_comp_scale`: pull-backs are functorial, the
  scalings form an action of the multiplicative monoid of `k`, and they commute with pull-backs.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/Cohomology/Hodge/Site.lean`
  (declarations `New.Variety.hodgeCoeff`, `New.Variety.HodgeH`, `New.Variety.HodgeH.map`,
  `New.Variety.HodgeH.scale`); Apache 2.0, Copyright 2026 Anthropic, PBC. The `k`-module
  structure is taken from `TauCeti.Abelian.ExtWithAction`.

## Provenance

Adapted from `Hodge/Basic.lean` of Tau Ceti pull request #47241 by Dharmavati213, with its Hodge
pairs replaced by `TauCeti.CommAlgCat.HodgePair` and its exterior coefficient functor by
`TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp`; the supporting lemmas
`TauCeti.Abelian.ExtWithAction.precompLinearMap_mk₀_id`, `precompLinearMap_mk₀_comp` and
`TauCeti.CommAlgCat.HodgePair.scaleEnd_one`, `scaleEnd_mul` come from the same pull request.
-/

public section

open CategoryTheory Abelian TauCeti.Abelian TauCeti.CommAlgCat

universe t u

namespace CategoryTheory.Functor

variable {k : Type u} [CommRing k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- The *Hodge cohomology* `H^q_Hdg(N)` of a functor `N` from commutative `k`-algebras to abelian
groups: the `Ext` group `Ext^q((A, A^ι) ↦ N(A ⊕ A^ι), (A, A^ι) ↦ ⋀_A A^ι)` in the category of
functors from Hodge pairs over `k` to abelian groups, with the `k`-module structure induced by the
action of `k` on the exterior algebras. -/
abbrev HodgeCohomology (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ) : Type t :=
  ExtWithAction (HodgePair.exteriorAction (k := k)) (HodgePair.sqZeroExt ⋙ N) q

namespace HodgeCohomology

variable {N N' N'' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} {q : ℕ}

/-! ### Pull-backs -/

/-- The *pull-back* `H^q_Hdg(N) →ₗ[k] H^q_Hdg(N')` along a natural transformation `α : N' ⟶ N`:
precomposition with `α` evaluated on the square-zero extensions. -/
noncomputable def pullback (α : N' ⟶ N) (q : ℕ) :
    N.HodgeCohomology.{t} q →ₗ[k] N'.HodgeCohomology.{t} q :=
  ExtWithAction.precompLinearMap _ (Ext.mk₀ (whiskerLeft HodgePair.sqZeroExt α)) (zero_add q)

/-- The pull-back is precomposition with `α` on the square-zero extensions. -/
@[simp]
lemma toExt_pullback (α : N' ⟶ N) (x : N.HodgeCohomology.{t} q) :
    ExtWithAction.toExt _ (pullback α q x) =
      (Ext.mk₀ (whiskerLeft HodgePair.sqZeroExt α)).comp (ExtWithAction.toExt _ x) (zero_add q) :=
  ExtWithAction.toExt_precompLinearMap _ _ _ x

/-- The pull-back along the identity is the identity. -/
@[simp]
lemma pullback_id (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ) :
    pullback.{t} (𝟙 N) q = LinearMap.id := by
  rw [pullback, whiskerLeft_id', ExtWithAction.precompLinearMap_mk₀_id]

/-- Pull-backs are contravariantly functorial. -/
lemma pullback_comp (α : N'' ⟶ N') (β : N' ⟶ N) (q : ℕ) :
    pullback.{t} (α ≫ β) q = (pullback α q).comp (pullback β q) := by
  rw [pullback, whiskerLeft_comp, ExtWithAction.precompLinearMap_mk₀_comp, pullback, pullback]

/-! ### Scaling -/

/-- The *scaling* `s_c : H^q_Hdg(N) →ₗ[k] H^q_Hdg(N)` by `c : k`, induced by the natural
endomorphism `(a, m) ↦ (a, c • m)` of the square-zero extensions, that is, by the scaling
`TauCeti.CommAlgCat.HodgePair.scaleEnd c` of Hodge pairs. -/
noncomputable def scale (c : k) (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ) :
    N.HodgeCohomology.{t} q →ₗ[k] N.HodgeCohomology.{t} q :=
  ExtWithAction.precompLinearMap _
    (Ext.mk₀ (whiskerRight (HodgePair.scaleEnd c) (HodgePair.sqZeroExt ⋙ N))) (zero_add q)

/-- The scaling is precomposition with the scaling of the square-zero extensions. -/
@[simp]
lemma toExt_scale (c : k) (x : N.HodgeCohomology.{t} q) :
    ExtWithAction.toExt _ (scale c N q x) =
      (Ext.mk₀ (whiskerRight (HodgePair.scaleEnd c) (HodgePair.sqZeroExt ⋙ N))).comp
        (ExtWithAction.toExt _ x) (zero_add q) :=
  ExtWithAction.toExt_precompLinearMap _ _ _ x

/-- Scaling by `1` is the identity. -/
@[simp]
lemma scale_one (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ) :
    scale.{t} 1 N q = LinearMap.id := by
  rw [scale, HodgePair.scaleEnd_one, whiskerRight_id', ExtWithAction.precompLinearMap_mk₀_id]

/-- The scalings form an action of the multiplicative monoid of `k`. -/
lemma scale_mul (c d : k) (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ) :
    scale.{t} (c * d) N q = (scale d N q).comp (scale c N q) := by
  rw [scale, HodgePair.scaleEnd_mul, whiskerRight_comp,
    ExtWithAction.precompLinearMap_mk₀_comp, scale, scale]

/-- Pull-backs commute with the scalings. -/
lemma pullback_comp_scale (α : N' ⟶ N) (c : k) (q : ℕ) :
    (pullback.{t} α q).comp (scale c N q) = (scale c N' q).comp (pullback α q) := by
  rw [pullback, scale, scale, ← ExtWithAction.precompLinearMap_mk₀_comp,
    ← ExtWithAction.precompLinearMap_mk₀_comp]
  -- The two composites agree by naturality of `α` at the scalings of the square-zero extensions.
  congr 2
  ext X : 2
  exact (α.naturality _).symm

/-- Pull-backs commute with the scalings, evaluated on a class. -/
lemma pullback_scale (α : N' ⟶ N) (c : k) (x : N.HodgeCohomology.{t} q) :
    pullback α q (scale c N q x) = scale c N' q (pullback α q x) :=
  LinearMap.congr_fun (pullback_comp_scale α c q) x

end HodgeCohomology

end CategoryTheory.Functor
