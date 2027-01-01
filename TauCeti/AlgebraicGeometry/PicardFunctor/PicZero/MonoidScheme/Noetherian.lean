/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.PicardFunctor.Limit
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.ResidueFiber
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component

/-!
# Sections of `Pic⁰` come from locally Noetherian test schemes

Let `G` be a proper flat group scheme with geometrically integral fibres over a locally Noetherian
scheme `S`. This file shows that a section of the functor `Pic⁰` of `G` over an arbitrary `S`-scheme
`T` is, near each point of `T`, the pullback of a section over a *locally Noetherian* `S`-scheme
(`TauCeti.GroupScheme.exists_isLocallyNoetherian_rigidifiedPicardZeroFunctor_map_eq`). Statements
on `Pic⁰` that are local on the test scheme and stable under base change can therefore be checked
over locally Noetherian test schemes.

For the relative Picard functor this is
`TauCeti.AlgebraicGeometry.exists_isNoetherianRing_relativePicardPresheaf_map_eq`. The class over
the Noetherian scheme obtained from it need not lie in `Pic⁰`. It does over the connected component
of the image of the given point of `T`: membership in `Pic⁰` is a condition on the fibres, and on a
connected test scheme it is enough to check it at one point
(`TauCeti.GroupScheme.pullback_mem_rigidifiedPicardZeroSubgroup_iff`).

## Main results

* `TauCeti.GroupScheme.exists_isLocallyNoetherian_rigidifiedPicardZeroFunctor_map_eq`: sections of
  `Pic⁰` come, locally on the test scheme, from locally Noetherian test schemes.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, Chapter 6, §1
-/

public section

open CategoryTheory Limits MonObj Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G] [IsLocallyNoetherian S] [IsProper G.hom]
  [Flat G.hom] [GeometricallyIntegral G.hom]

/-- Let `G` be proper and flat with geometrically integral fibres over a locally Noetherian `S`, and
let `ξ` be a section of `Pic⁰` over an arbitrary `S`-scheme `T`. Each point of `T` has an open
neighbourhood `V` such that `ξ|_V` is the pullback of a section `ζ` of `Pic⁰` along a morphism
`q : V ⟶ W` to a locally Noetherian `S`-scheme `W`. -/
theorem exists_isLocallyNoetherian_rigidifiedPicardZeroFunctor_map_eq {T : Over S}
    (ξ : (rigidifiedPicardZeroFunctor G).obj (op T)) (t : T.left) :
    ∃ (V : T.left.Opens) (W : Over S) (q : Over.mk (V.ι ≫ T.hom) ⟶ W)
      (ζ : (rigidifiedPicardZeroFunctor G).obj (op W)),
      t ∈ V ∧ IsLocallyNoetherian W.left ∧ (rigidifiedPicardZeroFunctor G).map q.op ζ =
        (rigidifiedPicardZeroFunctor G).map
          (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op ξ := by
  let P := rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
  let e : P ≅ relativePicardPresheaf G.hom :=
    rigidifiedPicardFunctorIso G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
  obtain ⟨V₀, hV₀, R, _, _, r, c, y, ht, hy⟩ :=
    exists_isNoetherianRing_relativePicardPresheaf_map_eq G.hom
      (e.hom.app (op T) ((rigidifiedPicardZeroFunctorι G).app (op T) ξ)) t
  have hy' : P.map c.op (e.inv.app _ y) = P.map (Over.homMk hV₀.fromSpec :
      Over.mk (hV₀.fromSpec ≫ T.hom) ⟶ T).op ((rigidifiedPicardZeroFunctorι G).app (op T) ξ) := by
    have h := congrArg (e.inv.app _) hy
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h
    simpa using h
  obtain ⟨t₀, ht₀⟩ : t ∈ Set.range hV₀.fromSpec := by rwa [hV₀.range_fromSpec]
  obtain ⟨V, W₁, k, l, htV, _, hk, hl⟩ :=
    Scheme.Hom.exists_opens_lift_connectedSpace (X := Spec (.of R)) hV₀.fromSpec c.left t₀
  rw [ht₀] at htV
  let W : Over S := Over.mk (W₁.ι ≫ r)
  let i : W ⟶ Over.mk r := Over.homMk W₁.ι
  let k' : Over.mk (V.ι ≫ T.hom) ⟶ Over.mk (hV₀.fromSpec ≫ T.hom) :=
    Over.homMk k (by simp [reassoc_of% hk])
  let q : Over.mk (V.ι ≫ T.hom) ⟶ W := Over.homMk l <| by
    have := Over.w c
    dsimp at this
    simp [W, reassoc_of% hl, this, reassoc_of% hk]
  have hq : q ≫ i = k' ≫ c := by
    ext1
    simpa [q, i, k'] using hl
  have hk' : k' ≫ (Over.homMk hV₀.fromSpec : _ ⟶ T) = Over.homMk V.ι := by
    ext1
    simpa [k'] using hk
  have hW : P.map q.op (P.map i.op (e.inv.app _ y)) = P.map (Over.homMk V.ι :
      Over.mk (V.ι ≫ T.hom) ⟶ T).op ((rigidifiedPicardZeroFunctorι G).app (op T) ξ) := by
    simp only [← Functor.map_comp_apply, ← op_comp, hq, ← hk']
    simp only [op_comp, Functor.map_comp_apply, hy']
  have : ConnectedSpace W.left := ‹ConnectedSpace W₁.toScheme›
  have : Nonempty (Over.mk (V.ι ≫ T.hom)).left := ⟨(⟨t, htV⟩ : V)⟩
  -- Name the class on `W` with its explicit type, which `P.obj (op W)` unfolds to.
  let z : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) W) :=
    P.map i.op (e.inv.app _ y)
  have hmem : z ∈ rigidifiedPicardZeroSubgroup G W := by
    refine (pullback_mem_rigidifiedPicardZeroSubgroup_iff q).1 ?_
    have h := rigidifiedPicardZeroFunctorι_app_mem G ((rigidifiedPicardZeroFunctor G).map
      (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op ξ)
    rw [NatTrans.naturality_apply, ← hW] at h
    rwa [← rigidifiedPicardFunctor_map_apply _ _ _ q.op]
  refine ⟨V, W, q, rigidifiedPicardZeroFunctor.mk G z hmem, htV,
    inferInstanceAs (IsLocallyNoetherian W₁.toScheme), ?_⟩
  apply rigidifiedPicardZeroFunctorι_app_injective G
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ← hW]
  exact congrArg (P.map q.op) (rigidifiedPicardZeroFunctorι_app_mk G z hmem)

end TauCeti.GroupScheme
