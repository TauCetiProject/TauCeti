/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Extending morphisms from the generic fibre

Let `S` be an integral scheme, `X` a flat `S`-scheme and `Y` a separated `S`-scheme. The generic
fibre of `X` is scheme-theoretically dense, so a morphism `X ⟶ Y` over `S` is determined by its
restriction to the generic fibre. Hence local extensions of a morphism from the generic fibre glue,
and the existence of an extension is a local question on `X`. Neither statement needs `X` to be
reduced.

For a base `Spec R`, uniqueness after scalar extension along any injective algebra map is
`TauCeti.ext_of_genericFiberι_eq`.

## Main results

* `TauCeti.AlgebraicGeometry.ext_of_pullback_fst_comp_eq`: uniqueness of extensions.
* `TauCeti.AlgebraicGeometry.exists_pullback_fst_comp_eq_of_forall_exists_opens`: local extensions
  glue.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A morphism from a flat scheme over an integral scheme `S` to a separated `S`-scheme is
determined by its restriction to the generic fibre. -/
theorem ext_of_pullback_fst_comp_eq [IsIntegral S] (sX : X ⟶ S) [Flat sX]
    {Y : Scheme.{u}} (sY : Y ⟶ S) [IsSeparated sY] {g h : X ⟶ Y}
    (hg : g ≫ sY = sX) (hh : h ≫ sY = sX)
    (hgh : pullback.fst sX (S.fromSpecStalk (genericPoint S)) ≫ g =
      pullback.fst sX (S.fromSpecStalk (genericPoint S)) ≫ h) : g = h := by
  -- the generic point is scheme-theoretically dense in `S`, and `sX` is flat
  have : IsSchemeTheoreticallyDominant (S.fromSpecStalk (genericPoint S)) := .of_isDominant _
  exact ext_of_isSchemeTheoreticallyDominant _ sY (hg.trans hh.symm) hgh

/-- **Extensions of a morphism from the generic fibre glue.** Let `X` be flat over an integral
scheme `S`, and `Y` separated over `S`. If an `S`-morphism `v` from the generic fibre of `X` to `Y`
extends to a neighbourhood of every point of `X`, it extends to `X`. An extension over an open `V`
is a morphism which agrees with `v` on every scheme mapping compatibly to `V` and to the generic
fibre. -/
theorem exists_pullback_fst_comp_eq_of_forall_exists_opens [IsIntegral S]
    (sX : X ⟶ S) [Flat sX] {Y : Scheme.{u}} (sY : Y ⟶ S) [IsSeparated sY]
    (v : pullback sX (S.fromSpecStalk (genericPoint S)) ⟶ Y)
    (h : ∀ x : X, ∃ (V : X.Opens) (g : V.toScheme ⟶ Y), x ∈ V ∧ g ≫ sY = V.ι ≫ sX ∧
      ∀ {T : Scheme.{u}} (b : T ⟶ V) (c : T ⟶ pullback sX (S.fromSpecStalk (genericPoint S))),
        c ≫ pullback.fst _ _ = b ≫ V.ι → b ≫ g = c ≫ v) :
    ∃ g : X ⟶ Y, g ≫ sY = sX ∧ pullback.fst _ _ ≫ g = v := by
  choose V g hxV hg hgv using h
  let j := S.fromSpecStalk (genericPoint S)
  have hcompat (a b : X) : pullback.fst (V a).ι (V b).ι ≫ g a = pullback.snd _ _ ≫ g b := by
    let q := pullback.fst (V a).ι (V b).ι ≫ (V a).ι
    let t : pullback (q ≫ sX) j ⟶ pullback sX j :=
      pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _) (by simp [pullback.condition])
    have ht : t ≫ pullback.fst sX j = pullback.fst _ _ ≫ q := pullback.lift_fst _ _ _
    refine ext_of_pullback_fst_comp_eq (q ≫ sX) sY ?_ ?_ ?_
    · rw [Category.assoc, hg, Category.assoc]
    · rw [Category.assoc, hg, ← pullback.condition_assoc, Category.assoc]
    · rw [← Category.assoc, ← Category.assoc, hgv a _ t (ht.trans (Category.assoc _ _ _).symm),
        hgv b _ t (ht.trans (congr(pullback.fst (q ≫ sX) j ≫ $(pullback.condition)).trans
          (Category.assoc _ _ _).symm))]
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover V <| top_le_iff.mp fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩
  let G : X ⟶ Y := 𝒰.glueMorphisms g hcompat
  have hG (x : X) : (V x).ι ≫ G = g x := 𝒰.ι_glueMorphisms g hcompat x
  refine ⟨G, 𝒰.hom_ext _ _ fun (x : X) ↦ ?_,
    Scheme.Cover.hom_ext (𝒰.pullback₁ (pullback.fst sX j)) _ _ fun (x : X) ↦ ?_⟩
  · -- The chart `𝒰.f x` is `(V x).ι` by definition.
    change (V x).ι ≫ G ≫ sY = (V x).ι ≫ sX
    rw [reassoc_of% hG, hg]
  · -- The charts of the pullback cover are the projections from `X_η ×_X V x` by definition.
    change pullback.fst (pullback.fst sX j) (V x).ι ≫ pullback.fst sX j ≫ G =
      pullback.fst (pullback.fst sX j) (V x).ι ≫ v
    rw [pullback.condition_assoc, hG]
    exact hgv x _ _ pullback.condition

end TauCeti.AlgebraicGeometry
