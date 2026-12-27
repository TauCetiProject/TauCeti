/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Cover.Open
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
* `TauCeti.AlgebraicGeometry.existsUnique_pullback_fst_comp_eq_of_forall_exists_opens`: local
  extensions glue, to a unique extension.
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
extends to a neighbourhood of every point of `X`, it extends uniquely to `X`. An extension over an
open `V` is a morphism which agrees with `v` on every scheme mapping compatibly to `V` and to the
generic fibre. -/
theorem existsUnique_pullback_fst_comp_eq_of_forall_exists_opens [IsIntegral S]
    (sX : X ⟶ S) [Flat sX] {Y : Scheme.{u}} (sY : Y ⟶ S) [IsSeparated sY]
    (v : pullback sX (S.fromSpecStalk (genericPoint S)) ⟶ Y)
    (h : ∀ x : X, ∃ (V : X.Opens) (g : V.toScheme ⟶ Y), x ∈ V ∧ g ≫ sY = V.ι ≫ sX ∧
      ∀ {T : Scheme.{u}} (b : T ⟶ V) (c : T ⟶ pullback sX (S.fromSpecStalk (genericPoint S))),
        c ≫ pullback.fst _ _ = b ≫ V.ι → b ≫ g = c ≫ v) :
    ∃! g : X ⟶ Y, g ≫ sY = sX ∧ pullback.fst _ _ ≫ g = v := by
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
  have hV : TopologicalSpace.IsOpenCover V :=
    .mk <| top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover V hV
  let G : X ⟶ Y := 𝒰.glueMorphisms g hcompat
  have hG (x : 𝒰.I₀) : 𝒰.f x ≫ G = g x := 𝒰.ι_glueMorphisms g hcompat x
  have h𝒰 (x : 𝒰.I₀) : 𝒰.f x = (V x).ι := Scheme.openCoverOfIsOpenCover_f X V hV x
  refine existsUnique_of_exists_of_unique ⟨G, 𝒰.hom_ext _ _ fun x ↦ ?_,
    Scheme.Cover.hom_ext (𝒰.pullback₁ (pullback.fst sX j)) _ _ fun x ↦ ?_⟩
    fun _ _ hg₁ hg₂ ↦ ext_of_pullback_fst_comp_eq sX sY hg₁.1 hg₂.1 (hg₁.2.trans hg₂.2.symm)
  · rw [reassoc_of% hG x, h𝒰 x]
    exact hg x
  · have H := (𝒰.isPullback_pullbackHom (pullback.fst sX j) x).w
    rw [reassoc_of% H, hG x]
    rw [h𝒰 x] at H
    exact hgv x _ _ H

end TauCeti.AlgebraicGeometry
