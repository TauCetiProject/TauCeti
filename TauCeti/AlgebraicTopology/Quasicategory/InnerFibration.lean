/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Base change and lifting for inner fibrations, and isomorphisms of quasicategories

The pullback of an inner fibration along any map of simplicial sets is an inner fibration.
`SSet.InnerFibration.of_isPullback` supplies this structure from a pullback square.
Inner fibrations also lift composites of edges over a given `2`-simplex
(`SSet.InnerFibration.exists_compStruct`).
An isomorphism is an inner fibration, so quasicategories are stable under isomorphism
(`SSet.quasicategory_of_iso`).
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

/-- Inner fibrations are stable under base change. -/
lemma InnerFibration.of_isPullback {X S X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {b : S' ⟶ S} (sq : IsPullback t p' p b) [InnerFibration p] :
    InnerFibration p' :=
  ⟨innerFibrations.of_isPullback sq (mem_innerFibrations p)⟩

/-- **Composites over a given triangle.** Along an inner fibration `p : X ⟶ S`, two consecutive
edges `e` and `f` of `X` whose images are the two short edges of a `2`-simplex `τ` of `S` have a
composite exhibited by a `2`-simplex over `τ`. -/
lemma InnerFibration.exists_compStruct {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (τ : S _⦋2⦌) {x y z : X _⦋0⦌} (e : Edge x y) (f : Edge y z)
    (h₂ : S.δ 2 τ = p.app _ e.edge) (h₀ : S.δ 0 τ = p.app _ f.edge) :
    ∃ (g : Edge x z) (c : Edge.CompStruct e f g), p.app _ c.simplex = τ := by
  obtain ⟨σ₀, hσ₂, hσ₀⟩ := horn₂₁.isPushout.exists_desc (yonedaEquiv.symm e.edge)
    (yonedaEquiv.symm f.edge) (by simp)
  have sq : CommSq σ₀ Λ[2, 1].ι p (yonedaEquiv.symm τ) := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [reassoc_of% hσ₂, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h₂,
        yonedaEquiv_symm_comp]
    · rw [reassoc_of% hσ₀, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h₀,
        yonedaEquiv_symm_comp]⟩
  have := mem_innerFibrations p _
    (horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide))
  obtain ⟨s, hs⟩ := yonedaEquiv.symm.surjective sq.lift
  have hs₂ : X.δ 2 s = e.edge := yonedaEquiv.symm.injective (by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hs, ← horn.ι_ι 1 2 (by decide), Category.assoc,
      sq.fac_left, hσ₂])
  have hs₀ : X.δ 0 s = f.edge := yonedaEquiv.symm.injective (by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hs, ← horn.ι_ι 1 0 (by decide), Category.assoc,
      sq.fac_left, hσ₀])
  obtain ⟨x', y', z', e', f', g, c, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  rw [c.d₂] at hs₂
  rw [c.d₀] at hs₀
  obtain rfl : x' = x := by rw [← e.src_eq, ← e'.src_eq, hs₂]
  obtain rfl : y' = y := by rw [← e.tgt_eq, ← e'.tgt_eq, hs₂]
  obtain rfl : z' = z := by rw [← f.tgt_eq, ← f'.tgt_eq, hs₀]
  obtain rfl : e' = e := Edge.ext hs₂
  obtain rfl : f' = f := Edge.ext hs₀
  exact ⟨g, c, yonedaEquiv.symm.injective (by rw [← yonedaEquiv_symm_comp, hs, sq.fac_right])⟩

/-- A simplicial set isomorphic to a quasicategory is a quasicategory. -/
lemma quasicategory_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [Quasicategory Y] : Quasicategory X :=
  have : InnerFibration e.hom := ⟨innerFibrations.of_isIso e.hom⟩
  quasicategory_of_innerFibration e.hom

end SSet
