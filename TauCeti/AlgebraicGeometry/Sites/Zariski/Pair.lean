/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.AlgebraicGeometry.Over.Opens
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Two-member Zariski covers

Two open subschemes whose union is the ambient scheme generate a covering sieve. Consequently,
for a topology `J` on schemes finer than the Zariski topology, sections of a sheaf on the big site
`J.over S` glue along a cover of an `S`-scheme by two opens
(`AlgebraicGeometry.Scheme.existsUnique_map_eq_of_sup_eq_top`).
-/

public section

open CategoryTheory Limits Opposite

universe w u

namespace AlgebraicGeometry.Scheme

/-- The inclusions of two opens that cover a scheme generate a Zariski covering sieve. -/
theorem ofTwoArrows_mem_zariskiTopology {X : Scheme.{u}} {U V : X.Opens} (h : U ⊔ V = ⊤) :
    Sieve.ofTwoArrows U.ι V.ι ∈ zariskiTopology X := by
  let opens := pairFunction U V
  have cover : TopologicalSpace.IsOpenCover opens := by
    unfold TopologicalSpace.IsOpenCover
    rw [← WalkingPair.equivBool.symm.surjective.iSup_comp opens]
    simpa only [iSup_bool_eq, Function.comp_apply, WalkingPair.equivBool_symm_apply_true,
      WalkingPair.equivBool_symm_apply_false, opens, pairFunction_left, pairFunction_right] using h
  let 𝒰 := X.openCoverOfIsOpenCover opens cover
  refine GrothendieckTopology.superset_covering _ (Sieve.ofArrows_le_iff.mpr ?_)
    𝒰.mem_grothendieckTopology
  intro j
  cases j
  · exact Sieve.ofArrows_mk _ _ WalkingPair.left
  · exact Sieve.ofArrows_mk _ _ WalkingPair.right

/-- **Gluing along two opens.** Let `J` be a topology on schemes finer than the Zariski topology,
`P` a sheaf on the big site `J.over S` and `W₁`, `W₂` opens covering an `S`-scheme `T`. Sections of
`P` over `W₁` and over `W₂` that agree on every `S`-scheme mapping compatibly to both are the
restrictions of a unique section over `T`. -/
theorem existsUnique_map_eq_of_sup_eq_top {J : GrothendieckTopology Scheme.{u}}
    (hJ : zariskiTopology ≤ J) {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (J.over S) P) {T : Over S} {W₁ W₂ : T.left.Opens} (hW : W₁ ⊔ W₂ = ⊤)
    (s₁ : P.obj (op (overOpens T W₁))) (s₂ : P.obj (op (overOpens T W₂)))
    (h : ∀ ⦃Y : Over S⦄ (g₁ : Y ⟶ overOpens T W₁) (g₂ : Y ⟶ overOpens T W₂),
      g₁ ≫ overOpensι T W₁ = g₂ ≫ overOpensι T W₂ → P.map g₁.op s₁ = P.map g₂.op s₂) :
    ∃! t : P.obj (op T), P.map (overOpensι T W₁).op t = s₁ ∧ P.map (overOpensι T W₂).op t = s₂ := by
  let g : ∀ k, pairFunction (overOpens T W₁) (overOpens T W₂) k ⟶ T :=
    fun k ↦ WalkingPair.casesOn k (overOpensι T W₁) (overOpensι T W₂)
  have hg : Sieve.ofArrows (fun k ↦ (pairFunction (overOpens T W₁) (overOpens T W₂) k).left)
      (fun k ↦ (g k).left) ∈ J T.left := by
    refine GrothendieckTopology.superset_covering _ (Sieve.ofArrows_le_iff.mpr fun k ↦ ?_)
      (hJ _ (ofTwoArrows_mem_zariskiTopology hW))
    cases k
    · exact Sieve.ofArrows_mk _ _ WalkingPair.left
    · exact Sieve.ofArrows_mk _ _ WalkingPair.right
  have hsheaf := (Presieve.isSheafFor_arrows_iff _ _).1
    (hP.isSheafFor_ofArrows_over g hg)
  obtain ⟨t, ht, huniq⟩ := hsheaf (fun k ↦ WalkingPair.casesOn k s₁ s₂) (by
    rintro (_ | _) (_ | _) Y g₁ g₂ hg
    · exact congrArg (fun g ↦ P.map (Quiver.Hom.op g) s₁) ((cancel_mono (overOpensι T W₁)).1 hg)
    · exact h g₁ g₂ hg
    · exact (h g₂ g₁ hg.symm).symm
    · exact congrArg (fun g ↦ P.map (Quiver.Hom.op g) s₂) ((cancel_mono (overOpensι T W₂)).1 hg))
  exact ⟨t, ⟨ht .left, ht .right⟩, fun t' ht' ↦ huniq t' (by rintro (_ | _); exacts [ht'.1, ht'.2])⟩

end AlgebraicGeometry.Scheme
