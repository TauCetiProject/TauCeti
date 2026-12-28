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
(`AlgebraicGeometry.Scheme.existsUnique_map_eq_of_sup_eq_top`). Both statements are special cases of
those for two open immersions whose images cover the scheme.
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

/-- Two open immersions whose images cover a scheme generate a Zariski covering sieve. -/
theorem ofTwoArrows_mem_zariskiTopology_of_isOpenImmersion {U V X : Scheme.{u}} (f : U ⟶ X)
    (g : V ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g] (h : f.opensRange ⊔ g.opensRange = ⊤) :
    Sieve.ofTwoArrows f g ∈ zariskiTopology X := by
  refine GrothendieckTopology.superset_covering _ (Sieve.ofArrows_le_iff.mpr ?_)
    (ofTwoArrows_mem_zariskiTopology h)
  rintro (_ | _)
  · exact (Sieve.mem_ofArrows_iff _ _ _).mpr
      ⟨.left, f.isoOpensRange.inv, (f.isoOpensRange_inv_comp).symm⟩
  · exact (Sieve.mem_ofArrows_iff _ _ _).mpr
      ⟨.right, g.isoOpensRange.inv, (g.isoOpensRange_inv_comp).symm⟩

/-- **Gluing along two open immersions.** Let `J` be a topology on schemes finer than the Zariski
topology, `P` a sheaf on the big site `J.over S` and `g₁ : T₁ ⟶ T`, `g₂ : T₂ ⟶ T` open immersions of
`S`-schemes whose images cover `T`. Sections of `P` over `T₁` and over `T₂` that agree on every
`S`-scheme mapping compatibly to both are the restrictions of a unique section over `T`. -/
theorem existsUnique_map_eq_of_opensRange_sup_eq_top {J : GrothendieckTopology Scheme.{u}}
    (hJ : zariskiTopology ≤ J) {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (J.over S) P) {T T₁ T₂ : Over S} (g₁ : T₁ ⟶ T) (g₂ : T₂ ⟶ T)
    [IsOpenImmersion g₁.left] [IsOpenImmersion g₂.left]
    (hT : g₁.left.opensRange ⊔ g₂.left.opensRange = ⊤) (s₁ : P.obj (op T₁)) (s₂ : P.obj (op T₂))
    (h : ∀ ⦃Y : Over S⦄ (k₁ : Y ⟶ T₁) (k₂ : Y ⟶ T₂),
      k₁ ≫ g₁ = k₂ ≫ g₂ → P.map k₁.op s₁ = P.map k₂.op s₂) :
    ∃! t : P.obj (op T), P.map g₁.op t = s₁ ∧ P.map g₂.op t = s₂ := by
  let g : ∀ k, pairFunction T₁ T₂ k ⟶ T := fun k ↦ WalkingPair.casesOn k g₁ g₂
  have hg : Sieve.ofArrows (fun k ↦ (pairFunction T₁ T₂ k).left) (fun k ↦ (g k).left) ∈
      J T.left := by
    refine GrothendieckTopology.superset_covering _ (Sieve.ofArrows_le_iff.mpr fun k ↦ ?_)
      (hJ _ (ofTwoArrows_mem_zariskiTopology_of_isOpenImmersion g₁.left g₂.left hT))
    cases k
    · exact Sieve.ofArrows_mk _ _ WalkingPair.left
    · exact Sieve.ofArrows_mk _ _ WalkingPair.right
  have hsheaf := (Presieve.isSheafFor_arrows_iff _ _).1
    (hP.isSheafFor_ofArrows_over g hg)
  obtain ⟨t, ht, huniq⟩ := hsheaf (fun k ↦ WalkingPair.casesOn k s₁ s₂) (by
    have : Mono g₁ := Over.mono_of_mono_left g₁
    have : Mono g₂ := Over.mono_of_mono_left g₂
    rintro (_ | _) (_ | _) Y k₁ k₂ hk
    · exact congrArg (fun k ↦ P.map (Quiver.Hom.op k) s₁) ((cancel_mono g₁).1 hk)
    · exact h k₁ k₂ hk
    · exact (h k₂ k₁ hk.symm).symm
    · exact congrArg (fun k ↦ P.map (Quiver.Hom.op k) s₂) ((cancel_mono g₂).1 hk))
  exact ⟨t, ⟨ht .left, ht .right⟩, fun t' ht' ↦ huniq t' (by rintro (_ | _); exacts [ht'.1, ht'.2])⟩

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
    ∃! t : P.obj (op T), P.map (overOpensι T W₁).op t = s₁ ∧ P.map (overOpensι T W₂).op t = s₂ :=
  existsUnique_map_eq_of_opensRange_sup_eq_top hJ hP _ _ (by simpa using hW) s₁ s₂ h

end AlgebraicGeometry.Scheme
