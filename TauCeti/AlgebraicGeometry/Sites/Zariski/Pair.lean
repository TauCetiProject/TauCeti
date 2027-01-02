/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.AlgebraicGeometry.Over.Opens
import TauCeti.AlgebraicGeometry.Sites.MorphismProperty
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Pair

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

/-- Two open immersions whose images cover a scheme generate a Zariski covering sieve. -/
theorem ofTwoArrows_mem_zariskiTopology_of_isOpenImmersion {U V X : Scheme.{u}} (f : U ⟶ X)
    (g : V ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g] (h : f.opensRange ⊔ g.opensRange = ⊤) :
    Sieve.ofTwoArrows f g ∈ zariskiTopology X :=
  ofTwoArrows_mem_grothendieckTopology f g ‹_› ‹_› (by
    simpa using congrArg (fun W : X.Opens ↦ (W : Set X)) h)

/-- The inclusions of two opens that cover a scheme generate a Zariski covering sieve. -/
theorem ofTwoArrows_mem_zariskiTopology {X : Scheme.{u}} {U V : X.Opens} (h : U ⊔ V = ⊤) :
    Sieve.ofTwoArrows U.ι V.ι ∈ zariskiTopology X :=
  ofTwoArrows_mem_zariskiTopology_of_isOpenImmersion U.ι V.ι (by simpa using h)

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
  have : Mono g₁ := Over.mono_of_mono_left g₁
  have : Mono g₂ := Over.mono_of_mono_left g₂
  refine hP.existsUnique_map_eq_of_ofTwoArrows_mem ((J.ofTwoArrows_mem_over_iff g₁ g₂).2
    (hJ _ (ofTwoArrows_mem_zariskiTopology_of_isOpenImmersion g₁.left g₂.left hT)))
    (fun Y k₁ k₂ hk ↦ ?_) s₁ s₂ h
  rw [(cancel_mono g₂).1 hk, Sieve.equalizer_self, top_sup_eq]
  exact GrothendieckTopology.top_mem _ _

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
