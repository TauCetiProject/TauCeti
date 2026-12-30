/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Quotients by a composite of monomorphisms

For composable morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` in an abelian category with `g` a
monomorphism, the sequence of cokernels

`0 ⟶ coker f ⟶ coker (f ≫ g) ⟶ coker g ⟶ 0`

is short exact.  For submodules `X ⊆ Y ⊆ Z` this is the third isomorphism theorem, and for
singular chain complexes it is what produces the long exact homology sequence of a triple of
topological spaces.

For the chosen cokernels this is `TauCeti.cokernelCompSequence_shortExact`. This file proves the
version `TauCeti.shortExact_of_isColimit_cokernelCofork` for arbitrary colimit cokernel coforks,
which is what a consumer whose quotients are produced by some other colimit construction needs.
For quotients given by short exact sequences,
`CategoryTheory.ShortComplex.ShortExact.exists_shortExact_quotients` also constructs the maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

variable {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} {c₁ : CokernelCofork f} {c₂ : CokernelCofork k}
  {c₃ : CokernelCofork g} {u : c₁.pt ⟶ c₂.pt} {v : c₂.pt ⟶ c₃.pt}

/-- The version of `TauCeti.cokernelCompSequence_shortExact` for arbitrary colimit cokernel
coforks: if `c₁`, `c₂` and `c₃` exhibit cokernels of `f`, of `f ≫ g` and of `g`, and `u` and `v`
are the maps induced between their points, then `c₁.pt ⟶ c₂.pt ⟶ c₃.pt` is short exact. The
monomorphism hypothesis on `g` is explicit because the three cokernels typically present `g` in
forms that agree only up to unfolding. -/
theorem shortExact_of_isColimit_cokernelCofork (hk : f ≫ g = k) (hg : Mono g)
    (h₁ : IsColimit c₁) (h₂ : IsColimit c₂) (h₃ : IsColimit c₃)
    (hu : Cofork.π c₁ ≫ u = g ≫ Cofork.π c₂) (hv : Cofork.π c₂ ≫ v = Cofork.π c₃) :
    (ShortComplex.mk u v (comp_eq_zero_of_epi (Cofork.IsColimit.epi h₁)
      (CokernelCofork.condition c₃) hu hv)).ShortExact := by
  subst hk
  have := hg
  have h₁' : cokernel.π f ≫ (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) h₁).hom
      = Cofork.π c₁ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) _ WalkingParallelPair.one
  have h₂' : cokernel.π (f ≫ g) ≫
      (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (f ≫ g)) h₂).hom = Cofork.π c₂ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) _ WalkingParallelPair.one
  have h₃' : cokernel.π g ≫ (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel g) h₃).hom
      = Cofork.π c₃ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) _ WalkingParallelPair.one
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) h₁)
    (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (f ≫ g)) h₂)
    (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel g) h₃) ?_ ?_)
    (cokernelCompSequence_shortExact f g)
  · rw [← cancel_epi (cokernel.π f), ← Category.assoc, h₁', hu]
    simp [← h₂']
  · rw [← cancel_epi (cokernel.π (f ≫ g)), ← Category.assoc, h₂', hv]
    simp [← h₃']

end TauCeti

namespace CategoryTheory.ShortComplex.ShortExact

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] {A B C P Q G : 𝒜} {a₁ : A ⟶ B} {b₁ : B ⟶ P}
  {h₁ : a₁ ≫ b₁ = 0} {a₂ : B ⟶ C} {b₂ : C ⟶ Q} {h₂ : a₂ ≫ b₂ = 0} {a₃ : A ⟶ C} {b₃ : C ⟶ G}
  {h₃ : a₃ ≫ b₃ = 0}

/-- For a filtration `A ⊆ B ⊆ C` in an abelian category with quotients `P = B / A`, `Q = C / B` and
`G = C / A`, there is a short exact sequence `0 ⟶ P ⟶ G ⟶ Q ⟶ 0` compatible with the projections. -/
theorem exists_shortExact_quotients (hP : (ShortComplex.mk a₁ b₁ h₁).ShortExact)
    (hQ : (ShortComplex.mk a₂ b₂ h₂).ShortExact) (hG : (ShortComplex.mk a₃ b₃ h₃).ShortExact)
    (h : a₁ ≫ a₂ = a₃) :
    ∃ (π₁ : P ⟶ G) (π₂ : G ⟶ Q) (hπ : π₁ ≫ π₂ = 0), (ShortComplex.mk π₁ π₂ hπ).ShortExact ∧
      a₂ ≫ b₃ = b₁ ≫ π₁ ∧ b₃ ≫ π₂ = b₂ := by
  have := hP.epi_g
  have := hG.epi_g
  obtain ⟨π₁, hπ₁⟩ := hP.exact.desc' (a₂ ≫ b₃) (by simp [reassoc_of% h, h₃])
  obtain ⟨π₂, hπ₂⟩ := hG.exact.desc' b₂ (by simp [← h, h₂])
  exact ⟨π₁, π₂, _, TauCeti.shortExact_of_isColimit_cokernelCofork h hQ.mono_f hP.gIsCokernel
    hG.gIsCokernel hQ.gIsCokernel hπ₁ hπ₂, hπ₁.symm, hπ₂⟩

end CategoryTheory.ShortComplex.ShortExact
