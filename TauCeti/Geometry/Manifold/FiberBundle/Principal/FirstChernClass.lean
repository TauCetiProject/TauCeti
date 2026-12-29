/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character

/-!
# First Chern classes along equivariant maps of charted total spaces

Let `P → B` and `Q → B'` be principal `G`-bundles, and `χ : G → U(1)` a continuous character. An
equivariant map of total spaces covering `f : B → B'` identifies the first Chern class
`c₁(P ×_χ ℂ)` with `f^* c₁(Q ×_χ ℂ)`
(`TauCeti.PrincipalBundle.characterFirstChernClass_eq_singularCohomologyMap_of_equivariant`). Smooth
equivariant maps of principal bundles are maps of the charted total spaces
`TauCeti.ManifoldTotalSpace`, so this file restates the comparison for these.

## Main results

* `TauCeti.ManifoldTotalSpace.characterFirstChernClass_eq_singularCohomologyMap_of_equivariant`: a
  continuous equivariant map of charted total spaces covering `f` gives
  `c₁(P ×_χ ℂ) = f^* c₁(Q ×_χ ℂ)`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4 (morphisms of principal bundles) and Chapter 17 (naturality of Chern classes).
-/

public section

open Bundle MulOpposite

namespace TauCeti.ManifoldTotalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {B' : Type} [TopologicalSpace B']
  (Q : B' → Type) [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- **The line of a character along an equivariant map of charted total spaces.** A continuous
equivariant map `Φ` between the charted total spaces of principal `G`-bundles `P → B` and `Q → B'`,
covering `f : B → B'`, gives `c₁(P ×_χ ℂ) = f^* c₁(Q ×_χ ℂ)` for every character `χ` of `G`. -/
theorem characterFirstChernClass_eq_singularCohomologyMap_of_equivariant (χ : G →ₜ* Circle)
    (f : C(B, B')) {Φ : ManifoldTotalSpace G P → ManifoldTotalSpace G Q} (hΦ : Continuous Φ)
    (hΦG : ∀ (g : G) x, Φ (op g • x) = op g • Φ x) (hΦf : ∀ x, proj G Q (Φ x) = f (proj G P x)) :
    PrincipalBundle.characterFirstChernClass P χ =
      TopCat.singularCohomologyMap (TopCat.ofHom f) 2
        (PrincipalBundle.characterFirstChernClass Q χ) :=
  PrincipalBundle.characterFirstChernClass_eq_singularCohomologyMap_of_equivariant P Q χ f
    (Φ := (homeomorph G Q).symm ∘ Φ ∘ homeomorph G P)
    ((Homeomorph.continuous _).comp (hΦ.comp (Homeomorph.continuous _)))
    (fun g x ↦ by
      simp only [Function.comp_apply]
      rw [← smul_homeomorph_eq, hΦG, homeomorph_symm_smul_eq])
    fun x ↦ (hΦf _).trans (congrArg f (proj_homeomorph _ x.proj x.snd))

end TauCeti.ManifoldTotalSpace
