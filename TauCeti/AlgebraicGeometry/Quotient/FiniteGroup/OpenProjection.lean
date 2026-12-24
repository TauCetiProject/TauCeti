/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Affine

/-!
# Openness of the affine finite-group quotient

The saturation of an open subset of the spectrum under the quotient map is the union of
its translates by the group.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AffineInvariantQuotient

/-- A finite-group quotient of an affine scheme is an open map of topological spaces. -/
theorem isOpenMap_projection (A G : Type*) [CommRing A] [Group G] [Finite G]
    [MulSemiringAction G A] : IsOpenMap (projection A G) := by
  intro U hU
  rw [← (isQuotientMap_projection A G).isOpen_preimage]
  have sat : (projection A G) ⁻¹' ((projection A G) '' U) =
      ⋃ g : G, (specComap A G g) ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨g, hg⟩ := (projection_eq_iff_exists_smul A G x p).mp he
      refine ⟨g, ?_⟩
      have eq : (specComap A G g) p = x :=
        (specComap_base_apply A G g p).trans
          ((congrArg (fun y : PrimeSpectrum A ↦ g⁻¹ • y) hg).trans
            (inv_smul_smul (α := PrimeSpectrum A) g x))
      exact eq.symm ▸ hx
    · rintro ⟨g, hg⟩
      exact ⟨_, hg, congr(($(specComap_projection A G g)) p)⟩
  rw [sat]
  exact isOpen_iUnion fun g ↦ hU.preimage (specComap A G g).continuous

end TauCeti.AffineInvariantQuotient
