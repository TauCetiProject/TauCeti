/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker.ModTwo
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology.Basic

/-!
# Mod-two classes of the real projective plane on integral classes

The evaluation `⟨w, ρ -⟩ : H₂(X; ℤ) →+ ℤ/2` of a mod-two class `w ∈ H²(X; 𝔽₂)` on integral classes
(`TopCat.modTwoKronecker`) determines `w` when multiplication by two is injective on `H₁(X; ℤ)`
(`TopCat.modTwoKronecker_injective`). On the real projective plane `RP²` this fails: `H₂(RP²; ℤ)`
vanishes, so every evaluation is zero, while `H²(RP²; 𝔽₂)` has rank one. So the evaluation does not
determine the class, and the hypothesis of `TopCat.modTwoKronecker_injective` cannot be dropped;
here `H₁(RP²; ℤ) ≅ ℤ/2` has two-torsion.

In particular, on `RP²` the torus sign `(-1) ^ ⟨w, Γ_*[T²]⟩` of every mod-two class `w`, including
the nonzero second Stiefel–Whitney class of `RP²`, is trivial.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace TauCeti.RealProjectiveSpace

/-- **Mod-two classes of `RP²` vanish on integral classes**: `H₂(RP²; ℤ) = 0`, so the evaluation
`⟨w, ρ -⟩` of every `w ∈ H²(RP²; 𝔽₂)` on integral classes is zero. -/
theorem modTwoKronecker_two_eq_zero
    (w : (TopCat.of (RealProjectiveSpace 2)).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 2) :
    (TopCat.of (RealProjectiveSpace 2)).modTwoKronecker 2 w = 0 := by
  ext x
  rw [(ModuleCat.isZero_iff_subsingleton.1
    (isZero_singularHomology_int_of_even (N := 2) even_two two_ne_zero)).elim x 0, map_zero,
    AddMonoidHom.zero_apply]

/-- **The evaluation on integral classes does not determine mod-two classes of `RP²`**:
`H²(RP²; 𝔽₂)` is nonzero while every evaluation vanishes. -/
theorem not_injective_modTwoKronecker_two :
    ¬ Function.Injective ((TopCat.of (RealProjectiveSpace 2)).modTwoKronecker 2) := by
  intro h
  -- `H²(RP²; 𝔽₂)` has rank one; the unit coefficient module over `𝔽₂` is `𝔽₂` itself
  have hrank : 0 < Module.finrank (ZMod 2) ((TopCat.of (RealProjectiveSpace 2)).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 2) := by
    have := finrank_singularCohomology_of_two_eq_zero (k := ZMod 2) (N := 2) (by decide) 2
    simp only [le_refl, ↓reduceIte] at this
    exact this.symm ▸ one_pos
  have := Module.nontrivial_of_finrank_pos hrank
  obtain ⟨w, hw⟩ := exists_ne (0 : (TopCat.of (RealProjectiveSpace 2)).singularCohomology
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 2)
  exact hw (h ((modTwoKronecker_two_eq_zero w).trans (map_zero _).symm))

end TauCeti.RealProjectiveSpace
