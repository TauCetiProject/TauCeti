/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Chain maps from a complex of projectives into a projective resolution

Mathlib lifts a morphism `Y ⟶ Z` to a chain map between projective resolutions of `Y` and `Z`
(`CategoryTheory.ProjectiveResolution.lift`). The construction only uses that the terms of the
source are projective and that the target is exact. This file records that more general form:
if `K` is any chain complex of projective objects and `f : K.X 0 ⟶ Z` vanishes on the image of
`K.d 1 0`, then `f` lifts to a chain map from `K` to any projective resolution `Q` of `Z`, whose
degree-zero term composed with the augmentation of `Q` is `f`
(`CategoryTheory.ProjectiveResolution.liftOfProjective_f_zero_comp_π`).

The source need not be exact. For instance, the Koszul complex of any sequence `x` in a ring `R`
consists of free modules, so it maps to every projective resolution of `R ⧸ J` as soon as
`(x) ⊆ J`, whether or not `x` is a regular sequence.

## Main definitions

* `CategoryTheory.ProjectiveResolution.liftOfProjective`: the chain map from a complex of
  projectives into a projective resolution lifting a morphism out of the degree-zero term.

## Main results

* `CategoryTheory.ProjectiveResolution.liftOfProjective_f_zero_comp_π`: the lift is compatible
  with the augmentation of the target.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.ProjectiveResolution

open Category Limits

variable {C : Type*} [Category* C] [Abelian C] {Z : C}
  (K : ChainComplex C ℕ) [∀ n, Projective (K.X n)] (Q : ProjectiveResolution Z)
  (f : K.X 0 ⟶ Z) (hf : K.d 1 0 ≫ f = 0)

/-- A morphism `f` out of the degree-zero term of a chain complex `K` of projective objects, which
vanishes on the image of `K.d 1 0`, lifts to a chain map from `K` to a projective resolution `Q` of
its target. Degree by degree, the lift is chosen by projectivity of the terms of `K` against the
exactness of `Q`, as in `CategoryTheory.ProjectiveResolution.lift`; `K` itself need not be
exact. -/
def liftOfProjective : K ⟶ Q.complex :=
  ChainComplex.mkHom _ _ (Projective.factorThru f (Q.π.f 0))
    (Q.exact₀.liftFromProjective (K.d 1 0 ≫ Projective.factorThru f (Q.π.f 0)) (by simp [hf]))
    (Q.exact₀.liftFromProjective_comp _ _) fun n ⟨g, g', w⟩ ↦
      ⟨(Q.exact_succ n).liftFromProjective (K.d (n + 2) (n + 1) ≫ g') (by simp [w]),
        (Q.exact_succ n).liftFromProjective_comp _ _⟩

/-- The lift of `f` to `Q`, followed by the augmentation of `Q`, is `f` in degree zero. -/
@[reassoc (attr := simp)]
theorem liftOfProjective_f_zero_comp_π : (liftOfProjective K Q f hf).f 0 ≫ Q.π.f 0 = f := by
  simp [liftOfProjective]

end CategoryTheory.ProjectiveResolution
