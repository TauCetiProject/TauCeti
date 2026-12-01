/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Rational points over residue fields

A point `x` of a scheme `X` over a field `k` is a `κ(x)`-rational point of `X`: the canonical
morphism `Spec κ(x) ⟶ X` lies over `Spec k`. Equivalently, the base change `X ×_k κ(x)` has a
section over `Spec κ(x)`. This is how a point of `X` with finite separable residue field becomes a
rational point after a finite separable extension of `k`.

## Main results

* `AlgebraicGeometry.Scheme.exists_section_pullback_residueField`: the base change of `X` to the
  residue field `κ(x)` of a point `x` has a section over `Spec κ(x)`.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- **A point is a rational point over its residue field.** For a point `x` of a scheme `X` over
`k`, the base change `X ×_k κ(x)` has a section over `Spec κ(x)`, induced by the canonical
morphism `Spec κ(x) ⟶ X`. -/
theorem exists_section_pullback_residueField (x : X) :
    ∃ s : Spec (.of (X.residueField x)) ⟶ pullback (X ↘ Spec (.of k))
        (Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField x)))),
      s ≫ pullback.snd _ _ = 𝟙 _ := by
  refine ⟨pullback.lift (X.fromSpecResidueField x) (𝟙 _) ?_, pullback.lift_snd _ _ _⟩
  rw [X.fromSpecResidueField_comp_over (k := k), Category.id_comp]

end AlgebraicGeometry.Scheme
