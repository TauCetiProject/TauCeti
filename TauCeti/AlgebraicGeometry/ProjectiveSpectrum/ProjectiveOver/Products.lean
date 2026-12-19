/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Polynomial
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Products

/-!
# Products of projective schemes

Finite products over an affine base of projective schemes are projective. The result uses the
finite polynomial projective embeddings and the iterated Segre embedding constructed by
`AlgebraicGeometry.Proj.exists_isClosedImmersion_finite_product`.

The binary case is also stated for the scheme fibre product, with any structure morphism for
which its first projection is a morphism over the base.
-/

public section

open CategoryTheory Limits

universe u v

namespace AlgebraicGeometry.Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A finite product in the category of schemes over `Spec R` of schemes projective over `R`
is projective over `R`. This includes the empty product. -/
instance IsProjectiveOver.product (R : Type u) [CommRing R] {ι : Type v} [Finite ι]
    (X : ι → Over (Spec (.of R))) [∀ i, (X i).left.IsProjectiveOver R] :
    (∏ᶜ X).left.IsProjectiveOver R := by
  have hX (i : ι) : ∃ (σ : Type u) (_ : Finite σ)
      (f : X i ⟶ Over.mk (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R))),
      IsClosedImmersion f.left := by
    obtain ⟨σ, _, f, hf, hfR⟩ :=
      IsProjectiveOver.exists_isClosedImmersion_polynomial R (X := (X i).left)
    exact ⟨σ, inferInstance, Over.homMk f (comp_over f (Spec (.of R))), hf⟩
  obtain ⟨σ, _, f, hf⟩ := Proj.exists_isClosedImmersion_finite_product R X hX
  exact IsProjectiveOver.of_isClosedImmersion R f.left

/-- A fibre product of projective schemes over an affine base is projective, with any structure
morphism for which the first projection is a morphism over that base. -/
instance IsProjectiveOver.pullback (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [X.IsProjectiveOver R] [Y.IsProjectiveOver R]
    [(pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))).Over (Spec (.of R))]
    [(pullback.fst (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))).IsOver (Spec (.of R))] :
    (pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))).IsProjectiveOver R := by
  let A := X.asOver (Spec (.of R))
  let B := Y.asOver (Spec (.of R))
  have : ∀ j, ((pairFunction A B) j).left.IsProjectiveOver R := by
    rintro (_ | _)
    · exact inferInstanceAs (X.IsProjectiveOver R)
    · exact inferInstanceAs (Y.IsProjectiveOver R)
  have : (A ⨯ B).left.IsProjectiveOver R := IsProjectiveOver.product R (pairFunction A B)
  let e : (A ⨯ B).left ≅ Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) :=
    Over.prodLeftIsoPullback A B
  have : e.hom.IsOver (Spec (.of R)) := by
    refine ⟨?_⟩
    rw [← comp_over (pullback.fst (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)))
      (Spec (.of R))]
    exact (Over.prodLeftIsoPullback_hom_fst_assoc A B _).trans (Over.w prod.fst)
  exact IsProjectiveOver.of_isClosedImmersion R e.inv

end AlgebraicGeometry.Scheme
