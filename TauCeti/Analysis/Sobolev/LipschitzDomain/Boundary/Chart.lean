/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry

/-!
# Boundary charts of a Lipschitz domain of a Euclidean space

A bounded Lipschitz domain `U` with nonempty frontier in a finite-dimensional real inner product
space `F`, modelled on a normed space `E`, is carried by an affine isometry onto a bounded Lipschitz
domain of the model space `ℝ × E`. (A domain with empty frontier has no boundary chart, and need not
have such an isometry.) The Euclidean theory of the model space, such as its surface measure and its
trace operator, needs an inner product, finite dimension and a Borel structure on `E`. The chart
embeds `E` isometrically in `F`, which provides all three.
`Set.IsLipschitzDomain.boundaryChart_elim` packages this reduction.

## Main statements

* `Set.IsLipschitzDomain.boundaryChart_elim`: if the frontier of `U` is nonempty, then to prove
  a statement about `U` it suffices to prove it from an affine isometry of `F` onto a Euclidean
  model space `ℝ × E₀` that carries `U` onto a bounded Lipschitz domain.
-/

public section

open TopologicalSpace
open scoped NNReal

universe u

/-- **A boundary chart of a Lipschitz domain of a Euclidean space.** A bounded Lipschitz domain
`U` with nonempty frontier is carried by an affine isometry `g` onto a bounded Lipschitz domain `W`
of the model space `ℝ × E`, once `E` has the inner product, finite dimension and Borel structure
of its image in `F`. These structures are built in the proof, so this is stated as an eliminator,
which carries a property `Q E` of the fibre over to them. -/
theorem Set.IsLipschitzDomain.boundaryChart_elim {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Opens F} (hU : (U : Set F).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (U : Set F)) (hne : (frontier (U : Set F)).Nonempty)
    {Q : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀], Prop} (hQ : Q E) {P : Prop}
    (k : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
      [MeasurableSpace E₀] [BorelSpace E₀], Q E₀ → ∀ (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₀))
      (W : Opens (WithLp 2 (ℝ × E₀))) (L : ℝ≥0),
      (W : Set (WithLp 2 (ℝ × E₀))).IsLipschitzDomainWith L →
      Bornology.IsBounded (W : Set (WithLp 2 (ℝ × E₀))) →
      (W : Set (WithLp 2 (ℝ × E₀))) = g.symm ⁻¹' U → P) : P := by
  obtain ⟨g, L, hL⟩ := hU.exists_isLipschitzDomainWith_image hb hne
  -- Give `E` the inner product, finite dimension and Borel structure of its image in `F`.
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) := g.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E := .ofLinearIsometry e.symmInr
  have _ : FiniteDimensional ℝ E := e.finiteDimensional_snd
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  exact k E hQ g ⟨g '' (U : Set F), ((isLipschitzDomainWith_iff _ _).1 hL).1⟩ L hL
    (g.lipschitzWith.isBounded_image hb) (g.toHomeomorph.image_eq_preimage_symm _)
