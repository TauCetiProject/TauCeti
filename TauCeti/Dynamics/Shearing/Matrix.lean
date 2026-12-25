/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Shearing.Displacement
public import TauCeti.Analysis.Polynomial.Matrix.Word
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Word.Interpolation
import TauCeti.Geometry.Lie.Subgroup.Unipotent.ExpCoordinates
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Displacement limits for unipotent matrix groups

Let a connected closed subgroup act by unipotent matrices. Polynomial coordinates
that are constant on right cosets have bounded degree on words of powers.
Exponential coordinates give the word interpolation estimate. The resulting
limit is constant in these coordinates along a left orbit.

For the additional invariance argument see Margulis and Tomanov, *Invariant measures
for actions of unipotent groups over local fields on homogeneous spaces* (1994),
Basic Lemma 7.5, pp. 372–376.
-/

public section

open Filter Set Topology
open scoped Pointwise Matrix.Norms.Operator

namespace TauCeti.Shearing

/-- A limit of corrected displacements has constant polynomial coordinates along
its left orbit if the coordinates are bounded on a larger ball of representatives. -/
theorem forall_eval_mul_eq_of_tendsto_displacements
    {G ι J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype ι] [DecidableEq ι] [Finite J] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
    {U : Subgroup G} [ConnectedSpace U] {B : Set U} {W : Set G}
    (hρ : IsClosedEmbedding ρ) (hU : IsClosed (U : Set G))
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) (p : J → MvPolynomial (ι × ι) ℝ)
    (hs : ∀ x y : G, x⁻¹ * y ∈ U → ∀ i, MvPolynomial.eval (matrixCoordinates ρ x) (p i) =
      MvPolynomial.eval (matrixCoordinates ρ y) (p i))
    (hb : B ∈ 𝓝 1) (hc : IsCompact B)
    (hw : Bornology.IsBounded ((fun x i ↦ MvPolynomial.eval (matrixCoordinates ρ x) (p i)) '' W))
    {R : ℕ → ℕ} {g f : ℕ → G} {b : G} (hr : Tendsto R atTop atTop)
    (hsmall : ∀ᶠ i in atTop, ∀ u ∈ B ^ (4 * R i), u.val * g i ∈ W * (U : Set G))
    (hf : ∀ᶠ i in atTop, f i ∈ displacements (B ^ (2 * R i)) (g i))
    (ht : Tendsto f atTop (𝓝 b)) : ∀ u : U, ∀ i,
      MvPolynomial.eval (matrixCoordinates ρ (u.val * b)) (p i) =
        MvPolynomial.eval (matrixCoordinates ρ b) (p i) := by
  obtain ⟨e⟩ := ExpWord.nonempty_expCoordinates hρ hU hn
  obtain ⟨_, _, _, hi⟩ :=
    ((MvPolynomial.polynomialWordPaths_matrixCoordinates hn).eval p).exists_wordInterpolation
      hb hc e
  have hm : Continuous (matrixCoordinates ρ) := by
    apply continuous_pi
    rintro ⟨i, j⟩
    simp only [matrixCoordinates_def]
    exact (Units.continuous_val.comp hρ.continuous).matrix_elem i j
  have hq := continuous_pi fun i ↦ ((p i).continuous_eval).comp hm
  exact fun u ↦ congrFun (forall_apply_mul_eq_of_tendsto_displacements hi hq
    (fun x y h ↦ funext (hs x y h)) hb hw hr hsmall hf ht u)

end TauCeti.Shearing
