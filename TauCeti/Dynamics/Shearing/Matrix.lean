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
import TauCeti.Topology.Algebra.Group.MatrixCoordinates
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Displacement limits for unipotent matrix groups

Let a connected closed subgroup `U` act by unipotent matrices. Unipotence gives
a degree bound for polynomial coordinates on words of powers. Exponential
coordinates give the word interpolation estimate. For coordinates constant
on left cosets `x * U`, a bound on representatives then implies constancy
along the left orbit of the limit.

For the additional invariance argument see Margulis and Tomanov, *Invariant measures
for actions of unipotent groups over local fields on homogeneous spaces* (1994),
Basic Lemma 7.5, pp. 372–376.
-/

public section

open Filter Set Topology
open scoped Pointwise Matrix.Norms.Operator

namespace TauCeti.Shearing

/-- Suppose the polynomial coordinates are constant on the left cosets `x * U` and
bounded on representatives for the larger balls. They are then constant on the
left orbit of each limit of corrected displacements from the smaller balls. -/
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
    {α : Type*} {l : Filter α} [l.NeBot] {R : α → ℕ} {g f : α → G} {b : G}
    (hr : Tendsto R l atTop)
    (hsmall : ∀ᶠ i in l, ∀ u ∈ B ^ (4 * R i), u.val * g i ∈ W * (U : Set G))
    (hf : ∀ᶠ i in l, f i ∈ displacements (B ^ (2 * R i)) (g i))
    (ht : Tendsto f l (𝓝 b)) : ∀ u : U, ∀ i,
      MvPolynomial.eval (matrixCoordinates ρ (u.val * b)) (p i) =
        MvPolynomial.eval (matrixCoordinates ρ b) (p i) := by
  obtain ⟨e⟩ := nonempty_expCoordinates hρ hU hn
  obtain ⟨_, _, _, hi⟩ :=
    ((polynomialWordPaths_matrixCoordinates hn).eval p).exists_wordInterpolation
      hb hc e
  have hm := continuous_matrixCoordinates hρ.continuous
  have hq := continuous_pi fun i ↦ ((p i).continuous_eval).comp hm
  exact fun u ↦ congrFun (forall_apply_mul_eq_of_tendsto_displacements hi hq
    (fun x y h ↦ funext (hs x y h)) hb hw hr hsmall hf ht u)

end TauCeti.Shearing
