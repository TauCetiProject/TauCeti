/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Dynamic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MaximalAbelian
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# The Levi subgroups of a self-adjoint linear group

Let `G` be a subgroup of `GL m ℝ` and `X` a matrix. The Levi subgroup `G.dynamicLevi X` consists of
the elements of `G` commuting with `X`. This file shows that, for symmetric `X`, it inherits the
properties of `G` on which the theory of self-adjoint linear groups rests, so that this theory
applies to it: it is closed if `G` is (`Subgroup.isClosed_dynamicLevi`), stable under transposition
if `G` is, and contains the line `t ↦ exp (t x)` through every symmetric `x` with `exp x` in it if
`G` does. A maximal abelian subspace `𝔞` of the symmetric part of the Lie algebra of `G` is one for
the Levi subgroup of every `X ∈ 𝔞`.

## Main results

* `Subgroup.mem_linearLieAlgebra_dynamicLevi_iff`: the Lie algebra of the Levi subgroup of `X` is
  the centralizer of `X` in the Lie algebra of `G`.
* `Subgroup.star_mem_dynamicLevi`, `Subgroup.expUnit_smul_mem_dynamicLevi`: stability under
  transposition and the lines `t ↦ exp (t x)`.
* `Subgroup.IsMaximalAbelianSymmetric.dynamicLevi`: `𝔞` is maximal abelian for the Levi subgroups
  of its elements.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §7.
-/

public section

open Matrix Matrix.GeneralLinearGroup

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}
  {𝔞 : Submodule ℝ (Matrix m m ℝ)}

/-- The Lie algebra of the Levi subgroup of `X` is the centralizer of `X` in that of `G`. -/
theorem mem_linearLieAlgebra_dynamicLevi_iff {X Z : Matrix m m ℝ} :
    Z ∈ (G.dynamicLevi X).linearLieAlgebra ↔ Z ∈ G.linearLieAlgebra ∧ Commute Z X := by
  simp only [mem_linearLieAlgebra_iff, mem_dynamicLevi, forall_and, TauCeti.expUnit_coe]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ (TauCeti.forall_commute_exp_smul_iff.1 fun t ↦ (h t).symm).symm,
      fun h t ↦ (h.smul_left t).exp_left⟩

/-- The Levi subgroup of a symmetric matrix inherits stability under transposition. -/
theorem star_mem_dynamicLevi (hstar : ∀ g ∈ G, star g ∈ G) {X : Matrix m m ℝ} (hX : X.IsSymm)
    {g : GL m ℝ} (hg : g ∈ G.dynamicLevi X) : star g ∈ G.dynamicLevi X := by
  obtain ⟨hgG, hgX⟩ := mem_dynamicLevi.1 hg
  refine mem_dynamicLevi.2 ⟨hstar g hgG, ?_⟩
  have h := hgX.star_star
  rwa [(isHermitian_iff_isSymm.2 hX).isSelfAdjoint.star_eq] at h

/-- If `G` contains the line `t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G`, then so
do the Levi subgroups `G.dynamicLevi X`. -/
theorem expUnit_smul_mem_dynamicLevi
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) (X : Matrix m m ℝ) {x : Matrix m m ℝ}
    (hx : IsSelfAdjoint x) (hxL : TauCeti.expUnit x ∈ G.dynamicLevi X) (t : ℝ) :
    TauCeti.expUnit (t • x) ∈ G.dynamicLevi X := by
  obtain ⟨hxG, hxX⟩ := mem_dynamicLevi.1 hxL
  refine mem_dynamicLevi.2 ⟨hexp x hx hxG t, ?_⟩
  rw [TauCeti.expUnit_coe] at hxX ⊢
  exact (((IsHermitian.commute_exp_iff (isHermitian_iff_isSelfAdjoint.2 hx)).1
    hxX.symm).symm.smul_left t).exp_left

namespace IsMaximalAbelianSymmetric

/-- A maximal abelian subspace `𝔞` of the symmetric part of the Lie algebra of `G` is one for the
Levi subgroup of every `X ∈ 𝔞`. -/
theorem dynamicLevi (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) {X : Matrix m m ℝ} (hX : X ∈ 𝔞) :
    (G.dynamicLevi X).IsMaximalAbelianSymmetric 𝔞 :=
  .mk h𝔞.isSymm
    (fun H hH ↦ mem_linearLieAlgebra_dynamicLevi_iff.2
      ⟨h𝔞.mem_linearLieAlgebra H hH, h𝔞.commute H hH X hX⟩)
    h𝔞.commute fun Z hZ ↦ h𝔞.mem_of_forall_commute Z (mem_linearLieAlgebra_dynamicLevi_iff.1 hZ).1

end IsMaximalAbelianSymmetric

end Subgroup
