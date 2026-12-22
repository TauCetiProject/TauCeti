/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Conjugation
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import TauCeti.Geometry.Lie.Exponential.Matrix.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The linear Lie algebra of a matrix subgroup

For a subgroup `G` of `GL(n, ℝ)`, `Subgroup.linearLieAlgebra G` is the set of matrices whose
whole exponential line stays in `G`. For closed `G` the coordinate equivalence
`TauCeti.Lie.unitsLieAlgebraLieEquiv` identifies this set with the abstract subgroup Lie algebra.
The identification shows that the set is closed under addition and matrix commutators.

For any `G`, `K = G ∩ O(n)` is the fixed group in `G` of `θ g = (gᵀ)⁻¹`
(`Subgroup.mem_inf_unitarySubgroup_iff_inverseTranspose_eq`).

Inverse-transpose stability of `G` implies transpose stability of its linear Lie algebra, without
a closedness hypothesis. For closed `G` the same holds for the bundled Lie subalgebra
`Subgroup.linearLieSubalgebra G`, and then `X ↦ -Xᵀ` is a reductive Cartan involution of it
(`LieSubalgebra.isReductiveCartanInvolution_restrictNegConjTranspose`): the Lie algebra of a closed
subgroup of `GL(n, ℝ)` stable under transposition is reductive
(`Subgroup.hasCentralRadical_linearLieSubalgebra`).

If the Lie algebra commutes with a matrix on an invariant quotient,
then the identity component of a closed subgroup commutes with it on that quotient.
-/

public section

open scoped Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Subgroup

variable {G : Subgroup (Matrix.GeneralLinearGroup n ℝ)} {X : Matrix n n ℝ}

/-- `K = G ∩ O(n)` is the fixed group in `G` of the involution `θ g = (gᵀ)⁻¹`. -/
theorem mem_inf_unitarySubgroup_iff_inverseTranspose_eq {g : Matrix.GeneralLinearGroup n ℝ} :
    g ∈ G ⊓ unitarySubgroup (Matrix.GeneralLinearGroup n ℝ) ↔
      g ∈ G ∧ Matrix.GeneralLinearGroup.inverseTranspose g = g := by
  rw [mem_inf, TauCeti.mem_unitarySubgroup_GL_iff_inverseTranspose_eq]
  have h : Matrix.GeneralLinearGroup.map (starRingEnd ℝ) g = g := by ext; simp
  rw [h]

/-- Inverse-transpose stability of a matrix subgroup implies transpose stability of its linear
Lie algebra. This implication needs no closedness assumption. -/
theorem transpose_mem_linearLieAlgebra
    (hG : ∀ g ∈ G, Matrix.GeneralLinearGroup.inverseTranspose g ∈ G)
    (hX : X ∈ G.linearLieAlgebra) : Xᵀ ∈ G.linearLieAlgebra := by
  rw [mem_linearLieAlgebra_iff] at hX ⊢
  intro t
  have h := hG _ (hX (-t))
  rw [Matrix.inverseTranspose_expUnit, Matrix.transpose_smul] at h
  simpa only [neg_smul, neg_neg] using h

/-- The Lie algebra of a closed subgroup of `GL(n, ℝ)` stable under inverse transpose is stable
under transpose. -/
theorem transpose_mem_linearLieSubalgebra
    (hGc : IsClosed (G : Set (Matrix.GeneralLinearGroup n ℝ)))
    (hG : ∀ g ∈ G, Matrix.GeneralLinearGroup.inverseTranspose g ∈ G)
    (hX : X ∈ G.linearLieSubalgebra) : Xᵀ ∈ G.linearLieSubalgebra :=
  (mem_linearLieSubalgebra_iff hGc).2 <|
    transpose_mem_linearLieAlgebra hG ((mem_linearLieSubalgebra_iff hGc).1 hX)

/-- **The Lie algebra of a closed subgroup of `GL(n, ℝ)` stable under transposition is
reductive**: its radical is its centre. -/
theorem hasCentralRadical_linearLieSubalgebra
    (hGc : IsClosed (G : Set (Matrix.GeneralLinearGroup n ℝ)))
    (hG : ∀ g ∈ G, Matrix.GeneralLinearGroup.inverseTranspose g ∈ G) :
    LieAlgebra.HasCentralRadical ℝ G.linearLieSubalgebra :=
  (G.linearLieSubalgebra.isReductiveCartanInvolution_restrictNegConjTranspose fun _ hX ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      transpose_mem_linearLieSubalgebra hGc hG hX).hasCentralRadical

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Subgroup (GeneralLinearGroup ι ℝ)}
  {s : Matrix ι ι ℝ} {u : GeneralLinearGroup ι ℝ} {V W : Submodule ℝ (ι → ℝ)}

/-- A matrix commutes with each element of the identity component
modulo `W` on `V` if it commutes with each Lie algebra element there. -/
theorem commutator_mulVec_mem_of_commutator_mem
    (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ)))
    (hu : u ∈ H.ambientConnectedComponentOfOne)
    (hv : ∀ g ∈ H, ∀ v ∈ V, g.val *ᵥ v ∈ V)
    (hw : ∀ g ∈ H, ∀ v ∈ W, g.val *ᵥ v ∈ W)
    (hc : ∀ x ∈ H.linearLieSubalgebra, ∀ v ∈ V, (x * s - s * x) *ᵥ v ∈ W)
    (v : ι → ℝ) (hv' : v ∈ V) :
    s *ᵥ u.val *ᵥ v - u.val *ᵥ s *ᵥ v ∈ W := by
  let P : Submodule ℝ (Matrix ι ι ℝ) := (V.compatibleMaps W).comap (Matrix.mulVecBilin ℝ ℝ)
  have mem_P_iff (x : Matrix ι ι ℝ) : x ∈ P ↔ ∀ v ∈ V, x *ᵥ v ∈ W := by
    simp only [P, Submodule.mem_comap, Submodule.mem_compatibleMaps, le_iff_mem_imp_mem,
      Matrix.mulVecBilin_apply]
  have hp (g : GeneralLinearGroup ι ℝ) (hg : g ∈ H) (x : Matrix ι ι ℝ) (hx : x ∈ P) :
      g.val * x * (↑(g⁻¹) : Matrix ι ι ℝ) ∈ P := by
    apply (mem_P_iff _).mpr
    intro w hm
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact hw _ hg _ ((mem_P_iff x).mp hx _ (hv _ (H.inv_mem hg) _ hm))
  have hx (x : Matrix ι ι ℝ) (hx : x ∈ H.linearLieSubalgebra) : x * s - s * x ∈ P :=
    (mem_P_iff _).mpr (hc x hx)
  have h := (mem_P_iff _).mp (conj_sub_mem_of_commutator_mem hH hu hp hx)
  have hm := W.neg_mem (h _ (hv _ (H.ambientConnectedComponentOfOne_le hu) _ hv'))
  simpa only [GeneralLinearGroup.conj_sub_mulVec_mulVec, neg_sub] using hm

end Subgroup
