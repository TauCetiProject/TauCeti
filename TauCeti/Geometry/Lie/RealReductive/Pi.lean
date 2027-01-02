/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Pi
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.Geometry.Manifold.Algebra.Pi

/-!
# Finite products of real reductive groups

Cartan involutions `θ i` of finitely many real Lie groups `G i` give the Cartan involution
`g ↦ (θ i (g i))_i` of the product `∏ i, G i` (`TauCeti.Lie.CartanInvolution.pi`). Its fixed
subgroup is the product of the fixed subgroups (`TauCeti.Lie.CartanInvolution.pi_fixedSubgroup`).
So a finite product of real reductive groups is real reductive (`TauCeti.Lie.IsRealReductive.pi`).

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VII, Section 2.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
  {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} {G : ι → Type*} [∀ i, TopologicalSpace (G i)]
  [∀ i, ChartedSpace (H i) (G i)] [∀ i, Group (G i)] [∀ i, LieGroup (I i) ∞ (G i)]

namespace CartanInvolution

variable [DecidableEq ι] (C : ∀ i, CartanInvolution (I i) (G i))

/-- **The product of Cartan involutions** of finitely many Lie groups. Its model is the product of
the models (`TauCeti.Lie.CartanInvolution.pi_model`), and its involution acts coordinatewise
(`TauCeti.Lie.CartanInvolution.pi_θ_apply`). -/
def pi : CartanInvolution (ModelWithCorners.pi I) (∀ i, G i) :=
  have (i : ι) := topologicalGroup_of_lieGroup (G := G i) (I i) ∞
  ofModel _ (FiniteCartanMatrixModel.pi fun i ↦ (C i).model)

/-- The model of a product of Cartan involutions is the product of their models. -/
@[simp]
theorem pi_model : (pi C).model = FiniteCartanMatrixModel.pi fun i ↦ (C i).model := by
  have (i : ι) := topologicalGroup_of_lieGroup (G := G i) (I i) ∞
  rw [pi, ofModel_model]

/-- A product of Cartan involutions acts coordinatewise. -/
@[simp]
theorem pi_θ_apply (g : ∀ i, G i) (i : ι) : (pi C).θ g i = (C i).θ (g i) := by
  have (i : ι) := topologicalGroup_of_lieGroup (G := G i) (I i) ∞
  rw [pi, ofModel_θ_apply, FiniteCartanMatrixModel.pi_cartanInvolution_apply, coe_θ]

/-- The fixed subgroup of a product of Cartan involutions is the product of the fixed subgroups. -/
@[simp]
theorem pi_fixedSubgroup :
    (pi C).fixedSubgroup = Subgroup.pi Set.univ fun i ↦ (C i).fixedSubgroup := by
  ext g
  simp [Subgroup.mem_pi, funext_iff]

end CartanInvolution

/-- **A finite product of real reductive groups is real reductive.** -/
theorem IsRealReductive.pi (h : ∀ i, IsRealReductive (I i) (G i)) :
    IsRealReductive (ModelWithCorners.pi I) (∀ i, G i) := by
  classical
  exact isRealReductive_iff_nonempty_cartanInvolution.2
    ⟨.pi fun i ↦ (isRealReductive_iff_nonempty_cartanInvolution.1 (h i)).some⟩

end TauCeti.Lie
