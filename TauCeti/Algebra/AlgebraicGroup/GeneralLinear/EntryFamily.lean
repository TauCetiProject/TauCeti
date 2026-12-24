/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EntriesAndInv
public import TauCeti.Topology.Algebra.PointTopology.Basic

/-!
# The matrix coefficients of a representation and its dual

Let `G = Spec H` be an affine group scheme over a commutative ring `R` and let `φ : O(GL_n) ⟶ H` be
the coordinate morphism of a representation `r : G → GL_n`. A point `x ∈ G(A)` is sent by `r` to the
invertible matrix `pointsMulEquiv n (BialgHom.mapDomain φ x)`, which we write `r(x)`. The entries of
`r(x)` and of `r(x)⁻¹` are the values at `x` of a finite family of elements of `H`, the
**entry family** `TauCeti.GeneralLinear.entryFamily φ`.

When `r` is a closed immersion, that is when `φ` is surjective, this family generates `H`. Hence,
when `A` is a topological ring whose topology is T1, the entries of `r(x)` and `r(x)⁻¹` embed `G(A)`
as a closed subset of affine space
(`TauCeti.GeneralLinear.isClosedEmbedding_entriesAndInv_mapDomain`). For every `R`-algebra `A`, the
entries of any representation `r'` of `G` and its inverse are polynomials over `R`, independent of
`x`, in those of `r` (`TauCeti.GeneralLinear.exists_entriesAndInv_mapDomain_eq_aeval`).

## Main definitions

* `TauCeti.GeneralLinear.entryFamily`: the matrix coefficients of a representation, followed by
  those of the inverse matrix.
-/

public section

open MvPolynomial Topology WithConv
open scoped TauCeti.PointTopology

namespace TauCeti.GeneralLinear

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H] {n m : ℕ}

/-- The matrix coefficients of the representation with coordinate morphism `φ`, followed by the
entries of the inverse matrix, as elements of the coordinate ring `H`. -/
noncomputable def entryFamily (φ : coordinateHopfAlgebra R n →ₐc[R] H) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) → H :=
  Sum.elim (fun p ↦ φ (genericMatrix R n p.1 p.2)) fun p ↦
    φ (HopfAlgebra.antipode R (A := coordinateHopfAlgebra R n) (genericMatrix R n p.1 p.2))

@[simp]
theorem entryFamily_inl (φ : coordinateHopfAlgebra R n →ₐc[R] H) (p : Fin n × Fin n) :
    entryFamily φ (.inl p) = φ (genericMatrix R n p.1 p.2) := (rfl)

@[simp]
theorem entryFamily_inr (φ : coordinateHopfAlgebra R n →ₐc[R] H) (p : Fin n × Fin n) :
    entryFamily φ (.inr p) =
      φ (HopfAlgebra.antipode R (A := coordinateHopfAlgebra R n) (genericMatrix R n p.1 p.2)) :=
  (rfl)

/-- The entries of `r(x)` and `r(x)⁻¹` are the values at `x` of the entry family. -/
theorem entriesAndInv_pointsMulEquiv_mapDomain (φ : coordinateHopfAlgebra R n →ₐc[R] H)
    {A : Type w} [CommRing A] [Algebra R A] (x : WithConv (H →ₐ[R] A)) :
    (pointsMulEquiv n (BialgHom.mapDomain φ x)).entriesAndInv =
      fun s ↦ x.ofConv (entryFamily φ s) := by
  ext (p | p)
  · simp [genericMatrix_apply]
  · rw [Matrix.GeneralLinearGroup.entriesAndInv_inr, coe_inv_pointsMulEquiv_apply, entryFamily_inr,
      genericMatrix_apply, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply,
      BialgHom.coe_toAlgHom]

/-- The matrix coefficients of a closed immersion into `GL_n`, together with those of the inverse
matrix, generate the coordinate ring. -/
theorem adjoin_range_entryFamily {φ : coordinateHopfAlgebra R n →ₐc[R] H}
    (hφ : Function.Surjective φ) : Algebra.adjoin R (Set.range (entryFamily φ)) = ⊤ := by
  have h := congrArg (Subalgebra.map (φ : coordinateHopfAlgebra R n →ₐ[R] H))
    (adjoin_coordinateHopfAlgebra_X_union_antipode_X R n)
  rw [Algebra.map_top, (AlgHom.range_eq_top _).2 hφ, AlgHom.map_adjoin, Set.image_union,
    ← Set.range_comp, ← Set.range_comp] at h
  rw [entryFamily, Set.Sum.elim_range]
  simpa only [genericMatrix_apply] using! h

/-- If `r : G → GL_n` is a closed immersion, the entries of `r(x)` and `r(x)⁻¹` embed the points of
`G` over a T1 topological ring as a closed subset of affine space. -/
theorem isClosedEmbedding_entriesAndInv_mapDomain {φ : coordinateHopfAlgebra R n →ₐc[R] H}
    (hφ : Function.Surjective φ) {A : Type w} [CommRing A] [Algebra R A] [TopologicalSpace A]
    [IsTopologicalSemiring A] [T1Space A] :
    IsClosedEmbedding fun x : WithConv (H →ₐ[R] A) ↦
      (pointsMulEquiv n (BialgHom.mapDomain φ x)).entriesAndInv := by
  simp only [entriesAndInv_pointsMulEquiv_mapDomain]
  exact (PointTopology.isClosedEmbedding_eval_generators (adjoin_range_entryFamily hφ)).comp
    PointTopology.isHomeomorph_ofConv.isClosedEmbedding

/-- **Every representation is polynomial in a closed immersion.** Let `r : G → GL_n` be a closed
immersion and `r' : G → GL_m` a representation. There are polynomials over `R`, of total degree at
most some `N ≥ 1`, which express the entries of `r'(x)` and `r'(x)⁻¹` through those of `r(x)` and
`r(x)⁻¹`, for every point `x` of `G` with values in any `R`-algebra. -/
theorem exists_entriesAndInv_mapDomain_eq_aeval {φ : coordinateHopfAlgebra R n →ₐc[R] H}
    (hφ : Function.Surjective φ) (ψ : coordinateHopfAlgebra R m →ₐc[R] H) :
    ∃ (p : (Fin m × Fin m) ⊕ (Fin m × Fin m) →
        MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) R) (N : ℕ),
      1 ≤ N ∧ (∀ j, (p j).totalDegree ≤ N) ∧
      ∀ {A : Type w} [CommRing A] [Algebra R A] (x : WithConv (H →ₐ[R] A)),
        (pointsMulEquiv m (BialgHom.mapDomain ψ x)).entriesAndInv =
          fun j ↦ aeval (pointsMulEquiv n (BialgHom.mapDomain φ x)).entriesAndInv (p j) := by
  have hp (h : H) : ∃ p : MvPolynomial _ R, aeval (entryFamily φ) p = h := by
    rw [← AlgHom.mem_range, ← Algebra.adjoin_range_eq_range_aeval, adjoin_range_entryFamily hφ]
    exact Algebra.mem_top
  choose p hp using fun j ↦ hp (entryFamily ψ j)
  refine ⟨p, max 1 (Finset.univ.sup fun j ↦ (p j).totalDegree), le_max_left _ _, fun j ↦
    (Finset.le_sup (f := fun j ↦ (p j).totalDegree) (Finset.mem_univ j)).trans (le_max_right _ _),
    fun x ↦ ?_⟩
  simp only [entriesAndInv_pointsMulEquiv_mapDomain]
  exact funext fun j ↦ by rw [← hp j, comp_aeval_apply]

end TauCeti.GeneralLinear
