/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Submodule
public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Analysis.InnerProductSpace.Adjoint.Contraction
import TauCeti.RepresentationTheory.Continuous.Transport

/-!
# Invariant complements of unitary continuous representations

For a unitary representation of a *group* the orthogonal complement of an invariant subspace is
again invariant, so an invariant subspace admitting an orthogonal projection has an invariant
complement. This is the averaging-free half of complete reducibility: it needs no measure, only
that every action operator preserves the inner product.

For the subspace of fixed vectors, its orthogonal complement is invariant even for a unitary
*monoid* representation; `IsUnitary.invariantsOrthogonal` is the resulting representation,
which has no nonzero invariant vectors. For a monoid acting by contractions of a Hilbert space the
same complement is the closed span of the vectors `ρ g v - v`.

Invariance of a submodule is Mathlib's `Representation.invtSubmodule`, the sublattice of submodules
invariant under every action operator, and semisimplicity is Mathlib's
`Representation.IsSemisimpleRepresentation`, the statement that the lattice of subrepresentations is
complemented.

## Main definitions

* `ContRepresentation.IsUnitary.orthogonalRepresentation`: the restricted action on the
  orthogonal complement of an invariant submodule.
* `ContRepresentation.IsUnitary.quotientEquivOrthogonal`: for an invariant submodule `W` with
  `W.HasOrthogonalProjection`, the equivariant equivalence from the native quotient to `Wᗮ`.
  Norm preservation and isometry are stated by the separate results below.
* `ContRepresentation.IsUnitary.orthogonalSubrepresentation`: the orthogonal complement of
  a subrepresentation of a unitary representation, as a subrepresentation.
* `ContRepresentation.IsUnitary.starProjectionIntertwiner`: the orthogonal projection onto
  an invariant subspace, as a continuous intertwining map.

## Main results

* `ContRepresentation.orthogonal_invariants_eq_topologicalClosure`: for a representation of a
  monoid by contractions of a Hilbert space, the orthogonal complement of the invariant vectors is
  the closed span of the ranges of the operators `ρ g - 1`.
* `ContRepresentation.IsUnitary.isUnitary_quotient`: for a unitary group representation and an
  invariant `W` with `W.HasOrthogonalProjection`, the native descended action is unitary for the
  canonical quotient inner product.
* `ContRepresentation.IsUnitary.quotientEquivOrthogonal_apply` and
  `ContRepresentation.IsUnitary.quotientEquivOrthogonal_symm_apply_eq`: forward and inverse
  evaluation agree with Mathlib's native quotient/complement isometry.
* `ContRepresentation.IsUnitary.norm_quotientEquivOrthogonal_apply` and
  `ContRepresentation.IsUnitary.isometry_quotientEquivOrthogonal`: the equivariant identification
  preserves norms and distances.

* `ContRepresentation.IsUnitary.orthogonal_mem_invtSubmodule`: for a unitary representation
  of a group, the orthogonal complement of an invariant submodule is invariant. The element form is
  `ContRepresentation.IsUnitary.apply_mem_orthogonal`.
* `ContRepresentation.IsUnitary.inner_add_map_add_of_mem_orthogonal`: the coefficient of a sum
  `u + v` with `u` in an invariant subspace and `v` in its orthogonal complement is the sum of
  the coefficients of `u` and `v`.
* `ContRepresentation.IsUnitary.isCompl_orthogonalSubrepresentation`: a subrepresentation
  admitting an orthogonal projection is complemented by its orthogonal complement.
* `ContRepresentation.IsUnitary.sup_orthogonalSubrepresentation_inf`: a subrepresentation
  together with its orthogonal complement inside a larger one recovers the larger one.
* `ContRepresentation.IsUnitary.isTopologicallyIrreducible_topologicalClosure_span`: the closed
  span of the orbit of `w ≠ 0` is topologically irreducible if each of its closed invariant
  subspaces contains `w` or is orthogonal to `w`.
* `ContRepresentation.IsUnitary.starProjection_apply_comm`: the orthogonal projection onto
  an invariant subspace commutes with the action.
* `ContRepresentation.IsUnitary.isSemisimpleRepresentation` and
  `ContRepresentation.IsUnitary.isSemisimpleModule_asModule`: complete reducibility of a
  finite-dimensional unitary continuous representation, in the subrepresentation-lattice form and
  as semisimplicity of the group-algebra module.

## Implementation notes

The hypothesis that `G` is a group is essential and is not a convenience: the unilateral shift is a
unitary representation of the monoid `ℕ` on `ℓ²` for which the orthogonal complement of an
invariant subspace need not be invariant. What the proof uses is that the action of `g⁻¹` carries
the invariant subspace back into itself.

Only `orthogonal_invariants_eq_topologicalClosure` assumes `V` complete: it is about contractions,
and its proof uses their adjoints. For the unitary representations in the rest of the file,
Mathlib's `ContinuousLinearMap.orthogonal_mem_invtSubmodule` draws the same conclusion for a single
operator `T`, from invariance under `T.adjoint`, but `ContinuousLinearMap.adjoint` is available only
on a complete space, so that route would force `[CompleteSpace V]` on every statement about them.
Instead `IsUnitary.inner_map_right` moves the action across the inner product by inverting the group
element, which needs no completeness. Mathlib keeps a completeness-free counterpart of the same
result for symmetric operators, namely
`LinearMap.IsSymmetric.orthogonalComplement_mem_invtSubmodule`.

Complementation of a single subrepresentation asks only for an orthogonal projection onto it. The
semisimplicity statement, which asks it of *every* subrepresentation, is stated in finite
dimensions, where every subspace is complete and hence has one. It is false for a general
infinite-dimensional unitary representation, whose invariant subspaces decompose it as a Hilbert
direct sum but not as an algebraic one.

## References

The mathematical development follows Daniel
Bump, *Lie Groups*, second edition, Chapter 2. The description of the complement of the invariant
vectors for contractions is von Neumann's, as in Mathlib's
`Mathlib/Analysis/InnerProductSpace/MeanErgodic.lean`.
-/

public section

open scoped InnerProductSpace

namespace ContRepresentation

/-! ### The orthogonal complement of the fixed subspace -/

section Monoid

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- **The complement of the invariant vectors.** For a representation `ρ` of a monoid by
contractions of a Hilbert space, the orthogonal complement of the invariant vectors is the closed
span of the ranges of the operators `ρ g - 1`. -/
theorem orthogonal_invariants_eq_topologicalClosure [CompleteSpace V]
    (ρ : ContRepresentation 𝕜 G V) (hρ : ∀ g, ‖ρ g‖ ≤ 1) :
    ρ.invariantsᗮ = (⨆ g, (ρ g - 1).range).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.iInf_orthogonal]
  congr 1
  ext x
  simp only [Submodule.mem_iInf, ContinuousLinearMap.orthogonal_range_sub_one (hρ _),
    mem_invariants, LinearMap.mem_eqLocus]
  simp

namespace IsUnitary

variable {ρ : ContRepresentation 𝕜 G V}

/-- The restriction of a unitary representation to the orthogonal complement of its invariant
vectors. -/
def invariantsOrthogonal (hρ : ρ.IsUnitary) : ContRepresentation 𝕜 G ρ.invariantsᗮ :=
  ρ.subrepresentation ρ.invariantsᗮ (fun g _ hv ↦ by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← hw g, hρ.inner_map_map]
    exact hv w hw)

/-- The action on the orthogonal complement is the original action on underlying vectors. -/
@[simp]
theorem coe_invariantsOrthogonal_apply (hρ : ρ.IsUnitary) (g : G) (v : ρ.invariantsᗮ) :
    (hρ.invariantsOrthogonal g v : V) = ρ g v :=
  coe_subrepresentation_apply _ _

/-- The orthogonal-complement representation is unitary. -/
theorem isUnitary_invariantsOrthogonal (hρ : ρ.IsUnitary) :
    hρ.invariantsOrthogonal.IsUnitary :=
  hρ.subrepresentation _

/-- Removing the invariant subspace leaves no nonzero invariant vectors. -/
@[simp]
theorem invariants_invariantsOrthogonal (hρ : ρ.IsUnitary) :
    hρ.invariantsOrthogonal.invariants = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have hfixed : (v : V) ∈ ρ.invariants := by
    intro g
    simpa only [coe_invariantsOrthogonal_apply] using congrArg Subtype.val (hv g)
  have hzero : (v : V) = 0 :=
    (Submodule.disjoint_def.mp ρ.invariants.orthogonal_disjoint) v hfixed v.property
  exact Subtype.ext hzero

end IsUnitary

end Monoid

/-! ### The orthogonal complement of an invariant subspace -/

section Unitary

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {π : ContRepresentation 𝕜 G V}

namespace IsUnitary

variable {W : Submodule 𝕜 V}

/-- For a unitary representation of a group, the action carries the orthogonal complement of an
invariant subspace into itself. -/
theorem apply_mem_orthogonal (hπ : IsUnitary π) (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) (g : G) {v : V}
    (hv : v ∈ Wᗮ) : π g v ∈ Wᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [hπ.inner_map_right]
  exact hv _ (hW g⁻¹ u hu)

/-- For `u` in an invariant subspace `W` and `v ∈ Wᗮ`, the coefficient `⟪u, π g (u + v)⟫` only
sees `u`. -/
theorem inner_map_add_of_mem_orthogonal (hπ : IsUnitary π) (hW : ∀ g, ∀ v ∈ W, π g v ∈ W)
    {u v : V} (hu : u ∈ W) (hv : v ∈ Wᗮ) (g : G) : ⟪u, π g (u + v)⟫_𝕜 = ⟪u, π g u⟫_𝕜 := by
  rw [map_add, inner_add_right,
    Submodule.inner_right_of_mem_orthogonal hu (hπ.apply_mem_orthogonal hW g hv), add_zero]

/-- **Additivity of coefficients.** For `u` in an invariant subspace `W` and `v ∈ Wᗮ`, the
coefficient of `u + v` is the sum of the coefficients of `u` and `v`. -/
theorem inner_add_map_add_of_mem_orthogonal (hπ : IsUnitary π) (hW : ∀ g, ∀ v ∈ W, π g v ∈ W)
    {u v : V} (hu : u ∈ W) (hv : v ∈ Wᗮ) (g : G) :
    ⟪u + v, π g (u + v)⟫_𝕜 = ⟪u, π g u⟫_𝕜 + ⟪v, π g v⟫_𝕜 := by
  rw [inner_add_left, hπ.inner_map_add_of_mem_orthogonal hW hu hv, map_add, inner_add_right,
    Submodule.inner_left_of_mem_orthogonal (hW g u hu) hv, zero_add]

/-- **Invariant complements.** For a unitary representation of a group, the orthogonal complement
of an invariant submodule is again invariant. -/
theorem orthogonal_mem_invtSubmodule (hπ : IsUnitary π)
    (hW : W ∈ π.toRepresentation.invtSubmodule) : Wᗮ ∈ π.toRepresentation.invtSubmodule := by
  rw [Representation.mem_invtSubmodule] at hW ⊢
  exact fun g _ hv => hπ.apply_mem_orthogonal (fun g' _ hu => hW g' hu) g hv

/-- The orthogonal complement of a subrepresentation of a unitary representation, as a
subrepresentation. -/
def orthogonalSubrepresentation (hπ : IsUnitary π) (σ : Subrepresentation π.toRepresentation) :
    Subrepresentation π.toRepresentation where
  toSubmodule := σ.toSubmoduleᗮ
  apply_mem_toSubmodule g _ hv :=
    hπ.apply_mem_orthogonal (fun g' _ hu => σ.apply_mem_toSubmodule g' hu) g hv

@[simp]
theorem toSubmodule_orthogonalSubrepresentation (hπ : IsUnitary π)
    (σ : Subrepresentation π.toRepresentation) :
    (hπ.orthogonalSubrepresentation σ).toSubmodule = σ.toSubmoduleᗮ :=
  (rfl)

/-- For a unitary group representation and an invariant submodule `W`, the restricted action
on `Wᗮ`. This construction does not require an orthogonal projection. -/
abbrev orthogonalRepresentation (hπ : IsUnitary π)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) : ContRepresentation 𝕜 G Wᗮ :=
  π.subrepresentation Wᗮ (hπ.apply_mem_orthogonal hW)

section Quotient

variable [W.HasOrthogonalProjection]

/-- For a unitary group representation and an invariant `W` with `W.HasOrthogonalProjection`,
the native quotient representation is equivariantly equivalent to the restricted action on `Wᗮ`.
The underlying map is Mathlib's `W.quotientEquivOrthogonal`. Its norm preservation and isometry are
separate lemmas; unitarity of the quotient is `isUnitary_quotient`. -/
noncomputable def quotientEquivOrthogonal (hπ : IsUnitary π)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) :
    (π.quotient W hW).Equiv (hπ.orthogonalRepresentation hW) :=
  (ContRepresentation.Equiv.mk
    W.quotientEquivOrthogonal.symm.toContinuousLinearEquiv
    fun g => by
      ext ⟨v, hv⟩
      simp [Submodule.quotientEquivOrthogonal_symm_eq_mk]).symm

/-- Forward evaluation from `V ⧸ W` to `Wᗮ` agrees with Mathlib's native quotient isometry. -/
@[simp]
theorem quotientEquivOrthogonal_apply (hπ : IsUnitary π)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) (x : V ⧸ W) :
    hπ.quotientEquivOrthogonal hW x = W.quotientEquivOrthogonal x := by
  simp [quotientEquivOrthogonal]

/-- Inverse evaluation from `Wᗮ` to `V ⧸ W` agrees with the inverse native quotient isometry. -/
@[simp]
theorem quotientEquivOrthogonal_symm_apply_eq (hπ : IsUnitary π)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) (v : Wᗮ) :
    (hπ.quotientEquivOrthogonal hW).symm v = W.quotientEquivOrthogonal.symm v := by
  simp [quotientEquivOrthogonal]

/-- The quotient/complement equivalence is the native orthogonal projection on representatives. -/
theorem quotientEquivOrthogonal_apply_mk (hπ : IsUnitary π)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) (v : V) :
    hπ.quotientEquivOrthogonal hW (Submodule.Quotient.mk v) =
      Wᗮ.orthogonalProjectionOnto v := by
  rw [quotientEquivOrthogonal_apply]
  simp [Submodule.orthogonalProjectionOnto_apply_eq_projectionOnto]

/-- The inverse quotient/complement equivalence sends an orthogonal vector to its quotient
class. -/
theorem quotientEquivOrthogonal_symm_apply (hπ : IsUnitary π)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) (v : Wᗮ) :
    (hπ.quotientEquivOrthogonal hW).symm v = Submodule.Quotient.mk (v : V) := by
  rw [quotientEquivOrthogonal_symm_apply_eq]
  exact W.quotientEquivOrthogonal_symm_eq_mk v v.property

/-- The equivariant quotient/complement identification preserves the quotient norm. -/
theorem norm_quotientEquivOrthogonal_apply (hπ : IsUnitary π)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) (x : V ⧸ W) :
    ‖(hπ.quotientEquivOrthogonal hW x : V)‖ = ‖x‖ := by
  rw [quotientEquivOrthogonal_apply]
  exact W.quotientEquivOrthogonal.norm_map x

/-- The equivariant quotient/complement identification is an isometry. -/
theorem isometry_quotientEquivOrthogonal (hπ : IsUnitary π)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) :
    Isometry (hπ.quotientEquivOrthogonal hW) :=
  AddMonoidHomClass.isometry_of_norm _ (hπ.norm_quotientEquivOrthogonal_apply hW)

/-- For an invariant `W` with `W.HasOrthogonalProjection`, the quotient of a unitary group
representation is unitary for its canonical quotient inner product. No finite-dimensionality or
ambient completeness argument is required. -/
theorem isUnitary_quotient (hπ : IsUnitary π) (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) :
    (π.quotient W hW).IsUnitary := by
  refine (hπ.subrepresentation (hπ.apply_mem_orthogonal hW)).of_linearIsometryEquiv_apply_eq
    W.quotientEquivOrthogonal.symm fun g v ↦ ?_
  simpa only [ContRepresentation.Equiv.coe_toContIntertwiningMap,
    quotientEquivOrthogonal_symm_apply_eq] using
    (hπ.quotientEquivOrthogonal hW).symm.toContIntertwiningMap.isIntertwining g v

end Quotient

section Irreducible

/-- Let `w ≠ 0`. If every closed invariant subspace `U` of the closed span `V` of the orbit of `w`
contains `w` or is orthogonal to `w`, then `V` is topologically irreducible. -/
theorem isTopologicallyIrreducible_topologicalClosure_span (hπ : IsUnitary π) {w : V} (hw : w ≠ 0)
    (h : ∀ U : Submodule 𝕜 V, IsClosed (U : Set V) → (∀ g, ∀ v ∈ U, π g v ∈ U) →
      U ≤ (Submodule.span 𝕜 (Set.range fun g ↦ π g w)).topologicalClosure → w ∈ U ∨ w ∈ Uᗮ) :
    (π.subrepresentation (Submodule.span 𝕜 (Set.range fun g ↦ π g w)).topologicalClosure
      (π.apply_mem_topologicalClosure_span_range w)).IsTopologicallyIrreducible := by
  set S := (Submodule.span 𝕜 (Set.range fun g ↦ π g w)).topologicalClosure
  have hwS : w ∈ S := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩)
  have hSc : IsClosed (S : Set V) := Submodule.isClosed_topologicalClosure _
  refine (isTopologicallyIrreducible_iff_forall_closed_invariant _).2
    ⟨⟨⟨w, hwS⟩, 0, by simpa [Subtype.ext_iff] using hw⟩, fun U' hU'c hU' ↦ ?_⟩
  let U : Submodule 𝕜 V := U'.map S.subtype
  have hUc : IsClosed (U : Set V) := hSc.isClosedEmbedding_subtypeVal.isClosedMap _ hU'c
  have hU : ∀ g, ∀ v ∈ U, π g v ∈ U := by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨_, hU' g v hv, by simp⟩
  have hUS : U ≤ S := Submodule.map_subtype_le _ _
  rcases h U hUc hU hUS with hwU | hwU
  · refine .inr (eq_top_iff.2 fun v _ ↦ ?_)
    obtain ⟨v', hv', hvv'⟩ := topologicalClosure_span_range_le hUc hU hwU v.property
    rwa [← Subtype.ext hvv']
  · -- The orthogonal complement of `U` contains `w`, hence `S`, hence `U` itself.
    have hle : U ≤ Uᗮ := hUS.trans
      (topologicalClosure_span_range_le U.isClosed_orthogonal (hπ.apply_mem_orthogonal hU) hwU)
    exact .inl ((Submodule.map_injective_of_injective S.injective_subtype).eq_iff.1
      ((Submodule.isOrtho_self.1 hle).trans (Submodule.map_bot _).symm))

end Irreducible

section Projection

variable [W.HasOrthogonalProjection]

/-- The orthogonal projection onto an invariant subspace of a unitary representation commutes with
the action. -/
theorem starProjection_apply_comm (hπ : IsUnitary π) (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) (g : G)
    (v : V) : W.starProjection (π g v) = π g (W.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal' (z := π g (v - W.starProjection v))
    (hW g _ (W.starProjection_apply_mem v))
    (hπ.apply_mem_orthogonal hW g (W.sub_starProjection_mem_orthogonal v)) ?_
  rw [← map_add, add_sub_cancel]

/-- The orthogonal projection onto an invariant subspace of a unitary representation, as a
continuous intertwining map. -/
noncomputable def starProjectionIntertwiner (hπ : IsUnitary π)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) : ContIntertwiningMap π π where
  __ := W.starProjection
  isIntertwining' g := by
    ext v
    exact hπ.starProjection_apply_comm hW g v

@[simp]
theorem toContinuousLinearMap_starProjectionIntertwiner (hπ : IsUnitary π)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) :
    (hπ.starProjectionIntertwiner hW).toContinuousLinearMap = W.starProjection :=
  (rfl)

@[simp]
theorem starProjectionIntertwiner_apply (hπ : IsUnitary π) (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) (v : V) :
    hπ.starProjectionIntertwiner hW v = W.starProjection v :=
  (rfl)

end Projection

/-- A subrepresentation of a unitary representation is complemented by its orthogonal complement,
as soon as it admits an orthogonal projection. -/
theorem isCompl_orthogonalSubrepresentation (hπ : IsUnitary π)
    (σ : Subrepresentation π.toRepresentation) [σ.toSubmodule.HasOrthogonalProjection] :
    IsCompl σ (hπ.orthogonalSubrepresentation σ) := by
  have h : IsCompl σ.toSubmodule σ.toSubmoduleᗮ := σ.toSubmodule.isCompl_orthogonal
  exact Subrepresentation.isCompl_toSubmodule.mp h

/-- A subrepresentation, together with its orthogonal complement taken inside a larger
subrepresentation, recovers that larger subrepresentation. This is
`Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection` read in the lattice of
subrepresentations, which is legitimate because unitarity makes the orthogonal complement
invariant. -/
theorem sup_orthogonalSubrepresentation_inf (hπ : IsUnitary π)
    {σ τ : Subrepresentation π.toRepresentation} (h : σ ≤ τ)
    [σ.toSubmodule.HasOrthogonalProjection] :
    σ ⊔ hπ.orthogonalSubrepresentation σ ⊓ τ = τ := by
  refine Subrepresentation.toSubmodule_injective ?_
  rw [Subrepresentation.toSubmodule_sup, Subrepresentation.toSubmodule_inf,
    toSubmodule_orthogonalSubrepresentation]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (Subrepresentation.toSubmodule_le_toSubmodule.mpr h)

/-! ### Complete reducibility in finite dimensions -/

section FiniteDimensional

variable [FiniteDimensional 𝕜 V]

/-- **Complete reducibility.** A finite-dimensional unitary continuous representation of a group is
semisimple: every subrepresentation has a complement. -/
theorem isSemisimpleRepresentation (hπ : IsUnitary π) :
    Representation.IsSemisimpleRepresentation π.toRepresentation :=
  ⟨fun σ => ⟨_, hπ.isCompl_orthogonalSubrepresentation σ⟩⟩

/-- **Complete reducibility, algebraic form.** The group-algebra module of a finite-dimensional
unitary continuous representation of a group is semisimple. -/
theorem isSemisimpleModule_asModule (hπ : IsUnitary π) :
    IsSemisimpleModule (MonoidAlgebra 𝕜 G) π.toRepresentation.asModule :=
  (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
    π.toRepresentation).mp hπ.isSemisimpleRepresentation

end FiniteDimensional

end IsUnitary

end Unitary

end ContRepresentation
