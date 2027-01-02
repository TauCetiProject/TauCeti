/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.Definite
public import TauCeti.RepresentationTheory.Compact.Unitarizable
public import TauCeti.RepresentationTheory.Continuous.Representative
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.Algebra.Units.Hom
import TauCeti.Analysis.RCLike.Basic
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.Quotient.Periodic

/-!
# The unitary model of a finite-dimensional representation of a compact group

Weyl's unitarian trick, in `TauCeti/RepresentationTheory/Compact/Unitarizable.lean`, averages the
inner product of a continuous representation `π` of a compact group over Haar measure and records
the averaged form through its Gram operator `S`, a positive-definite self-adjoint operator with
`(π g)† ∘ S ∘ (π g) = S`. That is an invariant form, not yet a unitary representation: Lean fixes
one `InnerProductSpace` structure on the carrier, and `π` is in general not unitary for it.

This file closes the gap in finite dimensions. Changing coordinates by the automorphism `A` that
standardizes the invariant form
(`TauCeti.exists_continuousLinearEquiv_inner_map_map`, morally `A = S ^ (-1 / 2)`) conjugates `π`
into a representation that *is* unitary for the given inner product:

`ContRepresentation.exists_isUnitary_congr` produces `e : V ≃L[𝕜] V` with
`IsUnitary (congr e π)`.

What this buys is a replacement of `π` by an equivalent representation, not by `π` itself, so a
property may be proved for unitary representations alone exactly when it is invariant under
conjugation by a continuous linear automorphism. The two consequences recorded here are the form
that fact is consumed in, and both are of that kind: a matrix coefficient of an arbitrary
finite-dimensional continuous representation is a matrix coefficient of a unitary one, and hence
the representative ring `𝓡(G)` is spanned by the matrix coefficients of the **unitary**
finite-dimensional continuous representations alone.

The group does not have to be compact: it is enough that `G ⧸ Z` is compact for a subgroup `Z` that
acts by scalars of absolute value one. Then the image of `G` and all scalars of absolute value one
together generate a compact group of operators, and the theorem for this group applies.

## Main statements

* `ContRepresentation.exists_isUnitary_congr`: a finite-dimensional continuous
  representation of a compact group is conjugate to a unitary one.
* `ContRepresentation.exists_isUnitary_congr_of_compactSpace_quotient`: the same for a group that is
  compact modulo a subgroup acting by scalars of absolute value one.
* `ContRepresentation.exists_isUnitary_congr_euclideanSpace`: for a compact group, a representation
  on a finite-dimensional normed space is conjugate to a unitary representation on the standard
  model `EuclideanSpace 𝕜 (Fin (dim V))`.
* `Representation.exists_isUnitary_nonempty_equiv`: a finite-dimensional representation with
  continuous matrix coefficients, of a group that is compact modulo a subgroup acting by scalars of
  absolute value one, is equivalent to a continuous unitary representation on
  `EuclideanSpace 𝕜 (Fin n)`.
* `ContRepresentation.exists_isUnitary_matrixCoeff_eq`: the matrix coefficients of a
  finite-dimensional continuous representation of a compact group are matrix coefficients of a
  unitary one.
* `TauCeti.isRepresentative_iff_exists_isUnitary`: a representative function is a matrix
  coefficient of a unitary representation on a standard model.

## Implementation notes

The conjugating automorphism is not asked to be canonical:
`TauCeti.exists_continuousLinearEquiv_inner_map_map` exports only its existence. Nothing
downstream needs more, since the unitary structure it produces is unique up to a unitary
equivalence anyway.

Finite dimensionality enters only through that standardization, which is proved by the spectral
theorem; the Gram operator itself is built for an arbitrary Hilbert-space carrier.

Unitarization allows the matrix coefficients of arbitrary representations to be expanded in those
of unitary irreducible representations. The mathematical development follows Daniel Bump,
*Lie Groups*, second edition, Chapter 2.
-/

public section

open _root_.ContRepresentation

open MeasureTheory RCLike TauCeti TauCeti.ContRepresentation
open scoped InnerProductSpace

namespace ContRepresentation

section Unitarization

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

private local instance instCompleteSpaceUnitaryModel : CompleteSpace V :=
  FiniteDimensional.completeSpace 𝕜 V

/-- **A finite-dimensional continuous representation of a compact group is conjugate to a unitary
one.** There is a continuous linear automorphism `e` of the carrier for which the transported
representation `ContinuousLinearEquiv.congr e π` preserves the inner product.

This is the unitarian trick in its usable form. Haar averaging supplies the invariant
positive-definite form `⟪S ·, ·⟫`; the automorphism `A` carrying the standard inner product to
that form (`TauCeti.exists_continuousLinearEquiv_inner_map_map`) conjugates the invariance of the
form into unitarity of `A⁻¹ ∘ π · ∘ A`. -/
theorem exists_isUnitary_congr (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ∃ e : V ≃L[𝕜] V, IsUnitary (ContinuousLinearEquiv.congr e π) := by
  borelize G
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_inner_map_map (π.gramOperator hπ)
    (π.isSymmetric_gramOperator hπ) fun _ hv ↦ π.re_inner_gramOperator_self_pos hπ hv
  -- The same standardization with the Gram operator on the second argument, which is the side
  -- `inner_gramOperator_map_map` states invariance of the averaged form on.
  have hA' : ∀ x y : V, ⟪A x, π.gramOperator hπ (A y)⟫_𝕜 = ⟪x, y⟫_𝕜 := fun x y ↦ by
    rw [← inner_conj_symm, hA, inner_conj_symm]
  have hunitary : ∀ (g : G) (x y : V), ⟪ContinuousLinearEquiv.congr A.symm π g x,
      ContinuousLinearEquiv.congr A.symm π g y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
    intro g x y
    rw [ContinuousLinearEquiv.congr_apply, ContinuousLinearEquiv.congr_apply,
        ContinuousLinearEquiv.symm_symm,
      ← hA' (A.symm (π g (A x))) (A.symm (π g (A y))), ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, π.inner_gramOperator_map_map hπ, hA']
  exact ⟨A.symm, (isUnitary_iff_norm_map _).mpr fun g ↦
    (LinearMap.norm_map_iff_inner_map_map _).mpr (hunitary g)⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **A finite-dimensional continuous representation of a group that is compact modulo scalars of
absolute value one is conjugate to a unitary one.** Let `Z` be a subgroup of `G` with `G ⧸ Z`
compact, whose elements act in the finite-dimensional continuous representation `π` by scalars of
absolute value one. Then there is a continuous linear automorphism `e` of the carrier for which the
transported representation `ContinuousLinearEquiv.congr e π` preserves the inner product. The group
operations of `G` need not be continuous, and `Z` need not be normal. -/
theorem exists_isUnitary_congr_of_compactSpace_quotient (Z : Subgroup G) [CompactSpace (G ⧸ Z)]
    (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (h : ∀ z ∈ Z, ∃ c : 𝕜, ‖c‖ = 1 ∧ ∀ v, π z v = c • v) :
    ∃ e : V ≃L[𝕜] V, IsUnitary (ContinuousLinearEquiv.congr e π) := by
  let f : G →* (V →L[𝕜] V)ˣ := π.toMonoidHom.toHomUnits
  have hfπ (g : G) : (f g : V →L[𝕜] V) = π g := MonoidHom.coe_toHomUnits _ g
  have hf : Continuous f := Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2 <| by
    simpa only [Function.comp_def, hfπ] using hπ
  -- `S` is the compact group of scalars of absolute value one.
  let s : unitary 𝕜 →* (V →L[𝕜] V)ˣ :=
    (Units.map (algebraMap 𝕜 (V →L[𝕜] V)).toMonoidHom).comp Unitary.toUnits
  have hsc (c : unitary 𝕜) : (s c : V →L[𝕜] V) = algebraMap 𝕜 (V →L[𝕜] V) c := by simp [s]
  have hs : Continuous s := Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2 <| by
    simpa only [Function.comp_def, hsc] using
      (continuous_algebraMap 𝕜 (V →L[𝕜] V)).comp continuous_subtypeVal
  have hS : IsCompact (s.range : Set (V →L[𝕜] V)ˣ) := isCompact_range hs
  have : s.range.Normal := Subgroup.normal_of_le_center <| by
    rintro _ ⟨c, rfl⟩
    exact Subgroup.range_unitsMap_algebraMap_le_center 𝕜 (V →L[𝕜] V) ⟨Unitary.toUnits c, rfl⟩
  let q := QuotientGroup.mk' s.range
  have hq (g z : G) (hz : z ∈ Z) : q (f (g * z)) = q (f g) := by
    obtain ⟨c, hc, hcz⟩ := h z hz
    have hz' : f z ∈ s.range := ⟨⟨c, TauCeti.RCLike.mem_unitary_iff_norm_eq_one.2 hc⟩,
      Units.ext (by ext v; simp [hfπ, hsc, hcz])⟩
    have hqz : q (f z) = 1 := (QuotientGroup.eq_one_iff _).2 hz'
    rw [map_mul, map_mul, hqz, mul_one]
  -- The image of `G` and the scalars in `S` generate a compact group `K`.
  let K : Subgroup (V →L[𝕜] V)ˣ := (q.comp f).range.comap q
  have hK : IsCompact (K : Set (V →L[𝕜] V)ˣ) := by
    refine (QuotientGroup.isProperMap_mk_of_isCompact hS).isCompact_preimage ?_
    have hr : Set.range (QuotientGroup.liftPeriodic Z (q ∘ f) hq) = (q.comp f).range := by
      rw [← QuotientGroup.mk_surjective.range_comp, QuotientGroup.liftPeriodic_comp_mk,
        MonoidHom.coe_range, MonoidHom.coe_comp]
    exact hr ▸ isCompact_range
      (QuotientGroup.continuous_liftPeriodic (QuotientGroup.continuous_mk.comp hf) hq)
  have := isCompact_iff_compactSpace.1 hK
  let σ : ContRepresentation 𝕜 K V := .ofMonoidHom ((Units.coeHom _).comp K.subtype)
  obtain ⟨e, he⟩ := σ.exists_isUnitary_congr (Units.continuous_val.comp continuous_subtypeVal)
  refine ⟨e, (isUnitary_iff_norm_map _).2 fun g v ↦ ?_⟩
  -- `σ` is the inclusion of `K` in the operators by definition.
  have hσ : σ ⟨f g, g, rfl⟩ = π g := hfπ g
  rw [ContinuousLinearEquiv.congr_apply, ← hσ, ← ContinuousLinearEquiv.congr_apply, he.norm_map]

/-- **A matrix coefficient of a finite-dimensional continuous representation of a compact group is
a matrix coefficient of a unitary one**, on the same carrier and at suitably moved vectors.

Matrix coefficients depend only on the equivalence class of a representation
(`ContinuousLinearEquiv.matrixCoeff_congr_adjoint`), so the conjugate unitary model produced
by `ContRepresentation.exists_isUnitary_congr` produces every matrix coefficient of the
original. -/
theorem exists_isUnitary_matrixCoeff_eq (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (v w : V) :
    ∃ (ρ : ContRepresentation 𝕜 G V) (hρ : Continuous ρ), IsUnitary ρ ∧
      ∃ v' w' : V, matrixCoeff π hπ v w = matrixCoeff ρ hρ v' w' :=
  let ⟨e, he⟩ := exists_isUnitary_congr π hπ
  ⟨ContinuousLinearEquiv.congr e π, ContinuousLinearEquiv.continuous_congr e hπ, he, e v,
      ContinuousLinearMap.adjoint (e.symm : V →L[𝕜] V) w,
    (ContinuousLinearEquiv.matrixCoeff_congr_adjoint e (ContinuousLinearEquiv.continuous_congr e
        hπ) v w).symm⟩

end Unitarization

section EuclideanModel

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **A finite-dimensional continuous representation of a compact group on a normed space is
conjugate to a unitary representation on the standard model** `EuclideanSpace 𝕜 (Fin (dim V))`.

No inner product on `V` is needed. Since the transport is an equivalence of representations, this
brings the theory of unitary representations to bear on any property that is invariant under such
equivalences, the character being one (`ContinuousLinearEquiv.character_congr`). -/
theorem exists_isUnitary_congr_euclideanSpace (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ∃ e : V ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V)),
      IsUnitary (ContinuousLinearEquiv.congr e π) := by
  let f : V ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨e, he⟩ := exists_isUnitary_congr _ (ContinuousLinearEquiv.continuous_congr f hπ)
  exact ⟨f.trans e, by rwa [ContinuousLinearEquiv.congr_congr] at he⟩

end EuclideanModel

end ContRepresentation

/-- **The unitary model of an algebraic representation.** Let `ρ` be a finite-dimensional
representation with continuous matrix coefficients of a group `G` with a topology, and let `Z` be a
subgroup with `G ⧸ Z` compact whose elements act by scalars of absolute value one. Then `ρ` is
equivalent to a continuous unitary representation on `EuclideanSpace 𝕜 (Fin n)`, where `n = dim V`.
No topology on `V` is needed. -/
theorem Representation.exists_isUnitary_nonempty_equiv {𝕜 G V : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] (Z : Subgroup G)
    [CompactSpace (G ⧸ Z)] (ρ : Representation 𝕜 G V)
    (hρ : ∀ (φ : Module.Dual 𝕜 V) v, Continuous fun g ↦ φ (ρ g v))
    (h : ∀ z ∈ Z, ∃ c : 𝕜, ‖c‖ = 1 ∧ ∀ v, ρ z v = c • v) {n : ℕ} (hn : Module.finrank 𝕜 V = n) :
    ∃ π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)),
      Continuous π ∧ π.IsUnitary ∧ Nonempty (ρ.Equiv π.toRepresentation) := by
  let f : V ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    LinearEquiv.ofFinrankEq _ _ (hn.trans finrank_euclideanSpace_fin.symm)
  let σ := (ρ.transport f).toContRepresentation
  have hσ : Continuous σ := by
    refine continuous_clm_apply.2 fun w ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    simpa [σ] using hρ (LinearMap.proj i ∘ₗ (WithLp.linearEquiv 2 𝕜 _).toLinearMap ∘ₗ
      f.toLinearMap) (f.symm w)
  obtain ⟨e, he⟩ := σ.exists_isUnitary_congr_of_compactSpace_quotient Z hσ fun z hz ↦ by
    obtain ⟨c, hc, hcz⟩ := h z hz
    exact ⟨c, hc, fun v ↦ by simp [σ, hcz]⟩
  refine ⟨_, ContinuousLinearEquiv.continuous_congr e hσ, he,
    ⟨.mk (f.trans e.toLinearEquiv) fun g ↦ LinearMap.ext fun v ↦ ?_⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ContRepresentation.toRepresentation_apply,
    ContinuousLinearEquiv.congr_apply]
  simp [σ]

namespace TauCeti

section Representative

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- **The representative functions of a compact group are the matrix coefficients of its unitary
finite-dimensional continuous representations.** Restricting the representations allowed in the
definition of `TauCeti.IsRepresentative` to the unitary ones changes nothing.

The forward direction is unitarization; the reverse is the definition. Consequently the
representative ring `𝓡(G)`, whose uniform density in `C(G, 𝕜)` is the analytic core of the
Peter-Weyl theorem, is spanned by the matrix coefficients of unitary representations, which are
the ones Schur orthogonality applies to. -/
theorem isRepresentative_iff_exists_isUnitary {f : C(G, 𝕜)} :
    IsRepresentative f ↔ ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (hπ : Continuous π), ContRepresentation.IsUnitary π ∧
        ∃ v w : EuclideanSpace 𝕜 (Fin n), f = ContRepresentation.matrixCoeff π hπ v w := by
  rw [isRepresentative_iff]
  constructor
  · rintro ⟨n, π, hπ, v, w, rfl⟩
    obtain ⟨ρ, hρ, hunitary, v', w', hvw⟩ :=
      π.exists_isUnitary_matrixCoeff_eq hπ v w
    exact ⟨n, ρ, hρ, hunitary, v', w', hvw⟩
  · rintro ⟨n, π, hπ, -, v, w, rfl⟩
    exact ⟨n, π, hπ, v, w, rfl⟩

end Representative

end TauCeti
