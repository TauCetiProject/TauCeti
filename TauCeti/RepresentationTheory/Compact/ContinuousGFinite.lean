/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Continuous locally finite representations

Let `G` be a monoid with a topology and `𝕜` be `ℝ` or `ℂ`. A representation `ρ` of `G` on a
`𝕜`-vector space `V` with no topology is _continuous and locally finite_ when the orbit of every
vector spans a finite-dimensional space and all matrix coefficients `g ↦ f (ρ g v)`, for `f` in the
algebraic dual, are continuous. The underlying `K`-representation of a compatible `(𝔤, K)`-module is
an example (`TauCeti.GKModule.IsCompatible.isContinuousGFinite`), as is every finite-dimensional
continuous representation.

Every vector is the image of a vector of a continuous representation on a Euclidean space along an
intertwiner, which reduces statements about `ρ` to finite-dimensional normed representations. For a
compact group `G`, such a representation is semisimple.

## Main definitions

* `Representation.IsContinuousGFinite`: the representation is continuous and locally finite.

## Main statements

* `Representation.IsContinuousGFinite.exists_model`: every vector comes from a continuous
  representation on a Euclidean space.
* `Representation.IsContinuousGFinite.isSemisimpleRepresentation`: complete reducibility for compact
  groups.

## References

* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

namespace Representation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [AddCommGroup V] [Module 𝕜 V]

/-- A representation on a vector space with no topology is **continuous and locally finite** when
every vector is `G`-finite and every matrix coefficient, against the algebraic dual, is
continuous. -/
structure IsContinuousGFinite (ρ : Representation 𝕜 G V) : Prop where
  /-- The orbit of every vector spans a finite-dimensional space. -/
  isGFinite (v : V) : ρ.IsGFinite v
  /-- The matrix coefficients are continuous. -/
  continuous_dual_apply (f : Module.Dual 𝕜 V) (v : V) : Continuous fun g ↦ f (ρ g v)

/-- A continuous representation on a finite-dimensional normed space is continuous and locally
finite. -/
theorem _root_.ContRepresentation.isContinuousGFinite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {π : ContRepresentation 𝕜 G E} (hπ : Continuous π) :
    π.toRepresentation.IsContinuousGFinite where
  isGFinite _ := .of_finiteDimensional _
  continuous_dual_apply f _ := f.continuous_of_finiteDimensional.comp
    (hπ.clm_apply continuous_const)

namespace IsContinuousGFinite

variable {ρ : Representation 𝕜 G V}

/-- A subrepresentation of a continuous locally finite representation is one. -/
theorem toRepresentation (hρ : ρ.IsContinuousGFinite) (S : Subrepresentation ρ) :
    S.toRepresentation.IsContinuousGFinite where
  isGFinite v := (S.isGFinite_toRepresentation_iff v).2 (hρ.isGFinite v)
  continuous_dual_apply f v := by
    -- Extend the functional `f` from the subspace to `V`.
    obtain ⟨F, hF⟩ := LinearMap.exists_extend f
    refine (hρ.continuous_dual_apply F v).congr fun g ↦ ?_
    rw [← hF, LinearMap.comp_apply, Submodule.subtype_apply,
      Subrepresentation.coe_toRepresentation_apply]

/-- **Every vector comes from a finite-dimensional model.** For every vector `v` there are a
continuous representation `π` on a Euclidean space and a linear map `T` intertwining `π` with `ρ`
whose range contains `v`. -/
theorem exists_model (hρ : ρ.IsContinuousGFinite) (v : V) :
    ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n))) (_ : Continuous π)
      (T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] V),
      (∀ g x, T (π g x) = ρ g (T x)) ∧ ∃ x, T x = v := by
  obtain ⟨S, _, hvS⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1 (hρ.isGFinite v)
  obtain ⟨T, π, hπ, hT⟩ := exists_equiv_contRepresentation_of_continuous S.toRepresentation
    (hρ.toRepresentation S).continuous_dual_apply
  refine ⟨_, π, hπ, S.toSubmodule.subtype ∘ₗ T.symm.toLinearMap, fun g x ↦ ?_,
    T ⟨v, hvS⟩, by simp⟩
  obtain ⟨y, rfl⟩ := T.surjective x
  simp [hT]

/-- **Complete reducibility.** A continuous locally finite representation of a compact group is
semisimple. -/
theorem isSemisimpleRepresentation {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {ρ : Representation 𝕜 G V}
    (hρ : ρ.IsContinuousGFinite) : ρ.IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_iSup_eq_top (σ := ρ.cyclicSubrepresentation)
    (fun v ↦ ?_) (eq_top_iff.2 fun v _ ↦
      Submodule.mem_iSup_of_mem v (ρ.mem_cyclicSubrepresentation_self v))
  have : FiniteDimensional 𝕜 (ρ.cyclicSubrepresentation v).toSubmodule := by
    rw [toSubmodule_cyclicSubrepresentation]
    exact (ρ.isGFinite_iff v).1 (hρ.isGFinite v)
  exact isSemisimpleRepresentation_of_continuous _ (hρ.toRepresentation _).continuous_dual_apply

end IsContinuousGFinite

end Representation
