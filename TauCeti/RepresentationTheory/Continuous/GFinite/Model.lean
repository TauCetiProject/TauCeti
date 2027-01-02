/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Continuity
import TauCeti.RepresentationTheory.Continuous.Transport
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Basic

/-!
# Finite-dimensional models of `G`-finite vectors

Let `π` be a representation of a topological monoid `G` on a Hausdorff topological vector space `E`
over a complete nontrivially normed field `k`, with continuous orbits `g ↦ π g v`. A `G`-finite
vector `v` of `π` lies in a finite-dimensional invariant subspace `S`. Choosing a basis identifies
`S` with `Fin n → k`, with the sup norm, and transports the restriction of `π` to a representation
`ρ` of `G` on `Fin n → k`, continuous in the operator norm since its orbits are continuous and the
space is finite-dimensional. The inclusion of `S` then becomes a continuous linear map
`T : (Fin n → k) →L[k] E` intertwining `ρ` with `π` that hits `v`
(`ContRepresentation.exists_model_of_isGFinite`).

This reduces statements about `G`-finite vectors of a representation on a general space, for
instance on a locally convex space with no norm, to statements about finite-dimensional normed
continuous representations, along an intertwiner.

When the representation space has no topology, continuity is asked of the matrix coefficients
`g ↦ f (ρ g v)` against the algebraic dual. A finite-dimensional representation of this kind is
transported by a basis to a continuous representation on `Fin n → k`
(`Representation.exists_equiv_contRepresentation_of_continuous`), and over `ℝ` or `ℂ` to one on a
Euclidean space (`Representation.exists_equiv_contRepresentation_euclideanSpace_of_continuous`).

## Main statements

* `ContRepresentation.exists_model_of_isGFinite`: every `G`-finite vector is the image `T x` of a
  vector of a continuous representation on `Fin n → k` along a continuous intertwiner `T`.
* `Representation.exists_equiv_contRepresentation_of_continuous`: a finite-dimensional
  representation with continuous matrix coefficients has an operator-norm continuous model on
  `Fin n → k`.
* `Representation.exists_equiv_contRepresentation_euclideanSpace_of_continuous`: over `ℝ` or `ℂ` it
  has one on a Euclidean space.
* `Subrepresentation.continuous_dual_apply_toRepresentation_of_finiteDimensional`: a
  finite-dimensional subrepresentation of a representation with continuous orbit maps has continuous
  matrix coefficients.
-/

public section

namespace Representation

variable {k G V : Type*} [Monoid G] [TopologicalSpace G] [AddCommGroup V]

/-- **A continuous coordinate model.** A finite-dimensional representation whose matrix coefficients
`g ↦ f (ρ g v)` are continuous is transported by a linear equivalence to an operator-norm continuous
representation on `Fin n → k`, with the sup norm. -/
theorem exists_equiv_contRepresentation_of_continuous [NontriviallyNormedField k]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    (hρ : ∀ (f : Module.Dual k V) (v : V), Continuous fun g ↦ f (ρ g v)) :
    ∃ (T : V ≃ₗ[k] (Fin (Module.finrank k V) → k))
      (π : ContRepresentation k G (Fin (Module.finrank k V) → k)),
      Continuous π ∧ ∀ g v, π g (T v) = T (ρ g v) := by
  let b := Module.finBasis k V
  let π := (TauCeti.ContinuousRep.ofMatrixCoeff (ρ.transport b.equivFun) fun f x ↦ by
    simpa only [transport_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
      hρ (f ∘ₗ b.equivFun.toLinearMap) (b.equivFun.symm x)).toContRepresentation
  have hπ (g : G) (x) : π g x = b.equivFun (ρ g (b.equivFun.symm x)) := by
    rw [TauCeti.ContinuousRep.toContRepresentation_apply, TauCeti.ContinuousRep.coe_ofMatrixCoeff,
      transport_apply]
  refine ⟨b.equivFun, π, ?_, fun g v ↦ by rw [hπ, LinearEquiv.symm_apply_apply]⟩
  refine TauCeti.continuous_pi_clm_iff_apply_single_one.2 fun i ↦ continuous_pi fun j ↦ ?_
  simpa only [hπ, Module.Basis.equivFun_apply, Module.Basis.coord_apply] using
    hρ (b.coord j) (b.equivFun.symm (Pi.single i 1))

/-- **A continuous Euclidean model.** A finite-dimensional representation over `ℝ` or `ℂ` whose
matrix coefficients `g ↦ f (ρ g v)` are continuous is transported by a linear equivalence to an
operator-norm continuous representation on a Euclidean space. -/
theorem exists_equiv_contRepresentation_euclideanSpace_of_continuous [RCLike k] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V)
    (hρ : ∀ (f : Module.Dual k V) (v : V), Continuous fun g ↦ f (ρ g v)) :
    ∃ (T : V ≃ₗ[k] EuclideanSpace k (Fin (Module.finrank k V)))
      (π : ContRepresentation k G (EuclideanSpace k (Fin (Module.finrank k V)))),
      Continuous π ∧ ∀ g v, π g (T v) = T (ρ g v) := by
  obtain ⟨T, π, hπ, hT⟩ := exists_equiv_contRepresentation_of_continuous ρ hρ
  let e := (EuclideanSpace.equiv (Fin (Module.finrank k V)) k).symm
  exact ⟨T.trans e.toLinearEquiv, e.congr π, e.continuous_congr hπ, fun g v ↦ by
    simp [hT]⟩

end Representation

/-- **Matrix coefficients on a finite-dimensional subrepresentation are continuous**, against the
algebraic dual, when the orbit maps `g ↦ ρ g v` into the ambient Hausdorff topological vector space
are. -/
theorem Subrepresentation.continuous_dual_apply_toRepresentation_of_finiteDimensional
    {k G E : Type*} [NontriviallyNormedField k] [CompleteSpace k] [Monoid G] [TopologicalSpace G]
    [AddCommGroup E] [Module k E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul k E] [T2Space E] {ρ : Representation k G E} (W : Subrepresentation ρ)
    [FiniteDimensional k W.toSubmodule] (hρ : ∀ v, Continuous fun g ↦ ρ g v)
    (f : Module.Dual k W.toSubmodule) (w : W.toSubmodule) :
    Continuous fun g ↦ f (W.toRepresentation g w) :=
  f.continuous_of_finiteDimensional.comp <| continuous_induced_rng.2 <| by
    simpa only [Function.comp_def, coe_toRepresentation_apply] using hρ w

namespace ContRepresentation

variable {k G E : Type*} [NontriviallyNormedField k] [CompleteSpace k] [Monoid G]
  [TopologicalSpace G] [AddCommGroup E] [Module k E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul k E] [T2Space E]

/-- **A `G`-finite vector comes from a finite-dimensional normed model.** For a representation `π`
with continuous orbits and a `G`-finite vector `v`, there is a continuous representation `ρ` on
`Fin n → k`, with the sup norm, and a continuous linear map `T` intertwining `ρ` with `π` such that
`v = T x` for some `x`. -/
theorem exists_model_of_isGFinite (π : ContRepresentation k G E)
    (hπ : ∀ v, Continuous fun g ↦ π g v) {v : E} (hv : π.toRepresentation.IsGFinite v) :
    ∃ (n : ℕ) (ρ : ContRepresentation k G (Fin n → k)) (_ : Continuous ρ)
      (T : (Fin n → k) →L[k] E), (∀ g x, T (ρ g x) = π g (T x)) ∧ ∃ x, T x = v := by
  obtain ⟨W, _, hvW⟩ := (π.toRepresentation.isGFinite_iff_exists_subrepresentation v).1 hv
  obtain ⟨e, ρ, hρ, he⟩ := W.toRepresentation.exists_equiv_contRepresentation_of_continuous <|
    W.continuous_dual_apply_toRepresentation_of_finiteDimensional <| by
      simpa only [toRepresentation_apply] using hπ
  refine ⟨_, ρ, hρ, W.toSubmodule.subtypeL.comp
    (e.symm.toContinuousLinearEquiv : _ →L[k] W.toSubmodule), fun g x ↦ ?_, e ⟨v, hvW⟩, by simp⟩
  obtain ⟨w, rfl⟩ := e.surjective x
  simp [he, ContRepresentation.toRepresentation_apply]

end ContRepresentation
