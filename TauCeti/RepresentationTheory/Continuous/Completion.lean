/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.UnitarilyEquivalent
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# The completion of a continuous representation

Let `π` be a representation of a monoid `G` by continuous operators on a topological module `V`
with a uniform structure, for instance a normed space that need not be complete. Every `π g`
extends to the completion of `V`, and these extensions form a representation of `G`, the
*completion* of `π`. If `V` is an inner product space and `π` is unitary, then the completion is a
unitary representation on a Hilbert space. It is strongly continuous if `π` is, and it is the only
unitary representation on a Hilbert space that contains `π` as a dense subrepresentation.

## Main definitions

* `ContRepresentation.completion`: the completion of a continuous representation.
* `ContRepresentation.toCompletion`: the embedding of `π` into its completion, as an intertwining
  map.
* `ContIntertwiningMap.fromCompletion`: the extension to the completion of an intertwining map into
  a complete representation.

## Main results

* `ContRepresentation.isTopologicallyIrreducible_of_completion`: a representation on a Hausdorff
  space is topologically irreducible if its completion is.
* `ContRepresentation.IsUnitary.completion`: the completion of a unitary representation is
  unitary.
* `ContRepresentation.IsUnitary.continuous_completion_apply`: it is strongly continuous if the
  given representation is.
* `LinearIsometry.existsUnique_completion_equiv`: an equivariant isometry of `π` onto a dense
  subspace of a representation on a Banach space extends uniquely to an equivariant isometric
  isomorphism from the completion of `π`.
* `LinearIsometry.unitarilyEquivalent_completion`: if that space is a Hilbert space, the completion
  of `π` is unitarily equivalent to the representation on it.
* `ContRepresentation.unitarilyEquivalent_completion_subrepresentation`: a representation on a
  Hilbert space is the completion of its restriction to any dense invariant subspace.
-/

public section

noncomputable section

open UniformSpace
open scoped ContRepresentation

namespace ContRepresentation

section Uniform

variable {R G V W : Type*} [Ring R] [Monoid G]
  [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module R V]
  [UniformContinuousConstSMul R V]
  [AddCommGroup W] [UniformSpace W] [IsUniformAddGroup W] [Module R W]
  [UniformContinuousConstSMul R W] [CompleteSpace W] [T0Space W]

/-- The **completion** of a continuous representation `π` on `V`: every `g` acts on the completion
of `V` by the continuous extension of `π g`. -/
def completion (π : ContRepresentation R G V) : ContRepresentation R G (Completion V) :=
  .ofMonoidHom
    { toFun g := (π g).completion
      map_one' := ContinuousLinearMap.ext fun x ↦ by
        induction x using Completion.induction_on with
        | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) continuous_id
        | ih v => simp
      map_mul' g h := ContinuousLinearMap.ext fun x ↦ by
        induction x using Completion.induction_on with
        | hp =>
          exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
        | ih v => simp }

/-- Every `g` acts on the completion by the continuous extension of `π g`. -/
theorem completion_apply (π : ContRepresentation R G V) (g : G) :
    π.completion g = (π g).completion :=
  (rfl)

/-- On the image of `V` the completion of `π` acts as `π`. -/
@[simp]
theorem completion_apply_coe (π : ContRepresentation R G V) (g : G) (v : V) :
    π.completion g v = (π g v : V) := by
  rw [completion_apply, ContinuousLinearMap.completion_apply_coe]

/-- The completion of `π` is the only continuous representation on the completion of `V` that
extends `π`. -/
theorem eq_completion_of_apply_coe {π : ContRepresentation R G V}
    {σ : ContRepresentation R G (Completion V)} (h : ∀ g (v : V), σ g v = (π g v : V)) :
    σ = π.completion :=
  DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.coe_injective <| LinearMap.ext fun x ↦ by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    | ih v => simp [h]

/-- The embedding of a continuous representation into its completion. -/
def toCompletion (π : ContRepresentation R G V) : π →ⁱL π.completion where
  toContinuousLinearMap := Completion.toComplL
  isIntertwining' g := ContinuousLinearMap.ext fun v ↦ by simp

/-- The embedding into the completion sends `v` to its image in the completion. -/
@[simp]
theorem toCompletion_apply (π : ContRepresentation R G V) (v : V) : π.toCompletion v = v :=
  (rfl)

/-- The embedding of a representation on a Hausdorff space into its completion is injective. -/
theorem toCompletion_injective [T0Space V] (π : ContRepresentation R G V) :
    Function.Injective π.toCompletion :=
  Completion.coe_injective V

/-- The image of `π` in its completion is dense. -/
theorem denseRange_toCompletion (π : ContRepresentation R G V) : DenseRange π.toCompletion :=
  Completion.denseRange_coe

/-- A representation on a Hausdorff space is topologically irreducible if its completion is. -/
theorem isTopologicallyIrreducible_of_completion [T0Space V] {π : ContRepresentation R G V}
    (h : π.completion.IsTopologicallyIrreducible) : π.IsTopologicallyIrreducible := by
  rw [isTopologicallyIrreducible_iff_forall_closed_invariant] at h ⊢
  obtain ⟨_, h⟩ := h
  refine ⟨?_, fun S hS hSπ ↦ ?_⟩
  · by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    obtain ⟨x, hx⟩ := exists_ne (0 : Completion V)
    refine hx (Completion.induction_on x (isClosed_eq continuous_id continuous_const) fun v ↦ ?_)
    rw [Subsingleton.elim v 0, Completion.coe_zero]
  -- The closure in the completion of a closed invariant subspace `S` of `V` meets `V` in `S`.
  let S' := (S.map Completion.toComplL.toLinearMap).topologicalClosure
  have hS' (v : V) : (v : Completion V) ∈ S' ↔ v ∈ S := by
    have h := (Completion.isUniformInducing_coe V).isInducing.closure_eq_preimage_closure_image
      (S : Set V)
    rw [hS.closure_eq] at h
    simpa [S', ← SetLike.mem_coe] using (Set.ext_iff.1 h v).symm
  refine (h S' (Submodule.isClosed_topologicalClosure _) fun g x hx ↦ ?_).imp (fun h0 ↦ ?_)
    fun h1 ↦ ?_
  · refine map_mem_closure (π.completion g).continuous hx ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨π g v, hSπ g v hv, (completion_apply_coe π g v).symm⟩
  · refine (Submodule.eq_bot_iff _).2 fun v hv ↦ Completion.coe_injective V ?_
    rw [Completion.coe_zero]
    exact (Submodule.mem_bot R).1 (h0 ▸ (hS' v).2 hv)
  · exact eq_top_iff.2 fun v _ ↦ (hS' v).1 (h1 ▸ Submodule.mem_top)

variable {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}

/-- **The extension to the completion** of an intertwining map from `π` to a representation on a
complete space. -/
def _root_.ContIntertwiningMap.fromCompletion (f : π →ⁱL ρ) : π.completion →ⁱL ρ where
  toContinuousLinearMap := f.toContinuousLinearMap.fromCompletion
  isIntertwining' g := ContinuousLinearMap.ext fun x ↦ by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    | ih v => simp [f.isIntertwining]

/-- The extension of `f` to the completion agrees with `f` on the image of `π`. -/
@[simp]
theorem _root_.ContIntertwiningMap.fromCompletion_apply_coe (f : π →ⁱL ρ) (v : V) :
    f.fromCompletion (v : Completion V) = f v :=
  f.toContinuousLinearMap.fromCompletion_apply_coe v

/-- Two intertwining maps from the completion of `π` to a Hausdorff representation are equal if
they agree on the image of `π`. -/
@[ext]
theorem _root_.ContIntertwiningMap.completion_ext {U : Type*} [AddCommGroup U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [T2Space U] [Module R U] {σ : ContRepresentation R G U}
    {f f' : π.completion →ⁱL σ} (h : ∀ v : V, f v = f' v) : f = f' :=
  DFunLike.coe_injective <| Completion.ext f.toContinuousLinearMap.continuous
    f'.toContinuousLinearMap.continuous h

end Uniform

section NormedSpace

variable {𝕜 G V W : Type*} [NormedField 𝕜] [Monoid G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {π : ContRepresentation 𝕜 G V}
  {ρ : ContRepresentation 𝕜 G W}

/-- **The universal property of the completion for isometries.** An equivariant isometric embedding
`J` of `π` with dense image in a representation `ρ` on a Banach space extends uniquely to an
isometric isomorphism of the completion of `V` with that space, and the extension is equivariant. -/
theorem _root_.LinearIsometry.existsUnique_completion_equiv [CompleteSpace W] (J : V →ₗᵢ[𝕜] W)
    (hJ : DenseRange J) (hJρ : ∀ g v, J (π g v) = ρ g (J v)) :
    ∃! e : Completion V ≃ₗᵢ[𝕜] W, (∀ v : V, e v = J v) ∧
      ∀ g x, e (π.completion g x) = ρ g (e x) := by
  let e : Completion V ≃ₗᵢ[𝕜] W :=
    (LinearEquiv.refl 𝕜 V).extendOfIsometry Completion.toComplₗᵢ.toLinearMap J.toLinearMap
      Completion.denseRange_coe hJ fun v ↦ by simp
  have he (v : V) : e v = J v :=
    (LinearEquiv.refl 𝕜 V).extendOfIsometry_eq Completion.toComplₗᵢ.toLinearMap J.toLinearMap
      Completion.denseRange_coe hJ _ v
  refine ⟨e, ⟨he, fun g x ↦ ?_⟩, fun e' ⟨he', _⟩ ↦ LinearIsometryEquiv.coe_injective <|
    Completion.ext e'.continuous e.continuous fun v ↦ (he' v).trans (he v).symm⟩
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (e.continuous.comp (ContinuousLinearMap.continuous _))
      ((ContinuousLinearMap.continuous _).comp e.continuous)
  | ih v => rw [completion_apply_coe, he, he, hJρ]

end NormedSpace

section InnerProductSpace

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] {π : ContRepresentation 𝕜 G V}
  {ρ : ContRepresentation 𝕜 G W}

/-- The completion of a unitary representation is unitary. -/
protected theorem IsUnitary.completion (hπ : π.IsUnitary) : π.completion.IsUnitary :=
  (isUnitary_iff_norm_map _).2 fun g x ↦ by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (ContinuousLinearMap.continuous _).norm continuous_norm
    | ih v => simp [hπ.norm_map]

/-- The completion of a strongly continuous unitary representation is strongly continuous. -/
theorem IsUnitary.continuous_completion_apply [TopologicalSpace G] (hπ : π.IsUnitary)
    (hc : ∀ v, Continuous fun g ↦ π g v) (x : Completion V) :
    Continuous fun g ↦ π.completion g x :=
  ContinuousLinearMap.continuous_apply_of_dense (D := Set.range ((↑) : V → Completion V))
    (f := fun g ↦ π.completion g) Completion.denseRange_coe hπ.completion.norm_le_one
    (by
      rintro _ ⟨v, rfl⟩
      exact ((Completion.continuous_coe V).comp (hc v)).congr fun g ↦
        (completion_apply_coe π g v).symm) x

/-- A representation on a Hilbert space with a dense equivariant isometric image of `π` is
unitarily equivalent to the completion of `π`. -/
theorem _root_.LinearIsometry.unitarilyEquivalent_completion [CompleteSpace W] (J : V →ₗᵢ[𝕜] W)
    (hJ : DenseRange J) (hJρ : ∀ g v, J (π g v) = ρ g (J v)) :
    π.completion.UnitarilyEquivalent ρ := by
  obtain ⟨e, ⟨-, he⟩, -⟩ := J.existsUnique_completion_equiv hJ hJρ
  exact unitarilyEquivalent_iff.2 ⟨e, he⟩

/-- A representation on a Hilbert space is unitarily equivalent to the completion of its
restriction to any dense invariant subspace. -/
theorem unitarilyEquivalent_completion_subrepresentation [CompleteSpace V] {S : Submodule 𝕜 V}
    (hS : ∀ g, ∀ v ∈ S, π g v ∈ S) (hd : Dense (S : Set V)) :
    (π.subrepresentation S hS).completion.UnitarilyEquivalent π :=
  S.subtypeₗᵢ.unitarilyEquivalent_completion hd.denseRange_subtypeVal fun _ _ ↦ by simp

/-- A representation on a Hilbert space is unitarily equivalent to its completion. -/
theorem unitarilyEquivalent_completion_self [CompleteSpace V] (π : ContRepresentation 𝕜 G V) :
    π.completion.UnitarilyEquivalent π :=
  (LinearIsometry.id (R := 𝕜) (E := V)).unitarilyEquivalent_completion denseRange_id
    fun _ _ ↦ by simp

end InnerProductSpace

end ContRepresentation
