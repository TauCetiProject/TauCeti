/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
import TauCeti.Analysis.Fredholm.Regularity

/-!
# The equivariant index on a dense space of regular vectors

Let `T : π →ⁱL ρ` be an equivariant Fredholm operator between representations on normed spaces `E`
and `F`, and let `P : A → B` be a linear map between vector spaces without topology, embedded in `E`
and `F` by injective linear maps `i : A → E` and `j : B → F` with `T (i a) = j (P a)`. Think of `T`
as an elliptic operator between Sobolev or `L²` spaces and of `P` as the same operator on smooth
sections. Suppose that `j` has dense range and that `T` is *regular*: `T x = j b` only when `x` is
in the range of `i`. Then `i` and `j` induce isomorphisms from the kernel and the cokernel of `P`
onto those of `T` (`LinearMap.kerEquivOfRegularity`, `LinearMap.cokerEquivOfRegularity`).

This file adds the group action. The actions on `E` and `F` are related to `A` and `B` through the
elements they move into each other: `a'` is `a` moved by `g` when `i a' = π g (i a)`, and similarly
in `B`. If `ρ` preserves the range of `j`, the isomorphisms above are equivariant, so that

* the kernel and the cokernel of `P` are finite-dimensional continuous representations of the group
  (`ContIntertwiningMap.exists_linearEquiv_ker_coker_of_regularity`);
* the equivariant index of `T` is `[ker P] - [coker P]`, for any finite-dimensional continuous
  representations modelling the two (`ContIntertwiningMap.equivariantIndex_eq_sub_of_regularity`);
* two equivariant Fredholm operators, on possibly unrelated normed spaces, which are regular
  realizations of the same equivariant `P : A → B` have the same equivariant index
  (`ContIntertwiningMap.equivariantIndex_eq_of_regularity`). In particular, if `P` is itself an
  equivariant Fredholm operator on normed spaces and `i` and `j` are equivariant, then `P` and `T`
  have the same equivariant index
  (`ContIntertwiningMap.equivariantIndex_eq_of_regularity_square`).

This is the equivariant form of `ContinuousLinearMap.IsFredholm.index_eq_of_regularity`. It is how
the equivariant index of an elliptic operator is seen not to depend on the norms used to define it.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the index of an elliptic operator on smooth sections and on Sobolev spaces).
-/

public section

open ContRepresentation TauCeti

namespace ContIntertwiningMap

universe u v

variable {𝕜 G A B : Type*} {E : Type u} {F : Type v}
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
  {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F} (T : π →ⁱL ρ)
  (hT : T.toContinuousLinearMap.IsFredholm) (hπ : ∀ v, Continuous fun g ↦ π g v)
  (hρ : ∀ w, Continuous fun g ↦ ρ g w) {P : A →ₗ[𝕜] B} {i : A →ₗ[𝕜] E} {j : B →ₗ[𝕜] F}

/-- **The equivariant index on regular vectors.** Let `T` be an equivariant Fredholm operator with
`T (i a) = j (P a)`, where `i` and `j` are injective and `j` has dense range, such that `T x = j b`
only when `x` is in the range of `i`, and let `ρ` preserve the range of `j`. If the kernel and the
cokernel of `P` are identified with finite-dimensional continuous representations `σ` and `σ'`,
compatibly with the actions of `π` and `ρ` read through `i` and `j`, then the equivariant index of
`T` is `[σ] - [σ']`. -/
theorem equivariantIndex_eq_sub_of_regularity (hcomm : ∀ a, T (i a) = j (P a))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x b, T x = j b → ∃ a, i a = x) (hB : ∀ g b, ∃ b', j b' = ρ g (j b))
    {W W' : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    [NormedAddCommGroup W'] [NormedSpace 𝕜 W'] [FiniteDimensional 𝕜 W']
    (σ : ContRepresentation 𝕜 G W) (σ' : ContRepresentation 𝕜 G W') (hσ : Continuous σ)
    (hσ' : Continuous σ') (e : LinearMap.ker P ≃ₗ[𝕜] W)
    (he : ∀ g (a a' : LinearMap.ker P), i a' = π g (i a) → e a' = σ g (e a))
    (e' : (B ⧸ LinearMap.range P) ≃ₗ[𝕜] W')
    (he' : ∀ g b b', j b' = ρ g (j b) →
      e' (Submodule.Quotient.mk b') = σ' g (e' (Submodule.Quotient.mk b))) :
    T.equivariantIndex hT hπ hρ =
      SplitK0.of (ContFDRep.ofContRepresentation σ hσ) -
        SplitK0.of (ContFDRep.ofContRepresentation σ' hσ') := by
  have hsup := hT.range_sup_range_eq_top hjd
  refine T.equivariantIndex_eq_sub_of_linearEquiv hT hπ hρ σ σ' hσ hσ'
    ((LinearMap.kerEquivOfRegularity hcomm hi hj hreg).symm.trans e) (fun g v ↦ ?_)
    ((LinearMap.cokerEquivOfRegularity hcomm hj hreg hsup).symm.trans e') (fun g y ↦ ?_)
  · obtain ⟨a, rfl⟩ := (LinearMap.kerEquivOfRegularity hcomm hi hj hreg).surjective v
    obtain ⟨a', ha'⟩ := (LinearMap.kerEquivOfRegularity hcomm hi hj hreg).surjective
      (T.kerRepresentation g (LinearMap.kerEquivOfRegularity hcomm hi hj hreg a))
    rw [← ha']
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    refine he g a a' ?_
    simpa using congrArg Subtype.val ha'
  · obtain ⟨y, rfl⟩ := (LinearMap.cokerEquivOfRegularity hcomm hj hreg hsup).surjective y
    induction y using Submodule.Quotient.induction_on with
    | H b =>
      obtain ⟨b', hb'⟩ := hB g b
      have hmk : T.cokerRepresentation g
          (LinearMap.cokerEquivOfRegularity hcomm hj hreg hsup (Submodule.Quotient.mk b)) =
          LinearMap.cokerEquivOfRegularity hcomm hj hreg hsup (Submodule.Quotient.mk b') := by
        simp only [LinearMap.cokerEquivOfRegularity_mk, cokerRepresentation_apply_mk, hb']
      simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hmk] using
        he' g b b' hb'

include hT hπ hρ in
/-- **The kernel and the cokernel on regular vectors are continuous representations.** Let `T` be an
equivariant Fredholm operator with `T (i a) = j (P a)`, where `i` and `j` are injective and `j` has
dense range, such that `T x = j b` only when `x` is in the range of `i`. Then the kernel and the
cokernel of `P` are linearly isomorphic to finite-dimensional continuous representations of `G`,
compatibly with the actions of `π` and `ρ` read through `i` and `j`. So the hypotheses of
`ContIntertwiningMap.equivariantIndex_eq_sub_of_regularity` on `σ` and `σ'` can always be met. -/
theorem exists_linearEquiv_ker_coker_of_regularity (hcomm : ∀ a, T (i a) = j (P a))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x b, T x = j b → ∃ a, i a = x) :
    (∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : NormedSpace 𝕜 K) (_ : FiniteDimensional 𝕜 K)
      (σ : ContRepresentation 𝕜 G K) (_ : Continuous σ) (e : LinearMap.ker P ≃ₗ[𝕜] K),
      ∀ g (a a' : LinearMap.ker P), i a' = π g (i a) → e a' = σ g (e a)) ∧
    ∃ (C : Type v) (_ : NormedAddCommGroup C) (_ : NormedSpace 𝕜 C) (_ : FiniteDimensional 𝕜 C)
      (σ' : ContRepresentation 𝕜 G C) (_ : Continuous σ') (e' : (B ⧸ LinearMap.range P) ≃ₗ[𝕜] C),
      ∀ g b b', j b' = ρ g (j b) →
        e' (Submodule.Quotient.mk b') = σ' g (e' (Submodule.Quotient.mk b)) := by
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  refine ⟨⟨_, inferInstance, inferInstance, inferInstance, T.kerRepresentation,
    T.continuous_kerRepresentation hπ, LinearMap.kerEquivOfRegularity hcomm hi hj hreg,
    fun g a a' h ↦ Subtype.ext ?_⟩, ⟨_, inferInstance, inferInstance, inferInstance,
    T.cokerRepresentation, T.continuous_cokerRepresentation hρ,
    LinearMap.cokerEquivOfRegularity hcomm hj hreg (hT.range_sup_range_eq_top hjd),
    fun g b b' h ↦ ?_⟩⟩
  · simpa using h
  · rw [LinearMap.cokerEquivOfRegularity_mk, LinearMap.cokerEquivOfRegularity_mk,
      cokerRepresentation_apply_mk, h]

/-- **The equivariant index depends only on the operator on regular vectors.** Let `T` and `T'` be
equivariant Fredholm operators, on possibly unrelated normed spaces, which both restrict to the same
linear map `P : A → B` along injective maps `i`, `j` and `i'`, `j'`, where `j` and `j'` have dense
range, and suppose that both are regular: `T x = j b` only when `x` is in the range of `i`, and
likewise for `T'`. If the representations induce the same action on `A` and on `B`, the latter being
preserved, then `T` and `T'` have the same equivariant index. -/
theorem equivariantIndex_eq_of_regularity {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {π' : ContRepresentation 𝕜 G E'}
    {ρ' : ContRepresentation 𝕜 G F'} (T' : π' →ⁱL ρ') (hT' : T'.toContinuousLinearMap.IsFredholm)
    (hπ' : ∀ v, Continuous fun g ↦ π' g v) (hρ' : ∀ w, Continuous fun g ↦ ρ' g w)
    {i' : A →ₗ[𝕜] E'} {j' : B →ₗ[𝕜] F'}
    (hcomm : ∀ a, T (i a) = j (P a)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hjd : DenseRange j) (hreg : ∀ x b, T x = j b → ∃ a, i a = x)
    (hcomm' : ∀ a, T' (i' a) = j' (P a)) (hi' : Function.Injective i') (hj' : Function.Injective j')
    (hjd' : DenseRange j') (hreg' : ∀ x b, T' x = j' b → ∃ a, i' a = x)
    (hB : ∀ g b, ∃ b', j b' = ρ g (j b))
    (hA : ∀ g a a', i a' = π g (i a) → i' a' = π' g (i' a))
    (hB' : ∀ g b b', j b' = ρ g (j b) → j' b' = ρ' g (j' b)) :
    T.equivariantIndex hT hπ hρ = T'.equivariantIndex hT' hπ' hρ' := by
  obtain ⟨⟨K, _, _, _, σ, hσ, e, he⟩, C, _, _, _, σ', hσ', e', he'⟩ :=
    T'.exists_linearEquiv_ker_coker_of_regularity hT' hπ' hρ' hcomm' hi' hj' hjd' hreg'
  rw [T.equivariantIndex_eq_sub_of_regularity hT hπ hρ hcomm hi hj hjd hreg hB σ σ' hσ hσ' e
      (fun g a a' h ↦ he g a a' (hA g a a' h)) e' fun g b b' h ↦ he' g b b' (hB' g b b' h),
    T'.equivariantIndex_eq_sub_of_regularity hT' hπ' hρ' hcomm' hi' hj' hjd' hreg'
      (fun g b ↦ (hB g b).imp (hB' g b)) σ σ' hσ hσ' e he e' he']

/-- **Regularity squares keep the equivariant index.** Let `T'` and `T` be equivariant Fredholm
operators with `T (i x) = j (T' x)`, where `i` and `j` are injective and equivariant and `j` has
dense range, such that `T x = j y` only has solutions in the range of `i`. Then `T'` and `T` have
the same equivariant index. This is `ContIntertwiningMap.equivariantIndex_eq_of_regularity` for
`P = T'`. -/
theorem equivariantIndex_eq_of_regularity_square {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {π' : ContRepresentation 𝕜 G E'}
    {ρ' : ContRepresentation 𝕜 G F'} {T : π →ⁱL ρ} {T' : π' →ⁱL ρ'}
    (hT : T.toContinuousLinearMap.IsFredholm) (hT' : T'.toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    (hπ' : ∀ v, Continuous fun g ↦ π' g v) (hρ' : ∀ w, Continuous fun g ↦ ρ' g w)
    {i : E' →L[𝕜] E} {j : F' →L[𝕜] F} (hcomm : ∀ x, T (i x) = j (T' x))
    (hiG : ∀ g x, i (π' g x) = π g (i x)) (hjG : ∀ g y, j (ρ' g y) = ρ g (j y))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, T x = j y → ∃ x', i x' = x) :
    T'.equivariantIndex hT' hπ' hρ' = T.equivariantIndex hT hπ hρ :=
  (T.equivariantIndex_eq_of_regularity hT hπ hρ T' hT' hπ' hρ'
    (P := T'.toContinuousLinearMap.toLinearMap) (i := i.toLinearMap) (j := j.toLinearMap)
    (i' := .id) (j' := .id) hcomm hi hj hjd hreg (fun _ ↦ rfl) Function.injective_id
    Function.injective_id Function.surjective_id.denseRange (fun x _ _ ↦ ⟨x, rfl⟩)
    (fun g y ↦ ⟨ρ' g y, hjG g y⟩) (fun g x _ h ↦ hi (h.trans (hiG g x).symm))
    fun g y _ h ↦ hj (h.trans (hjG g y).symm)).symm

end ContIntertwiningMap
