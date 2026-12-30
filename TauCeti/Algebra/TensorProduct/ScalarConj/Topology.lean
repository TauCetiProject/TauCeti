/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Galois
public import TauCeti.Algebra.TensorProduct.ScalarConj.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Topology.Algebra.Group.Perm

/-!
# The topology on the automorphism group of a scalar extension

Let `K` be a commutative `k`-algebra and `A` a `k`-algebra. The automorphism group
`K ⊗[k] A ≃ₐ[K] K ⊗[k] A` gets the topology of pointwise convergence, for the discrete topology on
`K ⊗[k] A`. It is a topological group, and it is discrete if `A` is an algebra of finite type. For
an integral field extension `L / k`, the group `Gal(L/k)` with the Krull topology acts on
`L ⊗[k] A ≃ₐ[L] L ⊗[k] A` continuously by conjugation. So these automorphism groups are
coefficients for the continuous nonabelian cohomology of the Galois group.

## Main definitions

* `AlgEquiv.scalarExtensionTopology`: the topology of pointwise convergence, a scoped instance. It
  is induced by the point topology `TauCeti.PointTopology.topology` on the endomorphisms.

## Main results

* `AlgEquiv.continuous_scalarExtension_iff_isLocallyConstant`: a map to the automorphism group is
  continuous if and only if its evaluations are locally constant.
* `AlgEquiv.isTopologicalGroup_scalarExtension`: the automorphism group is a topological group.
* `AlgEquiv.discreteTopology_scalarExtension_of_finiteType`: it is discrete for an algebra of finite
  type.
* `AlgEquiv.continuousSMul_scalarExtension`: the action by conjugation is continuous for an integral
  field extension.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5 and III.1.
-/

public section

open Topology
open scoped TensorProduct TauCeti.PointTopology

namespace AlgEquiv

section PointwiseConvergence

variable {k K A X : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K] [Semiring A]
  [Algebra k A] [TopologicalSpace X]

/-- The topology of pointwise convergence on the automorphism group of a scalar extension
`K ⊗[k] A`, for the discrete topology on `K ⊗[k] A`. -/
scoped instance scalarExtensionTopology : TopologicalSpace (K ⊗[k] A ≃ₐ[K] K ⊗[k] A) :=
  letI : TopologicalSpace (K ⊗[k] A) := ⊥
  .induced (fun e ↦ (e : K ⊗[k] A →ₐ[K] K ⊗[k] A)) TauCeti.PointTopology.topology

/-- A map to the automorphism group of a scalar extension is continuous if and only if its
evaluation at each element is locally constant. -/
theorem continuous_scalarExtension_iff_isLocallyConstant {c : X → K ⊗[k] A ≃ₐ[K] K ⊗[k] A} :
    Continuous c ↔ ∀ x, IsLocallyConstant fun t ↦ c t x := by
  let : TopologicalSpace (K ⊗[k] A) := ⊥
  have : DiscreteTopology (K ⊗[k] A) := ⟨rfl⟩
  simp only [IsLocallyConstant.iff_continuous]
  exact continuous_induced_rng.trans TauCeti.PointTopology.continuous_iff

/-- A continuous family of automorphisms of a scalar extension carries a locally constant family of
elements to a locally constant family. -/
theorem isLocallyConstant_scalarExtension_apply {c : X → K ⊗[k] A ≃ₐ[K] K ⊗[k] A}
    {f : X → K ⊗[k] A} (hc : Continuous c) (hf : IsLocallyConstant f) :
    IsLocallyConstant fun t ↦ c t (f t) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ ↦ by
    filter_upwards [hf.eventually_eq t₀, (continuous_scalarExtension_iff_isLocallyConstant.1 hc
      (f t₀)).eventually_eq t₀] with t h h'
    rw [h, h']

/-- The automorphism group of a scalar extension is a topological group. -/
scoped instance isTopologicalGroup_scalarExtension :
    IsTopologicalGroup (K ⊗[k] A ≃ₐ[K] K ⊗[k] A) := by
  let : TopologicalSpace (K ⊗[k] A) := ⊥
  have : DiscreteTopology (K ⊗[k] A) := ⟨rfl⟩
  -- The topology is induced from the topological group of the permutations of a discrete space.
  let f := MulAction.toPermHom (K ⊗[k] A ≃ₐ[K] K ⊗[k] A) (K ⊗[k] A)
  have hf : IsInducing f := by
    have h : (fun σ : Equiv.Perm (K ⊗[k] A) ↦ ⇑σ) ∘ f =
        (fun g : K ⊗[k] A →ₐ[K] K ⊗[k] A ↦ ⇑g) ∘ fun e : K ⊗[k] A ≃ₐ[K] K ⊗[k] A ↦ ↑e := by
      ext e x
      simp [f]
    rw [← Equiv.Perm.isEmbedding_coe.isInducing.of_comp_iff, h]
    exact TauCeti.PointTopology.isEmbedding_coeFn.isInducing.comp (.induced _)
  exact hf.isTopologicalGroup f

/-- The automorphism group of the scalar extension of an algebra of finite type is discrete. -/
scoped instance discreteTopology_scalarExtension_of_finiteType [Algebra.FiniteType k A] :
    DiscreteTopology (K ⊗[k] A ≃ₐ[K] K ⊗[k] A) := by
  let : TopologicalSpace (K ⊗[k] A) := ⊥
  have : DiscreteTopology (K ⊗[k] A) := ⟨rfl⟩
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  have h := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) (s : Set A) hs
  rw [Set.image_eq_range] at h
  have := s.finite_toSet.to_subtype
  have := (TauCeti.PointTopology.isEmbedding_eval_generators
    (R := K ⊗[k] A) h).discreteTopology
  exact .of_continuous_injective continuous_induced_dom coe_toAlgHom_injective

end PointwiseConvergence

/-- For an integral field extension `L / k`, the action of `Gal(L/k)` by conjugation on the
automorphism group of the scalar extension `L ⊗[k] A` is continuous. -/
scoped instance continuousSMul_scalarExtension {k L A : Type*} [Field k] [Field L] [Algebra k L]
    [Algebra.IsIntegral k L] [Semiring A] [Algebra k A] :
    ContinuousSMul Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A) where
  continuous_smul := continuous_scalarExtension_iff_isLocallyConstant.2 fun x ↦ by
    simp only [scalarConj_smul_apply]
    exact TauCeti.ScalarAut.isLocallyConstant_smul continuous_fst <|
      isLocallyConstant_scalarExtension_apply continuous_snd <|
        TauCeti.ScalarAut.isLocallyConstant_smul continuous_fst.inv (.const x)

end AlgEquiv
