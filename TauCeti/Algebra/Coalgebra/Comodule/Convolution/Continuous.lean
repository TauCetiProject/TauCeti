/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Equivalence
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Finite topology on a coalgebra's convolution dual

The zero neighborhoods are the kernels of restriction to the actual finite-dimensional
subcoalgebras. The ground field and finite module carriers are discrete.

## References

* Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories* (AMS 2015), printed p.14,
  §1.10, equation (1.9) and Theorem 1.10.1.

This contribution was aided by Muse Spark, Codex, and Claude.
-/

public noncomputable section
open scoped TensorProduct Topology Pointwise
open CategoryTheory WithConv Filter Set
namespace TauCeti.Comodule
variable {k C : Type*} [Field k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
/-- The ambient field module is flat, deriving its additive inverses internally. -/
local instance : Module.Flat k C := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  infer_instance
/-- Every subcoalgebra over the field is flat. -/
local instance (D : Subcoalgebra k C) : Module.Flat k D.toSubmodule := by
  let : AddCommGroup D.toSubmodule := Module.addCommMonoidToAddCommGroup k
  infer_instance
/-- Every subcoalgebra over the field is free. -/
local instance (D : Subcoalgebra k C) : Module.Free k D.toSubmodule := by
  let : AddCommGroup D.toSubmodule := Module.addCommMonoidToAddCommGroup k
  infer_instance
/-- The ambient field module is free. -/
local instance : Module.Free k C := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  infer_instance
attribute [local instance] Subcoalgebra.coalgebra

/-- Restrict a convolution functional to the induced coalgebra on a subcoalgebra. -/
def dualRestriction (D : Subcoalgebra k C) :
    WithConv (Module.Dual k C) →ₐ[k] WithConv (Module.Dual k D.toSubmodule) :=
  D.subtypeCoalgHom.convPrecomp

/-- Restriction is ordinary evaluation on the included vector. -/
@[simp]
theorem dualRestriction_apply (D : Subcoalgebra k C) (f : WithConv (Module.Dual k C))
    (x : D.toSubmodule) : (dualRestriction D f).ofConv x = f.ofConv (x : C) := by
  change f.ofConv (D.subtypeCoalgHom x) = f.ofConv (x : C)
  rw [Subcoalgebra.subtypeCoalgHom_apply]

/-- Every functional on a subcoalgebra extends to the ambient coalgebra. -/
theorem dualRestriction_surjective (D : Subcoalgebra k C) :
    Function.Surjective (dualRestriction D) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  intro f
  refine ⟨toConv (Subspace.dualLift D.toSubmodule f.ofConv), ?_⟩
  apply WithConv.ext
  ext x
  simp only [dualRestriction_apply, Subspace.dualLift_of_subtype]

/-- The actual kernel of restriction, retaining the ambient convolution action. -/
def dualRestrictionKernel (D : Subcoalgebra k C) : Set (WithConv (Module.Dual k C)) :=
  {f | dualRestriction D f = 0}

/-- The restriction kernel is exactly the set of functionals annihilating the subcoalgebra. -/
@[simp]
theorem mem_dualRestrictionKernel (D : Subcoalgebra k C) (f : WithConv (Module.Dual k C)) :
    f ∈ dualRestrictionKernel D ↔ ∀ x : D.toSubmodule, f.ofConv (x : C) = 0 := by
  change dualRestriction D f = 0 ↔ _
  constructor
  · intro h x
    simpa only [dualRestriction_apply, WithConv.ofConv_zero, LinearMap.zero_apply] using
      congrArg (fun g => g.ofConv x) h
  · intro h
    apply WithConv.ext
    ext x
    simpa only [dualRestriction_apply, WithConv.ofConv_zero, LinearMap.zero_apply] using h x

/-- Increasing a subcoalgebra decreases its annihilator. -/
theorem dualRestrictionKernel_antitone {D E : Subcoalgebra k C} (h : D ≤ E) :
    dualRestrictionKernel E ⊆ dualRestrictionKernel D := by
  intro f hf
  rw [mem_dualRestrictionKernel] at hf ⊢
  intro x
  exact hf ⟨x, h x.property⟩

/-- Finite restriction kernels form a ring filter basis, with two-sided ideal operations. -/
@[instance_reducible]
def dualFiniteBasis : RingFilterBasis (WithConv (Module.Dual k C)) where
  sets := {U | ∃ D : Subcoalgebra k C, Module.Finite k D.toSubmodule ∧
    U = dualRestrictionKernel D}
  nonempty := ⟨dualRestrictionKernel ⊥, ⊥, by
    rw [Subcoalgebra.bot_toSubmodule]
    infer_instance, rfl⟩
  inter_sets := by
    rintro U W ⟨D, hD, rfl⟩ ⟨E, hE, rfl⟩
    refine ⟨dualRestrictionKernel (D ⊔ E), ⟨D ⊔ E, ?_, rfl⟩, ?_⟩
    · exact Subcoalgebra.mem_finiteSubcoalgebras.mp
        (Subcoalgebra.sup_mem_finiteSubcoalgebras
          (Subcoalgebra.mem_finiteSubcoalgebras.mpr hD)
          (Subcoalgebra.mem_finiteSubcoalgebras.mpr hE))
    · exact fun f hf => ⟨dualRestrictionKernel_antitone le_sup_left hf,
        dualRestrictionKernel_antitone le_sup_right hf⟩
  zero' := by
    rintro U ⟨D, _, rfl⟩
    exact map_zero (dualRestriction D)
  add' := by
    rintro U ⟨D, hD, rfl⟩
    refine ⟨dualRestrictionKernel D, ⟨D, hD, rfl⟩, ?_⟩
    rintro _ ⟨f, hf, g, hg, rfl⟩
    change dualRestriction D (f + g) = 0
    rw [map_add, hf, hg, add_zero]
  neg' := by
    rintro U ⟨D, hD, rfl⟩
    refine ⟨dualRestrictionKernel D, ⟨D, hD, rfl⟩, ?_⟩
    intro f hf
    change dualRestriction D (-f) = 0
    rw [map_neg, hf, neg_zero]
  conj' := by
    rintro f U ⟨D, hD, rfl⟩
    refine ⟨dualRestrictionKernel D, ⟨D, hD, rfl⟩, ?_⟩
    intro g hg
    simpa only [mem_preimage, add_neg_cancel_comm] using hg
  mul' := by
    rintro U ⟨D, hD, rfl⟩
    refine ⟨dualRestrictionKernel D, ⟨D, hD, rfl⟩, ?_⟩
    rintro _ ⟨f, hf, g, _, rfl⟩
    change dualRestriction D (f * g) = 0
    rw [map_mul, hf, zero_mul]
  mul_left' := by
    rintro f U ⟨D, hD, rfl⟩
    refine ⟨dualRestrictionKernel D, ⟨D, hD, rfl⟩, ?_⟩
    intro g hg
    change dualRestriction D (f * g) = 0
    rw [map_mul, hg, mul_zero]
  mul_right' := by
    rintro f U ⟨D, hD, rfl⟩
    refine ⟨dualRestrictionKernel D, ⟨D, hD, rfl⟩, ?_⟩
    intro g hg
    change dualRestriction D (g * f) = 0
    rw [map_mul, hg, zero_mul]

/-- The topology constructed from finite-dimensional restriction kernels. -/
@[instance_reducible]
def dualFiniteTopology : TopologicalSpace (WithConv (Module.Dual k C)) :=
  dualFiniteBasis.topology

/-- The finite topology is a ring topology even for a noncocommutative coalgebra. -/
theorem dualFiniteTopology_isTopologicalRing :
    @IsTopologicalRing (WithConv (Module.Dual k C)) dualFiniteTopology _ :=
  RingFilterBasis.isTopologicalRing dualFiniteBasis

/-- The zero-neighborhood basis is indexed by the actual finite-dimensional subcoalgebras. -/
theorem dualFiniteTopology_hasBasis :
    (@nhds (WithConv (Module.Dual k C)) dualFiniteTopology 0).HasBasis
      (fun D : Subcoalgebra k C => Module.Finite k D.toSubmodule) dualRestrictionKernel := by
  apply dualFiniteBasis.toAddGroupFilterBasis.nhds_zero_hasBasis.to_hasBasis
  · rintro U ⟨D, hD, rfl⟩
    exact ⟨D, hD, subset_rfl⟩
  · intro D hD
    exact ⟨dualRestrictionKernel D, ⟨D, hD, rfl⟩, subset_rfl⟩

/-- The pointwise topology induced by evaluation in the ground semiring. -/
@[instance_reducible]
def dualPointwiseTopology {k C : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C]
    [TopologicalSpace k] : TopologicalSpace (WithConv (Module.Dual k C)) :=
  WeakBilin.instTopologicalSpace (WithConv.linearEquiv k (Module.Dual k C)).toLinearMap

section Pointwise
variable [TopologicalSpace k] [DiscreteTopology k]
/-- Use the pointwise topology for the local comparison with finite kernels. -/
local instance : TopologicalSpace (WithConv (Module.Dual k C)) := dualPointwiseTopology
local instance : ((WithConv.linearEquiv k (Module.Dual k C)).toLinearMap).IsWeak := ⟨rfl⟩

/-- Point evaluation is continuous for the pointwise topology. -/
@[fun_prop]
theorem dualPointwiseTopology_continuous_eval {k C : Type*} [CommSemiring k]
    [AddCommMonoid C] [Module k C] [TopologicalSpace k] (c : C) :
    @Continuous (WithConv (Module.Dual k C)) k dualPointwiseTopology _
      (fun f : WithConv (Module.Dual k C) => f.ofConv c) := by
  let : TopologicalSpace (WithConv (Module.Dual k C)) := dualPointwiseTopology
  let : ((WithConv.linearEquiv k (Module.Dual k C)).toLinearMap).IsWeak := ⟨rfl⟩
  exact LinearMap.IsWeak.continuous_eval
    (WithConv.linearEquiv k (Module.Dual k C)).toLinearMap c

/-- Every finite restriction kernel is open in the pointwise topology. -/
theorem dualRestrictionKernel_isOpen (D : Subcoalgebra k C) [Module.Finite k D.toSubmodule] :
    IsOpen (dualRestrictionKernel D) := by
  let : AddCommGroup D.toSubmodule := Module.addCommMonoidToAddCommGroup k
  let b := Module.finBasis k D.toSubmodule
  have hker : dualRestrictionKernel D =
      ⋂ i, {f : WithConv (Module.Dual k C) | f.ofConv (b i : C) = 0} := by
    ext f
    simp only [mem_dualRestrictionKernel, mem_iInter, mem_ofPred_eq]
    constructor
    · exact fun h i => h (b i)
    · intro h x
      have hf : f.ofConv.comp D.toSubmodule.subtype = 0 := b.ext fun i => h i
      exact LinearMap.congr_fun hf x
  rw [hker]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_discrete ({0} : Set k)).preimage
    (dualPointwiseTopology_continuous_eval (b i : C))
end Pointwise

section FiniteEvaluation
variable [TopologicalSpace k] [DiscreteTopology k]
/-- Use the finite topology for the local evaluation continuity proof. -/
local instance : TopologicalSpace (WithConv (Module.Dual k C)) := dualFiniteTopology
local instance : IsTopologicalRing (WithConv (Module.Dual k C)) :=
  dualFiniteTopology_isTopologicalRing

/-- Point evaluation is continuous for the topology defined by finite restriction kernels. -/
@[fun_prop]
theorem dualFiniteTopology_continuous_eval (c : C) :
    Continuous (fun f : WithConv (Module.Dual k C) => f.ofConv c) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  let e := (WithConv.linearEquiv k (Module.Dual k C)).toLinearMap.flip c
  apply continuous_of_tendsto_nhds_zero e
  rw [nhds_discrete k, tendsto_pure]
  obtain ⟨D, hD, hcD⟩ := Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := k) c
  apply mem_of_superset (dualFiniteTopology_hasBasis.mem_of_mem hD)
  intro f hf
  exact (mem_dualRestrictionKernel D f).mp hf ⟨c, hcD⟩
end FiniteEvaluation

section Comparison
variable [TopologicalSpace k] [DiscreteTopology k]

/-- The finite-subcoalgebra topology agrees with pointwise evaluation over the discrete field. -/
theorem dualFiniteTopology_eq_pointwise :
    (dualFiniteTopology : TopologicalSpace (WithConv (Module.Dual k C))) =
      dualPointwiseTopology := by
  let B := (WithConv.linearEquiv k (Module.Dual k C)).toLinearMap
  have hFinite : @IsTopologicalAddGroup (WithConv (Module.Dual k C)) dualFiniteTopology _ := by
    let : TopologicalSpace (WithConv (Module.Dual k C)) := dualFiniteTopology
    let : IsTopologicalRing (WithConv (Module.Dual k C)) := dualFiniteTopology_isTopologicalRing
    infer_instance
  have hPoint : @IsTopologicalAddGroup (WithConv (Module.Dual k C)) dualPointwiseTopology _ := by
    let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
    let : TopologicalSpace (WithConv (Module.Dual k C)) := dualPointwiseTopology
    let : B.IsWeak := ⟨rfl⟩
    exact LinearMap.IsWeak.isTopologicalAddGroup B
  apply hFinite.ext hPoint
  apply le_antisymm
  · have hf : @Continuous (WithConv (Module.Dual k C)) (WithConv (Module.Dual k C))
        dualFiniteTopology dualPointwiseTopology id := by
      let : TopologicalSpace (WithConv (Module.Dual k C)) := dualFiniteTopology
      change @Continuous (WithConv (Module.Dual k C)) (WithConv (Module.Dual k C))
        dualFiniteTopology (TopologicalSpace.induced
          (fun f : WithConv (Module.Dual k C) => fun c : C => f.ofConv c)
          Pi.topologicalSpace) id
      apply continuous_induced_rng.mpr
      exact continuous_pi fun c => dualFiniteTopology_continuous_eval c
    simpa only [Filter.Tendsto, Filter.map_id, id_eq] using
      @Continuous.tendsto _ _ dualFiniteTopology dualPointwiseTopology id hf 0
  · have hb : @Tendsto (WithConv (Module.Dual k C)) (WithConv (Module.Dual k C)) id
        (@nhds _ dualPointwiseTopology 0) (@nhds _ dualFiniteTopology 0) := by
      let : TopologicalSpace (WithConv (Module.Dual k C)) := dualPointwiseTopology
      apply dualFiniteTopology_hasBasis.tendsto_right_iff.mpr
      intro D hD
      let : Module.Finite k D.toSubmodule := hD
      exact (dualRestrictionKernel_isOpen D).mem_nhds (by
        rw [mem_dualRestrictionKernel]
        intro _x
        simp)
    simpa only [Filter.Tendsto, Filter.map_id, id_eq] using hb

/-- Functionals are separated by point evaluation, so the finite topology is Hausdorff. -/
theorem dualFiniteTopology_t2Space :
    @T2Space (WithConv (Module.Dual k C)) dualFiniteTopology := by
  rw [dualFiniteTopology_eq_pointwise]
  let : TopologicalSpace (WithConv (Module.Dual k C)) := dualPointwiseTopology
  let B := (WithConv.linearEquiv k (Module.Dual k C)).toLinearMap
  let : B.IsWeak := ⟨rfl⟩
  exact (LinearMap.IsWeak.isEmbedding (B := B)
    (WithConv.linearEquiv k (Module.Dual k C)).injective).t2Space
end Comparison

/-- Restriction to a finite subcoalgebra is continuous when its dual is discrete. -/
theorem dualRestriction_continuous (D : Subcoalgebra k C) [Module.Finite k D.toSubmodule] :
    @Continuous (WithConv (Module.Dual k C)) (WithConv (Module.Dual k D.toSubmodule))
      dualFiniteTopology ⊥ (dualRestriction D) := by
  let : TopologicalSpace (WithConv (Module.Dual k C)) := dualFiniteTopology
  let : IsTopologicalRing (WithConv (Module.Dual k C)) := dualFiniteTopology_isTopologicalRing
  let : TopologicalSpace (WithConv (Module.Dual k D.toSubmodule)) := ⊥
  let : DiscreteTopology (WithConv (Module.Dual k D.toSubmodule)) := ⟨rfl⟩
  apply continuous_of_tendsto_nhds_zero (dualRestriction D)
  rw [nhds_discrete (WithConv (Module.Dual k D.toSubmodule)), tendsto_pure]
  exact dualFiniteTopology_hasBasis.mem_of_mem (inferInstance : Module.Finite k D.toSubmodule)

section Actions
variable {M : Type*} [AddCommMonoid M] [Module k M]
/-- Derive the endomorphism ring from the field module, including its additive inverses. -/
local instance : Ring (Module.End k M) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  infer_instance
/-- Derive the ground-field algebra of endomorphisms. -/
local instance : Algebra k (Module.End k M) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  infer_instance
/-- Derive freeness of the carrier over the field. -/
local instance : Module.Free k M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  infer_instance
/-- Derive flatness of the carrier over the field. -/
local instance : Module.Flat k M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  infer_instance
/-- Continuity of the left dual action on the discrete underlying vector space. -/
def IsContinuousConvolutionAction
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M) : Prop :=
  let : TopologicalSpace (WithConv (Module.Dual k C)) := dualFiniteTopology
  let : TopologicalSpace M := ⊥
  Continuous (fun p : WithConv (Module.Dual k C) × M => ρ p.1 p.2)

/-- An action descends through the actual restriction algebra whenever it kills its kernel. -/
def finiteRestrictionAction (D : Subcoalgebra k C)
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M)
    (hρ : ∀ f ∈ dualRestrictionKernel D, ρ f = 0) :
    WithConv (Module.Dual k D.toSubmodule) →ₐ[k] Module.End k M := by
  let F := (dualRestriction D).toRingHom
  have hker : F.ker ≤ ρ.toRingHom.ker := fun f hf => hρ f hf
  let σ := F.liftOfSurjective (dualRestriction_surjective D) ⟨ρ.toRingHom, hker⟩
  refine { σ with commutes' := ?_ }
  intro r
  have h := RingHom.liftOfSurjective_comp_apply F (dualRestriction_surjective D)
    ⟨ρ.toRingHom, hker⟩ (algebraMap k (WithConv (Module.Dual k C)) r)
  change σ (algebraMap k (WithConv (Module.Dual k D.toSubmodule)) r) = _
  rw [← (dualRestriction D).commutes r]
  exact h.trans (ρ.commutes r)

/-- The descended action agrees on every ambient functional, not merely selected lifts. -/
@[simp]
theorem finiteRestrictionAction_restrict (D : Subcoalgebra k C)
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M)
    (hρ : ∀ f ∈ dualRestrictionKernel D, ρ f = 0) (f : WithConv (Module.Dual k C)) :
    finiteRestrictionAction D ρ hρ (dualRestriction D f) = ρ f := by
  dsimp [finiteRestrictionAction]
  exact RingHom.liftOfSurjective_comp_apply _ _ _ f

/-- The factorization is an equality of algebra homomorphisms. -/
theorem finiteRestrictionAction_comp (D : Subcoalgebra k C)
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M)
    (hρ : ∀ f ∈ dualRestrictionKernel D, ρ f = 0) :
    (finiteRestrictionAction D ρ hρ).comp (dualRestriction D) = ρ := by
  ext f m
  rw [AlgHom.comp_apply, finiteRestrictionAction_restrict]

/-- Joint continuity reduces to continuity at each vector because the carrier is discrete. -/
theorem isContinuousConvolutionAction_iff_vectors
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M) :
    IsContinuousConvolutionAction ρ ↔ ∀ m : M,
      @Continuous (WithConv (Module.Dual k C)) M dualFiniteTopology ⊥ (fun f => ρ f m) := by
  let : TopologicalSpace (WithConv (Module.Dual k C)) := dualFiniteTopology
  let : TopologicalSpace M := ⊥
  let : DiscreteTopology M := ⟨rfl⟩
  exact continuous_prod_of_discrete_right

/-- A factorization through one finite restriction quotient makes the action continuous. -/
theorem isContinuousConvolutionAction_of_factorization (D : Subcoalgebra k C)
    [Module.Finite k D.toSubmodule]
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M)
    (σ : WithConv (Module.Dual k D.toSubmodule) →ₐ[k] Module.End k M)
    (hσ : σ.comp (dualRestriction D) = ρ) : IsContinuousConvolutionAction ρ := by
  rw [isContinuousConvolutionAction_iff_vectors]
  intro m
  let : TopologicalSpace (WithConv (Module.Dual k C)) := dualFiniteTopology
  let : TopologicalSpace (WithConv (Module.Dual k D.toSubmodule)) := ⊥
  let : DiscreteTopology (WithConv (Module.Dual k D.toSubmodule)) := ⟨rfl⟩
  let : TopologicalSpace M := ⊥
  have h : Continuous (fun f : WithConv (Module.Dual k D.toSubmodule) => σ f m) :=
    continuous_of_discreteTopology
  have heq : (fun f : WithConv (Module.Dual k C) => ρ f m) =
      (fun f => σ f m) ∘ dualRestriction D := by
    funext f
    exact congrArg (fun g : WithConv (Module.Dual k C) →ₐ[k] Module.End k M => g f m) hσ.symm
  rw [heq]
  exact h.comp (dualRestriction_continuous D)
/-- Continuity on a finite-dimensional carrier kills one actual finite restriction kernel. -/
theorem exists_finite_kernel_of_continuous [Module.Finite k M]
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M)
    (hρ : IsContinuousConvolutionAction ρ) :
    ∃ D : Subcoalgebra k C, Module.Finite k D.toSubmodule ∧
      ∀ f ∈ dualRestrictionKernel D, ρ f = 0 := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  classical
  let : TopologicalSpace (WithConv (Module.Dual k C)) := dualFiniteTopology
  let : TopologicalSpace M := ⊥
  let : DiscreteTopology M := ⟨rfl⟩
  let b := Module.finBasis k M
  have hvec := (isContinuousConvolutionAction_iff_vectors ρ).mp hρ
  have hker : ∀ i, ∃ D : Subcoalgebra k C, Module.Finite k D.toSubmodule ∧
      dualRestrictionKernel D ⊆ {f | ρ f (b i) = 0} := by
    intro i
    have hi := (hvec (b i)).tendsto 0
    rw [nhds_discrete M, tendsto_pure] at hi
    apply dualFiniteTopology_hasBasis.mem_iff.mp
    simpa only [map_zero, LinearMap.zero_apply, Filter.Eventually] using hi
  choose D hD hkill using hker
  let E := Finset.univ.sup D
  refine ⟨E, Subcoalgebra.finset_sup_finite Finset.univ D (fun i _ => hD i), ?_⟩
  intro f hf
  apply b.ext
  intro i
  exact hkill i (dualRestrictionKernel_antitone (Finset.le_sup (Finset.mem_univ i)) hf)

/-- A continuous finite-dimensional left action factors through one finite restriction algebra. -/
theorem isContinuousConvolutionAction_iff_factorization [Module.Finite k M]
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M) :
    IsContinuousConvolutionAction ρ ↔ ∃ D : Subcoalgebra k C,
      Module.Finite k D.toSubmodule ∧
      ∃ σ : WithConv (Module.Dual k D.toSubmodule) →ₐ[k] Module.End k M,
        σ.comp (dualRestriction D) = ρ := by
  constructor
  · intro hρ
    obtain ⟨D, hD, hker⟩ := exists_finite_kernel_of_continuous ρ hρ
    exact ⟨D, hD, finiteRestrictionAction D ρ hker, finiteRestrictionAction_comp D ρ hker⟩
  · rintro ⟨D, hD, σ, hσ⟩
    let : Module.Finite k D.toSubmodule := hD
    exact isContinuousConvolutionAction_of_factorization D ρ σ hσ
/-- Reconstruct using the finite dual equivalence and then the actual subcoalgebra inclusion. -/
@[implicit_reducible]
def ofFiniteRestriction (D : Subcoalgebra k C) [Module.Finite k D.toSubmodule]
    (σ : WithConv (Module.Dual k D.toSubmodule) →ₐ[k] Module.End k M) : Comodule k C M :=
  let : Comodule k D.toSubmodule M := ofConvolutionAction σ
  Corestrict D.subtypeCoalgHom

/-- Every ambient contraction of the reconstructed coaction is the restricted dual action. -/
theorem tensorComponent_ofFiniteRestriction (D : Subcoalgebra k C)
    [Module.Finite k D.toSubmodule]
    (σ : WithConv (Module.Dual k D.toSubmodule) →ₐ[k] Module.End k M)
    (f : WithConv (Module.Dual k C)) (m : M) :
    LinearMap.tensorComponent f.ofConv ((ofFiniteRestriction D σ).coact m) =
      σ (dualRestriction D f) m := by
  let : Comodule k D.toSubmodule M := ofConvolutionAction σ
  change LinearMap.tensorComponent f.ofConv
    (TensorProduct.map LinearMap.id D.subtypeCoalgHom.toLinearMap
      ((ofConvolutionAction σ).coact m)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  have hφ : f.ofConv.comp D.subtypeCoalgHom.toLinearMap = (dualRestriction D f).ofConv := by
    ext x
    rw [LinearMap.comp_apply]
    change f.ofConv (D.subtypeCoalgHom x) = _
    rw [Subcoalgebra.subtypeCoalgHom_apply]
    exact (dualRestriction_apply D f x).symm
  rw [hφ, tensorComponent_ofConvolutionAction, WithConv.toConv_ofConv]

/-- Reconstruction recovers the entire ambient algebra action. -/
@[simp]
theorem convolutionAction_ofFiniteRestriction (D : Subcoalgebra k C)
    [Module.Finite k D.toSubmodule]
    (σ : WithConv (Module.Dual k D.toSubmodule) →ₐ[k] Module.End k M) :
    (letI := ofFiniteRestriction D σ; convolutionAction (R := k) (C := C) (M := M)) =
      σ.comp (dualRestriction D) := by
  let : Comodule k C M := ofFiniteRestriction D σ
  ext f m
  rw [convolutionAction_apply, tensorComponent_ofFiniteRestriction, AlgHom.comp_apply]

/-- Reconstruction is independent of the chosen finite restriction quotient. -/
theorem ofFiniteRestriction_eq {D E : Subcoalgebra k C}
    [Module.Finite k D.toSubmodule] [Module.Finite k E.toSubmodule]
    (σ : WithConv (Module.Dual k D.toSubmodule) →ₐ[k] Module.End k M)
    (τ : WithConv (Module.Dual k E.toSubmodule) →ₐ[k] Module.End k M)
    (h : σ.comp (dualRestriction D) = τ.comp (dualRestriction E)) :
    ofFiniteRestriction D σ = ofFiniteRestriction E τ := by
  apply Comodule.ext
  ext m
  apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
  intro φ
  rw [tensorComponent_ofFiniteRestriction D σ (toConv φ),
    tensorComponent_ofFiniteRestriction E τ (toConv φ)]
  exact congrArg (fun g : WithConv (Module.Dual k C) →ₐ[k] Module.End k M => g (toConv φ) m) h
/-- The dual action of any comodule is continuous on its discrete carrier. -/
theorem convolutionAction_isContinuous [Comodule k C M] :
    IsContinuousConvolutionAction (convolutionAction (R := k) (C := C) (M := M)) := by
  let : TopologicalSpace (WithConv (Module.Dual k C)) := dualFiniteTopology
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  let : TopologicalSpace M := ⊥
  let : DiscreteTopology M := ⟨rfl⟩
  rw [isContinuousConvolutionAction_iff_vectors]
  intro m
  have ht (t : M ⊗[k] C) :
      Continuous (fun f : WithConv (Module.Dual k C) => LinearMap.tensorComponent f.ofConv t) := by
    induction t using TensorProduct.inductionOn with
    | tmul m c =>
      have he : Continuous (fun f : WithConv (Module.Dual k C) => f.ofConv c) := by
        with_unfolding_all exact dualFiniteTopology_continuous_eval c
      simp only [LinearMap.tensorComponent_tmul]
      with_unfolding_all exact
        (continuous_of_discreteTopology : Continuous (fun r : k => r • m)).comp he
    | add t u ht hu =>
      simp only [map_add]
      with_unfolding_all exact ht.add hu
  simpa only [convolutionAction_apply] using ht (coact (R := k) (C := C) m)

/-- A finite factorization of a comodule's dual action reconstructs that actual coaction. -/
theorem ofFiniteRestriction_convolutionAction [σM : Comodule k C M]
    (D : Subcoalgebra k C) [Module.Finite k D.toSubmodule]
    (σ : WithConv (Module.Dual k D.toSubmodule) →ₐ[k] Module.End k M)
    (hσ : σ.comp (dualRestriction D) = convolutionAction (R := k) (C := C) (M := M)) :
    ofFiniteRestriction D σ = σM := by
  apply Comodule.ext
  ext m
  apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
  intro φ
  rw [tensorComponent_ofFiniteRestriction D σ (toConv φ)]
  exact (congrArg (fun g : WithConv (Module.Dual k C) →ₐ[k] Module.End k M => g (toConv φ) m)
    hσ).trans (convolutionAction_apply (toConv φ) m)
/-- Reconstruct a continuous finite-dimensional action through an actual finite restriction. -/
@[implicit_reducible]
def ofContinuousAction [Module.Finite k M]
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M)
    (hρ : IsContinuousConvolutionAction ρ) : Comodule k C M := by
  classical
  let h := exists_finite_kernel_of_continuous ρ hρ
  let D := Classical.choose h
  let : Module.Finite k D.toSubmodule := (Classical.choose_spec h).1
  exact ofFiniteRestriction D (finiteRestrictionAction D ρ (Classical.choose_spec h).2)

/-- Reconstruction recovers every contraction, independently of its internal finite choice. -/
theorem tensorComponent_ofContinuousAction [Module.Finite k M]
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M)
    (hρ : IsContinuousConvolutionAction ρ) (f : WithConv (Module.Dual k C)) (m : M) :
    LinearMap.tensorComponent f.ofConv ((ofContinuousAction ρ hρ).coact m) = ρ f m := by
  classical
  rw [tensorComponent_ofFiniteRestriction, finiteRestrictionAction_restrict]

/-- The action round trip is equality of the full algebra action. -/
theorem convolutionAction_ofContinuousAction [Module.Finite k M]
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M)
    (hρ : IsContinuousConvolutionAction ρ) :
    (letI := ofContinuousAction ρ hρ; convolutionAction (R := k) (C := C) (M := M)) = ρ := by
  let : Comodule k C M := ofContinuousAction ρ hρ
  ext f m
  rw [convolutionAction_apply, tensorComponent_ofContinuousAction]

/-- The coaction round trip recovers the actual original comodule structure. -/
@[simp]
theorem ofContinuousAction_convolutionAction [Module.Finite k M] [σM : Comodule k C M] :
    ofContinuousAction (convolutionAction (R := k) (C := C) (M := M))
      convolutionAction_isContinuous = σM := by
  apply Comodule.ext
  ext m
  apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
  intro φ
  rw [tensorComponent_ofContinuousAction _ _ (toConv φ), convolutionAction_apply]
/-- In the finite-coalgebra case the continuous reconstruction is the existing finite duality. -/
@[simp]
theorem ofContinuousAction_eq_ofConvolutionAction [Module.Finite k C] [Module.Finite k M]
    (ρ : WithConv (Module.Dual k C) →ₐ[k] Module.End k M)
    (hρ : IsContinuousConvolutionAction ρ) :
    ofContinuousAction ρ hρ = ofConvolutionAction ρ := by
  apply Comodule.ext
  ext m
  apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
  intro φ
  rw [tensorComponent_ofContinuousAction _ _ (toConv φ), tensorComponent_ofConvolutionAction]
end Actions
end TauCeti.Comodule

namespace TauCeti.ComoduleCat
universe u v w
variable (k : Type u) [Field k] (C : Type v) [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- Derive the ambient freeness needed by the native tensor-component comparison. -/
local instance : Module.Free k C := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  infer_instance

/-- The full subcategory of finite ground-field modules with continuous discrete dual action. -/
@[expose]
def isContinuousFinite : ObjectProperty (ModuleCat.{w} (WithConv (Module.Dual k C))) := fun N =>
  let N' := (ModuleCat.restrictScalars (algebraMap k (WithConv (Module.Dual k C)))).obj N
  Module.Finite k N' ∧ Comodule.IsContinuousConvolutionAction
    (Algebra.lsmul (A := WithConv (Module.Dual k C)) k k N')

/-- Continuous finite-dimensional left modules over the convolution dual. -/
abbrev ContinuousModuleCat := (isContinuousFinite.{u, v, w} k C).FullSubcategory

/-- The original convolution functor sends finite comodules to continuous finite modules. -/
theorem toConvolutionModuleCat_isContinuousFinite (M : FGComoduleCat.{u, v, w} k C) :
    isContinuousFinite k C ((toConvolutionModuleCat k C).obj M.obj) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let : Module (WithConv (Module.Dual k C)) M := Comodule.convolutionModule
  let : IsScalarTower k (WithConv (Module.Dual k C)) M := Comodule.convolutionModule_isScalarTower
  constructor
  · apply Module.Finite.of_surjective
      (ModuleCat.restrictScalarsAlgebraMapIso (R := k)
        (S := WithConv (Module.Dual k C)) M).inv.hom
    intro m
    exact ⟨m, ModuleCat.restrictScalarsAlgebraMapIso_inv_apply M m⟩
  · with_unfolding_all exact Comodule.convolutionAction_isContinuous (k := k) (C := C) (M := M)

/-- The existing arbitrary-coalgebra convolution functor restricted to finite comodules. -/
@[expose]
def toContinuousModuleCat : FGComoduleCat.{u, v, w} k C ⥤ ContinuousModuleCat.{u, v, w} k C :=
  (isContinuousFinite k C).lift (FGComoduleCat.incl ⋙ toConvolutionModuleCat k C)
    (toConvolutionModuleCat_isContinuousFinite k C)

/-- Reconstruct a continuous dual module on its original restricted ground-field module. -/
@[expose]
def ofContinuousModuleCat : ContinuousModuleCat.{u, v, w} k C ⥤ FGComoduleCat.{u, v, w} k C where
  obj N :=
    let N' := (ModuleCat.restrictScalars (algebraMap k (WithConv (Module.Dual k C)))).obj N.obj
    let : Module.Finite k N' := N.property.1
    let : Comodule k C N' := Comodule.ofContinuousAction
      (Algebra.lsmul (A := WithConv (Module.Dual k C)) k k N') N.property.2
    FGComoduleCat.of N'
  map {N P} f :=
    let N' := (ModuleCat.restrictScalars (algebraMap k (WithConv (Module.Dual k C)))).obj N.obj
    let P' := (ModuleCat.restrictScalars (algebraMap k (WithConv (Module.Dual k C)))).obj P.obj
    let : Module.Finite k N' := N.property.1
    let : Module.Finite k P' := P.property.1
    let : Comodule k C N' := Comodule.ofContinuousAction
      (Algebra.lsmul (A := WithConv (Module.Dual k C)) k k N') N.property.2
    let : Comodule k C P' := Comodule.ofContinuousAction
      (Algebra.lsmul (A := WithConv (Module.Dual k C)) k k P') P.property.2
    FGComoduleCat.ofHom
      { toLinearMap := ((ModuleCat.restrictScalars
          (algebraMap k (WithConv (Module.Dual k C)))).map f.hom).hom
        map_coact := by
          ext m
          apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
          intro φ
          simp only [LinearMap.comp_apply, LinearMap.tensorComponent_map, LinearMap.comp_id]
          rw [Comodule.tensorComponent_ofContinuousAction _ _ (toConv φ),
            Comodule.tensorComponent_ofContinuousAction _ _ (toConv φ)]
          exact f.hom.hom.map_smul (toConv φ) m }
  map_id N := by
    apply FGComoduleCat.hom_ext_toLinearMap
    ext m
    rfl
  map_comp f g := by
    apply FGComoduleCat.hom_ext_toLinearMap
    ext m
    rfl

/-- Forward passage preserves ordinary morphism values. -/
@[simp]
theorem toContinuousModuleCat_map_apply {M N : FGComoduleCat.{u, v, w} k C}
    (f : M ⟶ N) (m : M) :
    ((toContinuousModuleCat k C).map f).hom.hom m = f.hom m := by
  exact toConvolutionModuleCat_map_apply k C f.hom m

/-- The reconstructed coaction contracts to the original left-module action. -/
@[simp]
theorem ofContinuousModuleCat_tensorComponent (N : ContinuousModuleCat.{u, v, w} k C)
    (φ : Module.Dual k C) (m : (ofContinuousModuleCat k C).obj N) :
    LinearMap.tensorComponent φ (Comodule.coact (R := k) (C := C) m) =
      toConv φ • (show N.obj from m) := by
  let N' := (ModuleCat.restrictScalars (algebraMap k (WithConv (Module.Dual k C)))).obj N.obj
  let : Module.Finite k N' := N.property.1
  exact Comodule.tensorComponent_ofContinuousAction _ N.property.2 (toConv φ) m

/-- Reconstruction preserves ordinary morphism values. -/
theorem ofContinuousModuleCat_map_apply {N P : ContinuousModuleCat.{u, v, w} k C}
    (f : N ⟶ P) (m : (ofContinuousModuleCat k C).obj N) :
    ((ofContinuousModuleCat k C).map f).hom m = f.hom.hom m := rfl

/-- The coaction round trip is the comodule isomorphism with identity underlying function. -/
def continuousUnitIso (M : FGComoduleCat.{u, v, w} k C) :
    M ≅ (ofContinuousModuleCat k C).obj ((toContinuousModuleCat k C).obj M) :=
  FGComoduleCat.isoOfLinearEquiv (by
    let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
    let : Module (WithConv (Module.Dual k C)) M := Comodule.convolutionModule
    let : IsScalarTower k (WithConv (Module.Dual k C)) M := Comodule.convolutionModule_isScalarTower
    exact (ModuleCat.restrictScalarsAlgebraMapIso (R := k)
      (S := WithConv (Module.Dual k C)) M).symm.toLinearEquiv) (by
    let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
    let : Module (WithConv (Module.Dual k C)) M := Comodule.convolutionModule
    let : IsScalarTower k (WithConv (Module.Dual k C)) M := Comodule.convolutionModule_isScalarTower
    ext m
    apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
    intro φ
    simp only [LinearMap.comp_apply, LinearMap.tensorComponent_map, LinearMap.comp_id]
    rw [ofContinuousModuleCat_tensorComponent]
    simp only [CategoryTheory.Iso.toLinearMap_toLinearEquiv, CategoryTheory.Iso.symm_hom]
    change (ModuleCat.restrictScalarsAlgebraMapIso (R := k)
      (S := WithConv (Module.Dual k C)) M).inv
        (LinearMap.tensorComponent φ (Comodule.coact (R := k) (C := C) m)) =
      toConv φ • (ModuleCat.restrictScalarsAlgebraMapIso (R := k)
        (S := WithConv (Module.Dual k C)) M).inv m
    rw [ModuleCat.restrictScalarsAlgebraMapIso_inv_apply,
      ModuleCat.restrictScalarsAlgebraMapIso_inv_apply]
    exact (Comodule.convolutionModule_smul (toConv φ) m).symm)

private def continuousCounitLinearEquiv (N : ContinuousModuleCat.{u, v, w} k C) :
    ((toContinuousModuleCat k C).obj ((ofContinuousModuleCat k C).obj N)).obj ≃ₗ[
      WithConv (Module.Dual k C)] N.obj where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' f m := by
    with_unfolding_all
      exact (toConvolutionModuleCat_obj_smul k C ((ofContinuousModuleCat k C).obj N).obj f m).trans
        ((ofContinuousModuleCat_tensorComponent k C N f.ofConv m).trans
          (congrArg (fun ψ : WithConv (Module.Dual k C) => ψ • (show N.obj from m))
            (toConv_ofConv f)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The action round trip is the module isomorphism with identity underlying function. -/
def continuousCounitIso (N : ContinuousModuleCat.{u, v, w} k C) :
    (toContinuousModuleCat k C).obj ((ofContinuousModuleCat k C).obj N) ≅ N :=
  (isContinuousFinite k C).isoMk (continuousCounitLinearEquiv k C N).toModuleIso

/-- The unit comparison keeps every vector unchanged. -/
theorem continuousUnitIso_hom_apply (M : FGComoduleCat.{u, v, w} k C) (m : M) :
    (continuousUnitIso k C M).hom.hom m = m := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let : Module (WithConv (Module.Dual k C)) M := Comodule.convolutionModule
  let : IsScalarTower k (WithConv (Module.Dual k C)) M := Comodule.convolutionModule_isScalarTower
  with_unfolding_all
    change (ModuleCat.restrictScalarsAlgebraMapIso (R := k)
      (S := WithConv (Module.Dual k C)) M).symm.toLinearEquiv m = m
    rw [CategoryTheory.Iso.toLinearEquiv_apply]
    exact ModuleCat.restrictScalarsAlgebraMapIso_inv_apply M m

/-- The inverse unit comparison keeps every vector unchanged. -/
theorem continuousUnitIso_inv_apply (M : FGComoduleCat.{u, v, w} k C)
    (m : (ofContinuousModuleCat k C).obj ((toContinuousModuleCat k C).obj M)) :
    (continuousUnitIso k C M).inv.hom m = m := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let : Module (WithConv (Module.Dual k C)) M := Comodule.convolutionModule
  let : IsScalarTower k (WithConv (Module.Dual k C)) M := Comodule.convolutionModule_isScalarTower
  with_unfolding_all
    change (ModuleCat.restrictScalarsAlgebraMapIso (R := k)
      (S := WithConv (Module.Dual k C)) M).symm.toLinearEquiv.symm m = m
    rw [CategoryTheory.Iso.toLinearEquiv_symm]
    change (ModuleCat.restrictScalarsAlgebraMapIso (R := k)
      (S := WithConv (Module.Dual k C)) M).toLinearEquiv m = m
    exact ModuleCat.restrictScalarsAlgebraMapIso_hom_apply M (show M from m)

/-- The counit comparison keeps every vector unchanged. -/
@[simp]
theorem continuousCounitIso_hom_apply (N : ContinuousModuleCat.{u, v, w} k C)
    (m : ((toContinuousModuleCat k C).obj ((ofContinuousModuleCat k C).obj N)).obj) :
    (continuousCounitIso k C N).hom.hom.hom m = m := by
  with_unfolding_all rfl

/-- The inverse counit comparison keeps every vector unchanged. -/
@[simp]
theorem continuousCounitIso_inv_apply (N : ContinuousModuleCat.{u, v, w} k C) (m : N.obj) :
    (continuousCounitIso k C N).inv.hom.hom m = m := by
  with_unfolding_all rfl

/-- Finite right comodules are equivalent to continuous finite-dimensional left dual modules. -/
def continuousModuleEquivalence :
    FGComoduleCat.{u, v, w} k C ≌ ContinuousModuleCat.{u, v, w} k C where
  functor := toContinuousModuleCat k C
  inverse := ofContinuousModuleCat k C
  unitIso := NatIso.ofComponents (continuousUnitIso k C) fun f => by
    apply FGComoduleCat.hom_ext_toLinearMap
    ext m
    with_unfolding_all
      simp only [Functor.id_map, Functor.comp_map]
      change (continuousUnitIso k C _).hom.hom (f.hom m) =
        ((ofContinuousModuleCat k C).map ((toContinuousModuleCat k C).map f)).hom
          ((continuousUnitIso k C _).hom.hom m)
      rw [continuousUnitIso_hom_apply, continuousUnitIso_hom_apply]
      exact ((ofContinuousModuleCat_map_apply k C _ _).trans
        (toContinuousModuleCat_map_apply k C f _)).symm
  counitIso := NatIso.ofComponents (continuousCounitIso k C) fun f => by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    ext m
    with_unfolding_all
      simp only [Functor.id_map, Functor.comp_map]
      exact (continuousCounitIso_hom_apply k C _ _).trans
        ((toContinuousModuleCat_map_apply k C _ _).trans
          (ofContinuousModuleCat_map_apply k C f _))
  functor_unitIso_comp M := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    ext m
    with_unfolding_all
      simp only [NatIso.ofComponents_hom_app]
      exact (continuousCounitIso_hom_apply k C _ _).trans
        ((toContinuousModuleCat_map_apply k C _ _).trans
          (continuousUnitIso_hom_apply k C M m))

/-- Forgetting reconstruction is naturally the original restriction of ground-field scalars. -/
def ofContinuousModuleCatCompForget₂Iso :
    ofContinuousModuleCat k C ⋙ FGComoduleCat.incl ⋙
      forget₂ (ComoduleCat.{u, v, w} k C) (SemimoduleCat.{w} k) ≅
      (isContinuousFinite k C).ι ⋙
        ModuleCat.restrictScalars (algebraMap k (WithConv (Module.Dual k C))) ⋙
          (ModuleCat.equivalenceSemimoduleCat (R := k)).functor :=
  NatIso.ofComponents (fun _ =>
    { hom := SemimoduleCat.ofHom LinearMap.id
      inv := SemimoduleCat.ofHom LinearMap.id }) fun f => by
    ext m
    with_unfolding_all rfl

/-- The underlying vector-space comparison is the identity on each vector. -/
theorem ofContinuousModuleCatCompForget₂Iso_hom_apply (N : ContinuousModuleCat.{u, v, w} k C)
    (m : (ofContinuousModuleCat k C).obj N) :
    ((ofContinuousModuleCatCompForget₂Iso k C).hom.app N).hom m = m := by
  with_unfolding_all rfl
end TauCeti.ComoduleCat
