/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Galois
public import TauCeti.Topology.Algebra.ValuativeRel.NormedIntegers
import TauCeti.Analysis.Normed.Field.IsAlgClosed

/-!
# The integers of the completed algebraic closure as an algebra over a valuation ring

Let `K` be a complete nonarchimedean field, for instance a nonarchimedean local field, `C` the
completion of its algebraic closure and `𝒪_C` the closed unit ball of `C`. This file makes `𝒪_C` a
type with its structure of a complete Hausdorff linearly topologised algebra over the valuation ring
of `K`, and lets the absolute Galois group of `K` act on it by continuous algebra automorphisms.

`𝒪_C` is a type synonym of the subalgebra `TauCeti.normedIntegers K C`, with its instances declared
once, so that instance search on objects built over `𝒪_C` does not unfold the completion. As a
subring of `C` it is the ring of power-bounded elements, whose description as a completion is in
`TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Integers`.

## Main definitions

* `TauCeti.CompletedIntegers`: the ring of integers `𝒪_C`.
* `TauCeti.CompletedIntegers.val`: the inclusion `𝒪_C → C`.
* `Field.absoluteGaloisGroup.toCompletedIntegersEquiv`: the action of an element of the absolute
  Galois group on `𝒪_C`.

## Main results

* `TauCeti.CompletedIntegers.isUniformEmbedding_val`: the uniform structure of `𝒪_C` is induced by
  that of `C`.
* `Polynomial.Monic.splits_map_completedIntegers`: monic polynomials over the valuation ring of `K`
  split over `𝒪_C`.
-/

public section

noncomputable section

open Polynomial ValuativeRel

namespace TauCeti

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [ValuativeRel K] [IsValuativeTopology K]

variable (K) in
/-- The ring of integers `𝒪_C` of the completed algebraic closure `C` of `K`, as a type. It is a
type synonym of the subalgebra `TauCeti.normedIntegers K C`. -/
def CompletedIntegers : Type _ := normedIntegers K (CompletedAlgClosure K)

namespace CompletedIntegers

instance : CommRing (CompletedIntegers K) :=
  inferInstanceAs (CommRing (normedIntegers K (CompletedAlgClosure K)))

instance : IsDomain (CompletedIntegers K) :=
  inferInstanceAs (IsDomain (normedIntegers K (CompletedAlgClosure K)))

instance : Algebra 𝒪[K] (CompletedIntegers K) :=
  inferInstanceAs (Algebra 𝒪[K] (normedIntegers K (CompletedAlgClosure K)))

instance : FaithfulSMul 𝒪[K] (CompletedIntegers K) :=
  inferInstanceAs (FaithfulSMul 𝒪[K] (normedIntegers K (CompletedAlgClosure K)))

instance : UniformSpace (CompletedIntegers K) :=
  inferInstanceAs (UniformSpace (normedIntegers K (CompletedAlgClosure K)))

instance : IsUniformAddGroup (CompletedIntegers K) :=
  inferInstanceAs (IsUniformAddGroup (normedIntegers K (CompletedAlgClosure K)))

instance : CompleteSpace (CompletedIntegers K) :=
  inferInstanceAs (CompleteSpace (normedIntegers K (CompletedAlgClosure K)))

instance : T2Space (CompletedIntegers K) :=
  inferInstanceAs (T2Space (normedIntegers K (CompletedAlgClosure K)))

instance : IsTopologicalRing (CompletedIntegers K) :=
  inferInstanceAs (IsTopologicalRing (normedIntegers K (CompletedAlgClosure K)))

instance : IsLinearTopology (CompletedIntegers K) (CompletedIntegers K) :=
  inferInstanceAs (IsLinearTopology (normedIntegers K (CompletedAlgClosure K))
    (normedIntegers K (CompletedAlgClosure K)))

variable (K) in
/-- The inclusion of `𝒪_C` in `C`. -/
def val : CompletedIntegers K →ₐ[𝒪[K]] CompletedAlgClosure K :=
  (normedIntegers K (CompletedAlgClosure K)).val

variable (K) in
/-- The inclusion of `𝒪_C` in `C` is injective. -/
theorem val_injective : Function.Injective (val K) := Subtype.val_injective

variable (K) in
/-- The inclusion of `𝒪_C` in `C` is a uniform embedding. -/
theorem isUniformEmbedding_val : IsUniformEmbedding (val K) := isUniformEmbedding_subtypeVal

/-- The image of `𝒪_C` in `C` is the closed unit ball. -/
theorem mem_range_val {x : CompletedAlgClosure K} : x ∈ (val K).range ↔ ‖x‖ ≤ 1 :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ mem_normedIntegers.1 y.property, fun hx ↦
    ⟨⟨x, mem_normedIntegers.2 hx⟩, rfl⟩⟩

/-- An element of `C` integral over the valuation ring of `K` lies in `𝒪_C`. -/
theorem _root_.IsIntegral.mem_range_completedIntegers_val {x : CompletedAlgClosure K}
    (hx : IsIntegral 𝒪[K] x) : x ∈ (val K).range :=
  mem_range_val.2 (mem_normedIntegers.1 hx.mem_normedIntegers)

/-- The nonunits of the valuation ring of `K` are topologically nilpotent in `𝒪_C`. -/
theorem isTopologicallyNilpotent_algebraMap [MulArchimedean (ValueGroupWithZero K)] {a : 𝒪[K]}
    (ha : ¬IsUnit a) : IsTopologicallyNilpotent (algebraMap 𝒪[K] (CompletedIntegers K) a) :=
  isTopologicallyNilpotent_algebraMap_normedIntegers ha

/-- Monic polynomials over the valuation ring of `K` split over `𝒪_C`. -/
theorem _root_.Polynomial.Monic.splits_map_completedIntegers {g : 𝒪[K][X]} (hg : g.Monic) :
    (g.map (algebraMap 𝒪[K] (CompletedIntegers K))).Splits := by
  refine Splits.of_splits_map_of_injective
    (i := (val K : CompletedIntegers K →+* CompletedAlgClosure K)) (val_injective K)
    (IsAlgClosed.splits _) fun a ha ↦ ?_
  -- The roots are integral over `𝒪[K]`, so they lie in `𝒪_C`.
  rw [Polynomial.map_map, AlgHom.comp_algebraMap] at ha
  exact IsIntegral.mem_range_completedIntegers_val
    ⟨g, hg, by simpa [eval_map] using isRoot_of_mem_roots ha⟩

end CompletedIntegers

end TauCeti

namespace Field.absoluteGaloisGroup

open TauCeti TauCeti.CompletedIntegers

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [ValuativeRel K] [IsValuativeTopology K]

/-- The action of `σ ∈ G_K` on `𝒪_C`. -/
def toCompletedIntegersEquiv (σ : Field.absoluteGaloisGroup K) :
    CompletedIntegers K ≃A[𝒪[K]] CompletedIntegers K :=
  σ.toContinuousAlgEquiv.normedIntegersCongr

/-- The Galois action on `𝒪_C` is the restriction of the action on `C`. -/
@[simp]
theorem val_toCompletedIntegersEquiv (σ : Field.absoluteGaloisGroup K) (x : CompletedIntegers K) :
    val K (σ.toCompletedIntegersEquiv x) = σ.toContinuousAlgEquiv (val K x) :=
  σ.toContinuousAlgEquiv.coe_normedIntegersCongr x

/-- The identity acts as the identity. -/
@[simp]
theorem toCompletedIntegersEquiv_one_apply (x : CompletedIntegers K) :
    (1 : Field.absoluteGaloisGroup K).toCompletedIntegersEquiv x = x :=
  val_injective K <| by simp

/-- A product acts as the composite. -/
@[simp]
theorem toCompletedIntegersEquiv_mul_apply (σ τ : Field.absoluteGaloisGroup K)
    (x : CompletedIntegers K) :
    (σ * τ).toCompletedIntegersEquiv x =
      σ.toCompletedIntegersEquiv (τ.toCompletedIntegersEquiv x) :=
  val_injective K <| by simp

/-- The inverse of the action of `σ` is the action of `σ⁻¹`. -/
@[simp]
theorem toCompletedIntegersEquiv_symm (σ : Field.absoluteGaloisGroup K) :
    σ.toCompletedIntegersEquiv.symm = σ⁻¹.toCompletedIntegersEquiv :=
  ContinuousAlgEquiv.ext <| funext fun x ↦ by
    rw [ContinuousAlgEquiv.symm_apply_eq, ← toCompletedIntegersEquiv_mul_apply, mul_inv_cancel,
      toCompletedIntegersEquiv_one_apply]

end Field.absoluteGaloisGroup
