/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Galois
public import TauCeti.RingTheory.Huber.PowerBounded
public import TauCeti.Topology.Algebra.ValuativeRel.NormedIntegers
import TauCeti.Analysis.Normed.Field.IsAlgClosed
import TauCeti.RingTheory.Huber.Normed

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

* `TauCeti.CompletedAlgClosureInt`: the ring of integers `𝒪_C`.
* `TauCeti.CompletedAlgClosureInt.val`: the inclusion `𝒪_C → C`.
* `TauCeti.CompletedAlgClosureInt.mk`: the element of `𝒪_C` given by an element of the closed
  unit ball.
* `Field.absoluteGaloisGroup.toCompletedAlgClosureIntEquiv`: the action of an element of the
  absolute Galois group on `𝒪_C`.

## Main results

* `TauCeti.CompletedAlgClosureInt.isUniformEmbedding_val`: the uniform structure of `𝒪_C` is
  induced by that of `C`.
* `TauCeti.CompletedAlgClosureInt.mem_range_val`,
  `TauCeti.CompletedAlgClosureInt.range_val_toSubring`: the image of `𝒪_C` in `C` is the closed unit
  ball, the ring of power-bounded elements.

The ring `𝒪_C` is absolutely integrally closed, as an instance, so monic polynomials over the
valuation ring of `K` split over it.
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
def CompletedAlgClosureInt : Type _ := normedIntegers K (CompletedAlgClosure K)

namespace CompletedAlgClosureInt

instance : CommRing (CompletedAlgClosureInt K) :=
  inferInstanceAs (CommRing (normedIntegers K (CompletedAlgClosure K)))

instance : IsDomain (CompletedAlgClosureInt K) :=
  inferInstanceAs (IsDomain (normedIntegers K (CompletedAlgClosure K)))

instance : Algebra 𝒪[K] (CompletedAlgClosureInt K) :=
  inferInstanceAs (Algebra 𝒪[K] (normedIntegers K (CompletedAlgClosure K)))

instance : FaithfulSMul 𝒪[K] (CompletedAlgClosureInt K) :=
  inferInstanceAs (FaithfulSMul 𝒪[K] (normedIntegers K (CompletedAlgClosure K)))

instance : UniformSpace (CompletedAlgClosureInt K) :=
  inferInstanceAs (UniformSpace (normedIntegers K (CompletedAlgClosure K)))

instance : IsUniformAddGroup (CompletedAlgClosureInt K) :=
  inferInstanceAs (IsUniformAddGroup (normedIntegers K (CompletedAlgClosure K)))

instance : CompleteSpace (CompletedAlgClosureInt K) :=
  inferInstanceAs (CompleteSpace (normedIntegers K (CompletedAlgClosure K)))

instance : T2Space (CompletedAlgClosureInt K) :=
  inferInstanceAs (T2Space (normedIntegers K (CompletedAlgClosure K)))

instance : IsTopologicalRing (CompletedAlgClosureInt K) :=
  inferInstanceAs (IsTopologicalRing (normedIntegers K (CompletedAlgClosure K)))

instance : IsLinearTopology (CompletedAlgClosureInt K) (CompletedAlgClosureInt K) :=
  inferInstanceAs (IsLinearTopology (normedIntegers K (CompletedAlgClosure K))
    (normedIntegers K (CompletedAlgClosure K)))

instance : IsAbsolutelyIntegrallyClosed (CompletedAlgClosureInt K) :=
  inferInstanceAs (IsAbsolutelyIntegrallyClosed (normedIntegers K (CompletedAlgClosure K)))

variable (K) in
/-- The inclusion of `𝒪_C` in `C`. -/
def val : CompletedAlgClosureInt K →ₐ[𝒪[K]] CompletedAlgClosure K :=
  (normedIntegers K (CompletedAlgClosure K)).val

variable (K) in
/-- The inclusion of `𝒪_C` in `C` is injective. -/
theorem val_injective : Function.Injective (val K) :=
  -- `val K` is by definition the inclusion of the subalgebra `normedIntegers K C`.
  Subtype.val_injective

/-- Elements of `𝒪_C` are equal if their images in `C` are. -/
@[ext]
theorem ext {x y : CompletedAlgClosureInt K} (h : val K x = val K y) : x = y :=
  val_injective K h

variable (K) in
/-- The inclusion of `𝒪_C` in `C` is a uniform embedding. -/
theorem isUniformEmbedding_val : IsUniformEmbedding (val K) :=
  -- `val K` is by definition the inclusion of the subalgebra `normedIntegers K C`.
  isUniformEmbedding_subtypeVal

/-- The image of `𝒪_C` in `C` is the closed unit ball. -/
theorem mem_range_val {x : CompletedAlgClosure K} : x ∈ (val K).range ↔ ‖x‖ ≤ 1 :=
  -- `val K` is by definition the inclusion of the subalgebra `normedIntegers K C`.
  (SetLike.ext_iff.1 (normedIntegers K (CompletedAlgClosure K)).range_val x).trans
    mem_normedIntegers

variable (K) in
/-- The image of `𝒪_C` in `C` is the ring of power-bounded elements. -/
theorem range_val_toSubring :
    (val K).range.toSubring = Huber.powerBoundedSubring (CompletedAlgClosure K) :=
  -- `val K` is by definition the inclusion of the subalgebra `normedIntegers K C`.
  (congrArg Subalgebra.toSubring (normedIntegers K (CompletedAlgClosure K)).range_val).trans
    (normedIntegers_toSubring.trans Huber.powerBoundedSubring_eq_integer.symm)

/-- Elements of `𝒪_C` have norm at most `1` in `C`. -/
@[simp]
theorem norm_val_le_one (x : CompletedAlgClosureInt K) : ‖val K x‖ ≤ 1 :=
  mem_range_val.1 ⟨x, rfl⟩

/-- The element of `𝒪_C` given by an element of `C` of norm at most `1`. -/
def mk (x : CompletedAlgClosure K) (hx : ‖x‖ ≤ 1) : CompletedAlgClosureInt K :=
  ⟨x, mem_normedIntegers.2 hx⟩

/-- The image in `C` of the element of `𝒪_C` given by `x` is `x`. -/
@[simp]
theorem val_mk (x : CompletedAlgClosure K) (hx : ‖x‖ ≤ 1) : val K (mk x hx) = x :=
  (rfl)

/-- Every element of `𝒪_C` is given by its image in `C`. -/
@[simp]
theorem mk_val (x : CompletedAlgClosureInt K) : mk (val K x) (norm_val_le_one x) = x :=
  ext (val_mk _ _)

/-- If the value group of `K` is archimedean, the nonunits of the valuation ring of `K` are
topologically nilpotent in `𝒪_C`. -/
theorem isTopologicallyNilpotent_algebraMap [MulArchimedean (ValueGroupWithZero K)] {a : 𝒪[K]}
    (ha : ¬IsUnit a) : IsTopologicallyNilpotent (algebraMap 𝒪[K] (CompletedAlgClosureInt K) a) :=
  -- `CompletedAlgClosureInt K` is by definition `normedIntegers K C`, with the same instances.
  isTopologicallyNilpotent_algebraMap_normedIntegers ha

end CompletedAlgClosureInt

end TauCeti

namespace Field.absoluteGaloisGroup

open TauCeti TauCeti.CompletedAlgClosureInt

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [ValuativeRel K] [IsValuativeTopology K]

/-- The action of `σ ∈ G_K` on `𝒪_C`. -/
def toCompletedAlgClosureIntEquiv (σ : Field.absoluteGaloisGroup K) :
    CompletedAlgClosureInt K ≃A[𝒪[K]] CompletedAlgClosureInt K :=
  σ.toContinuousAlgEquiv.normedIntegersCongr

/-- The Galois action on `𝒪_C` is the restriction of the action on `C`. -/
@[simp]
theorem val_toCompletedAlgClosureIntEquiv (σ : Field.absoluteGaloisGroup K)
    (x : CompletedAlgClosureInt K) :
    val K (σ.toCompletedAlgClosureIntEquiv x) = σ.toContinuousAlgEquiv (val K x) :=
  -- `val K` and `toCompletedAlgClosureIntEquiv` are by definition the inclusion of the subalgebra
  -- `normedIntegers K C` and `normedIntegersCongr`.
  σ.toContinuousAlgEquiv.coe_normedIntegersCongr x

/-- The identity acts as the identity. -/
@[simp]
theorem toCompletedAlgClosureIntEquiv_one :
    (1 : Field.absoluteGaloisGroup K).toCompletedAlgClosureIntEquiv =
      .refl 𝒪[K] (CompletedAlgClosureInt K) := by
  rw [toCompletedAlgClosureIntEquiv, toContinuousAlgEquiv_one]
  -- `CompletedAlgClosureInt K` is by definition `normedIntegers K C`.
  exact ContinuousAlgEquiv.normedIntegersCongr_refl

/-- A product acts as the composite. -/
@[simp]
theorem toCompletedAlgClosureIntEquiv_mul (σ τ : Field.absoluteGaloisGroup K) :
    (σ * τ).toCompletedAlgClosureIntEquiv =
      τ.toCompletedAlgClosureIntEquiv.trans σ.toCompletedAlgClosureIntEquiv := by
  rw [toCompletedAlgClosureIntEquiv, toContinuousAlgEquiv_mul]
  -- `CompletedAlgClosureInt K` is by definition `normedIntegers K C`.
  exact ContinuousAlgEquiv.normedIntegersCongr_trans _ _

/-- The inverse of the action of `σ` is the action of `σ⁻¹`. -/
@[simp]
theorem toCompletedAlgClosureIntEquiv_symm (σ : Field.absoluteGaloisGroup K) :
    σ.toCompletedAlgClosureIntEquiv.symm = σ⁻¹.toCompletedAlgClosureIntEquiv := by
  rw [toCompletedAlgClosureIntEquiv, toCompletedAlgClosureIntEquiv, ← toContinuousAlgEquiv_symm]
  -- `CompletedAlgClosureInt K` is by definition `normedIntegers K C`.
  exact ContinuousAlgEquiv.normedIntegersCongr_symm _

end Field.absoluteGaloisGroup
