/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.EigenspaceRepresentation
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# The convolution algebra of representative functions on a compact group

Let `G` be a compact group with probability Haar measure. The representative functions `𝓡(G)`, the
span of the matrix coefficients of the finite-dimensional continuous representations of `G`, are
closed under convolution

`(a * b) x = ∫ z, a z * b (z⁻¹ * x)`.

This file makes them into a nonunital algebra `TauCeti.CompactHeckeAlgebra 𝕜 G`. Multiplying by Haar
measure turns its elements into the distributions on `G` that are finite under both translations,
and for a maximal compact subgroup `K` of a real reductive group `R(K)` is the compact factor of the
archimedean Hecke algebra; neither of these is formalized here.

It is a type of its own because `𝓡(G)` already carries the pointwise product
(`TauCeti.representativeStarSubalgebra`).

## Main definitions

* `TauCeti.CompactHeckeAlgebra 𝕜 G`: the representative functions, with convolution as product.
* `TauCeti.CompactHeckeAlgebra.linearEquiv`: its underlying vector space is `𝓡(G)`.
* `TauCeti.CompactHeckeAlgebra.toContinuousMap`: the underlying continuous function, linearly.

## Main statements

* `TauCeti.CompactHeckeAlgebra.mul_apply`: the product is convolution.
* `TauCeti.CompactHeckeAlgebra.integratedOperator_mul`: a continuous representation integrates to a
  multiplicative action of the algebra.
* `TauCeti.CompactHeckeAlgebra.commute_of_forall_conj`: class functions are central.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33.1
  (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

open MeasureTheory

namespace TauCeti

variable (𝕜 G : Type*) [RCLike 𝕜] [Group G] [TopologicalSpace G]

/-- The **Hecke algebra `R(G)` of a compact group**: the representative functions on `G`, with
convolution for probability Haar measure as multiplication
(`TauCeti.CompactHeckeAlgebra.mul_apply`). It is a nonunital `𝕜`-algebra. -/
@[ext]
structure CompactHeckeAlgebra where
  /-- A representative function, as an element of the Hecke algebra. -/
  ofRepresentative ::
  /-- The underlying representative function. -/
  toRepresentative : representativeSubmodule 𝕜 G

namespace CompactHeckeAlgebra

variable {𝕜 G} in
/-- An element of the Hecke algebra is determined by its underlying representative function. -/
theorem toRepresentative_injective :
    Function.Injective (toRepresentative : CompactHeckeAlgebra 𝕜 G → _) :=
  fun _ _ ↦ CompactHeckeAlgebra.ext

instance : Zero (CompactHeckeAlgebra 𝕜 G) := ⟨⟨0⟩⟩
instance : Add (CompactHeckeAlgebra 𝕜 G) := ⟨fun a b ↦ ⟨a.toRepresentative + b.toRepresentative⟩⟩
instance : Neg (CompactHeckeAlgebra 𝕜 G) := ⟨fun a ↦ ⟨-a.toRepresentative⟩⟩
instance : Sub (CompactHeckeAlgebra 𝕜 G) := ⟨fun a b ↦ ⟨a.toRepresentative - b.toRepresentative⟩⟩
instance : SMul ℕ (CompactHeckeAlgebra 𝕜 G) := ⟨fun n a ↦ ⟨n • a.toRepresentative⟩⟩
instance : SMul ℤ (CompactHeckeAlgebra 𝕜 G) := ⟨fun n a ↦ ⟨n • a.toRepresentative⟩⟩
instance : SMul 𝕜 (CompactHeckeAlgebra 𝕜 G) := ⟨fun c a ↦ ⟨c • a.toRepresentative⟩⟩

instance : AddCommGroup (CompactHeckeAlgebra 𝕜 G) :=
  toRepresentative_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance : Module 𝕜 (CompactHeckeAlgebra 𝕜 G) :=
  toRepresentative_injective.module 𝕜 ⟨⟨toRepresentative, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- The Hecke algebra of a compact group is the space of representative functions. -/
def linearEquiv : CompactHeckeAlgebra 𝕜 G ≃ₗ[𝕜] representativeSubmodule 𝕜 G where
  toFun := toRepresentative
  invFun := ofRepresentative
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {𝕜 G}

@[simp]
theorem linearEquiv_apply (a : CompactHeckeAlgebra 𝕜 G) :
    linearEquiv 𝕜 G a = a.toRepresentative :=
  (rfl)

@[simp]
theorem linearEquiv_symm_apply (f : representativeSubmodule 𝕜 G) :
    (linearEquiv 𝕜 G).symm f = ofRepresentative f :=
  (rfl)

variable (𝕜 G) in
/-- The underlying continuous function of an element of the Hecke algebra, as a linear map. -/
def toContinuousMap : CompactHeckeAlgebra 𝕜 G →ₗ[𝕜] C(G, 𝕜) :=
  (representativeSubmodule 𝕜 G).subtype ∘ₗ (linearEquiv 𝕜 G).toLinearMap

theorem toContinuousMap_eq_coe (a : CompactHeckeAlgebra 𝕜 G) :
    toContinuousMap 𝕜 G a = a.toRepresentative :=
  (rfl)

@[simp]
theorem toContinuousMap_ofRepresentative (f : representativeSubmodule 𝕜 G) :
    toContinuousMap 𝕜 G (ofRepresentative f) = f :=
  (rfl)

theorem toContinuousMap_injective : Function.Injective (toContinuousMap 𝕜 G) :=
  (representativeSubmodule 𝕜 G).injective_subtype.comp (linearEquiv 𝕜 G).injective

theorem toContinuousMap_mem (a : CompactHeckeAlgebra 𝕜 G) :
    toContinuousMap 𝕜 G a ∈ representativeSubmodule 𝕜 G := by
  rw [toContinuousMap_eq_coe]
  exact a.toRepresentative.property

instance : FunLike (CompactHeckeAlgebra 𝕜 G) G 𝕜 where
  coe a := toContinuousMap 𝕜 G a
  coe_injective := DFunLike.coe_injective.comp toContinuousMap_injective

@[simp]
theorem coe_toContinuousMap (a : CompactHeckeAlgebra 𝕜 G) : ⇑(toContinuousMap 𝕜 G a) = a :=
  (rfl)

/-- Elements of the Hecke algebra with the same values are equal. -/
theorem ext_apply {a b : CompactHeckeAlgebra 𝕜 G} (h : ∀ x, a x = b x) : a = b :=
  DFunLike.ext _ _ h

@[simp]
theorem ofRepresentative_apply (f : representativeSubmodule 𝕜 G) (x : G) :
    ofRepresentative f x = (f : C(G, 𝕜)) x :=
  (rfl)

@[simp]
theorem zero_apply (x : G) : (0 : CompactHeckeAlgebra 𝕜 G) x = 0 := (rfl)

@[simp]
theorem add_apply (a b : CompactHeckeAlgebra 𝕜 G) (x : G) : (a + b) x = a x + b x := (rfl)

@[simp]
theorem neg_apply (a : CompactHeckeAlgebra 𝕜 G) (x : G) : (-a) x = -a x := (rfl)

@[simp]
theorem sub_apply (a b : CompactHeckeAlgebra 𝕜 G) (x : G) : (a - b) x = a x - b x := (rfl)

@[simp]
theorem smul_apply (c : 𝕜) (a : CompactHeckeAlgebra 𝕜 G) (x : G) : (c • a) x = c • a x := (rfl)

/-! ### Convolution -/

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The product of the Hecke algebra is convolution for probability Haar measure. -/
noncomputable instance : Mul (CompactHeckeAlgebra 𝕜 G) where
  mul a b := ofRepresentative ⟨convolutionCLM (toContinuousMap 𝕜 G a)
    (ContinuousMap.toLp 2 (haarProb G) 𝕜 (toContinuousMap 𝕜 G b)),
    convolutionCLM_toLp_mem_representativeSubmodule _ b.toContinuousMap_mem⟩

/-- The product of the Hecke algebra as an instance of the convolution operators on `L²(G)`. -/
theorem toContinuousMap_mul (a b : CompactHeckeAlgebra 𝕜 G) :
    toContinuousMap 𝕜 G (a * b) = convolutionCLM (toContinuousMap 𝕜 G a)
      (ContinuousMap.toLp 2 (haarProb G) 𝕜 (toContinuousMap 𝕜 G b)) :=
  (rfl)

/-- **The product is convolution**: `(a * b) x = ∫ z, a z * b (z⁻¹ * x)`. -/
theorem mul_apply (a b : CompactHeckeAlgebra 𝕜 G) (x : G) :
    (a * b) x = ∫ z, a z * b (z⁻¹ * x) ∂haarProb G := by
  rw [← coe_toContinuousMap, toContinuousMap_mul, convolutionCLM_toLp_apply]
  simp

/-- **Associativity**, tested on a matrix coefficient of a unitary representation `π`, on which a
product acts through `π(a * b) = π(a) ∘ π(b)`. -/
private theorem mul_assoc' (a b c : CompactHeckeAlgebra 𝕜 G) : a * b * c = a * (b * c) := by
  refine toContinuousMap_injective ?_
  simp only [toContinuousMap_mul]
  have hc := c.toContinuousMap_mem
  rw [representativeSubmodule_eq_span] at hc
  generalize toContinuousMap 𝕜 G c = f at hc
  induction hc using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, π, hπ, hu, v, w, rfl⟩ := isRepresentative_iff_exists_isUnitary.1 hf
    simp only [ContRepresentation.convolutionCLM_toLp_matrixCoeff hπ hu,
      ContRepresentation.integratedOperator_convolutionCLM_toLp, ContinuousLinearMap.comp_apply]
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul c f _ h => simp only [map_smul, h]

noncomputable instance : NonUnitalRing (CompactHeckeAlgebra 𝕜 G) where
  left_distrib _ _ _ := toContinuousMap_injective <| by simp [toContinuousMap_mul]
  right_distrib _ _ _ := toContinuousMap_injective <| by simp [toContinuousMap_mul]
  zero_mul _ := toContinuousMap_injective <| by simp [toContinuousMap_mul]
  mul_zero _ := toContinuousMap_injective <| by simp [toContinuousMap_mul]
  mul_assoc a b c := by exact mul_assoc' a b c

instance : IsScalarTower 𝕜 (CompactHeckeAlgebra 𝕜 G) (CompactHeckeAlgebra 𝕜 G) where
  smul_assoc _ _ _ := toContinuousMap_injective <| by simp [toContinuousMap_mul]

instance : SMulCommClass 𝕜 (CompactHeckeAlgebra 𝕜 G) (CompactHeckeAlgebra 𝕜 G) where
  smul_comm _ _ _ := toContinuousMap_injective <| by simp [toContinuousMap_mul]

/-- **The integrated action is multiplicative**: `π(a * b) = π(a) ∘ π(b)`. -/
theorem integratedOperator_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V] (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (a b : CompactHeckeAlgebra 𝕜 G) :
    π.integratedOperator hπ (toContinuousMap 𝕜 G (a * b)) =
      (π.integratedOperator hπ (toContinuousMap 𝕜 G a)).comp
        (π.integratedOperator hπ (toContinuousMap 𝕜 G b)) := by
  rw [toContinuousMap_mul, ContRepresentation.integratedOperator_convolutionCLM_toLp]

/-- **Class functions are central** in the Hecke algebra. -/
theorem commute_of_forall_conj {a : CompactHeckeAlgebra 𝕜 G}
    (ha : ∀ g h : G, a (h * g * h⁻¹) = a g) (b : CompactHeckeAlgebra 𝕜 G) : Commute a b :=
  toContinuousMap_injective <| by
    rw [toContinuousMap_mul, toContinuousMap_mul, convolutionCLM_toLp_comm ha]

end CompactHeckeAlgebra

end TauCeti
