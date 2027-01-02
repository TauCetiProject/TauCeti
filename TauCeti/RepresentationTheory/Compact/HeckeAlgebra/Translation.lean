/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.Action

/-!
# Left translation on the Hecke algebra of a compact group

A compact group `G` acts on its Hecke algebra (`TauCeti.CompactHeckeAlgebra`), the matrix
coefficients of `G` under convolution, by left translation, `(g · a) x = a (g⁻¹ * x)`. This
representation is continuous and locally finite, it commutes with right multiplication, and for
every continuous locally finite representation `V` of `G` and every `v` in `V` the map `a ↦ a · v`
intertwines it with the action of `G` on `V`.

The representation, its continuity and its local finiteness concern only the space of matrix
coefficients and are stated for any topological group `G`; the products need `G` compact.

## Main definitions

* `TauCeti.CompactHeckeAlgebra.leftTranslation`: the representation of `G` by left translation.
* `Representation.IsContinuousGFinite.heckeOrbitMap`: the intertwiner `a ↦ a · v`.

## Main statements

* `TauCeti.CompactHeckeAlgebra.isContinuousGFinite_leftTranslation`: left translation is continuous
  and locally finite.
* `TauCeti.CompactHeckeAlgebra.leftTranslation_mul`: `g · (a * b) = (g · a) * b`.
* `Representation.IsContinuousGFinite.heckeAction_leftTranslation`: `(g · a) · v = g · (a · v)`.

## References

* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open MeasureTheory TauCeti ContRepresentation

namespace TauCeti.CompactHeckeAlgebra

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (𝕜 G) in
/-- **Left translation** on the space of matrix coefficients of a topological group, which for a
compact group is its Hecke algebra: `(g · a) x = a (g⁻¹ * x)`. -/
def leftTranslation : Representation 𝕜 G (CompactHeckeAlgebra 𝕜 G) where
  toFun g :=
    { toFun a := .toConv ⟨(toContinuousMap 𝕜 G a).comp (ContinuousMap.mulLeft g⁻¹),
        comp_mulLeft_mem_representativeSubmodule a.toContinuousMap_mem _⟩
      map_add' a b := by ext; simp
      map_smul' c a := by ext; simp }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]

@[simp]
theorem leftTranslation_apply_apply (g : G) (a : CompactHeckeAlgebra 𝕜 G) (x : G) :
    leftTranslation 𝕜 G g a x = a (g⁻¹ * x) := by
  simp [leftTranslation]

/-- The left translates of an element `a = ⟪π · v, w⟫` of the Hecke algebra are the images of the
vectors `(π g⁻¹)† w`, which depend continuously on `g`, under one linear map. -/
private theorem exists_leftTranslation_eq (a : CompactHeckeAlgebra 𝕜 G) :
    ∃ (n : ℕ) (T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] CompactHeckeAlgebra 𝕜 G)
      (u : G → EuclideanSpace 𝕜 (Fin n)), Continuous u ∧
        ∀ g, leftTranslation 𝕜 G g a = T (u g) := by
  obtain ⟨n, π, hπ, v, w, h⟩ := isRepresentative_iff.1
    (mem_representativeSubmodule_iff.1 a.toContinuousMap_mem)
  refine ⟨n, (WithConv.linearEquiv 𝕜 _).symm.toLinearMap ∘ₗ (matrixCoeffₛₗ π hπ v).codRestrict _
    fun w ↦ by simpa using matrixCoeff_mem_representativeSubmodule π hπ v w,
    fun g ↦ (π g⁻¹).adjoint w, by fun_prop, fun g ↦ ?_⟩
  ext x
  rw [leftTranslation_apply_apply, ← coe_toContinuousMap, h]
  simp [ContinuousLinearMap.adjoint_inner_right]

/-- Left translation on the Hecke algebra is continuous and locally finite. -/
theorem isContinuousGFinite_leftTranslation : (leftTranslation 𝕜 G).IsContinuousGFinite where
  isGFinite a := by
    obtain ⟨n, T, u, -, h⟩ := exists_leftTranslation_eq a
    exact .of_forall_apply_mem (W := LinearMap.range T) fun g ↦ ⟨u g, (h g).symm⟩
  continuous_dual_apply f a := by
    obtain ⟨n, T, u, hu, h⟩ := exists_leftTranslation_eq a
    simpa only [h, Function.comp_def, LinearMap.comp_apply] using
      (f ∘ₗ T).continuous_of_finiteDimensional.comp hu

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Left translation commutes with right multiplication in the Hecke algebra. -/
@[simp]
theorem leftTranslation_mul (g : G) (a b : CompactHeckeAlgebra 𝕜 G) :
    leftTranslation 𝕜 G g (a * b) = leftTranslation 𝕜 G g a * b := by
  ext x
  rw [leftTranslation_apply_apply, mul_apply, mul_apply,
    ← integral_mul_left_eq_self (fun z ↦ leftTranslation 𝕜 G g a z * b (z⁻¹ * x)) g]
  simp [mul_assoc]

end TauCeti.CompactHeckeAlgebra

namespace Representation.IsContinuousGFinite

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 G V}

/-- **The action of the Hecke algebra is equivariant**: `(g · a) · v = g · (a · v)`. -/
@[simp]
theorem heckeAction_leftTranslation (hρ : ρ.IsContinuousGFinite) (g : G)
    (a : CompactHeckeAlgebra 𝕜 G) (v : V) :
    hρ.heckeAction (CompactHeckeAlgebra.leftTranslation 𝕜 G g a) v =
      ρ g (hρ.heckeAction a v) :=
  hρ.heckeAction_apply_eq_iff.2 fun f ↦ by
    rw [← integral_mul_left_eq_self
      (fun h ↦ CompactHeckeAlgebra.leftTranslation 𝕜 G g a h * f (ρ h v)) g]
    simpa using hρ.dual_heckeAction_apply a v (f ∘ₗ ρ g)

/-- **The orbit map** `a ↦ a · v` of the Hecke algebra intertwines left translation with the action
of the group. -/
def heckeOrbitMap (hρ : ρ.IsContinuousGFinite) (v : V) :
    (CompactHeckeAlgebra.leftTranslation 𝕜 G).IntertwiningMap ρ :=
  ((hρ.heckeAction : CompactHeckeAlgebra 𝕜 G →ₗ[𝕜] Module.End 𝕜 V).flip v
    ).intertwiningMap_of_isIntertwiningMap _ _ fun g a ↦ hρ.heckeAction_leftTranslation g a v

@[simp]
theorem heckeOrbitMap_apply (hρ : ρ.IsContinuousGFinite) (v : V) (a : CompactHeckeAlgebra 𝕜 G) :
    hρ.heckeOrbitMap v a = hρ.heckeAction a v :=
  (rfl)

end Representation.IsContinuousGFinite
