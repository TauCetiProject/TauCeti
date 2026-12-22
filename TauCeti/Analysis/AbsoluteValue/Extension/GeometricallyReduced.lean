/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.Analysis.AbsoluteValue.Extension.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.AbsoluteValue.Completion
import TauCeti.RingTheory.Artinian.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Geometric reducedness of the completions of a finite extension

Let `v` be a real absolute value of a field `K` whose completion `K_v` is geometrically reduced
over `K`. For a discrete valuation ring with fraction field `K` this says that the ring is
excellent. This file shows that the property passes to every absolute value `w` of a finite
extension `L / K` lying over `v`: the completion `L_w` is a quotient of `K_v ⊗[K] L`, because the
image of `K_v ⊗[K] L` in `L_w` is closed and contains `L`.

The property depends only on the equivalence class of `v`, so it also holds for the normalized
absolute values `AbsoluteValue.normalizedExtension` of `L`.

## Main results

* `AbsoluteValue.isGeometricallyReduced_completion_of_liesOver`: if `K_v` is geometrically reduced
  over `K` and `w` lies over the nontrivial `v`, then `L_w` is geometrically reduced over `L`.
* `AbsoluteValue.IsEquiv.isGeometricallyReduced_completion_iff`: the property depends only on the
  equivalence class of the absolute value.
* `AbsoluteValue.isGeometricallyReduced_completion_normalizedExtension`: the property for the
  normalized absolute values above `v`.
-/

public section

open scoped TensorProduct

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

/-- Whether the completion of `K` at `v` is geometrically reduced over `K` depends only on the
equivalence class of `v`. -/
theorem IsEquiv.isGeometricallyReduced_completion_iff {w : AbsoluteValue K ℝ} (h : v.IsEquiv w) :
    Algebra.IsGeometricallyReduced K v.Completion ↔ Algebra.IsGeometricallyReduced K w.Completion :=
  ⟨fun _ ↦ .of_algEquiv h.completionEquiv.toAlgEquiv,
    fun _ ↦ .of_algEquiv h.completionEquiv.symm.toAlgEquiv⟩

variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `L / K` be a finite extension and `w` an absolute value of `L` over a nontrivial absolute
value `v` of `K`. If the completion of `K` at `v` is geometrically reduced over `K`, then the
completion of `L` at `w` is geometrically reduced over `L`. -/
theorem isGeometricallyReduced_completion_of_liesOver (hv : v.IsNontrivial)
    (w : AbsoluteValue L ℝ) [w.LiesOver v] [Algebra.IsGeometricallyReduced K v.Completion] :
    Algebra.IsGeometricallyReduced L w.Completion := by
  let := Completion.normedAlgebraOfLiesOver v w
  let φ : v.Completion ⊗[K] L →ₐ[v.Completion] w.Completion :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) (IsScalarTower.toAlgHom K L w.Completion)
      fun _ _ ↦ .all _ _
  have hφ (y : L) : φ (1 ⊗ₜ y) = algebraMap L w.Completion y := by simp [φ]
  -- The image of `φ` is finite-dimensional over the complete field `v.Completion`, hence closed,
  -- and it contains the dense subfield `L`.
  have hsurj : Function.Surjective φ := by
    obtain ⟨c, hc0, hc1⟩ := hv
    let : NontriviallyNormedField v.Completion := .ofNormNeOne
      ⟨algebraMap K v.Completion c, by simpa using hc0, by rwa [Completion.norm_algebraMap]⟩
    have hclosed : IsClosed (φ.toLinearMap.range : Set w.Completion) :=
      Submodule.isClosed_of_finiteDimensional _
    refine fun x ↦ closure_minimal ?_ hclosed (Completion.denseRange_algebraMap w x)
    rintro _ ⟨y, rfl⟩
    exact ⟨1 ⊗ₜ y, hφ y⟩
  have : IsArtinianRing (v.Completion ⊗[K] L) := .of_finite v.Completion _
  have := TauCeti.isGeometricallyReduced_tensorProduct_right (R := K) (A := v.Completion) L
  let ψ : v.Completion ⊗[K] L →ₐ[L] w.Completion :=
    { φ.toRingHom with
      commutes' := fun y ↦ by
        rw [Algebra.TensorProduct.right_algebraMap_apply]
        exact hφ y }
  exact .of_surjective ψ hsurj

/-- If the completion of `K` at the nontrivial nonarchimedean absolute value `v` is geometrically
reduced over `K`, then the completion of a finite extension `L` at each normalized absolute value
above `v` is geometrically reduced over `L`. -/
theorem isGeometricallyReduced_completion_normalizedExtension (hv : IsNonarchimedean v)
    (hv' : v.IsNontrivial) [Algebra.IsGeometricallyReduced K v.Completion]
    (P : MaximalSpectrum (v.Completion ⊗[K] L)) :
    Algebra.IsGeometricallyReduced L (normalizedExtension hv P).Completion :=
  (isEquiv_normalizedExtension hv P).isGeometricallyReduced_completion_iff.mp
    (isGeometricallyReduced_completion_of_liesOver hv' _)

end AbsoluteValue
