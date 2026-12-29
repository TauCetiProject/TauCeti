/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesMap
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Homotopy
import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Adjoints of maps into the James reduced product

Let `(X, x₀)` be a pointed space whose basepoint is the zero set of a continuous function
`X → ℝ≥0`, for instance a CW complex. A based map `φ : A → J X` into the James reduced product gives
a based map `A → Ω(ΣX)` through the James map `j`, hence by adjunction a based map `ΣA → ΣX`,
`[a, s] ↦ j(φ a)(s)` (`TauCeti.JamesReducedProduct.suspensionAdjoint`). If the values of `φ` are
one-letter words, this is the suspension of the map `A → X`
(`TauCeti.JamesReducedProduct.suspensionAdjoint_eq_reducedSuspensionMap`).

## Main definitions

* `TauCeti.JamesReducedProduct.suspensionAdjoint`: the map `ΣA → ΣX` adjoint to `A → J X`.

## Main results

* `TauCeti.JamesReducedProduct.suspensionAdjoint_comp_reducedSuspensionMap`: naturality of the
  adjoint in `A`.
* `TauCeti.JamesReducedProduct.reducedSuspensionMap_comp_suspensionAdjoint_homotopicRel`:
  naturality of the adjoint in `X`, up to based homotopy and for arbitrary lengths of the meridians.
* `TauCeti.JamesReducedProduct.suspensionAdjoint_homotopicRel`: up to based homotopy, the adjoint
  does not depend on the lengths of the meridians used by the James map.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.I.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII.2.
-/

public section

noncomputable section

universe u v w

open Set
open scoped unitInterval NNReal

namespace TauCeti

namespace JamesReducedProduct

open ReducedSuspension (basepoint)

variable {X : Type u} [TopologicalSpace X] {x₀ : X}
variable {A : Type v} [TopologicalSpace A] {a₀ : A} {B : Type w} [TopologicalSpace B] {b₀ : B}
  (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 ↔ x = x₀)

/-- The map `ΣA → ΣX` **adjoint** to a based map `φ : A → J X`: the point `[a, s]` goes to the
value at `s` of the image of `φ a` under the James map `J X → Ωᴹ(ΣX)`, normalized to the unit
interval. The function `u` prescribes the lengths of the meridians in the James map. -/
def suspensionAdjoint (φ : C(A, JamesReducedProduct X x₀)) (hφ : φ a₀ = 1) :
    C(ReducedSuspension A a₀, ReducedSuspension X x₀) :=
  ReducedSuspension.ofLoop ⟨fun a ↦ (jamesMap u hu (φ a)).toPath, by fun_prop⟩ (by simp [hφ])

@[simp]
theorem suspensionAdjoint_mk (φ : C(A, JamesReducedProduct X x₀)) (hφ : φ a₀ = 1) (p : A × I) :
    suspensionAdjoint u hu φ hφ (.mk p) = (jamesMap u hu (φ p.1)).toPath p.2 :=
  ReducedSuspension.ofLoop_mk _ _ p

@[simp]
theorem suspensionAdjoint_basepoint (φ : C(A, JamesReducedProduct X x₀)) (hφ : φ a₀ = 1) :
    suspensionAdjoint u hu φ hφ basepoint = basepoint :=
  ReducedSuspension.ofLoop_basepoint _ _

/-- The adjoint is natural in the source. -/
theorem suspensionAdjoint_comp_reducedSuspensionMap (φ : C(A, JamesReducedProduct X x₀))
    (hφ : φ a₀ = 1) (f : C(B, A)) (hf : f b₀ = a₀) :
    (suspensionAdjoint u hu φ hφ).comp (ReducedSuspension.map f hf) =
      suspensionAdjoint u hu (φ.comp f) (by rw [ContinuousMap.comp_apply, hf, hφ]) :=
  ReducedSuspension.continuousMap_ext fun p ↦ by simp

/-- The adjoint of a family of one-letter words is the suspension of the family of letters. -/
theorem suspensionAdjoint_eq_reducedSuspensionMap (φ : C(A, JamesReducedProduct X x₀)) (g : C(A, X))
    (hg : g a₀ = x₀) (h : ∀ a, φ a = letter (g a)) :
    suspensionAdjoint u hu φ (by rw [h, hg, letter_basepoint]) = ReducedSuspension.map g hg :=
  ReducedSuspension.continuousMap_ext fun p ↦ by
    rw [suspensionAdjoint_mk, h, toPath_jamesMap_letter, ReducedSuspension.meridian_apply,
      ReducedSuspension.map_mk]

/-- The adjoint of the constant map at the empty word is constant. -/
theorem suspensionAdjoint_eq_const (φ : C(A, JamesReducedProduct X x₀)) (h : ∀ a, φ a = 1) :
    suspensionAdjoint u hu φ (h a₀) = .const _ basepoint :=
  ReducedSuspension.continuousMap_ext fun p ↦ by simp [h]

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y}

/-- **Naturality of the adjoint in the target**, up to based homotopy: for a based map `g : X → Y`,
the composite of the adjoint of `φ : A → J X` with `Σg` is homotopic to the adjoint of `J g ∘ φ`,
whatever the lengths `u` and `u'` of the meridians. -/
theorem reducedSuspensionMap_comp_suspensionAdjoint_homotopicRel
    (φ : C(A, JamesReducedProduct X x₀)) (hφ : φ a₀ = 1) (g : C(X, Y)) (hg : g x₀ = y₀)
    (u' : C(Y, ℝ≥0)) (hu' : ∀ y, u' y = 0 ↔ y = y₀) :
    ((ReducedSuspension.map g hg).comp (suspensionAdjoint u hu φ hφ)).HomotopicRel
      (suspensionAdjoint u' hu' ((map g hg).toContinuousMap.comp φ) (by simp [hφ]))
      {(basepoint : ReducedSuspension A a₀)} := by
  have h := (jamesMap_comp_map_homotopicWith u hu g hg u' hu').homotopicRel_one.symm.precomp φ
  replace h := h.mono (T := {a₀}) (singleton_subset_iff.2 hφ)
  have h' := (h.comp_continuousMap ⟨_, MooreLoopSpace.continuous_toPath⟩).reducedSuspension_ofLoop
    (by simp [hφ]) (by simp [hφ])
  convert h' using 1
  · exact ReducedSuspension.continuousMap_ext fun p ↦ by simp [MooreLoopSpace.toPath_apply]
  · exact ReducedSuspension.continuousMap_ext fun p ↦ by simp

/-- **The adjoint does not depend on the lengths of the meridians**, up to based homotopy. -/
theorem suspensionAdjoint_homotopicRel (φ : C(A, JamesReducedProduct X x₀)) (hφ : φ a₀ = 1)
    (u' : C(X, ℝ≥0)) (hu' : ∀ x, u' x = 0 ↔ x = x₀) :
    (suspensionAdjoint u hu φ hφ).HomotopicRel (suspensionAdjoint u' hu' φ hφ)
      {(basepoint : ReducedSuspension A a₀)} := by
  have h := reducedSuspensionMap_comp_suspensionAdjoint_homotopicRel u hu φ hφ (.id X)
    (ContinuousMap.id_apply x₀) u' hu'
  have hφ' : (map (.id X) (ContinuousMap.id_apply x₀)).toContinuousMap.comp φ = φ :=
    ContinuousMap.ext fun a ↦ by simp
  have hid : ReducedSuspension.map (.id X) (ContinuousMap.id_apply x₀) =
      .id (ReducedSuspension X x₀) := ReducedSuspension.map_id
  simpa only [hφ', hid, ContinuousMap.id_comp] using h

end JamesReducedProduct

end TauCeti
