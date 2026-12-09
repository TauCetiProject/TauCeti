/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# An operator together with the quotient map of a subspace

Let `X` and `Y` be topological modules, `S` a submodule of `X` and `L : X → Y` a continuous
linear map. If the restriction of `L` to `S` is a continuous linear isomorphism onto `Y`, then
`v ↦ (L v, [v])` is a continuous linear isomorphism of `X` onto `Y × X ⧸ S`.

This is the passage from a boundary-value problem with homogeneous boundary values to the one with
arbitrary boundary values: `S` is the space of the functions vanishing on the boundary, the
quotient `X ⧸ S` is the space of the boundary values, and `L v = f`, `[v] = [φ]` is solved by
`v = φ + w` with `w ∈ S` and `L w = f - L φ`.

## Main declarations

* `ContinuousLinearMap.isInvertible_prod_mkQL`: the isomorphism.
* `ContinuousLinearMap.inverse_prod_mkQL_apply`: its inverse sends `(f, [φ])` to
  `φ + w`, where `w ∈ S` solves `L w = f - L φ`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [Ring 𝕜]
  {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
  {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y]
  {S : Submodule 𝕜 X} {L : X →L[𝕜] Y}

/-- If a continuous linear map restricts to a continuous linear isomorphism from a submodule
`S` onto its codomain, its product with the quotient map by `S` is invertible. -/
theorem isInvertible_prod_mkQL (hL : (L ∘L S.subtypeL).IsInvertible) :
    (L.prod S.mkQL).IsInvertible := by
  let B : Y →L[𝕜] X := S.subtypeL ∘L (L ∘L S.subtypeL).inverse
  let P : X →L[𝕜] X := .id 𝕜 X - B ∘L L
  have hP : S ≤ P.ker := by
    intro x hx
    change x - ((L ∘L S.subtypeL).inverse (L x) : X) = 0
    have h := hL.inverse_apply_self (⟨x, hx⟩ : S)
    exact sub_eq_zero.2 (congrArg Subtype.val h).symm
  let Q : X ⧸ S →L[𝕜] X := S.liftQL P hP
  let G : Y × X ⧸ S →L[𝕜] X := B ∘L .fst 𝕜 Y (X ⧸ S) + Q ∘L .snd 𝕜 Y (X ⧸ S)
  have hleft : G ∘L L.prod S.mkQL = .id 𝕜 X := by
    ext x
    change B (L x) + P x = x
    simp [P]
  have hsurj : Function.Surjective (L.prod S.mkQL) := by
    rintro ⟨f, b⟩
    obtain ⟨φ, rfl⟩ := S.mkQ_surjective b
    obtain ⟨w, hw⟩ := hL.surjective (f - L φ)
    refine ⟨φ + w, ?_⟩
    have hw' : L w = f - L φ := hw
    rw [prod_apply, map_add, map_add, hw', Submodule.mkQL_apply, Submodule.mkQL_apply,
      Submodule.mkQ_apply (p := S) (w : X), (Submodule.Quotient.mk_eq_zero S).2 w.property]
    simp
  refine IsInvertible.of_inverse ?_ hleft
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  have h := congrArg (fun A : X →L[𝕜] X ↦ A x) hleft
  exact congrArg (L.prod S.mkQL) h

/-- The inverse of `v ↦ (L v, [v])` sends `(f, [φ])` to `φ + w`, where `w ∈ S` is the solution of
`L w = f - L φ`. -/
theorem inverse_prod_mkQL_apply (hL : (L ∘L S.subtypeL).IsInvertible) (f : Y) (φ : X) :
    (L.prod S.mkQL).inverse (f, S.mkQL φ) = φ + ((L ∘L S.subtypeL).inverse (f - L φ) : X) := by
  rw [(isInvertible_prod_mkQL hL).inverse_apply_eq]
  have hw : L ((L ∘L S.subtypeL).inverse (f - L φ) : X) = f - L φ :=
    hL.self_apply_inverse (f - L φ)
  rw [prod_apply, map_add, map_add, hw, Submodule.mkQL_apply, Submodule.mkQL_apply,
    Submodule.mkQ_apply (p := S) ((L ∘L S.subtypeL).inverse (f - L φ) : X),
    (Submodule.Quotient.mk_eq_zero S).2 (Subtype.property _)]
  simp

end ContinuousLinearMap
