/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Regularity of sections over an open set

A section `s : (x : U) → V x` of a fibre bundle `V` over an open set `U` of a manifold `M` is
`C^n` at a point of `U` exactly when any section `σ` of `V` over all of `M` that agrees with `s` on
`U` is `C^n` there (`TauCeti.contMDiffAt_mk_subtype_iff`), since `U` is an open submanifold. This
reads regularity of sections over open sets, for instance the sections of a sheaf, from lemmas
about sections over the whole base, applied to an extension of `s` such as its extension by zero
`TauCeti.extendSectionByZero s`, for which the agreement is automatic
(`TauCeti.contMDiffAt_mk_subtype_iff_extendSectionByZero`).
-/

public section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] {V : M → Type*}

section ExtendByZero

variable [∀ x, Zero (V x)]

/-- The extension by zero of a section over an open set `U` to a section over the whole base,
equal to `s` on `U` and to `0` off `U`. -/
noncomputable def extendSectionByZero {U : Opens M} (s : (x : U) → V x) (x : M) : V x :=
  open Classical in if h : x ∈ U then s ⟨x, h⟩ else 0

/-- The extension by zero of `s` takes the value of `s` at a point of `U`. -/
theorem extendSectionByZero_of_mem {U : Opens M} (s : (x : U) → V x) {x : M} (hx : x ∈ U) :
    extendSectionByZero s x = s ⟨x, hx⟩ :=
  dite_eq_left hx

/-- The extension by zero of `s` agrees with `s` on `U`. -/
@[simp]
theorem extendSectionByZero_apply_coe {U : Opens M} (s : (x : U) → V x) (x : U) :
    extendSectionByZero s x = s x :=
  extendSectionByZero_of_mem s x.property

/-- The extension by zero of `s` vanishes off `U`. -/
theorem extendSectionByZero_of_notMem {U : Opens M} (s : (x : U) → V x) {x : M} (hx : x ∉ U) :
    extendSectionByZero s x = 0 :=
  dite_eq_right hx

end ExtendByZero

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- A section over an open set is `C^n` at a point exactly when any section of the whole bundle
that agrees with it on the open set is `C^n` there. -/
theorem contMDiffAt_mk_subtype_iff {U : Opens M} (s : (x : U) → V x) (σ : ∀ x, V x)
    (hσ : ∀ x : U, σ x = s x) (x : U) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y : U ↦ TotalSpace.mk' F (y : M) (s y)) x ↔
      ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (σ y)) x := by
  have : (fun y : U ↦ TotalSpace.mk' F (y : M) (s y)) =
      fun y : U ↦ TotalSpace.mk' F (y : M) (σ y) :=
    funext fun y ↦ by rw [hσ]
  rw [this]
  exact contMDiffAt_subtype_iff (f := fun y ↦ TotalSpace.mk' F y (σ y))

/-- A section over an open set is `C^n` at a point exactly when its extension by zero is. -/
theorem contMDiffAt_mk_subtype_iff_extendSectionByZero [∀ x, Zero (V x)] {U : Opens M}
    (s : (x : U) → V x) (x : U) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y : U ↦ TotalSpace.mk' F (y : M) (s y)) x ↔
      ContMDiffAt I (I.prod 𝓘(𝕜, F)) n
        (fun y ↦ TotalSpace.mk' F y (extendSectionByZero s y)) x :=
  contMDiffAt_mk_subtype_iff s _ (extendSectionByZero_apply_coe s) x

end TauCeti
