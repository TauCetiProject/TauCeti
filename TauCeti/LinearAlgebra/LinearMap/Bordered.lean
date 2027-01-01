/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Bordering a map with a one-dimensional kernel and cokernel

Let `D : M →ₗ[R] N` have kernel the line through `v` and range the kernel of a linear form `φ`.
Choosing `ℓ` with `ℓ v = 1` and `c` with `φ c = 1`, the rank-one correction
`D + ℓ ⊗ c : h ↦ D h + ℓ h • c` is bijective: `φ` recovers `ℓ h` from `D h + ℓ h • c`, which kills
the kernel, and `c` spans a complement of the range. This is the derivative of the chart in a
Lyapunov–Schmidt reduction at a point where the linearization has one-dimensional kernel and
cokernel.

The same data border `D` to the block map `(h, r) ↦ (D h + r • c, ℓ h)` from `M × R` to `N × R`,
which is bijective as well. It stabilizes `D` by the line through `c` and reads the solutions of
`D h + r • c = 0` through the coordinate `ℓ`; for an operator between Banach spaces it is a kernel
chart of the Fredholm determinant line. Conversely, if the block map of some `T` is bijective and
`T u = a • c` with `ℓ u = 1` and `a` a unit, then `T` itself is bijective.

## Main results

* `LinearMap.injective_add_smulRight`: `D + ℓ ⊗ c` is injective when `ker D` is the line through
  `v`, `φ ∘ D = 0`, `ℓ v = 1` and `φ c = 1`.
* `LinearMap.surjective_add_smulRight`: `D + ℓ ⊗ c` is onto when `D v = 0`, `range D = ker φ`,
  `ℓ v = 1` and `φ c = 1`.
* `LinearMap.bijective_add_smulRight`: both together.
* `LinearMap.injective_coprod_smulRight_prod`: the block map `(h, r) ↦ (D h + r • c, ℓ h)` is
  injective when `ker D` lies in the line through `v`, `φ ∘ D = 0`, `ℓ v = 1` and `φ c = 1`.
* `LinearMap.bijective_coprod_smulRight_prod`: the block map `(h, r) ↦ (D h + r • c, ℓ h)` is
  bijective when `ker D` is the line through `v`, `range D = ker φ`, `ℓ v = 1` and `φ c = 1`.
* `LinearMap.eq_neg_mul_of_injective_coprod_smulRight_prod`: if the block map of `T` is injective
  and `T u = a • c` with `ℓ u = 1`, then every solution of `T h + r • c = 0` has `r = -(ℓ h * a)`.
* `LinearMap.bijective_of_bijective_coprod_smulRight_prod`: a map whose block map is bijective
  and which sends a vector `u` with `ℓ u = 1` to a unit multiple of `c` is bijective.
-/

public section

namespace LinearMap

open Function

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {D : M →ₗ[R] N} {v : M} {φ : N →ₗ[R] R} {ℓ : M →ₗ[R] R} {c : N}

/-- If the kernel of `D` is the line through `v`, `φ` vanishes on the range of `D`, `ℓ v = 1` and
`φ c = 1`, then `h ↦ D h + ℓ h • c` is injective. -/
theorem injective_add_smulRight (hker : ker D = R ∙ v) (hφ : ∀ y, φ (D y) = 0) (hℓ : ℓ v = 1)
    (hc : φ c = 1) : Injective (D + ℓ.smulRight c) := by
  refine (injective_iff_map_eq_zero _).2 fun h hz ↦ ?_
  rw [LinearMap.add_apply, smulRight_apply] at hz
  have hℓh : ℓ h = 0 := by simpa [hφ, hc] using congrArg φ hz
  have hDh : h ∈ ker D := by simpa [hℓh] using hz
  rw [hker, Submodule.mem_span_singleton] at hDh
  obtain ⟨r, rfl⟩ := hDh
  simp_all

/-- If the range of `D` is the kernel of `φ`, `D v = 0`, `ℓ v = 1` and `φ c = 1`, then
`h ↦ D h + ℓ h • c` is onto. -/
theorem surjective_add_smulRight (hv : D v = 0) (hrange : range D = ker φ) (hℓ : ℓ v = 1)
    (hc : φ c = 1) : Surjective (D + ℓ.smulRight c) := by
  intro z
  obtain ⟨h₀, hh₀⟩ : z - φ z • c ∈ range D := by
    rw [hrange, mem_ker]
    simp [hc]
  refine ⟨h₀ + (φ z - ℓ h₀) • v, ?_⟩
  rw [LinearMap.add_apply, smulRight_apply]
  simp only [map_add, map_smul, hv, smul_zero, add_zero, hh₀, hℓ,
    smul_eq_mul, mul_one, add_sub_cancel, sub_add_cancel]

/-- **Bordering a map with one-dimensional kernel and cokernel.** If the kernel of `D` is the line
through `v`, the range of `D` is the kernel of `φ`, `ℓ v = 1` and `φ c = 1`, then
`h ↦ D h + ℓ h • c` is bijective. -/
theorem bijective_add_smulRight (hker : ker D = R ∙ v) (hrange : range D = ker φ)
    (hℓ : ℓ v = 1) (hc : φ c = 1) : Bijective (D + ℓ.smulRight c) :=
  ⟨injective_add_smulRight hker (fun y ↦ mem_ker.1 (hrange ▸ mem_range_self D y)) hℓ hc,
    surjective_add_smulRight (mem_ker.1 (hker ▸ Submodule.mem_span_singleton_self v)) hrange hℓ
      hc⟩

/-- If the kernel of `D` lies in the line through `v`, `φ` vanishes on the range of `D`, `ℓ v = 1`
and `φ c = 1`, then the block map `(h, r) ↦ (D h + r • c, ℓ h)` is injective. -/
theorem injective_coprod_smulRight_prod (hker : ker D ≤ R ∙ v) (hφ : ∀ y, φ (D y) = 0)
    (hℓ : ℓ v = 1) (hc : φ c = 1) :
    Injective ((D.coprod ((LinearMap.id : R →ₗ[R] R).smulRight c)).prod (ℓ ∘ₗ fst R M R)) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨h, r⟩ hz ↦ ?_
  simp only [coe_prod, Function.prod_apply, coprod_apply, smulRight_apply, id_apply, comp_apply,
    fst_apply, Prod.mk_eq_zero] at hz
  -- `φ` kills the range of `D`, so `r = 0`; then `h` is a multiple of `v` with `ℓ h = 0`.
  obtain rfl : r = 0 := by simpa [hφ, hc] using congrArg φ hz.1
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hker (by simpa using hz.1))
  obtain rfl : a = 0 := by simpa [hℓ] using hz.2
  simp

/-- **The block bordering of a map with one-dimensional kernel and cokernel.** If the kernel of
`D` is the line through `v`, the range of `D` is the kernel of `φ`, `ℓ v = 1` and `φ c = 1`, then
`(h, r) ↦ (D h + r • c, ℓ h)` is bijective. -/
theorem bijective_coprod_smulRight_prod (hker : ker D = R ∙ v) (hrange : range D = ker φ)
    (hℓ : ℓ v = 1) (hc : φ c = 1) :
    Bijective ((D.coprod ((LinearMap.id : R →ₗ[R] R).smulRight c)).prod (ℓ ∘ₗ fst R M R)) := by
  have hDv : D v = 0 := mem_ker.1 (hker ▸ Submodule.mem_span_singleton_self v)
  refine ⟨injective_coprod_smulRight_prod hker.le
    (fun y ↦ mem_ker.1 (hrange ▸ mem_range_self D y)) hℓ hc, fun ⟨z, b⟩ ↦ ?_⟩
  · -- `z - φ z • c` lies in the kernel of `φ`, the range of `D`.
    obtain ⟨h₀, hh₀⟩ : z - φ z • c ∈ range D := by
      rw [hrange, mem_ker]
      simp [hc]
    refine ⟨(h₀ + (b - ℓ h₀) • v, φ z), Prod.ext ?_ ?_⟩
    · simp [hDv, hh₀]
    · simp [hℓ]

/-- **Solutions read through the block bordering.** If `(h, r) ↦ (T h + r • c, ℓ h)` is injective
and `T u = a • c` for some `u` with `ℓ u = 1`, then every solution of `T h + r • c = 0` has
`r = -(ℓ h * a)`: right multiplication by `a` reduces `T`. -/
theorem eq_neg_mul_of_injective_coprod_smulRight_prod {T : M →ₗ[R] N}
    (hT : Injective ((T.coprod ((LinearMap.id : R →ₗ[R] R).smulRight c)).prod (ℓ ∘ₗ fst R M R)))
    {u : M} {a : R} (hu : T u = a • c) (hℓu : ℓ u = 1) {h : M} {r : R} (hhr : T h + r • c = 0) :
    r = -(ℓ h * a) := by
  -- The block map sends both `(h, r)` and `(ℓ h • u, -(ℓ h a))` to `(0, ℓ h)`.
  have h₁ := hT (a₁ := (h, r)) (a₂ := (ℓ h • u, -(ℓ h * a))) (by simp [hu, hhr, hℓu, smul_smul])
  exact congrArg Prod.snd h₁

/-- **Bijectivity from the block bordering.** If `(h, r) ↦ (T h + r • c, ℓ h)` is bijective and
`T u = a • c` for some `u` with `ℓ u = 1` and a unit `a`, then `T` is bijective. -/
theorem bijective_of_bijective_coprod_smulRight_prod {T : M →ₗ[R] N}
    (hT : Bijective ((T.coprod ((LinearMap.id : R →ₗ[R] R).smulRight c)).prod (ℓ ∘ₗ fst R M R)))
    {u : M} {a : R} (hu : T u = a • c) (hℓu : ℓ u = 1) (ha : IsUnit a) : Bijective T := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun h hh ↦ ?_, fun z ↦ ?_⟩
  · -- `(h, 0)` solves the bordered equation, so `ℓ h * a = 0`; hence the block map kills it.
    have h₀ := eq_neg_mul_of_injective_coprod_smulRight_prod hT.1 hu hℓu (h := h) (r := 0)
      (by simpa using hh)
    have hℓh : ℓ h = 0 := ha.mul_left_eq_zero.1 (neg_eq_zero.1 h₀.symm)
    exact congrArg Prod.fst (hT.1 (a₁ := (h, 0)) (a₂ := 0) (by simp [hh, hℓh]))
  · obtain ⟨⟨h, r⟩, hhr⟩ := hT.2 (z, 0)
    have hz : T h + r • c = z := by simpa using congrArg Prod.fst hhr
    refine ⟨h + (r * ↑ha.unit⁻¹) • u, ?_⟩
    rw [map_add, map_smul, hu, smul_smul, mul_assoc, IsUnit.val_inv_mul, mul_one, hz]

end LinearMap
