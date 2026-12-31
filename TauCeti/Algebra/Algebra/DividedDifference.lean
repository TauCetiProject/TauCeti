/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Constructions
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Tactic.NoncommRing

/-!
# Divided differences of an endomorphism of a deformation

Let `π : A → B` be a homomorphism of associative `R`-algebras whose kernel consists of left
multiples `h * a` of a left regular element `h`; for instance `h` is central and regular and
`B = A / h A`, so that `A` is a deformation of `B` with parameter `h`. Let `α` be an algebra
endomorphism of `A`. If `x : A` has the same image in `B` as `α x`, then `α x - x = h * q` for a
unique `q`, and the *divided difference* of `α` at `x` is the class

`π ((α x - x) / h)`

in `B`. This file defines it as an `R`-linear map on the subalgebra of all such `x`
(`AlgHom.dividedDifference`). It is the first-order term in `h` of the motion of `x` under `α`.

For central `h` it is a derivation along `π` (`AlgHom.dividedDifference_mul`). If moreover `α`
fixes `h`, replacing `x` by another lift `x + h * b` of the same element of `B` changes the divided
difference by `π (α b) - π b` (`AlgHom.dividedDifference_eq_add_of_eq_add_mul`). For a composite
`α ∘ β`, where `α` fixes `h` and induces `α'` on `B`, the divided differences satisfy the cocycle
law `D_(α ∘ β) x = D_α x + α' (D_β x)` (`AlgHom.dividedDifference_comp`).

The companion construction for the commutator with a lift of a central element, instead of an
endomorphism, is `AlgHom.centerDividedCommutator`.
-/

public section

namespace AlgHom

variable {R A B : Type*} [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (π : A →ₐ[R] B) (h : A) (hregular : IsLeftRegular h)
  (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)

include hkernel in
/-- If `α x` and `x` have the same image under `π`, their difference is divisible by `h`. -/
theorem exists_mul_eq_sub_of_mem_equalizer {α : A →ₐ[R] A} {x : A}
    (hx : x ∈ equalizer (π.comp α) π) : ∃ q : A, h * q = α x - x :=
  hkernel _ <| by rwa [map_sub, sub_eq_zero, ← comp_apply, ← mem_equalizer]

/-- **The divided difference** `x ↦ π ((α x - x) / h)` of an algebra endomorphism `α`, on the
subalgebra of the elements `x` with `π (α x) = π x`. -/
noncomputable def dividedDifference (α : A →ₐ[R] A) : equalizer (π.comp α) π →ₗ[R] B :=
  π.toLinearMap ∘ₗ LinearMap.codRestrictOfInjective
    (α.toLinearMap ∘ₗ (equalizer (π.comp α) π).val.toLinearMap -
      (equalizer (π.comp α) π).val.toLinearMap)
    (LinearMap.mulLeft R h) hregular
    fun x ↦ by simpa using exists_mul_eq_sub_of_mem_equalizer π h hkernel x.property

variable {α β : A →ₐ[R] A}

/-- **The divided difference is computed by any solution** `q` of `h * q = α x - x`. -/
theorem dividedDifference_eq_of_mul_eq {x : equalizer (π.comp α) π} {q : A}
    (hq : h * q = α x - x) : dividedDifference π h hregular hkernel α x = π q := by
  refine congrArg π (hregular (.trans ?_ hq.symm))
  simpa using LinearMap.codRestrictOfInjective_comp_apply
    (α.toLinearMap ∘ₗ (equalizer (π.comp α) π).val.toLinearMap -
      (equalizer (π.comp α) π).val.toLinearMap)
    (LinearMap.mulLeft R h) hregular _ x

/-- The divided difference vanishes at an element fixed by the endomorphism. -/
theorem dividedDifference_eq_zero {x : equalizer (π.comp α) π} (hx : α x = x) :
    dividedDifference π h hregular hkernel α x = 0 := by
  rw [dividedDifference_eq_of_mul_eq π h hregular hkernel (q := 0) (by simp [hx]), map_zero]

/-- The divided difference vanishes on scalars. -/
@[simp]
theorem dividedDifference_algebraMap (r : R) :
    dividedDifference π h hregular hkernel α (algebraMap R _ r) = 0 :=
  dividedDifference_eq_zero π h hregular hkernel (by simp)

/-- The divided difference vanishes at `1`. -/
@[simp]
theorem dividedDifference_one : dividedDifference π h hregular hkernel α 1 = 0 :=
  dividedDifference_eq_zero π h hregular hkernel (by simp)

/-- The divided difference of the identity vanishes. -/
@[simp]
theorem dividedDifference_id :
    dividedDifference π h hregular hkernel (AlgHom.id R A) = 0 :=
  LinearMap.ext fun _ ↦ dividedDifference_eq_zero π h hregular hkernel rfl

/-- **The Leibniz rule.** The divided difference by a central element is a derivation along `π`. -/
theorem dividedDifference_mul (hcentral : h ∈ Subalgebra.center R A)
    (x y : equalizer (π.comp α) π) :
    dividedDifference π h hregular hkernel α (x * y) =
      π x * dividedDifference π h hregular hkernel α y +
        dividedDifference π h hregular hkernel α x * π y := by
  obtain ⟨p, hp⟩ := exists_mul_eq_sub_of_mem_equalizer π h hkernel x.property
  obtain ⟨q, hq⟩ := exists_mul_eq_sub_of_mem_equalizer π h hkernel y.property
  have hx : π (α x) = π x := by simpa only [mem_equalizer, comp_apply] using x.property
  have hcomm : h * (α x * q) = α x * (h * q) := by
    rw [← mul_assoc, ← Subalgebra.mem_center_iff.1 hcentral (α x), mul_assoc]
  rw [dividedDifference_eq_of_mul_eq π h hregular hkernel hp,
    dividedDifference_eq_of_mul_eq π h hregular hkernel hq,
    dividedDifference_eq_of_mul_eq π h hregular hkernel (q := α x * q + p * y), map_add, map_mul,
    map_mul, hx]
  rw [mul_add, hcomm, hq, ← mul_assoc, hp, Subalgebra.coe_mul, map_mul]
  noncomm_ring

/-- If `α` induces `α'` on `B`, an element which neither `α` nor `β` moves modulo the kernel of `π`
is not moved by `α ∘ β`. -/
theorem mem_equalizer_comp {α' : B → B} (hα' : ∀ a, π (α a) = α' (π a)) {x : A}
    (hx : x ∈ equalizer (π.comp α) π) (hx' : x ∈ equalizer (π.comp β) π) :
    x ∈ equalizer (π.comp (α.comp β)) π := by
  rw [mem_equalizer, comp_apply] at hx hx' ⊢
  rw [comp_apply, hα', hx', ← hα', hx]

section Fixed

variable (hα : α h = h)
include hα

/-- **Change of lift.** Replacing `x` by the lift `x + h * b` of the same element adds
`π (α b) - π b` to the divided difference. -/
theorem dividedDifference_eq_add_of_eq_add_mul {x y : equalizer (π.comp α) π} {b : A}
    (hxy : (y : A) = x + h * b) :
    dividedDifference π h hregular hkernel α y =
      dividedDifference π h hregular hkernel α x + (π (α b) - π b) := by
  obtain ⟨p, hp⟩ := exists_mul_eq_sub_of_mem_equalizer π h hkernel x.property
  rw [dividedDifference_eq_of_mul_eq π h hregular hkernel hp,
    dividedDifference_eq_of_mul_eq π h hregular hkernel (q := p + (α b - b)), map_add, map_sub]
  rw [mul_add, hp, hxy, map_add, map_mul, hα, mul_sub]
  abel

/-- **The cocycle law.** If `α` fixes `h` and induces `α'` on `B`, the divided difference of `α ∘ β`
is that of `α` plus the image under `α'` of that of `β`. -/
theorem dividedDifference_comp {α' : B → B} (hα' : ∀ a, π (α a) = α' (π a)) {x : A}
    (hx : x ∈ equalizer (π.comp α) π) (hx' : x ∈ equalizer (π.comp β) π) :
    dividedDifference π h hregular hkernel (α.comp β) ⟨x, mem_equalizer_comp π hα' hx hx'⟩ =
      dividedDifference π h hregular hkernel α ⟨x, hx⟩ +
        α' (dividedDifference π h hregular hkernel β ⟨x, hx'⟩) := by
  obtain ⟨p, hp⟩ := exists_mul_eq_sub_of_mem_equalizer π h hkernel hx
  obtain ⟨q, hq⟩ := exists_mul_eq_sub_of_mem_equalizer π h hkernel hx'
  rw [dividedDifference_eq_of_mul_eq π h hregular hkernel (x := ⟨x, hx⟩) hp,
    dividedDifference_eq_of_mul_eq π h hregular hkernel (x := ⟨x, hx'⟩) hq, ← hα', ← map_add]
  refine dividedDifference_eq_of_mul_eq π h hregular hkernel ?_
  have hq' := congrArg α hq
  rw [map_mul, hα, map_sub] at hq'
  rw [mul_add, hp, hq', comp_apply]
  abel

end Fixed

/-- **Continuity.** If multiplication by `h` induces the topology of `A` and `π` is continuous, the
divided difference of a continuous endomorphism is continuous. -/
theorem continuous_dividedDifference [TopologicalSpace A] [ContinuousSub A] [TopologicalSpace B]
    (hinducing : Topology.IsInducing (h * ·)) (hπ : Continuous π) (hα : Continuous α) :
    Continuous (dividedDifference π h hregular hkernel α) := by
  choose q hq using fun x : equalizer (π.comp α) π ↦
    exists_mul_eq_sub_of_mem_equalizer π h hkernel x.property
  have hD : ⇑(dividedDifference π h hregular hkernel α) = π ∘ q :=
    funext fun x ↦ dividedDifference_eq_of_mul_eq π h hregular hkernel (hq x)
  rw [hD]
  refine hπ.comp (hinducing.continuous_iff.2 ?_)
  exact ((hα.comp continuous_subtypeVal).sub continuous_subtypeVal).congr fun x ↦ (hq x).symm

end AlgHom
