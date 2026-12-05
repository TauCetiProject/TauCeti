/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The linear map fixing one summand and rescaling the other

For complementary submodules `p` and `q` of a module `V` and a scalar `s`, the map
`Submodule.interpolationMap p q hpq s` fixes `p` and multiplies `q` by `s`. As `s` runs from `0` to
`1` it interpolates between the projection onto `p` along `q` and the identity, and for `s` a unit
it is invertible. It is used to interpolate between two hyperplanes `p` and `ker f₁` along a
line `q = K ∙ r` complementary to `p` (`Submodule.map_ker_interpolationMap`): the image of `ker f₁`
is the kernel of an explicit linear combination of `f₁` and a linear form `f₀` with kernel `p`.

## Main definitions

* `Submodule.interpolationMap`: the linear map fixing `p` and multiplying `q` by `s`.

## Main results

* `Submodule.interpolationMap_apply_left`, `Submodule.interpolationMap_apply_right`: the action on
  the two summands.
* `Submodule.interpolationMap_one`: at `s = 1` the map is the identity.
* `Submodule.interpolationMap_comp`: the maps compose by multiplying the scalars.
* `Submodule.interpolationMap_bijective`: the map is bijective when `s` is a unit.
* `Submodule.map_ker_interpolationMap`: for `V = p ⊕ K ∙ r`, a linear form `f₀` with kernel `p`
  and a linear form `f₁` with `f₁ r ≠ 0`, the image of `ker f₁` is the kernel of
  `((1 - s) f₁(r)) f₀ + (s f₀(r)) f₁`.
* `Submodule.notMem_of_disjoint_of_mem_left`, `Submodule.notMem_of_disjoint_of_mem_right`: a
  nonzero vector of one of two disjoint submodules does not lie in the other.
-/

public section

noncomputable section

namespace Submodule

section Disjoint

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {p q : Submodule R V} {x : V}

/-- A nonzero vector of `p` does not lie in a submodule `q` disjoint from `p`. -/
theorem notMem_of_disjoint_of_mem_left (h : Disjoint p q) (hx : x ∈ p) (hx₀ : x ≠ 0) : x ∉ q :=
  fun hxq ↦ hx₀ ((disjoint_def.1 h) x hx hxq)

/-- A nonzero vector of `q` does not lie in a submodule `p` disjoint from `q`. -/
theorem notMem_of_disjoint_of_mem_right (h : Disjoint p q) (hx : x ∈ q) (hx₀ : x ≠ 0) : x ∉ p :=
  notMem_of_disjoint_of_mem_left h.symm hx hx₀

end Disjoint

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {p q : Submodule R V}

variable (p q) in
/-- For complementary submodules `p` and `q`, the linear map `v ↦ v - (1 - s) π v`, where `π` is
the projection onto `q` along `p`. It fixes `p` and multiplies `q` by `s`. -/
@[expose] def interpolationMap (hpq : IsCompl p q) (s : R) : V →ₗ[R] V :=
  LinearMap.id - (1 - s) • q.projection p hpq.symm

theorem interpolationMap_apply (hpq : IsCompl p q) (s : R) (v : V) :
    p.interpolationMap q hpq s v = v - (1 - s) • q.projection p hpq.symm v :=
  rfl

theorem interpolationMap_apply_of_mem_left (hpq : IsCompl p q) (s : R) {v : V} (hv : v ∈ p) :
    p.interpolationMap q hpq s v = v := by
  rw [interpolationMap_apply, q.projection_apply_of_mem_right hpq.symm hv, smul_zero, sub_zero]

theorem interpolationMap_apply_of_mem_right (hpq : IsCompl p q) (s : R) {v : V} (hv : v ∈ q) :
    p.interpolationMap q hpq s v = s • v := by
  rw [interpolationMap_apply, q.projection_apply_of_mem_left hpq.symm hv]
  module

/-- The interpolation map fixes `p`. -/
@[simp]
theorem interpolationMap_apply_left (hpq : IsCompl p q) (s : R) (v : p) :
    p.interpolationMap q hpq s v = v :=
  interpolationMap_apply_of_mem_left hpq s v.property

/-- The interpolation map multiplies `q` by `s`. -/
@[simp]
theorem interpolationMap_apply_right (hpq : IsCompl p q) (s : R) (v : q) :
    p.interpolationMap q hpq s v = s • (v : V) :=
  interpolationMap_apply_of_mem_right hpq s v.property

/-- The interpolation map fixes `p`, so it maps `p` onto itself. -/
@[simp]
theorem map_interpolationMap_left (hpq : IsCompl p q) (s : R) :
    p.map (p.interpolationMap q hpq s) = p := by
  ext v
  refine ⟨?_, fun hv ↦ ⟨v, hv, interpolationMap_apply_of_mem_left hpq s hv⟩⟩
  rintro ⟨w, hw, rfl⟩
  rwa [interpolationMap_apply_of_mem_left hpq s hw]

/-- At `s = 1` the interpolation map is the identity. -/
@[simp]
theorem interpolationMap_one (hpq : IsCompl p q) :
    p.interpolationMap q hpq 1 = LinearMap.id := by
  simp [interpolationMap]

/-- The interpolation maps compose by multiplying the scalars. -/
theorem interpolationMap_comp (hpq : IsCompl p q) (s t : R) :
    p.interpolationMap q hpq s ∘ₗ p.interpolationMap q hpq t =
      p.interpolationMap q hpq (s * t) := by
  ext v
  have hP : q.projection p hpq.symm (q.projection p hpq.symm v) = q.projection p hpq.symm v :=
    q.projection_apply_of_mem_left hpq.symm (q.projection_apply_mem hpq.symm v)
  simp only [LinearMap.comp_apply, interpolationMap_apply, map_sub, map_smul, hP]
  module

/-- The interpolation map at a unit `s` is bijective, with inverse the interpolation map at
`s⁻¹`. -/
theorem interpolationMap_bijective (hpq : IsCompl p q) {s : R} (hs : IsUnit s) :
    Function.Bijective (p.interpolationMap q hpq s) := by
  have h₁ : s * ↑hs.unit⁻¹ = 1 := hs.mul_val_inv
  have h₂ : ↑hs.unit⁻¹ * s = 1 := hs.val_inv_mul
  refine Function.bijective_iff_has_inverse.2 ⟨p.interpolationMap q hpq ↑hs.unit⁻¹, fun v ↦ ?_,
    fun v ↦ ?_⟩
  · rw [← LinearMap.comp_apply, interpolationMap_comp, h₂, interpolationMap_one, LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, interpolationMap_comp, h₁, interpolationMap_one, LinearMap.id_apply]

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p q : Submodule K V}

/-- For `V = p ⊕ K ∙ r`, the projection onto `K ∙ r` along `p` sends `w` to `c r` for some `c`, and
a linear form with kernel `p` takes the value `c f₀(r)` at `w`. -/
private theorem exists_projection_eq_smul (hpq : IsCompl p q) {f₀ : V →ₗ[K] K}
    (hf₀ : LinearMap.ker f₀ = p) {r : V} (hq : q = K ∙ r) (w : V) :
    ∃ c : K, q.projection p hpq.symm w = c • r ∧ f₀ w = c * f₀ r := by
  have hmem : q.projection p hpq.symm w ∈ K ∙ r := by
    rw [← hq]
    exact q.projection_apply_mem hpq.symm w
  obtain ⟨c, hc⟩ := mem_span_singleton.1 hmem
  have hp : w - q.projection p hpq.symm w ∈ LinearMap.ker f₀ :=
    hf₀ ▸ q.sub_projection_mem hpq.symm w
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hp
  exact ⟨c, hc.symm, by rw [hp, ← hc, map_smul, smul_eq_mul]⟩

/-- **The kernel of the interpolated covector.** Let `V = p ⊕ K ∙ r`, let `f₀` be a linear form
with kernel `p` and let `f₁` be a linear form with `f₁ r ≠ 0`. Then the image of `ker f₁` under the
interpolation map at `s` is the kernel of `((1 - s) f₁(r)) f₀ + (s f₀(r)) f₁`. For `s = 0` it is
`p`, and for `s = 1` it is `ker f₁`. -/
theorem map_ker_interpolationMap (hpq : IsCompl p q) {f₀ f₁ : V →ₗ[K] K}
    (hf₀ : LinearMap.ker f₀ = p) {r : V} (hq : q = K ∙ r) (hr₁ : f₁ r ≠ 0) (s : K) :
    (LinearMap.ker f₁).map (p.interpolationMap q hpq s) =
      LinearMap.ker (((1 - s) * f₁ r) • f₀ + (s * f₀ r) • f₁) := by
  -- Write `P` for the projection `q.projection p hpq.symm` onto `q` along `p`.
  have hrq : r ∈ q := hq ▸ mem_span_singleton_self r
  have hPr : q.projection p hpq.symm r = r := q.projection_apply_of_mem_left hpq.symm hrq
  have hP := exists_projection_eq_smul hpq hf₀ hq
  have hr₀ : f₀ r ≠ 0 := fun h ↦ notMem_of_disjoint_of_mem_right hpq.disjoint hrq
    (fun hr ↦ hr₁ (by rw [hr, map_zero])) (hf₀ ▸ LinearMap.mem_ker.2 h)
  ext v
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨c, hcw, hfw⟩ := hP w
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hw
    simp only [interpolationMap_apply, hcw, map_sub, map_smul, smul_eq_mul, hw, hfw]
    ring
  · intro h
    obtain ⟨c, hcv, hfv⟩ := hP v
    rw [hfv] at h
    rcases eq_or_ne s 0 with rfl | hs
    · -- At `s = 0`, `v ∈ p`, and it is the image of `v - (f₁ v / f₁ r) r ∈ ker f₁`.
      have hc : c = 0 := by
        have h' : f₁ r * f₀ r * c = 0 := by linear_combination h
        simpa [hr₁, hr₀] using h'
      refine ⟨v - (f₁ v / f₁ r) • r, ?_, ?_⟩
      · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
          div_mul_cancel₀ _ hr₁, sub_self]
      · rw [interpolationMap_apply, map_sub, map_smul, hcv, hc, hPr]
        module
    · -- For `s ≠ 0` the interpolation map is invertible: `v` is the image of
      -- `v + ((1 - s) / s) P v`.
      have h' : f₀ r * (s * f₁ v + (1 - s) * (c * f₁ r)) = 0 := by linear_combination h
      have h'' : s * f₁ v + (1 - s) * (c * f₁ r) = 0 := (mul_eq_zero.1 h').resolve_left hr₀
      refine ⟨v + ((1 - s) / s) • q.projection p hpq.symm v, ?_, ?_⟩
      · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul, hcv, smul_eq_mul]
        field_simp
        linear_combination h''
      · have key : (1 - s) / s * c - (1 - s) * (c + (1 - s) / s * c) = 0 := by
          field_simp
          ring
        rw [interpolationMap_apply, map_add, map_smul, hcv, map_smul, hPr]
        calc _ = v + ((1 - s) / s * c - (1 - s) * (c + (1 - s) / s * c)) • r := by module
          _ = v := by rw [key, zero_smul, add_zero]

end Field

end Submodule
