/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Set.Image

/-!
# Twisted transporters of a family of endomorphisms

Let `G` be a group and let `α i : G →* G` be a family of group endomorphisms indexed by `i`.
For two families `a b : ι → G`, the twisted transporter is the set of `t : G` with
`a i * α i t = t * b i` for all `i`. The twisted centralizer of `a` is the set of `x : G`
with `a i * α i x = x * a i` for all `i`.

If an element `t₀` lies in the twisted transporter, then multiplication by `t₀` identifies the
twisted centralizer of `b` with the twisted transporter. Right multiplication by `t₀` identifies
the twisted centralizer of `a` with it.

## Main definitions

* `TauCeti.twistedTransporter`: the set of `t` with `a i * α i t = t * b i` for all `i`.
* `TauCeti.twistedCentralizer`: the set of `x` with `a i * α i x = x * a i` for all `i`.

## Main results

* `TauCeti.mem_twistedTransporter`: the membership condition of the twisted transporter.
* `TauCeti.mem_twistedCentralizer`: the membership condition of the twisted centralizer.
* `TauCeti.mul_left_mem_twistedTransporter_iff`: `t₀ * y` lies in the transporter exactly when
  `y` lies in the centralizer of `b`.
* `TauCeti.mul_right_mem_twistedTransporter_iff`: `x * t₀` lies in the transporter exactly when
  `x` lies in the centralizer of `a`.
* `TauCeti.twistedTransporter_eq_image_mul_left`: the transporter is the image of the
  centralizer of `b` under left multiplication by `t₀`.
* `TauCeti.twistedTransporter_eq_image_mul_right`: the transporter is the image of the
  centralizer of `a` under right multiplication by `t₀`.

## References

* M. Kisin, *Mod p points on Shimura varieties of abelian type*,
  J. Amer. Math. Soc. 30 (2017), §3.1.1.
-/

public section

namespace TauCeti

variable {G ι : Type*} [Group G]

/-- The twisted transporter of `a` and `b` along `α`: the elements `t` with
`a i * α i t = t * b i` for every index `i`. -/
def twistedTransporter (α : ι → G →* G) (a b : ι → G) : Set G :=
  {t | ∀ i, a i * α i t = t * b i}

/-- The twisted centralizer of `a` along `α`: the elements `x` with
`a i * α i x = x * a i` for every index `i`. -/
def twistedCentralizer (α : ι → G →* G) (a : ι → G) : Set G :=
  {x | ∀ i, a i * α i x = x * a i}

/-- Membership in the twisted transporter is the defining equation for each index. -/
@[simp]
theorem mem_twistedTransporter {α : ι → G →* G} {a b : ι → G} {t : G} :
    t ∈ twistedTransporter α a b ↔ ∀ i, a i * α i t = t * b i := by
  -- The membership holds by unfolding the definition.
  simp only [twistedTransporter, Set.mem_ofPred_eq]

/-- Membership in the twisted centralizer is the defining equation for each index. -/
@[simp]
theorem mem_twistedCentralizer {α : ι → G →* G} {a : ι → G} {x : G} :
    x ∈ twistedCentralizer α a ↔ ∀ i, a i * α i x = x * a i := by
  -- The membership holds by unfolding the definition.
  simp only [twistedCentralizer, Set.mem_ofPred_eq]

/-- If `t₀` lies in the twisted transporter, then `t₀ * y` lies in it exactly when `y` lies in
the twisted centralizer of `b`. -/
theorem mul_left_mem_twistedTransporter_iff (α : ι → G →* G) (a b : ι → G) {t₀ : G}
    (ht₀ : t₀ ∈ twistedTransporter α a b) (y : G) :
    t₀ * y ∈ twistedTransporter α a b ↔ y ∈ twistedCentralizer α b := by
  rw [mem_twistedTransporter] at ht₀
  rw [mem_twistedTransporter, mem_twistedCentralizer]
  simp only [map_mul]
  refine forall_congr' fun i => ?_
  have h : a i * (α i t₀ * α i y) = t₀ * (b i * α i y) := by
    rw [← mul_assoc (a i) (α i t₀) (α i y), ht₀ i, mul_assoc]
  rw [h, mul_assoc t₀ y (b i), mul_right_inj]

/-- If `t₀` lies in the twisted transporter, then `x * t₀` lies in it exactly when `x` lies in
the twisted centralizer of `a`. -/
theorem mul_right_mem_twistedTransporter_iff (α : ι → G →* G) (a b : ι → G) {t₀ : G}
    (ht₀ : t₀ ∈ twistedTransporter α a b) (x : G) :
    x * t₀ ∈ twistedTransporter α a b ↔ x ∈ twistedCentralizer α a := by
  rw [mem_twistedTransporter] at ht₀
  rw [mem_twistedTransporter, mem_twistedCentralizer]
  simp only [map_mul]
  refine forall_congr' fun i => ?_
  have key : a i * (α i x * ((a i)⁻¹ * (t₀ * b i))) =
      a i * α i x * (a i)⁻¹ * (t₀ * b i) := by
    simp only [mul_assoc]
  rw [eq_inv_mul_of_mul_eq (ht₀ i), key, mul_assoc x t₀ (b i), mul_left_inj,
    mul_inv_eq_iff_eq_mul]

/-- If `t₀` lies in the twisted transporter, then the transporter is the image of the twisted
centralizer of `b` under left multiplication by `t₀`. -/
theorem twistedTransporter_eq_image_mul_left (α : ι → G →* G) (a b : ι → G) {t₀ : G}
    (ht₀ : t₀ ∈ twistedTransporter α a b) :
    twistedTransporter α a b = (t₀ * ·) '' twistedCentralizer α b := by
  ext t
  constructor
  · intro ht
    have ht' : t₀ * (t₀⁻¹ * t) ∈ twistedTransporter α a b := by
      rwa [mul_inv_cancel_left]
    exact ⟨t₀⁻¹ * t,
      (mul_left_mem_twistedTransporter_iff α a b ht₀ (t₀⁻¹ * t)).mp ht',
      mul_inv_cancel_left t₀ t⟩
  · rintro ⟨y, hy, rfl⟩
    exact (mul_left_mem_twistedTransporter_iff α a b ht₀ y).mpr hy

/-- If `t₀` lies in the twisted transporter, then the transporter is the image of the twisted
centralizer of `a` under right multiplication by `t₀`. -/
theorem twistedTransporter_eq_image_mul_right (α : ι → G →* G) (a b : ι → G) {t₀ : G}
    (ht₀ : t₀ ∈ twistedTransporter α a b) :
    twistedTransporter α a b = (· * t₀) '' twistedCentralizer α a := by
  ext t
  constructor
  · intro ht
    have e : t * t₀⁻¹ * t₀ = t := by simp
    have hx : t * t₀⁻¹ ∈ twistedCentralizer α a :=
      (mul_right_mem_twistedTransporter_iff α a b ht₀ (t * t₀⁻¹)).mp (by rwa [e])
    exact ⟨t * t₀⁻¹, hx, e⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mul_right_mem_twistedTransporter_iff α a b ht₀ x).mpr hx

end TauCeti
