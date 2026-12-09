/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Elementary
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# Orbits of the stabilizer of a singular vector in the elementary orthogonal group

Let `Q` be a quadratic form with un-halved polar form `B = polar Q`, let
`E_{u,w} x = x + B x u • w - B x w • u - (Q w * B x u) • u` be the Eichler transvection of a
singular vector `u` and a vector `w` orthogonal to it, and let `EO(Q)`
(`QuadraticMap.elementaryOrthogonalGroup Q`) be the group that these generate. This file
determines how the stabilizer of a singular vector `u` in `EO(Q)` moves the other singular
vectors. Over a field, if `B` is nondegenerate and the dimension is greater than four, two
singular vectors `x` and `y` outside `K ∙ u` are joined up to a scalar by an element of `EO(Q)`
fixing `u` as soon as both are orthogonal to `u` or neither is. An isometry fixing `u` preserves
orthogonality to `u`, so on the singular points other than `K ∙ u` the stabilizer has at most
these two orbits: `EO(Q)` acts on the singular points as a group of rank at most three. This is
the input for the primitivity of that action, and hence for Iwasawa's simplicity criterion.

**Vectors not orthogonal to `u`.** The transvections `E_{u,w}` fix `u`, and they already suffice.
Over any commutative ring, let `Q u = 0`, `Q x = Q y`, and let `B u x = B u y` be a unit `b`. Then
`w = b⁻¹ • (y - x)` is orthogonal to `u`, and `E_{u,w} x = y`
(`QuadraticMap.exists_transvection_apply_eq_of_isUnit_polar`): the coefficient of `u` in
`E_{u,w} x` is `-(B x w + Q w * b)`, and `Q w * b = b⁻¹ * (2 * Q x - B x y) = -B x w`. The same
transvection fixes every `v` orthogonal to `u` with `B v x = B v y`. In particular, over a
field, two singular vectors `x` and `y` not orthogonal to `u` satisfy
`E_{u,w} x = (B u x / B u y) • y` for a suitable `w`.

**Vectors orthogonal to `u`.** Let `x` and `y` be singular, orthogonal to `u`, and outside
`K ∙ u`. Let `z` be a singular vector orthogonal to `u` and orthogonal to neither `x` nor `y`,
and put `c = B z x / B z y`. By the first step, applied to `z`, `x` and `c • y`, a transvection
`E_{z,w}` sends `x` to `c • y`, and it fixes `u`. Such a `z` exists: if `B x y = 0`,
nondegeneracy gives a vector `w` orthogonal to `u` with `B x w ≠ 0` and `B y w ≠ 0`, and
`z = w - (Q w / B x w) • x`. If `B x y ≠ 0`, take `z = x - (Q e / B x y) • y + e` for a
nonsingular vector `e` orthogonal to `u`, `x` and `y`. Such an `e` exists once the dimension
exceeds four: otherwise the polar form vanishes on the vectors orthogonal to `u`, `x` and `y`,
nondegeneracy forces these to be multiples of `u`, and the space is spanned by four vectors. This
case does not use that `u` is singular.

The bound on the dimension is sharp. In dimension four with Witt index two the singular points
form a grid `ℙ¹ × ℙ¹`, the two lines through a point consist of the points orthogonal to it, and
`EO(Q)` preserves each of the two families of lines, so the stabilizer of a point does not join
the two lines through it. The scalar is needed as well: classically, in dimension five the
stabilizer of `u` acts on the three-dimensional space `u^⊥ / K ∙ u` as `PSL₂(K)` acts on binary
quadratic forms, which multiplies a singular vector by squares only.

## Main results

The declarations are in the namespace `QuadraticMap`.

* `exists_transvection_apply_eq_of_isUnit_polar`: one Eichler transvection `E_{u,w}` joins two
  vectors of equal norm that pair to the same unit with `u`.
* `exists_mem_elementaryOrthogonalGroup_apply_eq_self_and_apply_eq_smul_of_polar_ne_zero`: the
  stabilizer of `u` joins, up to a scalar, any two singular vectors not orthogonal to `u`.
* `exists_mem_elementaryOrthogonalGroup_apply_eq_self_and_apply_eq_smul_of_polar_eq_zero`: in
  dimension greater than four it joins, up to a scalar, any two singular vectors orthogonal to
  `u` and outside `K ∙ u`.
* `exists_mem_elementaryOrthogonalGroup_apply_eq_self_and_apply_eq_smul`: the two cases
  together.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 11.
* L. C. Grove, *Classical Groups and Geometric Algebra* (2002), Chapters 6 and 14.
* M. Eichler, *Quadratische Formen und orthogonale Gruppen*, Springer (1952).
-/

public section

open TauCeti.QuadraticMap Module

namespace QuadraticMap

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- **One Eichler transvection joins two vectors with the same norm and the same unit pairing with
a singular vector.** If `u` is singular, `Q x = Q y`, and `B u x = B u y` is a unit `b`, then the
Eichler transvection `E_{u,w}` with `w = b⁻¹ • (y - x)` sends `x` to `y`. It fixes every vector
`v` orthogonal to `u` with `B v x = B v y`, in particular `u` itself. -/
theorem exists_transvection_apply_eq_of_isUnit_polar {u x y : M} (hu : Q u = 0)
    (hxy : Q x = Q y) (hux : IsUnit (polar Q u x)) (huxy : polar Q u x = polar Q u y) :
    ∃ (w : M) (huw : polar Q u w = 0), transvection Q hu huw x = y ∧
      ∀ v, polar Q v u = 0 → polar Q v x = polar Q v y → transvection Q hu huw v = v := by
  obtain ⟨b, hb⟩ := hux
  have huw : polar Q u ((↑b⁻¹ : R) • (y - x)) = 0 := by
    rw [polar_smul_right, polar_sub_right, ← huxy, sub_self, smul_zero]
  refine ⟨_, huw, ?_, fun v hvu hvxy => transvection_apply_of_polar_eq_zero hu huw hvu ?_⟩
  · have hQw : Q ((↑b⁻¹ : R) • (y - x)) = ↑b⁻¹ * ↑b⁻¹ * (2 * Q x - polar Q x y) := by
      rw [QuadraticMap.map_smul, Q.map_sub, sub_eq_add_neg, QuadraticMap.map_add (⇑Q),
        QuadraticMap.map_neg, polar_neg_right, ← hxy, smul_eq_mul]
      ring
    -- The coefficient of `u` in `E_{u,w} x` vanishes.
    have hkey : polar Q x ((↑b⁻¹ : R) • (y - x)) +
        Q ((↑b⁻¹ : R) • (y - x)) * polar Q x u = 0 := by
      rw [hQw, polar_comm Q x u, ← hb, polar_smul_right, polar_sub_right, polar_self, smul_eq_mul]
      linear_combination (↑b⁻¹ * (2 * Q x - polar Q x y)) * b.inv_mul
    rw [transvection_apply, sub_sub, ← add_smul, hkey, zero_smul, sub_zero, polar_comm Q x u,
      ← hb, smul_smul, b.mul_inv, one_smul, add_sub_cancel]
  · rw [polar_smul_right, polar_sub_right, hvxy, sub_self, smul_zero]

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- **The stabilizer of a singular vector `u` is transitive, up to scalars, on the singular vectors
not orthogonal to `u`.** If `u`, `x` and `y` are singular and neither `x` nor `y` is orthogonal to
`u`, then one Eichler transvection `E_{u,w}` fixes `u` and sends `x` to `(B u x / B u y) • y`. -/
theorem exists_mem_elementaryOrthogonalGroup_apply_eq_self_and_apply_eq_smul_of_polar_ne_zero
    {u x y : V} (hu : Q u = 0) (hx : Q x = 0) (hy : Q y = 0) (hux : polar Q u x ≠ 0)
    (huy : polar Q u y ≠ 0) :
    ∃ g ∈ elementaryOrthogonalGroup Q, g u = u ∧ g x = (polar Q u x / polar Q u y) • y := by
  obtain ⟨w, huw, hgx, -⟩ := exists_transvection_apply_eq_of_isUnit_polar
    (x := x) (y := (polar Q u x / polar Q u y) • y) hu
    (by rw [QuadraticMap.map_smul, hx, hy, smul_zero]) (IsUnit.mk0 _ hux)
    (by rw [polar_smul_right, smul_eq_mul, div_mul_cancel₀ _ huy])
  exact ⟨_, transvection_mem_elementaryOrthogonalGroup hu huw, transvection_apply_self hu huw,
    hgx⟩

/-- Let `x` and `y` be singular vectors orthogonal to `u` with `B x y ≠ 0`, and let `q` be
orthogonal to `x` and `y` with `B u q = 1`. If every vector orthogonal to `u`, `x` and `y` is
singular, then `u`, `q`, `x` and `y` span the space. -/
private theorem mem_span_of_forall_apply_eq_zero (hQ : (polarBilin Q).Nondegenerate)
    {u q x y : V} (hx : Q x = 0) (hy : Q y = 0) (hux : polar Q u x = 0) (huy : polar Q u y = 0)
    (hxy : polar Q x y ≠ 0) (hqu : polar Q u q = 1) (hqx : polar Q x q = 0)
    (hqy : polar Q y q = 0)
    (h : ∀ e, polar Q u e = 0 → polar Q x e = 0 → polar Q y e = 0 → Q e = 0) (v : V) :
    v ∈ Submodule.span K ({u, q, x, y} : Set V) := by
  -- The projection `p` onto the vectors orthogonal to `u`, `x` and `y`.
  obtain ⟨p, hp⟩ : ∃ p : V → V, ∀ v, p v = v - polar Q u v • q -
      (polar Q y v / polar Q x y) • x - (polar Q x v / polar Q x y) • y := ⟨_, fun _ => rfl⟩
  have hpu (v : V) : polar Q u (p v) = 0 := by
    simp [hp, polar_sub_right, polar_smul_right, hqu, hux, huy]
  have hpx (v : V) : polar Q x (p v) = 0 := by
    simp [hp, polar_sub_right, polar_smul_right, hqx, polar_self, hx, div_mul_cancel₀ _ hxy]
  have hpy (v : V) : polar Q y (p v) = 0 := by
    simp [hp, polar_sub_right, polar_smul_right, hqy, polar_self, hy, polar_comm Q y x,
      div_mul_cancel₀ _ hxy]
  -- The polar form vanishes on these vectors, so each of them is a multiple of `u`.
  have hpp (e v : V) (heu : polar Q u e = 0) (hex : polar Q x e = 0) (hey : polar Q y e = 0) :
      polar Q e (p v) = 0 := by
    have hadd := QuadraticMap.map_add Q e (p v)
    rw [h e heu hex hey, h (p v) (hpu v) (hpx v) (hpy v),
      h (e + p v) (by rw [polar_add_right, heu, hpu, add_zero])
        (by rw [polar_add_right, hex, hpx, add_zero])
        (by rw [polar_add_right, hey, hpy, add_zero])] at hadd
    simpa using hadd.symm
  have hv (v : V) : v = p v + polar Q u v • q + (polar Q y v / polar Q x y) • x +
      (polar Q x v / polar Q x y) • y := by
    rw [hp]
    module
  have hpv : p v = polar Q (p v) q • u := by
    refine sub_eq_zero.mp (hQ.1 _ fun t => ?_)
    rw [polarBilin_apply_apply, polar_sub_left, polar_smul_left, smul_eq_mul]
    nth_rewrite 1 [hv t]
    rw [polar_add_right, polar_add_right, polar_add_right, hpp (p v) t (hpu v) (hpx v) (hpy v),
      polar_smul_right, polar_smul_right, polar_smul_right, polar_comm Q (p v) x, hpx,
      polar_comm Q (p v) y, hpy]
    simp [mul_comm]
  rw [hv v, hpv]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- In dimension greater than four, two singular vectors `x` and `y` with `B x y ≠ 0`, both
orthogonal to a nonzero vector `u`, are orthogonal together with `u` to some nonsingular vector. -/
private theorem exists_polar_eq_zero_and_apply_ne_zero (hQ : (polarBilin Q).Nondegenerate)
    (hV : 4 < Module.rank K V) {u x y : V} (hx : Q x = 0) (hy : Q y = 0) (hu₀ : u ≠ 0)
    (hux : polar Q u x = 0) (huy : polar Q u y = 0) (hxy : polar Q x y ≠ 0) :
    ∃ e, polar Q u e = 0 ∧ polar Q x e = 0 ∧ polar Q y e = 0 ∧ Q e ≠ 0 := by
  by_contra! h
  -- A vector `q` orthogonal to `x` and `y` with `B u q = 1`.
  have hli : LinearIndependent K ![u, x] :=
    (LinearIndependent.pair_iff' hu₀).mpr fun a ha =>
      hxy (by rw [← ha, polar_smul_left, huy, smul_zero])
  obtain ⟨q₀, hq₀u : polar Q u q₀ = 1, hq₀x : polar Q x q₀ = 0⟩ :=
    hQ.1.exists_apply_eq_and_apply_eq_of_linearIndependent hli 1 0
  have hqu : polar Q u (q₀ - (polar Q y q₀ / polar Q x y) • x) = 1 := by
    rw [polar_sub_right, polar_smul_right, hux, smul_zero, sub_zero, hq₀u]
  have hqx : polar Q x (q₀ - (polar Q y q₀ / polar Q x y) • x) = 0 := by
    rw [polar_sub_right, polar_smul_right, polar_self, hx, smul_zero, smul_zero, sub_zero, hq₀x]
  have hqy : polar Q y (q₀ - (polar Q y q₀ / polar Q x y) • x) = 0 := by
    rw [polar_sub_right, polar_smul_right, polar_comm Q y x, smul_eq_mul,
      div_mul_cancel₀ _ hxy, sub_self]
  have hspan := mem_span_of_forall_apply_eq_zero hQ hx hy hux huy hxy hqu hqx hqy h
  -- Four vectors span the space, against the hypothesis on its dimension.
  classical
  have hrank : Module.rank K V ≤ 4 := by
    have hcoe : ∀ a b c d : V, (({a, b, c, d} : Finset V) : Set V) = {a, b, c, d} := by simp
    rw [← rank_top K V, ← Submodule.eq_top_iff'.mpr hspan, ← hcoe]
    exact (rank_span_finset_le _).trans (mod_cast Finset.card_le_four)
  exact hrank.not_gt hV

/-- If the polar form is nondegenerate and neither `x` nor `y` is a multiple of the nonzero
vector `u`, some vector orthogonal to `u` is orthogonal to neither `x` nor `y`. -/
private theorem exists_polar_eq_zero_and_polar_ne_zero (hQ : (polarBilin Q).Nondegenerate)
    {u x y : V} (hu₀ : u ≠ 0) (hxu : x ∉ K ∙ u) (hyu : y ∉ K ∙ u) :
    ∃ w, polar Q u w = 0 ∧ polar Q x w ≠ 0 ∧ polar Q y w ≠ 0 := by
  have hli {t : V} (ht : t ∉ K ∙ u) : LinearIndependent K ![u, t] :=
    (LinearIndependent.pair_iff' hu₀).mpr fun a ha =>
      ht (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)
  obtain ⟨w₁, hw₁u : polar Q u w₁ = 0, hw₁x : polar Q x w₁ = 1⟩ :=
    hQ.1.exists_apply_eq_and_apply_eq_of_linearIndependent (hli hxu) 0 1
  obtain ⟨w₂, hw₂u : polar Q u w₂ = 0, hw₂y : polar Q y w₂ = 1⟩ :=
    hQ.1.exists_apply_eq_and_apply_eq_of_linearIndependent (hli hyu) 0 1
  by_cases h₁ : polar Q y w₁ = 0
  · by_cases h₂ : polar Q x w₂ = 0
    · refine ⟨w₁ + w₂, ?_, ?_, ?_⟩
      · rw [polar_add_right, hw₁u, hw₂u, add_zero]
      · rw [polar_add_right, hw₁x, h₂, add_zero]
        exact one_ne_zero
      · rw [polar_add_right, h₁, hw₂y, zero_add]
        exact one_ne_zero
    · exact ⟨w₂, hw₂u, h₂, hw₂y ▸ one_ne_zero⟩
  · exact ⟨w₁, hw₁u, hw₁x ▸ one_ne_zero, h₁⟩

/-- In dimension greater than four, two singular vectors `x` and `y` orthogonal to a nonzero
vector `u`, neither a multiple of `u`, are both non-orthogonal to some singular vector `z`
orthogonal to `u`. -/
private theorem exists_apply_eq_zero_and_polar_ne_zero (hQ : (polarBilin Q).Nondegenerate)
    (hV : 4 < Module.rank K V) {u x y : V} (hx : Q x = 0) (hy : Q y = 0) (hu₀ : u ≠ 0)
    (hux : polar Q u x = 0) (huy : polar Q u y = 0) (hxu : x ∉ K ∙ u) (hyu : y ∉ K ∙ u) :
    ∃ z, Q z = 0 ∧ polar Q u z = 0 ∧ polar Q x z ≠ 0 ∧ polar Q y z ≠ 0 := by
  have hxx : polar Q x x = 0 := by rw [polar_self, hx, smul_zero]
  have hyy : polar Q y y = 0 := by rw [polar_self, hy, smul_zero]
  by_cases hxy : polar Q x y = 0
  · -- Make a vector `w` pairing with `x` and `y` singular by subtracting a multiple of `x`.
    obtain ⟨w, hwu, hwx, hwy⟩ := exists_polar_eq_zero_and_polar_ne_zero hQ hu₀ hxu hyu
    refine ⟨w - (Q w / polar Q x w) • x, ?_, ?_, ?_, ?_⟩
    · rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, hx,
        polar_smul_right, polar_comm Q w x, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, neg_mul,
        div_mul_cancel₀ _ hwx, add_neg_cancel]
    · rw [polar_sub_right, polar_smul_right, hux, smul_zero, sub_zero, hwu]
    · rwa [polar_sub_right, polar_smul_right, hxx, smul_zero, sub_zero]
    · rwa [polar_sub_right, polar_smul_right, polar_comm Q y x, hxy, smul_zero, sub_zero]
  · -- Correct `x - (Q e / B x y) • y` by a nonsingular vector `e` orthogonal to `u`, `x`, `y`.
    obtain ⟨e, heu, hex, hey, he⟩ :=
      exists_polar_eq_zero_and_apply_ne_zero hQ hV hx hy hu₀ hux huy hxy
    refine ⟨x + (-Q e / polar Q x y) • y + e, ?_, ?_, ?_, ?_⟩
    · rw [QuadraticMap.map_add (⇑Q), QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, hx, hy,
        polar_add_left, polar_smul_left, polar_smul_right, hex, hey, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, div_mul_cancel₀ _ hxy]
      ring
    · rw [polar_add_right, polar_add_right, polar_smul_right, hux, huy, heu, smul_zero, add_zero,
        add_zero]
    · rw [polar_add_right, polar_add_right, polar_smul_right, hxx, hex, smul_eq_mul,
        div_mul_cancel₀ _ hxy, zero_add, add_zero]
      exact neg_ne_zero.mpr he
    · rwa [polar_add_right, polar_add_right, polar_smul_right, hyy, hey, smul_zero, add_zero,
        add_zero, polar_comm Q y x]

/-- **The stabilizer of a vector `u` is transitive, up to scalars, on the singular vectors
orthogonal to `u` and outside `K ∙ u`.** Over a field, let the polar form of `Q` be nondegenerate
and let the dimension be greater than four. If `x` and `y` are singular, orthogonal to the nonzero
vector `u`, and not multiples of `u`, then some element of the elementary orthogonal group, in
fact one Eichler transvection `E_{z,w}` with `z` orthogonal to `u`, fixes `u` and sends `x` to a
nonzero multiple of `y`. Here `u` need not be singular. -/
theorem exists_mem_elementaryOrthogonalGroup_apply_eq_self_and_apply_eq_smul_of_polar_eq_zero
    (hQ : (polarBilin Q).Nondegenerate) (hV : 4 < Module.rank K V) {u x y : V} (hx : Q x = 0)
    (hy : Q y = 0) (hu₀ : u ≠ 0) (hux : polar Q u x = 0) (huy : polar Q u y = 0)
    (hxu : x ∉ K ∙ u) (hyu : y ∉ K ∙ u) :
    ∃ g ∈ elementaryOrthogonalGroup Q, ∃ c ≠ (0 : K), g u = u ∧ g x = c • y := by
  obtain ⟨z, hz, huz, hxz, hyz⟩ :=
    exists_apply_eq_zero_and_polar_ne_zero hQ hV hx hy hu₀ hux huy hxu hyu
  rw [polar_comm] at hxz hyz
  obtain ⟨w, hzw, hgx, hgv⟩ := exists_transvection_apply_eq_of_isUnit_polar
    (x := x) (y := (polar Q z x / polar Q z y) • y) hz
    (by rw [QuadraticMap.map_smul, hx, hy, smul_zero]) (IsUnit.mk0 _ hxz)
    (by rw [polar_smul_right, smul_eq_mul, div_mul_cancel₀ _ hyz])
  exact ⟨_, transvection_mem_elementaryOrthogonalGroup hz hzw, _, div_ne_zero hxz hyz,
    hgv u huz (by rw [hux, polar_smul_right, huy, smul_zero]), hgx⟩

/-- **The stabilizer of a singular vector `u` has, up to scalars, two orbits on the singular
vectors outside `K ∙ u`.** Over a field, let the polar form of `Q` be nondegenerate and let the
dimension be greater than four. If `u`, `x` and `y` are singular, `x ∉ K ∙ u`, `y ∉ K ∙ u`, and
`B u x = 0 ↔ B u y = 0`, then some element of the elementary orthogonal group fixes `u` and sends
`x` to a nonzero multiple of `y`. -/
theorem exists_mem_elementaryOrthogonalGroup_apply_eq_self_and_apply_eq_smul
    (hQ : (polarBilin Q).Nondegenerate) (hV : 4 < Module.rank K V) {u x y : V} (hu : Q u = 0)
    (hx : Q x = 0) (hy : Q y = 0) (hu₀ : u ≠ 0) (hxu : x ∉ K ∙ u) (hyu : y ∉ K ∙ u)
    (h : polar Q u x = 0 ↔ polar Q u y = 0) :
    ∃ g ∈ elementaryOrthogonalGroup Q, ∃ c ≠ (0 : K), g u = u ∧ g x = c • y := by
  by_cases hux : polar Q u x = 0
  · exact exists_mem_elementaryOrthogonalGroup_apply_eq_self_and_apply_eq_smul_of_polar_eq_zero
      hQ hV hx hy hu₀ hux (h.mp hux) hxu hyu
  · have huy : polar Q u y ≠ 0 := fun huy => hux (h.mpr huy)
    obtain ⟨g, hg, hgu, hgx⟩ :=
      exists_mem_elementaryOrthogonalGroup_apply_eq_self_and_apply_eq_smul_of_polar_ne_zero
        hu hx hy hux huy
    exact ⟨g, hg, _, div_ne_zero hux huy, hgu, hgx⟩

end Field

end QuadraticMap
