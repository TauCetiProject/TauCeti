/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.NormForm
import TauCeti.Algebra.Quaternion.ReducedCharpoly
import TauCeti.RingTheory.Norm.Minpoly.Basic

/-!
# Quaternion algebras and the points of their conics

The conic of the quaternion algebra `Q = ℍ[k,a,b]` is the curve `x² = a y² + b z²`. A point of the
conic with coordinates in an extension `κ / k` gives the linear form

`q ↦ q.imI • z + q.imJ • y - q.imK • x`

on `Q`, which up to scaling is `q ↦ trd (q v)` for the nilpotent element
`v = z b i + y a j + x k` of `κ ⊗ Q`. It vanishes on the scalars. The kernel of the form is a
subalgebra of `Q`, and right multiplication by an element `q` of the kernel multiplies the form by
a scalar `λ(q) ∈ κ`, the eigenvalue of `q` on the line spanned by `v`. The map `λ` is a homomorphism
of `k`-algebras.

If `Q` is a division algebra and `[κ : k] = 2`, then `λ` is an isomorphism from the kernel onto
`κ`, and the norm `N_{κ/k}` corresponds to the reduced norm. In this way the points of degree two
of the conic correspond to the quadratic subfields of `Q`, and the residue field at a point is
identified with the subfield.

## Main definitions

* `TauCeti.QuaternionAlgebra.ConicPoint a b κ`: homogeneous coordinates in `κ` of a point of the
  conic `x² = a y² + b z²`.
* `TauCeti.QuaternionAlgebra.ConicPoint.form`: the linear form on `ℍ[k,a,b]` given by a point.
* `TauCeti.QuaternionAlgebra.ConicPoint.subalgebra`: the kernel of the form.
* `TauCeti.QuaternionAlgebra.ConicPoint.eigenvalue`: the homomorphism from the kernel to `κ`.

## Main results

* `TauCeti.QuaternionAlgebra.ConicPoint.form_mul_eq`,
  `TauCeti.QuaternionAlgebra.ConicPoint.form_star_mul_eq`: the defining property of the eigenvalue
  and its form for left multiplication.
* `TauCeti.QuaternionAlgebra.ConicPoint.eigenvalue_bijective`: for a division algebra and a
  quadratic extension `κ / k` the kernel is identified with `κ`.
* `TauCeti.QuaternionAlgebra.ConicPoint.norm_eigenvalue`: this identification carries the reduced
  norm to the norm of `κ / k`.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), §45: Example 45.3, Lemma 45.5 and Proposition 45.12.
-/

public section

open Module _root_.QuaternionAlgebra

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable {k : Type*} [Field k] {a b : k} {κ : Type*} [Field κ] [Algebra k κ]

variable (a b κ) in
/-- Homogeneous coordinates in `κ` of a point of the conic `x² = a y² + b z²`: a nonzero vector
satisfying the equation. -/
@[ext]
structure ConicPoint where
  /-- The first coordinate. -/
  x : κ
  /-- The second coordinate. -/
  y : κ
  /-- The third coordinate. -/
  z : κ
  /-- The equation of the conic. -/
  sq_eq : x ^ 2 = algebraMap k κ a * y ^ 2 + algebraMap k κ b * z ^ 2
  /-- The coordinates are not all zero. -/
  ne_zero : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0

namespace ConicPoint

variable (p : ConicPoint a b κ)

/-- The linear form `q ↦ q.imI • z + q.imJ • y - q.imK • x` on the quaternion algebra given by a
point of its conic. -/
def form : ℍ[k,a,b] →ₗ[k] κ :=
  (imIₗ a 0 b).smulRight p.z + (imJₗ a 0 b).smulRight p.y - (imKₗ a 0 b).smulRight p.x

theorem form_apply (q : ℍ[k,a,b]) : p.form q = q.imI • p.z + q.imJ • p.y - q.imK • p.x := (rfl)

/-- The form of a point is not zero. -/
theorem exists_form_ne_zero : ∃ n, p.form n ≠ 0 := by
  rcases p.ne_zero with h | h | h
  · exact ⟨⟨0, 0, 0, 1⟩, by simpa [form_apply] using h⟩
  · exact ⟨⟨0, 0, 1, 0⟩, by simpa [form_apply] using h⟩
  · exact ⟨⟨0, 1, 0, 0⟩, by simpa [form_apply] using h⟩

/-- The form vanishes on the scalars. -/
@[simp]
theorem form_coe (c : k) : p.form (c : ℍ[k,a,b]) = 0 := by
  simp [form_apply]

/-- The form changes sign under conjugation. -/
@[simp]
theorem form_star (q : ℍ[k,a,b]) : p.form (star q) = -p.form q := by
  simp only [form_apply, imI_star, imJ_star, imK_star, neg_smul]
  abel

/-- **The key identity**: this is where the equation of the conic is used. -/
theorem form_mul_mul_form_sub (m n q : ℍ[k,a,b]) :
    p.form (m * q) * p.form n - p.form (n * q) * p.form m =
      -(p.form q * p.form (m * star n)) := by
  simp only [form_apply, Algebra.smul_def, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star,
    imK_star, map_add, map_sub, map_mul, map_neg, map_zero]
  linear_combination (algebraMap k κ q.imI * (algebraMap k κ m.imK * algebraMap k κ n.imJ -
      algebraMap k κ m.imJ * algebraMap k κ n.imK) +
    algebraMap k κ q.imJ * (algebraMap k κ m.imI * algebraMap k κ n.imK -
      algebraMap k κ m.imK * algebraMap k κ n.imI) +
    algebraMap k κ q.imK * (algebraMap k κ m.imJ * algebraMap k κ n.imI -
      algebraMap k κ m.imI * algebraMap k κ n.imJ)) * p.sq_eq

/-- The kernel of the form of a point of the conic, as a subalgebra of the quaternion algebra. -/
def subalgebra : Subalgebra k ℍ[k,a,b] where
  __ := LinearMap.ker p.form
  mul_mem' {m q} hm hq := by
    obtain ⟨n, hn⟩ := p.exists_form_ne_zero
    simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
      Submodule.mem_toAddSubmonoid, LinearMap.mem_ker] at hm hq ⊢
    simpa [hm, hq, hn] using p.form_mul_mul_form_sub m n q
  algebraMap_mem' := p.form_coe

@[simp]
theorem mem_subalgebra {q : ℍ[k,a,b]} : q ∈ p.subalgebra ↔ p.form q = 0 := (Iff.rfl)

/-- The subalgebra of a point is stable under conjugation. -/
theorem star_mem_subalgebra {q : ℍ[k,a,b]} (hq : q ∈ p.subalgebra) : star q ∈ p.subalgebra := by
  rwa [mem_subalgebra, form_star, neg_eq_zero]

/-- For `q` in the kernel of the form, `m ↦ p.form (m * q)` is a multiple of the form. -/
private theorem form_mul_div_form_eq {q : ℍ[k,a,b]} (hq : p.form q = 0) {m n : ℍ[k,a,b]}
    (hm : p.form m ≠ 0) (hn : p.form n ≠ 0) :
    p.form (m * q) / p.form m = p.form (n * q) / p.form n := by
  rw [div_eq_div_iff hm hn, ← sub_eq_zero, p.form_mul_mul_form_sub, hq, zero_mul, neg_zero]

/-- The **eigenvalue** of an element of the kernel of the form of a point of the conic: the scalar
`λ(q)` with `p.form (m * q) = λ(q) * p.form m` for all `m`
(`TauCeti.QuaternionAlgebra.ConicPoint.form_mul_eq`), as a homomorphism of algebras. -/
noncomputable def eigenvalue : p.subalgebra →ₐ[k] κ :=
  have hn := p.exists_form_ne_zero.choose_spec
  .ofLinearMap
    { toFun q := p.form (p.exists_form_ne_zero.choose * q) / p.form p.exists_form_ne_zero.choose
      map_add' q r := by simp [mul_add, add_div]
      map_smul' c q := by simp [smul_div_assoc] }
    (by simp [hn])
    (fun q r ↦ by
      by_cases hq : p.form (p.exists_form_ne_zero.choose * q) = 0
      · have := p.subalgebra.mul_mem (p.mem_subalgebra.2 hq) r.property
        rw [mem_subalgebra, mul_assoc] at this
        simp [hq, this]
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, MulMemClass.coe_mul]
        rw [← p.form_mul_div_form_eq (p.mem_subalgebra.1 r.property) hq hn, ← mul_assoc,
          div_mul_div_cancel₀' hq])

/-- **The defining property of the eigenvalue.** -/
theorem form_mul_eq (q : p.subalgebra) (m : ℍ[k,a,b]) :
    p.form (m * q) = p.eigenvalue q * p.form m := by
  by_cases hm : p.form m = 0
  · simpa [hm] using p.subalgebra.mul_mem (p.mem_subalgebra.2 hm) q.property
  · rw [← div_eq_iff hm]
    exact p.form_mul_div_form_eq (p.mem_subalgebra.1 q.property) hm
      p.exists_form_ne_zero.choose_spec

/-- The eigenvalue also describes left multiplication by the conjugate. -/
theorem form_star_mul_eq (q : p.subalgebra) (m : ℍ[k,a,b]) :
    p.form (star (q : ℍ[k,a,b]) * m) = p.eigenvalue q * p.form m := by
  have h := p.form_mul_eq q (star m)
  rwa [← star_star (q : ℍ[k,a,b]), ← star_mul, form_star, form_star, mul_neg, neg_inj] at h

/-- For a division algebra the eigenvalue is injective. -/
theorem eigenvalue_injective [IsDomain ℍ[k,a,b]] : Function.Injective p.eigenvalue := by
  refine (injective_iff_map_eq_zero _).2 fun q hq ↦ by_contra fun h0 ↦ ?_
  obtain ⟨n, hn⟩ := p.exists_form_ne_zero
  obtain ⟨u, hu⟩ := (anisotropic_normForm_iff a 0 b).1
    ((isDomain_iff_anisotropic_normForm a 0 b).1 inferInstance) q (by simpa using h0)
  refine hn ?_
  rw [← Units.inv_mul_cancel_right n u, hu, p.form_mul_eq, hq, zero_mul]

/-- **The residue field at a point of degree two is a subfield of the quaternion algebra**: for a
division algebra and a quadratic extension `κ / k`, the eigenvalue identifies the kernel of the form
of a point of the conic with `κ`. -/
theorem eigenvalue_bijective [IsDomain ℍ[k,a,b]] (hκ : finrank k κ = 2) :
    Function.Bijective p.eigenvalue := by
  have : FiniteDimensional k κ := .of_finrank_pos (by omega)
  have hker : finrank k p.subalgebra = finrank k (LinearMap.ker p.form) := rfl
  have hsum := p.form.finrank_range_add_finrank_ker
  have hrange : finrank k (LinearMap.range p.form) ≤ 2 := hκ ▸ Submodule.finrank_le _
  have hle := LinearMap.finrank_le_finrank_of_injective (f := p.eigenvalue.toLinearMap)
    p.eigenvalue_injective
  rw [finrank_eq_four] at hsum
  exact ⟨p.eigenvalue_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := p.eigenvalue.toLinearMap) (by omega)).1 p.eigenvalue_injective⟩

/-- **The norm of the eigenvalue is the reduced norm.** -/
theorem norm_eigenvalue [IsDomain ℍ[k,a,b]] (hκ : finrank k κ = 2) (q : p.subalgebra) :
    Algebra.norm k (p.eigenvalue q) = normForm a 0 b (q : ℍ[k,a,b]) := by
  have : FiniteDimensional k κ := .of_finrank_pos (by omega)
  by_cases hq : (q : ℍ[k,a,b]) ∈ (algebraMap k ℍ[k,a,b]).range
  · obtain ⟨c, hc⟩ := hq
    obtain rfl : q = algebraMap k p.subalgebra c := Subtype.ext hc.symm
    rw [AlgHom.commutes, Algebra.norm_algebraMap, hκ, ← hc, coe_algebraMap, normForm_coe]
  · have hmin : minpoly k (p.eigenvalue q) = reducedCharpoly a 0 b (q : ℍ[k,a,b]) := by
      rw [minpoly.algHom_eq _ p.eigenvalue_injective, ← minpoly_eq_reducedCharpoly hq]
      exact (minpoly.algHom_eq p.subalgebra.val Subtype.val_injective q).symm
    rw [Algebra.norm_eq_coeff_zero_minpoly_pow, hmin, natDegree_reducedCharpoly,
      coeff_zero_reducedCharpoly, hκ]
    simp

end ConicPoint

end TauCeti.QuaternionAlgebra
