/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Cons

/-!
# The basepoint multiplicities of the spheres in the symmetric powers of the Riemann sphere

For an unordered tuple `s` of `m` points of the Riemann sphere `OnePoint ℂ`, the sphere
`z ↦ (replicate k z).append s` of `k` points moving together in `Sym (OnePoint ℂ) (k + m)` has,
when `k + m ≠ 0`, class `k` in `π₂(Sym^(k+m)(S²)) ≃* ℤ`
(`Sym.pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate`), and the sphere
`z ↦ z ::ₛ s` of one moving point generates `π₂` (`Sym.pi2MulEquivInt_symm_ofAdd_one`). This file
computes their multiplicities `n_p` at the basepoint divisors `V_p`, for points `p` off `s`: the
sphere of `k` moving points meets every such `V_p`, at finite `p` and at `p = ∞`, with
multiplicity `k`, and the sphere `z ↦ z ::ₛ s` meets every such finite `V_p` once. So for these
representative spheres the multiplicity at a basepoint off `s` equals their class in `π₂`, and the
representative `z ↦ z ::ₛ s` of the generator of `π₂(Sym^(b-1)(S²))`, for `b ≥ 2`, has
`n_{z_i} = 1` at each of `b` finite basepoints `z_i` off `s`, the property of the sphere class
that the gradings of a multi-pointed Heegaard diagram of genus zero use. This file does not prove
that `n_p` depends only on the homotopy class of the sphere.

The multiplicities are the basepoint intersection numbers `TauCeti.basepointIntersectionNumber`,
which are defined for curves parametrized by `ℂ`. A finite point `p` is read through the
parametrization `t ↦ (t : OnePoint ℂ)` of the sphere minus `∞`. For `k > 0` it misses only the
point `(replicate k ∞).append s` of the sphere, and that point is off `V_p` since `p ∉ s`; for
`k = 0` the sphere is the constant `s` and the parametrization misses nothing. The point
`∞` is read through the parametrization `OnePoint.invChart.symm`, `t ↦ t⁻¹` with `0 ↦ ∞`, of the
sphere minus `0`.

## Main results

* `TauCeti.basepointIntersectionNumber_coe_cons_left_eq_one`: the generator `t ↦ t ::ₛ s` meets
  `V_p` once, for every finite `p ∉ s`.
* `TauCeti.basepointIntersectionNumber_coe_replicate_append_eq`: the sphere
  `t ↦ (replicate k t).append s` meets `V_p` with multiplicity `k`, for every finite `p ∉ s`.
* `TauCeti.basepointIntersectionNumber_invChart_symm_replicate_append_eq`: the same at `p = ∞`,
  when `∞ ∉ s`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (`π₂` of the symmetric products
  and the multiplicity `n_z` of the sphere class).
-/

public section

open OnePoint Set

namespace TauCeti

variable {k m : ℕ} {s : Sym (OnePoint ℂ) m}

/-- **The representative of the generator of `π₂(Sym^(m+1)(S²))` meets every finite basepoint
divisor once.** For an unordered tuple `s` of points of the Riemann sphere and a finite point
`p ∉ s`, the sphere `t ↦ t ::ₛ s` of one moving point meets the basepoint divisor `V_p` with
multiplicity `1`. -/
theorem basepointIntersectionNumber_coe_cons_left_eq_one {p : ℂ} (hp : (p : OnePoint ℂ) ∉ s) :
    basepointIntersectionNumber (p : OnePoint ℂ) (fun t : ℂ => (t : OnePoint ℂ) ::ₛ s) univ = 1 :=
  basepointIntersectionNumber_cons_left_eq_one isOpen_univ hp
    (contMDiff_coe.mdifferentiable (by simp)).mdifferentiableOn coe_injective.injOn
    (mem_image_of_mem _ (mem_univ p))

/-- **The sphere of `k` points moving together meets every finite basepoint divisor `k` times.**
For an unordered tuple `s` of points of the Riemann sphere and a finite point `p ∉ s`, the sphere
`t ↦ (replicate k t).append s`, whose class in `π₂` is `k` when `k + m ≠ 0`, meets the basepoint
divisor `V_p` with multiplicity `k`. For `p = ∞` see
`TauCeti.basepointIntersectionNumber_invChart_symm_replicate_append_eq`. -/
theorem basepointIntersectionNumber_coe_replicate_append_eq {p : ℂ}
    (hp : (p : OnePoint ℂ) ∉ s) :
    basepointIntersectionNumber (p : OnePoint ℂ)
      (fun t : ℂ => (Sym.replicate k (t : OnePoint ℂ)).append s) univ = k :=
  basepointIntersectionNumber_replicate_append_eq isOpen_univ hp
    (contMDiff_coe.mdifferentiable (by simp)).mdifferentiableOn coe_injective.injOn
    (mem_image_of_mem _ (mem_univ p))

/-- **The sphere of `k` points moving together meets the divisor at infinity `k` times.** For an
unordered tuple `s` of points of the Riemann sphere not containing `∞`, the sphere
`t ↦ (replicate k t).append s`, read through the parametrization `t ↦ t⁻¹` (with `0 ↦ ∞`) of the
sphere minus `0`, meets the basepoint divisor `V_∞` with multiplicity `k`. -/
theorem basepointIntersectionNumber_invChart_symm_replicate_append_eq (hs : ∞ ∉ s) :
    basepointIntersectionNumber (∞ : OnePoint ℂ)
      (fun t : ℂ => (Sym.replicate k (invChart.symm t)).append s) univ = k := by
  refine basepointIntersectionNumber_replicate_append_eq isOpen_univ hs
    (contMDiff_invChart_symm.mdifferentiable (by simp)).mdifferentiableOn ?_
    ⟨0, mem_univ 0, invChart_symm_zero⟩
  simpa [invChart_target] using (invChart (𝕜 := ℂ)).symm.injOn

end TauCeti

end
