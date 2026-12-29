/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star

/-!
# Real Clifford algebras acting on complex and Hermitian modules

Let `Q` be a real quadratic form on `M` and `W` a complex vector space carrying a real algebra
map `ρ : CliffordAlgebra Q → End_ℂ W`; write `c(v) = ρ (ι Q v)`. The Clifford relation gives
`c(v)² = Q v`, so `c(v)` is invertible when `Q v ≠ 0`, and for an anisotropic form and a nonzero
`ψ` the real-linear map `v ↦ c(v) ψ` is injective.

When `W` is a finite-dimensional complex inner product space and the generators act
skew-adjointly, `c(v)* = -c(v)`, `W` is a Hermitian Clifford module, such as a fibre of the
spinor bundle of a `Spinᶜ` manifold. Skew-adjointness of the generators then propagates to the
whole algebra: the adjoint of `ρ a` is `ρ (star a)`, where `star = reverse ∘ involute` is
Mathlib's Clifford conjugation. For the negative-definite form `Q v = -‖v‖²` of a real inner
product space, `c(v)* c(v) = -c(v)² = ‖v‖²`, so Clifford multiplication by `v` scales every norm
by `‖v‖`.

## Main results

* `CliffordAlgebra.map_ι_mul_map_ι`, `CliffordAlgebra.map_ι_apply_map_ι_apply`:
  `c(v) c(v) = Q v`, as operators and pointwise.
* `CliffordAlgebra.map_ι_apply_map_ι_apply_comm_of_isOrtho`: `c(a) c(b) = -c(b) c(a)` pointwise
  for `Q`-orthogonal `a` and `b`.
* `CliffordAlgebra.map_ι_injective`: `c(v)` is injective when `Q v ≠ 0`.
* `CliffordAlgebra.map_ι_apply_left_injective`: `v ↦ c(v) ψ` is injective for `ψ ≠ 0` and an
  anisotropic `Q`.
* `CliffordAlgebra.adjoint_map_eq_map_star`: `(ρ a)* = ρ (star a)` on a Hermitian Clifford
  module.
* `CliffordAlgebra.norm_map_ι_apply_sq`: `‖c(v) ψ‖² = -Q v ‖ψ‖²` on a Hermitian Clifford module,
  and `CliffordAlgebra.norm_map_ι_apply`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖` when `Q v = -‖v‖²`.
* `CliffordAlgebra.re_inner_map_ι_apply_map_ι_apply`: its polarization,
  `Re ⟪c(v) ψ, c(w) ψ⟫ = -polar Q v w ‖ψ‖² / 2`.
* `CliffordAlgebra.inner_apply_apply_eq_neg_inner_apply_apply_of_isometry`,
  `CliffordAlgebra.apply_apply_self_eq_neg_inner_smul_of_isometry`,
  `CliffordAlgebra.norm_apply_apply_of_isometry`, `CliffordAlgebra.apply_apply_comm_of_isometry`:
  a bilinear map `c : T → End S` which an isometry `S → W`, with a map or an isometry `T → M`,
  carries to Clifford multiplication is skew-adjoint, satisfies `c(v)² = -⟪v, v⟫`, scales norms by
  `‖v‖` and commutes with the endomorphism carried to multiplication by `i`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I, §5.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

namespace CliffordAlgebra

variable {M : Type*} {W : Type*}

section Module

variable [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M} [AddCommGroup W] [Module ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)

/-- The Clifford relation in a module: `c(v) c(v) = Q v`. -/
theorem map_ι_mul_map_ι (v : M) : ρ (ι Q v) * ρ (ι Q v) = ((Q v : ℝ) : ℂ) • 1 := by
  rw [← map_mul, ι_sq_scalar, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    Complex.coe_smul]

/-- The Clifford relation applied to a vector of the module: `c(v) (c(v) ψ) = Q v ψ`. -/
@[simp]
theorem map_ι_apply_map_ι_apply (v : M) (ψ : W) :
    ρ (ι Q v) (ρ (ι Q v) ψ) = ((Q v : ℝ) : ℂ) • ψ := by
  rw [← mul_apply_eq_comp, map_ι_mul_map_ι, LinearMap.smul_apply, one_apply_eq_self]

/-- Clifford multiplications by `Q`-orthogonal vectors anticommute:
`c(a) (c(b) ψ) = -c(b) (c(a) ψ)`. -/
theorem map_ι_apply_map_ι_apply_comm_of_isOrtho {a b : M} (h : Q.IsOrtho a b) (ψ : W) :
    ρ (ι Q a) (ρ (ι Q b) ψ) = -ρ (ι Q b) (ρ (ι Q a) ψ) := by
  rw [← mul_apply_eq_comp, ← map_mul, ι_mul_ι_comm_of_isOrtho h, map_neg, map_mul,
    LinearMap.neg_apply, mul_apply_eq_comp]

/-- Clifford multiplication by a vector `v` with `Q v ≠ 0` is injective. -/
theorem map_ι_injective {v : M} (hv : Q v ≠ 0) : Function.Injective (ρ (ι Q v)) := by
  refine (injective_iff_map_eq_zero _).2 fun ψ hψ ↦ ?_
  have h := map_ι_apply_map_ι_apply ρ v ψ
  rw [hψ, map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast hv)

/-- For an anisotropic form and a nonzero `ψ`, Clifford multiplication `v ↦ c(v) ψ` is
injective. -/
theorem map_ι_apply_left_injective (hQ : Q.Anisotropic) {ψ : W} (hψ : ψ ≠ 0) :
    Function.Injective fun v ↦ ρ (ι Q v) ψ := by
  intro v w h
  by_contra hvw
  have hne : Q (v - w) ≠ 0 := fun h0 ↦ hvw (sub_eq_zero.1 (hQ _ h0))
  refine hψ (map_ι_injective ρ hne ?_)
  simp only [map_sub, LinearMap.sub_apply, map_zero]
  exact sub_eq_zero.2 h

end Module

section Hermitian

variable [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

section Module

variable [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

/-- If the generators act skew-adjointly, `c(v)* = -c(v)`, then the adjoint of the action of any
Clifford element `a` is the action of its Clifford conjugate: `(ρ a)* = ρ (star a)`. -/
theorem adjoint_map_eq_map_star (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (a : CliffordAlgebra Q) : LinearMap.adjoint (ρ a) = ρ (star a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [star_algebraMap, AlgHom.commutes, Module.algebraMap_end_eq_smul_id,
      ← Complex.coe_smul, map_smulₛₗ, LinearMap.adjoint_id, Complex.conj_ofReal]
  | ι v => rw [hρ, star_ι, map_neg]
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.adjoint_comp, ha, hb, star_mul, map_mul,
      Module.End.mul_eq_comp]
  | add a b ha hb => rw [map_add, map_add, ha, hb, star_add, map_add]

/-- On a Hermitian Clifford module, `‖c(v) ψ‖² = -Q v ‖ψ‖²`. -/
theorem norm_map_ι_apply_sq (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (v : M)
    (ψ : W) : ‖ρ (ι Q v) ψ‖ ^ 2 = -Q v * ‖ψ‖ ^ 2 := by
  -- `‖c(v) ψ‖² = Re ⟪ψ, c(v)* c(v) ψ⟫ = Re ⟪ψ, -c(v)² ψ⟫ = -Q v ‖ψ‖²`.
  rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
    ← LinearMap.adjoint_inner_left, hρ, LinearMap.neg_apply, map_ι_apply_map_ι_apply,
    inner_neg_left, inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal]
  push_cast
  ring

/-- On a Hermitian Clifford module, the real part of `⟪c(v) ψ, c(w) ψ⟫` is
`-polar Q v w ‖ψ‖² / 2`, the polarization of `‖c(v) ψ‖² = -Q v ‖ψ‖²`. -/
theorem re_inner_map_ι_apply_map_ι_apply (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (v w : M) (ψ : W) :
    (inner ℂ (ρ (ι Q v) ψ) (ρ (ι Q w) ψ)).re = -QuadraticMap.polar Q v w / 2 * ‖ψ‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) (ρ (ι Q v) ψ) (ρ (ι Q w) ψ)
  rw [← LinearMap.add_apply, ← map_add, ← map_add, norm_map_ι_apply_sq hρ,
    norm_map_ι_apply_sq hρ, norm_map_ι_apply_sq hρ] at h
  simp only [QuadraticMap.polar, RCLike.re_to_complex] at h ⊢
  linarith

end Module

variable [SeminormedAddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

/-- For the negative-definite form `Q v = -‖v‖²` and skew-adjoint generators, Clifford
multiplication by `v` scales norms by `‖v‖`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`. -/
theorem norm_map_ι_apply (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (v : M) (ψ : W) :
    ‖ρ (ι Q v) ψ‖ = ‖v‖ * ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_map_ι_apply_sq hρ, hQ]
  ring

end Hermitian

/-! ### Clifford multiplication read in a frame -/

section Frame

open scoped InnerProductSpace

variable [NormedAddCommGroup W] [InnerProductSpace ℂ W] {T S : Type*} [NormedAddCommGroup T]
  [NormedAddCommGroup S]

section Module

variable [NormedSpace ℝ T] [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} {τ : T → M}

/-- A bilinear map `c` which a map `τ` and an isometry `κ` carry to Clifford multiplication by
skew-adjoint generators, `κ (c v s) = c(τ v) (κ s)`, is skew-adjoint:
`⟪c(v) s, t⟫ = -⟪s, c(v) t⟫`. -/
theorem inner_apply_apply_eq_neg_inner_apply_apply_of_isometry [FiniteDimensional ℂ W]
    [InnerProductSpace ℝ S] {c : T →L[ℝ] S →L[ℝ] S} {κ : S →ₗᵢ[ℝ] W}
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hκc : ∀ v s, κ (c v s) = ρ (ι Q (τ v)) (κ s)) (v : T) (s t : S) :
    ⟪c v s, t⟫_ℝ = -⟪s, c v t⟫_ℝ := by
  let : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
  rw [← κ.inner_map_map, ← κ.inner_map_map, hκc, hκc, real_inner_eq_re_inner ℂ,
    real_inner_eq_re_inner ℂ, ← LinearMap.adjoint_inner_right, hρ, LinearMap.neg_apply,
    inner_neg_right, map_neg]

/-- A bilinear map `c` which a map `τ` and an isometry `κ` carry to Clifford multiplication,
`κ (c v s) = c(τ v) (κ s)`, commutes with an endomorphism `J` carried to multiplication by `i`:
`J (c(v) s) = c(v) (J s)`. -/
theorem apply_apply_comm_of_isometry [NormedSpace ℝ S] {c : T →L[ℝ] S →L[ℝ] S}
    {κ : S →ₗᵢ[ℝ] W} {J : S →L[ℝ] S}
    (hκc : ∀ v s, κ (c v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J s) = Complex.I • κ s)
    (v : T) (s : S) : J (c v s) = c v (J s) :=
  κ.injective <| by rw [hκJ, hκc, hκc, hκJ, map_smul]

end Module

variable [NormedSpace ℝ S] {κ : S →ₗᵢ[ℝ] W} [SeminormedAddCommGroup M] [Module ℝ M]
  {Q : QuadraticForm ℝ M} {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

/-- A bilinear map `c` which isometries `τ` and `κ` carry to Clifford multiplication for
`Q v = -‖v‖²`, `κ (c v s) = c(τ v) (κ s)`, satisfies the Clifford relation
`c(v) c(v) s = -⟪v, v⟫ s`. -/
theorem apply_apply_self_eq_neg_inner_smul_of_isometry [InnerProductSpace ℝ T]
    {c : T →L[ℝ] S →L[ℝ] S} {τ : T →ₗᵢ[ℝ] M} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hκc : ∀ v s, κ (c v s) = ρ (ι Q (τ v)) (κ s)) (v : T) (s : S) :
    c v (c v s) = -⟪v, v⟫_ℝ • s :=
  κ.injective <| by
    rw [hκc, hκc, map_ι_apply_map_ι_apply, Complex.coe_smul, hQ, τ.norm_map,
      LinearIsometry.map_smul, real_inner_self_eq_norm_sq]

/-- A bilinear map `c` which isometries `τ` and `κ` carry to Clifford multiplication by
skew-adjoint generators for `Q v = -‖v‖²`, `κ (c v s) = c(τ v) (κ s)`, scales norms by `‖v‖`:
`‖c(v) s‖ = ‖v‖ ‖s‖`. -/
theorem norm_apply_apply_of_isometry [FiniteDimensional ℂ W] [NormedSpace ℝ T]
    {c : T →L[ℝ] S →L[ℝ] S} {τ : T →ₗᵢ[ℝ] M} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hκc : ∀ v s, κ (c v s) = ρ (ι Q (τ v)) (κ s)) (v : T) (s : S) :
    ‖c v s‖ = ‖v‖ * ‖s‖ := by
  rw [← κ.norm_map, hκc, norm_map_ι_apply hQ hρ, τ.norm_map, κ.norm_map]

end Frame

end CliffordAlgebra
