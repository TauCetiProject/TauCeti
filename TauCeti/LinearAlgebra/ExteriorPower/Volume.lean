/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.ExteriorPower.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# The volume of a sesquilinear form

Let `M` be a module over a commutative ring `R`, `σ : R →+* R` a ring endomorphism and
`B : M →ₛₗ[σ] M →ₗ[R] R` a `σ`-sesquilinear form, conjugate-linear in its first argument. A
trivialisation `d : ⋀[R]^n M ≃ₗ[R] R` of the degree-`n` exterior power singles out the vector
`w = d.symm 1`, and the *volume* of `B` relative to `d` is the value of the induced Gram form
`B.sesqExteriorPower n` at `(w, w)`:

  `B.sesqVolume d = B.sesqExteriorPower n w w`.

Since every vector of `⋀[R]^n M` is the multiple `d x • w`, the volume determines the induced form
on that line: `B.sesqExteriorPower n x y = σ (d x) * d y * B.sesqVolume d`. Evaluated on exterior
products of families this gives, for every pair of families `v, v'` of `n` vectors,

  `σ (d (v₀ ∧ ⋯)) * d (v'₀ ∧ ⋯) * B.sesqVolume d = det (B (v i) (v' j))`,

so for a basis `b` indexed by `Fin n`, with `c = d (b₀ ∧ ⋯ ∧ b_{n-1})`, the volume is the Gram
determinant divided by the norm `σ c * c`. It therefore vanishes exactly when the Gram
determinant does, and its class modulo norms `σ x * x` is that of the Gram determinant.
Rescaling the trivialisation by `α` divides the volume by `σ α * α`, and for involutive `σ` a
Hermitian form has a volume fixed by `σ`.

This is the volume `vol(H, d_U)` of Ichino–Prasanna. For a Hermitian form on a four-dimensional
space over a quadratic extension `E`, it is the parameter `J` of the quaternion algebra
`E ⊕ Ej`, `j² = J`, that acts on the second exterior power through the conjugate-linear exterior
operator.

## Main definitions

* `LinearMap.sesqVolume`: the volume of a sesquilinear form relative to a trivialisation of an
  exterior power.

## Main results

* `LinearMap.sesqExteriorPower_apply_eq_mul_sesqVolume`: the induced Gram form on a trivialised
  exterior power is the volume times `σ (d x) * d y`.
* `LinearMap.mul_sesqVolume_eq_det`, `LinearMap.mul_sesqVolume_eq_det_toMatrix₂`: the Gram
  determinant of two families, or of a basis, in terms of the volume.
* `LinearMap.sesqVolume_exteriorPowerTopEquiv`: relative to the trivialisation normalised on a
  basis, the volume is the Gram determinant of that basis.
* `LinearMap.sesqVolume_eq_det_div`: the volume as a Gram determinant over the norm of the value
  of the trivialisation on a basis.
* `LinearMap.mul_sesqVolume_eq_prod`, `LinearMap.sesqVolume_eq_prod_div`: the diagonal formula
  for an orthogonal basis.
* `LinearMap.mul_sesqVolume_of_apply_eq_mul`: the rescaling law.
* `LinearMap.sesqVolume_compl₂`: precomposing the second argument with an endomorphism `f`
  multiplies the volume by `det f`; `LinearMap.sesqVolume_comp`: precomposing the first argument
  multiplies it by `σ (det f)`; `LinearMap.sesqVolume_smul`: scaling the form by `c` multiplies
  it by `c ^ n`.
* `LinearMap.apply_det_mul_det_of_apply_eq_mul`: **the determinant norm identity**: a similitude
  `g` with multiplier `ν` of a form whose volume is not a zero divisor has
  `σ (det g) * det g = ν ^ finrank R M`. `LinearMap.apply_det_mul_det_of_similitude` allows the
  multiplier to come from a monoid acting on `R`.
* `LinearMap.isUnit_sesqVolume_iff`, `LinearMap.sesqVolume_ne_zero_iff`: the volume is
  invertible exactly when the Gram matrix of a basis is.
* `LinearMap.IsSymm.apply_sesqVolume`: the volume of a Hermitian form is fixed by `σ`.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*, §5.1
  and §5.2, Proposition 5.1 and Definition 5.2.
-/

public section

open exteriorPower

namespace LinearMap

variable {R M : Type*} [CommRing R] {σ : R →+* R} [AddCommGroup M] [Module R M] {n : ℕ}

/-- The volume of the `σ`-sesquilinear form `B` relative to a trivialisation `d` of the degree-`n`
exterior power: the value of the induced Gram form `B.sesqExteriorPower n` on the vector
`d.symm 1`. For a basis `b` it is `det (B (b i) (b j)) / (σ c * c)` with `c = d (b₀ ∧ ⋯)`
(`LinearMap.sesqVolume_eq_det_div`). -/
noncomputable def sesqVolume (B : M →ₛₗ[σ] M →ₗ[R] R) (d : ⋀[R]^n M ≃ₗ[R] R) : R :=
  B.sesqExteriorPower n (d.symm 1) (d.symm 1)

/-- Unfolding lemma for `LinearMap.sesqVolume`. -/
theorem sesqVolume_def (B : M →ₛₗ[σ] M →ₗ[R] R) (d : ⋀[R]^n M ≃ₗ[R] R) :
    B.sesqVolume d = B.sesqExteriorPower n (d.symm 1) (d.symm 1) :=
  (rfl)

/-- On a trivialised exterior power the induced Gram form is determined by the volume:
`B.sesqExteriorPower n x y = σ (d x) * d y * B.sesqVolume d`. -/
theorem sesqExteriorPower_apply_eq_mul_sesqVolume (B : M →ₛₗ[σ] M →ₗ[R] R)
    (d : ⋀[R]^n M ≃ₗ[R] R) (x y : ⋀[R]^n M) :
    B.sesqExteriorPower n x y = σ (d x) * d y * B.sesqVolume d := by
  have key (z : ⋀[R]^n M) : d z • d.symm 1 = z := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  conv_lhs => rw [← key x, ← key y]
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, sesqVolume_def]
  ring

/-- The Gram determinant of two families of `n` vectors is the volume times
`σ (d (v₀ ∧ ⋯)) * d (v'₀ ∧ ⋯)`. -/
theorem mul_sesqVolume_eq_det (B : M →ₛₗ[σ] M →ₗ[R] R) (d : ⋀[R]^n M ≃ₗ[R] R)
    (v v' : Fin n → M) :
    σ (d (ιMulti R n v)) * d (ιMulti R n v') * B.sesqVolume d =
      (Matrix.of fun i j ↦ B (v i) (v' j)).det := by
  rw [← sesqExteriorPower_apply_eq_mul_sesqVolume, sesqExteriorPower_ιMulti_ιMulti]

/-- For a basis `b` indexed by `Fin n`, the Gram determinant of `b` is the volume times the norm
`σ c * c` of `c = d (b₀ ∧ ⋯ ∧ b_{n-1})`. -/
theorem mul_sesqVolume_eq_det_toMatrix₂ (B : M →ₛₗ[σ] M →ₗ[R] R) (d : ⋀[R]^n M ≃ₗ[R] R)
    (b : Module.Basis (Fin n) R M) :
    σ (d (ιMulti R n b)) * d (ιMulti R n b) * B.sesqVolume d = (toMatrix₂ b b B).det := by
  rw [mul_sesqVolume_eq_det]
  congr 1
  ext i j
  simp [toMatrix₂_apply]

/-- Relative to the trivialisation `b.exteriorPowerTopEquiv` sending the exterior product of the
basis `b` to `1`, the volume is the Gram determinant of `b`. -/
@[simp]
theorem sesqVolume_exteriorPowerTopEquiv (B : M →ₛₗ[σ] M →ₗ[R] R)
    (b : Module.Basis (Fin n) R M) :
    B.sesqVolume b.exteriorPowerTopEquiv = (toMatrix₂ b b B).det := by
  simpa [Module.Basis.det_self] using B.mul_sesqVolume_eq_det_toMatrix₂ b.exteriorPowerTopEquiv b

/-- In positive degree, the zero form has volume zero. -/
@[simp]
theorem sesqVolume_zero [NeZero n] (d : ⋀[R]^n M ≃ₗ[R] R) :
    (0 : M →ₛₗ[σ] M →ₗ[R] R).sesqVolume d = 0 := by
  simp [sesqVolume_def]

/-- **Rescaling law.** If the trivialisation `d'` is `α` times the trivialisation `d`, then
`σ α * α * B.sesqVolume d' = B.sesqVolume d`: rescaling the trivialisation by `α` divides the
volume by the norm `σ α * α`. -/
theorem mul_sesqVolume_of_apply_eq_mul (B : M →ₛₗ[σ] M →ₗ[R] R) {d d' : ⋀[R]^n M ≃ₗ[R] R}
    {α : R} (hd : ∀ x, d' x = α * d x) :
    σ α * α * B.sesqVolume d' = B.sesqVolume d := by
  have h := B.sesqExteriorPower_apply_eq_mul_sesqVolume d' (d.symm 1) (d.symm 1)
  rw [hd, LinearEquiv.apply_symm_apply, mul_one] at h
  rw [← h, sesqVolume_def]

/-- **The diagonal formula.** For a basis `b` indexed by `Fin n` and orthogonal for `B`, with
`c = d (b₀ ∧ ⋯ ∧ b_{n-1})`, the product of the diagonal values is `σ c * c * B.sesqVolume d`. -/
theorem mul_sesqVolume_eq_prod (B : M →ₛₗ[σ] M →ₗ[R] R) (d : ⋀[R]^n M ≃ₗ[R] R)
    {b : Module.Basis (Fin n) R M} (hb : B.IsOrthoᵢ b) :
    σ (d (ιMulti R n b)) * d (ιMulti R n b) * B.sesqVolume d = ∏ i, B (b i) (b i) := by
  rw [mul_sesqVolume_eq_det_toMatrix₂, hb.toMatrix₂_eq_diagonal, Matrix.det_diagonal]

/-- The volume is a unit exactly when the Gram matrix of a basis indexed by `Fin n` is
invertible. -/
theorem isUnit_sesqVolume_iff (B : M →ₛₗ[σ] M →ₗ[R] R) (d : ⋀[R]^n M ≃ₗ[R] R)
    (b : Module.Basis (Fin n) R M) :
    IsUnit (B.sesqVolume d) ↔ IsUnit (toMatrix₂ b b B) := by
  have hc := b.isUnit_apply_ιMulti d
  rw [Matrix.isUnit_iff_isUnit_det, ← mul_sesqVolume_eq_det_toMatrix₂, IsUnit.mul_iff,
    IsUnit.mul_iff]
  exact ⟨fun h ↦ ⟨⟨hc.map σ, hc⟩, h⟩, fun h ↦ h.2⟩

/-- The volume is nonzero exactly when the Gram determinant of a basis indexed by `Fin n` is
nonzero. -/
theorem sesqVolume_ne_zero_iff (B : M →ₛₗ[σ] M →ₗ[R] R) (d : ⋀[R]^n M ≃ₗ[R] R)
    (b : Module.Basis (Fin n) R M) :
    B.sesqVolume d ≠ 0 ↔ (toMatrix₂ b b B).det ≠ 0 := by
  have hc := b.isUnit_apply_ιMulti d
  rw [not_iff_not, ← mul_sesqVolume_eq_det_toMatrix₂, ((hc.map σ).mul hc).mul_right_eq_zero]

/-- Precomposing the second argument of `B` with an endomorphism `f` of a finite free module
multiplies the volume relative to a trivialisation of the top exterior power by `det f`. -/
@[simp]
theorem sesqVolume_compl₂ [Module.Free R M] (B : M →ₛₗ[σ] M →ₗ[R] R) (f : M →ₗ[R] M)
    (d : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) :
    (B.compl₂ f).sesqVolume d = LinearMap.det f * B.sesqVolume d := by
  rw [sesqVolume_def, sesqExteriorPower_compl₂_apply, f.map_exteriorPower_finrank_eq_det_smul,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul, sesqVolume_def]

/-- Precomposing the first argument of `B` with an endomorphism `f` of a finite free module
multiplies the volume relative to a trivialisation of the top exterior power by `σ (det f)`. -/
@[simp]
theorem sesqVolume_comp [Module.Free R M] (B : M →ₛₗ[σ] M →ₗ[R] R) (f : M →ₗ[R] M)
    (d : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) :
    (B.comp f).sesqVolume d = σ (LinearMap.det f) * B.sesqVolume d := by
  simp [sesqVolume_def, f.map_exteriorPower_finrank_eq_det_smul]

/-- Scaling a form by `c` scales its volume relative to a trivialisation of the degree-`n`
exterior power by `c ^ n`. -/
@[simp]
theorem sesqVolume_smul (c : R) (B : M →ₛₗ[σ] M →ₗ[R] R) (d : ⋀[R]^n M ≃ₗ[R] R) :
    (c • B).sesqVolume d = c ^ n * B.sesqVolume d := by
  simp [sesqVolume_def]

/-- **The determinant of a similitude times the volume.** If an endomorphism `g` of a finite free
module scales `B` by `ν`, that is `B (g x) (g y) = ν * B x y`, then
`σ (det g) * det g * vol(B) = ν ^ finrank R M * vol(B)` for every trivialisation of the top
exterior power. No nondegeneracy of `B` is needed. -/
theorem apply_det_mul_det_mul_sesqVolume_of_apply_eq_mul [Module.Free R M]
    {B : M →ₛₗ[σ] M →ₗ[R] R} {g : M →ₗ[R] M} {ν : R} (hg : ∀ x y, B (g x) (g y) = ν * B x y)
    (d : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) :
    σ (LinearMap.det g) * LinearMap.det g * B.sesqVolume d =
      ν ^ Module.finrank R M * B.sesqVolume d := by
  have h : (B.comp g).compl₂ g = ν • B := LinearMap.ext₂ fun x y ↦ by simp [hg]
  have := congrArg (sesqVolume · d) h
  simp only [sesqVolume_compl₂, sesqVolume_comp, sesqVolume_smul] at this
  rw [← this]
  ring

/-- **The determinant norm identity for similitudes.** If an endomorphism `g` of a finite free
module scales `B` by `ν`, that is `B (g x) (g y) = ν * B x y`, and the volume of `B` is not a zero
divisor, then `σ (det g) * det g = ν ^ finrank R M`. Over a field the hypothesis says that the
Gram matrix of `B` in a basis is invertible (`LinearMap.sesqVolume_ne_zero_iff`); for a Hermitian
form over a quadratic extension `E/F` with Galois involution `σ`, this is
`N_{E/F} (det g) = ν ^ finrank E M`. -/
theorem apply_det_mul_det_of_apply_eq_mul [Module.Free R M] {B : M →ₛₗ[σ] M →ₗ[R] R}
    {g : M →ₗ[R] M} {ν : R} (hg : ∀ x y, B (g x) (g y) = ν * B x y)
    {d : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R} (hd : B.sesqVolume d ∈ nonZeroDivisors R) :
    σ (LinearMap.det g) * LinearMap.det g = ν ^ Module.finrank R M :=
  (mul_cancel_right_mem_nonZeroDivisors hd).1
    (apply_det_mul_det_mul_sesqVolume_of_apply_eq_mul hg d)

/-- **Determinant norm identity** for a similitude of a form of regular volume.
In finite dimension over a field this requires precisely a nonzero Gram determinant. -/
theorem apply_det_mul_det_of_similitude [Module.Free R M] {H : M →ₛₗ[σ] M →ₗ[R] R}
    {vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R} (hvol : IsRightRegular (H.sesqVolume vol))
    {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    {f : M →ₗ[R] M} {ν : S} (hf : ∀ x y, H (f x) (f y) = ν • H x y) :
    σ (LinearMap.det f) * LinearMap.det f = ν ^ Module.finrank R M • (1 : R) := by
  rw [mul_comm]
  apply hvol
  have h := sesqExteriorPower_map_map_of_similitude (ν := ν) hf (Module.finrank R M)
    (vol.symm 1) (vol.symm 1)
  simpa only [sesqVolume_def, f.map_exteriorPower_finrank_eq_det_smul, LinearMap.smul_apply,
    LinearMap.id_apply, map_smulₛₗ, RingHom.id_apply, smul_eq_mul, mul_assoc, smul_one_mul] using h

section Field

variable {K V : Type*} [Field K] {σ : K →+* K} [AddCommGroup V] [Module K V]

/-- **The volume in a basis.** For a basis `b` indexed by `Fin n` and `c = d (b₀ ∧ ⋯ ∧ b_{n-1})`,
the volume is `det (B (b i) (b j)) / (σ c * c)`. In particular this quotient does not depend on
the basis. -/
theorem sesqVolume_eq_det_div (B : V →ₛₗ[σ] V →ₗ[K] K) (d : ⋀[K]^n V ≃ₗ[K] K)
    (b : Module.Basis (Fin n) K V) :
    B.sesqVolume d = (toMatrix₂ b b B).det / (σ (d (ιMulti K n b)) * d (ιMulti K n b)) := by
  have hc := (b.isUnit_apply_ιMulti d).ne_zero
  rw [← mul_sesqVolume_eq_det_toMatrix₂,
    mul_div_cancel_left₀ _ (mul_ne_zero ((map_ne_zero σ).mpr hc) hc)]

/-- **The diagonal formula over a field.** For a basis `b` indexed by `Fin n` and orthogonal for
`B`, the volume is `(∏ i, B (b i) (b i)) / (σ c * c)` with `c = d (b₀ ∧ ⋯ ∧ b_{n-1})`. -/
theorem sesqVolume_eq_prod_div (B : V →ₛₗ[σ] V →ₗ[K] K) (d : ⋀[K]^n V ≃ₗ[K] K)
    {b : Module.Basis (Fin n) K V} (hb : B.IsOrthoᵢ b) :
    B.sesqVolume d = (∏ i, B (b i) (b i)) / (σ (d (ιMulti K n b)) * d (ιMulti K n b)) := by
  have hc := (b.isUnit_apply_ιMulti d).ne_zero
  rw [← mul_sesqVolume_eq_prod B d hb,
    mul_div_cancel_left₀ _ (mul_ne_zero ((map_ne_zero σ).mpr hc) hc)]

end Field

/-- **The volume of a Hermitian form is fixed by `σ`.** If `σ` is involutive and `B` is
`σ`-Hermitian, then `σ (B.sesqVolume d) = B.sesqVolume d`, so the volume lies in the fixed ring
of `σ`. -/
theorem IsSymm.apply_sesqVolume {B : M →ₛₗ[σ] M →ₗ[R] R} (hσ : Function.Involutive σ)
    (hB : B.IsSymm) (d : ⋀[R]^n M ≃ₗ[R] R) : σ (B.sesqVolume d) = B.sesqVolume d :=
  isSymm_def.mp (hB.sesqExteriorPower hσ n) _ _

end LinearMap
