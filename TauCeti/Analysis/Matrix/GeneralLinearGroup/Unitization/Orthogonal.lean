/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic

/-!
# `K₁` of orthogonal sums of star homomorphisms

Let `α β : A →⋆ₙₐ[ℂ] B` be star homomorphisms of C⋆-algebras with orthogonal ranges in the sense
that `α a * β b = 0` for all `a b : A`, and let `σ` be a star homomorphism with `σ a = α a + β a`.
Then `σ` induces on `K₁` the product of the maps induced by `α` and `β`
(`TauCeti.UnitizationKOne.map_apply_eq_mul_of_mul_eq_zero`, and
`TauCeti.UnitizationKOne.map_eq_mul_of_mul_eq_zero` as an equality of homomorphisms).

On a representative `u = 1 + x` of a class of `K₁(A)` with scalar part `1`, the entrywise images
satisfy `(1 + α(x)) (1 + β(x)) = 1 + α(x) + β(x) + α(x) β(x) = 1 + σ(x)`, since the matrix
product `α(x) β(x)` vanishes entrywise.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), 8.1.5.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

namespace UnitizationKOne

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **`K₁` of an orthogonal sum.** If `σ a = α a + β a` and `α a * β b = 0` for all `a b`, then
`σ` induces on `K₁` the product of the maps induced by `α` and `β`. -/
theorem map_apply_eq_mul_of_mul_eq_zero {σ α β : A →⋆ₙₐ[ℂ] B} (hσ : ∀ a, σ a = α a + β a)
    (hαβ : ∀ a b, α a * β b = 0) (x : UnitizationKOne ℂ A) :
    map σ x = map α x * map β x := by
  obtain ⟨n, u, hu, hx⟩ := exists_mk_eq x.property
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_map_of_mk_eq σ hx, coe_map_of_mk_eq α hx, coe_map_of_mk_eq β hx,
    ← map_mul]
  congr 1
  apply Units.ext
  simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    RingHom.mapMatrix_apply, RingHom.coe_coe]
  exact Matrix.map_starMap_eq_mul_of_orthogonal hσ hαβ <| Matrix.ext fun i j ↦ by
    simpa using congr_fun₂ (mem_unitizationGLFstOne_iff.1 hu) i j

/-- **`K₁` is additive on orthogonal sums.** If `σ a = α a + β a` and `α a * β b = 0` for all
`a b`, then `σ_* = α_* · β_*` as homomorphisms on `K₁`. This is the homomorphism form of
`TauCeti.UnitizationKOne.map_apply_eq_mul_of_mul_eq_zero`. -/
theorem map_eq_mul_of_mul_eq_zero {σ α β : A →⋆ₙₐ[ℂ] B} (hσ : ∀ a, σ a = α a + β a)
    (hαβ : ∀ a b, α a * β b = 0) : map σ = map α * map β :=
  MonoidHom.ext (map_apply_eq_mul_of_mul_eq_zero hσ hαβ)

end UnitizationKOne

end TauCeti
