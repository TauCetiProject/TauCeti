/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.CuntzFamily
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AlgebraicK1

/-!
# `K₁` of orthogonal sums and corners of star homomorphisms

Let `α β : A →⋆ₙₐ[ℂ] B` be star homomorphisms of C⋆-algebras with orthogonal ranges in the sense
that `α a * β b = 0` for all `a b : A`, and let `σ` be a star homomorphism with `σ a = α a + β a`.
Then `σ` induces on `K₁` the product of the maps induced by `α` and `β`
(`TauCeti.UnitizationKOne.map_apply_eq_mul_of_mul_eq_zero`, and
`TauCeti.UnitizationKOne.map_eq_mul_of_mul_eq_zero` as an equality of homomorphisms).

On a representative `u = 1 + x` of a class of `K₁(A)` with scalar part `1`, the entrywise images
satisfy `(1 + α(x)) (1 + β(x)) = 1 + α(x) + β(x) + α(x) β(x) = 1 + σ(x)`, since the matrix
product `α(x) β(x)` vanishes entrywise.

If instead `ψ a = s * φ a * s'` with `s' * s * φ a = φ a`, as for the corner embedding along an
isometry `s` and `s' = s⋆`, then `φ` and `ψ` induce the same map on `K₁`
(`TauCeti.UnitizationKOne.map_eq_of_eq_mul_mul`), because `1 + (s φ(x)) s'` and
`1 + s' (s φ(x)) = 1 + φ(x)` have the same class in algebraic `K₁`.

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

/-- **`K₁` ignores isometric corners.** If `ψ a = s * φ a * s'` and `s' * s * φ a = φ a` for all
`a`, for instance if `s` is an isometry of a unital algebra `B` and `s' = s⋆`, then `φ` and `ψ`
induce the same map on `K₁`. -/
theorem map_eq_of_eq_mul_mul {φ ψ : A →⋆ₙₐ[ℂ] B} {s s' : B} (hψ : ∀ a, ψ a = s * φ a * s')
    (hs : ∀ a, s' * (s * φ a) = φ a) : map ψ = map φ := by
  refine MonoidHom.ext fun x ↦ Subtype.ext ?_
  obtain ⟨n, u, hu, hx⟩ := exists_mk_eq x.property
  rw [coe_map_of_mk_eq ψ hx, coe_map_of_mk_eq φ hx, ← AlgebraicK1.toStableComponentGroup_mk,
    ← AlgebraicK1.toStableComponentGroup_mk, ← AlgebraicK1.mkOfFintype_fin]
  -- `u = 1 + x` with `x` over `A`, and `1 + s φ(x) s'` has the class of `1 + s' s φ(x)`.
  have key (θ : A →⋆ₙₐ[ℂ] B) :
      (u : Matrix (Fin n) (Fin n) (Unitization ℂ A)).map (Unitization.starMap θ) =
        1 + (((u : Matrix (Fin n) (Fin n) (Unitization ℂ A)).map fun x ↦ x.snd).map θ).map (↑) := by
    rw [← map_starMap_one_add_map_inr,
      one_add_map_inr_map_snd (map_fst_eq_one_of_mem_unitizationGLFstOne hu)]
  refine congrArg _ (AlgebraicK1.mkOfFintype_eq_mkOfFintype_of_coe_eq_one_add_mul
    (a := Matrix.of fun i j ↦ ((s * φ (u i j).snd : B) : Unitization ℂ B))
    (b := diagonal fun _ ↦ (s' : Unitization ℂ B)) ?_ ?_)
  · refine (key ψ).trans (congrArg _ ?_)
    ext1 i j
    simp [hψ]
  · refine (key φ).trans (congrArg _ ?_)
    ext1 i j
    simp [← Unitization.inr_mul, hs]

/-- **`K₁` of a sum along isometries.** If the isometries `s i` of a unital algebra have orthogonal
ranges, then `a ↦ ∑ i, s i * τ i a * (s i)⋆` induces on `K₁` the product of the maps induced by the
`τ i`. -/
theorem map_sumHom_apply {ι D : Type*} [Fintype ι] [CStarAlgebra D] {s : ι → D}
    (hs : IsOrthogonalIsometryFamily s) (τ : ι → A →⋆ₙₐ[ℂ] D) (x : UnitizationKOne ℂ A) :
    map (hs.sumHom τ) x = ∏ i, map (τ i) x := by
  have key (n : ℕ) {s : Fin n → D} (hs : IsOrthogonalIsometryFamily s)
      (τ : Fin n → A →⋆ₙₐ[ℂ] D) : map (hs.sumHom τ) x = ∏ i, map (τ i) x := by
    induction n with
    | zero =>
      have h : hs.sumHom τ = 0 := NonUnitalStarAlgHom.ext fun a ↦ by
        simp [IsOrthogonalIsometryFamily.sumHom_apply]
      simp [h, map_zero_eq_one]
    | succ n ih =>
      -- Split off the first corner, which is a sum along a family with one member.
      have h0 := hs.comp_injective (f := fun _ : Unit ↦ 0) (Function.injective_of_subsingleton _)
      have h1 := hs.comp_injective (Fin.succ_injective n)
      have hα (a : A) : h0.sumHom (fun _ ↦ τ 0) a = s 0 * τ 0 a * star (s 0) := by
        simp [IsOrthogonalIsometryFamily.sumHom_apply]
      have hmap : map (h0.sumHom fun _ ↦ τ 0) = map (τ 0) := map_eq_of_eq_mul_mul hα fun a ↦ by
        rw [← mul_assoc, hs.star_mul_self, one_mul]
      rw [map_apply_eq_mul_of_mul_eq_zero (α := h0.sumHom fun _ ↦ τ 0)
        (β := h1.sumHom fun i ↦ τ i.succ) (fun a ↦ ?_) (fun a b ↦ ?_), hmap, ih,
        Fin.prod_univ_succ]
      · simp [IsOrthogonalIsometryFamily.sumHom_apply, Fin.sum_univ_succ]
      · rw [hα, h1.sumHom_apply, Finset.mul_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h : star (s 0) * s i.succ = 0 := hs.star_mul_of_ne (Fin.succ_ne_zero i).symm
        simp only [Function.comp_apply, mul_assoc]
        rw [← mul_assoc (star (s 0)), h, zero_mul, mul_zero, mul_zero]
  let e := (Fintype.equivFin ι).symm
  rw [← hs.sumHom_comp_equiv τ e, key, ← e.prod_comp]
  simp only [Function.comp_apply]

end UnitizationKOne

end TauCeti
