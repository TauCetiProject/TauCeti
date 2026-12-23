/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates.TensorPowProdSection
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Coordinates

/-!
# Theta coordinates of products of sections

Let `θ` be a system of theta coordinates of type `D` for sections `s i` of a sheaf of modules `M`.
For every family `i : Fin m → ι`, the products `∏ k, θ_(i k)` are theta coordinates of type `m • D`
for the products `s (i 0) ⊗ ⋯ ⊗ s (i (m - 1))`, sections of the tensor power `Mᵐ`
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.tensorPowProdSection`). This extends
`HasThetaCoordinates.tensorPow`, the case of a constant family `i`, as
`AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.tensorPowProdSection` extends
`IsHomogeneousCoordinates.tensorPow`.

## Main results

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.tensorPowProdSection`: theta coordinates of
  products of sections.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

variable {X : Scheme.{0}} {ι : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : Submodule ℤ V} {M : X.Modules} {s : ι → Γ(M, ⊤)} {φ : V → (Spec (.of ℂ) ⟶ X)}
  {D : AppellHumbertData L} {θ : V → ι → ℂ}

/-- **Theta coordinates of products of sections.** If `θ` is a system of theta coordinates of type
`D` for sections `s i` of `M`, then for each `i : Fin m → ι` the products `∏ k, θ_(i k)` are theta
coordinates of type `m • D` for the products `s (i 0) ⊗ ⋯ ⊗ s (i (m - 1))`, which are sections of
the tensor power `TauCeti.tensorPow M m`. -/
theorem tensorPowProdSection (h : HasThetaCoordinates M s φ D θ) (m : ℕ) :
    HasThetaCoordinates (TauCeti.tensorPow M m)
      (fun i : Fin m → ι ↦ Scheme.Modules.tensorPowProdSection (s ∘ i)) φ (m • D)
      fun z i ↦ ∏ k, θ z (i k) := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ ?_, fun z ↦ ?_⟩
    · simpa only [Finset.univ_eq_empty, Finset.prod_empty, zero_nsmul] using
        (0 : AppellHumbertData L).mem_thetaSpace_iff.2
          ⟨differentiable_const (1 : ℂ), fun l z ↦ by
            rw [AppellHumbertData.factor_zero, one_mul]⟩
    · simpa only [Scheme.Modules.tensorPowProdSection_zero, Finset.univ_eq_empty,
      Finset.prod_empty, map_one] using
        Scheme.Hom.isHomogeneousCoordinates_appTop (φ z) fun _ : Fin 0 → ι ↦ (1 : Γ(X, ⊤))
  | succ m ih =>
    rw [succ_nsmul']
    simpa only [Scheme.Modules.tensorPowProdSection_succ, Fin.prod_univ_succ, Fin.tail_def,
      Function.comp_def] using
      (h.tensorObj ih).comp_sections fun i : Fin (m + 1) → ι ↦ (i 0, Fin.tail i)

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
