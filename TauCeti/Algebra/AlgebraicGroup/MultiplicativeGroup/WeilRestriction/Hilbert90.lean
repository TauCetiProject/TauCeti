/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Basic
import TauCeti.Algebra.TensorProduct.Hilbert90

/-!
# Hilbert 90 for the Weil restriction of the multiplicative group

Let `B` be a finite projective commutative algebra over a commutative ring `K`. The affine group
`Z = Res_{B/K} 𝔾ₘ` has `Z(T) = (B ⊗[K] T)ˣ`. For a field `K` and a finite product `B = ∏ᵢ Kᵢ` of
finite separable field extensions this is the quasi-trivial torus `∏ᵢ Res_{Kᵢ/K} 𝔾ₘ`, also called
an induced torus.

This file proves that `H¹(Gal(L/F), Z(L)) = 0` for every field `F` that is a `K`-algebra and
every finite Galois extension `L/F`. The Galois group acts on points by composition.
The field `L` need not split `Z`, and `F` need not be algebraic over `K`: the group `Z(L)` is the
unit group of
`L ⊗[F] (F ⊗[K] B)`, and `F ⊗[K] B` is a finite `F`-algebra, so it has finitely many maximal
ideals.

## Main results

* `TauCeti.Algebra.WeilRestriction.exists_eq_inv_mul_mapValue_multiplicativeGroup`: each cocycle of
  `Gal(L/F)` with values in the `L`-points of `Res_{B/K} 𝔾ₘ` is a coboundary.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1.
* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open WithConv groupCohomology
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable {K B F L : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [Field F] [Algebra K F] [Field L] [Algebra K L] [Algebra F L]
  [IsScalarTower K F L]

attribute [local instance low] Units.mulDistribMulActionRight

/-- **Hilbert 90 for the Weil restriction of `𝔾ₘ`.** Let `B` be a finite projective commutative
algebra over a commutative ring `K`, `F` a field that is a `K`-algebra, and `L/F` a finite Galois
extension.
Every `1`-cocycle of `Gal(L/F)`
with values in the `L`-points of `Res_{B/K} 𝔾ₘ`, on which the Galois group acts by composition, is
a coboundary. -/
theorem exists_eq_inv_mul_mapValue_multiplicativeGroup [FiniteDimensional F L] [IsGalois F L]
    (c : Gal(L/F) → WithConv (WeilRestriction K B B[T;T⁻¹] →ₐ[K] L))
    (hc : ∀ γ δ, c (γ * δ) =
      c γ * AlgHom.mapValue (γ.restrictScalars K : L →ₐ[K] L) (c δ)) :
    ∃ b : WithConv (WeilRestriction K B B[T;T⁻¹] →ₐ[K] L), ∀ γ : Gal(L/F),
      c γ = b⁻¹ * AlgHom.mapValue (γ.restrictScalars K : L →ₐ[K] L) b := by
  -- Read the points as units of the scalar extension of `F ⊗[K] B` from `F` to `L`.
  let ψ : B ⊗[K] L ≃+* L ⊗[F] (F ⊗[K] B) :=
    (Algebra.TensorProduct.comm K B L).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange K F F L B).symm.toRingEquiv
  have hψ_tmul (b : B) (l : L) : ψ (b ⊗ₜ l) = l ⊗ₜ (1 ⊗ₜ b) := by
    simp [ψ]
  have hψ (γ : Gal(L/F)) (x : B ⊗[K] L) :
      ψ (Algebra.TensorProduct.lTensor (S := B) B (γ.restrictScalars K : L →ₐ[K] L) x) =
        γ • ψ x := by
    induction x using TensorProduct.inductionOn with
    | tmul b l => simp [hψ_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, ScalarAut.smul_add_tensor]
  let e : WithConv (WeilRestriction K B B[T;T⁻¹] →ₐ[K] L) ≃* (L ⊗[F] (F ⊗[K] B))ˣ :=
    (multiplicativeGroupPoints K B L).trans (Units.mapEquiv ψ.toMulEquiv)
  have he_val (p : WithConv (WeilRestriction K B B[T;T⁻¹] →ₐ[K] L)) :
      (e p : L ⊗[F] (F ⊗[K] B)) = ψ (multiplicativeGroupPoints K B L p : (B ⊗[K] L)ˣ) := by
    simp [e]
  have he (γ : Gal(L/F)) (p : WithConv (WeilRestriction K B B[T;T⁻¹] →ₐ[K] L)) :
      e (AlgHom.mapValue (γ.restrictScalars K : L →ₐ[K] L) p) = γ • e p := by
    refine Units.ext ?_
    rw [Units.coe_smul, he_val, he_val, AlgHom.mapValue_apply, multiplicativeGroupPoints_naturality,
      Units.coe_map]
    exact hψ γ _
  have : IsArtinianRing (F ⊗[K] B) := IsArtinianRing.of_finite F (F ⊗[K] B)
  obtain ⟨u, hu⟩ := ScalarAut.isMulCoboundary₁_of_isMulCocycle₁ (f := fun γ ↦ e (c γ))
    fun γ δ ↦ by
      simp only [hc, map_mul, he]
      exact mul_comm _ _
  refine ⟨e.symm u, fun γ ↦ eq_inv_mul_of_mul_eq (e.injective ?_)⟩
  have hγ : γ • u / u = e (c γ) := hu γ
  rw [map_mul, he, e.apply_symm_apply, ← hγ]
  exact mul_div_cancel u (γ • u)

/-- The theorem applies to the group `∏ᵢ Res_{Eᵢ/k} 𝔾ₘ` of a finite family of finite extensions
`Eᵢ/k` of a field, without a map from `Eᵢ` to `L`. This group
is a torus when each `Eᵢ/k` is separable. -/
example {k : Type*} [Field k] [Algebra k F] [Algebra k L] [IsScalarTower k F L]
    {ι : Type*} [Finite ι] (E : ι → Type*) [∀ i, Field (E i)] [∀ i, Algebra k (E i)]
    [∀ i, FiniteDimensional k (E i)] [FiniteDimensional F L] [IsGalois F L]
    (c : Gal(L/F) → WithConv (WeilRestriction k (∀ i, E i) (∀ i, E i)[T;T⁻¹] →ₐ[k] L))
    (hc : ∀ γ δ, c (γ * δ) =
      c γ * AlgHom.mapValue (γ.restrictScalars k : L →ₐ[k] L) (c δ)) :
    ∃ b : WithConv (WeilRestriction k (∀ i, E i) (∀ i, E i)[T;T⁻¹] →ₐ[k] L), ∀ γ : Gal(L/F),
      c γ = b⁻¹ * AlgHom.mapValue (γ.restrictScalars k : L →ₐ[k] L) b :=
  exists_eq_inv_mul_mapValue_multiplicativeGroup c hc

end TauCeti.Algebra.WeilRestriction
