/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Duality
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rotation

/-!
# Rotation of fusion spaces in terms of F-symbols

Let `S` be a split simple family with a fusion basis `φ` in a monoidal `R`-linear category, with
F-symbols `F`, and let `u` be the unit label. If `S a` is a right dual of `S a'` and `S c` one of
`S c'`, then `CategoryTheory.ExactPairing.rotate` maps `S a ⊗ S b ⟶ S c` to `S b ⊗ S c' ⟶ S a'`.
For the standard pairings its matrix in the fusion bases is a scalar multiple of

`∑ k, (F^{a'ab}_b)⁻¹[(c, i, k), (u, i₀, 0)] * (F^{a'cc'}_{a'})⁻¹[(u, k₀, 0), (b, k, m)]`,

with rows `i` and columns `m`.

## Main definitions

* `TauCeti.PreFSymbols.rotation`: the matrix above.

## Main results

* `TauCeti.FusionBasis.rotate_basis`: the rotation of the basis vectors `φ^{ab→c}_i`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.2.3, eq. (197), p. 77, for the maps between fusion spaces that raise or lower one
  index, over `ℂ`. A rotation is a composite of two such maps.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ExactPairing Module

universe w v u u'

namespace TauCeti

variable {R : Type w} [CommSemiring R] {ι : Type u'} [Fintype ι] [DecidableEq ι]
  {N : FusionRules ι}

/-- The matrix, up to a scalar, of the rotation from `S a ⊗ S b ⟶ S c` to `S b ⊗ S c' ⟶ S a'` in
the fusion bases. The indices `i₀` and `k₀` choose the basis vectors `φ^{a'a→u}` and `φ^{cc'→u}`. -/
def PreFSymbols.rotation (P : PreFSymbols R N) (a a' b c c' : ι) (i₀ : Fin (N.N a' a N.unit))
    (k₀ : Fin (N.N c c' N.unit)) : Matrix (Fin (N.N a b c)) (Fin (N.N b c' a')) R :=
  .of fun i m ↦ ∑ k : Fin (N.N a' c b),
    P.Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩ *
      P.Finv a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩ ⟨b, k, m⟩

/-- The entries of `TauCeti.PreFSymbols.rotation`. -/
theorem PreFSymbols.rotation_apply (P : PreFSymbols R N) (a a' b c c' : ι)
    (i₀ : Fin (N.N a' a N.unit)) (k₀ : Fin (N.N c c' N.unit)) (i : Fin (N.N a b c))
    (m : Fin (N.N b c' a')) :
    P.rotation a a' b c c' i₀ k₀ i m = ∑ k : Fin (N.N a' c b),
      P.Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩ *
        P.Finv a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩ ⟨b, k, m⟩ :=
  (rfl)

/-- The matrix of the rotation is a product of two matrices, each with entries from one inverse
F-matrix. -/
theorem PreFSymbols.rotation_eq_mul (P : PreFSymbols R N) (a a' b c c' : ι)
    (i₀ : Fin (N.N a' a N.unit)) (k₀ : Fin (N.N c c' N.unit)) :
    P.rotation a a' b c c' i₀ k₀ =
      Matrix.of (fun i k ↦ P.Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩) *
        Matrix.of fun k m ↦ P.Finv a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩ ⟨b, k, m⟩ :=
  Matrix.ext fun i m ↦ by simp only [rotation_apply, Matrix.mul_apply, Matrix.of_apply]

namespace FusionBasis

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
variable {S : ι → C} (φ : FusionBasis R S N)
variable [HasFiniteBiproducts C] (hS : IsSplitSimpleFamily R S)
variable [MonoidalPreadditive C] [MonoidalLinear R C]

/-- **The rotation of the fusion basis.** Suppose the coevaluation of the pairing of `S a'` with
`S a` is `r` times the dual of `φ^{a'a→u}_{i₀}`, and the evaluation of the pairing of `S c'` with
`S c` is `φ^{cc'→u}_{k₀}`. Then the matrix of the rotation in the fusion bases is `r` times
`TauCeti.PreFSymbols.rotation`. -/
theorem rotate_basis {a a' b c c' : ι} (i₀ : Fin (N.N a' a N.unit)) (k₀ : Fin (N.N c c' N.unit))
    (pa : ExactPairing (S a') (S a)) (pc : ExactPairing (S c') (S c)) {r : R}
    (ha : η_ (S a') (S a) = r • φ.coevaluation hS a' a i₀)
    (hc : ε_ (S c') (S c) = φ.evaluation c' c k₀) (i : Fin (N.N a b c)) :
    rotate pa pc (φ.basis a b c i) =
      r • ∑ m, (φ.fSymbols hS).rotation a a' b c c' i₀ k₀ i m • φ.basis b c' a' m := by
  obtain ⟨ζ, hζ'⟩ : ∃ ζ : S b ⟶ S a' ⊗ S c, ζ = (λ_ (S b)).inv ≫
      φ.coevaluation hS a' a i₀ ▷ S b ≫ (α_ (S a') (S a) (S b)).hom ≫ S a' ◁ φ.basis a b c i :=
    ⟨_, rfl⟩
  have hζ (k : Fin (N.N a' c b)) : ζ ≫ φ.basis a' c b k =
      (φ.fSymbols hS).Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩ • 𝟙 (S b) := by
    rw [← φ.coevaluation_whiskerRight_comp_right hS, right_mk]
    simp only [hζ', Category.assoc]
  have h : rotate pa pc (φ.basis a b c i) =
      r • (ζ ▷ S c' ≫ (α_ (S a') (S c) (S c')).hom ≫
        φ.right a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩) := by
    rw [rotate_eq, ha, hc, evaluation_def, right_mk, basis_unitRight,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    congr 1
    rw [hζ']
    monoidal
  rw [h, φ.associator_comp_right_eq_fSymbols hS, Preadditive.comp_sum]
  congr 1
  have hx (x : N.Left a' c c' a') : ζ ▷ S c' ≫ φ.left a' c c' a' x =
      (ζ ≫ φ.basis a' c x.1 x.2.1) ▷ S c' ≫ φ.basis x.1 c' a' x.2.2 := by
    obtain ⟨e, k, m⟩ := x
    rw [left_mk, comp_whiskerRight, Category.assoc]
  simp only [Linear.comp_smul, hx]
  rw [Fintype.sum_sigma, Finset.sum_eq_single b, Fintype.sum_prod_type, Finset.sum_comm]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [hζ, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Category.id_comp, PreFSymbols.rotation_apply, Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
  · intro e _ he
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [hS.homOrthogonal.eq_zero he.symm (ζ ≫ _), MonoidalPreadditive.zero_whiskerRight, zero_comp,
      smul_zero]
  · simp

end FusionBasis

end TauCeti
