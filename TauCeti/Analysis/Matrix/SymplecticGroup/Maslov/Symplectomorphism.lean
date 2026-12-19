/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SymplecticGroup.Maslov.Pair
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic

/-!
# The pair index under linear symplectomorphisms of `ℂⁿ`

The Maslov index of a pair of paths of Lagrangians of `ℂⁿ` (`Matrix.UnitaryGroup.pairMaslovIndex`)
is computed from paths of unitary frames, and it is invariant under moving both paths by a path of
symplectic matrices acting in real coordinates
(`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin`). This file extends that
naturality to every real-linear symplectomorphism `g : ℂⁿ ≃ ℂᵐ` for the forms `Im ⟪·, ·⟫`, between
coordinate spaces indexed by possibly different types
(`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_isSymplectomorphism`). This is what makes the index of a
pair of paths of Lagrangians of an abstract symplectic vector space well defined: two
symplectomorphisms of it onto coordinate spaces differ by such a `g`.

It rests on two facts: a real-linear symplectomorphism of `ℂⁿ` is a symplectic matrix acting in
real coordinates (`Matrix.UnitaryGroup.exists_realCoordLin_eq_of_isSymplectomorphism`), and
reindexing the coordinates along an equivalence `m ≃ n`, which identifies `ℂᵐ` with `ℂⁿ`, does
not change the pair index (`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_coe_eq_submatrix`).

## Main declarations

* `Matrix.UnitaryGroup.pairMaslovIndex_eq_of_isSymplectomorphism`: naturality of the pair index
  under linear symplectomorphisms.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Theorem 3.2 (the naturality axiom for pairs of Lagrangian paths).
-/

public section

open Module TauCeti TauCeti.SymplecticForm
open scoped unitInterval Matrix

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

namespace UnitaryGroup

/-! ### Naturality under symplectomorphisms -/

/-- **Naturality of the pair index under linear symplectomorphisms.** Let `g : ℂⁿ ≃ ℂᵐ` be a
real-linear symplectomorphism for the forms `Im ⟪·, ·⟫`, and let `γ'` and `δ'` be paths of unitary
frames of the images under `g` of the paths of Lagrangians framed by `γ` and `δ`. Then the pairs
`(γ', δ')` and `(γ, δ)` have the same pair index: `μ(g Λ, g Λ') = μ(Λ, Λ')`. -/
theorem pairMaslovIndex_eq_of_isSymplectomorphism
    (g : EuclideanSpace ℂ n ≃ₗ[ℝ] EuclideanSpace ℂ m)
    (hg : IsSymplectomorphism (imInnerSymplecticForm _) (imInnerSymplecticForm _) g)
    {U V U' V' : unitaryGroup n ℂ} {X Y X' Y' : unitaryGroup m ℂ} (γ : Path U V)
    (δ : Path U' V') (γ' : Path X Y) (δ' : Path X' Y')
    (hγ : ∀ t, (γ' t : Matrix m m ℂ).realImage =
      (γ t : Matrix n n ℂ).realImage.map (g : EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ m))
    (hδ : ∀ t, (δ' t : Matrix m m ℂ).realImage =
      (δ t : Matrix n n ℂ).realImage.map (g : EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ m)) :
    pairMaslovIndex γ' δ' = pairMaslovIndex γ δ := by
  -- Reindex the frames `γ'` and `δ'` to `n` along an equivalence `k : n ≃ m`.
  have hcard : Fintype.card n = Fintype.card m := by
    have h := g.finrank_eq
    rw [finrank_real_of_complex, finrank_real_of_complex, finrank_euclideanSpace,
      finrank_euclideanSpace] at h
    omega
  let k : n ≃ m := Fintype.equivOfCardEq hcard
  let r : unitaryGroup m ℂ → unitaryGroup n ℂ :=
    fun W ↦ ⟨(W : Matrix m m ℂ).submatrix k k, submatrix_equiv_mem_unitary.2 W.property⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_id.matrix_submatrix k k).comp continuous_subtypeVal
  let γ'' := γ'.map hr
  let δ'' := δ'.map hr
  rw [← pairMaslovIndex_eq_of_coe_eq_submatrix γ' δ' γ'' δ'' k (fun _ ↦ rfl) fun _ ↦ rfl]
  -- The reindexed frames frame the images under the symplectomorphism `R ∘ g` of `ℂⁿ`, where `R`
  -- permutes the coordinates; it acts by a symplectic matrix `P`, and `P` moves `γ` and `δ`.
  let R : EuclideanSpace ℂ m ≃ₗ[ℝ] EuclideanSpace ℂ n :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ k.symm).toLinearEquiv.restrictScalars ℝ
  have hR : IsSymplectomorphism (imInnerSymplecticForm _) (imInnerSymplecticForm _) R :=
    isSymplectomorphism_iff.2 fun v w ↦ by simp [R, LinearIsometryEquiv.inner_map_map]
  obtain ⟨P, hP⟩ := exists_realCoordLin_eq_of_isSymplectomorphism (hg.trans hR)
  have himage (W : unitaryGroup m ℂ) {W' : unitaryGroup n ℂ}
      (hW : (W : Matrix m m ℂ).realImage =
        (W' : Matrix n n ℂ).realImage.map (g : EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ m)) :
      (r W : Matrix n n ℂ).realImage = (W' : Matrix n n ℂ).realImage.map
        (realCoordLin ((P : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) := by
    simp only [r]
    rw [hP, realImage_submatrix, hW, ← Submodule.map_comp, LinearEquiv.coe_trans]
    refine congrArg (fun f ↦ Submodule.map f _) (LinearMap.ext fun v ↦ ?_)
    simp [R]
  exact pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin (Path.refl P) γ δ γ'' δ''
    (fun t ↦ himage _ (hγ t)) fun t ↦ himage _ (hδ t)

end UnitaryGroup

end Matrix
