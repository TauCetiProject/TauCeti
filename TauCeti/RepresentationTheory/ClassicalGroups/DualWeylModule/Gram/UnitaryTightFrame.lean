/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.TightFrame
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.CMField
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Moving the integral tight frame by a CM-field unitary

Let `E` be a CM field, `μ : Φ → YoungDiagram` a family of diagrams all fitting in `N` rows, and
`G = prodGramMatrix` the multi-place Weyl Gram matrix with Hermitian form `⟨a, b⟩_G = a* G b`. Fix
a rational unitary matrix `γ` over `E` (`γᴴ γ = 1`), a family of complex embeddings
`ι : Φ → (E →+* ℂ)`, and integer twists `e`, so that `γ` acts on coordinate vectors through
`A = kroneckerPi (fun τ ↦ schurRep (μ τ) (e τ) (γ.map (ι τ)))`, a `G`-unitary matrix.

Starting from the integral tight frame `TauCeti.DualWeylModule.exists_tightFrame_prodGramMatrix`
and moving it by the conjugate of the inverse action, there are complex vectors `η T`, one for
each tensor index `T`, with

* `∑ T, ⟨η T, ξ⟩_G • η T = H² • ξ` for every `ξ`, where `H = ∏ τ, hookNumber (μ τ)`;
* `A (star (η T))` is an integer vector (so `γ` carries the conjugate of `η T` to integer
  coordinates); and
* `⟨σ ∘ η T, σ ∘ η T⟩_G` has real part at most `H²` for every ring endomorphism `σ` of `ℂ`.

This is the data-free form of the frame of integral form tuples used to realise the comparison
operator of a single theta lift as a tight-frame sum of rank-one operators.

## Main result

* `TauCeti.DualWeylModule.exists_schurRep_tightFrame_prodGramMatrix_of_isCMField`.

## Provenance

Adapted from `New.Data.exists_frame_weightRep_eq_intCast` in `src/New/OneLift/LiftVolumeHeight.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
there stated for the weight representation of the rational unitary group attached to a datum;
formulated here directly for the `schurRep` action in the semistandard-tableau basis.
-/

public section

open Matrix NumberField

namespace TauCeti.DualWeylModule

variable {E : Type*} [Field E] [CharZero E] [IsCMField E] [Algebra.IsIntegral ℚ E]
variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- **Moving the integral tight frame by a CM-field unitary.** Let `E` be a CM field, `μ : Φ →
YoungDiagram` with every `μ τ` fitting in `N` rows, `G = prodGramMatrix ℂ N μ`, and
`H = ∏ τ, hookNumber (μ τ)`. For a rational unitary matrix `γ` over `E` (`γᴴ γ = 1`), embeddings
`ι : Φ → (E →+* ℂ)` and twists `e`, with `A = kroneckerPi (fun τ ↦ schurRep (μ τ) (e τ)
(γ.map (ι τ)))` the action of `γ`, there are complex coordinate vectors `η T` such that

* `∑ T, (star (η T) ⬝ᵥ G *ᵥ ξ) • η T = H² • ξ` for every `ξ`;
* `A *ᵥ star (η T)` is an integer vector; and
* `(star (σ ∘ η T) ⬝ᵥ G *ᵥ (σ ∘ η T)).re ≤ H²` for every ring endomorphism `σ` of `ℂ`. -/
theorem exists_schurRep_tightFrame_prodGramMatrix_of_isCMField {N : ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT N (μ τ))] (e : Φ → ℤ) (ι : Φ → (E →+* ℂ)) {γ : GL (Fin N) E}
    (hγ : γ.valᴴ * γ.val = 1) (hμ : ∀ τ, (μ τ).colLen 0 ≤ N) :
    ∃ η : (∀ τ, ColumnStrictFilling N (μ τ)) → (∀ τ, BoundedSSYT N (μ τ)) → ℂ,
      (∀ ξ : (∀ τ, BoundedSSYT N (μ τ)) → ℂ,
        ∑ T, (star (η T) ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ N) μ *ᵥ ξ) • η T =
          ((∏ τ, hookNumber ℤ (μ τ) (hμ τ) (hμ τ) : ℤ) : ℂ) ^ 2 • ξ) ∧
      (∀ T, ∃ z : (∀ τ, BoundedSSYT N (μ τ)) → ℤ,
        kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (ι τ) γ) :
            Matrix _ _ ℂ)) *ᵥ star (η T) = fun w ↦ (z w : ℂ)) ∧
      ∀ (T : ∀ τ, ColumnStrictFilling N (μ τ)) (σ : ℂ →+* ℂ),
        (star (σ ∘ η T) ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ N) μ *ᵥ (σ ∘ η T)).re ≤
          ((∏ τ, hookNumber ℤ (μ τ) (hμ τ) (hμ τ) : ℤ) : ℝ) ^ 2 := by
  classical
  set G : Matrix (∀ τ, BoundedSSYT N (μ τ)) (∀ τ, BoundedSSYT N (μ τ)) ℂ :=
    prodGramMatrix ℂ (fun _ ↦ N) μ with hGdef
  have hGsymm : Gᵀ = G := by rw [hGdef]; exact transpose_prodGramMatrix μ
  obtain ⟨k, hframe, hknorm⟩ :=
    exists_tightFrame_prodGramMatrix (N := fun _ ↦ N) (n := fun _ ↦ N) (μ := μ) hμ hμ
  set A : Matrix (∀ τ, BoundedSSYT N (μ τ)) (∀ τ, BoundedSSYT N (μ τ)) ℂ :=
    kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (ι τ) γ) :
      Matrix _ _ ℂ)) with hAdef
  set Ainv : Matrix (∀ τ, BoundedSSYT N (μ τ)) (∀ τ, BoundedSSYT N (μ τ)) ℂ :=
    kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (ι τ) γ⁻¹) :
      Matrix _ _ ℂ)) with hAinvdef
  set C : Matrix (∀ τ, BoundedSSYT N (μ τ)) (∀ τ, BoundedSSYT N (μ τ)) ℂ :=
    Ainv.map (starRingEnd ℂ) with hCdef
  -- The unitarity of `γ⁻¹`, needed to act by the inverse.
  have hγinv : (↑γ⁻¹ : Matrix (Fin N) (Fin N) E)ᴴ * (↑γ⁻¹ : Matrix (Fin N) (Fin N) E) = 1 := by
    have hinv : (↑γ : Matrix (Fin N) (Fin N) E)⁻¹ = (↑γ : Matrix (Fin N) (Fin N) E)ᴴ :=
      inv_eq_left_inv hγ
    rw [GeneralLinearGroup.coe_inv, hinv, conjTranspose_conjTranspose, mul_eq_one_comm.mpr hγ]
  -- `A` and `Ainv` are inverse matrices, since `prodSchurRep` is a monoid homomorphism.
  have hAinv_eq_inv : (fun τ : Φ ↦ GeneralLinearGroup.map (ι τ) γ⁻¹) =
      (fun τ : Φ ↦ GeneralLinearGroup.map (ι τ) γ)⁻¹ := by
    funext τ; rw [Pi.inv_apply]; exact map_inv _ _
  have hApS : A = ((prodSchurRep μ e (fun τ ↦ GeneralLinearGroup.map (ι τ) γ) :
      GL (∀ τ, BoundedSSYT N (μ τ)) ℂ) : Matrix _ _ ℂ) :=
    (coe_prodSchurRep_eq_kroneckerPi μ e _).symm
  have hAinvPS : Ainv = ((prodSchurRep μ e
      (fun τ ↦ GeneralLinearGroup.map (ι τ) γ)⁻¹ : GL (∀ τ, BoundedSSYT N (μ τ)) ℂ) :
        Matrix _ _ ℂ) := by
    rw [hAinvdef, ← hAinv_eq_inv]
    exact (coe_prodSchurRep_eq_kroneckerPi μ e _).symm
  have hAAinv : A * Ainv = 1 := by
    rw [hApS, hAinvPS, map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hAinvA : Ainv * A = 1 := by
    rw [hApS, hAinvPS, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  -- `A` is unitary for the Gram form: `Aᴴ * G * A = G`.
  have hAGA : Aᴴ * G * A = G := by
    have hper (τ : Φ) : (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (ι τ) γ) :
          Matrix _ _ ℂ)ᴴ * gramMatrix ℂ N (μ τ) *
          (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (ι τ) γ) : Matrix _ _ ℂ) =
        gramMatrix ℂ N (μ τ) := by
      have hu : γ.val.map (ι τ) ∈ unitaryGroup (Fin N) ℂ :=
        IsCMField.map_mem_unitaryGroup hγ (ι τ)
      have htoUnits : Unitary.toUnits (⟨γ.val.map (ι τ), hu⟩ : unitaryGroup (Fin N) ℂ) =
          GeneralLinearGroup.map (ι τ) γ := by
        ext i j
        simp only [Unitary.val_toUnits_apply, GeneralLinearGroup.map_apply, Matrix.map_apply]
      have := conjTranspose_schurRep_toUnits_mul_gramMatrix_mul (R := ℂ) (μ := μ τ) (N := N)
        (e τ) (⟨γ.val.map (ι τ), hu⟩ : unitaryGroup (Fin N) ℂ)
      rwa [htoUnits] at this
    rw [hAdef, hGdef, prodGramMatrix_def, conjTranspose_kroneckerPi_mul_mul]
    refine congrArg kroneckerPi (funext fun τ ↦ ?_)
    simpa using hper τ
  have hGAinv : G * Ainv = Aᴴ * G := by
    have h1 : Aᴴ * G * A * Ainv = G * Ainv := by rw [hAGA]
    rw [Matrix.mul_assoc, hAAinv, Matrix.mul_one] at h1
    exact h1.symm
  have hconjT : (Aᴴ)ᵀ = A.map (starRingEnd ℂ) := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hAinvT : Ainvᵀ * G = G * A.map (starRingEnd ℂ) := by
    have h2 := congrArg Matrix.transpose hGAinv
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hGsymm, hconjT] at h2
  have hCAmap : C * A.map (starRingEnd ℂ) = 1 := by
    rw [hCdef, ← Matrix.map_mul, hAinvA, Matrix.map_one _ (map_zero _) (map_one _)]
  have hkreal (T : ∀ τ, ColumnStrictFilling N (μ τ)) :
      star ((Int.cast : ℤ → ℂ) ∘ k T) = (Int.cast : ℤ → ℂ) ∘ k T := by funext w; simp
  have hηC (T : ∀ τ, ColumnStrictFilling N (μ τ)) :
      star (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)) = C *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T) := by
    rw [Matrix.star_mulVec, hkreal, hCdef]
    have hAinvH : Ainvᴴ = (Ainv.map (starRingEnd ℂ))ᵀ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hAinvH, Matrix.vecMul_transpose]
  refine ⟨fun T ↦ star (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)), fun ξ ↦ ?_,
    fun T ↦ ⟨k T, ?_⟩, fun T σ ↦ ?_⟩
  · -- (a) tight-frame identity.
    have hcoeff (T : ∀ τ, ColumnStrictFilling N (μ τ)) :
        star (star (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T))) ⬝ᵥ (G *ᵥ ξ) =
          star ((Int.cast : ℤ → ℂ) ∘ k T) ⬝ᵥ (G *ᵥ (A.map (starRingEnd ℂ) *ᵥ ξ)) := by
      rw [star_star, dotProduct_comm (Ainv *ᵥ _) (G *ᵥ ξ), Matrix.dotProduct_mulVec,
        dotProduct_comm _ ((Int.cast : ℤ → ℂ) ∘ k T), ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hAinvT, ← Matrix.mulVec_mulVec, hkreal]
    calc
      ∑ T, (star (star (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T))) ⬝ᵥ (G *ᵥ ξ)) •
          star (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T))
        = ∑ T, (star ((Int.cast : ℤ → ℂ) ∘ k T) ⬝ᵥ (G *ᵥ (A.map (starRingEnd ℂ) *ᵥ ξ))) •
            (C *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_; rw [hcoeff T, hηC T]
      _ = C *ᵥ ∑ T, (star ((Int.cast : ℤ → ℂ) ∘ k T) ⬝ᵥ
            (G *ᵥ (A.map (starRingEnd ℂ) *ᵥ ξ))) • ((Int.cast : ℤ → ℂ) ∘ k T) := by
          rw [Matrix.mulVec_sum]
          exact Finset.sum_congr rfl fun T _ ↦ (Matrix.mulVec_smul _ _ _).symm
      _ = C *ᵥ (((∏ τ, hookNumber ℤ (μ τ) (hμ τ) (hμ τ) : ℤ) : ℂ) ^ 2 •
            (A.map (starRingEnd ℂ) *ᵥ ξ)) := by rw [hframe]
      _ = ((∏ τ, hookNumber ℤ (μ τ) (hμ τ) (hμ τ) : ℤ) : ℂ) ^ 2 •
            (C *ᵥ (A.map (starRingEnd ℂ) *ᵥ ξ)) := Matrix.mulVec_smul _ _ _
      _ = ((∏ τ, hookNumber ℤ (μ τ) (hμ τ) (hμ τ) : ℤ) : ℂ) ^ 2 • ξ := by
          rw [Matrix.mulVec_mulVec, hCAmap, Matrix.one_mulVec]
  · -- (b) integrality of the conjugate moved by `A`.
    rw [star_star, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]; funext w; rfl
  · -- (c) norm bound after any ring endomorphism of `ℂ`.
    set ν : ℂ →+* ℂ := σ.comp (starRingEnd ℂ) with hνdef
    have hσν : σ ∘ star (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)) =
        ν ∘ (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)) := by
      funext i
      simp only [hνdef, Function.comp_apply, Pi.star_apply, RingHom.comp_apply,
        starRingEnd_apply]
    have hνk : ν ∘ ((Int.cast : ℤ → ℂ) ∘ k T) = (Int.cast : ℤ → ℂ) ∘ k T := by
      funext w; simp [hνdef, Function.comp_apply, map_intCast]
    have hinveq : kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ)
        (GeneralLinearGroup.map (ι τ) γ⁻¹) : Matrix _ _ ℂ)) = Ainv := hAinvdef.symm
    have key := star_dotProduct_prodGramMatrix_mulVec_comp_schurRep_of_isCMField (E := E)
      (N := N) (μ := μ) e ι (γ := γ⁻¹) hγinv ν
      ((Int.cast : ℤ → ℂ) ∘ k T) ((Int.cast : ℤ → ℂ) ∘ k T)
    rw [hinveq, ← hGdef, hνk] at key
    rw [hσν, key]
    -- The right side is the squared norm of the integer frame vector.
    have hcast : star ((Int.cast : ℤ → ℂ) ∘ k T) ⬝ᵥ (G *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)) =
        ((k T ⬝ᵥ prodGramMatrix ℤ (fun _ ↦ N) μ *ᵥ k T : ℤ) : ℂ) := by
      rw [hGdef, ← prodGramMatrix_map (Int.castRingHom ℂ)]
      simp [dotProduct, mulVec, Matrix.map_apply, Function.comp_apply]
    rw [hcast, Complex.intCast_re]
    exact_mod_cast hknorm T

end TauCeti.DualWeylModule
