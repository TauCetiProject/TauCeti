/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.TightFrame
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.CMField
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.Data.Matrix.DotProduct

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

* `∑ T, ⟨η T, ξ⟩_G • η T = H² • ξ` for every `ξ`, where `H = ∏ τ, hookNumber (μ τ)` (the hook
  numbers taken in ranks `N` and `n τ`);
* `A (star (η T))` is an integer vector (so `γ` carries the conjugate of `η T` to integer
  coordinates); and
* `⟨σ ∘ η T, σ ∘ η T⟩_G` has real part at most `H²` for every ring endomorphism `σ` of `ℂ`.

The moved frame is obtained from the general tight-frame transport
`TauCeti.DualWeylModule.sum_star_dotProduct_mulVec_smul_mulVec_of_pairing`, using the CM-field
pairing invariance already on `main`
(`star_dotProduct_prodGramMatrix_mulVec_comp_schurRep_of_isCMField`).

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

/-- **Transport of a Gram tight frame by a matrix.** Let `k` be a `c`-tight frame for the Hermitian
form of `G`, and let `C`, `D` be matrices with `C * D = 1` whose Gram pairing satisfies
`⟨C (k T), ξ⟩_G = ⟨k T, D ξ⟩_G`. Then `fun T ↦ C *ᵥ k T` is again a `c`-tight frame for `G`. -/
private theorem sum_star_dotProduct_mulVec_smul_mulVec_of_pairing {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] {G C D : Matrix ι ι ℂ} {k : κ → ι → ℂ} {c : ℂ} (hCD : C * D = 1)
    (hpair : ∀ (T : κ) (ξ : ι → ℂ),
      star (C *ᵥ k T) ⬝ᵥ (G *ᵥ ξ) = star (k T) ⬝ᵥ (G *ᵥ (D *ᵥ ξ)))
    (hframe : ∀ ξ : ι → ℂ, ∑ T, (star (k T) ⬝ᵥ (G *ᵥ ξ)) • k T = c • ξ) (ξ : ι → ℂ) :
    ∑ T, (star (C *ᵥ k T) ⬝ᵥ (G *ᵥ ξ)) • (C *ᵥ k T) = c • ξ := by
  calc
    ∑ T, (star (C *ᵥ k T) ⬝ᵥ (G *ᵥ ξ)) • (C *ᵥ k T)
      = C *ᵥ ∑ T, (star (k T) ⬝ᵥ (G *ᵥ (D *ᵥ ξ))) • k T := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [hpair T, Matrix.mulVec_smul]
    _ = C *ᵥ (c • (D *ᵥ ξ)) := by rw [hframe]
    _ = c • ((C * D) *ᵥ ξ) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = c • ξ := by rw [hCD, Matrix.one_mulVec]

variable {E : Type*} [Field E] [CharZero E] [IsCMField E] [Algebra.IsIntegral ℚ E]
variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- **Moving the integral tight frame by a CM-field unitary.** Let `E` be a CM field, `μ : Φ →
YoungDiagram` with every `μ τ` fitting in `N` rows and in `n τ` columns, `G = prodGramMatrix ℂ N μ`,
and `H = ∏ τ, hookNumber (μ τ)` (the hook numbers in ranks `N` and `n τ`). For a rational unitary
matrix `γ` over `E` (`γᴴ γ = 1`), embeddings `ι : Φ → (E →+* ℂ)` and twists `e`, with
`A = kroneckerPi (fun τ ↦ schurRep (μ τ) (e τ) (γ.map (ι τ)))` the action of `γ`, there are complex
coordinate vectors `η T` such that

* `∑ T, (star (η T) ⬝ᵥ G *ᵥ ξ) • η T = H² • ξ` for every `ξ`;
* `A *ᵥ star (η T)` is an integer vector; and
* `(star (σ ∘ η T) ⬝ᵥ G *ᵥ (σ ∘ η T)).re ≤ H²` for every ring endomorphism `σ` of `ℂ`. -/
theorem exists_schurRep_tightFrame_prodGramMatrix_of_isCMField {N : ℕ} {n : Φ → ℕ}
    {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT N (μ τ))] (e : Φ → ℤ)
    (ι : Φ → (E →+* ℂ)) {γ : GL (Fin N) E} (hγ : γ.valᴴ * γ.val = 1)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N) (hn : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    ∃ η : (∀ τ, ColumnStrictFilling N (μ τ)) → (∀ τ, BoundedSSYT N (μ τ)) → ℂ,
      (∀ ξ : (∀ τ, BoundedSSYT N (μ τ)) → ℂ,
        ∑ T, (star (η T) ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ N) μ *ᵥ ξ) • η T =
          ((∏ τ, hookNumber ℤ (μ τ) (hμ τ) (hn τ) : ℤ) : ℂ) ^ 2 • ξ) ∧
      (∀ T, ∃ z : (∀ τ, BoundedSSYT N (μ τ)) → ℤ,
        kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (ι τ) γ) :
            Matrix _ _ ℂ)) *ᵥ star (η T) = fun w ↦ (z w : ℂ)) ∧
      ∀ (T : ∀ τ, ColumnStrictFilling N (μ τ)) (σ : ℂ →+* ℂ),
        (star (σ ∘ η T) ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ N) μ *ᵥ (σ ∘ η T)).re ≤
          ((∏ τ, hookNumber ℤ (μ τ) (hμ τ) (hn τ) : ℤ) : ℝ) ^ 2 := by
  classical
  set G : Matrix (∀ τ, BoundedSSYT N (μ τ)) (∀ τ, BoundedSSYT N (μ τ)) ℂ :=
    prodGramMatrix ℂ (fun _ ↦ N) μ with hGdef
  obtain ⟨k, hframe, hknorm⟩ :=
    exists_tightFrame_prodGramMatrix (N := fun _ ↦ N) (n := n) (μ := μ) hμ hn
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
  have hAinvA : Ainv * A = 1 := mul_eq_one_comm.mp hAAinv
  -- `C = Ainv.map conj` and `A.map conj` cancel.
  have hCD : C * A.map (starRingEnd ℂ) = 1 := by
    rw [hCdef, ← Matrix.map_mul, hAinvA, Matrix.map_one _ (map_zero _) (map_one _)]
  -- The integer frame vectors are real.
  have hkreal (T : ∀ τ, ColumnStrictFilling N (μ τ)) :
      star ((Int.cast : ℤ → ℂ) ∘ k T) = (Int.cast : ℤ → ℂ) ∘ k T := by funext w; simp
  -- The conjugate of the inverse-moved frame vector is `C` applied to it.
  have hηC (T : ∀ τ, ColumnStrictFilling N (μ τ)) :
      star (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)) = C *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T) := by
    rw [Matrix.star_mulVec, hkreal, hCdef]
    have hAinvH : Ainvᴴ = (Ainv.map (starRingEnd ℂ))ᵀ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hAinvH, Matrix.vecMul_transpose]
  -- The Gram pairing identity, from CM-field invariance of the `schurRep` action.
  have hpair (T : ∀ τ, ColumnStrictFilling N (μ τ))
      (ξ : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
      star (C *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)) ⬝ᵥ (G *ᵥ ξ) =
        star ((Int.cast : ℤ → ℂ) ∘ k T) ⬝ᵥ (G *ᵥ (A.map (starRingEnd ℂ) *ᵥ ξ)) := by
    rw [← hηC]
    have hv : (starRingEnd ℂ) ∘ ((Int.cast : ℤ → ℂ) ∘ k T) = (Int.cast : ℤ → ℂ) ∘ k T := by
      funext w; simp
    have hstarξ : (starRingEnd ℂ) ∘ star ξ = ξ := by funext i; simp
    have hmapvec : (starRingEnd ℂ) ∘ (A *ᵥ star ξ) =
        A.map (starRingEnd ℂ) *ᵥ ((starRingEnd ℂ) ∘ star ξ) :=
      funext (RingHom.map_mulVec (starRingEnd ℂ) A (star ξ))
    have hcomp : (starRingEnd ℂ) ∘ (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)) =
        star (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)) := by
      funext i; simp [Pi.star_apply]
    have key := star_dotProduct_prodGramMatrix_mulVec_comp_schurRep_of_isCMField (E := E)
      (N := N) (μ := μ) e ι hγ (starRingEnd ℂ) (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)) (star ξ)
    rw [← hAdef, ← hGdef, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec, hv, hmapvec, hstarξ,
      hcomp] at key
    exact key.symm
  refine ⟨fun T ↦ star (Ainv *ᵥ ((Int.cast : ℤ → ℂ) ∘ k T)), fun ξ ↦ ?_,
    fun T ↦ ⟨k T, ?_⟩, fun T σ ↦ ?_⟩
  · -- (a) tight-frame identity, by transport of the integral frame.
    simp_rw [hηC]
    exact sum_star_dotProduct_mulVec_smul_mulVec_of_pairing hCD hpair hframe ξ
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
      rw [hkreal, hGdef, ← prodGramMatrix_map (Int.castRingHom ℂ), Int.coe_castRingHom]
      exact Matrix.intCast_dotProduct_mulVec (prodGramMatrix ℤ (fun _ ↦ N) μ) (k T) (k T)
    rw [hcast, Complex.intCast_re]
    exact_mod_cast hknorm T

end TauCeti.DualWeylModule
