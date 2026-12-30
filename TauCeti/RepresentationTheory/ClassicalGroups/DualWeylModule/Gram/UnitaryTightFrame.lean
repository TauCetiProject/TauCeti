/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.TightFrame
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.CMField
import TauCeti.Algebra.Star.Pi
import TauCeti.Data.Matrix.DotProduct

/-!
# Moving the integral tight frame by a CM-field unitary

Let `E` be a CM field, `N : ℕ`, `n : Φ → ℕ`, and `μ : Φ → YoungDiagram` a family of diagrams with
each `μ τ` having at most `min N (n τ)` rows, and let `G = prodGramMatrix` be the multi-place Weyl
Gram matrix with Hermitian form `⟨a, b⟩_G = a* G b`. Fix a rational unitary matrix `γ` over `E`
(`γᴴ γ = 1`), a family of complex embeddings `ι : Φ → (E →+* ℂ)`, and integer twists `e`, so that
`γ` acts on coordinate vectors through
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
`Matrix.sum_star_dotProduct_mulVec_smul_mulVec_of_pairing`, using the CM-field pairing invariance
(`TauCeti.DualWeylModule.star_dotProduct_prodGramMatrix_mulVec_comp_schurRep_of_isCMField`).

Applied at each class representative of a definite unitary group, these vectors serve as the values
of a tight frame of tuples of algebraic modular forms, which writes the comparison operator of a
single theta lift as a sum of rank-one operators.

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
YoungDiagram` with every `μ τ` having at most `min N (n τ)` rows, `G = prodGramMatrix ℂ N μ`,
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
  obtain ⟨k, hframe, hknorm⟩ :=
    exists_tightFrame_prodGramMatrix (N := fun _ ↦ N) (n := n) (μ := μ) hμ hn
  set G : Matrix (∀ τ, BoundedSSYT N (μ τ)) (∀ τ, BoundedSSYT N (μ τ)) ℂ :=
    prodGramMatrix ℂ (fun _ ↦ N) μ with hGdef
  set A : Matrix (∀ τ, BoundedSSYT N (μ τ)) (∀ τ, BoundedSSYT N (μ τ)) ℂ :=
    kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (ι τ) γ) :
      Matrix _ _ ℂ)) with hAdef
  let Ainv : Matrix (∀ τ, BoundedSSYT N (μ τ)) (∀ τ, BoundedSSYT N (μ τ)) ℂ :=
    kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (ι τ) γ⁻¹) :
      Matrix _ _ ℂ))
  let u (T : ∀ τ, ColumnStrictFilling N (μ τ)) : (∀ τ, BoundedSSYT N (μ τ)) → ℂ := fun w ↦ k T w
  have hAAinv : A * Ainv = 1 := by
    simp only [hAdef, Ainv, ← kroneckerPi_mul, map_inv, Units.mul_inv, kroneckerPi_one]
  have hAu (T) : A *ᵥ (Ainv *ᵥ u T) = u T := by rw [mulVec_mulVec, hAAinv, one_mulVec]
  -- Ring endomorphisms of `ℂ` fix the integral frame vectors.
  have hσu (σ : ℂ →+* ℂ) (T) : σ ∘ u T = u T := by ext; simp [u]
  have hstar (T) : star (u T) = u T := by rw [← starRingEnd_comp_eq_star, hσu]
  -- CM-field invariance of the pairing, read as `⟨σ (γ⁻¹ u), σ v⟩_G = ⟨u, σ (γ v)⟩_G`.
  have hadj (σ : ℂ →+* ℂ) (T) (v : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
      star (σ ∘ (Ainv *ᵥ u T)) ⬝ᵥ (G *ᵥ (σ ∘ v)) = star (u T) ⬝ᵥ (G *ᵥ (σ ∘ (A *ᵥ v))) := by
    rw [← star_dotProduct_prodGramMatrix_mulVec_comp_schurRep_of_isCMField e ι hγ σ, hAu, hσu]
  refine ⟨fun T ↦ starRingEnd ℂ ∘ (Ainv *ᵥ u T), fun ξ ↦ ?_, fun T ↦ ⟨k T, ?_⟩, fun T σ ↦ ?_⟩
  · -- (a) The integral frame is transported by the conjugate of `Ainv`.
    have hmap (M : Matrix (∀ τ, BoundedSSYT N (μ τ)) (∀ τ, BoundedSSYT N (μ τ)) ℂ) (v) :
        starRingEnd ℂ ∘ (M *ᵥ v) = M.map (starRingEnd ℂ) *ᵥ (starRingEnd ℂ ∘ v) :=
      funext (RingHom.map_mulVec (starRingEnd ℂ) M v)
    simp_rw [hmap, hσu]
    refine sum_star_dotProduct_mulVec_smul_mulVec_of_pairing (k := u)
      (C := Ainv.map (starRingEnd ℂ)) (D := A.map (starRingEnd ℂ))
      (map_mul_eq_one (starRingEnd ℂ).mapMatrix (mul_eq_one_comm.mp hAAinv))
      (fun T ζ ↦ ?_) hframe ξ
    simpa only [hmap, hσu, starRingEnd_comp_eq_star, star_star] using
      hadj (starRingEnd ℂ) T (star ζ)
  · -- (b) `A` carries the conjugate of the moved vector back to `u T`.
    dsimp only
    rw [starRingEnd_comp_eq_star, star_star, hAu]
  · -- (c) The squared norm after `σ` is that of the integral vector `u T`.
    have hnorm : u T ⬝ᵥ (G *ᵥ u T) = ((k T ⬝ᵥ prodGramMatrix ℤ (fun _ ↦ N) μ *ᵥ k T : ℤ) : ℂ) := by
      rw [hGdef, ← prodGramMatrix_map (Int.castRingHom ℂ), Int.coe_castRingHom]
      exact intCast_dotProduct_mulVec _ (k T) (k T)
    rw [← Function.comp_assoc, ← RingHom.coe_comp, hadj, hAu, hσu, hstar, hnorm,
      Complex.intCast_re]
    exact_mod_cast hknorm T

end TauCeti.DualWeylModule
