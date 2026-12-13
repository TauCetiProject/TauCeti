/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear

/-!
# Finitely many Schwartz seminorms as the norm of a weighted jet

Multiplication by the weight `‖x‖ ^ k` maps Schwartz functions continuously to bounded continuous
functions, with norm at most the seminorm `p_{k,0}`
(`SchwartzMap.normPowSMulToBCFCLM`, `SchwartzMap.norm_normPowSMulToBCFCLM_le`).

On a finite-dimensional real inner product space, the **weighted jet** of the orders in a finite
set `S` of pairs `(k, n)` collects the bounded continuous functions `x ↦ ‖x‖ ^ k D^n f (x) (e)`
for `(k, n) ∈ S` and all tuples `e` of `n` vectors of the standard orthonormal basis
(`SchwartzMap.weightedJetCLM`). It is a continuous linear map into a normed space, complete when
`F` is, whose norm is comparable with the seminorms of the orders in `S`: each component is
bounded by its seminorm (`SchwartzMap.norm_weightedJetCLM_apply_le`), and conversely each
seminorm `p_{k,n}` with `(k, n) ∈ S` is at most `d ^ n` times the norm of the jet, `d` the
dimension (`SchwartzMap.seminorm_le_mul_norm_weightedJetCLM`).

A continuous linear map out of Schwartz space is bounded by finitely many seminorms, so it is
bounded by the norm of a weighted jet, and Hahn–Banach factors each scalar functional of it
through the jet. This passes the functional under Bochner integrals of Schwartz-valued paths whose
jets are integrable, as in `TemperedDistribution.integral_smul_schwartzConvolution`.
-/

public section

open LineDeriv
open scoped BoundedContinuousFunction

namespace SchwartzMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

section Weight

variable [NormedSpace ℝ E]

variable (𝕜 E F) in
/-- Multiplication by the weight `‖x‖ ^ k`, as a continuous linear map from Schwartz functions to
bounded continuous functions. -/
noncomputable def normPowSMulToBCFCLM (k : ℕ) : 𝓢(E, F) →L[𝕜] E →ᵇ F :=
  mkCLMtoNormedSpace (σ := RingHom.id 𝕜)
    (fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ‖x‖ ^ k • f x)
      ((continuous_norm.pow k).smul f.continuous) (SchwartzMap.seminorm 𝕜 k 0 f)
      fun x ↦ by
        rw [norm_smul, norm_pow, norm_norm]
        exact norm_pow_mul_le_seminorm 𝕜 f k x)
    (fun f g ↦ by
      ext x : 1
      simp [smul_add])
    (fun c f ↦ by
      ext x : 1
      simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, RingHom.id_apply,
        smul_apply]
      exact smul_comm _ _ _)
    ⟨{(k, 0)}, 1, zero_le_one, fun f ↦ by
      rw [Finset.sup_singleton, schwartzSeminormFamily_apply, one_mul]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (apply_nonneg _ _) _⟩

@[simp]
theorem normPowSMulToBCFCLM_apply (k : ℕ) (f : 𝓢(E, F)) (x : E) :
    normPowSMulToBCFCLM 𝕜 E F k f x = ‖x‖ ^ k • f x :=
  -- Mathlib has no evaluation lemma for `SchwartzMap.mkCLMtoNormedSpace`; it evaluates by
  -- definition, as in Mathlib's own evaluation lemmas for maps built with it.
  (rfl)

/-- The weighted function `‖x‖ ^ k • f x` is bounded by the seminorm `p_{k,0}(f)`. -/
theorem norm_normPowSMulToBCFCLM_le (k : ℕ) (f : 𝓢(E, F)) :
    ‖normPowSMulToBCFCLM 𝕜 E F k f‖ ≤ SchwartzMap.seminorm 𝕜 k 0 f := by
  refine (BoundedContinuousFunction.norm_le (apply_nonneg _ _)).2 fun x ↦ ?_
  rw [normPowSMulToBCFCLM_apply, norm_smul, norm_pow, norm_norm]
  exact norm_pow_mul_le_seminorm 𝕜 f k x

end Weight

section Jet

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- Indices of the weighted jet of the orders in `S`: an order `(k, n) ∈ S` and a tuple of `n`
indices of vectors of the standard orthonormal basis. -/
abbrev WeightedJetIndex (S : Finset (ℕ × ℕ)) :=
  Σ i : S, Fin (i : ℕ × ℕ).2 → Fin (Module.finrank ℝ E)

variable (𝕜 E F) in
/-- The weighted jet of the orders in `S`: the weighted derivatives `‖x‖ ^ k D^n f (x)` on tuples
of vectors of the standard orthonormal basis, for `(k, n) ∈ S`, as bounded continuous
functions. -/
noncomputable def weightedJetCLM (S : Finset (ℕ × ℕ)) :
    𝓢(E, F) →L[𝕜] (WeightedJetIndex E S → E →ᵇ F) :=
  ContinuousLinearMap.pi fun ι ↦ (normPowSMulToBCFCLM 𝕜 E F ι.1.val.1).comp
    (iteratedLineDerivOpCLM 𝕜 𝓢(E, F) fun l ↦ stdOrthonormalBasis ℝ E (ι.2 l))

theorem weightedJetCLM_apply (S : Finset (ℕ × ℕ)) (f : 𝓢(E, F)) (ι : WeightedJetIndex E S) :
    weightedJetCLM 𝕜 E F S f ι = normPowSMulToBCFCLM 𝕜 E F ι.1.val.1
      (∂^{fun l ↦ stdOrthonormalBasis ℝ E (ι.2 l)} f) := by
  rw [weightedJetCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    iteratedLineDerivOpCLM_apply]

@[simp]
theorem weightedJetCLM_apply_apply (S : Finset (ℕ × ℕ)) (f : 𝓢(E, F))
    (ι : WeightedJetIndex E S) (x : E) :
    weightedJetCLM 𝕜 E F S f ι x =
      ‖x‖ ^ ι.1.val.1 • iteratedFDeriv ℝ ι.1.val.2 f x fun l ↦ stdOrthonormalBasis ℝ E (ι.2 l) := by
  rw [weightedJetCLM_apply, normPowSMulToBCFCLM_apply, iteratedLineDerivOp_eq_iteratedFDeriv]

/-- Each component of the weighted jet is bounded by the corresponding Schwartz seminorm. -/
theorem norm_weightedJetCLM_apply_le (S : Finset (ℕ × ℕ)) (f : 𝓢(E, F))
    (ι : WeightedJetIndex E S) :
    ‖weightedJetCLM 𝕜 E F S f ι‖ ≤ SchwartzMap.seminorm 𝕜 ι.1.val.1 ι.1.val.2 f := by
  rw [weightedJetCLM_apply]
  refine (norm_normPowSMulToBCFCLM_le _ _).trans ?_
  simpa using seminorm_iteratedLineDerivOp_le (fun l ↦ stdOrthonormalBasis ℝ E (ι.2 l)) f
    ι.1.val.1 0

/-- Conversely, each seminorm of an order in `S` is bounded by the norm of the weighted jet. -/
theorem seminorm_le_mul_norm_weightedJetCLM {S : Finset (ℕ × ℕ)} {i : ℕ × ℕ} (hi : i ∈ S)
    (f : 𝓢(E, F)) :
    SchwartzMap.seminorm 𝕜 i.1 i.2 f ≤
      Fintype.card (Fin i.2 → Fin (Module.finrank ℝ E)) * ‖weightedJetCLM 𝕜 E F S f‖ := by
  refine seminorm_le_bound 𝕜 i.1 i.2 f (by positivity) fun x ↦ ?_
  calc ‖x‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 f x‖ = ‖‖x‖ ^ i.1 • iteratedFDeriv ℝ i.2 f x‖ := by
        rw [norm_smul, norm_pow, norm_norm]
    _ ≤ ∑ r : Fin i.2 → Fin (Module.finrank ℝ E),
          ‖(‖x‖ ^ i.1 • iteratedFDeriv ℝ i.2 f x) fun l ↦ stdOrthonormalBasis ℝ E (r l)‖ := by
        -- The lemma sums over the tuples with a classical `Fintype` instance.
        convert ContinuousMultilinearMap.opNorm_le_sum_norm_apply_orthonormalBasis
          (‖x‖ ^ i.1 • iteratedFDeriv ℝ i.2 f x) fun _ : Fin i.2 ↦ stdOrthonormalBasis ℝ E
    _ ≤ ∑ _r : Fin i.2 → Fin (Module.finrank ℝ E), ‖weightedJetCLM 𝕜 E F S f‖ := by
        gcongr with r
        have h := (weightedJetCLM 𝕜 E F S f ⟨⟨i, hi⟩, r⟩).norm_coe_le_norm x
        rw [weightedJetCLM_apply_apply] at h
        exact h.trans (norm_le_pi_norm (weightedJetCLM 𝕜 E F S f) _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Jet

end SchwartzMap
