/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic

/-!
# Finite vectors in the frames seen from a point

Let `E` be a CM field, `D = (k, l, ι)` an isotropic splitting of a hermitian space `V` over `V₀`
along `p`, `g` a point of the adelic unitary group `G(s)` and `t ∈ GL_p(𝔸)`. The finite part `F` of
the frames of `D` seen from `g` and scaled by `t`
(`TauCeti.IsotropicSplitting.adelicFramesAt`) sends three finite adelic vectors `a, b ∈ 𝔸_f^p` and
`w ∈ 𝔸_f^{n₀}` to the **finite frame vector** `g⁻¹ x⁻¹(l (t⁻¹)* a + k t b + ι x₀ w)`
(`TauCeti.IsotropicSplitting.finFrameVector`). These are the coordinates in which the slices of
`ω(g) f` are computed for `g` adapted to `t`; nothing here uses the Weil representation.

We write `ι_f = x_f⁻¹ ι x₀_f` and `k_f = x_f⁻¹ k` for the finite adelic frames
`D.finiteSplitting.ι` and `D.finiteSplitting.k`, where `x_f` and `x₀_f` are the finite parts of the
frames of `V` and `V₀`.

## Main results

* `TauCeti.IsotropicSplitting.projectPlaces_finFrameVector`: projecting a finite frame vector to a
  set of places projects its three parts.
* `TauCeti.IsotropicSplitting.conjTranspose_mulVec_finFrameVector`: the adjoint `Fᴴ` recovers the
  three parts, with those along `l` and `k` exchanged.
* `TauCeti.IsotropicSplitting.finFrameVector_one_one_zero`: at the point `1`, with `t = 1` and no
  part along `l`, the finite frame vector is `ι_f w + k_f b`.
* `TauCeti.IsotropicSplitting.conjTranspose_mulVec_finiteSplitting_ι_add_k`: for `B = ι_f g + k_f c`
  with `g` unitary, `Bᴴ (ι_f w + k_f b) = g⁻¹ w`.
* `TauCeti.IsotropicSplitting.star_finFrameVector_dotProduct`: the hermitian product in the frame,
  `a* b' + b* a' + w* w'`.
* `TauCeti.IsotropicSplitting.exists_eq_finFrameVector`: every finite adelic vector is a finite
  frame vector.
* `TauCeti.IsotropicSplitting.IsAdapted.finFrameVector_mem_integralBox_iff`: for `g` adapted to
  `t`, a finite frame vector is integral at a set `S` of places if and only if its three parts are.

The Gram matrix of the frames is `TauCeti.IsotropicSplitting.conjTranspose_mul_adelicFramesAt_snd`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Weil/MixedModel/ZeroTerm.lean`, declarations `New.Space.Splitting.finFrameVector`,
`New.Space.Splitting.adjoint_mulVec_finFrameVector`, `New.Space.Splitting.star_dot_finFrameVector`,
`New.Space.Splitting.exists_eq_finFrameVector` and
`New.Space.Splitting.IsAdapted.finFrameVector_mem_integralBox`. Here surjectivity comes from the
square left inverse `diag((0 1; 1 0), 1) Fᴴ` rather than from the Orzech property.

`TauCeti.IsotropicSplitting.finFrameVector_one_one_zero` and
`TauCeti.IsotropicSplitting.conjTranspose_mulVec_finiteSplitting_ι_add_k` are adapted from
`New.Seesaw.finFrameVector_zero` and `New.Seesaw.conjTranspose_mulVec_iFin_add_isotropicBasisFin` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` at the same commit.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField LieAlgebra.Orthogonal
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (g : adelicUnitaryGroup E s) (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
  (a : p → 𝔸ᶠ[E]) (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E])

/-- The **finite frame vector** `g⁻¹ x⁻¹(l (t⁻¹)* a + k t b + ι x₀ w)` of `a, b ∈ 𝔸_f^p` and
`w ∈ 𝔸_f^{n₀}`: the finite part of the frames of `D` seen from `g` and scaled by `t` applied to
the three parts. -/
def finFrameVector : n → 𝔸ᶠ[E] := (D.adelicFramesAt g t).2 *ᵥ Sum.elim (Sum.elim a b) w

/-- The defining equation of `TauCeti.IsotropicSplitting.finFrameVector`. -/
theorem finFrameVector_def :
    D.finFrameVector g t a w b = (D.adelicFramesAt g t).2 *ᵥ Sum.elim (Sum.elim a b) w :=
  (rfl)

/-- The finite frame vector of sums is the sum of the finite frame vectors. -/
theorem finFrameVector_add (a' : p → 𝔸ᶠ[E]) (w' : n₀ → 𝔸ᶠ[E]) (b' : p → 𝔸ᶠ[E]) :
    D.finFrameVector g t (a + a') (w + w') (b + b') =
      D.finFrameVector g t a w b + D.finFrameVector g t a' w' b' := by
  simp only [finFrameVector_def, ← mulVec_add, Sum.elim_add_add]

/-- Projecting a finite frame vector to a set of places projects its three parts. -/
@[simp]
theorem projectPlaces_finFrameVector (U : Set (HeightOneSpectrum (𝓞 E))) :
    projectPlaces U (D.finFrameVector g t a w b) =
      D.finFrameVector g t (projectPlaces U a) (projectPlaces U w) (projectPlaces U b) := by
  simp only [projectPlaces_eq_smul, finFrameVector_def, ← mulVec_smul]
  congr 1
  ext ((i | i) | i) <;> simp only [Pi.smul_apply, Sum.elim_inl, Sum.elim_inr]

/-- The adjoint of the finite frames recovers the three parts of a finite frame vector, with those
along `l` and `k` exchanged. -/
theorem conjTranspose_mulVec_finFrameVector :
    (D.adelicFramesAt g t).2ᴴ *ᵥ D.finFrameVector g t a w b = Sum.elim (Sum.elim b a) w := by
  -- A consequence of the Gram identity of the frames.
  rw [finFrameVector_def, mulVec_mulVec, conjTranspose_mul_adelicFramesAt_snd]
  ext ((i | i) | i) <;> simp [JD, fromBlocks_mulVec]

/-- With `g = 1`, `t = 1` and no component along `l`, the finite frame vector is
`D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b`. -/
theorem finFrameVector_one_one_zero :
    D.finFrameVector 1 1 0 w b = D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b := by
  rw [finFrameVector_def, adelicFramesAt_one_one, adelicFrames_snd_eq_fromCols_finiteSplitting,
    fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, mulVec_zero, zero_add, add_comm]

variable {D} in
/-- Let `ι_f = x_f⁻¹ ι x₀_f` and `k_f = x_f⁻¹ k` be the finite adelic frames `D.finiteSplitting.ι`
and `D.finiteSplitting.k`. For `B = ι_f g + k_f c` with `g ∈ G_f(n₀)`, the adjoint `Bᴴ` sends
`ι_f w + k_f b` to `g⁻¹ • w`. -/
theorem conjTranspose_mulVec_finiteSplitting_ι_add_k
    {g : finiteAdelicUnitaryGroup E n₀} {c : Matrix p n₀ 𝔸ᶠ[E]} {B : Matrix n n₀ 𝔸ᶠ[E]}
    (hB : B = D.finiteSplitting.ι * ((g : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * c) (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) :
    Bᴴ *ᵥ (D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b) = g⁻¹ • w := by
  -- The Gram identities of the finite splitting, whose ambient and core forms are `1`.
  have h_ιι : D.finiteSplitting.ιᴴ * D.finiteSplitting.ι = 1 := by
    simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιι
  have h_ιk : D.finiteSplitting.ιᴴ * D.finiteSplitting.k = 0 := by
    simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιk
  have h_kι : D.finiteSplitting.kᴴ * D.finiteSplitting.ι = 0 := by
    simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kι
  have h_kk : D.finiteSplitting.kᴴ * D.finiteSplitting.k = 0 := by
    simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kk
  rw [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, Subgroup.coe_inv,
    coe_inv_eq_star_of_mem_unitarySubgroup g.property, star_eq_conjTranspose]
  simp only [hB, conjTranspose_add, conjTranspose_mul, mulVec_add, mulVec_mulVec,
    Matrix.add_mul, Matrix.mul_assoc, h_ιι, h_ιk, h_kι, h_kk,
    Matrix.mul_one, Matrix.mul_zero, add_zero, zero_mulVec]

/-- The hermitian product of two finite frame vectors: the parts along `l` and `k` pair with each
other, `a* b' + b* a' + w* w'`. -/
@[simp]
theorem star_finFrameVector_dotProduct (a' : p → 𝔸ᶠ[E]) (w' : n₀ → 𝔸ᶠ[E]) (b' : p → 𝔸ᶠ[E]) :
    star (D.finFrameVector g t a w b) ⬝ᵥ D.finFrameVector g t a' w' b' =
      star a ⬝ᵥ b' + star b ⬝ᵥ a' + star w ⬝ᵥ w' := by
  have h := D.conjTranspose_mulVec_finFrameVector g t a' w' b'
  simp only [finFrameVector_def] at h ⊢
  rw [star_mulVec, ← dotProduct_mulVec, h]
  simp [dotProduct, Fintype.sum_sum_type]

/-- Every finite adelic vector is a finite frame vector. -/
theorem exists_eq_finFrameVector (y : n → 𝔸ᶠ[E]) :
    ∃ (a : p → 𝔸ᶠ[E]) (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]), y = D.finFrameVector g t a w b := by
  -- The frames are square, and `diag((0 1; 1 0), 1) Fᴴ` is a left inverse of their finite part
  -- `F`, hence also a right inverse.
  have h_card : Fintype.card ((p ⊕ p) ⊕ n₀) = Fintype.card n := by
    rw [Fintype.card_sum, Fintype.card_sum, D.card_eq]
    ring
  have h_left : (fromBlocks (JD p 𝔸ᶠ[E]) 0 0 1 : Matrix ((p ⊕ p) ⊕ n₀) ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E]) *
      (D.adelicFramesAt g t).2ᴴ * (D.adelicFramesAt g t).2 = 1 := by
    rw [Matrix.mul_assoc, conjTranspose_mul_adelicFramesAt_snd, fromBlocks_multiply]
    simp [JD_mul_JD]
  set v := ((fromBlocks (JD p 𝔸ᶠ[E]) 0 0 1 : Matrix ((p ⊕ p) ⊕ n₀) ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E]) *
    (D.adelicFramesAt g t).2ᴴ) *ᵥ y
  refine ⟨(v ∘ .inl) ∘ .inl, v ∘ .inr, (v ∘ .inl) ∘ .inr, ?_⟩
  rw [finFrameVector_def, Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr, mulVec_mulVec,
    (mul_eq_one_comm_of_card_eq _ _ _ h_card).1 h_left, one_mulVec]

variable {D g t} in
/-- For `g` adapted to `t`, a finite frame vector is integral at a set `S` of places if and only if
its three parts are. -/
theorem IsAdapted.finFrameVector_mem_integralBox_iff (hg : D.IsAdapted g t)
    (S : Set (HeightOneSpectrum (𝓞 E))) :
    D.finFrameVector g t a w b ∈ integralBox S ↔
      a ∈ integralBox S ∧ w ∈ integralBox S ∧ b ∈ integralBox S := by
  -- The finite frames and their adjoint have integral entries.
  have hF := (isAdapted_iff.1 hg).mem_integralAdeles
  refine ⟨fun h ↦ ?_, fun ⟨ha, hw, hb⟩ ↦ Matrix.mulVec_mem_integralBox hF ?_⟩
  · have := Matrix.mulVec_mem_integralBox (conjTranspose_apply_mem_integralAdeles hF) h
    rw [conjTranspose_mulVec_finFrameVector] at this
    simp only [mem_integralBox_iff_forall_mem, Sum.forall, Sum.elim_inl, Sum.elim_inr] at this ⊢
    exact ⟨this.1.2, this.2, this.1.1⟩
  · simp only [mem_integralBox_iff_forall_mem, Sum.forall, Sum.elim_inl, Sum.elim_inr] at ha hw hb ⊢
    exact ⟨⟨ha, hb⟩, hw⟩

end TauCeti.IsotropicSplitting
