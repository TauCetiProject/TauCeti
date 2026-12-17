/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# A vanishing criterion in the positive half

For a symmetrizable Cartan datum and `q` with every `qₖ - qₖ⁻¹` nonzero, an element `x` of the
positive half `U⁺` of `QuantizedEnvelopingAlgebra D q`, homogeneous of nonzero degree, vanishes as
soon as each commutator `x Fₖ - Fₖ x` lies in `U⁺ Kₖ⁻¹`. This is the quantum group form of
Lusztig's criterion that an element of `f` killed by all right skew derivations `rₖ` is a scalar.

## Main results

* `positiveHalf_eq_zero_of_mul_f_sub`: the criterion.

## Implementation notes

By `positiveHalf_mul_f_sub_f_mul_positiveHalf`, `x Fₖ - Fₖ x` is a combination of `Rₖ(x) Kₖ` and
`Kₖ⁻¹ Lₖ(x)` for the right and left skew derivatives `Rₖ`, `Lₖ`. If it lies in `U⁺ Kₖ⁻¹`, comparing
torus components in the triangular decomposition forces `Rₖ(x) = 0`. When all `Rₖ(x)` vanish, `x` is
a scalar (`forall_halfRemoveRight_eq_zero_iff`), hence zero in nonzero degree.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.15 and §3.1.6.
-/

public section

open TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "χ" => cartanBraiding D q
local notation "H" => Half χ (cartanBraiding_symm D q)
local notation "U" => QuantizedEnvelopingAlgebra D q

variable (D q) in
/-- Conjugation `u ↦ K_y u K_(-y)` as an algebra endomorphism. -/
private noncomputable def conjK (y : Y) : U →ₐ[K] U where
  toFun u := k D q y * u * k D q (-y)
  map_one' := by simp
  map_mul' u v := by
    simp only [mul_assoc]; rw [← mul_assoc (k D q (-y)), k_neg_mul_k, one_mul]
  map_zero' := by simp
  map_add' u v := by simp [mul_add, add_mul]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one]

private theorem conjK_apply (y : Y) (u : U) : conjK D q y u = k D q y * u * k D q (-y) := (rfl)

/-- Conjugating the positive half by `K_y` rescales its generators. -/
private theorem k_mul_positiveHalf_mul_k_neg (y : Y) (v : H) :
    k D q y * positiveHalf D q v * k D q (-y) =
      positiveHalf D q (halfScale χ (cartanBraiding_symm D q)
        (fun i => q ^ D.pairing (D.root i) y) v) := by
  have h : (conjK D q y).comp (positiveHalf D q) =
      (positiveHalf D q).comp (halfScale χ (cartanBraiding_symm D q)
        (fun i => q ^ D.pairing (D.root i) y)) :=
    half_algHom_ext_generators _ _ fun i => by
      simp [conjK_apply, k_mul_e_mul_k_neg]
  exact DFunLike.congr_fun h v

/-- In the triangular decomposition, `K_y` times an element of the positive half is an element of
the positive half only when it vanishes, for `y ≠ 0`. -/
private theorem eq_zero_of_k_mul_positiveHalf_eq (hq : q ≠ 0) {y : Y} (hy : y ≠ 0) {a b : H}
    (h : k D q y * positiveHalf D q a = positiveHalf D q b) : a = 0 := by
  have h1 := triangularEquiv_symm_mul hq 1 a (AddMonoidAlgebra.single y 1)
  have h2 := triangularEquiv_symm_mul hq 1 b (AddMonoidAlgebra.single 0 1)
  simp only [map_one, one_mul, torusAlgHom_single, one_smul, k_zero] at h1 h2
  rw [h, h2] at h1
  -- `φ` applies the augmentation to the left factor and reads off the coefficient of `K_y` in the
  -- torus factor, so it sends `u ⊗ (K_y' ⊗ v)` to `ε(u) δ_(y, y') v`.
  let φ : H ⊗[K] (AddMonoidAlgebra K Y ⊗[K] H) →ₗ[K] H :=
    (TensorProduct.lid K H).toLinearMap ∘ₗ
      TensorProduct.map (halfAugmentation χ (cartanBraiding_symm D q)).toLinearMap
        ((TensorProduct.lid K H).toLinearMap ∘ₗ
          TensorProduct.map ((FunLike.evalLinearMap K (Y →₀ K) y) ∘ₗ
            (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap) LinearMap.id)
  have := congrArg φ h1
  simp [φ, Ne.symm hy] at this
  exact this.symm

/-- An element of `U⁺` whose commutator with `Fₖ` has no `Kₖ`-component, for one `k`, has vanishing
right skew derivative `Rₖ`. -/
private theorem halfRemoveRight_eq_zero_of_mul_f_sub (hq : q ≠ 0) {k' : ι}
    (hsub : q ^ D.symmetrizer k' - (q ^ D.symmetrizer k')⁻¹ ≠ 0) {x w : H}
    (h : positiveHalf D q x * f D q k' - f D q k' * positiveHalf D q x =
      positiveHalf D q w * simpleKInv D q k') :
    halfRemoveRight χ (cartanBraiding_symm D q) k' x = 0 := by
  have hc : (q ^ D.symmetrizer k' - (q ^ D.symmetrizer k')⁻¹)⁻¹ ≠ 0 := inv_ne_zero hsub
  have hy2 : D.simpleTorus k' + D.simpleTorus k' ≠ 0 := by
    intro h0
    have := D.zsmul_simpleTorus_injective k' (a₁ := 2) (a₂ := 0) (by simpa [two_smul] using h0)
    omega
  rw [positiveHalf_mul_f_sub_f_mul_positiveHalf, simpleK_def, simpleKInv_def] at h
  generalize D.simpleTorus k' = y at h hy2
  generalize (q ^ D.symmetrizer k' - (q ^ D.symmetrizer k')⁻¹)⁻¹ = c at h hc
  generalize halfRemoveRight χ (cartanBraiding_symm D q) k' x = a at h ⊢
  generalize halfRemove χ (cartanBraiding_symm D q) k' x = b at h
  have ha := k_mul_positiveHalf_mul_k_neg (D := D) (q := q) (-(y + y)) a
  have hb := k_mul_positiveHalf_mul_k_neg (D := D) (q := q) (-y) b
  have hw := k_mul_positiveHalf_mul_k_neg (D := D) (q := q) (y + y) w
  rw [neg_neg] at ha hb
  have key : k D q (y + y) * positiveHalf D q (c • halfScale χ (cartanBraiding_symm D q)
      (fun i => q ^ D.pairing (D.root i) (-(y + y))) a) =
      positiveHalf D q (w + c • halfScale χ (cartanBraiding_symm D q)
        (fun i => q ^ D.pairing (D.root i) (-y)) b) := by
    rw [map_smul, map_add, map_smul, ← ha, ← hb]
    have h' := congrArg (· * k D q y) h
    simp only [smul_mul_assoc, sub_mul, mul_assoc, k_neg_mul_k, mul_one] at h'
    rw [mul_smul_comm, ← h']
    simp only [smul_sub, mul_assoc, k_add, neg_add]
    rw [← mul_assoc (k D q y) (k D q (-y)), k_mul_k_neg, one_mul,
      ← mul_assoc (k D q y) (k D q (-y)), k_mul_k_neg, one_mul, sub_add_cancel]
  have h0 := eq_zero_of_k_mul_positiveHalf_eq hq hy2 key
  rw [smul_eq_zero, or_iff_right hc] at h0
  have := congrArg (positiveHalf D q) h0
  rw [← ha, map_zero] at this
  refine positiveHalf_injective hq ?_
  rw [map_zero]
  calc positiveHalf D q a
      = k D q (y + y) * (k D q (-(y + y)) * positiveHalf D q a * k D q (y + y)) *
          k D q (-(y + y)) := by
        simp only [mul_assoc, k_mul_k_neg, mul_one]
        rw [← mul_assoc, k_mul_k_neg, one_mul]
    _ = 0 := by rw [this, mul_zero, zero_mul]

/-- **A vanishing criterion in `U⁺`.** When every `qₖ - qₖ⁻¹` is nonzero, an element of the
positive half, homogeneous of nonzero degree, whose commutator with every `Fₖ` lies in `U⁺ Kₖ⁻¹`
vanishes (Lusztig1993 1.2.15 and 3.1.6). -/
theorem positiveHalf_eq_zero_of_mul_f_sub
    (hsub : ∀ k', q ^ D.symmetrizer k' - (q ^ D.symmetrizer k')⁻¹ ≠ 0) {μ : ι →₀ ℤ} (hμ : μ ≠ 0)
    {x : H} (hx : positiveHalf D q x ∈ gradedPiece D q μ)
    (h : ∀ k', ∃ w : H, positiveHalf D q x * f D q k' - f D q k' * positiveHalf D q x =
      positiveHalf D q w * simpleKInv D q k') :
    positiveHalf D q x = 0 := by
  have hq : q ≠ 0 := by
    rintro rfl
    obtain ⟨k', -⟩ := Finsupp.ne_iff.mp hμ
    exact hsub k' (by simp [zero_pow (D.symmetrizer_pos k').ne'])
  have hR : ∀ k', halfRemoveRight χ (cartanBraiding_symm D q) k' x = 0 := fun k' => by
    obtain ⟨w, hw⟩ := h k'
    exact halfRemoveRight_eq_zero_of_mul_f_sub hq (hsub k') hw
  rw [(forall_halfRemoveRight_eq_zero_iff _ _ x).1 hR, AlgHom.commutes] at hx ⊢
  have h0 : algebraMap K U (halfAugmentation χ (cartanBraiding_symm D q) x) ∈ gradedPiece D q 0 :=
    SetLike.algebraMap_mem_graded _ _
  rw [← DirectSum.decompose_of_mem_same (gradedPiece D q) h0,
    DirectSum.decompose_of_mem_ne (gradedPiece D q) hx hμ]

end TauCeti.QuantizedEnvelopingAlgebra
