/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.InnerProductSpace.HermitianDilation.KyFan
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Kittaneh
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# The Bhatia–Davis and Heinz inequalities

Let `N` be a unitarily invariant seminorm on the linear maps `E → F` between finite-dimensional
inner product spaces. For symmetric `P` on `F` and `Q` on `E` and every `X : E → F`, the
**Bhatia–Davis inequality** `2 N (P X Q) ≤ N (P² X + X Q²)` holds. For `E = F`, `P = Q` and
symmetric `X` it is Kittaneh's lemma: the product `P · (X P)` is symmetric, so its seminorm is at
most that of the real part `(X P² + P² X) / 2` of the reversed product `(X P) · P`. The general
case passes to `E × F`: the Hermitian dilation of `X` is symmetric, conjugating it by the block sum
`Q ⊕ P` gives the dilation of `P X Q`, and its anticommutator with `(Q ⊕ P)²` is the dilation of
`P² X + X Q²`. The Ky Fan `2k`-sum of a dilation is twice the Ky Fan `k`-sum of the map, and the
Ky Fan dominance theorem transfers the inequality from the Ky Fan norms to `N`.

For positive `A` on `F` and `B` on `E`, and every real `c`, the function
`g t = N (A^(c+t) X B^(c-t) + A^(c-t) X B^(c+t))` is convex on `[-c, c]` and minimal at `t = 0`. The
Bhatia–Davis inequality for the factors `A^((t-s)/2)`, `B^((t-s)/2)` gives the midpoint inequality
`2 g ((s + t)/2) ≤ g s + g t`; since `g` is bounded, it is convex, and it is even. The function need
not be continuous at `±c`: with `0^0 = 1`, the power `B^s` of a singular `B` jumps at `s = 0`.

The **Heinz inequality** `N (A^t X B^(1-t) + A^(1-t) X B^t) ≤ N (A X + X B)` for `t ∈ [0, 1]` is the
bound of `g` by its value at the ends of the interval, for `c = 1 / 2`.

## Main results

* `TauCeti.UnitarilyInvariantSeminorm.two_mul_map_comp_comp_le`: the Bhatia–Davis inequality.
* `TauCeti.UnitarilyInvariantSeminorm.convexOn_map_heinz`,
  `TauCeti.UnitarilyInvariantSeminorm.isMinOn_map_heinz`: convexity of the function `g` on `[-c, c]`
  and its minimum at `0`, the powers taken in `LinearMap.IsSymmetric.cfc`.
* `TauCeti.UnitarilyInvariantSeminorm.map_heinz_le`: the Heinz inequality for linear maps.
* `TauCeti.UnitarilyInvariantSeminorm.convexOn_mat_heinz`,
  `TauCeti.UnitarilyInvariantSeminorm.isMinOn_mat_heinz`,
  `TauCeti.UnitarilyInvariantSeminorm.mat_heinz_le`: the same for matrices, the powers taken in
  Mathlib's `cfc`.
* `TauCeti.UnitarilyInvariantSeminorm.two_mul_mat_cfc_rpow_mul_cfc_rpow_le`: the Bhatia–Davis
  inequality `2 N (A^(1/2) X B^(1/2)) ≤ N (A X + X B)` for positive semidefinite `A`, `B`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem IX.4.5 (p. 263) and Corollary IX.4.10 (p. 265).
* R. Bhatia and C. Davis, *More matrix forms of the arithmetic-geometric mean inequality*, SIAM
  J. Matrix Anal. Appl. **14** (1993), 132–136.
* X. Zhan, *Matrix Inequalities*, Lecture Notes in Mathematics 1790, Springer (2002),
  Theorem 4.19 (p. 71).
-/

public section

open LinearMap (adjoint)
open Module

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

namespace TauCeti.UnitarilyInvariantSeminorm

/-- **Bhatia–Davis for a symmetric middle factor**: for symmetric `P` and `X`,
`2 N (P X P) ≤ N (P² X + X P²)`. This is Kittaneh's lemma applied to `P · (X P)`. -/
private theorem two_mul_map_comp_comp_le_of_isSymmetric (N : UnitarilyInvariantSeminorm 𝕜 E E)
    {P X : E →ₗ[𝕜] E} (hP : P.IsSymmetric) (hX : X.IsSymmetric) :
    2 * N (P ∘ₗ X ∘ₗ P) ≤ N (P ∘ₗ P ∘ₗ X + X ∘ₗ P ∘ₗ P) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have hsymm : (P ∘ₗ (X ∘ₗ P)).IsSymmetric := fun x y ↦ by
    simp only [LinearMap.comp_apply]
    rw [hP, hX, hP]
  have h := N.map_comp_le_map_two_inv_smul_add_adjoint hsymm
  have hadj : adjoint ((X ∘ₗ P) ∘ₗ P) = P ∘ₗ P ∘ₗ X := by
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, hP.adjoint_eq, hX.adjoint_eq]
  rw [hadj, map_smul_eq_mul, norm_inv, RCLike.norm_ofNat, add_comm, LinearMap.comp_assoc] at h
  linarith

/-- **The Bhatia–Davis inequality** for symmetric factors: for symmetric `P`, `Q` and every `X`,
`2 N (P X Q) ≤ N (P² X + X Q²)` in every unitarily invariant seminorm `N`. -/
theorem two_mul_map_comp_comp_le (N : UnitarilyInvariantSeminorm 𝕜 E F) {P : F →ₗ[𝕜] F}
    {Q : E →ₗ[𝕜] E} (hP : P.IsSymmetric) (hQ : Q.IsSymmetric) (X : E →ₗ[𝕜] F) :
    2 * N (P ∘ₗ X ∘ₗ Q) ≤ N (P ∘ₗ P ∘ₗ X + X ∘ₗ Q ∘ₗ Q) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  set W := (Q.prodMap P).withLpMap 2
  have hW : W.IsSymmetric := (LinearMap.isSymmetric_iff_isSelfAdjoint _).2 <| by
    rw [LinearMap.isSelfAdjoint_iff', LinearMap.adjoint_prodMap_withLpMap, hQ.adjoint_eq,
      hP.adjoint_eq]
  have h₁ : W ∘ₗ X.hermitianDilation ∘ₗ W = (P ∘ₗ X ∘ₗ Q).hermitianDilation := by
    rw [LinearMap.hermitianDilation_comp_comp, hP.adjoint_eq, hQ.adjoint_eq]
  have h₂ : W ∘ₗ W ∘ₗ X.hermitianDilation + X.hermitianDilation ∘ₗ W ∘ₗ W =
      (P ∘ₗ P ∘ₗ X + X ∘ₗ Q ∘ₗ Q).hermitianDilation := by
    have hWW : W ∘ₗ W = ((Q ∘ₗ Q).prodMap (P ∘ₗ P)).withLpMap 2 := by
      rw [← LinearMap.withLpMap_comp, LinearMap.prodMap_comp]
    rw [← LinearMap.comp_assoc X P P, LinearMap.hermitianDilation_comp_add_comp,
      LinearMap.adjoint_comp, LinearMap.adjoint_comp, hP.adjoint_eq, hQ.adjoint_eq, ← hWW,
      LinearMap.comp_assoc]
  have hk (k : ℕ) :
      ((2 : 𝕜) • (P ∘ₗ X ∘ₗ Q)).kyFanSum k ≤ (P ∘ₗ P ∘ₗ X + X ∘ₗ Q ∘ₗ Q).kyFanSum k := by
    have h := two_mul_map_comp_comp_le_of_isSymmetric (kyFan 𝕜 _ _ (2 * k)) hW
      X.isSymmetric_hermitianDilation
    rw [h₁, h₂, kyFan_apply, kyFan_apply, LinearMap.kyFanSum_hermitianDilation,
      LinearMap.kyFanSum_hermitianDilation] at h
    rw [LinearMap.kyFanSum_smul, RCLike.norm_ofNat]
    linarith
  have h := N.map_le_of_kyFanSum_le hk
  rwa [map_smul_eq_mul, RCLike.norm_ofNat] at h

/-! ### The Heinz inequality -/

section Heinz

variable {A : F →ₗ[𝕜] F} {B : E →ₗ[𝕜] E}

/-- The map `A^a X B^b` for positive `A`, `B`. -/
private noncomputable abbrev rpowComp (hA : A.IsPositive) (hB : B.IsPositive) (X : E →ₗ[𝕜] F)
    (a b : ℝ) : E →ₗ[𝕜] F :=
  hA.isSymmetric.cfc (· ^ a) ∘ₗ X ∘ₗ hB.isSymmetric.cfc (· ^ b)

/-- `A^d (A^a X B^b) = A^(d + a) X B^b`. -/
private theorem cfc_rpow_comp_rpowComp (hA : A.IsPositive) (hB : B.IsPositive) (X : E →ₗ[𝕜] F)
    {d a : ℝ} (b : ℝ) (hd : 0 ≤ d) (ha : 0 ≤ a) :
    hA.isSymmetric.cfc (· ^ d) ∘ₗ rpowComp hA hB X a b = rpowComp hA hB X (d + a) b := by
  rw [rpowComp, rpowComp, ← hA.cfc_rpow_mul_cfc_rpow hd ha, Module.End.mul_eq_comp,
    LinearMap.comp_assoc]

/-- `(A^a X B^b) B^d = A^a X B^(b + d)`. -/
private theorem rpowComp_comp_cfc_rpow (hA : A.IsPositive) (hB : B.IsPositive) (X : E →ₗ[𝕜] F)
    (a : ℝ) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    rpowComp hA hB X a b ∘ₗ hB.isSymmetric.cfc (· ^ d) = rpowComp hA hB X a (b + d) := by
  rw [rpowComp, rpowComp, ← hB.cfc_rpow_mul_cfc_rpow hb hd, Module.End.mul_eq_comp,
    LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- The map `A^(c+t) X B^(c-t) + A^(c-t) X B^(c+t)` for positive `A`, `B`. -/
private noncomputable abbrev heinzSum (hA : A.IsPositive) (hB : B.IsPositive) (X : E →ₗ[𝕜] F)
    (c t : ℝ) : E →ₗ[𝕜] F :=
  rpowComp hA hB X (c + t) (c - t) + rpowComp hA hB X (c - t) (c + t)

/-- **Midpoint convexity**: for `-c ≤ s` and `s + 2 d ≤ c` with `d ≥ 0`, the seminorm of the Heinz
sum at `s + d` is at most the mean of those at `s` and `s + 2 d`. It is the Bhatia–Davis inequality
for the factors `A^d`, `B^d` and the middle factor `A^u X B^v + A^v X B^u`, where `u = c + s` and
`v = c - (s + 2 d)`. -/
private theorem two_mul_map_heinzSum_le (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (hA : A.IsPositive) (hB : B.IsPositive) (X : E →ₗ[𝕜] F) {c s d : ℝ} (hu : 0 ≤ c + s)
    (hd : 0 ≤ d) (hv : 0 ≤ c - (s + 2 * d)) :
    2 * N (heinzSum hA hB X c (s + d)) ≤
      N (heinzSum hA hB X c s) + N (heinzSum hA hB X c (s + 2 * d)) := by
  set Y := rpowComp hA hB X (c + s) (c - (s + 2 * d)) + rpowComp hA hB X (c - (s + 2 * d)) (c + s)
    with hY
  have h := N.two_mul_map_comp_comp_le (hA.isSymmetric.isSymmetric_cfc (· ^ d))
    (hB.isSymmetric.isSymmetric_cfc (· ^ d)) Y
  -- Absorb the factors `A^d` and `B^d` into the powers of `A` and `B` in `Y`.
  rw [← LinearMap.comp_assoc _ _ Y, hY] at h
  simp only [LinearMap.add_comp, LinearMap.comp_add, rpowComp_comp_cfc_rpow, cfc_rpow_comp_rpowComp,
    hu, hd, hv, add_nonneg] at h
  -- The resulting exponents are those of the Heinz sums at `s + d`, `s` and `s + 2 d`.
  have e₁ : d + (c + s) = c + (s + d) := by ring
  have e₂ : c - (s + 2 * d) + d = c - (s + d) := by ring
  have e₃ : d + (c + (s + d)) = c + (s + 2 * d) := by ring
  have e₄ : d + (c - (s + d)) = c - s := by ring
  have e₅ : c - (s + d) + d = c - s := by ring
  have e₆ : c + (s + d) + d = c + (s + 2 * d) := by ring
  simp only [add_comm d (c - (s + 2 * d)), add_comm (c + s) d, e₁, e₂, e₃, e₄, e₅, e₆] at h
  refine h.trans ((le_of_eq (congrArg N ?_)).trans (map_add_le_add N _ _))
  rw [heinzSum, heinzSum]
  abel

/-- The Heinz sums are bounded on `[-c, c]`. -/
private theorem bddAbove_map_heinzSum (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (hA : A.IsPositive) (hB : B.IsPositive) (X : E →ₗ[𝕜] F) (c : ℝ) :
    BddAbove ((fun t ↦ N (heinzSum hA hB X c t)) '' Set.Icc (-c) c) := by
  -- Each term `A^a X B^b` with `a, b ∈ [0, 2 c]` is bounded by the constant `K`.
  set K := (1 + ‖A.toContinuousLinearMap‖) ^ (2 * c) *
    ((1 + ‖B.toContinuousLinearMap‖) ^ (2 * c) * N X)
  have hterm {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * c)) (hb : b ∈ Set.Icc 0 (2 * c)) :
      N (rpowComp hA hB X a b) ≤ K := by
    have hpow {r e : ℝ} (hr : 0 ≤ r) (he : e ∈ Set.Icc 0 (2 * c)) :
        r ^ e ≤ (1 + r) ^ (2 * c) :=
      (Real.rpow_le_rpow hr (by linarith) he.1).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) he.2)
    refine (N.map_comp_le_left _ _ (hA.isSymmetric.norm_cfc_rpow_apply_le ha.1)).trans
      (mul_le_mul (hpow (norm_nonneg _) ha) ?_ (apply_nonneg N _) (by positivity))
    exact (N.map_comp_le_right _ _ (hB.isSymmetric.norm_cfc_rpow_apply_le hb.1)).trans
      (mul_le_mul_of_nonneg_right (hpow (norm_nonneg _) hb) (apply_nonneg N _))
  refine ⟨K + K, Set.forall_mem_image.2 fun t ht ↦ ?_⟩
  have h₁ : c + t ∈ Set.Icc 0 (2 * c) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h₂ : c - t ∈ Set.Icc 0 (2 * c) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact (map_add_le_add N _ _).trans (add_le_add (hterm h₁ h₂) (hterm h₂ h₁))

/-- **Convexity of the Heinz sums**: for positive `A`, `B` and every `X`, the function
`t ↦ N (A^(c+t) X B^(c-t) + A^(c-t) X B^(c+t))` is convex on `[-c, c]` in every unitarily invariant
seminorm `N`, the powers being taken in the functional calculus of `A` and `B`. -/
theorem convexOn_map_heinz (N : UnitarilyInvariantSeminorm 𝕜 E F) (hA : A.IsPositive)
    (hB : B.IsPositive) (X : E →ₗ[𝕜] F) (c : ℝ) :
    ConvexOn ℝ (Set.Icc (-c) c) fun t ↦
      N (hA.isSymmetric.cfc (· ^ (c + t)) ∘ₗ X ∘ₗ hB.isSymmetric.cfc (· ^ (c - t)) +
        hA.isSymmetric.cfc (· ^ (c - t)) ∘ₗ X ∘ₗ hB.isSymmetric.cfc (· ^ (c + t))) := by
  refine (convex_Icc _ _).convexOn_of_bddAbove_of_midpoint
    (f := fun t ↦ N (heinzSum hA hB X c t)) (fun s hs t ht ↦
    (bddAbove_map_heinzSum N hA hB X c).mono
      (Set.image_mono ((convex_Icc _ _).segment_subset hs ht))) ?_
  have key {s t : ℝ} (hs : s ∈ Set.Icc (-c) c) (ht : t ∈ Set.Icc (-c) c) (hst : s ≤ t) :
      N (heinzSum hA hB X c (midpoint ℝ s t)) ≤
        (N (heinzSum hA hB X c s) + N (heinzSum hA hB X c t)) / 2 := by
    have h := two_mul_map_heinzSum_le N hA hB X (c := c) (s := s) (d := (t - s) / 2)
      (by linarith [hs.1]) (by linarith) (by linarith [ht.2])
    have e₁ : s + (t - s) / 2 = midpoint ℝ s t := by rw [midpoint_eq_add_div_two]; ring
    have e₂ : s + 2 * ((t - s) / 2) = t := by ring
    rw [e₁, e₂] at h
    linarith
  intro s hs t ht
  rcases le_total s t with hst | hst
  · exact key hs ht hst
  · have h := key ht hs hst
    rwa [midpoint_comm, add_comm] at h

/-- **The minimum of the Heinz sums**: for positive `A`, `B` and every `X`, the function
`t ↦ N (A^(c+t) X B^(c-t) + A^(c-t) X B^(c+t))` on `[-c, c]` is minimal at `t = 0`. -/
theorem isMinOn_map_heinz (N : UnitarilyInvariantSeminorm 𝕜 E F) (hA : A.IsPositive)
    (hB : B.IsPositive) (X : E →ₗ[𝕜] F) (c : ℝ) :
    IsMinOn (fun t ↦
      N (hA.isSymmetric.cfc (· ^ (c + t)) ∘ₗ X ∘ₗ hB.isSymmetric.cfc (· ^ (c - t)) +
        hA.isSymmetric.cfc (· ^ (c - t)) ∘ₗ X ∘ₗ hB.isSymmetric.cfc (· ^ (c + t))))
      (Set.Icc (-c) c) 0 := by
  refine isMinOn_iff.2 fun t ht ↦ ?_
  -- The function is even and `0` is the midpoint of `t` and `-t`.
  have h := (convexOn_map_heinz N hA hB X c).map_midpoint_le ht
    (q := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [midpoint_self_neg, ← sub_eq_add_neg, sub_neg_eq_add,
    add_comm (_ ∘ₗ X ∘ₗ hB.isSymmetric.cfc (· ^ (c + t))), midpoint_self] at h
  exact h

/-- **The Heinz inequality** for linear maps: for positive `A`, `B`, every `X` and `t ∈ [0, 1]`,
`N (A^t X B^(1-t) + A^(1-t) X B^t) ≤ N (A X + X B)` in every unitarily invariant seminorm `N`,
the powers being taken in the functional calculus of `A` and `B`. -/
theorem map_heinz_le (N : UnitarilyInvariantSeminorm 𝕜 E F) (hA : A.IsPositive)
    (hB : B.IsPositive) (X : E →ₗ[𝕜] F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    N (hA.isSymmetric.cfc (· ^ t) ∘ₗ X ∘ₗ hB.isSymmetric.cfc (· ^ (1 - t)) +
        hA.isSymmetric.cfc (· ^ (1 - t)) ∘ₗ X ∘ₗ hB.isSymmetric.cfc (· ^ t)) ≤
      N (A ∘ₗ X + X ∘ₗ B) := by
  -- The Heinz sums for `c = 1 / 2` are at most their common value at `-1 / 2` and `1 / 2`.
  have h := (convexOn_map_heinz N hA hB X (1 / 2)).le_max_of_mem_Icc (x := -(1 / 2)) (y := 1 / 2)
    (z := t - 1 / 2) (by norm_num) (by norm_num) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e₁ : 1 / 2 + (t - 1 / 2) = t := by ring
  have e₂ : 1 / 2 - (t - 1 / 2) = 1 - t := by ring
  have e₃ : (1 / 2 : ℝ) + -(1 / 2) = 0 := by norm_num
  have e₄ : (1 / 2 : ℝ) - -(1 / 2) = 1 := by norm_num
  have e₅ : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have e₆ : (1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num
  -- The powers with exponents `0` and `1` are the identity and the operator itself.
  simp only [e₁, e₂, e₃, e₄, e₅, e₆, Real.rpow_zero, Real.rpow_one, LinearMap.IsSymmetric.cfc_id',
    LinearMap.IsSymmetric.cfc_const, RCLike.ofReal_one, one_smul, Module.End.one_eq_id,
    LinearMap.id_comp, LinearMap.comp_id] at h
  rwa [add_comm (X ∘ₗ B), max_self] at h

section Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

open scoped ComplexOrder

/-- The Euclidean linear map of `f(A) X g(B) + g(A) X f(B)`. -/
private theorem toEuclideanLin_cfc_mul_mul_cfc_add {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (X : Matrix m n 𝕜) (f g : ℝ → ℝ) :
    (cfc f A * X * cfc g B + cfc g A * X * cfc f B).toEuclideanLin =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).cfc f ∘ₗ X.toEuclideanLin ∘ₗ
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB).cfc g +
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).cfc g ∘ₗ X.toEuclideanLin ∘ₗ
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB).cfc f := by
  simp only [LinearEquiv.map_add, Matrix.toLpLin_mul_same, hA.toEuclideanLin_cfc,
    hB.toEuclideanLin_cfc, LinearMap.comp_assoc]

/-- **Convexity of the Heinz sums** for matrices: for positive semidefinite `A`, `B` and every `X`,
the function `t ↦ N (A^(c+t) X B^(c-t) + A^(c-t) X B^(c+t))` is convex on `[-c, c]` for every
unitarily invariant seminorm `N` on the Euclidean linear maps. -/
theorem convexOn_mat_heinz
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) (c : ℝ) :
    ConvexOn ℝ (Set.Icc (-c) c) fun t ↦
      N (cfc (fun x : ℝ ↦ x ^ (c + t)) A * X * cfc (fun x : ℝ ↦ x ^ (c - t)) B +
        cfc (fun x : ℝ ↦ x ^ (c - t)) A * X * cfc (fun x : ℝ ↦ x ^ (c + t)) B).toEuclideanLin := by
  simp only [toEuclideanLin_cfc_mul_mul_cfc_add hA.isHermitian hB.isHermitian]
  exact convexOn_map_heinz N (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB) X.toEuclideanLin c

/-- **The minimum of the Heinz sums** for matrices: for positive semidefinite `A`, `B` and every
`X`, the function `t ↦ N (A^(c+t) X B^(c-t) + A^(c-t) X B^(c+t))` on `[-c, c]` is minimal at
`t = 0`. -/
theorem isMinOn_mat_heinz
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) (c : ℝ) :
    IsMinOn (fun t ↦
      N (cfc (fun x : ℝ ↦ x ^ (c + t)) A * X * cfc (fun x : ℝ ↦ x ^ (c - t)) B +
        cfc (fun x : ℝ ↦ x ^ (c - t)) A * X * cfc (fun x : ℝ ↦ x ^ (c + t)) B).toEuclideanLin)
      (Set.Icc (-c) c) 0 := by
  simp only [toEuclideanLin_cfc_mul_mul_cfc_add hA.isHermitian hB.isHermitian]
  exact isMinOn_map_heinz N (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB) X.toEuclideanLin c

/-- **The Heinz inequality** for matrices: for positive semidefinite `A`, `B`, every `X` and
`t ∈ [0, 1]`, `N (A^t X B^(1-t) + A^(1-t) X B^t) ≤ N (A X + X B)` for every unitarily invariant
seminorm `N` on the Euclidean linear maps, the powers being `cfc (· ^ t)`. -/
theorem mat_heinz_le
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    N (cfc (fun x : ℝ ↦ x ^ t) A * X * cfc (fun x : ℝ ↦ x ^ (1 - t)) B +
        cfc (fun x : ℝ ↦ x ^ (1 - t)) A * X * cfc (fun x : ℝ ↦ x ^ t) B).toEuclideanLin ≤
      N (A * X + X * B).toEuclideanLin := by
  simp only [toEuclideanLin_cfc_mul_mul_cfc_add hA.isHermitian hB.isHermitian,
    LinearEquiv.map_add, Matrix.toLpLin_mul_same]
  exact map_heinz_le N (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB) X.toEuclideanLin ht

/-- **The Bhatia–Davis inequality** for positive semidefinite matrices `A`, `B` and rectangular
`X`, obtained from the Heinz inequality at `t = 1 / 2`. -/
theorem two_mul_mat_cfc_rpow_mul_cfc_rpow_le
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) :
    2 * N (cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) A * X *
      cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) B).toEuclideanLin ≤ N (A * X + X * B).toEuclideanLin := by
  have h := N.mat_heinz_le hA hB X (t := 1 / 2) (by constructor <;> norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, LinearEquiv.map_add, ← two_smul 𝕜,
    map_smul_eq_mul, RCLike.norm_ofNat] at h
  exact h

end Matrix

end Heinz

end TauCeti.UnitarilyInvariantSeminorm
