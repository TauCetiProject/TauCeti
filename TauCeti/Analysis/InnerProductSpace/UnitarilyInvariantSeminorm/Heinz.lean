/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.InnerProductSpace.BlockSum
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Kittaneh
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# The Bhatia–Davis and Heinz inequalities

For a unitarily invariant seminorm `N` on the operators of a finite-dimensional inner product
space, symmetric `P`, `Q` and every `X`, the **Bhatia–Davis inequality**
`2 N (P X Q) ≤ N (P² X + X Q²)` holds. For `P = Q` and symmetric `X` it is Kittaneh's lemma applied
to the symmetric product `P · (X P)`, whose real part `(X P · P + P · P X) / 2` is the right side.
The general case passes to `E × E`: the Hermitian dilation `(u, v) ↦ (X v, X† u)` of `X` is
symmetric, conjugating it by the block sum `P ⊕ Q` gives the dilation of `P X Q`, and its
anticommutator with `(P ⊕ Q)²` is the dilation of `P² X + X Q²`. The dilation of `M` has the
singular values of `M ⊕ M`, so its Ky Fan `2k`-sum is twice the Ky Fan `k`-sum of `M`, and the
Ky Fan dominance theorem transfers the inequality from the Ky Fan norms to `N`.

The **Heinz inequality** `N (A^t X B^(1-t) + A^(1-t) X B^t) ≤ N (A X + X B)` for positive `A`, `B`
and `t ∈ [0, 1]` follows. Write `g t` for the left side. The Bhatia–Davis inequality for the factors
`A^((t-s)/2)`, `B^((t-s)/2)` gives the midpoint inequality `2 g ((s + t)/2) ≤ g s + g t`, and
`g (1 - t) = g t`. With `M` the supremum of `g` on `[0, 1]` (finite, since the powers `A^s` are
uniformly bounded), every `g s` is at most `(g 0 + M) / 2`, so `M ≤ g 0 = N (A X + X B)`. No
continuity of `g` is needed.

## Main results

* `TauCeti.UnitarilyInvariantSeminorm.two_mul_map_comp_comp_le`: the Bhatia–Davis inequality.
* `TauCeti.UnitarilyInvariantSeminorm.map_heinz_le`: the Heinz inequality for operators, the
  powers taken in `LinearMap.IsSymmetric.cfc`.
* `TauCeti.UnitarilyInvariantSeminorm.mat_heinz_le`: the Heinz inequality for matrices, the powers
  taken in Mathlib's `cfc`. At `t = 1 / 2` it is the Bhatia–Davis inequality
  `2 N (A^(1/2) X B^(1/2)) ≤ N (A X + X B)` for positive semidefinite `A`, `B`.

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

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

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

/-- The Hermitian dilation `(u, v) ↦ (M v, M† u)` of `M` on `E × E`. -/
private noncomputable def dilation (M : E →ₗ[𝕜] E) :
    WithLp 2 (E × E) →ₗ[𝕜] WithLp 2 (E × E) :=
  ((M ∘ₗ LinearMap.snd 𝕜 E E).prod (adjoint M ∘ₗ LinearMap.fst 𝕜 E E)).withLpMap 2

private theorem dilation_apply (M : E →ₗ[𝕜] E) (x : WithLp 2 (E × E)) :
    dilation M x = WithLp.toLp 2 (M (WithLp.ofLp x).2, adjoint M (WithLp.ofLp x).1) := by
  rw [dilation, LinearMap.coe_withLpMap]
  rfl

private theorem isSymmetric_dilation (M : E →ₗ[𝕜] E) : (dilation M).IsSymmetric := fun x y ↦ by
  rw [dilation_apply, dilation_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right, add_comm]

omit [FiniteDimensional 𝕜 E] in
/-- The block sum `(u, v) ↦ (P u, Q v)`. -/
private theorem prodMap_withLpMap_apply (P Q : E →ₗ[𝕜] E) (x : WithLp 2 (E × E)) :
    (P.prodMap Q).withLpMap 2 x = WithLp.toLp 2 (P (WithLp.ofLp x).1, Q (WithLp.ofLp x).2) := by
  rw [LinearMap.coe_withLpMap]
  rfl

/-- The dilation of `M` has the singular values of `M ⊕ M`. -/
private theorem singularValues_dilation (M : E →ₗ[𝕜] E) :
    (dilation M).singularValues = ((M.prodMap M).withLpMap 2).singularValues := by
  have hnorm (x : WithLp 2 (E × E)) :
      ‖dilation M x‖ = ‖((adjoint M).prodMap M).withLpMap 2 x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, dilation_apply, prodMap_withLpMap_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    ring
  rw [LinearMap.singularValues_eq_of_norm_apply_eq hnorm]
  refine Finsupp.eq_of_antitone_of_ncard_eq (LinearMap.singularValues_antitone _)
    (LinearMap.singularValues_antitone _) fun s _ ↦ ?_
  rw [LinearMap.ncard_ofPred_singularValues_prodMap_withLpMap,
    LinearMap.ncard_ofPred_singularValues_prodMap_withLpMap, LinearMap.singularValues_adjoint]

/-- The Ky Fan sums of the dilation: `K₂ₖ(dilation M) = 2 Kₖ(M)`. -/
private theorem kyFanSum_dilation (M : E →ₗ[𝕜] E) (k : ℕ) :
    (dilation M).kyFanSum (2 * k) = 2 * M.kyFanSum k := by
  rw [LinearMap.kyFanSum_def, singularValues_dilation, ← LinearMap.kyFanSum_def,
    LinearMap.kyFanSum_prodMap_withLpMap_self]

/-- Conjugating the dilation of `X` by the block sum of symmetric `P` and `Q`. -/
private theorem comp_dilation_comp {P Q : E →ₗ[𝕜] E} (hP : P.IsSymmetric) (hQ : Q.IsSymmetric)
    (X : E →ₗ[𝕜] E) :
    (P.prodMap Q).withLpMap 2 ∘ₗ dilation X ∘ₗ (P.prodMap Q).withLpMap 2 =
      dilation (P ∘ₗ X ∘ₗ Q) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  ext x
  simp [dilation_apply, LinearMap.adjoint_comp, hP.adjoint_eq, hQ.adjoint_eq]

/-- The anticommutator of the dilation of `X` with the square of the block sum. -/
private theorem comp_dilation_add_dilation_comp {P Q : E →ₗ[𝕜] E} (hP : P.IsSymmetric)
    (hQ : Q.IsSymmetric) (X : E →ₗ[𝕜] E) :
    (P.prodMap Q).withLpMap 2 ∘ₗ (P.prodMap Q).withLpMap 2 ∘ₗ dilation X +
        dilation X ∘ₗ (P.prodMap Q).withLpMap 2 ∘ₗ (P.prodMap Q).withLpMap 2 =
      dilation (P ∘ₗ P ∘ₗ X + X ∘ₗ Q ∘ₗ Q) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  ext x
  simp [dilation_apply, LinearMap.adjoint_comp, hP.adjoint_eq, hQ.adjoint_eq,
    ← WithLp.toLp_add, add_comm]

/-- **The Bhatia–Davis inequality** for symmetric factors: for symmetric `P`, `Q` and every `X`,
`2 N (P X Q) ≤ N (P² X + X Q²)` in every unitarily invariant seminorm `N`. -/
theorem two_mul_map_comp_comp_le (N : UnitarilyInvariantSeminorm 𝕜 E E) {P Q : E →ₗ[𝕜] E}
    (hP : P.IsSymmetric) (hQ : Q.IsSymmetric) (X : E →ₗ[𝕜] E) :
    2 * N (P ∘ₗ X ∘ₗ Q) ≤ N (P ∘ₗ P ∘ₗ X + X ∘ₗ Q ∘ₗ Q) := by
  have hPQ : ((P.prodMap Q).withLpMap 2).IsSymmetric := fun x y ↦ by
    rw [prodMap_withLpMap_apply, prodMap_withLpMap_apply, WithLp.prod_inner_apply,
      WithLp.prod_inner_apply]
    rw [hP, hQ]
  have hk (k : ℕ) :
      ((2 : 𝕜) • (P ∘ₗ X ∘ₗ Q)).kyFanSum k ≤ (P ∘ₗ P ∘ₗ X + X ∘ₗ Q ∘ₗ Q).kyFanSum k := by
    have h := two_mul_map_comp_comp_le_of_isSymmetric (kyFan 𝕜 _ _ (2 * k)) hPQ
      (isSymmetric_dilation X)
    rw [kyFan_apply, kyFan_apply, comp_dilation_comp hP hQ, ← LinearMap.comp_assoc,
      comp_dilation_add_dilation_comp hP hQ, kyFanSum_dilation, kyFanSum_dilation] at h
    rw [LinearMap.kyFanSum_smul, RCLike.norm_ofNat]
    simp only [LinearMap.comp_assoc] at h
    linarith
  have h := N.map_le_of_kyFanSum_le hk
  rwa [map_smul_eq_mul, RCLike.norm_ofNat] at h

/-! ### The Heinz inequality -/

section Heinz

variable {A B : E →ₗ[𝕜] E}

/-- Powers of a positive operator add: `A^a A^b = A^(a + b)` for `a, b ≥ 0`. -/
private theorem cfc_rpow_mul_cfc_rpow (hA : A.IsPositive) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    hA.isSymmetric.cfc (· ^ a) * hA.isSymmetric.cfc (· ^ b) =
      hA.isSymmetric.cfc (· ^ (a + b)) := by
  rw [← LinearMap.IsSymmetric.cfc_mul]
  refine hA.isSymmetric.cfc_congr fun μ hμ ↦ ?_
  have hμ0 : 0 ≤ μ := eigenvalue_nonneg_of_nonneg hμ hA.re_inner_nonneg_right
  rcases eq_or_ne (a + b) 0 with hab | hab
  · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg ha hb).1 hab
    simp
  · exact (Real.rpow_add' hμ0 hab).symm

/-- The powers `A^s`, `s ∈ [0, 1]`, of a positive operator are uniformly bounded. -/
private theorem exists_norm_cfc_rpow_apply_le (hA : A.IsPositive) :
    ∃ c, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖hA.isSymmetric.cfc (· ^ s) x‖ ≤ c * ‖x‖ := by
  have := FiniteDimensional.completeSpace 𝕜 E
  refine ⟨1 + ‖LinearMap.toContinuousLinearMap A‖, fun s hs x ↦
    hA.isSymmetric.norm_cfc_apply_le _ (fun μ hμ ↦ ?_) x⟩
  have hμ0 : 0 ≤ μ := eigenvalue_nonneg_of_nonneg hμ hA.re_inner_nonneg_right
  -- An eigenvalue is bounded by the operator norm.
  have hμA : μ ≤ ‖LinearMap.toContinuousLinearMap A‖ := by
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    have hAv : A v = (μ : 𝕜) • v := Module.End.mem_eigenspace_iff.1 hv
    have h := (LinearMap.toContinuousLinearMap A).le_opNorm v
    rw [LinearMap.coe_toContinuousLinearMap', hAv, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg hμ0] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.2 hv0)
  rw [abs_of_nonneg (Real.rpow_nonneg hμ0 s)]
  rcases le_total μ 1 with h1 | h1
  · linarith [Real.rpow_le_one hμ0 h1 hs.1, norm_nonneg (LinearMap.toContinuousLinearMap A)]
  · have h := Real.rpow_le_rpow_of_exponent_le h1 hs.2
    rw [Real.rpow_one] at h
    linarith

/-- The Heinz mean `A^t X B^(1-t) + A^(1-t) X B^t` of positive `A`, `B`. -/
private noncomputable abbrev heinzMean (hA : A.IsPositive) (hB : B.IsPositive) (X : E →ₗ[𝕜] E)
    (t : ℝ) : E →ₗ[𝕜] E :=
  hA.isSymmetric.cfc (· ^ t) * X * hB.isSymmetric.cfc (· ^ (1 - t)) +
    hA.isSymmetric.cfc (· ^ (1 - t)) * X * hB.isSymmetric.cfc (· ^ t)

/-- **Midpoint convexity of the Heinz means**: for `0 ≤ s ≤ t ≤ 1`,
`2 N (H_{(s+t)/2}) ≤ N (H_s) + N (H_t)`. It is the Bhatia–Davis inequality for the factors
`A^((t-s)/2)`, `B^((t-s)/2)` and the middle factor `A^s X B^(1-t) + A^(1-t) X B^s`. -/
private theorem two_mul_map_heinzMean_le (N : UnitarilyInvariantSeminorm 𝕜 E E)
    (hA : A.IsPositive) (hB : B.IsPositive) (X : E →ₗ[𝕜] E) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1) :
    2 * N (heinzMean hA hB X ((s + t) / 2)) ≤
      N (heinzMean hA hB X s) + N (heinzMean hA hB X t) := by
  set d := (t - s) / 2
  have hd : 0 ≤ d := by simp only [d]; linarith
  set pA := fun a : ℝ ↦ hA.isSymmetric.cfc (· ^ a)
  set pB := fun a : ℝ ↦ hB.isSymmetric.cfc (· ^ a)
  -- The Bhatia–Davis inequality, with compositions written as products in `Module.End`.
  have h : 2 * N (pA d * ((pA s * X * pB (1 - t) + pA (1 - t) * X * pB s) * pB d)) ≤
      N (pA d * (pA d * (pA s * X * pB (1 - t) + pA (1 - t) * X * pB s)) +
        (pA s * X * pB (1 - t) + pA (1 - t) * X * pB s) * (pB d * pB d)) :=
    two_mul_map_comp_comp_le N (hA.isSymmetric.isSymmetric_cfc (· ^ d))
      (hB.isSymmetric.isSymmetric_cfc (· ^ d)) (pA s * X * pB (1 - t) + pA (1 - t) * X * pB s)
  have hA' (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : pA a * pA b = pA (a + b) :=
    cfc_rpow_mul_cfc_rpow hA ha hb
  have hB' (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : pB a * pB b = pB (a + b) :=
    cfc_rpow_mul_cfc_rpow hB ha hb
  have h1t : 0 ≤ 1 - t := by linarith
  have e1 : pA d * ((pA s * X * pB (1 - t) + pA (1 - t) * X * pB s) * pB d) =
      heinzMean hA hB X ((s + t) / 2) := by
    calc _ = (pA d * pA s) * X * (pB (1 - t) * pB d) +
          (pA d * pA (1 - t)) * X * (pB s * pB d) := by noncomm_ring
      _ = pA (d + s) * X * pB (1 - t + d) + pA (d + (1 - t)) * X * pB (s + d) := by
          rw [hA' _ _ hd hs, hB' _ _ h1t hd, hA' _ _ hd h1t, hB' _ _ hs hd]
      _ = _ := by
          have e₁ : d + s = (s + t) / 2 := by ring
          have e₂ : 1 - t + d = 1 - (s + t) / 2 := by ring
          have e₃ : d + (1 - t) = 1 - (s + t) / 2 := by ring
          have e₄ : s + d = (s + t) / 2 := by ring
          rw [e₁, e₂, e₃, e₄]
  have e2 : pA d * (pA d * (pA s * X * pB (1 - t) + pA (1 - t) * X * pB s)) +
      (pA s * X * pB (1 - t) + pA (1 - t) * X * pB s) * (pB d * pB d) =
      heinzMean hA hB X t + heinzMean hA hB X s := by
    calc _ = (pA d * pA d * pA s) * X * pB (1 - t) + (pA d * pA d * pA (1 - t)) * X * pB s +
          (pA s * X * (pB (1 - t) * pB d * pB d) + pA (1 - t) * X * (pB s * pB d * pB d)) := by
          noncomm_ring
      _ = pA (d + d + s) * X * pB (1 - t) + pA (d + d + (1 - t)) * X * pB s +
          (pA s * X * pB (1 - t + d + d) + pA (1 - t) * X * pB (s + d + d)) := by
          rw [hA' _ _ hd hd, hA' _ _ (by linarith) hs, hA' _ _ (by linarith) h1t,
            hB' _ _ h1t hd, hB' _ _ (by linarith) hd, hB' _ _ hs hd, hB' _ _ (by linarith) hd]
      _ = _ := by
          have e₁ : d + d + s = t := by ring
          have e₂ : d + d + (1 - t) = 1 - s := by ring
          have e₃ : 1 - t + d + d = 1 - s := by ring
          have e₄ : s + d + d = t := by ring
          rw [e₁, e₂, e₃, e₄, heinzMean, heinzMean]
          abel
  rw [e1, e2] at h
  exact h.trans ((map_add_le_add N _ _).trans_eq (add_comm _ _))

/-- The Heinz means are bounded on `[0, 1]`. -/
private theorem bddAbove_map_heinzMean (N : UnitarilyInvariantSeminorm 𝕜 E E)
    (hA : A.IsPositive) (hB : B.IsPositive) (X : E →ₗ[𝕜] E) :
    BddAbove ((fun s ↦ N (heinzMean hA hB X s)) '' Set.Icc 0 1) := by
  obtain ⟨cA, hcA⟩ := exists_norm_cfc_rpow_apply_le hA
  obtain ⟨cB, hcB⟩ := exists_norm_cfc_rpow_apply_le hB
  -- Each term `A^a X B^b` is bounded by `|cA| |cB| N X`.
  have hterm {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
      N (hA.isSymmetric.cfc (· ^ a) * X * hB.isSymmetric.cfc (· ^ b)) ≤ |cA| * (|cB| * N X) := by
    refine (N.map_comp_le_left _ _ fun y ↦ (hcA a ha y).trans ?_).trans
      (mul_le_mul_of_nonneg_left ((N.map_comp_le_right _ _ fun y ↦ (hcB b hb y).trans ?_))
        (abs_nonneg cA))
    · exact mul_le_mul_of_nonneg_right (le_abs_self cA) (norm_nonneg y)
    · exact mul_le_mul_of_nonneg_right (le_abs_self cB) (norm_nonneg y)
  refine ⟨2 * (|cA| * (|cB| * N X)), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact (map_add_le_add N _ _).trans (by linarith [hterm hs hs', hterm hs' hs])

/-- **The Heinz inequality** for operators: for positive `A`, `B`, every `X` and `t ∈ [0, 1]`,
`N (A^t X B^(1-t) + A^(1-t) X B^t) ≤ N (A X + X B)` in every unitarily invariant seminorm `N`,
the powers being taken in the functional calculus of `A` and `B`. -/
theorem map_heinz_le (N : UnitarilyInvariantSeminorm 𝕜 E E) (hA : A.IsPositive)
    (hB : B.IsPositive) (X : E →ₗ[𝕜] E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    N (hA.isSymmetric.cfc (· ^ t) ∘ₗ X ∘ₗ hB.isSymmetric.cfc (· ^ (1 - t)) +
        hA.isSymmetric.cfc (· ^ (1 - t)) ∘ₗ X ∘ₗ hB.isSymmetric.cfc (· ^ t)) ≤
      N (A ∘ₗ X + X ∘ₗ B) := by
  set g := fun s ↦ N (heinzMean hA hB X s)
  -- The Heinz means at `0` and `1` are `X B + A X`.
  have hg0 : g 0 = N (A ∘ₗ X + X ∘ₗ B) := by
    have h0 (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) : hT.cfc (· ^ (0 : ℝ)) = 1 := by
      simp only [Real.rpow_zero]
      exact hT.cfc_one
    have h1 (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) : hT.cfc (· ^ (1 - 0 : ℝ)) = T := by
      simp only [sub_zero, Real.rpow_one]
      exact hT.cfc_id'
    simp only [g, heinzMean, h0, h1, mul_one, one_mul, add_comm (X * B)]
    rfl
  have hsymm (s : ℝ) : g (1 - s) = g s := by
    simp only [g, heinzMean, sub_sub_cancel, add_comm]
  have hbdd := bddAbove_map_heinzMean N hA hB X
  set M := sSup (g '' Set.Icc 0 1)
  have hle {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : g s ≤ M := le_csSup hbdd ⟨s, hs, rfl⟩
  -- Every Heinz mean is at most the average of `g 0` and `M`.
  have hhalf {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) : 2 * g s ≤ g 0 + M := by
    have h : 2 * g ((0 + 2 * s) / 2) ≤ g 0 + g (2 * s) :=
      two_mul_map_heinzMean_le N hA hB X le_rfl (by linarith [hs.1]) (by linarith [hs.2])
    rw [zero_add, mul_div_cancel_left₀ s two_ne_zero] at h
    linarith [hle (s := 2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  have hall {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 2 * g s ≤ g 0 + M := by
    rcases le_total s (1 / 2) with h | h
    · exact hhalf ⟨hs.1, h⟩
    · rw [← hsymm]
      exact hhalf ⟨by linarith [hs.2], by linarith⟩
  have hM : M ≤ g 0 := by
    have : M ≤ (g 0 + M) / 2 :=
      csSup_le ⟨g 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ fun _ ⟨s, hs, hgs⟩ ↦ by
        rw [← hgs]
        linarith [hall hs]
    linarith
  exact (hle ht).trans (hM.trans_eq hg0)

open scoped ComplexOrder in
/-- **The Heinz inequality** for matrices: for positive semidefinite `A`, `B`, every `X` and
`t ∈ [0, 1]`, `N (A^t X B^(1-t) + A^(1-t) X B^t) ≤ N (A X + X B)` for every unitarily invariant
seminorm `N` on the Euclidean operators, the powers being `cfc (· ^ t)`. -/
theorem mat_heinz_le {n : Type*} [Fintype n] [DecidableEq n]
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix n n 𝕜) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    N (cfc (fun x : ℝ ↦ x ^ t) A * X * cfc (fun x : ℝ ↦ x ^ (1 - t)) B +
        cfc (fun x : ℝ ↦ x ^ (1 - t)) A * X * cfc (fun x : ℝ ↦ x ^ t) B).toEuclideanLin ≤
      N (A * X + X * B).toEuclideanLin := by
  have hmul (Y Z : Matrix n n 𝕜) :
      (Y * Z).toEuclideanLin = Y.toEuclideanLin ∘ₗ Z.toEuclideanLin :=
    Matrix.toLpLin_mul_same 2 Y Z
  rw [LinearEquiv.map_add, LinearEquiv.map_add, hmul, hmul, hmul, hmul, hmul, hmul,
    hA.isHermitian.toEuclideanLin_cfc, hA.isHermitian.toEuclideanLin_cfc,
    hB.isHermitian.toEuclideanLin_cfc, hB.isHermitian.toEuclideanLin_cfc, LinearMap.comp_assoc,
    LinearMap.comp_assoc]
  exact map_heinz_le N (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB) X.toEuclideanLin ht

end Heinz

end TauCeti.UnitarilyInvariantSeminorm
