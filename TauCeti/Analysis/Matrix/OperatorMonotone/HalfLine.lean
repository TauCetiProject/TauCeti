/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.OperatorJensen
import TauCeti.Analysis.Matrix.OperatorMonotone.Continuity
import TauCeti.Analysis.Matrix.Order

/-!
# Operator monotone versus operator concave on a half-line

Let `I` be an upper set of `ℝ`, that is a half-line `[a, ∞)` or `(a, ∞)` (or `ℝ` itself). A
function `f` that is operator monotone on `I` is operator concave there, and a function bounded
below on `I` that is operator concave there is operator monotone there. So for functions bounded
below on `I`, in particular for nonnegative ones on `[0, ∞)`, the two notions agree.

Both directions need `I` to be an upper set: on `(-∞, 0)` the function `t ↦ -t⁻¹` is operator
monotone but strictly convex, and on `(-∞, 0]` the function `t ↦ -t` is operator concave and
nonnegative but decreasing. The converse also needs the lower bound: `t ↦ -t` is operator concave
on `[0, ∞)` but decreasing.

## Main results

* `TauCeti.IsOperatorMonotoneOn.isOperatorConcaveOn`: operator monotone implies operator concave
  on an upper set `I`.
* `TauCeti.IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le_cfc`: an operator monotone
  function `f` on an upper set `I ∋ 0` with `f 0 ≥ 0` satisfies `Kᴴ f(A) K ≤ f(Kᴴ A K)` for every
  contraction `K` and every Hermitian `A` with spectrum in `I`.
* `TauCeti.IsMatrixConvexOn.isMatrixMonotoneOn_of_bddBelow`: at a fixed matrix order `d`, if `-f`
  is matrix convex and `f` is bounded below on an upper set `I`, then `f` is matrix monotone there.
* `TauCeti.IsOperatorConcaveOn.isOperatorMonotoneOn`: operator concave implies operator monotone
  on an upper set `I`, for `f` bounded below there.
* `TauCeti.isOperatorMonotoneOn_iff_isOperatorConcaveOn`: the equivalence, for `f` bounded below
  on an upper set `I`.

## The argument

Monotone implies concave. By Davis's isometry criterion
(`TauCeti.isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le`) it suffices to show
`Vᴴ f(A) V ≤ f(Vᴴ A V)` for an isometry `V` and Hermitian `A` with spectrum in `I`. Let `c ∈ I` be
the least eigenvalue of `A` and `X = Vᴴ A V ≥ c`. Let `P = V Vᴴ`, `Q = 1 - P`, and for `s ≠ 0` let
`R = s P - s⁻¹ Q` and `B = A + Rᴴ (A - c) R ≥ A`. Then `B V = V ((1 + s²) (X - c) + c)`, so `B` maps
the range of `V` into itself, and the functional calculus preserves this intertwining:
`Vᴴ f(A) V ≤ Vᴴ f(B) V = f((1 + s²) (X - c) + c)`. Let `s → 0`: `f` is continuous on the interior
of `I` (`TauCeti.IsMatrixMonotoneOn.continuousAt`), which contains every eigenvalue of `X` above
`c`, and the perturbation fixes the eigenvalue `c`, so no continuity at `c` is needed.

Concave implies monotone. For `A ≤ B` with spectra in `I` and `0 < λ < 1`, write
`B = λ A + (1 - λ) C` with `C = A + (1 - λ)⁻¹ (B - A) ≥ A`, whose spectrum lies in `I` since `I` is
an upper set. If `f ≥ b` on `I`, concavity gives `λ f(A) + (1 - λ) b I ≤ f(B)`. Letting `λ → 1`
gives `f(A) ≤ f(B)` without continuity. The matrix order is fixed throughout.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.2.5, p. 120.
* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer (2019), Theorem 10.2, p. 108, and Theorem 10.8, p. 110.
-/

public section

open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder

namespace TauCeti

variable {f : ℝ → ℝ} {I : Set ℝ} {n : Type*} [Fintype n] [DecidableEq n]

/-- The compression inequality up to a perturbation. Let `f` be operator monotone on an upper set
`I`, let `A` be Hermitian with spectrum in `I` and `c ≤ A` for some `c ∈ I`, let `V` be an
isometry and `s ≠ 0`. For the compression `X = Vᴴ A V`, `Vᴴ f(A) V ≤ f((1 + s²) (X - c) + c)`. -/
private theorem IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le_cfc_smul_add
    (hf : IsOperatorMonotoneOn f I) (hI : IsUpperSet I) {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I) {c : ℝ} (hcI : c ∈ I)
    (hcA : algebraMap ℝ (Matrix m m ℂ) c ≤ A) {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {s : ℝ}
    (hs : s ≠ 0) :
    Vᴴ * cfc f A * V ≤ cfc f ((1 + s ^ 2) • (Vᴴ * A * V - algebraMap ℝ (Matrix n n ℂ) c) +
      algebraMap ℝ (Matrix n n ℂ) c) := by
  set X := Vᴴ * A * V
  have hX : X.IsHermitian := isHermitian_conjTranspose_mul_mul V hA
  have hVc : Vᴴ * algebraMap ℝ (Matrix m m ℂ) c * V = algebraMap ℝ (Matrix n n ℂ) c := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, hV]
  -- Compare with `B + c ≥ A`, which maps the range of `V` into itself.
  obtain ⟨B, hAB, hBV⟩ := V.exists_le_mul_eq_mul_smul (sub_nonneg.2 hcA) hV hs
  have hAB' : A ≤ B + algebraMap ℝ (Matrix m m ℂ) c := sub_le_iff_le_add.1 hAB
  have hB : (B + algebraMap ℝ (Matrix m m ℂ) c).IsHermitian :=
    ((sub_nonneg.2 hcA).trans hAB).isSelfAdjoint.isHermitian.add
      (IsSelfAdjoint.algebraMap _ (.all c)).isHermitian
  have hBI := hB.spectrum_subset_of_algebraMap_le hI hcI (hcA.trans hAB')
  have hZh : ((1 + s ^ 2) • (X - algebraMap ℝ (Matrix n n ℂ) c) +
      algebraMap ℝ (Matrix n n ℂ) c).IsHermitian :=
    ((hX.sub (IsSelfAdjoint.algebraMap _ (.all c)).isHermitian).smul (.all _)).add
      (IsSelfAdjoint.algebraMap _ (.all c)).isHermitian
  have hBV' : (B + algebraMap ℝ (Matrix m m ℂ) c) * V = V * ((1 + s ^ 2) •
      (X - algebraMap ℝ (Matrix n n ℂ) c) + algebraMap ℝ (Matrix n n ℂ) c) := by
    rw [Matrix.add_mul, hBV, Matrix.mul_sub, Matrix.sub_mul, hVc, Matrix.mul_add]
    simp [X, Algebra.algebraMap_eq_smul_one]
  calc Vᴴ * cfc f A * V ≤ Vᴴ * cfc f (B + algebraMap ℝ (Matrix m m ℂ) c) * V :=
        V.conjTranspose_mul_mul_le_conjTranspose_mul_mul (hf.cfc_le_cfc hAI hBI hAB')
    _ = _ := by
      rw [Matrix.mul_assoc, hB.cfc_mul_eq_mul_cfc hZh hBV' f, ← Matrix.mul_assoc, hV,
        Matrix.one_mul]

/-- **Operator monotone implies operator concave on a half-line.** A function that is
operator monotone on an upper set `I` of `ℝ`, such as `[a, ∞)` or `(a, ∞)`, is operator concave
on `I`. -/
theorem IsOperatorMonotoneOn.isOperatorConcaveOn (hf : IsOperatorMonotoneOn f I)
    (hI : IsUpperSet I) : IsOperatorConcaveOn f I := by
  rw [isOperatorConcaveOn_iff, isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le]
  intro m n _ _ _ _ A hA hAI V hV
  simp only [cfc_neg, Matrix.mul_neg, Matrix.neg_mul, neg_le_neg_iff]
  cases isEmpty_or_nonempty n
  · exact le_of_eq (Subsingleton.elim _ _)
  cases isEmpty_or_nonempty m
  · -- an isometry out of a nonempty index type has a nonempty target
    have h1 : (1 : Matrix n n ℂ) = 0 := by
      rw [← hV]
      ext i j
      simp [Matrix.mul_apply]
    exact absurd h1 one_ne_zero
  obtain ⟨c, hcI, hcA⟩ := hA.exists_mem_algebraMap_le hAI
  set X := Vᴴ * A * V
  have hX : X.IsHermitian := isHermitian_conjTranspose_mul_mul V hA
  have hcX : algebraMap ℝ (Matrix n n ℂ) c ≤ X := by
    have h := V.conjTranspose_mul_mul_le_conjTranspose_mul_mul hcA
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, hV] using h
  -- the perturbations `(1 + s²) • (X - c) + c` are functions of `X` that tend to `X` as `s → 0`
  have hZ (s : ℝ) : cfc (fun x ↦ f ((1 + s ^ 2) * (x - c) + c)) X =
      cfc f ((1 + s ^ 2) • (X - algebraMap ℝ (Matrix n n ℂ) c) +
        algebraMap ℝ (Matrix n n ℂ) c) := by
    rw [cfc_comp' f (fun x ↦ (1 + s ^ 2) * (x - c) + c) X
      ((X.finite_real_spectrum.image _).continuousOn _), cfc_add .., cfc_const_mul .., cfc_sub ..,
      cfc_id' .., cfc_const ..]
  have hlim : Tendsto (fun s ↦ cfc (fun x ↦ f ((1 + s ^ 2) * (x - c) + c)) X) (𝓝[≠] 0)
      (𝓝 (cfc f X)) := by
    refine tendsto_cfc_fun_of_finite_spectrum X.finite_real_spectrum fun x hx ↦ ?_
    rcases ((algebraMap_le_iff_le_spectrum hX.isSelfAdjoint).1 hcX x hx).eq_or_lt with rfl | hcx
    · simp
    have hcont : Tendsto (fun s : ℝ ↦ (1 + s ^ 2) * (x - c) + c) (𝓝 0) (𝓝 x) := by
      have h : Continuous fun s : ℝ ↦ (1 + s ^ 2) * (x - c) + c := by fun_prop
      simpa using h.tendsto 0
    exact ((hf.isMatrixMonotoneOn 2).continuousAt le_rfl
      (mem_of_superset (Ioi_mem_nhds hcx) fun y hy ↦ hI (le_of_lt hy) hcI)).tendsto.comp
        (hcont.mono_left nhdsWithin_le_nhds)
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  rw [hZ]
  exact hf.conjTranspose_mul_cfc_mul_le_cfc_smul_add hI hA hAI hcI hcA hV hs

/-- **The contraction inequality for operator monotone functions.** An operator monotone function
`f` on an upper set `I` of `ℝ` containing `0`, with `f 0 ≥ 0`, satisfies `Kᴴ f(A) K ≤ f(Kᴴ A K)`
for every rectangular contraction `K` (`Kᴴ K ≤ 1`) and every Hermitian `A` with spectrum in
`I`. -/
theorem IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le_cfc
    (hf : IsOperatorMonotoneOn f I) (hI : IsUpperSet I) (h0 : 0 ∈ I) (hf0 : 0 ≤ f 0)
    {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (hAI : spectrum ℝ A ⊆ I) {K : Matrix m n ℂ} (hK : Kᴴ * K ≤ 1) :
    Kᴴ * cfc f A * K ≤ cfc f (Kᴴ * A * K) :=
  (hf.isOperatorConcaveOn hI).conjTranspose_mul_cfc_mul_le_cfc_of_conjTranspose_mul_self_le_one
    h0 hf0 hA hAI hK

/-- **Matrix concave implies matrix monotone of the same order on a half-line.** If `f` is
bounded below on an upper set `I` of `ℝ` and `-f` is matrix convex of order `d` there, then `f` is
matrix monotone of order `d` on `I`. -/
theorem IsMatrixConvexOn.isMatrixMonotoneOn_of_bddBelow {d : ℕ}
    (hf : IsMatrixConvexOn d (fun x ↦ -f x) I) (hI : IsUpperSet I) (hbdd : BddBelow (f '' I)) :
    IsMatrixMonotoneOn d f I := by
  obtain ⟨b, hb⟩ := hbdd
  refine isMatrixMonotoneOn_iff.2 ?_
  intro A B hA hB hAI _ hAB
  cases isEmpty_or_nonempty (Fin d)
  · exact le_of_eq (Subsingleton.elim _ _)
  obtain ⟨c, hcI, hcA⟩ := hA.exists_mem_algebraMap_le hAI
  -- The lower bound contributes a term that vanishes as `λ → 1`.
  have key : ∀ l ∈ Ioo (0 : ℝ) 1,
      l • cfc f A + (1 - l) • algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b ≤ cfc f B := by
    intro l hl
    set C := A + (1 - l)⁻¹ • (B - A)
    have hl1 : 1 - l ≠ 0 := (sub_pos.2 hl.2).ne'
    have hAC : A ≤ C :=
      le_add_of_nonneg_right (smul_nonneg (inv_nonneg.mpr (sub_pos.2 hl.2).le) (sub_nonneg.2 hAB))
    have hC : C.IsHermitian := hA.add ((hB.sub hA).smul (.all _))
    have hCI : spectrum ℝ C ⊆ I := hC.spectrum_subset_of_algebraMap_le hI hcI (hcA.trans hAC)
    have hconc := hf.cfc_one_sub_smul_add_smul_le hA hC hAI hCI
      (t := 1 - l) ⟨(sub_pos.2 hl.2).le, by linarith [hl.1]⟩
    simp only [cfc_neg, smul_neg, ← neg_add, neg_le_neg_iff] at hconc
    have hlB : (1 - (1 - l)) • A + (1 - l) • C = B := by
      rw [smul_add, smul_inv_smul₀ hl1]
      module
    rw [hlB, sub_sub_cancel] at hconc
    have hbound : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b ≤ cfc f C :=
      algebraMap_le_cfc f b C (fun t ht ↦ hb ⟨t, hCI ht, rfl⟩)
        (C.finite_real_spectrum.continuousOn _) hC.isSelfAdjoint
    refine le_trans (add_le_add le_rfl ?_) hconc
    exact smul_le_smul_of_nonneg_left hbound (sub_pos.2 hl.2).le
  have hlimA : Tendsto (fun l : ℝ ↦
      l • cfc f A + (1 - l) • algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b)
      (𝓝[<] 1) (𝓝 (cfc f A)) := by
    simpa using (((tendsto_id (x := 𝓝 (1 : ℝ))).smul_const (cfc f A)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).smul_const
        (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b))).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlimA
    (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) key)

/-- **Operator concave implies operator monotone on a half-line.** A function that is
bounded below and operator concave on an upper set `I` of `ℝ` is operator monotone on `I`. -/
theorem IsOperatorConcaveOn.isOperatorMonotoneOn (hf : IsOperatorConcaveOn f I)
    (hI : IsUpperSet I) (hbdd : BddBelow (f '' I)) :
    IsOperatorMonotoneOn f I :=
  isOperatorMonotoneOn_iff.2 fun d ↦
    ((isOperatorConcaveOn_iff.1 hf).isMatrixConvexOn d).isMatrixMonotoneOn_of_bddBelow hI hbdd

/-- **Operator monotone equals operator concave on a half-line** for functions bounded below:
on an upper set `I` of `ℝ`, such as `[0, ∞)`, a function `f` bounded below on `I` is operator
monotone on `I` if and only if it is operator concave on `I`. -/
theorem isOperatorMonotoneOn_iff_isOperatorConcaveOn (hI : IsUpperSet I)
    (hbdd : BddBelow (f '' I)) :
    IsOperatorMonotoneOn f I ↔ IsOperatorConcaveOn f I :=
  ⟨fun hf ↦ hf.isOperatorConcaveOn hI, fun hf ↦ hf.isOperatorMonotoneOn hI hbdd⟩

end TauCeti
