/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.RadicalElem
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Radical
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Standard
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Covering the adelic unipotent radical by rational points

Let `V = (J, x)` be a framed hermitian space of signs `s` over a CM field `E`, of dimension `n`,
and let `X, Y ∈ M_n(E)` have columns in the lattice `Λ_V`, with `X* J X = 0`, `X* J Y = 0` and
`Y e + b X* J = 1` for some `e, b`: the columns of `Y` span `A^⊥` for the column span `A` of `X`.
Let `N_X = TauCeti.adelicUnipotentRadical s (x⁻¹ X)` be the adelic unipotent radical of `A`, read
in the frame. This file proves AdelicUnitaryGroupsAndAlgebraicModularForms §5.4 (a) for such a
cusp frame: every `u ∈ N_X` is `γ⁻¹ u'` with `γ ∈ Γ_V ∩ N_X`, `u'_∞` within `δ` of `1` and
`u'_f` in the principal level `K(M)`, when the columns of `X` and of `Y` are short.

## Main results

* `TauCeti.FramedHermitianSpace.exists_mem_rationalPoints_mul_mem_levelBox`: if the columns of
  `X` and of `Y` have lengths at most `r ≤ R`, a positive integer `N` lies in the different of
  `E`, `M ≠ 0` and `6 n³ [E : ℚ]² N M r R ≤ δ ≤ 1`, then for every `u ∈ N_X` there is a rational
  point `γ ∈ N_X` with `γ u` in `TauCeti.adelicUnitaryGroup.levelBox s δ K(M)`.
* `TauCeti.NumberField.exists_matrix_sub_mem_integralAdeles_norm_le`: effective approximation of
  adelic matrices by rational ones, entrywise.
* `TauCeti.FramedHermitianSpace.norm_archMatrixAt_sub_one_le_of_coe_eq_radicalElem` and
  `TauCeti.FramedHermitianSpace.mem_principalUnitaryLevel_of_coe_eq_radicalElem`: a radical
  element `Matrix.radicalElem J' (M (x⁻¹ Y C - x⁻¹ X D) (x⁻¹ X)*)` is close to `1` at an infinite
  place where `C`, `D` are small, and lies in `K(M)` at the finite places when `C`, `D` are
  integral.

## Implementation notes

The rational point is `Matrix.radicalElem J ((X Q - Y P) M X*)`, where `P`, `Q` approximate the
parameters given by `Matrix.exists_inv_mul_radicalElem_map_mul_mul_eq` at the infinite and at the
finite places.

## Attribution

Adapted from `New.Space.CuspFrame.radicalCovered` and `New.exists_isIntBounded_sub_map` in
`src/Lib/Adelic/AutomorphicForms/Cuspidality.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean). There the
hypotheses are packaged as a cusp frame (`New.Space.CuspFrame`) and the bound is
`δ / (M · cuspConst E n N)`; here they are stated separately, with the explicit constant.
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing Matrix.Norms.L2Operator nonZeroDivisors

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

namespace finiteAdelicUnitaryGroup

/-- An element of `G_f` whose matrix is `radicalElem 1 (M • T)` for an integral matrix `T` lies in
the principal level `K(M)`. -/
theorem mem_principalUnitaryLevel_of_coe_eq_radicalElem {g : finiteAdelicUnitaryGroup E ι}
    {M : ℕ} {T : Matrix ι ι 𝔸ᶠ[E]}
    (hT : ∀ i j, T i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hg : ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) = radicalElem 1 (M • T)) :
    g ∈ principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)}) := by
  let O := FiniteAdeleRing.integralAdeles (𝓞 E) E
  let T' : Matrix ι ι O := Matrix.of fun i j ↦ ⟨T i j, hT i j⟩
  have hmap : (radicalElem 1 (M • T')).map (O.val : O →+* 𝔸ᶠ[E]) = radicalElem 1 (M • T) := by
    rw [radicalElem_map _ fun a ↦ IsCMField.coe_star_integralAdeles a,
      Matrix.map_one _ (map_zero _) (map_one _)]
    congr 1
  refine mem_principalUnitaryLevel_of_sub_eq (M := radicalElem 1 (M • T') - 1) (fun i j ↦ ?_)
    (fun i j ↦ ?_)
  · rw [radicalElem_nsmul_sub_one, Matrix.smul_apply, nsmul_eq_mul,
      FiniteAdeleRing.completedIdeal_span_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [hg, ← hmap, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp

end finiteAdelicUnitaryGroup

namespace adelicUnitaryGroup

variable {s : ι → ℤˣ}

/-- An element of `G(s)` whose infinite matrix is `radicalElem diag(s) (M • T)` is within
`6 M t` of the identity at an infinite place `w` where `T` has norm at most `t`, if `M t ≤ 1`. -/
theorem norm_archMatrixAt_sub_one_le_of_coe_eq_radicalElem {z : adelicUnitaryGroup E s} {M : ℕ}
    {T : Matrix ι ι (InfiniteAdeleRing E)}
    (hz : (((z : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) =
      radicalElem (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) (M • T)))
    (w : InfinitePlace E) {t : ℝ} (hMt : M * t ≤ 1)
    (ht : ‖(T.map (infiniteAdeleToComplex E w) : Matrix ι ι ℂ)‖ ≤ t) :
    ‖archMatrixAt w z - 1‖ ≤ 6 * (M * t) := by
  have hz' : archMatrixAt w z = radicalElem (diagonal fun i ↦ ((s i : ℤ) : ℂ))
      (M • T.map (infiniteAdeleToComplex E w)) := by
    have : archMatrixAt w z = (((z : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 :
        Matrix ι ι (InfiniteAdeleRing E))).map (infiniteAdeleToComplex E w) := by
      ext i j
      simp
    rw [this, hz, radicalElem_map _ (infiniteAdeleToComplex_star w),
      diagonal_map (map_zero _)]
    congr 1
    · ext i j
      simp
    · ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, map_nsmul]
  have hD : ‖(diagonal fun i ↦ ((s i : ℤ) : ℂ) : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun i ↦ ?_
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  have ht0 : 0 ≤ t := (norm_nonneg _).trans ht
  have hM0 : (0 : ℝ) ≤ M * t := mul_nonneg (Nat.cast_nonneg _) ht0
  rw [hz']
  refine (norm_radicalElem_nsmul_sub_one_le hD ht M).trans ?_
  nlinarith

end adelicUnitaryGroup

namespace NumberField

/-- **Effective approximation of adelic matrices.** If a positive integer `N` lies in the different
of `E`, then for every matrix `z` over `E_∞` and every matrix `y` over `𝔸_f` there is a matrix `P`
over `E` with `y - P` integral and every entry of `z - P` of size at most `[E : ℚ]² N / 2` at every
infinite place. -/
theorem exists_matrix_sub_mem_integralAdeles_norm_le {m n : Type*} {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (z : Matrix m n (InfiniteAdeleRing E))
    (y : Matrix m n 𝔸ᶠ[E]) :
    ∃ P : Matrix m n E,
      (∀ i j, (y - P.map (algebraMap E 𝔸ᶠ[E])) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      ∀ w : InfinitePlace E, ∀ i j,
        ‖((z - P.map (algebraMap E (InfiniteAdeleRing E))).map
          (infiniteAdeleToComplex E w)) i j‖ ≤ finrank ℚ E ^ 2 / 2 * N := by
  have hd : (N : E) ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) := by
    simpa using FractionalIdeal.mem_coeIdeal_of_mem (𝓞 E)⁰ hNd
  have h := fun i j ↦ exists_sub_mem_integralAdeles_norm_sub_embedding_le
    (Nat.cast_ne_zero.2 hN) hd (fun w ↦ infiniteAdeleToComplex E w (z i j)) (y i j)
  choose P hP₁ hP₂ using h
  refine ⟨Matrix.of P, fun i j ↦ hP₁ i j, fun w i j ↦ ?_⟩
  have h := hP₂ i j w
  rw [map_natCast, Complex.norm_natCast] at h
  rw [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.map_apply, Matrix.of_apply,
    ← RingHom.comp_apply (infiniteAdeleToComplex E w), infiniteAdeleToComplex_comp_algebraMap]
  exact h

end NumberField

namespace FramedHermitianSpace

variable {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The coordinates in the infinite frame of a matrix whose columns have length at most `r`
have entries of norm at most `r` at every infinite place. -/
theorem norm_map_inv_frame_fst_mul_apply_le {Z : Matrix ι ι E} {r : ℝ}
    (hZ : ∀ j, V.vectorLength (Z.col j) ≤ r) (w : InfinitePlace E) (i j : ι) :
    ‖(((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
      Z.map (algebraMap E (InfiniteAdeleRing E))).map (infiniteAdeleToComplex E w)) i j‖ ≤ r := by
  have h : ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
      Z.map (algebraMap E (InfiniteAdeleRing E))) i j =
      ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
        (algebraMap E (InfiniteAdeleRing E) ∘ Z.col j)) i := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [Matrix.map_apply, h, infiniteAdeleToComplex_apply,
    InfinitePlace.Completion.norm_extensionEmbedding]
  exact (V.norm_inv_frame_mulVec_apply_le_vectorLength _ i w).trans (hZ j)

/-- **The archimedean bound for a reduced radical element.** Let the columns of `X` and `Y` have
lengths at most `r ≤ R`, and let `C`, `D` have entries of size at most `ρ` at an infinite place
`w`. If the infinite matrix of `z ∈ G(s)` is `radicalElem diag(s) (M T)` for
`T = (x⁻¹ Y C - x⁻¹ X D) (x⁻¹ X)*`, and `12 n³ M ρ r R ≤ δ ≤ 1`, then `z` is within `δ` of `1`
at `w`. -/
theorem norm_archMatrixAt_sub_one_le_of_coe_eq_radicalElem {X Y : Matrix ι ι E} {r R ρ : ℝ}
    (hrR : r ≤ R) (hXr : ∀ j, V.vectorLength (X.col j) ≤ r)
    (hYR : ∀ j, V.vectorLength (Y.col j) ≤ R) {C D : Matrix ι ι (InfiniteAdeleRing E)}
    (w : InfinitePlace E) (hC : ∀ i j, ‖(C.map (infiniteAdeleToComplex E w)) i j‖ ≤ ρ)
    (hD : ∀ i j, ‖(D.map (infiniteAdeleToComplex E w)) i j‖ ≤ ρ) {M : ℕ} {δ : ℝ} (hδ : δ ≤ 1)
    (h_small : 12 * Fintype.card ι ^ 3 * M * ρ * (r * R) ≤ δ) {z : adelicUnitaryGroup E s}
    (hz : (((z : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) =
      radicalElem (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))
        (M • (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
            Y.map (algebraMap E (InfiniteAdeleRing E)) * C -
          (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
            X.map (algebraMap E (InfiniteAdeleRing E)) * D) *
          ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
            X.map (algebraMap E (InfiniteAdeleRing E)))ᴴ)))) :
    ‖adelicUnitaryGroup.archMatrixAt w z - 1‖ ≤ δ := by
  let φ := infiniteAdeleToComplex E w
  let n : ℝ := Fintype.card ι
  have hA := l2_opNorm_le_card_mul_of_norm_apply_le (V.norm_map_inv_frame_fst_mul_apply_le hXr w)
  have hB := l2_opNorm_le_card_mul_of_norm_apply_le (V.norm_map_inv_frame_fst_mul_apply_le hYR w)
  have hT := norm_mul_sub_mul_mul_conjTranspose_le hA hB
    (l2_opNorm_le_card_mul_of_norm_apply_le hC) (l2_opNorm_le_card_mul_of_norm_apply_le hD)
    (mul_le_mul_of_nonneg_left hrR (Nat.cast_nonneg _))
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub φ),
    ← conjTranspose_map φ (infiniteAdeleToComplex_star w), ← Matrix.map_mul] at hT
  have h6 : 6 * (M * (2 * (n * r * (n * R) * (n * ρ)))) ≤ δ :=
    le_of_eq_of_le (by ring) h_small
  have hMt : (M : ℝ) * (2 * (n * r * (n * R) * (n * ρ))) ≤ 1 := by
    have : 0 ≤ (M : ℝ) * (2 * (n * r * (n * R) * (n * ρ))) :=
      mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans hT)
    linarith
  exact (adelicUnitaryGroup.norm_archMatrixAt_sub_one_le_of_coe_eq_radicalElem hz w hMt
    hT).trans h6

/-- **The finite part of a reduced radical element.** Let the columns of `X` and `Y` lie in the
lattice `Λ_V`, and let `C`, `D` be integral. If the matrix of `g ∈ G_f` is
`radicalElem 1 (M T)` for `T = (x⁻¹ Y C - x⁻¹ X D) (x⁻¹ X)*`, then `g` lies in the principal
level `K(M)`. -/
theorem mem_principalUnitaryLevel_of_coe_eq_radicalElem {X Y : Matrix ι ι E}
    (hXL : ∀ j, X.col j ∈ V.lattice) (hYL : ∀ j, Y.col j ∈ V.lattice) {C D : Matrix ι ι 𝔸ᶠ[E]}
    (hC : ∀ i j, C i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hD : ∀ i j, D i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) {M : ℕ}
    {g : finiteAdelicUnitaryGroup E ι}
    (hg : ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) = radicalElem 1
      (M • (((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * Y.map (algebraMap E 𝔸ᶠ[E]) * C -
          (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * X.map (algebraMap E 𝔸ᶠ[E]) * D) *
        ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * X.map (algebraMap E 𝔸ᶠ[E]))ᴴ))) :
    g ∈ principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)}) := by
  let O := FiniteAdeleRing.integralAdeles (𝓞 E) E
  have hlift (A : Matrix ι ι 𝔸ᶠ[E]) (hA : ∀ i j, A i j ∈ O) :
      ∃ A' : Matrix ι ι O, A'.map O.val = A :=
    ⟨Matrix.of fun i j ↦ ⟨A i j, hA i j⟩, Matrix.ext fun _ _ ↦ rfl⟩
  obtain ⟨A', hA'⟩ := hlift _ (Set.mem_matrix.1 ((V.forall_col_mem_lattice_iff X).1 hXL))
  obtain ⟨B', hB'⟩ := hlift _ (Set.mem_matrix.1 ((V.forall_col_mem_lattice_iff Y).1 hYL))
  obtain ⟨C', rfl⟩ := hlift _ hC
  obtain ⟨D', rfl⟩ := hlift _ hD
  rw [← hA', ← hB', ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub _),
    ← conjTranspose_map (⇑O.val) fun a ↦ IsCMField.coe_star_integralAdeles a,
    ← Matrix.map_mul] at hg
  exact finiteAdelicUnitaryGroup.mem_principalUnitaryLevel_of_coe_eq_radicalElem
    (fun i j ↦ (((B' * C' - A' * D') * A'ᴴ) i j).property) hg

/-- **Covering the adelic unipotent radical by rational points**
(AdelicUnitaryGroupsAndAlgebraicModularForms §5.4 (a)). Let the columns of `X` and of `Y` be
lattice vectors of lengths at most `r ≤ R`, with `X* J X = 0`, `X* J Y = 0` and `Y e + b X* J = 1`,
and let `a` be the adelic matrix of `x⁻¹ X`. If a positive integer `N` lies in the different of
`E`, `M ≠ 0` and `6 n³ [E : ℚ]² N M r R ≤ δ ≤ 1`, then every `u` in the adelic unipotent radical
of `a` is moved by a rational point `γ` of that radical into the box of the points within `δ` of
`1` at every infinite place with finite part in the principal level `K(M)`. -/
theorem exists_mem_rationalPoints_mul_mem_levelBox {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0)
    {X Y e b : Matrix ι ι E} (hX : Xᴴ * (V.gram * X) = 0) (hXY : Xᴴ * (V.gram * Y) = 0)
    (h_split : Y * e + b * (Xᴴ * V.gram) = 1) (hXL : ∀ j, X.col j ∈ V.lattice)
    (hYL : ∀ j, Y.col j ∈ V.lattice) {r R : ℝ} (hrR : r ≤ R)
    (hXr : ∀ j, V.vectorLength (X.col j) ≤ r) (hYR : ∀ j, V.vectorLength (Y.col j) ≤ R)
    {δ : ℝ} (hδ : δ ≤ 1)
    (h_small : 6 * Fintype.card ι ^ 3 * finrank ℚ E ^ 2 * N * M * (r * R) ≤ δ)
    {a : Matrix ι ι 𝔸[E]}
    (ha_fst : a.map Prod.fst = (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
      X.map (algebraMap E (InfiniteAdeleRing E)))
    (ha_snd : a.map Prod.snd = (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * X.map (algebraMap E 𝔸ᶠ[E]))
    {u : adelicUnitaryGroup E s} (hu : u ∈ adelicUnipotentRadical s a) :
    ∃ γ ∈ V.rationalPoints ⊓ adelicUnipotentRadical s a, γ * u ∈
      adelicUnitaryGroup.levelBox s δ (principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)})) := by
  -- Split with the scalar `s = M • 1`, so that the radical elements are `M`-divisible.
  let sE : Matrix ι ι E := M • 1
  have h_split' : Y * e + 2 * ((2 * M : E)⁻¹ • b) * sE * Xᴴ * V.gram = 1 := by
    have h2 : 2 * ((2 * M : E)⁻¹ • b) * sE = b := by
      simp only [sE, two_mul, Matrix.mul_smul, Matrix.mul_one, ← Nat.cast_smul_eq_nsmul E,
        smul_smul, ← add_smul]
      convert one_smul E b using 2
      field_simp [Nat.cast_ne_zero.2 hM]
    rw [h2, Matrix.mul_assoc b]
    exact h_split
  rw [mem_adelicUnipotentRadical_iff, ha_fst, ha_snd] at hu
  -- Write `u` as a radical element at the infinite and at the finite places.
  obtain ⟨c₁, hc₁⟩ := exists_inv_mul_radicalElem_map_mul_mul_eq _ (fun x ↦ algebraMap_star_comm x)
    V.star_inv_frame_fst_mul_diagonal (by simp [diagonal_conjTranspose])
    (isUnit_diagonal_intCast_units s) hX hXY h_split' hu.1
  obtain ⟨c₂, hc₂⟩ := exists_inv_mul_radicalElem_map_mul_mul_eq _ (fun x ↦ algebraMap_star_comm x)
    (by rw [Matrix.mul_one]; exact V.star_inv_frame_snd) conjTranspose_one isUnit_one hX hXY
    h_split' hu.2
  -- Round the parameters `c`, then `d`.
  obtain ⟨P, hP₂, hP₁⟩ := NumberField.exists_matrix_sub_mem_integralAdeles_norm_le hN hNd c₁ c₂
  obtain ⟨d₁, hd₁⟩ := hc₁ P
  obtain ⟨d₂, hd₂⟩ := hc₂ P
  obtain ⟨Q, hQ₂, hQ₁⟩ := NumberField.exists_matrix_sub_mem_integralAdeles_norm_le hN hNd d₁ d₂
  obtain ⟨g₁, hg₁, hg₁_eq, hg₁_mul⟩ := hd₁ Q
  obtain ⟨g₂, hg₂, hg₂_eq, hg₂_mul⟩ := hd₂ Q
  -- The rational point is the radical element of `(X Q - Y P) M X*`.
  have hw := (conjTranspose_mul_mul_mul_eq_zero V.isHermitian_gram (w := X * Q - Y * P) (by
    rw [Matrix.mul_sub, Matrix.mul_sub,
      (conjTranspose_mul_mul_mul_eq_zero V.isHermitian_gram hX Q).1,
      (conjTranspose_mul_mul_mul_eq_zero V.isHermitian_gram hXY P).1, sub_zero]) sE).1
  let γ₀ : unitaryGroupOf V.gram := unitaryGroupOf.ofMatrix V.isUnit_gram _
    (star_radicalElem_mul_mul_radicalElem V.isHermitian_gram hX hw)
  have hγ : (V.rationalEmbedding γ₀ : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) = (g₁, g₂) := by
    rw [coe_rationalEmbedding]
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · rw [hg₁_eq]
      simp [γ₀, unitaryGroupOf.val_ofMatrix]
    · rw [hg₂_eq]
      simp [γ₀, unitaryGroupOf.val_ofMatrix]
  have hsE₁ : sE.map (algebraMap E (InfiniteAdeleRing E)) = M • 1 := by
    rw [Matrix.map_smul _ _ (map_nsmul _ _), Matrix.map_one _ (map_zero _) (map_one _)]
  have hsE₂ : sE.map (algebraMap E 𝔸ᶠ[E]) = M • 1 := by
    rw [Matrix.map_smul _ _ (map_nsmul _ _), Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨V.rationalEmbedding γ₀, ⟨V.rationalPoints_def ▸ ⟨γ₀, rfl⟩,
    mem_adelicUnipotentRadical_iff.2 ?_⟩, adelicUnitaryGroup.mem_levelBox.2 ⟨fun w ↦ ?_, ?_⟩⟩
  · rw [hγ, ha_fst, ha_snd]
    exact ⟨hg₁, hg₂⟩
  · refine V.norm_archMatrixAt_sub_one_le_of_coe_eq_radicalElem hrR hXr hYR w (hP₁ w) (hQ₁ w)
      hδ (M := M) (le_of_eq_of_le (by ring) h_small) ?_
    rw [Subgroup.coe_mul, Prod.fst_mul, hγ, Units.val_mul, hg₁_mul, hsE₁, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul]
  · refine V.mem_principalUnitaryLevel_of_coe_eq_radicalElem hXL hYL hP₂ hQ₂ ?_
    rw [adelicUnitaryGroup.coe_finitePart, Subgroup.coe_mul, Prod.snd_mul, hγ, Units.val_mul,
      hg₂_mul, hsE₂, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

end FramedHermitianSpace

end TauCeti
