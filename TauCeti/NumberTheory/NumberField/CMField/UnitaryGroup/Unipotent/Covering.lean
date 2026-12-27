/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.RadicalElem
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.RadicalElem
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Radical
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.InnerInverse
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Standard
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient

/-!
# Covering the adelic unipotent radical by rational points

Let `V = (J, x)` be a framed hermitian space of signs `s` over a CM field `E`, of dimension `n`,
and let `X, Y ∈ M_n(E)` have columns in the lattice `Λ_V`, with `X* J X = 0`, `X* J Y = 0` and
`Y e + b X* J = 1` for some `e, b`: the columns of `Y` span `A^⊥` for the column span `A` of `X`.
Let `N_X = TauCeti.adelicUnipotentRadical s (x⁻¹ X)` be the adelic unipotent radical of `A`, read
in the frame. This file proves that every `u ∈ N_X` is `γ⁻¹ u'` with `γ ∈ Γ_V ∩ N_X`, `u'_∞`
within `δ` of `1` and `u'_f` in the principal level `K(M)`, when the columns of `X` and of `Y` are
short.

## Main results

* `TauCeti.FramedHermitianSpace.exists_mem_rationalPoints_mul_mem_levelBox`: if the columns of
  `X` and of `Y` have lengths at most `r ≤ R`, a positive integer `N` lies in the different of
  `E`, `M ≠ 0` and `6 n³ [E : ℚ]² N M r R ≤ δ ≤ 1`, then for every `u ∈ N_X` there is a rational
  point `γ ∈ N_X` with `γ u` in `TauCeti.adelicUnitaryGroup.levelBox s δ K(M)`.
* `TauCeti.adelicUnitaryGroup.norm_archMatrixAt_sub_one_le_of_coe_eq_radicalElem` and
  `TauCeti.finiteAdelicUnitaryGroup.mem_principalUnitaryLevel_of_coe_eq_radicalElem`: a radical
  element `Matrix.radicalElem J' T` is within `6 t` of `1` at an infinite place where `‖T‖ ≤ t ≤ 1`,
  and lies in `K(M)` at the finite places when `T` is `M` times an integral matrix.
* `TauCeti.FramedHermitianSpace.exists_isCompact_rationalPoints_subgroupOf_adelicUnipotentRadical_mul_eq_univ`:
  for any rational isotropic matrix `X` (`Xᴴ J X = 0`), the rational points `Γ_V ∩ N_X` are
  cocompact in the adelic unipotent radical `N_X`.

## Implementation notes

The rational point is `Matrix.radicalElem J ((X Q - Y P) M X*)`, where `P`, `Q` approximate the
parameters given by `Matrix.exists_inv_mul_radicalElem_map_mul_mul_eq` at the infinite and at the
finite places (`TauCeti.NumberField.exists_matrix_sub_mem_integralAdeles_norm_le`).

The frame is square. This loses nothing: appending zero columns to `X` changes neither the
isotropy conditions nor the unipotent radical of `x⁻¹ X`.

## Attribution

Adapted from `New.Space.CuspFrame.radicalCovered`, `New.exists_isIntBounded_sub_map` and
`New.Space.isCocompact_radical` in `src/Lib/Adelic/AutomorphicForms/Cuspidality.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the hypotheses are packaged as a cusp frame
(`New.Space.CuspFrame`) and the bound is `δ / (M · cuspConst E n N)`; here they are stated
separately, with the explicit constant.
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing Matrix.Norms.L2Operator nonZeroDivisors Pointwise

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
  have hT' : T'.map (O.val : O →+* 𝔸ᶠ[E]) = T := by
    ext i j
    simp [T']
  have hmap : (radicalElem 1 (M • T')).map (O.val : O →+* 𝔸ᶠ[E]) = radicalElem 1 (M • T) := by
    rw [radicalElem_map _ fun a ↦ IsCMField.coe_star_integralAdeles a,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_smul _ _ fun a ↦ map_nsmul _ M a, hT']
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

/-- An element of `G(s)` whose infinite matrix is `radicalElem diag(s) T` is within `6 t` of the
identity at an infinite place `w` where `T` has norm at most `t ≤ 1`. -/
theorem norm_archMatrixAt_sub_one_le_of_coe_eq_radicalElem {z : adelicUnitaryGroup E s}
    {T : Matrix ι ι (InfiniteAdeleRing E)}
    (hz : (((z : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) =
      radicalElem (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) T))
    (w : InfinitePlace E) {t : ℝ} (ht₁ : t ≤ 1)
    (ht : ‖(T.map (infiniteAdeleToComplex E w) : Matrix ι ι ℂ)‖ ≤ t) :
    ‖archMatrixAt w z - 1‖ ≤ 6 * t := by
  have hz' : archMatrixAt w z = radicalElem (diagonal fun i ↦ ((s i : ℤ) : ℂ))
      (T.map (infiniteAdeleToComplex E w)) := by
    have : archMatrixAt w z = (((z : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 :
        Matrix ι ι (InfiniteAdeleRing E))).map (infiniteAdeleToComplex E w) := by
      ext i j
      simp
    rw [this, hz, radicalElem_map _ (infiniteAdeleToComplex_star w),
      diagonal_map (map_zero _)]
    congr 1
    ext i j
    simp
  have hD : ‖(diagonal fun i ↦ ((s i : ℤ) : ℂ) : Matrix ι ι ℂ)‖ ≤ 1 :=
    l2_opNorm_diagonal_le zero_le_one fun i ↦ by
      rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  have ht₀ : 0 ≤ t := (norm_nonneg _).trans ht
  rw [hz']
  refine (norm_radicalElem_sub_one_le hD ht).trans ?_
  nlinarith

end adelicUnitaryGroup

namespace FramedHermitianSpace

variable {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The parameter `(B C - A D) Aᴴ` of a reduced radical element is bounded by `2 a b c` in the
operator norm when `‖A‖ ≤ a ≤ b`, `‖B‖ ≤ b` and `‖C‖, ‖D‖ ≤ c`. -/
private theorem norm_mul_sub_mul_mul_conjTranspose_le {A B C D : Matrix ι ι ℂ} {a b c : ℝ}
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ c) (hD : ‖D‖ ≤ c) (hab : a ≤ b) :
    ‖(B * C - A * D) * Aᴴ‖ ≤ 2 * (a * b * c) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  have hc : 0 ≤ c := (norm_nonneg _).trans hC
  have hb : 0 ≤ b := ha.trans hab
  have h_sub : ‖B * C - A * D‖ ≤ b * c + a * c :=
    (norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hB hC (norm_nonneg _) hb))
      ((norm_mul_le _ _).trans (mul_le_mul hA hD (norm_nonneg _) ha)))
  calc _ ≤ ‖B * C - A * D‖ * ‖Aᴴ‖ := norm_mul_le _ _
    _ ≤ (b * c + a * c) * a := by
        rw [l2_opNorm_conjTranspose]
        exact mul_le_mul h_sub hA (norm_nonneg _) (add_nonneg (mul_nonneg hb hc) (mul_nonneg ha hc))
    _ ≤ 2 * (a * b * c) := by nlinarith [mul_le_mul_of_nonneg_right hab (mul_nonneg ha hc)]

/-- **The archimedean bound for a reduced radical element.** Let the columns of `X` and `Y` have
lengths at most `r ≤ R`, and let `C`, `D` have entries of size at most `ρ` at an infinite place
`w`. If the infinite matrix of `z ∈ G(s)` is `radicalElem diag(s) (M T)` for
`T = (x⁻¹ Y C - x⁻¹ X D) (x⁻¹ X)*`, and `12 n³ M ρ r R ≤ δ ≤ 1`, then `z` is within `δ` of `1`
at `w`. -/
private theorem norm_archMatrixAt_sub_one_le_of_coe_eq_radicalElem {X Y : Matrix ι ι E}
    {r R ρ : ℝ} (hrR : r ≤ R) (hXr : ∀ j, V.vectorLength (X.col j) ≤ r)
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
  have hcoord {Z : Matrix ι ι E} {t : ℝ} (hZ : ∀ j, V.vectorLength (Z.col j) ≤ t) (i j : ι) :
      ‖(((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
        Z.map (algebraMap E (InfiniteAdeleRing E))).map φ) i j‖ ≤ t := by
    rw [Matrix.map_apply, infiniteAdeleToComplex_apply,
      InfinitePlace.Completion.norm_extensionEmbedding]
    exact V.norm_inv_frame_mul_apply_le hZ i j w
  have hT := norm_mul_sub_mul_mul_conjTranspose_le
    (l2_opNorm_le_card_mul_of_norm_apply_le (hcoord hXr))
    (l2_opNorm_le_card_mul_of_norm_apply_le (hcoord hYR))
    (l2_opNorm_le_card_mul_of_norm_apply_le hC) (l2_opNorm_le_card_mul_of_norm_apply_le hD)
    (mul_le_mul_of_nonneg_left hrR (Nat.cast_nonneg _))
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub φ),
    ← conjTranspose_map φ (infiniteAdeleToComplex_star w), ← Matrix.map_mul] at hT
  have hMT := (norm_nsmul_le (n := M)).trans (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg M))
  rw [← Matrix.map_smul _ _ fun a ↦ map_nsmul φ M a] at hMT
  have h6 : 6 * (M * (2 * (n * r * (n * R) * (n * ρ)))) ≤ δ :=
    le_of_eq_of_le (by ring) h_small
  have hMt : (M : ℝ) * (2 * (n * r * (n * R) * (n * ρ))) ≤ 1 := by
    have : 0 ≤ (M : ℝ) * (2 * (n * r * (n * R) * (n * ρ))) := (norm_nonneg _).trans hMT
    linarith
  exact (adelicUnitaryGroup.norm_archMatrixAt_sub_one_le_of_coe_eq_radicalElem hz w hMt
    hMT).trans h6

/-- **The finite part of a reduced radical element.** Let the columns of `X` and `Y` lie in the
lattice `Λ_V`, and let `C`, `D` be integral. If the matrix of `g ∈ G_f` is
`radicalElem 1 (M T)` for `T = (x⁻¹ Y C - x⁻¹ X D) (x⁻¹ X)*`, then `g` lies in the principal
level `K(M)`. -/
private theorem mem_principalUnitaryLevel_of_coe_eq_radicalElem {X Y : Matrix ι ι E}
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

/-- The splitting `Y e + b Xᴴ G = 1` in the form `Y e + 2 (b' (M • 1) Xᴴ G) = 1` used for the
reduction with the scalar `M • 1`. -/
private theorem split_nsmul {Y e b X G : Matrix ι ι E} {M : ℕ} (hM : M ≠ 0)
    (h : Y * e + b * (Xᴴ * G) = 1) :
    Y * e + 2 * ((2 * M : E)⁻¹ • b * (M • 1 : Matrix ι ι E) * Xᴴ * G) = 1 := by
  have h2 : 2 * ((2 * M : E)⁻¹ • b) * (M • 1 : Matrix ι ι E) = b := by
    simp only [two_mul, Matrix.mul_smul, Matrix.mul_one, ← Nat.cast_smul_eq_nsmul E, smul_smul,
      ← add_smul]
    convert one_smul E b using 2
    field_simp [Nat.cast_ne_zero.2 hM]
  conv_rhs => rw [← h]
  congr 1
  conv_rhs => rw [← h2]
  simp only [Matrix.mul_assoc]

omit [IsCMField E] [Fintype ι] [DecidableEq ι] in
/-- A natural number in the different ideal lies in it as a fractional ideal. -/
private theorem natCast_mem_differentIdeal {N : ℕ} (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    (N : E) ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) := by
  simpa using FractionalIdeal.mem_coeIdeal_of_mem (𝓞 E)⁰ hNd

/-- **Covering the adelic unipotent radical by rational points.** Let the columns of `X` and of
`Y` be lattice vectors of lengths at most `r ≤ R`, with `X* J X = 0`, `X* J Y = 0` and
`Y e + b X* J = 1`, and let `a` be the adelic matrix of `x⁻¹ X`. If a positive integer `N` lies in
the different of `E`, `M ≠ 0` and `6 n³ [E : ℚ]² N M r R ≤ δ ≤ 1`, then every `u` in the adelic
unipotent radical of `a` is moved by a rational point `γ` of that radical into the box of the
points within `δ` of `1` at every infinite place with finite part in the principal level `K(M)`.
-/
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
  have h_split' := split_nsmul (G := V.gram) hM h_split
  rw [mem_adelicUnipotentRadical_iff, ha_fst, ha_snd] at hu
  -- Write `u` as a radical element at the infinite and at the finite places.
  obtain ⟨c₁, hc₁⟩ := exists_inv_mul_radicalElem_map_mul_mul_eq _ (fun x ↦ algebraMap_star_comm x)
    V.star_inv_frame_fst_mul_diagonal (by simp [IsHermitian, diagonal_conjTranspose])
    (isUnit_diagonal_intCast_units s) hX hXY h_split' hu.1
  obtain ⟨c₂, hc₂⟩ := exists_inv_mul_radicalElem_map_mul_mul_eq _ (fun x ↦ algebraMap_star_comm x)
    (by rw [Matrix.mul_one]; exact V.star_inv_frame_snd) isHermitian_one isUnit_one hX hXY
    h_split' hu.2
  -- Round the parameters `c`, then `d`, with the element `N` of the different.
  have hNd' := natCast_mem_differentIdeal hNd
  have hNw (w : InfinitePlace E) : ‖w.embedding (N : E)‖ = N := by
    rw [map_natCast, Complex.norm_natCast]
  obtain ⟨P, hP₂, hP₁⟩ := NumberField.exists_matrix_sub_mem_integralAdeles_norm_le
    (Nat.cast_ne_zero.2 hN) hNd' c₁ c₂
  obtain ⟨d₁, hd₁⟩ := hc₁ P
  obtain ⟨d₂, hd₂⟩ := hc₂ P
  obtain ⟨Q, hQ₂, hQ₁⟩ := NumberField.exists_matrix_sub_mem_integralAdeles_norm_le
    (Nat.cast_ne_zero.2 hN) hNd' d₁ d₂
  obtain ⟨g₁, hg₁, hg₁_eq, hg₁_mul⟩ := hd₁ Q
  obtain ⟨g₂, hg₂, hg₂_eq, hg₂_mul⟩ := hd₂ Q
  -- The rational point is the radical element of `(X Q - Y P) M X*`.
  have hw := conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero
    (Y := X * Q - Y * P) (by
      rw [Matrix.mul_sub, Matrix.mul_sub,
        conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero hX Q,
        conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero hXY P, sub_zero]) sE
  let γ₀ : unitaryGroupOf V.gram := unitaryGroupOf.ofMatrix V.isUnit_gram _
    (star_radicalElem_mul_mul_radicalElem V.isHermitian_gram hX hw)
  have hγ : (V.rationalEmbedding γ₀ : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) = (g₁, g₂) := by
    rw [coe_rationalEmbedding]
    refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;>
      simp [hg₁_eq, hg₂_eq, γ₀, sE, unitaryGroupOf.val_ofMatrix]
  have hsE (S : Type _) [Semiring S] [Algebra E S] : sE.map (algebraMap E S) = M • 1 := by
    rw [Matrix.map_smul _ _ (map_nsmul _ _), Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨V.rationalEmbedding γ₀, ⟨V.rationalPoints_def ▸ ⟨γ₀, rfl⟩,
    mem_adelicUnipotentRadical_iff.2 ?_⟩, adelicUnitaryGroup.mem_levelBox.2 ⟨fun w ↦ ?_, ?_⟩⟩
  · rw [hγ, ha_fst, ha_snd]
    exact ⟨hg₁, hg₂⟩
  · refine V.norm_archMatrixAt_sub_one_le_of_coe_eq_radicalElem hrR hXr hYR w
      (fun i j ↦ (hP₁ w i j).trans_eq (by rw [hNw])) (fun i j ↦ (hQ₁ w i j).trans_eq (by rw [hNw]))
      hδ (M := M) (le_of_eq_of_le (by ring) h_small) ?_
    rw [Subgroup.coe_mul, Prod.fst_mul, hγ, Units.val_mul, hg₁_mul, hsE, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul]
  · refine V.mem_principalUnitaryLevel_of_coe_eq_radicalElem hXL hYL hP₂ hQ₂ ?_
    rw [adelicUnitaryGroup.coe_finitePart, Subgroup.coe_mul, Prod.snd_mul, hγ, Units.val_mul,
      hg₂_mul, hsE, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Continuity of `adelicUnitaryGroup.ofMatrix` from continuous matrix-valued families preserving
the infinite and finite forms. -/
private theorem continuous_ofMatrix {α : Type*} [TopologicalSpace α]
    {M : α → Matrix ι ι (InfiniteAdeleRing E)}
    (hM : ∀ q, star (M q) * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M q =
      diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)))
    {N : α → Matrix ι ι 𝔸ᶠ[E]} (hN : ∀ q, star (N q) * N q = 1)
    (hcM : Continuous M) (hcN : Continuous N) :
    Continuous fun q ↦ adelicUnitaryGroup.ofMatrix (M q) (hM q) (N q) (hN q) := by
  let J₁ : Matrix ι ι (InfiniteAdeleRing E) := diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)
  have hJ₁_sq : J₁ * J₁ = 1 := by
    ext i j
    simp only [J₁, diagonal_mul_diagonal, Matrix.one_apply, diagonal_apply]
    split_ifs with h
    · rcases Int.units_eq_one_or (s i) with hs | hs <;> simp [hs]
    · rfl
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine Units.continuous_iff.2 ⟨hcM.congr fun q ↦ (adelicUnitaryGroup.val_fst_ofMatrix ..).symm,
      Continuous.congr (f := fun q ↦ J₁ * star (M q) * J₁) (by fun_prop) fun q ↦ ?_⟩
    have hmul : (J₁ * star (M q) * J₁) *
        (((adelicUnitaryGroup.ofMatrix (M q) (hM q) (N q) (hN q) :
          GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E))) = 1 := by
      rw [adelicUnitaryGroup.val_fst_ofMatrix, Matrix.mul_assoc J₁, Matrix.mul_assoc J₁, hM q,
        hJ₁_sq]
    symm
    calc (((adelicUnitaryGroup.ofMatrix (M q) (hM q) (N q) (hN q) :
            GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1⁻¹ : GL ι (InfiniteAdeleRing E)) :
            Matrix ι ι (InfiniteAdeleRing E))
        = (J₁ * star (M q) * J₁) * (((adelicUnitaryGroup.ofMatrix (M q) (hM q) (N q) (hN q) :
            GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) *
          (((adelicUnitaryGroup.ofMatrix (M q) (hM q) (N q) (hN q) :
            GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1⁻¹ : GL ι (InfiniteAdeleRing E)) :
            Matrix ι ι (InfiniteAdeleRing E))) := by
          rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
      _ = J₁ * star (M q) * J₁ := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  · refine Units.continuous_iff.2 ⟨hcN.congr fun q ↦ (adelicUnitaryGroup.val_snd_ofMatrix ..).symm,
      Continuous.congr (f := fun q ↦ star (N q)) (by fun_prop) fun q ↦ ?_⟩
    have hmul : star (N q) * (((adelicUnitaryGroup.ofMatrix (M q) (hM q) (N q) (hN q) :
        GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E])) = 1 := by
      rw [adelicUnitaryGroup.val_snd_ofMatrix, hN q]
    symm
    calc (((adelicUnitaryGroup.ofMatrix (M q) (hM q) (N q) (hN q) :
            GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])
        = star (N q) * (((adelicUnitaryGroup.ofMatrix (M q) (hM q) (N q) (hN q) :
            GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E]) *
          (((adelicUnitaryGroup.ofMatrix (M q) (hM q) (N q) (hN q) :
            GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])) := by
          rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
      _ = star (N q) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- Continuous parametrisation of reduced radical elements in `G(s)` from adelic parameter
matrices. -/
private theorem continuous_radicalElem_param
    {X Y' : Matrix ι ι E} (hX : Xᴴ * V.gram * X = 0) (hXY : Xᴴ * (V.gram * Y') = 0) :
    ∃ φ : (Matrix ι ι (InfiniteAdeleRing E) × Matrix ι ι 𝔸ᶠ[E]) ×
        (Matrix ι ι (InfiniteAdeleRing E) × Matrix ι ι 𝔸ᶠ[E]) → adelicUnitaryGroup E s,
      Continuous φ ∧
      ∀ q, (((φ q : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 :
          Matrix ι ι (InfiniteAdeleRing E)) =
        radicalElem (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))
          (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
              Y'.map (algebraMap E (InfiniteAdeleRing E)) * q.1.1 -
            (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
              X.map (algebraMap E (InfiniteAdeleRing E)) * q.2.1) *
            ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
              X.map (algebraMap E (InfiniteAdeleRing E)))ᴴ)) ∧
      (((φ q : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E]) =
        radicalElem 1
          (((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * Y'.map (algebraMap E 𝔸ᶠ[E]) * q.1.2 -
            (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * X.map (algebraMap E 𝔸ᶠ[E]) * q.2.2) *
            ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * X.map (algebraMap E 𝔸ᶠ[E]))ᴴ)) := by
  let A₁ := (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
    X.map (algebraMap E (InfiniteAdeleRing E))
  let A₂ := (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * X.map (algebraMap E 𝔸ᶠ[E])
  let Y₁ := (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
    Y'.map (algebraMap E (InfiniteAdeleRing E))
  let Y₂ := (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * Y'.map (algebraMap E 𝔸ᶠ[E])
  let J₁ : Matrix ι ι (InfiniteAdeleRing E) := diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)
  have hA₁_iso : A₁ᴴ * (J₁ * A₁) = 0 := by
    rw [← Matrix.mul_assoc, V.pairing_rationalFrameCoords_fst, hX, Matrix.map_zero _ (map_zero _)]
  have hA₂_iso : A₂ᴴ * ((1 : Matrix ι ι 𝔸ᶠ[E]) * A₂) = 0 := by
    rw [Matrix.one_mul, V.pairing_rationalFrameCoords_snd, hX, Matrix.map_zero _ (map_zero _)]
  have hAY₁ : A₁ᴴ * (J₁ * Y₁) = 0 := by
    rw [← Matrix.mul_assoc, V.pairing_rationalFrameCoords_fst, Matrix.mul_assoc, hXY,
      Matrix.map_zero _ (map_zero _)]
  have hAY₂ : A₂ᴴ * ((1 : Matrix ι ι 𝔸ᶠ[E]) * Y₂) = 0 := by
    rw [Matrix.one_mul, V.pairing_rationalFrameCoords_snd, Matrix.mul_assoc, hXY,
      Matrix.map_zero _ (map_zero _)]
  have hgram₁ (q : (Matrix ι ι (InfiniteAdeleRing E) × Matrix ι ι 𝔸ᶠ[E]) ×
      (Matrix ι ι (InfiniteAdeleRing E) × Matrix ι ι 𝔸ᶠ[E])) :
      star (radicalElem J₁ ((Y₁ * q.1.1 - A₁ * q.2.1) * A₁ᴴ)) * J₁ *
        radicalElem J₁ ((Y₁ * q.1.1 - A₁ * q.2.1) * A₁ᴴ) = J₁ :=
    star_radicalElem_mul_mul_radicalElem (by simp [J₁, IsHermitian, diagonal_conjTranspose]) hA₁_iso
      (by rw [Matrix.mul_sub, Matrix.mul_sub,
        conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero hAY₁ q.1.1,
        conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero hA₁_iso q.2.1, sub_zero])
  have hgram₂ (q : (Matrix ι ι (InfiniteAdeleRing E) × Matrix ι ι 𝔸ᶠ[E]) ×
      (Matrix ι ι (InfiniteAdeleRing E) × Matrix ι ι 𝔸ᶠ[E])) :
      star (radicalElem 1 ((Y₂ * q.1.2 - A₂ * q.2.2) * A₂ᴴ)) *
        radicalElem 1 ((Y₂ * q.1.2 - A₂ * q.2.2) * A₂ᴴ) = 1 := by
    have hz : A₂ᴴ * ((1 : Matrix ι ι 𝔸ᶠ[E]) * (Y₂ * q.1.2 - A₂ * q.2.2)) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_sub,
        conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero hAY₂ q.1.2,
        conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero hA₂_iso q.2.2,
        sub_zero]
    simpa only [Matrix.mul_one] using
      star_radicalElem_mul_mul_radicalElem isHermitian_one hA₂_iso hz
  exact ⟨fun q ↦ adelicUnitaryGroup.ofMatrix _ (hgram₁ q) _ (hgram₂ q),
    continuous_ofMatrix hgram₁ hgram₂ (by simp only [radicalElem_def]; fun_prop)
      (by simp only [radicalElem_def]; fun_prop),
    fun q ↦ ⟨adelicUnitaryGroup.val_fst_ofMatrix .., adelicUnitaryGroup.val_snd_ofMatrix ..⟩⟩

/-- **The rational points are cocompact in the unipotent radical of any rational isotropic
matrix.** For any matrix `X` over `E` with `Xᴴ * V.gram * X = 0`, there is a compact subset `C` of
the adelic unipotent radical `N = adelicUnipotentRadical s (V.adelicFrameInvMul X)` such that
`(Γ_V ∩ N) * C = N`. -/
theorem exists_isCompact_rationalPoints_subgroupOf_adelicUnipotentRadical_mul_eq_univ
    {X : Matrix ι ι E} (hX : Xᴴ * V.gram * X = 0) :
    ∃ C : Set (adelicUnipotentRadical s (V.adelicFrameInvMul X)), IsCompact C ∧
      (V.rationalPoints.subgroupOf (adelicUnipotentRadical s (V.adelicFrameInvMul X)) :
        Set (adelicUnipotentRadical s (V.adelicFrameInvMul X))) * C = Set.univ := by
  obtain ⟨D, hD⟩ := exists_mul_mul_eq_self (Xᴴ * V.gram)
  let Y : Matrix ι ι E := 1 - D * (Xᴴ * V.gram)
  have hX' : Xᴴ * (V.gram * X) = 0 := by rwa [← Matrix.mul_assoc]
  have hXY : Xᴴ * (V.gram * Y) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hD, sub_self]
  have h_split : Y * 1 + 2 * (((2⁻¹ : E) • D) * (1 : Matrix ι ι E) * Xᴴ * V.gram) = 1 := by
    have h2 : ((2⁻¹ : E) • D) + ((2⁻¹ : E) • D) = D := by rw [← add_smul]; norm_num
    rw [Matrix.mul_one, Matrix.mul_one, two_mul, ← Matrix.add_mul, ← Matrix.add_mul, h2,
      Matrix.mul_assoc D, sub_add_cancel]
  obtain ⟨C₀, hC₀, hcover⟩ := GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem E ι ι
  obtain ⟨φ, hφ, hφ_eq⟩ := V.continuous_radicalElem_param hX hXY
  refine ⟨Subtype.val ⁻¹' (φ '' (C₀ ×ˢ C₀)),
    isClosed_adelicUnipotentRadical.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hC₀.prod hC₀).image hφ), Set.eq_univ_of_forall fun u ↦ ?_⟩
  have hu := u.property
  rw [mem_adelicUnipotentRadical_iff, V.map_fst_adelicFrameInvMul,
    V.map_snd_adelicFrameInvMul] at hu
  obtain ⟨c₁, hc₁⟩ := exists_inv_mul_radicalElem_map_mul_mul_eq _ (fun x ↦ algebraMap_star_comm x)
    V.star_inv_frame_fst_mul_diagonal (by simp [IsHermitian, diagonal_conjTranspose])
    (isUnit_diagonal_intCast_units s) hX' hXY h_split hu.1
  obtain ⟨c₂, hc₂⟩ := exists_inv_mul_radicalElem_map_mul_mul_eq _ (fun x ↦ algebraMap_star_comm x)
    (by rw [Matrix.mul_one]; exact V.star_inv_frame_snd) isHermitian_one isUnit_one hX' hXY
    h_split hu.2
  obtain ⟨P, hP⟩ := hcover (c₁, c₂)
  obtain ⟨d₁, hd₁⟩ := hc₁ (-P); obtain ⟨d₂, hd₂⟩ := hc₂ (-P)
  obtain ⟨Q, hQ⟩ := hcover (d₁, d₂)
  obtain ⟨g₁, hg₁, hg₁_eq, hg₁_mul⟩ := hd₁ (-Q); obtain ⟨g₂, hg₂, hg₂_eq, hg₂_mul⟩ := hd₂ (-Q)
  have hw := conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero
    (Y := X * (-Q) - Y * (-P)) (by rw [Matrix.mul_sub, Matrix.mul_sub,
      conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero hX' (-Q),
      conjTranspose_mul_mul_mul_eq_zero_of_conjTranspose_mul_mul_eq_zero hXY (-P), sub_zero])
    (1 : Matrix ι ι E)
  let γ₀ : unitaryGroupOf V.gram := unitaryGroupOf.ofMatrix V.isUnit_gram _
    (star_radicalElem_mul_mul_radicalElem V.isHermitian_gram hX' hw)
  have hγ : (V.rationalEmbedding γ₀ : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) = (g₁, g₂) := by
    rw [coe_rationalEmbedding]
    refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;>
      simp [hg₁_eq, hg₂_eq, γ₀, unitaryGroupOf.val_ofMatrix]
  let γ : adelicUnipotentRadical s (V.adelicFrameInvMul X) := ⟨V.rationalEmbedding γ₀, by
    rw [mem_adelicUnipotentRadical_iff, hγ, V.map_fst_adelicFrameInvMul,
      V.map_snd_adelicFrameInvMul]; exact ⟨hg₁, hg₂⟩⟩
  refine Set.mem_mul.2 ⟨γ⁻¹, inv_mem (Subgroup.mem_subgroupOf.2 (V.rationalPoints_def ▸ ⟨γ₀, rfl⟩)),
    γ * u, ⟨_, Set.mk_mem_prod hP hQ, (Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))).symm⟩,
    inv_mul_cancel_left γ u⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, Prod.fst_mul, hγ, Units.val_mul, hg₁_mul, (hφ_eq _).1]
    simp [Matrix.map_neg, sub_neg_eq_add, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, Prod.snd_mul, hγ, Units.val_mul, hg₂_mul, (hφ_eq _).2]
    simp [Matrix.map_neg, sub_neg_eq_add, Matrix.map_one _ (map_zero _) (map_one _)]

end FramedHermitianSpace

end TauCeti
