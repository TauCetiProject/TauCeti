/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DualBasis
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.ProfileBases
import TauCeti.NumberTheory.NumberField.Global.Adeles.DyadicCount
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.DyadicDiagonal
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Instances.Matrix.Prod

/-!
# Bounded truncated dual bases

Let `E` be a CM field and `V = (J, x)` a hermitian space of dimension `n` with an adelic frame of
signs `s`. Reduction theory for `GL_n(𝔸)` gives a rational basis `Y` of `E^n` with `x⁻¹ Y = A D`,
where `A` lies in a fixed compact set and `D` is the diagonal matrix with entries `2 ^ e_i` at the
infinite places. If the exponents `e_i` are bounded below, then the basis dual to `Y` is bounded at
the frame `x`. In general the columns of `Y` with small exponents are short, so they span an
isotropic subspace, and the dual basis is bounded once its columns at these indices are replaced
by zero.

This is a form of Mahler's criterion for all points of the adelic unitary group: the bounded matrix
is invertible only when no exponent is small, but its Gram matrix always takes finitely many
values. For a space with a rational isotropic splitting, Witt's theorem then gives a rational
isotropic subspace, of the dimension of the isotropic subspaces of the splitting, with a basis
bounded at the given point (`Matrix.IsTruncatedFrame`), and hence Siegel sets.

## Main results

* `TauCeti.FramedHermitianSpace.exists_isCompact_forall_exists_formDualOff_mem`: for signs `s` there
  are a finite set of rational matrices and compact sets of matrices over `E_∞` and `𝔸_f`, depending
  only on `s`, that work for all spaces with an adelic frame of signs `s` at once. Every such space
  has a rational basis and a set `t` of isotropic columns of it such that the dual basis, with its
  columns in `t` replaced by zero, lies in the compact sets in the coordinates of the frame and has
  its Gram matrix in the finite set.

## Attribution

Adapted from `New.exists_isBoundedDualBasis` in `src/Lib/Adelic/Reduction/FiniteVolume.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There the
form is any invertible matrix whose pullback along the frame lies in a compact set; here the
pullback is the fixed matrix `diag(s)` at the infinite places and `1` at the finite places.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

/-- Over a star ring `R` over `E`, let `P` pull `J` back to an involution `S`, and let the rational
basis `Y` be `P A D` with `D` self-adjoint. Then the dual basis is `P S (A⁻¹)* D⁻¹`. -/
private theorem inv_mul_formDual_map {R : Type*} [CommRing R] [StarRing R] {φ : E →+* R}
    (hφ : ∀ a, φ (star a) = star (φ a)) (V : FramedHermitianSpace E s) {P A D : GL ι R}
    {S : Matrix ι ι R} (hP : star (P : Matrix ι ι R) * V.gram.map φ * P = S) (hS : S * S = 1)
    (hD : (D : Matrix ι ι R)ᴴ = D) {Y : GL ι E}
    (hY : GeneralLinearGroup.map φ Y = P * A * D) :
    ((P⁻¹ : GL ι R) : Matrix ι ι R) * (V.formDual Y).map φ =
      S * ((A⁻¹ : GL ι R) : Matrix ι ι R)ᴴ * ((D⁻¹ : GL ι R) : Matrix ι ι R) := by
  set T := S * ((A⁻¹ : GL ι R) : Matrix ι ι R)ᴴ * ((D⁻¹ : GL ι R) : Matrix ι ι R)
  have hYm : (Y : Matrix ι ι E).map φ = (P : Matrix ι ι R) * A * D := congrArg Units.val hY
  have hdet : IsUnit (star (Y : Matrix ι ι E) * V.gram).det :=
    (isUnit_iff_isUnit_det _).1 ((isUnit_star.2 Y.isUnit).mul V.isUnit_gram)
  have hA : (A : Matrix ι ι R)ᴴ * ((A⁻¹ : GL ι R) : Matrix ι ι R)ᴴ = 1 := by
    rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
  -- `P T` is a right inverse of `Y* J`, whose left inverse is the dual basis.
  have h₁ : (star (Y : Matrix ι ι E) * V.gram).map φ * ((P : Matrix ι ι R) * T) = 1 := by
    calc _ = (D : Matrix ι ι R)ᴴ * ((A : Matrix ι ι R)ᴴ *
          (star (P : Matrix ι ι R) * V.gram.map φ * P)) * T := by
          rw [Matrix.map_mul, star_eq_conjTranspose, conjTranspose_map φ hφ, hYm]
          simp only [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
      _ = D * ((A : Matrix ι ι R)ᴴ * (S * S) * ((A⁻¹ : GL ι R) : Matrix ι ι R)ᴴ) *
          ((D⁻¹ : GL ι R) : Matrix ι ι R) := by
          rw [hP, hD]
          simp only [T, Matrix.mul_assoc]
      _ = 1 := by rw [hS, Matrix.mul_one, hA, Matrix.mul_one, Units.mul_inv]
  have h₂ : (V.formDual Y).map φ * (star (Y : Matrix ι ι E) * V.gram).map φ = 1 := by
    rw [← Matrix.map_mul, formDual_def, nonsing_inv_mul _ hdet,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h : (V.formDual Y).map φ = P * T := left_inv_eq_right_inv h₂ h₁
  rw [h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- **Reduced bases at the frame.** There is a compact set `M` of pairs of matrices in `GL_n(E_∞)`
and `GL_n(𝔸_f)`, and `d ∈ ℤ`, such that every space with an adelic frame `x` of signs `s` has a
rational basis `Y = x A δ` with `A ∈ M` and `δ` the dyadic diagonal of exponents `e`, in which any
two columns `i`, `j` with `e i + e j < d` are orthogonal. -/
private theorem exists_isCompact_forall_exists_map_eq (s : ι → ℤˣ) :
    ∃ (M : Set (GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])) (d : ℤ), IsCompact M ∧
      ∀ V : FramedHermitianSpace E s, ∃ (Y : GL ι E) (e : ι → ℤ), ∃ A ∈ M,
        GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y =
          V.frame.1 * A.1 * (dyadicDiagonal E e).1 ∧
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y = V.frame.2 * A.2 ∧
        ∀ i j, e i + e j < d → ((Y : Matrix ι ι E)ᴴ * V.gram * Y) i j = 0 := by
  obtain ⟨M, _, hM, h_basis⟩ :=
    GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem (K := E)
      (ι := ι)
  obtain ⟨B, hB, h_gram⟩ := exists_isCompact_forall_twoInf_zpow_mul_gram_mem s hM
  obtain ⟨d, hd⟩ := exists_forall_lt_eq_zero_of_twoInf_zpow_mul_mem hB
  let π := GeneralLinearGroup.prodEquiv ι (InfiniteAdeleRing E) 𝔸ᶠ[E]
  refine ⟨π '' M, d, hM.image GeneralLinearGroup.continuous_prodEquiv, fun V ↦ ?_⟩
  obtain ⟨e, Y, hY, -⟩ := h_basis V.adelicFrame
  refine ⟨Y, e, _, ⟨_, hY, rfl⟩, ?_⟩
  have h : (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y,
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y) =
      V.frame * π (V.adelicFrame⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸[E]) Y *
        (GeneralLinearGroup.diagonal fun i ↦ twoInf E ^ e i)⁻¹) * dyadicDiagonal E e := by
    have hYπ : π (GeneralLinearGroup.map (algebraMap E 𝔸[E]) Y) =
        (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y,
          GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y) :=
      GeneralLinearGroup.prodEquiv_apply ..
    have hx : π V.adelicFrame = V.frame :=
      (GeneralLinearGroup.prodEquiv_apply ..).trans
        (Prod.ext V.map_fst_adelicFrame V.map_snd_adelicFrame)
    rw [map_mul, map_mul, map_inv, map_inv, hx, hYπ, dyadicDiagonal_def]
    simp only [π, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]
  refine ⟨congrArg Prod.fst h, ?_, fun i j hij ↦ hd _ hij _ (h_gram V e Y ?_ i j)⟩
  · simpa using congrArg Prod.snd h
  · exact GeneralLinearGroup.mem_profileBases.2 hY

/-- **The truncated dual basis at the infinite places.** Let `M` be compact in `GL_n(E_∞)` and
`d ∈ ℤ`. If a rational basis `Y` is `x_∞ A δ` with `A ∈ M` and `δ` the dyadic diagonal of
exponents `e`, and `t` contains all `i` with `2 * e i < d`, then the basis dual to `Y`, with its
columns in `t` replaced by zero, lies in a fixed compact set in the coordinates of `x_∞`. -/
private theorem exists_isCompact_forall_inv_mul_formDualOff_mem_fst (s : ι → ℤˣ)
    {M : Set (GL ι (InfiniteAdeleRing E))} (hM : IsCompact M) (d : ℤ) :
    ∃ C : Set (Matrix ι ι (InfiniteAdeleRing E)), IsCompact C ∧
      ∀ (V : FramedHermitianSpace E s) (Y : GL ι E) (e : ι → ℤ) (t : Finset ι), ∀ A ∈ M,
        GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y =
          V.frame.1 * A * (dyadicDiagonal E e).1 → (∀ i ∉ t, d ≤ 2 * e i) →
        ((V.frame.1⁻¹ : GL ι _) : Matrix ι ι (InfiniteAdeleRing E)) *
          (V.formDualOff Y t).map (algebraMap E (InfiniteAdeleRing E)) ∈ C := by
  let S : Matrix ι ι (InfiniteAdeleRing E) := diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)
  -- `Δ` contains the diagonal matrices with entry `0` in `t` and `2 ^ (-e i)` elsewhere.
  let Δ : Set (Matrix ι ι (InfiniteAdeleRing E)) :=
    (Set.univ.pi fun w : InfinitePlace E ↦
      Metric.closedBall (0 : w.Completion) (2 ^ (-(d / 2)))).matrix
  have hΔ : IsCompact Δ := (isCompact_univ_pi fun w ↦ by
    have : ProperSpace w.Completion := ProperSpace.of_locallyCompactSpace w.Completion
    exact isCompact_closedBall _ _).matrix
  refine ⟨(fun q : GL ι (InfiniteAdeleRing E) × Matrix ι ι (InfiniteAdeleRing E) ↦
    S * ((q.1⁻¹ : GL ι _) : Matrix ι ι (InfiniteAdeleRing E))ᴴ * q.2) '' (M ×ˢ Δ),
    (hM.prod hΔ).image ?_, fun V Y e t A hA hY ht ↦ ?_⟩
  · have : Continuous fun q : GL ι (InfiniteAdeleRing E) × Matrix ι ι (InfiniteAdeleRing E) ↦
        ((q.1⁻¹ : GL ι _) : Matrix ι ι (InfiniteAdeleRing E)) :=
      Units.continuous_val.comp (by fun_prop)
    fun_prop
  refine ⟨(A, (((dyadicDiagonal E e).1⁻¹ : GL ι _) : Matrix ι ι (InfiniteAdeleRing E)) *
    (diagonal ((↑t : Set ι)ᶜ.indicator (1 : ι → E))).map (algebraMap E _)),
    ⟨hA, fun i j w _ ↦ ?_⟩, ?_⟩
  · dsimp only
    rw [mem_closedBall_zero_iff, ← Prod.fst_inv, ← dyadicDiagonal_neg, diagonal_map (map_zero _),
      mul_diagonal]
    have h_entry := norm_coe_dyadicDiagonal_fst_apply_le (-e) i j w
    rcases eq_or_ne i j with rfl | hij
    · by_cases hi : i ∈ t
      · simpa [hi] using zpow_nonneg (zero_le_two (α := ℝ)) (-(d / 2))
      · have hle : -e i ≤ -(d / 2) := by have := ht i hi; omega
        rw [Set.indicator_of_mem (by simpa using hi), Pi.one_apply, map_one, mul_one]
        exact h_entry.trans (zpow_le_zpow_right₀ (one_le_two (α := ℝ)) hle)
    · simpa [hij] using zpow_nonneg (zero_le_two (α := ℝ)) (-(d / 2))
  · rw [formDualOff_def, Matrix.map_mul, ← Matrix.mul_assoc,
      V.inv_mul_formDual_map (fun x ↦ algebraMap_star_comm x) V.star_mul_gram_mul_fst
        (by simp [diagonal_mul_diagonal, ← Int.cast_mul, ← Units.val_mul]) ?_ hY]
    · simp only [S, Matrix.mul_assoc]
    · rw [coe_dyadicDiagonal_fst, diagonal_conjTranspose]
      refine congrArg _ (funext fun i ↦ ?_)
      simp only [Pi.star_apply, ← algebraMap_star_comm, star_zpow₀, star_ofNat]

/-- **The truncated dual basis at the finite places.** Let `M` be compact in `GL_n(𝔸_f)`. If a
rational basis `Y` is `x_f A` with `A ∈ M`, then the basis dual to `Y`, with its columns in any set
`t` replaced by zero, lies in a fixed compact set in the coordinates of `x_f`. -/
private theorem exists_isCompact_forall_inv_mul_formDualOff_mem_snd (s : ι → ℤˣ)
    {M : Set (GL ι 𝔸ᶠ[E])} (hM : IsCompact M) :
    ∃ C : Set (Matrix ι ι 𝔸ᶠ[E]), IsCompact C ∧
      ∀ (V : FramedHermitianSpace E s) (Y : GL ι E) (t : Finset ι), ∀ A ∈ M,
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y = V.frame.2 * A →
        ((V.frame.2⁻¹ : GL ι _) : Matrix ι ι 𝔸ᶠ[E]) *
          (V.formDualOff Y t).map (algebraMap E 𝔸ᶠ[E]) ∈ C := by
  -- `Δ` contains the diagonal matrices with entry `0` in `t` and `1` elsewhere.
  let Δ : Set (Matrix ι ι 𝔸ᶠ[E]) := (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]).matrix
  have hΔ : IsCompact Δ := (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 E) (K := E)).matrix
  refine ⟨(fun q : GL ι 𝔸ᶠ[E] × Matrix ι ι 𝔸ᶠ[E] ↦
    ((q.1⁻¹ : GL ι _) : Matrix ι ι 𝔸ᶠ[E])ᴴ * q.2) '' (M ×ˢ Δ),
    (hM.prod hΔ).image ?_, fun V Y t A hA hY ↦ ?_⟩
  · have : Continuous fun q : GL ι 𝔸ᶠ[E] × Matrix ι ι 𝔸ᶠ[E] ↦
        ((q.1⁻¹ : GL ι _) : Matrix ι ι 𝔸ᶠ[E]) :=
      Units.continuous_val.comp (by fun_prop)
    fun_prop
  refine ⟨(A, (diagonal ((↑t : Set ι)ᶜ.indicator (1 : ι → E))).map (algebraMap E _)),
    ⟨hA, ?_⟩, ?_⟩
  · rw [diagonal_map (map_zero _)]
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · by_cases hi : i ∈ t <;> simp [hi, zero_mem, one_mem]
    · simp [hij, zero_mem]
  · rw [formDualOff_def, Matrix.map_mul, ← Matrix.mul_assoc,
      V.inv_mul_formDual_map (D := 1) (fun x ↦ algebraMap_star_comm x) V.star_mul_gram_mul_snd
        (Matrix.one_mul 1) (by simp) (by rw [hY, mul_one])]
    simp

/-- **Bounded truncated dual bases.** For signs `s` there are a finite set `F` of rational matrices
and compact sets `C₁`, `C₂` of matrices over `E_∞` and over `𝔸_f` with the following property.
Every hermitian space `(J, x)` with an adelic frame of signs `s` has a rational basis `Y` and a set
`t` of its columns such that the columns in `t` are isotropic, and the basis `W` dual to `Y`, with
its columns in `t` replaced by zero, satisfies `W* J W ∈ F`, `x_∞⁻¹ W ∈ C₁` and `x_f⁻¹ W ∈ C₂`. -/
theorem exists_isCompact_forall_exists_formDualOff_mem (s : ι → ℤˣ) :
    ∃ (F : Set (Matrix ι ι E)) (C₁ : Set (Matrix ι ι (InfiniteAdeleRing E)))
      (C₂ : Set (Matrix ι ι 𝔸ᶠ[E])), F.Finite ∧ IsCompact C₁ ∧ IsCompact C₂ ∧
      ∀ V : FramedHermitianSpace E s, ∃ (Y : Matrix ι ι E) (t : Finset ι),
        V.IsNondegenerateIsotropicOn Y t ∧
        (V.formDualOff Y t)ᴴ * V.gram * V.formDualOff Y t ∈ F ∧
        ((V.frame.1⁻¹ : GL ι _) : Matrix ι ι (InfiniteAdeleRing E)) *
          (V.formDualOff Y t).map (algebraMap E (InfiniteAdeleRing E)) ∈ C₁ ∧
        ((V.frame.2⁻¹ : GL ι _) : Matrix ι ι 𝔸ᶠ[E]) *
          (V.formDualOff Y t).map (algebraMap E 𝔸ᶠ[E]) ∈ C₂ := by
  obtain ⟨M, d, hM, h_basis⟩ := exists_isCompact_forall_exists_map_eq (E := E) s
  obtain ⟨C₁, hC₁, h_fst⟩ :=
    exists_isCompact_forall_inv_mul_formDualOff_mem_fst s (hM.image continuous_fst) d
  obtain ⟨C₂, hC₂, h_snd⟩ :=
    exists_isCompact_forall_inv_mul_formDualOff_mem_snd s (hM.image continuous_snd)
  -- The Gram matrices are rational and lie in a compact set, so there are finitely many.
  let D₁ := (fun c ↦ cᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * c) '' C₁
  let D₂ := (fun c : Matrix ι ι 𝔸ᶠ[E] ↦ cᴴ * c) '' C₂
  have hD : IsCompact (D₁ ×ˢ D₂) := (hC₁.image (by fun_prop)).prod (hC₂.image (by fun_prop))
  refine ⟨{G | G.map (algebraMap E (InfiniteAdeleRing E)) ∈ D₁ ∧ G.map (algebraMap E 𝔸ᶠ[E]) ∈ D₂},
    C₁, C₂, (finite_setOf_map_mem_of_isCompact
      (hD.image (Matrix.prodHomeomorph ι ι _ _).symm.continuous)).subset
        fun G hG ↦ ⟨(_, _), hG, Matrix.ext fun i j ↦ Prod.ext (by simp) (by simp)⟩,
    hC₁, hC₂, fun V ↦ ?_⟩
  obtain ⟨Y, e, A, hA, hY₁, hY₂, h_orth⟩ := h_basis V
  let t : Finset ι := {j | 2 * e j < d}
  have h₁ := h_fst V Y e t A.1 ⟨A, hA, rfl⟩ hY₁ fun i hi ↦ by simpa [t] using hi
  have h₂ := h_snd V Y t A.2 ⟨A, hA, rfl⟩ hY₂
  refine ⟨Y, t, ⟨(isUnit_iff_isUnit_det _).1 ((isUnit_star.2 Y.isUnit).mul V.isUnit_gram),
    fun i hi j hj ↦ ?_⟩, ⟨⟨_, h₁, ?_⟩, ⟨_, h₂, ?_⟩⟩, h₁, h₂⟩
  · have h := h_orth i j (by simp [t] at hi hj; omega)
    rw [conjTranspose_mul_mul_apply] at h
    exact (V.gramForm_apply _ _).trans h
  · simpa only [GeneralLinearGroup.coe_inv] using
      V.conjTranspose_inv_mul_mul_of_star_mul V.star_mul_gram_mul_fst _ _
  · simpa only [GeneralLinearGroup.coe_inv, Matrix.mul_one] using
      V.conjTranspose_inv_mul_mul_of_star_mul V.star_mul_gram_mul_snd _ _

end TauCeti.FramedHermitianSpace
