/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.FrameAction
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DualBasis.Bounded
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.NormalForm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.TruncatedDualBasis
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact
import TauCeti.NumberTheory.NumberField.Global.Adeles.DyadicCount
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.DyadicDiagonal

/-!
# Siegel sets for a complete isotropic splitting

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, `V` a
hermitian space with an adelic frame of signs `s`, and `P` a complete isotropic splitting of `V`
along `p`. For `t : p → ℤ` let `a_t` be the adelic Levi element of the diagonal matrix with entries
`2 ^ t i` at the infinite places and `1` at the finite places
(`Matrix.CompleteSplitting.dyadicLevi`). This file proves that there is a compact set `Ω ⊆ G(s)`
with `G(s) = U(J)(E⁺) · {a_t | t ≥ 0} · Ω`.

The parabolic normal form
(`TauCeti.IsotropicSplitting.exists_isCompact_parabolic_normal_form`) gives such a decomposition
with `t ∈ ℤ^p`, for the Lagrangian `γ k` of any rational isometry `γ`. For the Lagrangian of a
truncated reduced dual basis at `g`
(`TauCeti.FramedHermitianSpace.exists_isCompact_forall_exists_formDualOff_mem`) the exponents are
bounded below: the frame of that Lagrangian is bounded at `g`, so the scaled rational matrix which
expresses it in the normal form is bounded, and a rational matrix with a small row is singular.

## Main results

* `TauCeti.IsotropicSplitting.exists_isCompact_forall_exists_eq_mul_adelicLevi_mul`: the
  decomposition for an isotropic splitting whose core is zero.
* `Matrix.CompleteSplitting.exists_isCompact_forall_exists_eq_mul_dyadicLevi_mul`: the
  decomposition `g = γ a_t κ`, with `t ≥ 0` and `κ` in a fixed compact set.

## Attribution

Adapted from `New.SiegelWeil.exists_siegel_set` in `src/Lib/SiegelWeil/Formula/WeilRange.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). The proof
is the same; the bounded matrices are followed here through the action on adelic vectors.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30.
* R. Godement, *Domaines fondamentaux des groupes arithmétiques*, Séminaire Bourbaki 257 (1963).
-/

public section

open IsDedekindDomain Matrix NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

omit [NumberField E] [IsCMField E] [DecidableEq p] in
/-- If `δ Z = K Y` for rational matrices, then `x⁻¹ δ x g` carries the column `(x g)⁻¹ Z_j` to
`x⁻¹ K Y_j`. -/
private theorem conj_mul_mulVec_inv_mulVec {R : Type*} [CommRing R] (φ : E →+* R) {x g : GL n R}
    {δ : GL n E} {Z K : Matrix n p E} {Y : Matrix p p E} (h : (δ : Matrix n n E) * Z = K * Y)
    (j : p) :
    ((x⁻¹ * GeneralLinearGroup.map φ δ * x * g : GL n R) : Matrix n n R) *ᵥ
        (((x * g)⁻¹ : GL n R) : Matrix n n R) *ᵥ (φ ∘ Z.col j) =
      (((x⁻¹ : GL n R) : Matrix n n R) * K.map φ) *ᵥ (φ ∘ Y.col j) := by
  have hx : x⁻¹ * GeneralLinearGroup.map φ δ * x * g * (x * g)⁻¹ =
      x⁻¹ * GeneralLinearGroup.map φ δ := by group
  have h_map : (GeneralLinearGroup.map φ δ : Matrix n n R) * Z.map φ = K.map φ * Y.map φ :=
    (Matrix.map_mul ..).symm.trans ((congrArg (Matrix.map · φ) h).trans (Matrix.map_mul ..))
  calc _ = ((x⁻¹ : GL n R) : Matrix n n R) *ᵥ
        ((GeneralLinearGroup.map φ δ : Matrix n n R) * Z.map φ).col j := by
        rw [mulVec_mulVec, ← Units.val_mul, hx, Units.val_mul, ← mulVec_mulVec,
          col_mul_eq_mulVec_col]
        -- the columns of `Z.map φ` are the images of the columns of `Z`
        rfl
    _ = _ := by
        rw [h_map, col_mul_eq_mulVec_col, mulVec_mulVec]
        -- the columns of `Y.map φ` are the images of the columns of `Y`
        rfl

/-- **The normal form acts on a frame of the Lagrangian by scaled rational matrices.** Let
`δ⁻¹ Z = k Y` for rational matrices. Then `κ = a_e n(ν)⁻¹ δ⁻¹ g` carries the `j`-th column of
`(x g)⁻¹ Z` to a vector along `k` whose `i`-th coordinate is `2_∞ ^ e i * Y i j`. -/
private theorem kCoordVec_normalForm_smul {j₀ : Eˣ} (hj : star (j₀ : E) = -j₀)
    (g : adelicUnitaryGroup E s) {δ : unitaryGroupOf V.gram} (e : p → ℤ)
    (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) {Z : Matrix n p E}
    {Y : Matrix p p E} (h : (((δ⁻¹ : unitaryGroupOf V.gram) : GL n E) : Matrix n n E) * Z = D.k * Y)
    (i j : p) :
    let u := D.kCoordVec ((D.adelicLevi (dyadicDiagonal E e, 1) *
      (D.adelicUnipotent hj 0 ν)⁻¹ * V.rationalEmbedding δ⁻¹ * g) •
        ((((V.frame.1 * g.val.1)⁻¹ : GL n _) : Matrix n n _) *ᵥ
            (algebraMap E (InfiniteAdeleRing E) ∘ Z.col j),
          (((V.frame.2 * g.val.2)⁻¹ : GL n _) : Matrix n n _) *ᵥ
            (algebraMap E 𝔸ᶠ[E] ∘ Z.col j)))
    ((u.1 i, u.2 i) : 𝔸[E]) = ((twoInf E ^ e i : 𝔸[E]ˣ) : 𝔸[E]) * algebraMap E 𝔸[E] (Y i j) := by
  intro u
  have hrat : (V.rationalEmbedding δ⁻¹ * g) •
      ((((V.frame.1 * g.val.1)⁻¹ : GL n _) : Matrix n n _) *ᵥ
          (algebraMap E (InfiniteAdeleRing E) ∘ Z.col j),
        (((V.frame.2 * g.val.2)⁻¹ : GL n _) : Matrix n n _) *ᵥ
          (algebraMap E 𝔸ᶠ[E] ∘ Z.col j)) =
      D.kVec (algebraMap E (InfiniteAdeleRing E) ∘ Y.col j, algebraMap E 𝔸ᶠ[E] ∘ Y.col j) := by
    rw [adelicUnitaryGroup.smul_eq_mulVec, kVec_apply, infiniteSplitting_k, finiteSplitting_k,
      Subgroup.coe_mul, V.coe_rationalEmbedding, ← GeneralLinearGroup.coe_inv,
      ← GeneralLinearGroup.coe_inv]
    exact Prod.ext (conj_mul_mulVec_inv_mulVec _ h j) (conj_mul_mulVec_inv_mulVec _ h j)
  have hfix (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
      (D.adelicUnipotent hj 0 ν)⁻¹ • D.kVec b = D.kVec b := by
    rw [inv_smul_eq_iff, adelicUnipotent_smul_kVec]
  have hu : u = Prod.adelicMulVec (((dyadicDiagonal E e).1 : Matrix p p _),
      ((dyadicDiagonal E e).2 : Matrix p p _))
        (algebraMap E (InfiniteAdeleRing E) ∘ Y.col j, algebraMap E 𝔸ᶠ[E] ∘ Y.col j) := by
    simp only [u]
    rw [mul_assoc, mul_smul, mul_smul, hrat, hfix, adelicLevi_smul_kVec, kCoordVec_kVec]
  rw [hu, Prod.adelicMulVec_apply, coe_twoInf_zpow]
  refine Prod.ext ?_ ?_
  · simp [mulVec_diagonal]
  · simp

/-- **Bounded exponents.** For compact sets `K` in `G(s)` and `C₁`, `C₂` of adelic matrices and a
finite set `T` of rational matrices there is `c : p → ℤ` with the following property. Suppose that
`κ = a_e n(ν)⁻¹ δ⁻¹ g` lies in `K`, that `δ⁻¹ W R = k Y` with `Y` invertible, that `R ∈ T`, and that
`(x g)⁻¹ W` lies in `C₁` and `C₂`. Then `e i ≤ -c i`. -/
private theorem exists_forall_le_neg {j₀ : Eˣ} (hj : star (j₀ : E) = -j₀)
    {K : Set (adelicUnitaryGroup E s)} (hK : IsCompact K)
    {C₁ : Set (Matrix n n (InfiniteAdeleRing E))} {C₂ : Set (Matrix n n 𝔸ᶠ[E])}
    (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) {T : Set (Matrix n p E)} (hT : T.Finite) :
    ∃ c : p → ℤ, ∀ (g : adelicUnitaryGroup E s) (δ : unitaryGroupOf V.gram) (e : p → ℤ)
      (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (W : Matrix n n E)
      (R : Matrix n p E) (Y : GL p E),
      D.adelicLevi (dyadicDiagonal E e, 1) * (D.adelicUnipotent hj 0 ν)⁻¹ *
        V.rationalEmbedding δ⁻¹ * g ∈ K →
      (((δ⁻¹ : unitaryGroupOf V.gram) : GL n E) : Matrix n n E) * (W * R) =
        D.k * (Y : Matrix p p E) → R ∈ T →
      (((V.frame.1 * g.val.1)⁻¹ : GL n _) : Matrix n n _) *
        W.map (algebraMap E (InfiniteAdeleRing E)) ∈ C₁ →
      (((V.frame.2 * g.val.2)⁻¹ : GL n _) : Matrix n n _) *
        W.map (algebraMap E 𝔸ᶠ[E]) ∈ C₂ → ∀ i, e i ≤ -c i := by
  -- `Φ R i j` is the `i`-th coordinate along `k` of `κ` applied to the `j`-th column of `c R`.
  let u (R : Matrix n p E) (j : p)
      (q : adelicUnitaryGroup E s × Matrix n n (InfiniteAdeleRing E) × Matrix n n 𝔸ᶠ[E]) :=
    D.kCoordVec (q.1 • (q.2.1 *ᵥ (algebraMap E (InfiniteAdeleRing E) ∘ R.col j),
      q.2.2 *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ R.col j)))
  let Φ (R : Matrix n p E) (i j : p)
      (q : adelicUnitaryGroup E s × Matrix n n (InfiniteAdeleRing E) × Matrix n n 𝔸ᶠ[E]) : 𝔸[E] :=
    ((u R j q).1 i, (u R j q).2 i)
  have hu (R : Matrix n p E) (j : p) : Continuous (u R j) :=
    D.kCoordVec.continuous.comp (continuous_fst.smul (by fun_prop))
  have hΦ (R : Matrix n p E) (i j : p) : Continuous (Φ R i j) :=
    ((continuous_apply i).comp (continuous_fst.comp (hu R j))).prodMk
      ((continuous_apply i).comp (continuous_snd.comp (hu R j)))
  choose c hc using fun i ↦ exists_forall_lt_eq_zero_of_twoInf_zpow_mul_mem (K := E)
    (B := ⋃ R ∈ T, ⋃ j, Φ R i j '' (K ×ˢ C₁ ×ˢ C₂)) (hT.isCompact_biUnion fun R _ ↦
      isCompact_iUnion fun j ↦ (hK.prod (hC₁.prod hC₂)).image (hΦ R i j))
  refine ⟨c, fun g δ e ν W R Y hκ hY hR h₁ h₂ i ↦ le_neg.1 (not_lt.1 fun hi ↦ ?_)⟩
  -- Otherwise the row `i` of `Y` vanishes.
  refine Y.det_ne_zero (det_eq_zero_of_row_eq_zero i fun j ↦ hc i _ hi _ ?_)
  refine Set.mem_iUnion₂.2 ⟨R, hR, Set.mem_iUnion.2 ⟨j, (_, _, _), ⟨hκ, h₁, h₂⟩, ?_⟩⟩
  have h_inf : W.map (algebraMap E (InfiniteAdeleRing E)) *ᵥ
      (algebraMap E (InfiniteAdeleRing E) ∘ R.col j) =
        algebraMap E (InfiniteAdeleRing E) ∘ (W * R).col j := by
    rw [col_mul_eq_mulVec_col]
    exact funext fun k ↦ (RingHom.map_mulVec ..).symm
  have h_fin : W.map (algebraMap E 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ R.col j) =
      algebraMap E 𝔸ᶠ[E] ∘ (W * R).col j := by
    rw [col_mul_eq_mulVec_col]
    exact funext fun k ↦ (RingHom.map_mulVec ..).symm
  simp only [Φ, u, ← mulVec_mulVec, h_inf, h_fin, neg_neg]
  exact D.kCoordVec_normalForm_smul hj g e ν hY i j

/-- **Contracting the unipotent part.** For compact `N` and `K`, all products `n(ν) a_{-e} κ` with
`(ν, κ) ∈ N` and `e i ≤ -c i` lie in `a_t Ω` with `t i = -e i - c i ≥ 0`, for one compact `Ω`. -/
private theorem exists_isCompact_forall_adelicUnipotent_mul_eq {j₀ : Eˣ}
    (hj : star (j₀ : E) = -j₀)
    {N : Set ((Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) × adelicUnitaryGroup E s)}
    (hN : IsCompact N) (c : p → ℤ) :
    ∃ Ω : Set (adelicUnitaryGroup E s), IsCompact Ω ∧ ∀ (t : p → ℕ), ∀ q ∈ N, ∃ κ ∈ Ω,
      D.adelicUnipotent hj 0 q.1 * D.adelicLevi (dyadicDiagonal E (fun i ↦ t i + c i), 1) * q.2 =
        D.adelicLevi (dyadicDiagonal E (fun i ↦ (t i : ℤ)), 1) * κ := by
  -- `B` contains the diagonal matrices with entries `2 ^ (-t i)`, `t ≥ 0`.
  let B : Set (Matrix p p (InfiniteAdeleRing E)) :=
    (Set.univ.pi fun w : InfinitePlace E ↦ Metric.closedBall (0 : w.Completion) 1).matrix
  have hB : IsCompact B := (isCompact_univ_pi fun w ↦ by
    have : ProperSpace w.Completion := ProperSpace.of_locallyCompactSpace w.Completion
    exact isCompact_closedBall _ _).matrix
  let Ψ (r : Matrix p p (InfiniteAdeleRing E) ×
      ((Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) × adelicUnitaryGroup E s)) :
      adelicUnitaryGroup E s :=
    D.adelicUnipotent hj 0 (r.1 * r.2.1.1 * r.1ᴴ, r.2.1.2) *
      (D.adelicLevi (dyadicDiagonal E c, 1) * r.2.2)
  have hΨ : Continuous Ψ :=
    ((D.continuous_adelicUnipotent hj).comp (continuous_const.prodMk (by fun_prop))).mul
      (continuous_const.mul (by fun_prop))
  refine ⟨Ψ '' (B ×ˢ N), (hB.prod hN).image hΨ, fun t q hq ↦ ?_⟩
  set t' : p → ℤ := fun i ↦ t i
  refine ⟨_, ⟨((dyadicDiagonal E (-t')).1, q), ⟨fun i j w _ ↦ ?_, hq⟩, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (norm_coe_dyadicDiagonal_fst_apply_le (-t') i j w).trans ?_
    exact zpow_le_one_of_nonpos₀ (one_le_two (α := ℝ)) (by simp [t'])
  · have hadd : dyadicDiagonal E (fun i ↦ (t i : ℤ) + c i) =
        dyadicDiagonal E t' * dyadicDiagonal E c := dyadicDiagonal_add t' c
    have hmul : D.adelicLevi (dyadicDiagonal E t' * dyadicDiagonal E c, 1) =
        D.adelicLevi (dyadicDiagonal E t', 1) * D.adelicLevi (dyadicDiagonal E c, 1) := by
      rw [← map_mul]
      simp only [Prod.mk_mul_mk, mul_one]
    have hinv : D.adelicLevi (dyadicDiagonal E (-t'), 1) =
        (D.adelicLevi (dyadicDiagonal E t', 1))⁻¹ := by
      rw [dyadicDiagonal_neg, ← map_inv]
      simp only [Prod.inv_mk, inv_one]
    have hconj := D.adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi hj
      (dyadicDiagonal E (-t'), 1) 0 q.1
    simp only [Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero, Matrix.zero_mul, Prod.mk_zero_zero,
      dyadicDiagonal_snd, Units.val_one, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
      at hconj
    simp only [Ψ]
    rw [hadd, hmul, ← hconj, hinv]
    group

/-- **Siegel sets for a splitting with zero core.** Let `E` contain a primitive fourth and a
primitive seventh root of unity. There is a compact set `Ω` such that every `g ∈ G(s)` is
`γ a_t κ` with `γ` a rational isometry, `t : p → ℕ` and `κ ∈ Ω`. -/
theorem exists_isCompact_forall_exists_eq_mul_adelicLevi_mul [IsEmpty n₀] {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) :
    ∃ Ω : Set (adelicUnitaryGroup E s), IsCompact Ω ∧ ∀ g : adelicUnitaryGroup E s,
      ∃ (γ : unitaryGroupOf V.gram) (t : p → ℕ), ∃ κ ∈ Ω,
        g = V.rationalEmbedding γ *
          D.adelicLevi (dyadicDiagonal E (fun i ↦ (t i : ℤ)), 1) * κ := by
  -- A purely imaginary unit of `E` names the unipotent elements.
  obtain ⟨j, hj⟩ := exists_unit_star_eq_neg (NumberField.IsCMField.exists_star_ne_self E)
  obtain ⟨N, hN, h_normal⟩ := D.exists_isCompact_parabolic_normal_form h₄ h₇ hj
  obtain ⟨F, C₁, C₂, hF, hC₁, hC₂, h_dual⟩ :=
    FramedHermitianSpace.exists_isCompact_forall_exists_formDualOff_mem (E := E) s
  -- For each `t` and `G` fix a truncated frame, if there is one.
  choose! r hr using fun (t : Finset n) (G : Matrix n n E)
    (h : ∃ R : Matrix n p E, Matrix.IsTruncatedFrame t G R) ↦ h
  obtain ⟨c, hc⟩ := D.exists_forall_le_neg hj (hN.image continuous_snd) hC₁ hC₂
    ((Set.finite_univ.prod hF).image fun q : Finset n × Matrix n n E ↦ r q.1 q.2)
  obtain ⟨Ω, hΩ, h_contract⟩ := D.exists_isCompact_forall_adelicUnipotent_mul_eq hj hN c
  refine ⟨Ω, hΩ, fun g ↦ ?_⟩
  -- A truncated dual basis `W` at `x g`; the moved space has the same Gram matrix as `V`.
  obtain ⟨M, t, hMt, hG, h₁, h₂⟩ := h_dual (MulOpposite.op g • V)
  have hW : (MulOpposite.op g • V).formDualOff M t = V.formDualOff M t := by
    rw [FramedHermitianSpace.formDualOff_def, FramedHermitianSpace.formDualOff_def,
      FramedHermitianSpace.formDual_def, FramedHermitianSpace.formDual_def,
      FramedHermitianSpace.gram_smul]
  have hMt' : V.IsNondegenerateIsotropicOn M t :=
    ⟨by simpa using hMt.unit_det, fun i hi j hj ↦ by
      simpa only [FramedHermitianSpace.gramForm_apply, FramedHermitianSpace.gram_smul] using
        hMt.isotropic i hi j hj⟩
  rw [hW, FramedHermitianSpace.gram_smul] at hG
  rw [hW, FramedHermitianSpace.frame_smul] at h₁ h₂
  have hR := hr t _ (hMt'.exists_isTruncatedFrame D)
  obtain ⟨γ, hγ⟩ := hR.exists_mul_k_eq_formDualOff_mul hMt'.unit_det D
  obtain ⟨δ, e, Y, ν, hκ, hY⟩ := h_normal g γ
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hγ] at hY
  have he := hc g δ e ν _ _ Y ⟨_, hκ, rfl⟩ hY ⟨(t, _), ⟨Set.mem_univ _, hG⟩, rfl⟩ h₁ h₂
  choose m hm using fun i ↦ Int.eq_ofNat_of_zero_le (sub_nonneg.2 (he i))
  obtain ⟨κ, hκΩ, hκ'⟩ := h_contract m _ hκ
  refine ⟨δ, m, κ, hκΩ, ?_⟩
  have hexp : (fun i ↦ (m i : ℤ) + c i) = -e := funext fun i ↦ by
    have := hm i
    rw [Pi.neg_apply]
    omega
  have hinv : D.adelicLevi (dyadicDiagonal E (-e), 1) =
      (D.adelicLevi (dyadicDiagonal E e, 1))⁻¹ := by
    rw [dyadicDiagonal_neg, ← map_inv]
    simp only [Prod.inv_mk, inv_one]
  rw [mul_assoc, ← hκ', hexp, hinv, map_inv]
  group

end IsotropicSplitting

end TauCeti

namespace Matrix.CompleteSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n p : Type*} [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {V : TauCeti.FramedHermitianSpace E s}

/-- **Siegel sets.** Let the CM field `E` contain a primitive fourth and a primitive seventh root of
unity, and let `P` be a complete splitting of `V` along `p`. There is a compact set `Ω ⊆ G(s)` such
that every `g ∈ G(s)` is `γ a_t κ` with `γ` a rational isometry of `V`, `t : p → ℕ` and `κ ∈ Ω`. -/
theorem exists_isCompact_forall_exists_eq_mul_dyadicLevi_mul (P : CompleteSplitting V.gram p)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) :
    ∃ Ω : Set (TauCeti.adelicUnitaryGroup E s), IsCompact Ω ∧
      ∀ g : TauCeti.adelicUnitaryGroup E s,
        ∃ (γ : unitaryGroupOf V.gram) (t : p → ℕ), ∃ κ ∈ Ω,
          g = V.rationalEmbedding γ * P.dyadicLevi (fun i ↦ (t i : ℤ)) * κ := by
  -- `P` is an isotropic splitting whose core is the standard space over the empty index type.
  let D := P.copy rfl TauCeti.FramedHermitianSpace.gram_standard
  simpa only [dyadicLevi_def, leviElement_apply] using
    D.exists_isCompact_forall_exists_eq_mul_adelicLevi_mul h₄ h₇

end Matrix.CompleteSplitting
