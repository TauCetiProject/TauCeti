/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InnerProduct
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.GroupTheory.DoubleCoset.Norm
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Conjugate squared norms of algebraic modular forms

Let `E` be a CM field, `V` a framed hermitian space over `E`, and `φ` an algebraic modular form on
the unitary group of `V` of level `K` and character `χ`, with values in a complex representation
`W`. Given complex coordinates `e : W →ₗ[ℂ] (J → ℂ)` and a rational matrix `Q : Matrix J J ℚ`,
the **conjugate Gram pairing** of `φ` at an automorphism `σ : ℂ ≃+* ℂ` is the stabiliser-weighted
double-coset class sum of real parts of Gram pairings

`‖φ‖²_σ = ∑_{Γ g K} (σ(e(φ(g)))ᴴ Q σ(e(φ(g)))).re / #Γ_g`,

implemented as `TauCeti.FramedHermitianSpace.levelFormNormSqAt`. When `Q` is positive semidefinite
over `ℂ`, this sum is nonnegative (`levelFormNormSqAt_nonneg`), and when `Q` represents the inner
product on `W` it recovers at `σ = id` the weighted class sum of squared pointwise norms
(`levelFormNormSqAt_refl`); for finitely many classes with finite stabilisers, injective
coordinates, and positive definite `Q`, it is strictly positive on nonzero forms
(`levelFormNormSqAt_pos`).

For any level with finitely many classes and any positive semidefinite rational Gram matrix `Q`
representing the inner product on `W`, the conjugate of the weighted class-sum inner product
satisfies the Cauchy–Schwarz bound
`‖σ (S_{Γ,K}(⟪φ', φ⟫))‖ ≤ √(‖φ‖²_σ) · √(‖φ'‖²_{conj ∘ σ ∘ conj})`
(`norm_map_doubleCosetClassSum_inner_le`).

## Main definitions

* `TauCeti.FramedHermitianSpace.levelFormNormSqAt`: the stabiliser-weighted conjugate Gram pairing
  of an algebraic modular form with respect to complex coordinates `e` and a rational matrix `Q`
  (the conjugate squared norm `‖φ‖²_σ` when `Q` is positive definite and represents the inner
  product on `W`, with finitely many classes and finite stabilisers).

## Main results

* `TauCeti.FramedHermitianSpace.levelFormNormSqAt_eq_finsum`: independence of double-coset
  representatives when `V.coefficientRep ρ` preserves the real part of the `σ`-conjugated Gram
  self-pairing and `σ ∘ χ` takes values of norm `1`.
* `TauCeti.FramedHermitianSpace.levelFormNormSqAt_nonneg`,
  `TauCeti.FramedHermitianSpace.levelFormNormSqAt_pos`,
  `TauCeti.FramedHermitianSpace.levelFormNormSqAt_eq_zero_iff`: nonnegativity for positive
  semidefinite `Q`, and strict positivity / zero characterization for positive definite `Q`,
  injective `e`, and finitely many classes with finite stabilisers.
* `TauCeti.FramedHermitianSpace.levelFormNormSqAt_eq_re_levelClassCoord`: at a free level with
  finitely many double cosets, `levelFormNormSqAt` equals the real part of the Gram pairing of
  `1 ⊗ₖ Q` on the conjugated class coordinates.
* `TauCeti.FramedHermitianSpace.norm_map_doubleCosetClassSum_inner_le`: Cauchy–Schwarz for field
  conjugates of weighted class-sum inner products.
* `TauCeti.FramedHermitianSpace.norm_map_levelClassInnerProductSpace_inner_le`: specialization to
  the class inner product at a free level with finitely many double cosets.

## Provenance

This adapts `New.LevelPlaces.LevelForm.normSqAt`,
`New.LevelPlaces.LevelForm.normSqAt_eq_re_valueCoord`, and
`New.LevelPlaces.LevelForm.norm_map_inner_le` of `Lib/Adelic/AutomorphicForms/PAdicGauge.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open Matrix NumberField
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

section Basic

variable {W : Type*} [AddCommMonoid W] [Module ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
  {J : Type*} [Fintype J]

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- The stabiliser-weighted double-coset class sum of the real parts of the Gram pairings of the
conjugated coordinate values `σ ∘ e (φ g)` with respect to complex coordinates `e : W →ₗ[ℂ] (J → ℂ)`
and a rational matrix `Q : Matrix J J ℚ`, evaluated at the chosen double-coset representatives
`q.out`. In general the value depends on the choice of representatives; when `V.coefficientRep ρ`
preserves the real part of the `σ`-conjugated Gram self-pairing and `‖σ (χ k)‖ = 1` for all `k`,
any choice of representatives gives the same sum (`levelFormNormSqAt_eq_finsum`). When in addition
`Q` is positive definite and represents the inner product on `W`, and there are finitely many
classes with finite stabilisers, this is the conjugate squared norm `‖φ‖²_σ` of `φ` at `σ`.
Classes with infinite stabiliser contribute `0`, and the sum is `0` if its summand has infinite
support. -/
def levelFormNormSqAt (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ) (σ : ℂ ≃+* ℂ)
    (φ : Forms) : ℝ :=
  doubleCosetClassSum V.finiteRationalPoints K fun g ↦
    (star (σ ∘ e (φ.val.val g)) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val g)))).re

/-- The defining weighted class-sum formula for `levelFormNormSqAt`. -/
theorem levelFormNormSqAt_def (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ) (σ : ℂ ≃+* ℂ)
    (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ φ =
      doubleCosetClassSum V.finiteRationalPoints K fun g ↦
        (star (σ ∘ e (φ.val.val g)) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val g)))).re :=
  (rfl)

/-- The conjugate Gram pairing of the zero form is zero. -/
@[simp] theorem levelFormNormSqAt_zero (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ) (σ : ℂ ≃+* ℂ) :
    V.levelFormNormSqAt ρ K χ e Q σ 0 = 0 := by
  simp only [levelFormNormSqAt, ZeroMemClass.coe_zero, doubleCosetClassSum_def]
  have h0 : (σ ∘ (0 : J → ℂ)) = 0 := by ext j; simp
  simp [h0]

/-- Scaling a form by `c : ℂ` scales `levelFormNormSqAt` by `‖σ c‖ ^ 2`. -/
@[simp] theorem levelFormNormSqAt_smul (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ) (σ : ℂ ≃+* ℂ)
    (c : ℂ) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ (c • φ) =
      ‖σ c‖ ^ 2 * V.levelFormNormSqAt ρ K χ e Q σ φ := by
  rw [levelFormNormSqAt_def, levelFormNormSqAt_def]
  have hfn : (fun g ↦ (star (σ ∘ e ((c • φ).val.val g)) ⬝ᵥ
      (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e ((c • φ).val.val g)))).re) =
    (‖σ c‖ ^ 2) • fun g ↦ (star (σ ∘ e (φ.val.val g)) ⬝ᵥ
      (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val g)))).re := funext fun g ↦ by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, map_smul,
      TauCeti.map_comp_smul, ← RCLike.re_eq_complex_re, Matrix.re_star_smul_dotProduct_mulVec_smul]
  rw [hfn, doubleCosetClassSum_smul, smul_eq_mul]

/-- When `V.coefficientRep ρ` preserves the real part of the `σ`-conjugated Gram self-pairing and
`σ ∘ χ` takes values of norm `1`, `levelFormNormSqAt` is independent of the choice of double-coset
representatives. -/
theorem levelFormNormSqAt_eq_finsum (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ) (σ : ℂ ≃+* ℂ)
    (hρ : ∀ (γ : unitaryGroupOf V.gram) (x : W),
      (star (σ ∘ e (V.coefficientRep ρ γ x)) ⬝ᵥ
        (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (V.coefficientRep ρ γ x)))).re =
      (star (σ ∘ e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e x))).re)
    (hχ : ∀ k : K, ‖σ (χ k)‖ = 1)
    (c : Classes → finiteAdelicUnitaryGroup E ι)
    (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints K (c q) = q) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ φ =
      ∑ᶠ q : Classes,
        (Nat.card (mackeySubgroup (c q) K V.finiteRationalPoints) : ℚ)⁻¹ •
          (star (σ ∘ e (φ.val.val (c q))) ⬝ᵥ
            (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val (c q))))).re := by
  rw [levelFormNormSqAt_def]
  refine doubleCosetClassSum_eq_finsum ?_ ?_ c hc
  · intro γ hγ g
    rw [V.finiteRationalPoints_def] at hγ
    obtain ⟨a, rfl⟩ := hγ
    rw [Representation.mem_coindV.mp φ.val.property a g]
    exact hρ a (φ.val.val g)
  · intro k hk g
    have hφ := (V.mem_algebraicModularFormsOfLevel_iff ρ).mp φ.property
    rw [hφ.2 ⟨k, hk⟩ g, map_smul, TauCeti.map_comp_smul, ← RCLike.re_eq_complex_re,
      Matrix.re_star_smul_dotProduct_mulVec_smul, hχ ⟨k, hk⟩, one_pow, one_mul]

/-- When the complexified Gram matrix is positive semidefinite, `levelFormNormSqAt` is
nonnegative. -/
theorem levelFormNormSqAt_nonneg (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)
    (hQ : (Q.map (algebraMap ℚ ℂ)).PosSemidef) (σ : ℂ ≃+* ℂ) (φ : Forms) :
    0 ≤ V.levelFormNormSqAt ρ K χ e Q σ φ := by
  rw [levelFormNormSqAt_def, doubleCosetClassSum_def]
  refine finsum_nonneg fun q ↦ ?_
  rw [Rat.smul_def]
  exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg _)).1

/-- For finitely many classes with finite stabilisers, injective coordinates, and a positive
definite rational Gram matrix, `levelFormNormSqAt` vanishes if and only if the form is zero. -/
theorem levelFormNormSqAt_eq_zero_iff [Finite Classes]
    [∀ q : Classes, Finite (mackeySubgroup q.out K V.finiteRationalPoints)]
    (e : W →ₗ[ℂ] (J → ℂ)) (he : Function.Injective e) (Q : Matrix J J ℚ)
    (hQ : (Q.map (algebraMap ℚ ℂ)).PosDef) (σ : ℂ ≃+* ℂ) {φ : Forms} :
    V.levelFormNormSqAt ρ K χ e Q σ φ = 0 ↔ φ = 0 := by
  classical
  let : Fintype Classes := Fintype.ofFinite Classes
  constructor
  · intro h
    rw [levelFormNormSqAt_def, doubleCosetClassSum_def, finsum_eq_sum_of_fintype,
      Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ by
        rw [Rat.smul_def]
        exact mul_nonneg (by positivity)
          (Complex.nonneg_iff.mp (hQ.posSemidef.dotProduct_mulVec_nonneg _)).1] at h
    refine V.algebraicModularFormsOfLevel_ext ρ (fun q ↦ q.out) DoubleCoset.out_eq' fun q ↦ ?_
    have hq := h q (Finset.mem_univ q)
    rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, mul_eq_zero] at hq
    have hcard : (0 : ℝ) < Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) :=
      Nat.cast_pos.mpr Nat.card_pos
    have hre : (star (σ ∘ e (φ.val.val q.out)) ⬝ᵥ
        (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val q.out)))).re = 0 :=
      hq.resolve_left (inv_ne_zero hcard.ne')
    have hv : σ ∘ e (φ.val.val q.out) = 0 := by
      by_contra hne
      exact (Complex.pos_iff.mp (hQ.dotProduct_mulVec_pos hne)).1.ne' hre
    exact he (by ext j; exact σ.injective (by simpa [Function.comp_apply] using congrFun hv j))
  · rintro rfl
    exact V.levelFormNormSqAt_zero ρ K χ e Q σ

/-- For finitely many classes with finite stabilisers, injective coordinates, and a positive
definite rational Gram matrix, the conjugate squared norm of a nonzero form is strictly
positive. -/
theorem levelFormNormSqAt_pos [Finite Classes]
    [∀ q : Classes, Finite (mackeySubgroup q.out K V.finiteRationalPoints)]
    (e : W →ₗ[ℂ] (J → ℂ)) (he : Function.Injective e) (Q : Matrix J J ℚ)
    (hQ : (Q.map (algebraMap ℚ ℂ)).PosDef) (σ : ℂ ≃+* ℂ) {φ : Forms} (hφ : φ ≠ 0) :
    0 < V.levelFormNormSqAt ρ K χ e Q σ φ :=
  lt_of_le_of_ne (V.levelFormNormSqAt_nonneg ρ K χ e Q hQ.posSemidef σ φ)
    (Ne.symm (mt (V.levelFormNormSqAt_eq_zero_iff ρ K χ e he Q hQ σ).mp hφ))

/-- At a free level with finitely many classes, `levelFormNormSqAt` is the unweighted sum over the
double cosets of the real parts of the Gram pairings of the conjugated representative values. -/
theorem levelFormNormSqAt_eq_sum_of_free [Fintype Classes]
    (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ φ =
      ∑ q : Classes,
        (star (σ ∘ e (φ.val.val q.out)) ⬝ᵥ
          (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val q.out)))).re := by
  rw [levelFormNormSqAt_def, doubleCosetClassSum_def, finsum_eq_sum_of_fintype]
  simp only [hfree, Nat.cast_one, inv_one, one_smul]

/-- At a free level with finitely many double cosets, `levelFormNormSqAt` is the real part of the
Gram pairing of the block-diagonal matrix `1 ⊗ₖ Q` on the conjugated class coordinates
`σ ∘ V.levelClassCoord ρ K χ e φ`. -/
theorem levelFormNormSqAt_eq_re_levelClassCoord [Fintype Classes] [DecidableEq Classes]
    (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ φ =
      (star (σ ∘ V.levelClassCoord ρ K χ e φ) ⬝ᵥ
        (((1 : Matrix Classes Classes ℂ) ⊗ₖ Q.map (algebraMap ℚ ℂ)) *ᵥ
          (σ ∘ V.levelClassCoord ρ K χ e φ))).re := by
  rw [V.levelFormNormSqAt_eq_sum_of_free ρ K χ e Q hfree,
    Matrix.dotProduct_one_kronecker_mulVec, Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Pi.star_def, Function.comp_def, levelClassCoord_apply]

end Basic

section AddCommGroup

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
  {J : Type*} [Fintype J]

local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- Negating a form does not change `levelFormNormSqAt`. -/
@[simp] theorem levelFormNormSqAt_neg (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ) (σ : ℂ ≃+* ℂ)
    (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ (-φ) = V.levelFormNormSqAt ρ K χ e Q σ φ := by
  rw [← neg_one_smul ℂ φ, V.levelFormNormSqAt_smul]
  simp

end AddCommGroup

section SeminormedInnerProduct

variable {W : Type*} [SeminormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
  {J : Type*} [Fintype J]

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- At the identity automorphism, when `Q` represents the inner product on `W`, `levelFormNormSqAt`
is the weighted class sum of the squared pointwise norms. -/
@[simp] theorem levelFormNormSqAt_refl (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q (RingEquiv.refl ℂ) φ =
      doubleCosetClassSum V.finiteRationalPoints K fun g ↦ ‖φ.val.val g‖ ^ 2 := by
  rw [levelFormNormSqAt_def]
  congr 1
  ext g
  simp only [Function.comp_def, RingEquiv.refl_apply, ← hinner]
  simpa only [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) (φ.val.val g)

/-- **Cauchy–Schwarz for conjugates of class-sum inner products.** Let `Q` be a rational matrix
that is positive semidefinite over `ℂ` and represents the inner product of `W` in the coordinates
`e`, and let `‖φ‖²_σ` denote `levelFormNormSqAt ρ K χ e Q σ φ`. For forms `φ'`, `φ` of a level
with finitely many classes and an automorphism `σ` of `ℂ`,
`‖σ (S_{Γ,K}(⟪φ', φ⟫))‖ ≤ √(‖φ‖²_σ) · √(‖φ'‖²_{conj ∘ σ ∘ conj})`. -/
theorem norm_map_doubleCosetClassSum_inner_le [Finite Classes]
    (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)
    (hQ : (Q.map (algebraMap ℚ ℂ)).PosSemidef)
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (σ : ℂ ≃+* ℂ) (φ' φ : Forms) :
    ‖σ (doubleCosetClassSum V.finiteRationalPoints K fun g ↦ ⟪φ'.val.val g, φ.val.val g⟫_ℂ)‖ ≤
      √(V.levelFormNormSqAt ρ K χ e Q σ φ) *
        √(V.levelFormNormSqAt ρ K χ e Q
          (((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut) φ') := by
  have hτ : (((starRingEnd ℂ).comp σ.toRingHom).comp (starRingEnd ℂ) : ℂ → ℂ) =
      (((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut : ℂ → ℂ) := by
    ext z
    simp only [RingHom.comp_apply, RingEquiv.trans_apply, RingEquiv.coe_toRingHom,
      starRingEnd_apply, starRingAut_apply]
  simp_rw [hinner]
  simpa only [levelFormNormSqAt_def, RingEquiv.coe_toRingHom, RCLike.re_eq_complex_re, hτ] using
    norm_map_doubleCosetClassSum_star_dotProduct_mulVec_le (Γ := V.finiteRationalPoints) (K := K)
      Q hQ σ.toRingHom (fun g ↦ e (φ'.val.val g)) (fun g ↦ e (φ.val.val g))

end SeminormedInnerProduct

section NormedInnerProduct

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
  {J : Type*} [Fintype J]

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- Let `Q` be a rational matrix that is positive semidefinite over `ℂ` and represents the inner
product of `W` in the coordinates `e`, and let `‖φ‖²_σ` denote `levelFormNormSqAt ρ K χ e Q σ φ`.
At a free level with finitely many classes, Cauchy–Schwarz bounds conjugates of the class inner
product: `‖σ ⟪φ', φ⟫_ℂ‖ ≤ √(‖φ‖²_σ) · √(‖φ'‖²_{conj ∘ σ ∘ conj})`. -/
theorem norm_map_levelClassInnerProductSpace_inner_le [Fintype Classes]
    (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)
    (hQ : (Q.map (algebraMap ℚ ℂ)).PosSemidef)
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (φ' φ : Forms) :
    letI := V.levelClassNormedAddCommGroup ρ K χ
    letI := V.levelClassInnerProductSpace ρ K χ
    ‖σ ⟪φ', φ⟫_ℂ‖ ≤
      √(V.levelFormNormSqAt ρ K χ e Q σ φ) *
        √(V.levelFormNormSqAt ρ K χ e Q
          (((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut) φ') := by
  let := V.levelClassNormedAddCommGroup ρ K χ
  let := V.levelClassInnerProductSpace ρ K χ
  rw [V.levelClassInnerProductSpace_inner_eq_doubleCosetClassSum ρ K χ φ' φ hfree]
  exact V.norm_map_doubleCosetClassSum_inner_le ρ K χ e Q hQ hinner σ φ' φ

end NormedInnerProduct

end TauCeti.FramedHermitianSpace
