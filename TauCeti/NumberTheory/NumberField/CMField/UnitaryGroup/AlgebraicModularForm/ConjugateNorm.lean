/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.WeylTwistedLattice
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Conjugate squared norms of algebraic modular forms

For an algebraic modular form `φ` on a framed hermitian space `V` with values in a coefficient
space `W`, given coefficient coordinates `e : W →ₗ[ℂ] (J → ℂ)` and a rational Gram matrix
`Q : Matrix J J ℚ`, the conjugate squared norm of `φ` at an automorphism `σ : ℂ ≃+* ℂ` is the
weighted double-coset class sum
`∑_{Γ g K} Re ((σ ∘ e (φ g))ᴴ Q (σ ∘ e (φ g))) / #(Γ ∩ g K g⁻¹)`
(`TauCeti.FramedHermitianSpace.levelFormNormSqAt`).

When `Q` is positive semidefinite over `ℂ`, this norm is nonnegative and satisfies the conjugate
Cauchy–Schwarz inequality for class-sum pairings
(`TauCeti.FramedHermitianSpace.norm_map_doubleCosetClassSum_gramPairing_le`), pairing `σ` with
`conj ∘ σ ∘ conj`. At a level whose class stabilisers are trivial, the conjugate pairing equals the
value-coordinate pairing for the block-diagonal Gram matrix `1 ⊗ₖ Q`
(`TauCeti.FramedHermitianSpace.doubleCosetClassSum_gramPairing_eq_levelClassCoord`), and
`levelFormNormSqAt` agrees with the unweighted sum over classes, with the value-coordinate Gram
norm (`TauCeti.FramedHermitianSpace.levelFormNormSqAt_eq_re_levelClassCoord`), and with
`TauCeti.TwistedLattice.normSqAt` for `twistedLatticeOfLevelForms` and
`weylTwistedLatticeOfLevelForms`.

## Main definitions

* `TauCeti.FramedHermitianSpace.levelFormNormSqAt`: the conjugate squared norm of an algebraic
  modular form as a weighted double-coset class sum.
* `TauCeti.FramedHermitianSpace.weylLevelFormNormSqAt`: the specialization to Weyl-valued forms
  with `WeylCoord.toCoords` and `prodGramMatrix ℚ N μ`.

## Main results

* `TauCeti.FramedHermitianSpace.levelFormNormSqAt_nonneg`: nonnegativity for positive semidefinite
  `Q`.
* `TauCeti.FramedHermitianSpace.norm_map_doubleCosetClassSum_gramPairing_le`: conjugate
  Cauchy–Schwarz for weighted class-sum pairings.
* `TauCeti.FramedHermitianSpace.doubleCosetClassSum_gramPairing_eq_levelClassCoord` and
  `TauCeti.FramedHermitianSpace.levelFormNormSqAt_eq_re_levelClassCoord`: at a free level, the
  class-sum conjugate pairing and conjugate squared norm are computed in `levelClassCoord` with
  Gram matrix `1 ⊗ₖ Q`.
* `TauCeti.FramedHermitianSpace.twistedLatticeOfLevelForms_normSqAt_eq` and
  `TauCeti.FramedHermitianSpace.weylTwistedLatticeOfLevelForms_normSqAt_eq`: at a free
  distinguished level, the twisted lattice's `normSqAt` equals the form's conjugate squared norm.

## Provenance

Adapted from `New.LevelPlaces.LevelForm.normSqAt`, `New.LevelPlaces.LevelForm.norm_map_inner_le`,
`New.norm_map_stdClassSum_gramForm_le`, `New.LevelPlaces.LevelForm.stdClassSum_gramForm_eq`, and
`New.LevelPlaces.LevelForm.normSqAt_eq_re_valueCoord` in
`src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`, generalized to arbitrary framed
hermitian spaces, levels, characters, and rational Gram matrices.
-/

public section
noncomputable section

open Matrix NumberField TauCeti.DualWeylModule
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

section General

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
  {J : Type*} [Fintype J] (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- **Conjugate squared norm of an algebraic modular form.** For an automorphism `σ : ℂ ≃+* ℂ`,
the weighted double-coset class sum of the Gram squared norms `Re ((σ ∘ e (φ g))ᴴ Q (σ ∘ e (φ g)))`
of the `σ`-conjugates of the values of `φ`. -/
def levelFormNormSqAt (σ : ℂ ≃+* ℂ) (φ : Forms) : ℝ :=
  doubleCosetClassSum V.finiteRationalPoints K fun g ↦
    (star (σ ∘ e (φ.val.val g)) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val g)))).re

/-- Definitional unfolding of `levelFormNormSqAt`. -/
theorem levelFormNormSqAt_def (σ : ℂ ≃+* ℂ) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ φ =
      doubleCosetClassSum V.finiteRationalPoints K fun g ↦
        (star (σ ∘ e (φ.val.val g)) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val g)))).re :=
  (rfl)

/-- The conjugate squared norm of the zero form is `0`. -/
@[simp] theorem levelFormNormSqAt_zero (σ : ℂ ≃+* ℂ) :
    V.levelFormNormSqAt ρ K χ e Q σ 0 = 0 := by
  simp [levelFormNormSqAt, doubleCosetClassSum_def]

/-- Scaling a form by `c : ℂ` multiplies its conjugate squared norm at `σ` by `‖σ c‖ ^ 2`. -/
@[simp] theorem levelFormNormSqAt_smul (σ : ℂ ≃+* ℂ) (c : ℂ) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ (c • φ) =
      ‖σ c‖ ^ 2 * V.levelFormNormSqAt ρ K χ e Q σ φ := by
  rw [levelFormNormSqAt_def, levelFormNormSqAt_def, ← smul_eq_mul, ← doubleCosetClassSum_smul]
  congr 1
  funext g
  have hcomp : σ ∘ e ((c • φ).val.val g) = σ c • (σ ∘ e (φ.val.val g)) := by
    funext j
    simp [map_mul]
  rw [hcomp, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Pi.smul_apply, smul_eq_mul]

/-- The conjugate squared norm is nonnegative whenever the rational Gram matrix `Q` is positive
semidefinite over `ℂ`. -/
theorem levelFormNormSqAt_nonneg (hQ : (Q.map (algebraMap ℚ ℂ)).PosSemidef)
    (σ : ℂ ≃+* ℂ) (φ : Forms) :
    0 ≤ V.levelFormNormSqAt ρ K χ e Q σ φ := by
  rw [levelFormNormSqAt_def, doubleCosetClassSum_def]
  refine finsum_nonneg fun q ↦ ?_
  rw [Rat.smul_def]
  refine mul_nonneg (by positivity) ?_
  exact (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg _)).1

/-- **Conjugate Cauchy–Schwarz inequality for class-sum pairings.** For a positive semidefinite
rational Gram matrix `Q` and finitely many double cosets, applying `σ : ℂ ≃+* ℂ` to the weighted
class sum of the Gram pairings of `φ'` and `φ` has norm at most the product of the conjugate norms
of `φ` at `σ` and of `φ'` at `conj ∘ σ ∘ conj`. -/
theorem norm_map_doubleCosetClassSum_gramPairing_le [Finite Classes]
    (hQ : (Q.map (algebraMap ℚ ℂ)).PosSemidef) (σ : ℂ ≃+* ℂ) (φ φ' : Forms) :
    ‖σ (doubleCosetClassSum V.finiteRationalPoints K fun g ↦
      star (e (φ'.val.val g)) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e (φ.val.val g)))‖ ≤
      √(V.levelFormNormSqAt ρ K χ e Q σ φ) *
        √(V.levelFormNormSqAt ρ K χ e Q
          (((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut) φ') := by
  classical
  let := Fintype.ofFinite Classes
  set σ' : ℂ ≃+* ℂ := ((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut
  let w (q : Classes) : ℝ := (Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) : ℝ)⁻¹
  let a (q : Classes) : ℝ :=
    (star (σ ∘ e (φ.val.val q.out)) ⬝ᵥ
      (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val q.out)))).re
  let b (q : Classes) : ℝ :=
    (star (σ' ∘ e (φ'.val.val q.out)) ⬝ᵥ
      (Q.map (algebraMap ℚ ℂ) *ᵥ (σ' ∘ e (φ'.val.val q.out)))).re
  have ha (q : Classes) : 0 ≤ w q * a q :=
    mul_nonneg (by positivity) (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg _)).1
  have hb (q : Classes) : 0 ≤ w q * b q :=
    mul_nonneg (by positivity) (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg _)).1
  have hterm (q : Classes) :
      ‖σ ((Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) : ℚ)⁻¹ •
        (star (e (φ'.val.val q.out)) ⬝ᵥ
          (Q.map (algebraMap ℚ ℂ) *ᵥ e (φ.val.val q.out))))‖ ≤
        √(w q * a q) * √(w q * b q) := by
    have hmap : σ (star (e (φ'.val.val q.out)) ⬝ᵥ
        (Q.map (algebraMap ℚ ℂ) *ᵥ e (φ.val.val q.out))) =
        star (σ' ∘ e (φ'.val.val q.out)) ⬝ᵥ
          (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val q.out))) := by
      simp [σ', dotProduct, mulVec, map_sum, map_mul, starRingAut_apply]
    have hcs := hQ.norm_det_pairing_sq_le (n := Unit)
      (fun _ ↦ σ' ∘ e (φ'.val.val q.out)) (fun _ ↦ σ ∘ e (φ.val.val q.out))
    simp only [Matrix.det_unique, Matrix.of_apply,
      ← Complex.re_eq_norm.mpr (hQ.dotProduct_mulVec_nonneg _)] at hcs
    rw [← Real.sqrt_mul (ha q)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [Rat.smul_def, map_mul, map_ratCast, hmap, norm_mul, mul_pow, Complex.norm_ratCast,
      Rat.cast_inv, Rat.cast_natCast, abs_of_nonneg (by positivity : 0 ≤ w q)]
    calc
      w q ^ 2 * ‖star (σ' ∘ e (φ'.val.val q.out)) ⬝ᵥ
          (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val q.out)))‖ ^ 2
        ≤ w q ^ 2 * (b q * a q) := by gcongr
      _ = w q * a q * (w q * b q) := by ring
  rw [doubleCosetClassSum_def, finsum_eq_sum_of_fintype, map_sum,
    levelFormNormSqAt_def, levelFormNormSqAt_def, doubleCosetClassSum_def, doubleCosetClassSum_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun q _ ↦ hterm q).trans <| by
    simpa only [w, a, b, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast] using
      Real.sum_sqrt_mul_sqrt_le Finset.univ ha hb

/-- At a free level, `levelFormNormSqAt` is the unweighted sum over classes of the Gram squared
norms of the conjugated values at the class representatives. -/
theorem levelFormNormSqAt_eq_sum [Fintype Classes]
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ φ =
      ∑ q : Classes, (star (σ ∘ e (φ.val.val q.out)) ⬝ᵥ
        (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val q.out)))).re := by
  rw [levelFormNormSqAt_def, doubleCosetClassSum_def, finsum_eq_sum_of_fintype]
  simp only [hfree, Nat.cast_one, inv_one, one_smul]

end General

section InnerProduct

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
  {J : Type*} [Fintype J] (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- At a free level, the class sum of the conjugated Gram pairings of two forms equals the Gram
pairing of their conjugated value coordinates for `1 ⊗ₖ Q`. -/
theorem doubleCosetClassSum_gramPairing_eq_levelClassCoord [Fintype Classes] [DecidableEq Classes]
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (φ φ' : Forms) :
    doubleCosetClassSum V.finiteRationalPoints K (fun g ↦
      star (σ ∘ e (φ.val.val g)) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ'.val.val g)))) =
      star (σ ∘ V.levelClassCoord ρ K χ e φ) ⬝ᵥ
        ((((1 : Matrix Classes Classes ℚ) ⊗ₖ Q).map (algebraMap ℚ ℂ)) *ᵥ
          (σ ∘ V.levelClassCoord ρ K χ e φ')) := by
  rw [doubleCosetClassSum_def, finsum_eq_sum_of_fintype, Matrix.map_kronecker,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.dotProduct_one_kronecker_mulVec]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [hfree, Nat.cast_one, inv_one, one_smul, Pi.star_def, Function.comp_apply,
    levelClassCoord_apply]
  rfl

/-- At a free level, the conjugate squared norm of a form equals the squared Gram norm of its
conjugated value coordinates for `1 ⊗ₖ Q`. -/
theorem levelFormNormSqAt_eq_re_levelClassCoord [Fintype Classes] [DecidableEq Classes]
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ φ =
      (star (σ ∘ V.levelClassCoord ρ K χ e φ) ⬝ᵥ
        ((((1 : Matrix Classes Classes ℚ) ⊗ₖ Q).map (algebraMap ℚ ℂ)) *ᵥ
          (σ ∘ V.levelClassCoord ρ K χ e φ))).re := by
  rw [← V.doubleCosetClassSum_gramPairing_eq_levelClassCoord ρ K χ e Q hfree σ φ φ,
    levelFormNormSqAt_def, doubleCosetClassSum_def, doubleCosetClassSum_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Complex.re_sum]
  simp only [hfree, Nat.cast_one, inv_one, one_smul]

/-- At the identity automorphism, `levelFormNormSqAt` is the weighted class sum of the pointwise
squared norms. -/
@[simp] theorem levelFormNormSqAt_refl
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q (.refl ℂ) φ =
      doubleCosetClassSum V.finiteRationalPoints K fun g ↦ ‖φ.val.val g‖ ^ 2 := by
  rw [levelFormNormSqAt_def]
  congr 1
  funext g
  simp only [RingEquiv.coe_refl, Function.id_comp, ← hinner, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq]

/-- At a free level and the identity automorphism, `levelFormNormSqAt` equals the squared class
norm of the form. -/
theorem levelFormNormSqAt_refl_eq_norm_sq [Fintype Classes]
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (φ : Forms) :
    letI := V.levelClassNormedAddCommGroup ρ K χ
    V.levelFormNormSqAt ρ K χ e Q (.refl ℂ) φ = ‖φ‖ ^ 2 := by
  let := V.levelClassNormedAddCommGroup ρ K χ
  rw [V.levelFormNormSqAt_refl ρ K χ e Q hinner, doubleCosetClassSum_def, finsum_eq_sum_of_fintype,
    V.levelClassNormedAddCommGroup_norm ρ K χ φ,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [hfree, Nat.cast_one, inv_one, one_smul]

/-- **Conjugate Cauchy–Schwarz for the class inner product at a free level.** -/
theorem norm_map_levelClassInnerProductSpace_inner_le [Fintype Classes]
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (hQ : (Q.map (algebraMap ℚ ℂ)).PosSemidef)
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (σ : ℂ ≃+* ℂ) (φ φ' : Forms) :
    letI := V.levelClassNormedAddCommGroup ρ K χ
    letI := V.levelClassInnerProductSpace ρ K χ
    ‖σ ⟪φ', φ⟫_ℂ‖ ≤
      √(V.levelFormNormSqAt ρ K χ e Q σ φ) *
        √(V.levelFormNormSqAt ρ K χ e Q
          (((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut) φ') := by
  let := V.levelClassNormedAddCommGroup ρ K χ
  let := V.levelClassInnerProductSpace ρ K χ
  rw [V.levelClassInnerProductSpace_inner_eq_doubleCosetClassSum ρ K χ φ' φ hfree]
  simpa only [hinner] using V.norm_map_doubleCosetClassSum_gramPairing_le ρ K χ e Q hQ σ φ φ'

end InnerProduct

section TwistedLattice

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  {J : Type*} [Fintype J] (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)

/-- When the distinguished level `K 1` has trivial class stabilisers, the conjugate squared norm
of `twistedLatticeOfLevelForms` equals the form's conjugate squared norm `levelFormNormSqAt`. -/
theorem twistedLatticeOfLevelForms_normSqAt_eq
    {T U : Type*} [One T] [AddCommMonoid U] [Module ℂ U]
    (K : T → Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : ∀ t, K t →* ℂ)
    [∀ t, Fintype (DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      (K t : Set (finiteAdelicUnitaryGroup E ι)))]
    (lift : ∀ t, U →ₗ[ℂ] V.algebraicModularFormsOfLevel ρ (K t) (χ t))
    (allowed : T → Nat.Primes → Prop)
    (hpos : (Q.map (algebraMap ℚ ℂ)).PosDef)
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (hQ : ∀ t (v : PrimePadicIso), allowed t v.primeIndex → ∀ i j,
      algebraMap ℚ ℂ (Q i j) ∈ v.integers)
    (hfree : ∀ q : DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      (K 1 : Set (finiteAdelicUnitaryGroup E ι)),
      Nat.card (mackeySubgroup q.out (K 1) V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ t, NormedAddCommGroup (V.algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
      fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ (V.algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
      fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.twistedLatticeOfLevelForms ρ K χ lift allowed e Q hpos hinner hQ).normSqAt σ u =
      V.levelFormNormSqAt ρ (K 1) (χ 1) e Q σ (lift 1 u) := by
  rw [V.twistedLatticeOfLevelForms_normSqAt, V.levelFormNormSqAt_eq_sum ρ (K 1) (χ 1) e Q hfree]
  rfl

end TwistedLattice

section Weyl

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (N : Φ → ℕ) (μ : Φ → YoungDiagram)
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) (WeylCoord N μ))

/-- **Conjugate squared norm of a Weyl-valued algebraic modular form.** The specialization of
`levelFormNormSqAt` to `WeylCoord.toCoords N μ` and `prodGramMatrix ℚ N μ`. -/
abbrev weylLevelFormNormSqAt (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
    (σ : ℂ ≃+* ℂ) (φ : V.algebraicModularFormsOfLevel ρ K χ) : ℝ :=
  V.levelFormNormSqAt ρ K χ (WeylCoord.toCoords N μ).toLinearMap (prodGramMatrix ℚ N μ) σ φ

/-- The conjugate squared norm of a Weyl-valued form is the weighted class sum of the squared
`WeylCoord` norms of the coordinatewise `σ`-conjugates of its values. -/
theorem weylLevelFormNormSqAt_eq_doubleCosetClassSum_norm_sq
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ) (σ : ℂ ≃+* ℂ)
    (φ : V.algebraicModularFormsOfLevel ρ K χ) :
    V.weylLevelFormNormSqAt N μ ρ K χ σ φ =
      doubleCosetClassSum V.finiteRationalPoints K fun g ↦
        ‖WeylCoord.ofCoords (N := N) (μ := μ) (σ ∘ (φ.val.val g).coords)‖ ^ 2 := by
  rw [weylLevelFormNormSqAt, levelFormNormSqAt_def]
  congr 1
  funext g
  rw [WeylCoord.norm_sq_eq, prodGramMatrix_map]
  simp only [LinearEquiv.coe_toLinearMap, WeylCoord.toCoords_apply]

/-- At a free distinguished level, the conjugate squared norm of `weylTwistedLatticeOfLevelForms`
equals the Weyl-valued form's conjugate squared norm `weylLevelFormNormSqAt`. -/
theorem weylTwistedLatticeOfLevelForms_normSqAt_eq
    {T U : Type*} [One T] [AddCommMonoid U] [Module ℂ U]
    (K : T → Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : ∀ t, K t →* ℂ)
    [∀ t, Fintype (DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      (K t : Set (finiteAdelicUnitaryGroup E ι)))]
    (lift : ∀ t, U →ₗ[ℂ] V.algebraicModularFormsOfLevel ρ (K t) (χ t))
    (allowed : T → Nat.Primes → Prop)
    (hfree : ∀ q : DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      (K 1 : Set (finiteAdelicUnitaryGroup E ι)),
      Nat.card (mackeySubgroup q.out (K 1) V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ t, NormedAddCommGroup (V.algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
      fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ (V.algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
      fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.weylTwistedLatticeOfLevelForms N μ ρ K χ lift allowed).normSqAt σ u =
      V.weylLevelFormNormSqAt N μ ρ (K 1) (χ 1) σ (lift 1 u) := by
  rw [V.weylTwistedLatticeOfLevelForms_normSqAt, weylLevelFormNormSqAt,
    V.levelFormNormSqAt_eq_sum ρ (K 1) (χ 1) _ _ hfree]
  simp only [prodGramMatrix_map, LinearEquiv.coe_toLinearMap, WeylCoord.toCoords_apply]
  rfl

end Weyl

end TauCeti.FramedHermitianSpace
