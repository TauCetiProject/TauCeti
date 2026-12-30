/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.TwistedLattice
import Mathlib.Analysis.MeanInequalities
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.CauchySchwarz

/-!
# Conjugate squared norms of algebraic modular forms

Let `E` be a CM field, `V` a framed hermitian space over `E`, and `φ` an algebraic modular form on
the unitary group of `V` of level `K` and character `χ`, with values in a complex representation
`W`. Given coordinates `e : W →ₗ[ℂ] (J → ℂ)` and a rational Gram matrix `Q : Matrix J J ℚ`, the
**conjugate squared norm** of `φ` at an automorphism `σ : ℂ ≃+* ℂ` is the stabiliser-weighted
double-coset class sum

`‖φ‖²_σ = ∑_{Γ g K} (σ(e(φ(g)))ᴴ Q σ(e(φ(g)))).re / #Γ_g`,

implemented as `TauCeti.FramedHermitianSpace.levelFormNormSqAt` (and abbreviated as
`TauCeti.FramedHermitianSpace.weylLevelFormNormSqAt` for Weyl-valued forms with `WeylCoord.toCoords`
and `prodGramMatrix`).

When every class stabiliser is trivial, `levelFormNormSqAt` drops its weights and equals the
quadratic form of `1 ⊗ₖ Q` on the conjugated class coordinates `σ ∘ levelClassCoord φ`
(`levelFormNormSqAt_eq_re_levelClassCoord`). In particular, the conjugate squared norm of a twisted
lattice of algebraic modular forms (`twistedLatticeOfLevelForms`, `weylTwistedLatticeOfLevelForms`,
and the gauge lattice `CMType.twistedLatticeOfIntegralForms`) coincides with the conjugate squared
norm of its distinguished lift (`*_normSqAt_eq_levelFormNormSqAt`).

For any level with finitely many classes and any positive semidefinite rational Gram matrix `Q`
representing the inner product on `W`, the conjugate of the weighted class-sum inner product
satisfies the Cauchy–Schwarz bound
`‖σ (S_{Γ,K}(⟪φ', φ⟫))‖ ≤ √(‖φ‖²_σ) · √(‖φ'‖²_{conj ∘ σ ∘ conj})`
(`norm_map_doubleCosetClassSum_inner_le`).

## Main definitions

* `TauCeti.FramedHermitianSpace.levelFormNormSqAt`: the stabiliser-weighted conjugate squared norm
  of an algebraic modular form in rational coordinates.
* `TauCeti.FramedHermitianSpace.weylLevelFormNormSqAt`: specialization to Weyl-valued forms with
  `WeylCoord.toCoords` and `prodGramMatrix`.

## Main results

* `TauCeti.FramedHermitianSpace.levelFormNormSqAt_eq_re_levelClassCoord`: at a free level,
  `levelFormNormSqAt` equals the real part of the Gram pairing of the conjugated class coordinates.
* `TauCeti.FramedHermitianSpace.norm_map_doubleCosetClassSum_inner_le`: Cauchy–Schwarz for field
  conjugates of weighted class-sum inner products.
* `TauCeti.FramedHermitianSpace.twistedLatticeOfLevelForms_normSqAt_eq_levelFormNormSqAt`,
  `TauCeti.FramedHermitianSpace.weylTwistedLatticeOfLevelForms_normSqAt_eq_weylLevelFormNormSqAt`,
  `TauCeti.CMType.twistedLatticeOfIntegralForms_normSqAt_eq_weylLevelFormNormSqAt`: at a free
  distinguished level, the twisted-lattice `normSqAt` equals the form's `levelFormNormSqAt` or
  `weylLevelFormNormSqAt`.

## Provenance

This adapts `New.LevelPlaces.LevelForm.normSqAt`,
`New.LevelPlaces.LevelForm.normSqAt_eq_re_valueCoord`, and
`New.LevelPlaces.LevelForm.norm_map_inner_le` of `Lib/Adelic/AutomorphicForms/PAdicGauge.lean`,
and supplies the bridge to `New.Data.normSqAt_targetLattice` of
`New/Reduction/IntegralTargetForms.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open Matrix NumberField TauCeti.DualWeylModule
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

section Basic

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
  {J : Type*} [Fintype J]

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- The conjugate squared norm `‖φ‖²_σ` of an algebraic modular form at an automorphism `σ` of `ℂ`,
with respect to coordinates `e : W →ₗ[ℂ] (J → ℂ)` and a rational Gram matrix `Q`: the
stabiliser-weighted double-coset class sum of the squared Gram norms of the conjugated values
`σ ∘ e (φ g)`. -/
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

/-- The conjugate squared norm of the zero form is zero. -/
@[simp] theorem levelFormNormSqAt_zero (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ) (σ : ℂ ≃+* ℂ) :
    V.levelFormNormSqAt ρ K χ e Q σ 0 = 0 := by
  simp only [levelFormNormSqAt, ZeroMemClass.coe_zero, doubleCosetClassSum_def]
  have h0 : (σ ∘ (0 : J → ℂ)) = 0 := by ext j; simp
  simp [h0]

/-- Scaling a form by `c : ℂ` scales its conjugate squared norm by `‖σ c‖ ^ 2`. -/
theorem levelFormNormSqAt_smul (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ) (σ : ℂ ≃+* ℂ)
    (c : ℂ) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ (c • φ) =
      ‖σ c‖ ^ 2 * V.levelFormNormSqAt ρ K χ e Q σ φ := by
  by_cases hc : c = 0
  · subst hc; simp
  have hnorm_ne : ‖σ c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (by simpa using hc))
  have hpt (g : finiteAdelicUnitaryGroup E ι) :
      (star (σ ∘ e ((c • φ).val.val g)) ⬝ᵥ
        (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e ((c • φ).val.val g)))).re =
      ‖σ c‖ ^ 2 * (star (σ ∘ e (φ.val.val g)) ⬝ᵥ
        (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val g)))).re := by
    have hcomp : σ ∘ e ((c • φ).val.val g) = σ c • (σ ∘ e (φ.val.val g)) := by
      ext j
      simp [Function.comp_apply, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [hcomp, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [levelFormNormSqAt_def, levelFormNormSqAt_def]
  simp_rw [hpt]
  let f : ℝ →+ ℝ := AddMonoidHom.mulLeft (‖σ c‖ ^ 2)
  have hf : Function.Injective f := mul_right_injective₀ hnorm_ne
  exact (map_doubleCosetClassSum_of_injective f hf _).symm

/-- Negating a form does not change its conjugate squared norm. -/
@[simp] theorem levelFormNormSqAt_neg (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ) (σ : ℂ ≃+* ℂ)
    (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ (-φ) = V.levelFormNormSqAt ρ K χ e Q σ φ := by
  rw [← neg_one_smul ℂ φ, V.levelFormNormSqAt_smul]
  simp

/-- When the complexified Gram matrix is positive semidefinite, the conjugate squared norm is
nonnegative. -/
theorem levelFormNormSqAt_nonneg (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)
    (hQ : (Q.map (algebraMap ℚ ℂ)).PosSemidef) (σ : ℂ ≃+* ℂ) (φ : Forms) :
    0 ≤ V.levelFormNormSqAt ρ K χ e Q σ φ := by
  rw [levelFormNormSqAt_def, doubleCosetClassSum_def]
  refine finsum_nonneg fun q ↦ ?_
  rw [Rat.smul_def]
  exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg _)).1

/-- At a free level with finitely many classes, `levelFormNormSqAt` is the unweighted sum over the
double cosets of the squared Gram norms of the conjugated representative values. -/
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

end Basic

section InnerProduct

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
  {J : Type*} [Fintype J]

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- At the identity automorphism, `levelFormNormSqAt` is the weighted class sum of the squared
pointwise norms. -/
@[simp] theorem levelFormNormSqAt_refl (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q (RingEquiv.refl ℂ) φ =
      doubleCosetClassSum V.finiteRationalPoints K fun g ↦ ‖φ.val.val g‖ ^ 2 := by
  rw [levelFormNormSqAt_def]
  congr 1
  ext g
  simp only [Function.comp_def, RingEquiv.refl_apply, ← hinner]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (φ.val.val g)

/-- At a free level with finitely many classes, `levelFormNormSqAt` is the quadratic form of the
block-diagonal Gram matrix `1 ⊗ₖ Q` on the conjugated class coordinates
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
  simp only [Pi.star_apply, Function.comp_apply, levelClassCoord_apply]
  rfl

/-- **Cauchy–Schwarz for conjugates of class-sum inner products.** For forms `φ'`, `φ` of a level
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
  classical
  let : Fintype Classes := Fintype.ofFinite Classes
  let τ : ℂ ≃+* ℂ := ((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut
  let w : Classes → ℝ := fun q ↦ (Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) : ℝ)⁻¹
  let normAt (α : ℂ ≃+* ℂ) (ψ : Forms) (q : Classes) : ℝ :=
    (star (α ∘ e (ψ.val.val q.out)) ⬝ᵥ
      (Q.map (algebraMap ℚ ℂ) *ᵥ (α ∘ e (ψ.val.val q.out)))).re
  have hw (q : Classes) : 0 ≤ w q := by positivity
  have hnorm_nonneg (α : ℂ ≃+* ℂ) (ψ : Forms) (q : Classes) : 0 ≤ normAt α ψ q :=
    (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg _)).1
  have hpt (g : finiteAdelicUnitaryGroup E ι) :
      σ ⟪φ'.val.val g, φ.val.val g⟫_ℂ =
        star (τ ∘ e (φ'.val.val g)) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val g))) := by
    rw [hinner]
    simp only [dotProduct, mulVec, map_sum, map_mul, Matrix.map_apply, Pi.star_apply,
      Function.comp_apply, eq_ratCast, map_ratCast, τ, RingEquiv.trans_apply, starRingAut_apply,
      star_star]
  have hsum_eq :
      σ (doubleCosetClassSum V.finiteRationalPoints K fun g ↦ ⟪φ'.val.val g, φ.val.val g⟫_ℂ) =
        ∑ q : Classes, (w q : ℂ) * (star (τ ∘ e (φ'.val.val q.out)) ⬝ᵥ
          (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val q.out)))) := by
    refine (map_doubleCosetClassSum σ.toAddMonoidHom
      (Γ := V.finiteRationalPoints) (K := K) (fun g ↦ ⟪φ'.val.val g, φ.val.val g⟫_ℂ)).trans ?_
    rw [doubleCosetClassSum_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Rat.smul_def, Function.comp_apply, Rat.cast_inv, Rat.cast_natCast, w,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    exact congrArg _ (hpt q.out)
  have hcs_pt (q : Classes) :
      ‖(w q : ℂ) * (star (τ ∘ e (φ'.val.val q.out)) ⬝ᵥ
        (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val q.out))))‖ ≤
        √(w q * normAt σ φ q) * √(w q * normAt τ φ' q) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw q),
      Real.sqrt_mul (hw q), Real.sqrt_mul (hw q)]
    calc w q * ‖star (τ ∘ e (φ'.val.val q.out)) ⬝ᵥ
          (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val q.out)))‖
        ≤ w q * (√(normAt τ φ' q) * √(normAt σ φ q)) :=
          mul_le_mul_of_nonneg_left (hQ.norm_star_dotProduct_mulVec_le _ _) (hw q)
      _ = √(w q) * √(normAt σ φ q) * (√(w q) * √(normAt τ φ' q)) := by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw q), mul_comm (√(normAt σ φ q))]
  have hnorm_sum (α : ℂ ≃+* ℂ) (ψ : Forms) :
      V.levelFormNormSqAt ρ K χ e Q α ψ = ∑ q : Classes, w q * normAt α ψ q := by
    simp only [levelFormNormSqAt_def, doubleCosetClassSum_def, finsum_eq_sum_of_fintype,
      Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, w, normAt]
  rw [hsum_eq, hnorm_sum σ φ, hnorm_sum τ φ',
    ← Real.sqrt_mul (Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) (hnorm_nonneg σ φ q))]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ hcs_pt q)).trans
    (Real.le_sqrt_of_sq_le ?_)
  simpa only [Real.sq_sqrt (mul_nonneg (hw _) (hnorm_nonneg _ _ _))] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun q : Classes ↦ √(w q * normAt σ φ q)) (fun q : Classes ↦ √(w q * normAt τ φ' q))

/-- At a free level with finitely many classes, Cauchy–Schwarz bounds conjugates of the class
inner product by the square roots of the conjugate squared norms. -/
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

end InnerProduct

/-! ### Weyl-valued forms and twisted lattices -/

section TwistedLattice

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  {T J U : Type*} [One T] [Fintype J] [AddCommMonoid U] [Module ℂ U]
  (K : T → Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : ∀ t, K t →* ℂ)
  [∀ t, Fintype (DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    (K t : Set (finiteAdelicUnitaryGroup E ι)))]

local notation "Classes[" t "]" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K t : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms[" t "]" => V.algebraicModularFormsOfLevel ρ (K t) (χ t)

/-- At a free distinguished level, the conjugate squared norm of `twistedLatticeOfLevelForms`
equals the form's `levelFormNormSqAt`. -/
theorem twistedLatticeOfLevelForms_normSqAt_eq_levelFormNormSqAt
    (lift : ∀ t, U →ₗ[ℂ] Forms[t]) (allowed : T → Nat.Primes → Prop)
    (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ) (hpos : (Q.map (algebraMap ℚ ℂ)).PosDef)
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (hQ : ∀ t (v : PrimePadicIso), allowed t v.primeIndex → ∀ i j,
      algebraMap ℚ ℂ (Q i j) ∈ v.integers)
    (hfree : ∀ q : Classes[1], Nat.card (mackeySubgroup q.out (K 1) V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ t, NormedAddCommGroup Forms[t] := fun t ↦ V.levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] := fun t ↦ V.levelClassInnerProductSpace ρ (K t) (χ t)
    (V.twistedLatticeOfLevelForms ρ K χ lift allowed e Q hpos hinner hQ).normSqAt σ u =
      V.levelFormNormSqAt ρ (K 1) (χ 1) e Q σ (lift 1 u) := by
  rw [V.twistedLatticeOfLevelForms_normSqAt, V.levelFormNormSqAt_eq_sum_of_free _ _ _ _ _ hfree]
  rfl

end TwistedLattice

section Weyl

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (N : Φ → ℕ) (μ : Φ → YoungDiagram)

/-- The conjugate squared norm of a Weyl-valued algebraic modular form, using `WeylCoord.toCoords`
and the rational Gram matrix `prodGramMatrix ℚ N μ`. -/
abbrev weylLevelFormNormSqAt
    (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) (WeylCoord N μ))
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ) (σ : ℂ ≃+* ℂ)
    (φ : V.algebraicModularFormsOfLevel ρ K χ) : ℝ :=
  V.levelFormNormSqAt ρ K χ (WeylCoord.toCoords N μ).toLinearMap (prodGramMatrix ℚ N μ) σ φ

/-- At a free distinguished level, the conjugate squared norm of `weylTwistedLatticeOfLevelForms`
equals the form's `weylLevelFormNormSqAt`. -/
theorem weylTwistedLatticeOfLevelForms_normSqAt_eq_weylLevelFormNormSqAt
    (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) (WeylCoord N μ))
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
    V.levelFormNormSqAt_eq_sum_of_free _ _ _ _ _ hfree]
  simp only [prodGramMatrix_map, LinearEquiv.coe_toLinearMap, WeylCoord.toCoords_apply,
    Function.comp_def]

end Weyl

end FramedHermitianSpace

namespace CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  {T U : Type*} [One T] [AddCommMonoid U] [Module ℂ U]
  (K : T → Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (χ : ∀ t, K t →* ℂ)
  [∀ t, Fintype (DoubleCoset.Quotient
    ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n)))
    (K t : Set (finiteAdelicUnitaryGroup E (Fin n))))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e
local notation "Classes[" t "]" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X : Set (finiteAdelicUnitaryGroup E (Fin n)))
  (K t : Set (finiteAdelicUnitaryGroup E (Fin n)))
local notation "Forms[" t "]" =>
  FramedHermitianSpace.algebraicModularFormsOfLevel X ρ (K t) (χ t)

/-- At a free distinguished level, the conjugate squared norm of the gauge twisted lattice
`CMType.twistedLatticeOfIntegralForms` equals the form's `weylLevelFormNormSqAt`. -/
theorem twistedLatticeOfIntegralForms_normSqAt_eq_weylLevelFormNormSqAt
    (lift : ∀ t, U →ₗ[ℂ] Forms[t]) (allowed : T → Nat.Primes → Prop)
    (hfree : ∀ q : Classes[1],
      Nat.card (mackeySubgroup q.out (K 1) (X).finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ t, NormedAddCommGroup Forms[t] :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ Forms[t] :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed).normSqAt σ u =
      (X).weylLevelFormNormSqAt (fun _ ↦ n) μ ρ (K 1) (χ 1) σ (lift 1 u) := by
  rw [Φ.twistedLatticeOfIntegralForms_normSqAt, FramedHermitianSpace.weylLevelFormNormSqAt,
    (X).levelFormNormSqAt_eq_sum_of_free _ _ _ _ _ hfree]
  simp only [prodGramMatrix_map, LinearEquiv.coe_toLinearMap, WeylCoord.toCoords_apply,
    Function.comp_def]

end CMType

end TauCeti
