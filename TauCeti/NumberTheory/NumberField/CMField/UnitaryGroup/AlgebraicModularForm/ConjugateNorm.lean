/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.TwistedLattice
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.Algebra.Star.Pi
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Conjugate squared norms of algebraic modular forms

For an algebraic modular form `φ` on a framed hermitian space `V` with values in a coefficient
space `W`, given coefficient coordinates `e : W →ₗ[ℂ] (J → ℂ)` and a rational Gram matrix
`Q : Matrix J J ℚ`, the conjugate squared norm of `φ` at an automorphism `σ : ℂ ≃+* ℂ` is the
weighted double-coset class sum
`∑_{Γ g K} Re ((σ ∘ e (φ g))ᴴ Q (σ ∘ e (φ g))) / #(Γ ∩ g K g⁻¹)`
(`TauCeti.FramedHermitianSpace.levelFormNormSqAt`).

When `Q` is positive semidefinite over `ℂ`, this norm is nonnegative. If moreover there are only
finitely many classes, it satisfies the conjugate Cauchy–Schwarz inequality for class-sum pairings
(`TauCeti.FramedHermitianSpace.norm_map_doubleCosetClassSum_gramPairing_le`), pairing `σ` with
`conj ∘ σ ∘ conj`. For finitely many classes with finite stabilisers, injective coordinates `e` and
positive definite `Q`, it is positive on nonzero forms
(`TauCeti.FramedHermitianSpace.levelFormNormSqAt_pos`).

At a level with finitely many classes and trivial class stabilisers, the class sum of Gram pairings
of the `σ`-conjugated coefficient coordinates equals the value-coordinate Gram pairing of the
`σ`-conjugated coordinates for the block-diagonal Gram matrix `1 ⊗ₖ Q`
(`TauCeti.FramedHermitianSpace.doubleCosetClassSum_gramPairing_eq_levelClassCoord`), and
`levelFormNormSqAt` agrees with the unweighted sum over classes, with the value-coordinate Gram
norm (`TauCeti.FramedHermitianSpace.levelFormNormSqAt_eq_re_levelClassCoord`), and with
`TauCeti.TwistedLattice.normSqAt` for `twistedLatticeOfLevelForms`. The specialization to forms with
values in a Weyl module is in
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.WeylTwistedLattice`.

## Main definitions

* `TauCeti.FramedHermitianSpace.levelFormNormSqAt`: the conjugate squared norm of an algebraic
  modular form as a weighted double-coset class sum.

## Main results

* `TauCeti.FramedHermitianSpace.levelFormNormSqAt_nonneg`: nonnegativity for positive semidefinite
  `Q`.
* `TauCeti.FramedHermitianSpace.levelFormNormSqAt_pos`: positivity on nonzero forms, for finitely
  many classes with finite stabilisers, injective coordinates and positive definite `Q`.
* `TauCeti.norm_map_doubleCosetClassSum_gramPairing_le` and
  `TauCeti.FramedHermitianSpace.norm_map_doubleCosetClassSum_gramPairing_le`: conjugate
  Cauchy–Schwarz for weighted double-coset class-sum pairings, for positive semidefinite `Q` and
  finitely many classes.
* `TauCeti.FramedHermitianSpace.doubleCosetClassSum_gramPairing_eq_levelClassCoord` and
  `TauCeti.FramedHermitianSpace.levelFormNormSqAt_eq_re_levelClassCoord`: at a free level with
  finitely many classes, the class sum of Gram pairings of the `σ`-conjugated coefficient
  coordinates and the conjugate squared norm are computed in `levelClassCoord` with Gram matrix
  `1 ⊗ₖ Q`.
* `TauCeti.FramedHermitianSpace.twistedLatticeOfLevelForms_normSqAt_eq`: at a free distinguished
  level with finitely many classes, the twisted lattice's `normSqAt` equals the form's conjugate
  squared norm.

## Provenance

Adapted from `New.LevelPlaces.LevelForm.normSqAt`, `New.LevelPlaces.LevelForm.norm_map_inner_le`,
`New.norm_map_stdClassSum_gramForm_le`, `New.LevelPlaces.LevelForm.stdClassSum_gramForm_eq`, and
`New.LevelPlaces.LevelForm.normSqAt_eq_re_valueCoord` in
`src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean`, and from
`New.LevelPlaces.LevelForm.normSqAt_smul`, `New.LevelPlaces.LevelForm.normSqAt_nonneg`, and
`New.LevelPlaces.LevelForm.normSqAt_pos` in `src/New/OneLift/LiftVolumeHeight.lean`, of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`, generalized to arbitrary framed
hermitian spaces, levels, characters, and rational Gram matrices.
-/

public section
noncomputable section

open Matrix NumberField
open scoped ComplexOrder InnerProductSpace Kronecker

namespace TauCeti

/-- Pointwise conjugate Cauchy–Schwarz for a nonnegative rational weight `c` and a positive
semidefinite rational Gram matrix `Q`. -/
private theorem norm_map_rat_smul_star_dotProduct_mulVec_le {J : Type*} [Fintype J]
    {Q : Matrix J J ℚ} (hQ : (Q.map (algebraMap ℚ ℂ)).PosSemidef) (σ : ℂ ≃+* ℂ)
    {c : ℚ} (hc : 0 ≤ c) (u v : J → ℂ) :
    ‖σ (c • (star v ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ u)))‖ ≤
      √((c : ℝ) * (star (σ ∘ u) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ u))).re) *
        √((c : ℝ) *
          (star ((((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut) ∘ v) ⬝ᵥ
            (Q.map (algebraMap ℚ ℂ) *ᵥ
              ((((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut) ∘ v))).re) := by
  set σ' : ℂ ≃+* ℂ := ((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut
  have ha : 0 ≤ (c : ℝ) * (star (σ ∘ u) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ u))).re :=
    mul_nonneg (Rat.cast_nonneg.mpr hc) (hQ.re_dotProduct_nonneg _)
  have hmap : σ (star v ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ u)) =
      star (σ' ∘ v) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ u)) := by
    refine ((σ : ℂ →+* ℂ).map_dotProduct_mulVec (Q.map (algebraMap ℚ ℂ)) (star v) u).trans ?_
    congr 1
    · ext j
      simp [σ', starRingAut_apply]
    · congr 1
      exact Matrix.map_map_algebraMap (σ : ℂ →+* ℂ).toRatAlgHom Q
  have hcs := hQ.normSq_star_dotProduct_mulVec_le (σ' ∘ v) (σ ∘ u)
  simp only [RCLike.re_to_complex, RCLike.normSq_eq_def'] at hcs
  rw [← Real.sqrt_mul ha]
  refine Real.le_sqrt_of_sq_le ?_
  have hcnorm : ‖(c : ℂ)‖ = (c : ℝ) := by
    rw [Complex.norm_ratCast, abs_of_nonneg (Rat.cast_nonneg.mpr hc)]
  rw [map_rat_smul, hmap, Rat.smul_def, norm_mul, mul_pow, hcnorm]
  calc
    (c : ℝ) ^ 2 * ‖star (σ' ∘ v) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ u))‖ ^ 2
      ≤ (c : ℝ) ^ 2 *
        ((star (σ' ∘ v) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ' ∘ v))).re *
          (star (σ ∘ u) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ u))).re) := by gcongr
    _ = (c : ℝ) * (star (σ ∘ u) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ u))).re *
        ((c : ℝ) * (star (σ' ∘ v) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ' ∘ v))).re) := by ring

/-- **Conjugate Cauchy–Schwarz inequality for weighted double-coset class-sum pairings.** For a
group `G`, subgroups `Γ, K ≤ G` with finitely many double cosets, a positive semidefinite rational
Gram matrix `Q`, and vector-valued functions `f, f' : G → J → ℂ`, applying `σ : ℂ ≃+* ℂ` to the
weighted class sum of the Gram pairings `star (f' g) ⬝ᵥ Q *ᵥ f g` has norm at most the product of
the square roots of the weighted class sums of the Gram squared norms of `σ ∘ f` and of
`(conj ∘ σ ∘ conj) ∘ f'`. -/
theorem norm_map_doubleCosetClassSum_gramPairing_le {G J : Type*} [Group G] [Fintype J]
    (Γ K : Subgroup G) [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    {Q : Matrix J J ℚ} (hQ : (Q.map (algebraMap ℚ ℂ)).PosSemidef)
    (σ : ℂ ≃+* ℂ) (f f' : G → J → ℂ) :
    ‖σ (doubleCosetClassSum Γ K fun g ↦
      star (f' g) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ f g))‖ ≤
      √(doubleCosetClassSum Γ K fun g ↦
        (star (σ ∘ f g) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ f g))).re) *
      √(doubleCosetClassSum Γ K fun g ↦
        (star ((((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut) ∘ f' g) ⬝ᵥ
          (Q.map (algebraMap ℚ ℂ) *ᵥ
            ((((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut) ∘ f' g))).re) := by
  classical
  let := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) K)
  set σ' : ℂ ≃+* ℂ := ((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut
  let w (q : DoubleCoset.Quotient (Γ : Set G) K) : ℚ :=
    (Nat.card (mackeySubgroup q.out K Γ) : ℚ)⁻¹
  have hw (q : DoubleCoset.Quotient (Γ : Set G) K) : 0 ≤ w q := by positivity
  have ha (q : DoubleCoset.Quotient (Γ : Set G) K) :
      0 ≤ (w q : ℝ) * (star (σ ∘ f q.out) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ f q.out))).re :=
    mul_nonneg (Rat.cast_nonneg.mpr (hw q)) (hQ.re_dotProduct_nonneg _)
  have hb (q : DoubleCoset.Quotient (Γ : Set G) K) :
      0 ≤ (w q : ℝ) * (star (σ' ∘ f' q.out) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ (σ' ∘ f' q.out))).re :=
    mul_nonneg (Rat.cast_nonneg.mpr (hw q)) (hQ.re_dotProduct_nonneg _)
  simp only [doubleCosetClassSum_def, finsum_eq_sum_of_fintype, map_sum]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun q _ ↦
    norm_map_rat_smul_star_dotProduct_mulVec_le hQ σ (hw q) (f q.out) (f' q.out)).trans ?_
  simpa only [w, Rat.smul_def] using Real.sum_sqrt_mul_sqrt_le Finset.univ ha hb

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

section General

variable {W : Type*} [AddCommMonoid W] [Module ℂ W]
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
    rw [← TauCeti.map_comp_smul, ← map_smul]
    rfl
  have hscale := (Q.map (algebraMap ℚ ℂ)).comp_smul_dotProduct_mulVec_smul (starRingEnd ℂ) (σ c)
    (σ ∘ e (φ.val.val g))
  simp only [TauCeti.starRingEnd_comp_eq_star, Complex.conj_mul', ← Complex.ofReal_pow] at hscale
  rw [hcomp, hscale, Complex.re_ofReal_mul, Pi.smul_apply, smul_eq_mul]

/-- The conjugate squared norm is nonnegative whenever the rational Gram matrix `Q` is positive
semidefinite over `ℂ`. -/
theorem levelFormNormSqAt_nonneg (hQ : (Q.map (algebraMap ℚ ℂ)).PosSemidef)
    (σ : ℂ ≃+* ℂ) (φ : Forms) :
    0 ≤ V.levelFormNormSqAt ρ K χ e Q σ φ := by
  rw [levelFormNormSqAt_def, doubleCosetClassSum_def]
  refine finsum_nonneg fun q ↦ ?_
  rw [Rat.smul_def]
  exact mul_nonneg (by positivity) (hQ.re_dotProduct_nonneg _)

/-- The conjugate squared norm of a nonzero form is positive when there are finitely many classes,
all with finite stabilisers, the coefficient coordinates are injective and the rational Gram matrix
`Q` is positive definite over `ℂ`. -/
theorem levelFormNormSqAt_pos [Finite Classes]
    (hstab : ∀ q : Classes, Finite (mackeySubgroup q.out K V.finiteRationalPoints))
    (he : Function.Injective e) (hQ : (Q.map (algebraMap ℚ ℂ)).PosDef)
    (σ : ℂ ≃+* ℂ) {φ : Forms} (hφ : φ ≠ 0) :
    0 < V.levelFormNormSqAt ρ K χ e Q σ φ := by
  -- A nonzero form is nonzero at the representative of some class.
  obtain ⟨q, hq⟩ : ∃ q : Classes, φ.val.val q.out ≠ 0 := by
    by_contra! h
    exact hφ (V.algebraicModularFormsOfLevel_ext ρ _ DoubleCoset.out_eq' h)
  have hne : σ ∘ e (φ.val.val q.out) ≠ 0 :=
    (Function.comp_ne_zero_iff _ σ.injective (map_zero σ)).mpr ((map_ne_zero_iff e he).mpr hq)
  have := hstab q
  rw [levelFormNormSqAt_def, doubleCosetClassSum_def]
  refine finsum_pos (fun q ↦ ?_) ⟨q, ?_⟩ (Set.toFinite _)
  · exact smul_nonneg (by positivity) (hQ.posSemidef.re_dotProduct_nonneg _)
  · exact smul_pos (inv_pos.2 (Nat.cast_pos.2 Nat.card_pos)) (hQ.re_dotProduct_pos hne)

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
          (((starRingAut : ℂ ≃+* ℂ).trans σ).trans starRingAut) φ') :=
  TauCeti.norm_map_doubleCosetClassSum_gramPairing_le V.finiteRationalPoints K hQ σ
    (fun g ↦ e (φ.val.val g)) (fun g ↦ e (φ'.val.val g))

/-- At a free level with finitely many classes, `levelFormNormSqAt` is the unweighted sum over
classes of the Gram squared norms of the `σ`-conjugated values at the class representatives. -/
theorem levelFormNormSqAt_eq_sum [Fintype Classes]
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ φ =
      ∑ q : Classes, (star (σ ∘ e (φ.val.val q.out)) ⬝ᵥ
        (Q.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ e (φ.val.val q.out)))).re := by
  rw [levelFormNormSqAt_def, doubleCosetClassSum_def, finsum_eq_sum_of_fintype]
  simp only [hfree, Nat.cast_one, inv_one, one_smul]

/-- At a free level with finitely many classes, the class sum of Gram pairings of the
`σ`-conjugated coefficient coordinates of two forms equals the Gram pairing of their
`σ`-conjugated value coordinates for `1 ⊗ₖ Q`. -/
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

/-- At a free level with finitely many classes, the conjugate squared norm of a form equals the
squared Gram norm of its `σ`-conjugated value coordinates for `1 ⊗ₖ Q`. -/
theorem levelFormNormSqAt_eq_re_levelClassCoord [Fintype Classes] [DecidableEq Classes]
    (hfree : ∀ q : Classes, Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (σ : ℂ ≃+* ℂ) (φ : Forms) :
    V.levelFormNormSqAt ρ K χ e Q σ φ =
      (star (σ ∘ V.levelClassCoord ρ K χ e φ) ⬝ᵥ
        ((((1 : Matrix Classes Classes ℚ) ⊗ₖ Q).map (algebraMap ℚ ℂ)) *ᵥ
          (σ ∘ V.levelClassCoord ρ K χ e φ))).re := by
  rw [← V.doubleCosetClassSum_gramPairing_eq_levelClassCoord ρ K χ e Q hfree σ φ φ,
    levelFormNormSqAt_def]
  exact (map_doubleCosetClassSum Complex.reAddGroupHom _).symm

end General

section Seminormed

variable {W : Type*} [SeminormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
  {J : Type*} [Fintype J] (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)

/-- If the coordinates `e` and the Gram matrix `Q` realize the inner product of `W`, then at the
identity automorphism `levelFormNormSqAt` is the weighted class sum of the pointwise squared
norms. -/
@[simp] theorem levelFormNormSqAt_refl
    (hinner : ∀ x y : W, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (φ : V.algebraicModularFormsOfLevel ρ K χ) :
    V.levelFormNormSqAt ρ K χ e Q (.refl ℂ) φ =
      doubleCosetClassSum V.finiteRationalPoints K fun g ↦ ‖φ.val.val g‖ ^ 2 := by
  rw [levelFormNormSqAt_def]
  congr 1
  funext g
  simp only [RingEquiv.coe_refl, Function.id_comp, ← hinner, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq]

end Seminormed

section InnerProduct

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* ℂ)
  {J : Type*} [Fintype J] (e : W →ₗ[ℂ] (J → ℂ)) (Q : Matrix J J ℚ)

local notation "Classes" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (K : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms" => V.algebraicModularFormsOfLevel ρ K χ

/-- If the coordinates `e` and the Gram matrix `Q` realize the inner product of `W`, then at a free
level with finitely many classes and the identity automorphism, `levelFormNormSqAt` equals the
squared class norm of the form. -/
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

/-- **Conjugate Cauchy–Schwarz for the class inner product at a free level with finitely many
classes.** Here the coordinates `e` and the positive semidefinite Gram matrix `Q` realize the inner
product of `W`. -/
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

/-- When the distinguished level `K 1` has finitely many classes and trivial class stabilisers, the
conjugate squared norm of `twistedLatticeOfLevelForms` equals the form's conjugate squared norm
`levelFormNormSqAt`. -/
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

end FramedHermitianSpace

end TauCeti
