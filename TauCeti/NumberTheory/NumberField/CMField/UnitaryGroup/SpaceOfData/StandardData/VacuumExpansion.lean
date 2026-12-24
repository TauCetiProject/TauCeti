/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FourierInversion
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Scale
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FinitePointIntegrality

/-!
# The integral vacuum as an integral combination of translates

Let `F` be a finite datum whose entire theta function is a theta function of the lattice. The
integral vacuum `c ^ #n • vac` is then a combination of the translates `ϱ(finVec y_j) F`, with
coefficients of valuation at most `1` and points `y_j` that a fixed integer `b` makes lattice
points. This is the first half of `ShortGRH/DivisibilityOfThetaDerivatives` §4.9 (c).

## Main results

* `TauCeti.WeilData.exists_finHeisenbergOp_dataHeisenbergRep_finVec_eq_smul`: a Heisenberg
  translate of `ϱ(finVec x) F` is a root of unity times `ϱ(finVec (x + y)) F`.
* `TauCeti.WeilData.exists_integralVacuum_eq_sum_of_entireTheta`: the integral vacuum as an
  integral combination of translates of `F`.

## Attribution

Adapted from `New.Parameters.exists_finHeisenbergOp_rho_eq_smul` and
`New.Parameters.exists_intVacuum_eq_sum_of_isThetaFunction` in
`src/New/Derivatives/Vacuum/StandardDataProducts.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open NumberField IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℂ Γ₀)

/-- A finite Heisenberg operator takes a translate `ϱ(finVec z) F` to a multiple of the translate
by `x + z`, by a scalar of valuation one. -/
theorem exists_finHeisenbergOp_dataHeisenbergRep_finVec_eq_smul (s : n → ℤˣ)
    (x z : n → 𝔸ᶠ[E]) (F : W.spaceOfData s) :
    ∃ a : ℂ, v a = 1 ∧ W.finHeisenbergOp s x (W.dataHeisenbergRep s (W.finVec z) F) =
      a • W.dataHeisenbergRep s (W.finVec (x + z)) F := by
  refine ⟨(((W.semichar z)⁻¹ : Circle) : ℂ) *
    (((W.semichar x * W.semichar z / W.semichar (x + z) : Circle) * W.finiteDatum n x z : ℂ) *
      (W.semichar (x + z) : ℂ)), ?_, ?_⟩
  · rw [map_mul, map_mul, W.valuation_finHeisenbergOp_scalar v, W.valuation_semichar_inv v,
      W.valuation_semichar v, one_mul, one_mul]
  · rw [W.dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp, map_smul,
      finHeisenbergOp_finHeisenbergOp, W.dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp,
      smul_smul, smul_smul]
    congr 1
    have h := Circle.coe_mul (W.semichar (x + z)) (W.semichar (x + z))⁻¹
    rw [mul_inv_cancel, Circle.coe_one] at h
    linear_combination (((W.semichar z)⁻¹ : Circle) : ℂ) *
      (((W.semichar x * W.semichar z / W.semichar (x + z) : Circle) : ℂ) * W.finiteDatum n x z) * h

/-- **The integral vacuum as an integral combination of translates** (Div §4.9 (c), first half).
Let `θ` be a form on the standard space of data, invariant under its rational vectors, with
`W.entireThetaHom θ` injective, and let `c` be a scale whose integral vacuum `c ^ #n • vac` has
`v`-integral values `θ(ϱ(finVec x) vac°)`. Let `b` be a natural number with `v b = 1`, and `F` a
vector with `θ F = 1` whose theta function is entire and fixed by the signed translations along
`b • 𝔞₀ⁿ`. Then `vac° = ∑ⱼ aⱼ • ϱ(finVec (α⁻¹ yⱼ)) F` for finitely many `yⱼ` with `b yⱼ ∈ 𝔞₀ⁿ`
and `v (aⱼ) ≤ 1`. -/
theorem exists_integralVacuum_eq_sum_of_entireTheta
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hinj : Function.Injective (W.entireThetaHom θ)) {c : ℂ}
    (hc : ∀ x : n → 𝔸ᶠ[E], v (θ (W.dataHeisenbergRep 1 (W.finVec x) (W.integralVacuum c 1))) ≤ 1)
    {b : ℕ} (hb : v b = 1) {F : W.spaceOfData 1} (hF : θ F = 1)
    (hF_diff : Differentiable ℂ (W.entireTheta θ F))
    (hF_inv : ∀ z ∈ (b : E) • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) (W.entireTheta θ F) =
          W.entireTheta θ F) :
    ∃ (J : Type) (_ : Fintype J) (y : J → n → E) (a : J → ℂ),
      (∀ j, v (a j) ≤ 1) ∧ (∀ j, (b : E) • y j ∈ W.idealLattice n) ∧
      W.integralVacuum c 1 = ∑ j, a j • W.dataHeisenbergRep 1 (W.finVec (W.finImage (y j))) F := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  set r := Fintype.card (InfinitePlace E × n)
  obtain ⟨y, γ, cc, hy, hγ, havg, hinv⟩ :=
    W.exists_fin_smul_dataVacuum_eq_sum_finHeisenbergOp (n := n) hθ hinj (δ := (b : E))
      (N := b * b)
      (by rw [map_natCast]; exact natCast_mem _ b) (by simp) hF_diff
      (by simpa only [star_natCast] using hF_inv)
  set M : ℂ := (((b * b) ^ r : ℕ) : ℂ) with hM
  have hM0 : M ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero hb0 hb0))
  have hvM : v M⁻¹ = 1 := by
    rw [map_inv₀, hM, Nat.cast_pow, Nat.cast_mul, map_pow, map_mul, hb, mul_one, one_pow, inv_one]
  -- the values: `∑ cc i * θ(ϱ(finVec (α⁻¹ y i)) vac) = M`
  set t : Fin ((b * b) ^ r) → ℂ := fun i ↦
    θ (W.dataHeisenbergRep 1 (W.finVec (W.finImage (y i))) (W.dataVacuum (1 : n → ℤˣ)))
  have h_values : ∑ i, cc i * t i = M := by
    have := congrArg θ hinv
    simpa only [map_sum, map_smul, smul_eq_mul, hF, mul_one, t] using this
  -- the integral vacuum is `∑ (M⁻¹ * θ(ϱ (…) vac°)) • cc i • vac`
  have h_vac : W.integralVacuum c 1 = ∑ i, (M⁻¹ * θ (W.dataHeisenbergRep 1
      (W.finVec (W.finImage (y i))) (W.integralVacuum c 1))) •
        cc i • W.dataVacuum (1 : n → ℤˣ) := by
    simp only [apply_dataHeisenbergRep_integralVacuum, smul_smul]
    rw [← Finset.sum_smul, W.integralVacuum_def]
    congr 1
    calc c ^ Fintype.card n = M⁻¹ * c ^ Fintype.card n * ∑ i, cc i * t i := by
          rw [h_values, mul_assoc, mul_comm _ M, ← mul_assoc, inv_mul_cancel₀ hM0, one_mul]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  -- each `cc i • vac` is a sum of translates of `F` with scalars of valuation one
  choose a ha hrep using fun q : Fin ((b * b) ^ r) × Fin ((b * b) ^ r) ↦
    W.exists_finHeisenbergOp_dataHeisenbergRep_finVec_eq_smul v 1 (W.finImage (γ q.2))
      (W.finImage (-y q.1)) F
  refine ⟨Fin ((b * b) ^ r) × Fin ((b * b) ^ r), inferInstance, fun q ↦ γ q.2 - y q.1,
    fun q ↦ (M⁻¹ * θ (W.dataHeisenbergRep 1 (W.finVec (W.finImage (y q.1)))
      (W.integralVacuum c 1))) * a q, fun q ↦ ?_, fun q ↦ ?_, ?_⟩
  · rw [map_mul, map_mul, hvM, one_mul, ha, mul_one]
    exact hc _
  · rw [smul_sub]
    refine sub_mem ?_ (hy q.1)
    rw [Nat.cast_smul_eq_nsmul E, ← Nat.cast_smul_eq_nsmul (𝓞 E)]
    exact (W.idealLattice n).smul_mem _ (hγ q.2)
  · refine h_vac.trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [havg i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [hrep (i, j), smul_smul, sub_eq_add_neg, W.finImage_add]

end TauCeti.WeilData
