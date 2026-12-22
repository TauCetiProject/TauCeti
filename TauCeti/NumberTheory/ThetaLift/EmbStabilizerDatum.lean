/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.GroupTheory.DoubleCoset.ClassSum.CosetSum
public import TauCeti.NumberTheory.ThetaLift.EmbColumnDatum
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.RelativeNorm

/-!
# Class sums at the level of a row stabiliser

Let `χ` be a multiplicative character of a commutative ring `R`. The group `GL n R` acts on the
functions of matrices with rows `n` by the twisted translations
`(A • Ψ) x = χ (det A) * Ψ (A⁻¹ * x)`. For a function `F` of `n × c` matrices, the block datum
`x = [x₁ | x₂] ↦ χ (det x₂) * F (x₂⁻¹ * x₁)` is invariant under this action.

Let `H = embRowStabilizer φ w e` be the row stabiliser of an embedding `e` and suppose that `F` is
invariant under left multiplication by `H`. Then the restriction of the block datum to the `x` with
`x₂` in `H` is a product: it is the column datum at the columns `e` of `x₂` times `F x₁`. This
product datum is invariant under `H`, and the sum of its translates over `GL n R ⧸ H` is the block
datum. For a kernel on a group `G` for which right translation by a level `K` acts on the datum
through `GL n R`, it follows that the class sum of the kernel of the block datum at level `K` is
the class sum of the kernel of the product datum at the level of the elements over `H`.

## Main definitions

* `TauCeti.detTranslation χ`: the representation of `GL n R` by twisted translations.
* `TauCeti.colBlockDatum χ F`: the block datum.
* `TauCeti.embStabilizerDatum χ φ w e F`: the product datum.

## Main results

* `TauCeti.embStabilizerDatum_eq_ite`: the product datum is the block datum restricted to `H`.
* `TauCeti.relNorm_embStabilizerDatum`: the translates of the product datum add up to the block
  datum.
* `TauCeti.doubleCosetClassSum_embStabilizerDatum`: the equality of class sums.

## References

The statements follow `src/New/OneLift/ComparisonOperator/OneExchange.lean` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0): `New.Rows.twistedTranslate`,
`New.Rows.fullDatum`, `New.Rows.rowStabilizerDatum`, `New.Rows.twistedTranslate_fullDatum`,
`New.Rows.twistedTranslate_rowStabilizerDatum`, `New.Rows.fullDatum_eq_sum_twistedTranslate` and
`New.Rows.stdClassSum_rowStabilizer_eq`. The last is stated there for theta kernels, and here for
every kernel with the same translation law.
-/

public section

open Matrix

namespace TauCeti

variable {n r m c R S C : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommSemiring C]

/-! ### Twisted translations and the block datum -/

section Translation

variable (χ : MulChar R C)

/-- The action of `GL n R` on functions of matrices with rows `n` by twisted translations:
`A` sends `Ψ` to `x ↦ χ (det A) * Ψ (A⁻¹ * x)`. -/
noncomputable def detTranslation : Representation C (GL n R) (Matrix n c R → C) :=
  (Representation.ofLinearCharacter
    (χ.toUnitHom.comp GeneralLinearGroup.det)).funLeft (Matrix n c R)

/-- The value of a twisted translate. -/
@[simp]
theorem detTranslation_apply (A : GL n R) (Ψ : Matrix n c R → C) (x : Matrix n c R) :
    detTranslation χ A Ψ x = χ (A : Matrix n n R).det * Ψ ((↑A⁻¹ : Matrix n n R) * x) := by
  simp [detTranslation]

/-- The block datum `x = [x₁ | x₂] ↦ χ (det x₂) * F (x₂⁻¹ * x₁)`. It vanishes where `x₂` is not
invertible. For the character `χ⁻¹` it is the row function of
`Subring.areMatrixPartners_top_blockData`. -/
noncomputable def colBlockDatum (F : Matrix n c R → C) (x : Matrix n (c ⊕ n) R) : C :=
  χ x.toCols₂.det * F (x.toCols₂⁻¹ * x.toCols₁)

variable {χ}

/-- The value of the block datum. -/
theorem colBlockDatum_apply (F : Matrix n c R → C) (x : Matrix n (c ⊕ n) R) :
    colBlockDatum χ F x = χ x.toCols₂.det * F (x.toCols₂⁻¹ * x.toCols₁) := (rfl)

/-- The block datum vanishes where the square block is not invertible. -/
theorem colBlockDatum_eq_zero {F : Matrix n c R → C} {x : Matrix n (c ⊕ n) R}
    (hx : ¬IsUnit x.toCols₂) : colBlockDatum χ F x = 0 := by
  rw [colBlockDatum_apply, χ.map_nonunit (mt (isUnit_iff_isUnit_det _).2 hx), zero_mul]

/-- **The block datum is invariant under twisted translations.** The factor `χ (det A)` cancels
the change of `χ (det x₂)`, and `x₂⁻¹ * x₁` does not change. -/
@[simp]
theorem detTranslation_colBlockDatum (A : GL n R) (F : Matrix n c R → C) :
    detTranslation χ A (colBlockDatum χ F) = colBlockDatum χ F := by
  ext x
  rw [← x.fromCols_toCols]
  generalize x.toCols₂ = y
  by_cases hy : IsUnit y
  · obtain ⟨Y, rfl⟩ := hy
    simp [colBlockDatum_apply, mul_fromCols, ← mul_assoc (χ _), ← map_mul, ← det_mul,
      Matrix.mul_inv_rev, Matrix.mul_assoc]
  · have hy' : ¬IsUnit ((↑A⁻¹ : Matrix n n R) * y) := by simpa using hy
    rw [detTranslation_apply, mul_fromCols, colBlockDatum_eq_zero (by simpa using hy'),
      colBlockDatum_eq_zero (by simpa using hy), mul_zero]

end Translation

/-! ### The product datum of a row stabiliser -/

variable [Fintype r] [DecidableEq r] [Semiring S]
  {χ : MulChar R C} {φ : R →+* S} {w : Matrix m n S} {e : r ↪ n} {F : Matrix n c R → C}

variable (χ φ w e F) in
open scoped Classical in
/-- The product datum: at `x = [x₁ | x₂]` it is the column datum at the columns `e` of `x₂` times
`F x₁` if the columns of `x₂` off the image of `e` are those of the identity matrix, and `0`
otherwise. -/
noncomputable def embStabilizerDatum (x : Matrix n (c ⊕ n) R) : C :=
  if ∀ j ∉ Set.range e, ∀ i, x.toCols₂ i j = (1 : Matrix n n R) i j then
    embColumnDatum χ φ w e (x.toCols₂.submatrix id e) * F x.toCols₁
  else 0

/-- The product datum as a conditional, for any decidability instance of its condition. -/
theorem embStabilizerDatum_apply (x : Matrix n (c ⊕ n) R)
    [Decidable (∀ j ∉ Set.range e, ∀ i, x.toCols₂ i j = (1 : Matrix n n R) i j)] :
    embStabilizerDatum χ φ w e F x =
      if ∀ j ∉ Set.range e, ∀ i, x.toCols₂ i j = (1 : Matrix n n R) i j then
        embColumnDatum χ φ w e (x.toCols₂.submatrix id e) * F x.toCols₁
      else 0 := by
  unfold embStabilizerDatum
  congr

/-- The product datum vanishes where the square block is not invertible. -/
theorem embStabilizerDatum_eq_zero {x : Matrix n (c ⊕ n) R} (hx : ¬IsUnit x.toCols₂) :
    embStabilizerDatum χ φ w e F x = 0 := by
  classical
  rw [embStabilizerDatum_apply]
  split_ifs with hcol
  · by_cases hw : w * (x.toCols₂.submatrix id e).map φ = w.submatrix id e
    · rw [embColumnDatum_of_mul_map_eq hw, submatrix_submatrix, Function.id_comp,
        Function.comp_id, ← det_eq_det_submatrix_of_col_eq_one _ e hcol,
        χ.map_nonunit (mt (isUnit_iff_isUnit_det _).2 hx), zero_mul]
    · rw [embColumnDatum_eq_zero_of_mul_map_ne hw, zero_mul]
  · rfl

/-- **The product datum is the block datum restricted to the row stabiliser.** If `F` is invariant
under left multiplication by `H = embRowStabilizer φ w e`, then at `x = [x₁ | z]` with
`z ∈ GL n R` the product datum is the block datum if `z ∈ H`, and `0` otherwise. -/
theorem embStabilizerDatum_eq_ite
    (hF : ∀ A ∈ embRowStabilizer φ w e, ∀ y, F ((A : Matrix n n R) * y) = F y)
    {x : Matrix n (c ⊕ n) R} {z : GL n R} (hz : (z : Matrix n n R) = x.toCols₂)
    [Decidable (z ∈ embRowStabilizer φ w e)] :
    embStabilizerDatum χ φ w e F x =
      if z ∈ embRowStabilizer φ w e then colBlockDatum χ F x else 0 := by
  classical
  have hcol : z ∈ columnRowFixingSubgroup R (Set.range e)ᶜ ∅ ↔
      ∀ j ∉ Set.range e, ∀ i, x.toCols₂ i j = (1 : Matrix n n R) i j := by
    simp [mem_columnRowFixingSubgroup_iff, hz]
  rw [embStabilizerDatum_apply]
  by_cases h : z ∈ columnRowFixingSubgroup R (Set.range e)ᶜ ∅
  · rw [ite_eq_left (hcol.1 h), colBlockDatum_apply, ← hz,
      embColumnDatum_mul_eq_ite_mem_embRowStabilizer hF h, coe_units_inv]
  · rw [ite_eq_right (mt hcol.2 h), ite_eq_right fun hH ↦ h (mem_embRowStabilizer_iff.1 hH).1]

/-- **Translates of the product datum.** If `F` is invariant under left multiplication by
`H = embRowStabilizer φ w e`, then at `x = [x₁ | z]` with `z ∈ GL n R` the twisted translate by
`A` of the product datum is the block datum if `z` lies in the coset `A H`, and `0` otherwise. -/
theorem detTranslation_embStabilizerDatum_apply
    (hF : ∀ A ∈ embRowStabilizer φ w e, ∀ y, F ((A : Matrix n n R) * y) = F y) (A : GL n R)
    {x : Matrix n (c ⊕ n) R} {z : GL n R} (hz : (z : Matrix n n R) = x.toCols₂)
    [Decidable (A⁻¹ * z ∈ embRowStabilizer φ w e)] :
    detTranslation χ A (embStabilizerDatum χ φ w e F) x =
      if A⁻¹ * z ∈ embRowStabilizer φ w e then colBlockDatum χ F x else 0 := by
  have hz' : ((A⁻¹ * z : GL n R) : Matrix n n R) =
      ((↑A⁻¹ : Matrix n n R) * x).toCols₂ := by
    rw [Units.val_mul, hz]
    nth_rw 2 [← x.fromCols_toCols]
    rw [mul_fromCols, toCols₂_fromCols]
  rw [detTranslation_apply, embStabilizerDatum_eq_ite hF hz', mul_ite, mul_zero,
    ← detTranslation_apply, detTranslation_colBlockDatum]

/-- The twisted translates of the product datum vanish where the square block is not
invertible. -/
theorem detTranslation_embStabilizerDatum_eq_zero (A : GL n R) {x : Matrix n (c ⊕ n) R}
    (hx : ¬IsUnit x.toCols₂) : detTranslation χ A (embStabilizerDatum χ φ w e F) x = 0 := by
  rw [detTranslation_apply, embStabilizerDatum_eq_zero, mul_zero]
  rw [← x.fromCols_toCols, mul_fromCols, toCols₂_fromCols]
  simpa using hx

/-- If `F` is invariant under left multiplication by the row stabiliser, then the product datum is
invariant under the twisted translations by the row stabiliser. -/
theorem detTranslation_embStabilizerDatum_of_mem
    (hF : ∀ A ∈ embRowStabilizer φ w e, ∀ y, F ((A : Matrix n n R) * y) = F y) {A : GL n R}
    (hA : A ∈ embRowStabilizer φ w e) :
    detTranslation χ A (embStabilizerDatum χ φ w e F) = embStabilizerDatum χ φ w e F := by
  classical
  ext x
  by_cases hx : IsUnit x.toCols₂
  · obtain ⟨z, hz⟩ := hx
    rw [detTranslation_embStabilizerDatum_apply hF A hz, embStabilizerDatum_eq_ite hF hz]
    simp only [Subgroup.mul_mem_cancel_left _ (inv_mem hA)]
  · rw [detTranslation_embStabilizerDatum_eq_zero A hx, embStabilizerDatum_eq_zero hx]

/-- **The block datum is the sum of the translates of the product datum.** If `F` is invariant
under left multiplication by `H = embRowStabilizer φ w e` and `H` has finite index, then the
twisted translates of the product datum over `GL n R ⧸ H` add up to the block datum. An invertible
square block lies in exactly one coset of `H`. -/
theorem relNorm_embStabilizerDatum [Fintype (GL n R ⧸ embRowStabilizer φ w e)]
    (hF : ∀ A ∈ embRowStabilizer φ w e, ∀ y, F ((A : Matrix n n R) * y) = F y) :
    (detTranslation χ).relNorm (embRowStabilizer φ w e) (embStabilizerDatum χ φ w e F) =
      colBlockDatum χ F := by
  classical
  ext x
  rw [Representation.relNorm_apply, Finset.sum_apply]
  by_cases hx : IsUnit x.toCols₂
  · obtain ⟨z, hz⟩ := hx
    simp [detTranslation_embStabilizerDatum_apply hF _ hz, ← QuotientGroup.eq]
  · simp [detTranslation_embStabilizerDatum_eq_zero _ hx, colBlockDatum_eq_zero hx]

/-! ### Class sums -/

variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℚ W] {Γ K : Subgroup G}

/-- **Class sums at the level of a row stabiliser.** Let `ρ` map a level `K` onto `GL n R`, and let
`θ` be an additive map from data to functions on `G`, such that right translation of `θ Ψ` by
`k ∈ K` is `θ` of the twisted translate of `Ψ` by `ρ k`. Let `F` be invariant under left
multiplication by `H = embRowStabilizer φ w e`, of finite index, and let `θ` of the product datum be
left invariant under `Γ`. Then the class sum of `θ` of the product datum, at the level of the
elements of `K` over `H`, is the class sum of `θ` of the block datum at level `K`. -/
theorem doubleCosetClassSum_embStabilizerDatum [(embRowStabilizer φ w e).FiniteIndex]
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)] {ρ : K →* GL n R}
    (hρ : Function.Surjective ρ) (θ : (Matrix n (c ⊕ n) R → C) →+ (G → W))
    (hθ : ∀ (k : K) Ψ g, θ Ψ (g * k) = θ (detTranslation χ (ρ k) Ψ) g)
    (hF : ∀ A ∈ embRowStabilizer φ w e, ∀ y, F ((A : Matrix n n R) * y) = F y)
    (hΓ : ∀ γ ∈ Γ, ∀ g, θ (embStabilizerDatum χ φ w e F) (γ * g) =
      θ (embStabilizerDatum χ φ w e F) g) :
    doubleCosetClassSum Γ (((embRowStabilizer φ w e).comap ρ).map K.subtype)
        (θ (embStabilizerDatum χ φ w e F)) =
      doubleCosetClassSum Γ K (θ (colBlockDatum χ F)) := by
  let H := embRowStabilizer φ w e
  let J : Subgroup G := (H.comap ρ).map K.subtype
  have hJ (k : K) : k ∈ J.subgroupOf K ↔ ρ k ∈ H := by
    simp [J, Subgroup.mem_subgroupOf]
  have : (J.subgroupOf K).FiniteIndex := by
    rw [show J.subgroupOf K = H.comap ρ from Subgroup.ext hJ]
    infer_instance
  let _ : Fintype (K ⧸ J.subgroupOf K) := Subgroup.fintypeQuotientOfFiniteIndex
  let _ : Fintype (GL n R ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  -- The images under `ρ` of representatives of `K ⧸ J` represent `GL n R ⧸ H`.
  have hbij : Function.Bijective
      fun q : K ⧸ J.subgroupOf K ↦ (QuotientGroup.mk (ρ q.out) : GL n R ⧸ H) := by
    refine ⟨fun q q' h ↦ ?_, fun p ↦ ?_⟩
    · rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq, hJ, map_mul,
        map_inv]
      exact QuotientGroup.eq.1 h
    · obtain ⟨k, hk⟩ := hρ p.out
      refine ⟨QuotientGroup.mk k, ?_⟩
      rw [← QuotientGroup.out_eq' p, ← hk, QuotientGroup.eq, ← map_inv, ← map_mul, ← hJ,
        ← QuotientGroup.eq, QuotientGroup.out_eq']
  have hsum : θ (colBlockDatum χ F) = fun g ↦ ∑ q : K ⧸ J.subgroupOf K,
      θ (embStabilizerDatum χ φ w e F) (g * (q.out : K)) := by
    rw [← relNorm_embStabilizerDatum hF, Representation.relNorm_apply_eq_sum_of_bijective _ _ hbij
      fun h ↦ detTranslation_embStabilizerDatum_of_mem hF h.property]
    ext g
    simp [hθ]
  rw [hsum]
  refine (doubleCosetClassSum_sum_mul_out (Subgroup.map_subtype_le _) hΓ ?_).symm
  rintro _ ⟨k, hk, rfl⟩ g
  rw [Subgroup.subtype_apply, hθ, detTranslation_embStabilizerDatum_of_mem hF hk]

end TauCeti
