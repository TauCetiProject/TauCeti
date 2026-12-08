/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Arakelov.Absolute
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

/-!
# Adelic heights of vectors

Let `K` be a number field, `A` a matrix with entries in the adele ring `𝔸_K`, and `L / K` a
finite extension. Twisting the Euclidean height of vectors in `L^n` by `A` place by place gives
the **adelic height**

```text
adelicHeight A x = ∏_{w ∣ ∞} |A_{v(w)} x|_w ^ (mult w / [L : ℚ])
                 · ∏_{w ∤ ∞} (max_i |(A_{v(w)} x)_i|_w) ^ (1 / [L : ℚ]),
```

where `w` runs over the places of `L`, `v(w)` is the place of `K` below `w`, the component
`A_{v(w)}` acts on `L_w^n` through the extension map `𝔸_K → 𝔸_L` (`NumberField.adeleExtension`),
`|·|_w` is the Euclidean norm at an infinite place and the ideal-normalised absolute value at a
finite one. This is the height `H_A` of Roy and Thunder's absolute Siegel lemma.

## Main definitions

* `Matrix.adelicHeight A x`: the adelic height of `x ∈ L^ι` for an adelic matrix `A` over `K`.

## Main results

* `Matrix.adelicHeight_def`: the defining product over the places of `L`.
* `Matrix.adelicHeight_eq_mulVec`: the same product through the local matrices `A_{v(w)}`.
* `Matrix.adelicHeight_one`, `Matrix.adelicHeight_one_eq_absoluteHeight2`: for `A = 1` the
  adelic height is the Euclidean height `TauCeti.height2` over `L`, that is
  `TauCeti.absoluteHeight2`; for `x ∈ K^ι` it is `TauCeti.height2` over `K`
  (`Matrix.adelicHeight_one_algebraMap`).
* `Matrix.adelicHeight_mul_map_algebraMap`: change of basis, `H_{A g}(x) = H_A(g x)` for every
  matrix `g` with entries in `K`.
* `Matrix.adelicHeight_smul_of_mul_eq_one`, `Matrix.GeneralLinearGroup.adelicHeight_smul`: if
  `A` has a left inverse over `𝔸_K` (for instance `A ∈ GL_n(𝔸_K)`), the adelic height is
  invariant under scaling by `L^×`. At all but finitely many finite places both `A` and its left
  inverse are integral, so the local factor of `x ≠ 0` is `1`; the product formula of `L` then
  removes the scalar.
* `Matrix.adelicHeight_reindex`: relabelling the rows and columns of `A` and the coordinates of `x`
  does not change the adelic height.
* `Matrix.adelicHeight_smul_one_of_unique`, `Matrix.GeneralLinearGroup.adelicHeight_of_unique`: in
  one variable the adelic height of every nonzero vector is `|det A|_𝔸`, the idele norm of
  `det A` raised to the power `1 / [K : ℚ]`, whatever the extension `L`.

## References

* D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. 476 (1996), 1–26.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Chapter 2.
-/

public section

open IsDedekindDomain Module NumberField TauCeti
open scoped Matrix

namespace Matrix

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The **adelic height** of a vector `x ∈ L^ι` for an adelic matrix `A` over `K`: the product
over the infinite places `w` of `L` of the Euclidean norm of `A_{v(w)} x`, with exponent
`mult w / [L : ℚ]`, and over the finite places of `L` of the max norm of `A_{v(w)} x` for the
ideal-normalised absolute value, with exponent `1 / [L : ℚ]`. The component `A_{v(w)}` acts on
`L_w` through the extension map `𝔸_K → 𝔸_L`. For `A = 1` this is `TauCeti.height2` over `L`
(`Matrix.adelicHeight_one`). -/
noncomputable def adelicHeight (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (x : ι → L) : ℝ :=
  (∏ w : InfinitePlace L,
      (∑ i, ‖∑ j, (adeleExtension (𝓞 K) K (𝓞 L) L (A i j)).1 w *
        algebraMap L w.Completion (x j)‖ ^ 2) ^ ((w.mult : ℝ) / (2 * finrank ℚ L))) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 L),
      (⨆ i, ‖∑ j, (adeleExtension (𝓞 K) K (𝓞 L) L (A i j)).2 v *
        algebraMap L (v.adicCompletion L) (x j)‖) ^ ((1 : ℝ) / finrank ℚ L)

/-- The defining formula of `Matrix.adelicHeight`, as a product over the infinite places and the
finite places of `L`. -/
theorem adelicHeight_def (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (x : ι → L) :
    adelicHeight A x =
      (∏ w : InfinitePlace L,
          (∑ i, ‖∑ j, (adeleExtension (𝓞 K) K (𝓞 L) L (A i j)).1 w *
            algebraMap L w.Completion (x j)‖ ^ 2) ^ ((w.mult : ℝ) / (2 * finrank ℚ L))) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 L),
          (⨆ i, ‖∑ j, (adeleExtension (𝓞 K) K (𝓞 L) L (A i j)).2 v *
            algebraMap L (v.adicCompletion L) (x j)‖) ^ ((1 : ℝ) / finrank ℚ L) :=
  (rfl)

/-- The adelic height through the local matrices `A_{v(w)}`: the components of the entries of `A`
at the places of `L` (`NumberField.adeleExtensionInfiniteComponent`,
`NumberField.adeleExtensionFiniteComponent`) applied to the images of `x` in the completions. -/
theorem adelicHeight_eq_mulVec (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (x : ι → L) :
    adelicHeight A x =
      (∏ w : InfinitePlace L,
          (∑ i, ‖(A.map (adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w) *ᵥ
            fun j ↦ algebraMap L w.Completion (x j)) i‖ ^ 2) ^
              ((w.mult : ℝ) / (2 * finrank ℚ L))) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 L),
          (⨆ i, ‖(A.map (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) *ᵥ
            fun j ↦ algebraMap L (v.adicCompletion L) (x j)) i‖) ^ ((1 : ℝ) / finrank ℚ L) := by
  simp only [adelicHeight_def, Matrix.mulVec, dotProduct, Matrix.map_apply,
    adeleExtensionInfiniteComponent_apply, adeleExtensionFiniteComponent_apply]

/-! ### Basic properties -/

/-- The adelic height is nonnegative. -/
theorem adelicHeight_nonneg (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (x : ι → L) :
    0 ≤ adelicHeight A x :=
  mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
    (finprod_nonneg fun _ ↦ Real.rpow_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) _)

/-- The adelic height of the zero vector is zero. -/
@[simp]
theorem adelicHeight_zero_right (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) :
    adelicHeight A (0 : ι → L) = 0 := by
  have hw (w : InfinitePlace L) : (w.mult : ℝ) / (2 * finrank ℚ L) ≠ 0 :=
    div_ne_zero InfinitePlace.mult_coe_ne_zero
      (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr finrank_pos.ne'))
  rw [adelicHeight, Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary _)), zero_mul]
  simp [Real.zero_rpow (hw _)]

/-- **Standard data.** For `A = 1` the adelic height is the Euclidean height `TauCeti.height2`
over `L`. -/
theorem adelicHeight_one [DecidableEq ι] (x : ι → L) :
    adelicHeight (1 : Matrix ι ι (AdeleRing (𝓞 K) K)) x = height2 x := by
  rw [adelicHeight_eq_mulVec, height2_eq]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    simp only [InfinitePlace.norm_embedding_eq, InfinitePlace.Completion.norm_algebraMap]
    congr 2
    exact congrArg (@Finset.univ ι) (Subsingleton.elim _ _)
  · rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun v ↦ ?_
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    simp only [FinitePlace.equivHeightOneSpectrum_symm_apply,
      FinitePlace.norm_algebraMap_adicCompletion, FinitePlace.mk_apply]

/-- **Standard data.** For `A = 1` and a vector `x ∈ K^ι` with entries in the base field, the
adelic height of the image of `x` in `L^ι` is the Euclidean height `TauCeti.height2` over `K`. -/
theorem adelicHeight_one_algebraMap [DecidableEq ι] (x : ι → K) :
    adelicHeight (1 : Matrix ι ι (AdeleRing (𝓞 K) K)) (algebraMap K L ∘ x) = height2 x := by
  rw [adelicHeight_one, height2_algebraMap]

/-- **Standard data.** For `A = 1` the adelic height is the absolute Euclidean height
`TauCeti.absoluteHeight2`. -/
theorem adelicHeight_one_eq_absoluteHeight2 [DecidableEq ι] (x : ι → L) :
    adelicHeight (1 : Matrix ι ι (AdeleRing (𝓞 K) K)) x = absoluteHeight2 x := by
  rw [adelicHeight_one, absoluteHeight2_eq]

/-- **Change of basis.** For a matrix `g` with entries in `K`, the adelic height of `x` for
`A * g` is the adelic height of `g x` for `A`; for `g ∈ GL_n(K)` this is
`H_{A g}(g⁻¹ x) = H_A(x)`. -/
theorem adelicHeight_mul_map_algebraMap {ι'' : Type*} [Fintype ι'']
    (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (g : Matrix ι ι'' K) (x : ι'' → L) :
    adelicHeight (A * g.map (algebraMap K (AdeleRing (𝓞 K) K))) x =
      adelicHeight A (g.map (algebraMap K L) *ᵥ x) := by
  simp only [adelicHeight_eq_mulVec,
    map_mul_map_algebraMap_mulVec _ (adeleExtensionInfiniteComponent_algebraMap _ _ _ _ _),
    map_mul_map_algebraMap_mulVec _ (adeleExtensionFiniteComponent_algebraMap _ _ _ _ _)]

/-! ### Invariance under scaling -/

/-- If `A` has a left inverse over `𝔸_K` and `x ≠ 0`, then at all but finitely many finite places
of `L` the max norm of `A_{v(w)} x` is `1`. -/
private theorem hasFiniteMulSupport_iSup_norm_mulVec [DecidableEq ι]
    {A : Matrix ι' ι (AdeleRing (𝓞 K) K)} {C : Matrix ι ι' (AdeleRing (𝓞 K) K)}
    (hCA : C * A = 1) {x : ι → L} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 L) ↦
      ⨆ i, ‖(A.map (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) *ᵥ
        fun j ↦ algebraMap L (v.adicCompletion L) (x j)) i‖ := by
  have hint (a : AdeleRing (𝓞 K) K) : ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ‖adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v a‖ ≤ 1 :=
    (eventually_adeleExtensionFiniteComponent_mem_adicCompletionIntegers _ _ _ _ a).mono
      fun _ hv ↦ Valued.toNormedField.norm_le_one_iff.mpr hv
  have hA : ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ i j, ‖adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v (A i j)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ hint (A i j)
  have hC : ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ i j, ‖adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v (C i j)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ hint (C i j)
  have hx1 : ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ⨆ j, ‖algebraMap L (v.adicCompletion L) (x j)‖ = 1 := by
    refine hasFiniteMulSupport_iff_eventually_eq_one.1 ?_
    convert (FinitePlace.hasFiniteMulSupport_iSup hx).comp_of_injective
      FinitePlace.equivHeightOneSpectrum.symm.injective
    simp only [Function.comp_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
      FinitePlace.norm_algebraMap_adicCompletion, FinitePlace.mk_apply]
  refine hasFiniteMulSupport_iff_eventually_eq_one.2 ((hA.and hC).and hx1 |>.mono ?_)
  rintro v ⟨⟨hAv, hCv⟩, hxv⟩
  set φ := adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v
  set u : ι → v.adicCompletion L := fun j ↦ algebraMap L (v.adicCompletion L) (x j)
  have hCA' : C.map φ * A.map φ = 1 := by
    rw [← Matrix.map_mul, hCA, Matrix.map_one _ (map_zero _) (map_one _)]
  have hle := iSup_norm_mulVec_le (A.map φ) hAv u
  have hge := iSup_norm_mulVec_le (C.map φ) hCv (A.map φ *ᵥ u)
  rw [Matrix.mulVec_mulVec, hCA', Matrix.one_mulVec] at hge
  exact le_antisymm (hle.trans hxv.le) (hxv.symm.le.trans hge)

/-- **Scaling.** If `A` has a left inverse over `𝔸_K`, the adelic height is invariant under
multiplication of the vector by a nonzero scalar. -/
theorem adelicHeight_smul_of_mul_eq_one [DecidableEq ι] {A : Matrix ι' ι (AdeleRing (𝓞 K) K)}
    {C : Matrix ι ι' (AdeleRing (𝓞 K) K)} (hCA : C * A = 1) (x : ι → L) {a : L} (ha : a ≠ 0) :
    adelicHeight A (a • x) = adelicHeight A x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero]
  have hinf (w : InfinitePlace L) :
      (∑ i, ‖(A.map (adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w) *ᵥ
          fun j ↦ algebraMap L w.Completion ((a • x) j)) i‖ ^ 2) ^
          ((w.mult : ℝ) / (2 * finrank ℚ L)) =
        w a ^ ((w.mult : ℝ) / finrank ℚ L) *
          (∑ i, ‖(A.map (adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w) *ᵥ
            fun j ↦ algebraMap L w.Completion (x j)) i‖ ^ 2) ^
            ((w.mult : ℝ) / (2 * finrank ℚ L)) := by
    simp_rw [mulVec_algebraMap_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
      InfinitePlace.Completion.norm_algebraMap, mul_pow, ← Finset.mul_sum]
    rw [Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w a)]
    congr 2
    field_simp
    norm_num
  have hfin (v : HeightOneSpectrum (𝓞 L)) :
      (⨆ i, ‖(A.map (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) *ᵥ
          fun j ↦ algebraMap L (v.adicCompletion L) ((a • x) j)) i‖) ^ ((1 : ℝ) / finrank ℚ L) =
        ‖algebraMap L (v.adicCompletion L) a‖ ^ ((1 : ℝ) / finrank ℚ L) *
          (⨆ i, ‖(A.map (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) *ᵥ
            fun j ↦ algebraMap L (v.adicCompletion L) (x j)) i‖) ^ ((1 : ℝ) / finrank ℚ L) := by
    simp_rw [mulVec_algebraMap_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    rw [← Real.mul_iSup_of_nonneg (norm_nonneg _),
      Real.mul_rpow (norm_nonneg _) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
  have hfin_supp : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 L) ↦
      (⨆ i, ‖(A.map (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) *ᵥ
        fun j ↦ algebraMap L (v.adicCompletion L) (x j)) i‖) ^ ((1 : ℝ) / finrank ℚ L) :=
    (hasFiniteMulSupport_iSup_norm_mulVec hCA hx).comp
      (g := fun t : ℝ ↦ t ^ ((1 : ℝ) / finrank ℚ L)) (by simp)
  have ha_supp : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 L) ↦
      ‖algebraMap L (v.adicCompletion L) a‖ ^ ((1 : ℝ) / finrank ℚ L) := by
    refine ((GlobalNumberFields.hasFiniteMulSupport_normAbs ha).comp_of_injective
      Sum.inl_injective).subset fun v hv ↦ ?_
    simp only [Function.mem_mulSupport, Function.comp_apply,
      GlobalNumberFields.normAbs_inl] at hv ⊢
    rwa [FinitePlace.norm_algebraMap_adicCompletion_eq_adicAbv] at hv
  rw [adelicHeight_eq_mulVec, adelicHeight_eq_mulVec]
  simp_rw [hinf, hfin]
  rw [Finset.prod_mul_distrib, finprod_mul_distrib ha_supp hfin_supp, mul_mul_mul_comm,
    GlobalNumberFields.prod_rpow_mul_finprod_rpow_eq_one ha, one_mul]

/-- **Reindexing.** Relabelling the rows and the columns of `A`, together with the coordinates of
the vector, does not change the adelic height. -/
theorem adelicHeight_reindex {κ κ' : Type*} [Fintype κ] [Fintype κ'] (e' : ι' ≃ κ') (e : ι ≃ κ)
    (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (x : κ → L) :
    adelicHeight (reindex e' e A) x = adelicHeight A (x ∘ e) := by
  simp only [adelicHeight_def, reindex_apply, submatrix_apply, Function.comp_apply]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← e'.sum_comp]
    simp only [Equiv.symm_apply_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
  · refine finprod_congr fun v ↦ ?_
    rw [← e'.iSup_comp]
    simp only [Equiv.symm_apply_apply]
    congr 2
    ext i
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]

/-! ### One variable -/

/-- **One variable.** For an idele `a` of `K` and a one-element index type `σ`, the adelic height
over `L` of every nonzero vector for the scalar matrix `a` is `|a|_𝔸`, the idele norm of `a` raised
to the power `1 / [K : ℚ]`. In particular it depends neither on the vector nor on `L`. -/
theorem adelicHeight_smul_one_of_unique {σ : Type*} [Unique σ] [DecidableEq σ]
    (a : IdeleGroup (𝓞 K) K) {y : σ → L} (hy : y ≠ 0) :
    adelicHeight ((a : AdeleRing (𝓞 K) K) • (1 : Matrix σ σ (AdeleRing (𝓞 K) K))) y =
      (GlobalNumberFields.ideleNorm a : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹) := by
  -- The height of a nonzero vector does not depend on it, so take the vector `1`.
  have hy0 : y default ≠ 0 := fun h ↦ hy (funext fun i ↦ by rw [Unique.eq_default i, h]; rfl)
  have hy1 : y = y default • (1 : σ → L) := funext fun i ↦ by simp [Unique.eq_default i]
  have hCA : ((↑a⁻¹ : AdeleRing (𝓞 K) K) • (1 : Matrix σ σ (AdeleRing (𝓞 K) K))) *
      ((a : AdeleRing (𝓞 K) K) • 1) = 1 := by
    rw [smul_mul_smul_comm, Units.inv_mul, one_mul, one_smul]
  have ha : ((a : AdeleRing (𝓞 K) K) • (1 : Matrix σ σ (AdeleRing (𝓞 K) K))) default default =
      a := by simp
  -- Both sides are `[L : ℚ]`-th roots of the idele norm of the image `x` of `a` in the ideles
  -- of `L`.
  set x := GlobalNumberFields.ideleExtension K L a
  have hD : (finrank ℚ L : ℝ) = finrank ℚ K * finrank K L := by
    exact_mod_cast (finrank_mul_finrank ℚ K L).symm
  have hN : (GlobalNumberFields.ideleNorm a : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹) =
      (GlobalNumberFields.ideleNorm x : ℝ) ^ ((finrank ℚ L : ℝ)⁻¹) := by
    rw [GlobalNumberFields.ideleNorm_ideleExtension, Units.val_pow_eq_pow_val, NNReal.coe_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _), hD]
    congr 1
    field_simp [(finrank_pos (R := K) (M := L)).ne']
  rw [hy1, adelicHeight_smul_of_mul_eq_one hCA _ hy0, adelicHeight_def, hN,
    GlobalNumberFields.coe_ideleNorm]
  simp only [Fintype.sum_unique, ha, Pi.one_apply, map_one, mul_one, ciSup_unique,
    InfinitePlace.completionNormalizedAbsValue_apply, InfinitePlace.coe_ideleInfiniteCoord,
    HeightOneSpectrum.coe_ideleFiniteCoord, GlobalNumberFields.coe_ideleExtension, x]
  -- Distribute the root over the product: the finite product is a product over a finite set
  -- outside which every factor is `1`.
  have hs : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 L) ↦
      ‖(adeleExtension (𝓞 K) K (𝓞 L) L a).2 v‖ := by
    simpa only [HeightOneSpectrum.coe_ideleFiniteCoord, GlobalNumberFields.coe_ideleExtension, x]
      using GlobalNumberFields.hasFiniteMulSupport_norm_ideleFiniteCoord x
  have hsub (r : ℝ) : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 L) ↦
      ‖(adeleExtension (𝓞 K) K (𝓞 L) L a).2 v‖ ^ r) ⊆ hs.toFinset := fun v hv ↦
    hs.mem_toFinset.mpr fun h ↦ hv (by simp only [h, Real.one_rpow])
  rw [Real.mul_rpow (by positivity) (finprod_nonneg fun _ ↦ norm_nonneg _),
    ← Real.finsetProd_rpow _ _ fun _ _ ↦ by positivity,
    finprod_eq_prod_of_mulSupport_subset _ (hsub _),
    finprod_eq_prod_of_mulSupport_subset _ hs.coe_toFinset.ge,
    ← Real.finsetProd_rpow _ _ fun _ _ ↦ norm_nonneg _]
  simp only [one_div]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  field_simp
  norm_num

namespace GeneralLinearGroup

/-- **One variable.** For `A ∈ GL_1(𝔸_K)` (indexed by any one-element type), the adelic height
over `L` of every nonzero vector is `|det A|_𝔸`, the idele norm of `det A` raised to the power
`1 / [K : ℚ]`. -/
theorem adelicHeight_of_unique {σ : Type*} [Unique σ] [DecidableEq σ]
    (A : GL σ (AdeleRing (𝓞 K) K)) {y : σ → L} (hy : y ≠ 0) :
    adelicHeight (A : Matrix σ σ (AdeleRing (𝓞 K) K)) y =
      (GlobalNumberFields.ideleNorm (det A) : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹) := by
  have hA : (A : Matrix σ σ (AdeleRing (𝓞 K) K)) =
      ((det A : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K) • 1 := by
    ext i j
    simp [Subsingleton.elim i default, Subsingleton.elim j default, Matrix.det_unique]
  rw [hA, adelicHeight_smul_one_of_unique _ hy]

/-- **Scaling.** For `A ∈ GL_n(𝔸_K)` the adelic height is invariant under multiplication of the
vector by a nonzero scalar. -/
theorem adelicHeight_smul [DecidableEq ι] (A : GL ι (AdeleRing (𝓞 K) K)) (x : ι → L) {a : L}
    (ha : a ≠ 0) : adelicHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K)) (a • x) =
      adelicHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K)) x :=
  adelicHeight_smul_of_mul_eq_one (C := (A⁻¹ : GL ι _)) (by simp) x ha

end GeneralLinearGroup

end Matrix
