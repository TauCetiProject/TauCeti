/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Arakelov.Absolute
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.Analysis.Matrix.Ultra.Mul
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

* `TauCeti.adelicHeight A x`: the adelic height of `x ∈ L^ι` for an adelic matrix `A` over `K`.

## Main results

* `TauCeti.adelicHeight_one`, `TauCeti.adelicHeight_one_eq_absoluteHeight2`: for `A = 1` the
  adelic height is the Euclidean height `TauCeti.height2` over `L`, that is
  `TauCeti.absoluteHeight2`.
* `TauCeti.adelicHeight_mul_map_algebraMap`: change of basis, `H_{A g}(x) = H_A(g x)` for every
  matrix `g` with entries in `K`.
* `TauCeti.adelicHeight_smul_of_mul_eq_one`, `TauCeti.adelicHeight_smul`: if `A` has a left
  inverse over `𝔸_K` (for instance `A ∈ GL_n(𝔸_K)`), the adelic height is invariant under
  scaling by `L^×`. At all but finitely many finite places both `A` and its left inverse are
  integral, so the local factor of `x ≠ 0` is `1`; the product formula of `L` then removes the
  scalar.

## References

* D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. 476 (1996), 1–26.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Chapter 2.
-/

public section

open IsDedekindDomain Module NumberField
open scoped Matrix

namespace TauCeti

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The **adelic height** of a vector `x ∈ L^ι` for an adelic matrix `A` over `K`: the product
over the infinite places `w` of `L` of the Euclidean norm of `A_{v(w)} x`, with exponent
`mult w / [L : ℚ]`, and over the finite places of `L` of the max norm of `A_{v(w)} x` for the
ideal-normalised absolute value, with exponent `1 / [L : ℚ]`. The component `A_{v(w)}` acts on
`L_w` through the extension map `𝔸_K → 𝔸_L`. For `A = 1` this is `TauCeti.height2` over `L`
(`TauCeti.adelicHeight_one`). -/
noncomputable def adelicHeight (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (x : ι → L) : ℝ :=
  (∏ w : InfinitePlace L,
      (∑ i, ‖∑ j, (adeleExtension (𝓞 K) K (𝓞 L) L (A i j)).1 w *
        algebraMap L w.Completion (x j)‖ ^ 2) ^ ((w.mult : ℝ) / (2 * finrank ℚ L))) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 L),
      (⨆ i, ‖∑ j, (adeleExtension (𝓞 K) K (𝓞 L) L (A i j)).2 v *
        algebraMap L (v.adicCompletion L) (x j)‖) ^ ((1 : ℝ) / finrank ℚ L)

/-! ### Local components -/

variable (K) in
/-- The component at an infinite place `w` of `L` of the extension of an adele of `K`. -/
private noncomputable def infComp (w : InfinitePlace L) : AdeleRing (𝓞 K) K →+* w.Completion where
  toFun a := (adeleExtension (𝓞 K) K (𝓞 L) L a).1 w
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl

variable (K) in
/-- The component at a finite place `v` of `L` of the extension of an adele of `K`. -/
private noncomputable def finComp (v : HeightOneSpectrum (𝓞 L)) :
    AdeleRing (𝓞 K) K →+* v.adicCompletion L where
  toFun a := (adeleExtension (𝓞 K) K (𝓞 L) L a).2 v
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl

/-- The adelic height through the local matrices `A_{v(w)}`. -/
private theorem adelicHeight_eq_mulVec (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (x : ι → L) :
    adelicHeight A x =
      (∏ w : InfinitePlace L,
          (∑ i, ‖(A.map (infComp K w) *ᵥ fun j ↦ algebraMap L w.Completion (x j)) i‖ ^ 2) ^
            ((w.mult : ℝ) / (2 * finrank ℚ L))) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 L),
          (⨆ i, ‖(A.map (finComp K v) *ᵥ fun j ↦ algebraMap L (v.adicCompletion L) (x j)) i‖) ^
            ((1 : ℝ) / finrank ℚ L) :=
  (rfl)

/-- The local components of a principal adele are the images of the element. -/
private theorem infComp_algebraMap (w : InfinitePlace L) (c : K) :
    infComp K w (algebraMap K (AdeleRing (𝓞 K) K) c) =
      algebraMap L w.Completion (algebraMap K L c) := by
  change (adeleExtension (𝓞 K) K (𝓞 L) L (algebraMap K (AdeleRing (𝓞 K) K) c)).1 w = _
  rw [adeleExtension_algebraMap, AdeleRing.algebraMap_fst_def,
    InfiniteAdeleRing.algebraMap_apply, InfinitePlace.Completion.algebraMap_apply_eq_coe]

/-- The local components of a principal adele are the images of the element. -/
private theorem finComp_algebraMap (v : HeightOneSpectrum (𝓞 L)) (c : K) :
    finComp K v (algebraMap K (AdeleRing (𝓞 K) K) c) =
      algebraMap L (v.adicCompletion L) (algebraMap K L c) := by
  change (adeleExtension (𝓞 K) K (𝓞 L) L (algebraMap K (AdeleRing (𝓞 K) K) c)).2 v = _
  rw [adeleExtension_algebraMap]
  rfl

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
    simp only [FinitePlace.equivHeightOneSpectrum_symm_apply]
    rfl

/-- **Standard data.** For `A = 1` the adelic height is the absolute Euclidean height
`TauCeti.absoluteHeight2`. -/
theorem adelicHeight_one_eq_absoluteHeight2 [DecidableEq ι] (x : ι → L) :
    adelicHeight (1 : Matrix ι ι (AdeleRing (𝓞 K) K)) x = absoluteHeight2 x := by
  rw [adelicHeight_one, absoluteHeight2_eq]

omit [NumberField L] [Fintype ι'] in
/-- Moving a matrix with entries in `K` from the adelic side to the vector: the local matrices of
`A * g` act on `x` as those of `A` act on `g x`. -/
private theorem map_mul_map_algebraMap_mulVec {F : Type*} [CommRing F] [Algebra L F]
    {ι'' : Type*} [Fintype ι''] (φ : AdeleRing (𝓞 K) K →+* F)
    (hφ : ∀ c : K, φ (algebraMap K _ c) = algebraMap L F (algebraMap K L c))
    (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (g : Matrix ι ι'' K) (x : ι'' → L) :
    ((A * g.map (algebraMap K (AdeleRing (𝓞 K) K))).map φ *ᵥ fun j ↦ algebraMap L F (x j)) =
      A.map φ *ᵥ fun j ↦ algebraMap L F ((g.map (algebraMap K L) *ᵥ x) j) := by
  have hg : (g.map (algebraMap K (AdeleRing (𝓞 K) K))).map φ =
      (g.map (algebraMap K L)).map (algebraMap L F) := by
    ext i j
    simp [hφ]
  rw [Matrix.map_mul, hg, ← Matrix.mulVec_mulVec]
  congr 1
  funext j
  exact (RingHom.map_mulVec (algebraMap L F) _ x j).symm

/-- **Change of basis.** For a matrix `g` with entries in `K`, the adelic height of `x` for
`A * g` is the adelic height of `g x` for `A`; for `g ∈ GL_n(K)` this is
`H_{A g}(g⁻¹ x) = H_A(x)`. -/
theorem adelicHeight_mul_map_algebraMap {ι'' : Type*} [Fintype ι'']
    (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (g : Matrix ι ι'' K) (x : ι'' → L) :
    adelicHeight (A * g.map (algebraMap K (AdeleRing (𝓞 K) K))) x =
      adelicHeight A (g.map (algebraMap K L) *ᵥ x) := by
  simp only [adelicHeight_eq_mulVec,
    map_mul_map_algebraMap_mulVec (infComp K _) (infComp_algebraMap _),
    map_mul_map_algebraMap_mulVec (finComp K _) (finComp_algebraMap _)]

/-! ### Invariance under scaling -/

/-- A matrix with entries in the closed unit ball of an ultrametric normed ring does not increase
the max norm of a vector (`Matrix.norm_mulVec_le_of_norm_le`, for the supremum of the norms). -/
private theorem iSup_norm_mulVec_le {F m : Type*} [NormedRing F] [IsUltrametricDist F] [Finite m]
    (M : Matrix m ι F) (hM : ∀ i j, ‖M i j‖ ≤ 1) (u : ι → F) :
    ⨆ i, ‖(M *ᵥ u) i‖ ≤ ⨆ j, ‖u j‖ := by
  let _ := Fintype.ofFinite m
  have h0 : 0 ≤ ⨆ j, ‖u j‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hu : ‖u‖ ≤ ⨆ j, ‖u j‖ :=
    (pi_norm_le_iff_of_nonneg h0).2 fun j ↦
      le_ciSup (f := fun j ↦ ‖u j‖) (Finite.bddAbove_range _) j
  refine Real.iSup_le (fun i ↦ (norm_le_pi_norm (M *ᵥ u) i).trans ?_) h0
  exact (Matrix.norm_mulVec_le_of_norm_le zero_le_one hM u).trans ((one_mul _).trans_le hu)

/-- The components of an adele of `K` are integral at all but finitely many finite places of `L`.
-/
private theorem eventually_norm_finComp_le_one (a : AdeleRing (𝓞 K) K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite, ‖finComp K v a‖ ≤ 1 :=
  (adeleExtension (𝓞 K) K (𝓞 L) L a).2.property.mono fun _ hv ↦
    Valued.toNormedField.norm_le_one_iff.mpr hv

/-- If `A` has a left inverse over `𝔸_K` and `x ≠ 0`, then at all but finitely many finite places
of `L` the max norm of `A_{v(w)} x` is `1`. -/
private theorem hasFiniteMulSupport_iSup_norm_mulVec [DecidableEq ι]
    {A : Matrix ι' ι (AdeleRing (𝓞 K) K)} {C : Matrix ι ι' (AdeleRing (𝓞 K) K)}
    (hCA : C * A = 1) {x : ι → L} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 L) ↦
      ⨆ i, ‖(A.map (finComp K v) *ᵥ fun j ↦ algebraMap L (v.adicCompletion L) (x j)) i‖ := by
  have hA : ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ i j, ‖finComp K v (A i j)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
      eventually_norm_finComp_le_one (A i j)
  have hC : ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ i j, ‖finComp K v (C i j)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
      eventually_norm_finComp_le_one (C i j)
  have hx1 : ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ⨆ j, ‖algebraMap L (v.adicCompletion L) (x j)‖ = 1 := by
    refine hasFiniteMulSupport_iff_eventually_eq_one.1 ?_
    convert (FinitePlace.hasFiniteMulSupport_iSup hx).comp_of_injective
      FinitePlace.equivHeightOneSpectrum.symm.injective
    simp only [Function.comp_apply, FinitePlace.equivHeightOneSpectrum_symm_apply]
    rfl
  refine hasFiniteMulSupport_iff_eventually_eq_one.2 ((hA.and hC).and hx1 |>.mono ?_)
  rintro v ⟨⟨hAv, hCv⟩, hxv⟩
  set u : ι → v.adicCompletion L := fun j ↦ algebraMap L (v.adicCompletion L) (x j)
  have hCA' : C.map (finComp K v) * A.map (finComp K v) = 1 := by
    rw [← Matrix.map_mul, hCA, Matrix.map_one _ (map_zero _) (map_one _)]
  have hle := iSup_norm_mulVec_le (A.map (finComp K v)) hAv u
  have hge := iSup_norm_mulVec_le (C.map (finComp K v)) hCv (A.map (finComp K v) *ᵥ u)
  rw [Matrix.mulVec_mulVec, hCA', Matrix.one_mulVec] at hge
  exact le_antisymm (hle.trans hxv.le) (hxv.symm.le.trans hge)

/-- The product formula for `L`, with the normalization of the adelic height. -/
private theorem prod_rpow_mul_finprod_rpow_eq_one {a : L} (ha : a ≠ 0) :
    (∏ w : InfinitePlace L, w a ^ ((w.mult : ℝ) / finrank ℚ L)) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 L),
        ‖algebraMap L (v.adicCompletion L) a‖ ^ ((1 : ℝ) / finrank ℚ L) = 1 := by
  have h := GlobalNumberFields.finprod_normAbs_eq_one ha
  rw [finprod_sum_type _ ((GlobalNumberFields.hasFiniteMulSupport_normAbs ha).comp_of_injective
    Sum.inl_injective) (Set.toFinite _),
    finprod_eq_prod_of_fintype
      (fun w : InfinitePlace L ↦ GlobalNumberFields.normAbs (.inr w) a)] at h
  simp only [GlobalNumberFields.normAbs_inl, GlobalNumberFields.normAbs_inr] at h
  rw [mul_comm]
  refine Eq.trans ?_ h
  congr 1
  refine finprod_congr fun v ↦ ?_
  rw [← FinitePlace.norm_embedding]
  rfl

omit [NumberField L] [Fintype ι'] in
/-- Scaling the vector scales the image under every matrix. -/
private theorem mulVec_algebraMap_smul {F : Type*} [CommRing F] [Algebra L F]
    (M : Matrix ι' ι F) (a : L) (x : ι → L) :
    (M *ᵥ fun j ↦ algebraMap L F ((a • x) j)) =
      algebraMap L F a • (M *ᵥ fun j ↦ algebraMap L F (x j)) := by
  rw [← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

/-- **Scaling.** If `A` has a left inverse over `𝔸_K`, the adelic height is invariant under
multiplication of the vector by a nonzero scalar. -/
theorem adelicHeight_smul_of_mul_eq_one [DecidableEq ι] {A : Matrix ι' ι (AdeleRing (𝓞 K) K)}
    {C : Matrix ι ι' (AdeleRing (𝓞 K) K)} (hCA : C * A = 1) (x : ι → L) {a : L} (ha : a ≠ 0) :
    adelicHeight A (a • x) = adelicHeight A x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero]
  have hinf (w : InfinitePlace L) :
      (∑ i, ‖(A.map (infComp K w) *ᵥ fun j ↦ algebraMap L w.Completion ((a • x) j)) i‖ ^ 2) ^
          ((w.mult : ℝ) / (2 * finrank ℚ L)) =
        w a ^ ((w.mult : ℝ) / finrank ℚ L) *
          (∑ i, ‖(A.map (infComp K w) *ᵥ fun j ↦ algebraMap L w.Completion (x j)) i‖ ^ 2) ^
            ((w.mult : ℝ) / (2 * finrank ℚ L)) := by
    simp_rw [mulVec_algebraMap_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
      InfinitePlace.Completion.norm_algebraMap, mul_pow, ← Finset.mul_sum]
    rw [Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w a)]
    congr 2
    field_simp
    norm_num
  have hfin (v : HeightOneSpectrum (𝓞 L)) :
      (⨆ i, ‖(A.map (finComp K v) *ᵥ
          fun j ↦ algebraMap L (v.adicCompletion L) ((a • x) j)) i‖) ^ ((1 : ℝ) / finrank ℚ L) =
        ‖algebraMap L (v.adicCompletion L) a‖ ^ ((1 : ℝ) / finrank ℚ L) *
          (⨆ i, ‖(A.map (finComp K v) *ᵥ
            fun j ↦ algebraMap L (v.adicCompletion L) (x j)) i‖) ^ ((1 : ℝ) / finrank ℚ L) := by
    simp_rw [mulVec_algebraMap_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    rw [← Real.mul_iSup_of_nonneg (norm_nonneg _),
      Real.mul_rpow (norm_nonneg _) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
  have hfin_supp : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 L) ↦
      (⨆ i, ‖(A.map (finComp K v) *ᵥ
        fun j ↦ algebraMap L (v.adicCompletion L) (x j)) i‖) ^ ((1 : ℝ) / finrank ℚ L) :=
    (hasFiniteMulSupport_iSup_norm_mulVec hCA hx).comp
      (g := fun t : ℝ ↦ t ^ ((1 : ℝ) / finrank ℚ L)) (by simp)
  have ha_supp : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 L) ↦
      ‖algebraMap L (v.adicCompletion L) a‖ ^ ((1 : ℝ) / finrank ℚ L) := by
    refine ((GlobalNumberFields.hasFiniteMulSupport_normAbs ha).comp_of_injective
      Sum.inl_injective).subset fun v hv ↦ ?_
    simp only [Function.mem_mulSupport, Function.comp_apply,
      GlobalNumberFields.normAbs_inl] at hv ⊢
    rwa [← FinitePlace.norm_embedding]
  rw [adelicHeight_eq_mulVec, adelicHeight_eq_mulVec]
  simp_rw [hinf, hfin]
  rw [Finset.prod_mul_distrib, finprod_mul_distrib ha_supp hfin_supp, mul_mul_mul_comm,
    prod_rpow_mul_finprod_rpow_eq_one ha, one_mul]

/-- **Scaling.** For `A ∈ GL_n(𝔸_K)` the adelic height is invariant under multiplication of the
vector by a nonzero scalar. -/
theorem adelicHeight_smul [DecidableEq ι] (A : GL ι (AdeleRing (𝓞 K) K)) (x : ι → L) {a : L}
    (ha : a ≠ 0) : adelicHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K)) (a • x) =
      adelicHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K)) x :=
  adelicHeight_smul_of_mul_eq_one (C := (A⁻¹ : GL ι _)) (by simp) x ha

end TauCeti
