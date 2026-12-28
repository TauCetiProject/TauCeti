/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.TotalComplex.RowAugmentation
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Homology.TotalComplex.ModuleCat
import TauCeti.Algebra.Homology.TotalComplex.Product

/-!
# The image of a row augmentation on homology, through zigzags

Let `K` be a first-quadrant bicomplex of modules with homological differentials, `d_h` lowering the
first degree and `d_v` the second, and let `ε` be an augmentation of its row `0` by a chain complex
`E`. This file describes the image of the map `H_n(Tot K) ⟶ H_n(E)` induced by `ε`, for `n ≥ 1`,
through elements: a class lies in it if and only if it is the class of `ε(c_(n,0))` for a *zigzag*,
a family of elements `c_(p,q)` of bidegrees `(p, q)` with `p + q = n` such that
`d_h c_(p+1,q) = d_v c_(p,q+1)` for `p + q + 1 = n`
(`HomologicalComplex₂.mem_range_homologyMap_totalRowAugmentation_iff`).

The equations carry no signs. The family `c` is a cycle of the total complex, whose vertical
differential is `(-1)ᵖ d_v` in the column `p`, only after a change of the signs of its components,
which is part of the proof.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Sections 1.2 and 5.6.
-/

public section

open CategoryTheory ComplexShape

universe v u

namespace HomologicalComplex₂

variable {R : Type u} [Ring R] (K : HomologicalComplex₂ (ModuleCat.{v} R) (down ℕ) (down ℕ))

/-- An element of the total complex of a first-quadrant bicomplex is the sum of its components. -/
private theorem sum_ιTotal_πTotalProductOrZero_apply (n : ℕ) (x : (K.total (down ℕ)).X n) :
    ∑ i : Finset.antidiagonal n,
      (K.ιTotal (down ℕ) i.val.1 i.val.2 n (Finset.mem_antidiagonal.1 i.property)).hom
        ((K.πTotalProductOrZero (down ℕ) i.val.1 i.val.2 n).hom
          ((K.totalToTotalProduct.f n).hom x)) = x := by
  induction x using K.total_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | ι s t h x =>
    rw [Finset.sum_eq_single ⟨(s, t), Finset.mem_antidiagonal.2 h⟩]
    · rw [πTotalProductOrZero_eq _ _ _ _ _ h, ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply]
    · rintro ⟨⟨s', t'⟩, h'⟩ - hne
      rw [πTotalProductOrZero_eq _ _ _ _ _ (Finset.mem_antidiagonal.1 h'),
        K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_apply _ _ _ _ _ _ _
        fun he ↦ hne (Subtype.ext he.symm)]
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
    · simp

/-- The components of a sum of elements of the summands. -/
private theorem πTotalProductOrZero_sum_ιTotal_apply (n : ℕ) (t : ∀ p q, (K.X p).X q) (p q : ℕ)
    (h : p + q = n) :
    (K.πTotalProductOrZero (down ℕ) p q n).hom ((K.totalToTotalProduct.f n).hom
      (∑ i : Finset.antidiagonal n, (K.ιTotal (down ℕ) i.val.1 i.val.2 n
        (Finset.mem_antidiagonal.1 i.property)).hom (t i.val.1 i.val.2))) = t p q := by
  rw [πTotalProductOrZero_eq _ _ _ _ _ h, map_sum, map_sum,
    Finset.sum_eq_single ⟨(p, q), Finset.mem_antidiagonal.2 h⟩]
  · exact ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply ..
  · rintro ⟨⟨p', q'⟩, h'⟩ - hne
    rw [K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_apply _ _ _ _ _
      (Finset.mem_antidiagonal.1 h') _ fun he ↦ hne (Subtype.ext he)]
    rfl
  · simp

/-- The components of the differential of an element of the total complex of a first-quadrant
bicomplex. -/
private theorem πTotalProductOrZero_total_d_apply (n p q : ℕ) (h : p + q = n)
    (x : (K.total (down ℕ)).X (n + 1)) :
    (K.πTotalProductOrZero (down ℕ) p q n).hom ((K.totalToTotalProduct.f n).hom
        (((K.total (down ℕ)).d (n + 1) n).hom x)) =
      ((K.d (p + 1) p).f q).hom ((K.πTotalProductOrZero (down ℕ) (p + 1) q (n + 1)).hom
          ((K.totalToTotalProduct.f (n + 1)).hom x)) +
        (-1 : ℤ) ^ p • ((K.X p).d (q + 1) q).hom
          ((K.πTotalProductOrZero (down ℕ) p (q + 1) (n + 1)).hom
            ((K.totalToTotalProduct.f (n + 1)).hom x)) := by
  have h₀ := K.totalProduct_d_πTotalProduct (down ℕ) (n + 1) n p q h
  rw [← πTotalProductOrZero_eq, (down ℕ).prev_eq' (show (down ℕ).Rel (p + 1) p from rfl),
    (down ℕ).prev_eq' (show (down ℕ).Rel (q + 1) q from rfl)] at h₀
  have h₁ := congrArg (fun f ↦ (K.totalToTotalProduct.f (n + 1) ≫ f).hom x) h₀
  rw [K.totalToTotalProduct.comm_assoc] at h₁
  simpa [Units.smul_def] using h₁

/-- There are signs `s p` with `s n = 1` which rescale the components of bidegree `(p, q)` so that
the signed cycle condition of the total complex becomes an unsigned equation. -/
private lemma exists_sign (n : ℕ) :
    ∃ s : ℕ → ℤ, s n = 1 ∧ ∀ p, s p = (-1) ^ (p + 1) * s (p + 1) := by
  let r (p : ℕ) : ℤ := ∏ i ∈ Finset.range p, (-1) ^ (i + 1)
  have hr (p : ℕ) : r p * r p = 1 := by
    simp [r, ← Finset.prod_mul_distrib, ← mul_pow]
  refine ⟨fun p ↦ r n * r p, hr n, fun p ↦ ?_⟩
  have h : r (p + 1) = r p * (-1) ^ (p + 1) := Finset.prod_range_succ _ _
  have h' : ((-1 : ℤ) ^ (p + 1)) * (-1) ^ (p + 1) = 1 := by rw [← mul_pow]; simp
  simp only [h]
  linear_combination -(r n * r p) * h'

variable {E : ChainComplex (ModuleCat.{v} R) ℕ} (ε : K.flip.X 0 ⟶ E) (hε : K.flip.d 1 0 ≫ ε = 0)

/-- The augmentation along the row `0` depends only on the component in that row. -/
private lemma totalRowAugmentation_f_apply (n : ℕ) (x : (K.total (down ℕ)).X n) :
    ((K.totalRowAugmentation ε hε).f n).hom x =
      (ε.f n).hom ((K.πTotalProductOrZero (down ℕ) n 0 n).hom
        ((K.totalToTotalProduct.f n).hom x)) := by
  rw [πTotalProductOrZero_eq _ _ _ _ _ (add_zero n)]
  induction x using K.total_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι p q h x =>
    rcases q with _ | q
    · obtain rfl : p = n := h
      rw [ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply]
      exact congrArg (fun f ↦ f.hom x) (K.ιTotal_totalRowAugmentation_f_zero ε hε p)
    · rw [K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_apply _ _ _ _ _ _ _ (by simp)]
      refine (congrArg (fun f ↦ f.hom x)
        (K.ιTotal_totalRowAugmentation_f_succ ε hε p q n h)).trans ?_
      simp

/-- **The image of a row augmentation on homology.** Let `ε` be an augmentation by `E` of the row
`0` of a first-quadrant bicomplex `K` of modules. A class of `H_(n+1)(E)` comes from the homology
of the total complex of `K` if and only if it is the class of `ε (c (n + 1) 0)` for a family of
elements `c p q` of bidegree `(p, q)` such that the horizontal differential of `c (p + 1) q` is the
vertical differential of `c p (q + 1)` whenever `p + q = n`. The values of `c` in the other total
degrees play no role. -/
theorem mem_range_homologyMap_totalRowAugmentation_iff (n : ℕ) (x : E.homology (n + 1)) :
    x ∈ LinearMap.range (HomologicalComplex.homologyMap (K.totalRowAugmentation ε hε) (n + 1)).hom ↔
      ∃ (c : ∀ p q, (K.X p).X q) (z : LinearMap.ker (E.d (n + 1) n).hom),
        (∀ p q, p + q = n →
          ((K.d (p + 1) p).f q).hom (c (p + 1) q) = ((K.X p).d (q + 1) q).hom (c p (q + 1))) ∧
        (ε.f (n + 1)).hom (c (n + 1) 0) = z ∧
        E.moduleCatKerHomologyClass (by simp) z = x := by
  obtain ⟨s, hs, hs'⟩ := exists_sign (n + 1)
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ := HomologicalComplex.moduleCatKerHomologyClass_surjective
      (K.total (down ℕ)) (show (down ℕ).next (n + 1) = n by simp) y
    refine ⟨fun p q ↦ s p • (K.πTotalProductOrZero (down ℕ) p q (n + 1)).hom
      ((K.totalToTotalProduct.f (n + 1)).hom y), _, fun p q h ↦ ?_, ?_,
      (HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ _ _).symm⟩
    · have h₁ := K.πTotalProductOrZero_total_d_apply n p q h y
      rw [LinearMap.mem_ker.1 hy, map_zero, map_zero] at h₁
      rw [map_zsmul, map_zsmul, hs' p, mul_comm, mul_smul, pow_succ, mul_neg_one, neg_smul,
        smul_neg, ← smul_neg, eq_neg_of_add_eq_zero_left h₁.symm]
    · simp only [hs, one_smul]
      exact (K.totalRowAugmentation_f_apply ε hε (n + 1) y).symm
  · rintro ⟨c, z, hc, hz, rfl⟩
    have hy : (∑ i : Finset.antidiagonal (n + 1), (K.ιTotal (down ℕ) i.val.1 i.val.2 (n + 1)
        (Finset.mem_antidiagonal.1 i.property)).hom (s i.val.1 • c i.val.1 i.val.2)) ∈
        LinearMap.ker ((K.total (down ℕ)).d (n + 1) n).hom := by
      rw [LinearMap.mem_ker, ← K.sum_ιTotal_πTotalProductOrZero_apply n
        (((K.total (down ℕ)).d (n + 1) n).hom _)]
      refine Finset.sum_eq_zero fun ⟨⟨p, q⟩, h⟩ _ ↦ ?_
      have h : p + q = n := Finset.mem_antidiagonal.1 h
      refine (congrArg _ ?_).trans (map_zero _)
      rw [K.πTotalProductOrZero_total_d_apply n p q h,
        K.πTotalProductOrZero_sum_ιTotal_apply _ (fun p q ↦ s p • c p q) _ _ (by omega),
        K.πTotalProductOrZero_sum_ιTotal_apply _ (fun p q ↦ s p • c p q) _ _ (by omega),
        map_zsmul, map_zsmul, hc p q h, hs' p, ← mul_smul, ← add_smul]
      convert zero_smul ℤ _ using 2
      rw [← mul_assoc, pow_succ, ← mul_assoc, ← mul_pow]
      simp
    refine ⟨HomologicalComplex.moduleCatKerHomologyClass _ (by simp) ⟨_, hy⟩, ?_⟩
    refine (HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ _ _).trans ?_
    congr 1
    refine Subtype.ext ?_
    refine (K.totalRowAugmentation_f_apply ε hε (n + 1) _).trans ?_
    rw [K.πTotalProductOrZero_sum_ιTotal_apply _ (fun p q ↦ s p • c p q) _ _ (by omega), hs,
      one_smul, hz]

end HomologicalComplex₂
