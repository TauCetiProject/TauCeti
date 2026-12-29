/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex.RowAugmentation.ModuleCat
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Classes of a total complex which come from a map of bicomplexes

Let `φ : L ⟶ K` be a map of first-quadrant bicomplexes of modules with homological differentials,
and let `E` be an augmentation of the row `0` of `K`, exact in every column: `K_(p,1) ⟶ K_(p,0) ⟶
E_p ⟶ 0` is exact. This file gives a condition under which every class in the kernel of
`H_(n+1)(Tot K) ⟶ H_(n+1)(E)` comes from `H_(n+1)(Tot L)`.

Such a class has a representative without a component in the row `0`, hence without a component in
the column `n + 1`. If the homology of the columns is exact at the column `p`, a representative
without components beyond the column `p` can be changed by a boundary so as to have none beyond
`p - 1`. Once only the columns `0` and `1` are left, `φ` has to induce suitable maps on the homology
of these two columns. In terms of the spectral sequence of the filtration by columns, the kernel is
the part of `H_(n+1)(Tot K)` which comes from the rows `q > 0`, and the conditions are on its first
page. The terms of `L` in the columns beyond `1` do not matter.

## Main results

* `HomologicalComplex₂.mem_range_homologyMap_total_map_of_homologyMap_totalRowAugmentation_eq_zero`:
  the statement above.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced Mathematics
  38, CUP, 1994, Section 5.6, for the spectral sequence of the filtration by columns.
-/

public section

open CategoryTheory ComplexShape

universe v u

namespace HomologicalComplex₂

variable {R : Type u} [Ring R] (K : HomologicalComplex₂ (ModuleCat.{v} R) (down ℕ) (down ℕ))

/-- The component of bidegree `(p, q)` of an element of the total complex. -/
private noncomputable def component {n : ℕ} (p q : ℕ) (h : p + q = n) :
    (K.total (down ℕ)).X n →ₗ[R] (K.X p).X q :=
  (K.πTotalProduct (down ℕ) p q n h).hom ∘ₗ (K.totalToTotalProduct.f n).hom

variable {K}

private lemma component_ιTotal_self {n p q : ℕ} (h : p + q = n) (x : (K.X p).X q) :
    K.component p q h ((K.ιTotal (down ℕ) p q n h).hom x) = x :=
  K.ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply ..

private lemma component_ιTotal_of_ne {n p q p' q' : ℕ} (h : p + q = n) (h' : p' + q' = n)
    (hp : p ≠ p') (x : (K.X p).X q) :
    K.component p' q' h' ((K.ιTotal (down ℕ) p q n h).hom x) = 0 := by
  have := K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_apply n p q p' q' h h'
    (fun he ↦ hp (congrArg Prod.fst he)) x
  exact this.trans (by simp)

private lemma component_d {n p q : ℕ} (h : p + q = n) (x : (K.total (down ℕ)).X (n + 1)) :
    K.component p q h (((K.total (down ℕ)).d (n + 1) n).hom x) =
      ((K.d (p + 1) p).f q).hom (K.component (p + 1) q (by omega) x) +
        (-1 : ℤ) ^ p • ((K.X p).d (q + 1) q).hom (K.component p (q + 1) (by omega) x) :=
  K.total_d_totalToTotalProduct_f_πTotalProduct_down_apply n p q h x

private lemma component_ext {n : ℕ} {x y : (K.total (down ℕ)).X n}
    (h : ∀ p q (hpq : p + q = n), K.component p q hpq x = K.component p q hpq y) : x = y := by
  rw [← K.sum_ιTotal_πTotalProduct_totalToTotalProduct_apply n x,
    ← K.sum_ιTotal_πTotalProduct_totalToTotalProduct_apply n y]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (h _ _ (Finset.mem_antidiagonal.1 i.property))

private lemma component_map {L : HomologicalComplex₂ (ModuleCat.{v} R) (down ℕ) (down ℕ)}
    (φ : L ⟶ K) {n p q : ℕ} (h : p + q = n) (x : (L.total (down ℕ)).X n) :
    K.component p q h (((total.map φ (down ℕ)).f n).hom x) =
      ((φ.f p).f q).hom (L.component p q h x) := by
  have h' := congrArg (·.f n ≫ K.πTotalProduct (down ℕ) p q n h)
    (totalToTotalProduct_naturality (c := down ℕ) φ)
  simp only [HomologicalComplex.comp_f, Category.assoc, totalProduct.map_f_πTotalProduct] at h'
  exact ConcreteCategory.congr_hom h' x

/-- One step down the columns: a chain without components in the columns beyond `j + 1`, whose
component in the column `j + 1` is `d_h u ± d_v v` with `d_v u = 0`, differs by a boundary from a
chain without components in the columns beyond `j`. -/
private lemma exists_component_sub_d_eq_zero {n j q : ℕ} (hq : j + 1 + q = n)
    {z : (K.total (down ℕ)).X n}
    (hz : ∀ p q (h : p + q = n), j + 1 < p → K.component p q h z = 0)
    (u : (K.X (j + 2)).X q) (hu : ∀ q', ((K.X (j + 2)).d q q').hom u = 0)
    (v : (K.X (j + 1)).X (q + 1))
    (huv : K.component (j + 1) q hq z =
      ((K.d (j + 2) (j + 1)).f q).hom u + (-1 : ℤ) ^ (j + 1) • ((K.X (j + 1)).d (q + 1) q).hom v) :
    ∃ w : (K.total (down ℕ)).X (n + 1), ∀ p q (h : p + q = n), j < p →
      K.component p q h (z - ((K.total (down ℕ)).d (n + 1) n).hom w) = 0 := by
  refine ⟨(K.ιTotal (down ℕ) (j + 2) q (n + 1) (by simp; omega)).hom u +
    (K.ιTotal (down ℕ) (j + 1) (q + 1) (n + 1) (by simp; omega)).hom v, fun p q' h hp ↦ ?_⟩
  rw [map_sub, component_d, sub_eq_zero]
  obtain rfl | hp : p = j + 1 ∨ j + 1 < p := by omega
  · obtain rfl : q' = q := by omega
    simp only [map_add]
    rw [huv, component_ιTotal_self, component_ιTotal_self, component_ιTotal_of_ne _ _ (by omega),
      component_ιTotal_of_ne _ _ (by omega)]
    simp
  · simp only [map_add]
    rw [hz p q' h hp, component_ιTotal_of_ne (p := j + 2) (p' := p + 1) _ _ (by omega),
      component_ιTotal_of_ne (p := j + 1) (p' := p + 1) _ _ (by omega),
      component_ιTotal_of_ne (p := j + 1) (p' := p) _ _ (by omega)]
    obtain rfl | hp' := eq_or_ne p (j + 2)
    · obtain rfl : q = q' + 1 := by omega
      rw [component_ιTotal_self, hu]
      simp
    · rw [component_ιTotal_of_ne _ _ (by omega)]
      simp

/-- The class of a cycle vanishes if and only if the cycle is a boundary. -/
private lemma class_eq_zero_iff {A : ChainComplex (ModuleCat.{v} R) ℕ} {n m : ℕ}
    (hm : (down ℕ).next n = m) (z : LinearMap.ker (A.d n m).hom) :
    A.moduleCatKerHomologyClass hm z = 0 ↔ ∃ y, (A.d (n + 1) n).hom y = z := by
  rw [HomologicalComplex.moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
  exact A.moduleCatHomologyClass_eq_zero_iff hm _ _ (ChainComplex.prev ℕ n) z

/-- Changing a cycle by a boundary does not change its class. -/
private lemma class_sub_d {A : ChainComplex (ModuleCat.{v} R) ℕ} {n m : ℕ}
    (hm : (down ℕ).next n = m) (z : LinearMap.ker (A.d n m).hom) (w : A.X (n + 1)) :
    ∃ h, A.moduleCatKerHomologyClass hm ⟨z - (A.d (n + 1) n).hom w, h⟩ =
      A.moduleCatKerHomologyClass hm z := by
  have h : z - (A.d (n + 1) n).hom w ∈ LinearMap.ker (A.d n m).hom :=
    sub_mem z.property (A.range_d_le_ker_d n _ m ⟨w, rfl⟩)
  refine ⟨h, sub_eq_zero.1 ?_⟩
  rw [← map_sub, class_eq_zero_iff]
  exact ⟨-w, by simp⟩

/-- The component in the last column of a cycle is a vertical cycle, when the other components in
that column and beyond vanish. -/
private lemma d_component_eq_zero {n p q : ℕ} (hq : p + q = n + 1)
    {z : (K.total (down ℕ)).X (n + 1)} (hd : ((K.total (down ℕ)).d (n + 1) n).hom z = 0)
    (hz : ∀ p' q' (h : p' + q' = n + 1), p < p' → K.component p' q' h z = 0) (q' : ℕ) :
    ((K.X p).d q q').hom (K.component p q hq z) = 0 := by
  by_cases h : q' + 1 = q
  · subst h
    have := component_d (show p + q' = n by omega) z
    rw [hd, map_zero, hz (p + 1) q' _ (by omega), map_zero, zero_add] at this
    have := congrArg ((-1 : ℤ) ^ p • ·) this
    simpa only [smul_zero, TauCeti.neg_one_pow_smul_neg_one_pow_smul] using this.symm
  · rw [(K.X p).shape _ _ h]
    simp

/-- The horizontal differential of the component in the last column of a cycle. -/
private lemma d_f_component_eq {n j q : ℕ} (hq : j + 1 + q = n + 1)
    {z : (K.total (down ℕ)).X (n + 1)} (hd : ((K.total (down ℕ)).d (n + 1) n).hom z = 0) :
    ((K.d (j + 1) j).f q).hom (K.component (j + 1) q hq z) =
      -((-1 : ℤ) ^ j • ((K.X j).d (q + 1) q).hom (K.component j (q + 1) (by omega) z)) := by
  have := component_d (show j + q = n by omega) z
  rw [hd, map_zero] at this
  exact eq_neg_of_add_eq_zero_left this.symm

/-- A class of the total complex which has a representative without components in the columns
beyond `j`. -/
private def IsRepresentedIn (n : ℕ) (y : (K.total (down ℕ)).homology (n + 1)) (j : ℕ) : Prop :=
  ∃ z : LinearMap.ker ((K.total (down ℕ)).d (n + 1) n).hom,
    HomologicalComplex.moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ n) z = y ∧
      ∀ p q (h : p + q = n + 1), j < p → K.component p q h z = 0

/-- A class whose image in the homology of the augmentation vanishes has a representative without a
component in the row `0`. -/
private lemma isRepresentedIn_of_homologyMap_eq_zero {E : ChainComplex (ModuleCat.{v} R) ℕ}
    (ε : K.flip.X 0 ⟶ E) (hε : K.flip.d 1 0 ≫ ε = 0)
    (hex : ∀ p, Function.Exact ((K.X p).d 1 0).hom (ε.f p).hom)
    (hsurj : ∀ p, Function.Surjective (ε.f p).hom) (n : ℕ)
    (y : (K.total (down ℕ)).homology (n + 1))
    (hy : HomologicalComplex.homologyMap (K.totalRowAugmentation ε hε) (n + 1) y = 0) :
    IsRepresentedIn n y n := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCatKerHomologyClass_surjective _
    (ChainComplex.next_nat_succ n) y
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass, class_eq_zero_iff] at hy
  obtain ⟨e, he⟩ := hy
  obtain ⟨u, rfl⟩ := hsurj _ e
  obtain ⟨v, hv⟩ := (hex (n + 1) (K.component (n + 1) 0 rfl z -
      ((K.d (n + 2) (n + 1)).f 0).hom u)).1 (by
    rw [map_sub, sub_eq_zero]
    exact (K.totalRowAugmentation_f_apply ε hε (n + 1) z).symm.trans
      (he.symm.trans (ConcreteCategory.congr_hom (ε.comm (n + 2) (n + 1)) u)))
  obtain ⟨w, hw⟩ := exists_component_sub_d_eq_zero (j := n) rfl (z := z)
    (fun p q h hp ↦ absurd h (by omega)) u (fun q' ↦ by rw [(K.X _).shape _ _ (by simp)]; simp)
    ((-1 : ℤ) ^ (n + 1) • v) (by
      rw [map_zsmul, TauCeti.neg_one_pow_smul_neg_one_pow_smul, hv, add_sub_cancel])
  obtain ⟨h, hc⟩ := class_sub_d (ChainComplex.next_nat_succ n) z w
  exact ⟨⟨_, h⟩, hc, hw⟩

/-- If the homology of the columns is exact at the column `j + 1`, a class represented in the
columns up to `j + 1` is represented in the columns up to `j`. -/
private lemma IsRepresentedIn.of_succ {n j q : ℕ} (hq : j + 1 + q = n + 1)
    (hex : Function.Exact (HomologicalComplex.homologyMap (K.d (j + 2) (j + 1)) q).hom
      (HomologicalComplex.homologyMap (K.d (j + 1) j) q).hom)
    {y : (K.total (down ℕ)).homology (n + 1)} (hy : IsRepresentedIn n y (j + 1)) :
    IsRepresentedIn n y j := by
  obtain ⟨z, rfl, hz⟩ := hy
  have hd := LinearMap.mem_ker.1 z.property
  let c : LinearMap.ker ((K.X (j + 1)).d q ((down ℕ).next q)).hom :=
    ⟨K.component (j + 1) q hq z, d_component_eq_zero hq hd hz _⟩
  obtain ⟨a, ha⟩ := (hex (HomologicalComplex.moduleCatKerHomologyClass _ rfl c)).1 <| by
    refine (HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ _ _).trans
      ((class_eq_zero_iff _ _).2 ⟨-((-1 : ℤ) ^ j •
        K.component j (q + 1) (show j + (q + 1) = n + 1 by omega) z), ?_⟩)
    rw [map_neg, map_zsmul]
    exact (d_f_component_eq hq hd).symm
  obtain ⟨u, rfl⟩ := HomologicalComplex.moduleCatKerHomologyClass_surjective _ rfl a
  have ha' := (HomologicalComplex.homologyMap_moduleCatKerHomologyClass rfl _ u).symm.trans ha
  rw [← sub_eq_zero, ← map_sub, class_eq_zero_iff] at ha'
  obtain ⟨v, hv⟩ := ha'
  obtain ⟨w, hw⟩ := exists_component_sub_d_eq_zero hq hz u
    ((K.X (j + 2)).d_apply_eq_zero_of_d_next_apply_eq_zero rfl u.property)
    (-((-1 : ℤ) ^ (j + 1) • v)) (by
      rw [map_neg, map_zsmul, smul_neg, TauCeti.neg_one_pow_smul_neg_one_pow_smul, hv,
        ← sub_eq_add_neg]
      exact (sub_sub_cancel _ _).symm)
  obtain ⟨h, hc⟩ := class_sub_d (ChainComplex.next_nat_succ n) z w
  exact ⟨⟨_, h⟩, hc, hw⟩

variable {L : HomologicalComplex₂ (ModuleCat.{v} R) (down ℕ) (down ℕ)} (φ : L ⟶ K)

/-- A cycle in the columns `0` and `1` is homologous to the image of a cycle of `L`, when `φ` is
onto on the homology of the column `1` in degree `n`, injective on the homology of the column `0` in
degree `n` and onto on it in degree `n + 1`. -/
private lemma exists_components_of_isRepresentedIn_one {n : ℕ} {z : (K.total (down ℕ)).X (n + 1)}
    (h₁ : Function.Surjective (HomologicalComplex.homologyMap (φ.f 1) n).hom)
    (h₀ : Function.Injective (HomologicalComplex.homologyMap (φ.f 0) n).hom)
    (h₀' : Function.Surjective (HomologicalComplex.homologyMap (φ.f 0) (n + 1)).hom)
    (hd : ((K.total (down ℕ)).d (n + 1) n).hom z = 0)
    (hz : ∀ p q (h : p + q = n + 1), 1 < p → K.component p q h z = 0) :
    ∃ (a : (L.X 1).X n) (b : (L.X 0).X (n + 1)) (v : (K.X 1).X (n + 1)) (w : (K.X 0).X (n + 2)),
      (∀ q, ((L.X 1).d n q).hom a = 0) ∧
      ((L.d 1 0).f n).hom a + ((L.X 0).d (n + 1) n).hom b = 0 ∧
      K.component 1 n (add_comm 1 n) z =
        ((φ.f 1).f n).hom a + ((K.X 1).d (n + 1) n).hom v ∧
      K.component 0 (n + 1) (zero_add _) z = ((φ.f 0).f (n + 1)).hom b -
        ((K.d 1 0).f (n + 1)).hom v + ((K.X 0).d (n + 2) (n + 1)).hom w := by
  obtain ⟨c, hc⟩ := h₁ (HomologicalComplex.moduleCatKerHomologyClass _ rfl
    ⟨K.component 1 n (add_comm 1 n) z, d_component_eq_zero _ hd hz _⟩)
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCatKerHomologyClass_surjective _ rfl c
  replace hc := hc.symm.trans (HomologicalComplex.homologyMap_moduleCatKerHomologyClass rfl _ a)
  rw [← sub_eq_zero, ← map_sub, class_eq_zero_iff] at hc
  obtain ⟨v, hv⟩ := hc
  replace hv : K.component 1 n (add_comm 1 n) z =
      ((φ.f 1).f n).hom a + ((K.X 1).d (n + 1) n).hom v := by
    rw [hv]
    exact (add_sub_cancel _ _).symm
  have ha := (L.X 1).d_apply_eq_zero_of_d_next_apply_eq_zero rfl (LinearMap.mem_ker.1 a.property)
  have hφ (x : (L.X 1).X n) : ((K.d 1 0).f n).hom (((φ.f 1).f n).hom x) =
      ((φ.f 0).f n).hom (((L.d 1 0).f n).hom x) :=
    ConcreteCategory.congr_hom (congrArg (·.f n) (φ.comm 1 0)) x
  have hK (x : (K.X 1).X (n + 1)) : ((K.d 1 0).f n).hom (((K.X 1).d (n + 1) n).hom x) =
      ((K.X 0).d (n + 1) n).hom (((K.d 1 0).f (n + 1)).hom x) :=
    (ConcreteCategory.congr_hom ((K.d 1 0).comm (n + 1) n) x).symm
  have hL (x : (L.X 0).X (n + 1)) : ((K.X 0).d (n + 1) n).hom (((φ.f 0).f (n + 1)).hom x) =
      ((φ.f 0).f n).hom (((L.X 0).d (n + 1) n).hom x) :=
    ConcreteCategory.congr_hom ((φ.f 0).comm (n + 1) n) x
  -- the horizontal differential of `φ a` is a boundary in the column `0`, so that of `a` is one
  have hz₀ := d_f_component_eq (j := 0) (add_comm 1 n) hd
  rw [pow_zero, one_smul, hv, map_add, hφ, hK, ← eq_sub_iff_add_eq, ← neg_add', ← map_add] at hz₀
  obtain ⟨e, he⟩ : ∃ e, ((L.X 0).d (n + 1) n).hom e = ((L.d 1 0).f n).hom a := by
    refine (class_eq_zero_iff rfl ⟨((L.d 1 0).f n).hom a,
      (L.d 1 0).d_apply_eq_zero_of_d_apply_eq_zero _ _ _ a.property⟩).1 (h₀ ?_)
    rw [map_zero]
    refine (HomologicalComplex.homologyMap_moduleCatKerHomologyClass rfl _ _).trans
      ((class_eq_zero_iff _ _).2 ⟨_, (map_neg _ _).trans hz₀.symm⟩)
  -- the remaining cycle in the column `0` comes from `L` up to a boundary
  obtain ⟨c, hc⟩ := h₀' (HomologicalComplex.moduleCatKerHomologyClass _
    (ChainComplex.next_nat_succ n) ⟨K.component 0 (n + 1) (zero_add _) z +
      ((K.d 1 0).f (n + 1)).hom v + ((φ.f 0).f (n + 1)).hom e, by
        rw [LinearMap.mem_ker, map_add, hL, he, hz₀, add_neg_cancel]⟩)
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCatKerHomologyClass_surjective _
    (ChainComplex.next_nat_succ n) c
  replace hc := hc.symm.trans (HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ _ b)
  rw [← sub_eq_zero, ← map_sub, class_eq_zero_iff] at hc
  obtain ⟨w, hw⟩ := hc
  replace hw : ((K.X 0).d (n + 2) (n + 1)).hom w = K.component 0 (n + 1) (zero_add _) z +
    ((K.d 1 0).f (n + 1)).hom v + ((φ.f 0).f (n + 1)).hom e - ((φ.f 0).f (n + 1)).hom b := hw
  refine ⟨a, b - e, v, w, ha, ?_, hv, ?_⟩
  · rw [map_sub, he, LinearMap.mem_ker.1 b.property, zero_sub, add_neg_cancel]
  · rw [hw, map_sub]
    abel

/-- The element of the total complex with components `a` in the column `1` and `b` in the column
`0`. -/
private noncomputable def twoColumns {n : ℕ} (a : (K.X 1).X n) (b : (K.X 0).X (n + 1)) :
    (K.total (down ℕ)).X (n + 1) :=
  (K.ιTotal (down ℕ) 1 n (n + 1) (add_comm 1 n)).hom a +
    (K.ιTotal (down ℕ) 0 (n + 1) (n + 1) (zero_add _)).hom b

private lemma component_one_twoColumns {n : ℕ} (a : (K.X 1).X n) (b : (K.X 0).X (n + 1)) :
    K.component 1 n (add_comm 1 n) (twoColumns a b) = a := by
  rw [twoColumns, map_add, component_ιTotal_self, component_ιTotal_of_ne _ _ (by simp), add_zero]

private lemma component_zero_twoColumns {n : ℕ} (a : (K.X 1).X n) (b : (K.X 0).X (n + 1)) :
    K.component 0 (n + 1) (zero_add _) (twoColumns a b) = b := by
  rw [twoColumns, map_add, component_ιTotal_self, component_ιTotal_of_ne _ _ (by simp), zero_add]

private lemma component_twoColumns_of_lt {n p q : ℕ} (a : (K.X 1).X n) (b : (K.X 0).X (n + 1))
    (h : p + q = n + 1) (hp : 1 < p) : K.component p q h (twoColumns a b) = 0 := by
  rw [twoColumns, map_add, component_ιTotal_of_ne _ _ hp.ne, component_ιTotal_of_ne _ _ (by omega),
    add_zero]

/-- The element with components `a` and `b` is a cycle if `a` is a vertical cycle and
`d_h a + d_v b = 0`. -/
private lemma d_twoColumns {n : ℕ} {a : (K.X 1).X n} {b : (K.X 0).X (n + 1)}
    (ha : ∀ q, ((K.X 1).d n q).hom a = 0)
    (hab : ((K.d 1 0).f n).hom a + ((K.X 0).d (n + 1) n).hom b = 0) :
    ((K.total (down ℕ)).d (n + 1) n).hom (twoColumns a b) = 0 := by
  refine component_ext fun p q h ↦ ?_
  rw [component_d, map_zero]
  obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 1 < p := by omega
  · obtain rfl : q = n := by omega
    rw [component_one_twoColumns, component_zero_twoColumns, pow_zero, one_smul, hab]
  · obtain rfl : n = q + 1 := by omega
    rw [component_twoColumns_of_lt _ _ _ (by omega), component_one_twoColumns, ha, smul_zero,
      map_zero, add_zero]
  · rw [component_twoColumns_of_lt _ _ _ (by omega), component_twoColumns_of_lt _ _ _ hp, map_zero,
      map_zero, smul_zero, add_zero]

/-- A class represented in the columns `0` and `1` comes from `L`, when `φ` is onto on the homology
of the column `1` in degree `n`, injective on the homology of the column `0` in degree `n` and onto
on it in degree `n + 1`. -/
private lemma IsRepresentedIn.mem_range {n : ℕ} {y : (K.total (down ℕ)).homology (n + 1)}
    (hy : IsRepresentedIn n y 1)
    (h₁ : Function.Surjective (HomologicalComplex.homologyMap (φ.f 1) n).hom)
    (h₀ : Function.Injective (HomologicalComplex.homologyMap (φ.f 0) n).hom)
    (h₀' : Function.Surjective (HomologicalComplex.homologyMap (φ.f 0) (n + 1)).hom) :
    y ∈ LinearMap.range (HomologicalComplex.homologyMap (total.map φ (down ℕ)) (n + 1)).hom := by
  obtain ⟨z, rfl, hz⟩ := hy
  obtain ⟨a, b, v, w, ha, hab, hc₁, hc₀⟩ := exists_components_of_isRepresentedIn_one φ h₁ h₀ h₀'
    (LinearMap.mem_ker.1 z.property) hz
  have hzx : ((K.total (down ℕ)).d (n + 2) (n + 1)).hom (twoColumns v (-w)) =
      ((total.map φ (down ℕ)).f (n + 1)).hom (twoColumns a b) - z := by
    refine component_ext fun p q h ↦ ?_
    rw [map_sub, component_map, component_d]
    obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 1 < p := by omega
    · obtain rfl : q = n + 1 := by omega
      rw [component_one_twoColumns, component_zero_twoColumns, component_zero_twoColumns, hc₀,
        pow_zero, one_smul, map_neg]
      abel
    · obtain rfl : q = n := by omega
      rw [component_twoColumns_of_lt _ _ _ (by omega), component_one_twoColumns,
        component_one_twoColumns, hc₁, pow_one, neg_one_smul, map_zero]
      abel
    · rw [component_twoColumns_of_lt _ _ _ (by omega), component_twoColumns_of_lt _ _ _ hp,
        component_twoColumns_of_lt _ _ _ hp, hz _ _ _ hp]
      simp
  refine ⟨HomologicalComplex.moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ n)
    ⟨twoColumns a b, d_twoColumns ha hab⟩, ?_⟩
  refine (HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ _ _).trans ?_
  rw [← sub_eq_zero, ← map_sub, class_eq_zero_iff]
  exact ⟨_, hzx⟩

/-- **Classes of a total complex which come from a map of bicomplexes.** Let `φ : L ⟶ K` be a map
of first-quadrant bicomplexes of modules, and `ε` an augmentation of the row `0` of `K` by `E` such
that `K_(p,1) ⟶ K_(p,0) ⟶ E_p ⟶ 0` is exact for every `p`. A class `y` of `H_(n+1)(Tot K)` whose
image in `H_(n+1)(E)` vanishes comes from `H_(n+1)(Tot L)`, provided that, for the homology
`H_q(K_p)` of the columns,

* `H_q(K_(p+1)) ⟶ H_q(K_p) ⟶ H_q(K_(p-1))` is exact for `p + q = n + 1` with `p ≥ 2` and `q ≥ 1`;
* `H_n(L_1) ⟶ H_n(K_1)` and `H_(n+1)(L_0) ⟶ H_(n+1)(K_0)` are onto, and `H_n(L_0) ⟶ H_n(K_0)` is
  injective. -/
theorem mem_range_homologyMap_total_map_of_homologyMap_totalRowAugmentation_eq_zero
    {E : ChainComplex (ModuleCat.{v} R) ℕ} (ε : K.flip.X 0 ⟶ E) (hε : K.flip.d 1 0 ≫ ε = 0)
    (hexact : ∀ p, Function.Exact ((K.X p).d 1 0).hom (ε.f p).hom)
    (hsurj : ∀ p, Function.Surjective (ε.f p).hom) {n : ℕ}
    (hrow : ∀ p q, p + q + 2 = n →
      Function.Exact (HomologicalComplex.homologyMap (K.d (p + 3) (p + 2)) (q + 1)).hom
        (HomologicalComplex.homologyMap (K.d (p + 2) (p + 1)) (q + 1)).hom)
    (h₁ : Function.Surjective (HomologicalComplex.homologyMap (φ.f 1) n).hom)
    (h₀ : Function.Injective (HomologicalComplex.homologyMap (φ.f 0) n).hom)
    (h₀' : Function.Surjective (HomologicalComplex.homologyMap (φ.f 0) (n + 1)).hom)
    {y : (K.total (down ℕ)).homology (n + 1)}
    (hy : HomologicalComplex.homologyMap (K.totalRowAugmentation ε hε) (n + 1) y = 0) :
    y ∈ LinearMap.range (HomologicalComplex.homologyMap (total.map φ (down ℕ)) (n + 1)).hom := by
  have hn := isRepresentedIn_of_homologyMap_eq_zero ε hε hexact hsurj n y hy
  refine IsRepresentedIn.mem_range φ ?_ h₁ h₀ h₀'
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain ⟨z, h, hz⟩ := hn
    exact ⟨z, h, fun p q hpq hp ↦ hz p q hpq (by omega)⟩
  refine Nat.decreasingInduction' (motive := IsRepresentedIn n y) (fun j hj hj' ih ↦ ?_) hpos hn
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hj'
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hj
  exact ih.of_succ (q := q + 1) (by omega) (hrow p q (by omega))

end HomologicalComplex₂
