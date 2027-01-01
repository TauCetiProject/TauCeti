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

If the homology of the columns is exact at the column `1` as well, only the column `0` is left, and
it suffices that `φ` is onto on the homology of that column.

## Main results

* `HomologicalComplex₂.mem_range_homologyMap_total_map_of_homologyMap_totalRowAugmentation_eq_zero`:
  the statement above.
* `mem_range_homologyMap_total_map_of_surjective_column_zero`, in the namespace
  `HomologicalComplex₂`: the variant in which only the column `0` is left.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced Mathematics
  38, CUP, 1994, Section 5.6, for the spectral sequence of the filtration by columns.
-/

public section

open CategoryTheory ComplexShape

universe v u

namespace HomologicalComplex₂

variable {R : Type u} [Ring R] {K : HomologicalComplex₂ (ModuleCat.{v} R) (down ℕ) (down ℕ)}

/-- One step down the columns: a chain without components in the columns beyond `j + 1`, whose
component in the column `j + 1` is `d_h u ± d_v v` with `d_v u = 0`, differs by a boundary from a
chain without components in the columns beyond `j`. -/
private lemma exists_component_sub_d_eq_zero {n j q : ℕ} (hq : j + 1 + q = n)
    {z : (K.total (down ℕ)).X n}
    (hz : ∀ p q (h : p + q = n), j + 1 < p → (K.πTotalProduct (down ℕ) p q _ h).hom
        ((K.totalToTotalProduct.f _).hom z) = 0)
    (u : (K.X (j + 2)).X q) (hu : ∀ q', ((K.X (j + 2)).d q q').hom u = 0)
    (v : (K.X (j + 1)).X (q + 1))
    (huv : (K.πTotalProduct (down ℕ) (j + 1) q _ hq).hom
        ((K.totalToTotalProduct.f _).hom z) =
      ((K.d (j + 2) (j + 1)).f q).hom u + (-1 : ℤ) ^ (j + 1) • ((K.X (j + 1)).d (q + 1) q).hom v) :
    ∃ w : (K.total (down ℕ)).X (n + 1), ∀ p q (h : p + q = n), j < p →
      (K.πTotalProduct (down ℕ) p q _ h).hom
        ((K.totalToTotalProduct.f _).hom (z - ((K.total (down ℕ)).d (n + 1) n).hom w)) = 0 := by
  refine ⟨(K.ιTotal (down ℕ) (j + 2) q (n + 1) (by simp; omega)).hom u +
    (K.ιTotal (down ℕ) (j + 1) (q + 1) (n + 1) (by simp; omega)).hom v, fun p q' h hp ↦ ?_⟩
  rw [map_sub, map_sub, total_d_totalToTotalProduct_f_πTotalProduct_down_apply, sub_eq_zero]
  obtain rfl | hp : p = j + 1 ∨ j + 1 < p := by omega
  · obtain rfl : q' = q := by omega
    simp only [map_add]
    rw [huv, ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply,
      ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply,
      K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne _ _ (by grind),
      K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne _ _ (by grind)]
    simp
  · simp only [map_add]
    rw [hz p q' h hp,
      K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne (p := j + 2) (p' := p + 1) _ _
        (by grind),
      K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne (p := j + 1) (p' := p + 1) _ _
        (by grind),
      K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne (p := j + 1) (p' := p) _ _
        (by grind)]
    obtain rfl | hp' := eq_or_ne p (j + 2)
    · obtain rfl : q = q' + 1 := by omega
      rw [ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply, hu]
      simp
    · rw [K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne _ _ (by grind)]
      simp

/-- A class of the total complex which has a representative without components in the columns
beyond `j`. -/
private def IsRepresentedIn (n : ℕ) (y : (K.total (down ℕ)).homology (n + 1)) (j : ℕ) : Prop :=
  ∃ z : LinearMap.ker ((K.total (down ℕ)).d (n + 1) n).hom,
    HomologicalComplex.moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ n) z = y ∧
      ∀ p q (h : p + q = n + 1), j < p → (K.πTotalProduct (down ℕ) p q _ h).hom
        ((K.totalToTotalProduct.f _).hom z) = 0

/-- The class of a cycle `z` is represented in the columns up to `j` if `z` differs by a boundary
from a chain without components beyond the column `j`. -/
private lemma isRepresentedIn_of_component_sub_d_eq_zero {n j : ℕ}
    (z : LinearMap.ker ((K.total (down ℕ)).d (n + 1) n).hom) (w : (K.total (down ℕ)).X (n + 2))
    (hw : ∀ p q (h : p + q = n + 1), j < p →
      (K.πTotalProduct (down ℕ) p q _ h).hom
        ((K.totalToTotalProduct.f _).hom (z - ((K.total (down ℕ)).d (n + 2) (n + 1)).hom w)) = 0) :
    IsRepresentedIn n (HomologicalComplex.moduleCatKerHomologyClass _
      (ChainComplex.next_nat_succ n) z) j :=
  ⟨⟨_, sub_mem z.property ((K.total (down ℕ)).range_d_le_ker_d (n + 1) (n + 2) n ⟨w, rfl⟩)⟩,
    HomologicalComplex.moduleCatKerHomologyClass_sub_d _ _ (ChainComplex.prev ℕ (n + 1)) _ _ _ _,
    hw⟩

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
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    E.moduleCatKerHomologyClass_eq_zero_iff _ (ChainComplex.prev ℕ (n + 1))] at hy
  obtain ⟨e, he⟩ := hy
  obtain ⟨u, rfl⟩ := hsurj _ e
  obtain ⟨v, hv⟩ := (hex (n + 1) ((K.πTotalProduct (down ℕ) (n + 1) 0 (n + 1) rfl).hom
        ((K.totalToTotalProduct.f _).hom z) -
      ((K.d (n + 2) (n + 1)).f 0).hom u)).1 (by
    rw [map_sub, sub_eq_zero]
    exact (K.totalRowAugmentation_f_apply ε hε (n + 1) z).symm.trans
      (he.symm.trans (ConcreteCategory.congr_hom (ε.comm (n + 2) (n + 1)) u)))
  obtain ⟨w, hw⟩ := exists_component_sub_d_eq_zero (j := n) rfl (z := z)
    (fun p q h hp ↦ absurd h (by omega)) u (fun q' ↦ by rw [(K.X _).shape _ _ (by simp)]; simp)
    ((-1 : ℤ) ^ (n + 1) • v) (by
      rw [map_zsmul, TauCeti.neg_one_pow_smul_neg_one_pow_smul, hv, add_sub_cancel])
  exact isRepresentedIn_of_component_sub_d_eq_zero z w hw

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
    ⟨(K.πTotalProduct (down ℕ) (j + 1) q _ hq).hom
        ((K.totalToTotalProduct.f _).hom z),
      K.d_πTotalProduct_totalToTotalProduct_eq_zero_of_d_eq_zero hq hd
        (fun q' h ↦ hz _ q' h (by omega)) _⟩
  obtain ⟨a, ha⟩ := (hex (HomologicalComplex.moduleCatKerHomologyClass _ rfl c)).1 <| by
    refine (HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ _ _).trans
      (((K.X j).moduleCatKerHomologyClass_eq_zero_iff _ (ChainComplex.prev ℕ q) _).2
        ⟨-((-1 : ℤ) ^ j • (K.πTotalProduct (down ℕ) j (q + 1) (n + 1) (by simp; omega)).hom
          ((K.totalToTotalProduct.f _).hom z)), ?_⟩)
    rw [map_neg, map_zsmul]
    exact (K.d_f_πTotalProduct_totalToTotalProduct_of_d_eq_zero hq hd).symm
  obtain ⟨u, rfl⟩ := HomologicalComplex.moduleCatKerHomologyClass_surjective _ rfl a
  have ha' := (HomologicalComplex.homologyMap_moduleCatKerHomologyClass rfl _ u).symm.trans ha
  obtain ⟨v, hv⟩ :=
    ((K.X (j + 1)).moduleCatKerHomologyClass_eq_iff _ (ChainComplex.prev ℕ q) _ _).1 ha'
  obtain ⟨w, hw⟩ := exists_component_sub_d_eq_zero hq hz u
    ((K.X (j + 2)).d_apply_eq_zero_of_d_next_apply_eq_zero rfl u.property)
    (-((-1 : ℤ) ^ (j + 1) • v)) (by
      rw [map_neg, map_zsmul, smul_neg, TauCeti.neg_one_pow_smul_neg_one_pow_smul, hv,
        ← sub_eq_add_neg, sub_sub_cancel])
  exact isRepresentedIn_of_component_sub_d_eq_zero z w hw

/-- If the homology of the columns is exact at the columns beyond `m`, in the rows beyond `0`, a
class represented in the columns up to `n` is represented in the columns up to `m`. -/
private lemma IsRepresentedIn.of_exact {n m : ℕ} (hm : m ≤ n)
    (hrow : ∀ p q, m ≤ p → p + q + 1 = n →
      Function.Exact (HomologicalComplex.homologyMap (K.d (p + 2) (p + 1)) (q + 1)).hom
        (HomologicalComplex.homologyMap (K.d (p + 1) p) (q + 1)).hom)
    {y : (K.total (down ℕ)).homology (n + 1)} (hy : IsRepresentedIn n y n) :
    IsRepresentedIn n y m := by
  refine Nat.decreasingInduction' (motive := IsRepresentedIn n y) (fun j hj hj' ih ↦ ?_) hm hy
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hj
  exact ih.of_succ (q := q + 1) (by omega) (hrow j q hj' rfl)

variable {L : HomologicalComplex₂ (ModuleCat.{v} R) (down ℕ) (down ℕ)} (φ : L ⟶ K)

/-- A cycle in the columns `0` and `1` is homologous to the image of a cycle of `L`, when `φ` is
onto on the homology of the column `1` in degree `n`, injective on the homology of the column `0` in
degree `n` and onto on it in degree `n + 1`. -/
private lemma exists_components_of_isRepresentedIn_one {n : ℕ} {z : (K.total (down ℕ)).X (n + 1)}
    (h₁ : Function.Surjective (HomologicalComplex.homologyMap (φ.f 1) n).hom)
    (h₀ : Function.Injective (HomologicalComplex.homologyMap (φ.f 0) n).hom)
    (h₀' : Function.Surjective (HomologicalComplex.homologyMap (φ.f 0) (n + 1)).hom)
    (hd : ((K.total (down ℕ)).d (n + 1) n).hom z = 0)
    (hz : ∀ p q (h : p + q = n + 1), 1 < p → (K.πTotalProduct (down ℕ) p q _ h).hom
        ((K.totalToTotalProduct.f _).hom z) = 0) :
    ∃ (a : (L.X 1).X n) (b : (L.X 0).X (n + 1)) (v : (K.X 1).X (n + 1)) (w : (K.X 0).X (n + 2)),
      (∀ q, ((L.X 1).d n q).hom a = 0) ∧
      ((L.d 1 0).f n).hom a + ((L.X 0).d (n + 1) n).hom b = 0 ∧
      (K.πTotalProduct (down ℕ) 1 n _ (add_comm 1 n)).hom
        ((K.totalToTotalProduct.f _).hom z) =
        ((φ.f 1).f n).hom a + ((K.X 1).d (n + 1) n).hom v ∧
      (K.πTotalProduct (down ℕ) 0 (n + 1) _ (zero_add _)).hom
        ((K.totalToTotalProduct.f _).hom z) = ((φ.f 0).f (n + 1)).hom b -
        ((K.d 1 0).f (n + 1)).hom v + ((K.X 0).d (n + 2) (n + 1)).hom w := by
  obtain ⟨c, hc⟩ := h₁ (HomologicalComplex.moduleCatKerHomologyClass _ rfl
    ⟨(K.πTotalProduct (down ℕ) 1 n _ (add_comm 1 n)).hom
        ((K.totalToTotalProduct.f _).hom z),
      K.d_πTotalProduct_totalToTotalProduct_eq_zero_of_d_eq_zero
        _ hd (fun q h ↦ hz 2 q h (by omega)) _⟩)
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCatKerHomologyClass_surjective _ rfl c
  replace hc := hc.symm.trans (HomologicalComplex.homologyMap_moduleCatKerHomologyClass rfl _ a)
  obtain ⟨v, hv⟩ := ((K.X 1).moduleCatKerHomologyClass_eq_iff _ (ChainComplex.prev ℕ n) _ _).1 hc
  rw [eq_comm, sub_eq_iff_eq_add'] at hv
  dsimp only at hv
  have ha := (L.X 1).d_apply_eq_zero_of_d_next_apply_eq_zero rfl (LinearMap.mem_ker.1 a.property)
  have hφ (x : (L.X 1).X n) : ((K.d 1 0).f n).hom (((φ.f 1).f n).hom x) =
      ((φ.f 0).f n).hom (((L.d 1 0).f n).hom x) :=
    ConcreteCategory.congr_hom (congrArg (·.f n) (φ.comm 1 0)) x
  -- the horizontal differential of `φ a` is a boundary in the column `0`, so that of `a` is one
  have hz₀ : ((K.X 0).d (n + 1) n).hom ((K.πTotalProduct (down ℕ) 0 (n + 1) _ (zero_add _)).hom
        ((K.totalToTotalProduct.f _).hom z) +
      ((K.d 1 0).f (n + 1)).hom v) = -((φ.f 0).f n).hom (((L.d 1 0).f n).hom a) := by
    have h := K.d_f_πTotalProduct_totalToTotalProduct_of_d_eq_zero (p := 0) (add_comm 1 n) hd
    rw [hv, map_add, hφ, ← (K.d 1 0).comm_apply, pow_zero, one_smul, ← sub_eq_zero] at h
    rw [map_add, ← sub_eq_zero, ← h]
    abel
  obtain ⟨e, he⟩ : ∃ e, ((L.X 0).d (n + 1) n).hom e = ((L.d 1 0).f n).hom a := by
    refine ((L.X 0).moduleCatKerHomologyClass_eq_zero_iff rfl (ChainComplex.prev ℕ n)
      ⟨((L.d 1 0).f n).hom a, (L.d 1 0).d_apply_eq_zero_of_d_apply_eq_zero _ _ _ a.property⟩).1
        (h₀ ?_)
    rw [map_zero]
    refine (HomologicalComplex.homologyMap_moduleCatKerHomologyClass rfl _ _).trans
      (((K.X 0).moduleCatKerHomologyClass_eq_zero_iff _ (ChainComplex.prev ℕ n) _).2
        ⟨-((K.πTotalProduct (down ℕ) 0 (n + 1) _ (zero_add _)).hom
        ((K.totalToTotalProduct.f _).hom z) + ((K.d 1 0).f (n + 1)).hom v), ?_⟩)
    rw [map_neg]
    exact neg_eq_iff_eq_neg.2 hz₀
  -- the remaining cycle in the column `0` comes from `L` up to a boundary
  obtain ⟨c, hc⟩ := h₀' (HomologicalComplex.moduleCatKerHomologyClass _
    (ChainComplex.next_nat_succ n) ⟨(K.πTotalProduct (down ℕ) 0 (n + 1) _ (zero_add _)).hom
        ((K.totalToTotalProduct.f _).hom z) +
      ((K.d 1 0).f (n + 1)).hom v + ((φ.f 0).f (n + 1)).hom e, by
        rw [LinearMap.mem_ker, map_add, (φ.f 0).comm_apply, he, hz₀, neg_add_cancel]⟩)
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCatKerHomologyClass_surjective _
    (ChainComplex.next_nat_succ n) c
  replace hc := hc.symm.trans (HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ _ b)
  obtain ⟨w, hw⟩ := ((K.X 0).moduleCatKerHomologyClass_eq_iff (p := n + 2) _
    (ChainComplex.prev ℕ (n + 1)) _ _).1 hc
  dsimp only at hw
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
    (K.πTotalProduct (down ℕ) 1 n _ (add_comm 1 n)).hom
        ((K.totalToTotalProduct.f _).hom (twoColumns a b)) = a := by
  rw [twoColumns, map_add, map_add, ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply,
    K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne _ _ (by grind), add_zero]

private lemma component_zero_twoColumns {n : ℕ} (a : (K.X 1).X n) (b : (K.X 0).X (n + 1)) :
    (K.πTotalProduct (down ℕ) 0 (n + 1) _ (zero_add _)).hom
        ((K.totalToTotalProduct.f _).hom (twoColumns a b)) = b := by
  rw [twoColumns, map_add, map_add, ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply,
    K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne _ _ (by grind), zero_add]

private lemma component_twoColumns_of_lt {n p q : ℕ} (a : (K.X 1).X n) (b : (K.X 0).X (n + 1))
    (h : p + q = n + 1) (hp : 1 < p) : (K.πTotalProduct (down ℕ) p q _ h).hom
        ((K.totalToTotalProduct.f _).hom (twoColumns a b)) = 0 := by
  rw [twoColumns, map_add, map_add,
    K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne _ _ (by grind),
    K.πTotalProduct_totalToTotalProduct_ιTotal_apply_of_ne _ _ (by grind), add_zero]

/-- The component of `d (twoColumns a b)` in the column `0`. -/
private lemma component_zero_d_twoColumns {n : ℕ} (a : (K.X 1).X n) (b : (K.X 0).X (n + 1)) :
    (K.πTotalProduct (down ℕ) 0 n _ (zero_add n)).hom
        ((K.totalToTotalProduct.f _).hom
          (((K.total (down ℕ)).d (n + 1) n).hom (twoColumns a b))) =
      ((K.d 1 0).f n).hom a + ((K.X 0).d (n + 1) n).hom b := by
  rw [total_d_totalToTotalProduct_f_πTotalProduct_down_apply, component_one_twoColumns,
    component_zero_twoColumns, pow_zero, one_smul]

/-- The component of `d (twoColumns a b)` in the column `1`. -/
private lemma component_one_d_twoColumns {n : ℕ} (a : (K.X 1).X (n + 1)) (b : (K.X 0).X (n + 2)) :
    (K.πTotalProduct (down ℕ) 1 n _ (add_comm 1 n)).hom
        ((K.totalToTotalProduct.f _).hom
          (((K.total (down ℕ)).d (n + 2) (n + 1)).hom (twoColumns a b))) =
      -((K.X 1).d (n + 1) n).hom a := by
  rw [total_d_totalToTotalProduct_f_πTotalProduct_down_apply,
    component_twoColumns_of_lt _ _ _ (by omega), component_one_twoColumns, map_zero, zero_add,
    pow_one, neg_one_smul]

/-- The components of `d (twoColumns a b)` in the columns beyond `1` vanish. -/
private lemma component_d_twoColumns_of_lt {n p q : ℕ} (a : (K.X 1).X n) (b : (K.X 0).X (n + 1))
    (h : p + q = n) (hp : 1 < p) :
    (K.πTotalProduct (down ℕ) p q _ h).hom
        ((K.totalToTotalProduct.f _).hom
          (((K.total (down ℕ)).d (n + 1) n).hom (twoColumns a b))) = 0 := by
  rw [total_d_totalToTotalProduct_f_πTotalProduct_down_apply,
    component_twoColumns_of_lt _ _ _ (by omega), component_twoColumns_of_lt _ _ _ hp, map_zero,
    map_zero, smul_zero, add_zero]

/-- The element with components `a` and `b` is a cycle if `a` is a vertical cycle and
`d_h a + d_v b = 0`. -/
private lemma d_twoColumns {n : ℕ} {a : (K.X 1).X n} {b : (K.X 0).X (n + 1)}
    (ha : ∀ q, ((K.X 1).d n q).hom a = 0)
    (hab : ((K.d 1 0).f n).hom a + ((K.X 0).d (n + 1) n).hom b = 0) :
    ((K.total (down ℕ)).d (n + 1) n).hom (twoColumns a b) = 0 := by
  refine total_ext_components fun p q h ↦ ?_
  rw [map_zero, map_zero]
  obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 1 < p := by omega
  · obtain rfl : q = n := by omega
    rw [component_zero_d_twoColumns, hab]
  · obtain rfl : n = q + 1 := by omega
    rw [component_one_d_twoColumns, ha, neg_zero]
  · exact component_d_twoColumns_of_lt a b h hp

/-- The class of a cycle `z` in the columns `0` and `1` comes from `L`, if `z` is the image of the
cycle with components `a` and `b` of `L` up to the boundary of an element with components `v` and
`-w`. -/
private lemma moduleCatKerHomologyClass_mem_range_of_components {n : ℕ}
    (z : LinearMap.ker ((K.total (down ℕ)).d (n + 1) n).hom)
    (hz : ∀ p q (h : p + q = n + 1), 1 < p → (K.πTotalProduct (down ℕ) p q _ h).hom
        ((K.totalToTotalProduct.f _).hom z) = 0)
    {a : (L.X 1).X n} {b : (L.X 0).X (n + 1)} {v : (K.X 1).X (n + 1)} {w : (K.X 0).X (n + 2)}
    (ha : ∀ q, ((L.X 1).d n q).hom a = 0)
    (hab : ((L.d 1 0).f n).hom a + ((L.X 0).d (n + 1) n).hom b = 0)
    (hc₁ : (K.πTotalProduct (down ℕ) 1 n _ (add_comm 1 n)).hom
      ((K.totalToTotalProduct.f _).hom z) =
        ((φ.f 1).f n).hom a + ((K.X 1).d (n + 1) n).hom v)
    (hc₀ : (K.πTotalProduct (down ℕ) 0 (n + 1) _ (zero_add _)).hom
      ((K.totalToTotalProduct.f _).hom z) = ((φ.f 0).f (n + 1)).hom b -
        ((K.d 1 0).f (n + 1)).hom v + ((K.X 0).d (n + 2) (n + 1)).hom w) :
    HomologicalComplex.moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ n) z ∈
      LinearMap.range (HomologicalComplex.homologyMap (total.map φ (down ℕ)) (n + 1)).hom := by
  have hzx : ((K.total (down ℕ)).d (n + 2) (n + 1)).hom (twoColumns v (-w)) =
      ((total.map φ (down ℕ)).f (n + 1)).hom (twoColumns a b) - z := by
    refine total_ext_components fun p q h ↦ ?_
    rw [map_sub, map_sub, total_map_totalToTotalProduct_f_πTotalProduct_apply]
    obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 1 < p := by omega
    · obtain rfl : q = n + 1 := by omega
      rw [component_zero_d_twoColumns, component_zero_twoColumns, hc₀, map_neg]
      abel
    · obtain rfl : q = n := by omega
      rw [component_one_d_twoColumns, component_one_twoColumns, hc₁]
      abel
    · rw [component_d_twoColumns_of_lt _ _ _ hp, component_twoColumns_of_lt _ _ _ hp,
        hz _ _ _ hp, map_zero, sub_zero]
  refine ⟨HomologicalComplex.moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ n)
    ⟨twoColumns a b, d_twoColumns ha hab⟩, ?_⟩
  exact (HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ _ _).trans
    (((K.total (down ℕ)).moduleCatKerHomologyClass_eq_iff _ (ChainComplex.prev ℕ (n + 1)) _ _).2
      ⟨_, hzx⟩)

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
  exact moduleCatKerHomologyClass_mem_range_of_components φ z hz ha hab hc₁ hc₀

/-- A class represented in the column `0` comes from `L`, when `φ` is onto on the homology of that
column. -/
private lemma IsRepresentedIn.mem_range_of_surjective {n : ℕ}
    {y : (K.total (down ℕ)).homology (n + 1)} (hy : IsRepresentedIn n y 0)
    (h₀ : Function.Surjective (HomologicalComplex.homologyMap (φ.f 0) (n + 1)).hom) :
    y ∈ LinearMap.range (HomologicalComplex.homologyMap (total.map φ (down ℕ)) (n + 1)).hom := by
  obtain ⟨z, rfl, hz⟩ := hy
  obtain ⟨c, hc⟩ := h₀ (HomologicalComplex.moduleCatKerHomologyClass _
    (ChainComplex.next_nat_succ n) ⟨(K.πTotalProduct (down ℕ) 0 (n + 1) _ (zero_add _)).hom
        ((K.totalToTotalProduct.f _).hom z),
      K.d_πTotalProduct_totalToTotalProduct_eq_zero_of_d_eq_zero _
        (LinearMap.mem_ker.1 z.property) (fun q h ↦ hz 1 q h one_pos) _⟩)
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCatKerHomologyClass_surjective _
    (ChainComplex.next_nat_succ n) c
  replace hc := (HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ _ b).symm.trans hc
  obtain ⟨w, hw⟩ := ((K.X 0).moduleCatKerHomologyClass_eq_iff (p := n + 2) _
    (ChainComplex.prev ℕ (n + 1)) _ _).1 hc
  dsimp only at hw
  refine moduleCatKerHomologyClass_mem_range_of_components φ z
    (fun p q h hp ↦ hz p q h (by omega)) (a := 0) (b := b) (v := 0) (w := -w)
    (fun _ ↦ map_zero _) ?_ ?_ ?_
  · rw [map_zero, zero_add]
    exact b.property
  · rw [hz _ _ _ one_pos, map_zero, map_zero, add_zero]
  · rw [map_zero, sub_zero, map_neg, hw, neg_sub, add_sub_cancel]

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
  refine hn.of_exact hpos fun p q hp h ↦ ?_
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp
  exact hrow p q (by omega)

/-- **Classes of a total complex which come from the column `0`.** Let `φ : L ⟶ K` be a map of
first-quadrant bicomplexes of modules, and `ε` an augmentation of the row `0` of `K` by `E` such
that `K_(p,1) ⟶ K_(p,0) ⟶ E_p ⟶ 0` is exact for every `p`. A class `y` of `H_(n+1)(Tot K)` whose
image in `H_(n+1)(E)` vanishes comes from `H_(n+1)(Tot L)`, provided that, for the homology
`H_q(K_p)` of the columns,

* `H_q(K_(p+1)) ⟶ H_q(K_p) ⟶ H_q(K_(p-1))` is exact for `p + q = n + 1` with `p ≥ 1` and `q ≥ 1`;
* `H_(n+1)(L_0) ⟶ H_(n+1)(K_0)` is onto. -/
theorem mem_range_homologyMap_total_map_of_surjective_column_zero
    {E : ChainComplex (ModuleCat.{v} R) ℕ} (ε : K.flip.X 0 ⟶ E) (hε : K.flip.d 1 0 ≫ ε = 0)
    (hexact : ∀ p, Function.Exact ((K.X p).d 1 0).hom (ε.f p).hom)
    (hsurj : ∀ p, Function.Surjective (ε.f p).hom) {n : ℕ}
    (hrow : ∀ p q, p + q + 1 = n →
      Function.Exact (HomologicalComplex.homologyMap (K.d (p + 2) (p + 1)) (q + 1)).hom
        (HomologicalComplex.homologyMap (K.d (p + 1) p) (q + 1)).hom)
    (h₀ : Function.Surjective (HomologicalComplex.homologyMap (φ.f 0) (n + 1)).hom)
    {y : (K.total (down ℕ)).homology (n + 1)}
    (hy : HomologicalComplex.homologyMap (K.totalRowAugmentation ε hε) (n + 1) y = 0) :
    y ∈ LinearMap.range (HomologicalComplex.homologyMap (total.map φ (down ℕ)) (n + 1)).hom :=
  ((isRepresentedIn_of_homologyMap_eq_zero ε hε hexact hsurj n y hy).of_exact n.zero_le
    fun p q _ ↦ hrow p q).mem_range_of_surjective φ h₀

end HomologicalComplex₂
