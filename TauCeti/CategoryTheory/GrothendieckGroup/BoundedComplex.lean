/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contractible
public import TauCeti.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.Embedding.StupidTrunc
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
public import TauCeti.Algebra.BigOperators.AlternatingSum
public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Order.SuccPred.Int

/-!
# The Euler characteristic of a bounded complex in split `K₀`

For a cochain complex `K` over a category `C` with zero morphisms and binary biproducts, and a
biproduct-additive invariant `v`, the alternating sum

```text
∑ n ∈ s, (-1)ⁿ v(Kⁿ)
```

over a finite set `s` of degrees is the **Euler characteristic** of `K` relative to `v`. When `v`
is the class map of split `K₀`, this is `TauCeti.SplitK0.eulerChar K s`. As in the abelian case
(`TauCeti.AbelianK0.eulerChar`), the summation range is data: no `finsum` is used, and what
boundedness buys is that every range containing the support of `K` gives the same value.

When `C` is additive, the main theorem is **homotopy invariance**: the Euler characteristic of a
bounded complex depends only on its homotopy type. Its heart is the vanishing on contractible
complexes, which is the statement that the even and the odd parts of a contractible bounded
complex are isomorphic
(`Homotopy.biproductEvenIsoBiproductOdd`). Homotopy invariance follows from it through the
mapping cone: the cone of a homotopy equivalence is contractible, and its terms are the biproducts
`Kⁿ⁺¹ ⊞ Lⁿ`, so its Euler characteristic is `χ(L) - χ(K)`.

These are the ingredients of the standard comparison between split `K₀` of an additive category
and the triangulated `K₀` of its bounded homotopy category, which sends a bounded complex to the
alternating sum of the classes of its terms: homotopy invariance makes that assignment well
defined on the objects of the homotopy category, and the mapping-cone formula makes it additive
on distinguished triangles. The comparison itself is proved in
`TauCeti.CategoryTheory.GrothendieckGroup.BoundedHomotopy.Basic`.

## Main definitions

* `TauCeti.SplitK0.eulerChar`: the alternating class `∑ n ∈ s, (-1)ⁿ [Kⁿ]` in split `K₀` of the
  terms of a cochain complex over a finite set of degrees.

## Main results

* `TauCeti.SplitK0.AdditiveInvariant.sum_negOnePow_obj_X_eq_zero_of_homotopy_id_zero` and
  `TauCeti.SplitK0.eulerChar_eq_zero_of_homotopy_id_zero`: a contractible complex supported on
  `s` has vanishing Euler characteristic over `s`.
* `TauCeti.SplitK0.AdditiveInvariant.sum_negOnePow_obj_X_eq_of_homotopyEquiv` and
  `TauCeti.SplitK0.eulerChar_eq_of_homotopyEquiv`: **homotopy invariance** of the Euler
  characteristic of bounded complexes.
* `TauCeti.SplitK0.eulerChar_mappingCone` and `TauCeti.SplitK0.eulerChar_shift`: the Euler
  characteristic of a mapping cone is `χ(L) - χ(K)`, and shifting by `m` multiplies it by `(-1)ᵐ`.
* `TauCeti.SplitK0.eulerChar_eq_eulerChar`: independence of the summation range for a bounded
  complex.
* `TauCeti.SplitK0.eulerChar_Icc_add_one`: splitting off the top term, through the brutal
  truncation below it.
* `TauCeti.SplitK0.map_eulerChar`: compatibility with functors preserving binary biproducts.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Exercise 9.15, for the comparison of `K₀` of an additive category with `K₀` of its bounded
  homotopy category through the alternating sum of the terms.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject HomologicalComplex

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C]

namespace SplitK0.AdditiveInvariant

variable {G : Type*} [AddCommGroup G]

section Range

variable [HasZeroMorphisms C] [HasBinaryBiproducts C] (v : SplitK0.AdditiveInvariant C G)
  (K : CochainComplex C ℤ)

/-- Two finite sets of degrees both containing the support of a complex give the same alternating
sum of the values of an additive invariant on its terms. -/
theorem sum_negOnePow_obj_X_eq_of_isZero {s t : Finset ℤ} (hs : ∀ n, n ∉ s → IsZero (K.X n))
    (ht : ∀ n, n ∉ t → IsZero (K.X n)) :
    ∑ n ∈ s, ((n.negOnePow : ℤ)) • v.obj (K.X n) =
      ∑ n ∈ t, ((n.negOnePow : ℤ)) • v.obj (K.X n) := by
  simpa only [TauCeti.finiteEulerSum_def] using
    TauCeti.finiteEulerSum_eq_of_eq_zero (fun n ↦ v.obj (K.X n))
      (fun n _ hn ↦ v.obj_eq_zero_of_isZero (hs n hn))
      (fun n _ hn ↦ v.obj_eq_zero_of_isZero (ht n hn))

end Range

variable [Preadditive C] [HasBinaryBiproducts C] (v : SplitK0.AdditiveInvariant C G)

/-- The Euler characteristic of the shift `K⟦m⟧` over `s` is `(-1)ᵐ` times the Euler
characteristic of `K` over the translate `s + m`. -/
theorem sum_negOnePow_obj_X_shift (K : CochainComplex C ℤ) (m : ℤ) (s : Finset ℤ) :
    ∑ n ∈ s, ((n.negOnePow : ℤ)) • v.obj ((K⟦m⟧).X n) =
      (m.negOnePow : ℤ) •
        ∑ n ∈ s.map (Equiv.addRight m).toEmbedding, ((n.negOnePow : ℤ)) • v.obj (K.X n) := by
  calc
    _ = TauCeti.finiteEulerSum (fun n ↦ v.obj (K.X (n + m))) s := by
      rw [TauCeti.finiteEulerSum_def]
      apply Finset.sum_congr rfl
      intro n _
      rw [v.map_iso (eqToIso (CochainComplex.shiftFunctor_obj_X' K m n))]
    _ = _ := by
      simpa only [TauCeti.finiteEulerSum_def] using
        TauCeti.finiteEulerSum_reindex_add (fun n ↦ v.obj (K.X n)) m s

section MappingCone

variable {K L : CochainComplex C ℤ}

/-- The Euler characteristic of a mapping cone: over any finite set `s` of degrees, it is the Euler
characteristic of the target over `s` minus that of the source over the translate `s + 1`, the
terms of the cone being the biproducts `Kⁿ⁺¹ ⊞ Lⁿ`. -/
theorem sum_negOnePow_obj_X_mappingCone (f : K ⟶ L) (s : Finset ℤ) :
    ∑ n ∈ s, ((n.negOnePow : ℤ)) • v.obj ((CochainComplex.mappingCone f).X n) =
      ∑ n ∈ s, ((n.negOnePow : ℤ)) • v.obj (L.X n) -
        ∑ n ∈ s.map (Equiv.addRight (1 : ℤ)).toEmbedding, ((n.negOnePow : ℤ)) • v.obj (K.X n) := by
  rw [Finset.sum_map, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  -- `mappingCone f` is `homotopyCofiber f` by definition, as in Mathlib's
  -- `CochainComplex.mappingCone.isZero_X_iff`, so the biproduct decomposition of the terms of the
  -- homotopy cofiber applies to it.
  have e : (CochainComplex.mappingCone f).X n ≅ K.X (n + 1) ⊞ L.X n :=
    homotopyCofiber.XIsoBiprod f n (n + 1) rfl
  rw [v.map_iso e, v.map_biprod]
  simp [Int.negOnePow_succ, smul_add, add_comm]

/-- **A contractible complex has vanishing Euler characteristic.** If the identity of `K` is
null-homotopic and the terms of `K` vanish outside the finite set `s` of degrees, then the
alternating sum over `s` of the values of a biproduct-additive invariant on the terms of `K` is
zero. -/
theorem sum_negOnePow_obj_X_eq_zero_of_homotopy_id_zero (h : Homotopy (𝟙 K) 0) {s : Finset ℤ}
    (hs : ∀ n, n ∉ s → IsZero (K.X n)) :
    ∑ n ∈ s, ((n.negOnePow : ℤ)) • v.obj (K.X n) = 0 := by
  obtain ⟨n, hn⟩ := s.exists_notMem
  have := (hs n hn).hasZeroObject
  have := hasFiniteBiproducts_of_hasBinaryBiproducts (C := C)
  have key := v.map_iso (h.biproductEvenIsoBiproductOdd hs)
  rw [v.obj_biproduct, v.obj_biproduct, Finset.sum_coe_sort _ fun n => v.obj (K.X n),
    Finset.sum_coe_sort _ fun n => v.obj (K.X n)] at key
  have h₁ : ∑ n ∈ s.filter (fun n => n % 2 = 0), ((n.negOnePow : ℤ)) • v.obj (K.X n) =
      ∑ n ∈ s.filter (fun n => n % 2 = 0), v.obj (K.X n) :=
    Finset.sum_congr rfl fun n hn => by
      rw [Int.negOnePow_even n (Int.even_iff.2 (Finset.mem_filter.1 hn).2), Units.val_one,
        one_smul]
  have h₂ : ∑ n ∈ s.filter (fun n => ¬ n % 2 = 0), ((n.negOnePow : ℤ)) • v.obj (K.X n) =
      -∑ n ∈ s.filter (fun n => ¬ n % 2 = 0), v.obj (K.X n) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hodd : Odd n := Int.odd_iff.2 (by have := (Finset.mem_filter.1 hn).2; omega)
    rw [Int.negOnePow_odd n hodd, Units.val_neg, Units.val_one, neg_smul, one_smul]
  rw [← Finset.sum_filter_add_sum_filter_not s fun n => n % 2 = 0, h₁, h₂, key, add_neg_cancel]

/-- **Homotopy invariance of the Euler characteristic.** Homotopy equivalent complexes supported
on finite sets of degrees have the same Euler characteristic relative to every biproduct-additive
invariant. -/
theorem sum_negOnePow_obj_X_eq_of_homotopyEquiv (e : HomotopyEquiv K L) {s t : Finset ℤ}
    (hs : ∀ n, n ∉ s → IsZero (K.X n)) (ht : ∀ n, n ∉ t → IsZero (L.X n)) :
    ∑ n ∈ s, ((n.negOnePow : ℤ)) • v.obj (K.X n) =
      ∑ n ∈ t, ((n.negOnePow : ℤ)) • v.obj (L.X n) := by
  obtain ⟨n, hn⟩ := s.exists_notMem
  have := (hs n hn).hasZeroObject
  -- The cone of `e.hom` is supported on `u`, while `K` is supported on `u + 1`.
  set u : Finset ℤ := t ∪ s.map (Equiv.addRight (-1 : ℤ)).toEmbedding with hu
  have hK : ∀ n, n ∉ u.map (Equiv.addRight (1 : ℤ)).toEmbedding → IsZero (K.X n) := by
    intro n hn
    refine hs n fun hns => hn (Finset.mem_map_equiv.2 ?_)
    rw [hu, Finset.mem_union, Finset.mem_map_equiv]
    exact Or.inr (by simpa using hns)
  have hL : ∀ n, n ∉ u → IsZero (L.X n) := fun n hn =>
    ht n fun hnt => hn (Finset.mem_union_left _ hnt)
  have hcone : ∀ n, n ∉ u → IsZero ((CochainComplex.mappingCone e.hom).X n) := by
    intro n hn
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨hK (n + 1) fun h => hn (by simpa using Finset.mem_map_equiv.1 h), hL n hn⟩
  obtain ⟨h⟩ := CochainComplex.mappingCone.nonempty_homotopy_id_zero_of_homotopyEquiv e
  have h0 := v.sum_negOnePow_obj_X_eq_zero_of_homotopy_id_zero h hcone
  rw [v.sum_negOnePow_obj_X_mappingCone, sub_eq_zero] at h0
  rw [v.sum_negOnePow_obj_X_eq_of_isZero K hs hK, v.sum_negOnePow_obj_X_eq_of_isZero L ht hL, h0]

end MappingCone

end SplitK0.AdditiveInvariant

namespace SplitK0

section CochainComplex

section Range

variable [HasZeroMorphisms C] [HasBinaryBiproducts C] [EssentiallySmall.{w} C]
  (K : CochainComplex C ℤ)

/-- The alternating class `∑ n ∈ s, (-1)ⁿ [Kⁿ]` in split `K₀` of the terms of a cochain complex
over a finite set `s` of degrees. The set of degrees is data: the value is the truncation of the
alternating sum to `s`, and `TauCeti.SplitK0.eulerChar_eq_eulerChar` shows that it stops depending
on `s` once `s` contains the support of a bounded complex. -/
noncomputable def eulerChar (s : Finset ℤ) : SplitK0 C :=
  ∑ n ∈ s, ((n.negOnePow : ℤ)) • of (K.X n)

/-- The Euler characteristic is the alternating sum of the classes of the terms. -/
theorem eulerChar_def (s : Finset ℤ) :
    eulerChar K s = ∑ n ∈ s, ((n.negOnePow : ℤ)) • of (K.X n) := by
  rw [eulerChar]

@[simp] theorem eulerChar_empty : eulerChar K ∅ = 0 := Finset.sum_empty

@[simp] theorem eulerChar_insert {s : Finset ℤ} {n : ℤ} (hn : n ∉ s) :
    eulerChar K (insert n s) = ((n.negOnePow : ℤ)) • of (K.X n) + eulerChar K s :=
  Finset.sum_insert hn

/-- The Euler characteristic of a complex does not depend on the finite range of degrees over
which it is summed, as long as that range contains the support. -/
theorem eulerChar_eq_eulerChar_of_isZero {s t : Finset ℤ} (hs : ∀ n, n ∉ s → IsZero (K.X n))
    (ht : ∀ n, n ∉ t → IsZero (K.X n)) : eulerChar K s = eulerChar K t := by
  simpa [eulerChar] using (ofInvariant C).sum_negOnePow_obj_X_eq_of_isZero K hs ht

/-- The Euler characteristic of a bounded complex does not depend on the finite range of degrees
over which it is summed, as long as that range contains the bounding interval. -/
theorem eulerChar_eq_eulerChar (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b] {s t : Finset ℤ}
    (hs : Finset.Icc a b ⊆ s) (ht : Finset.Icc a b ⊆ t) : eulerChar K s = eulerChar K t :=
  eulerChar_eq_eulerChar_of_isZero K (fun _ hn => K.isZero_X_of_notMem_Icc a b fun h => hn (hs h))
    fun _ hn => K.isZero_X_of_notMem_Icc a b fun h => hn (ht h)

/-- **Splitting off the top term of an Euler characteristic**: over an interval `[a, b + 1]`, the
Euler characteristic of `K` is the signed class of its term in degree `b + 1` plus the Euler
characteristic over `[a, b]` of its brutal truncation in degrees `≤ b`. -/
theorem eulerChar_Icc_add_one [HasZeroObject C] {a b : ℤ} (hab : a ≤ b + 1) :
    eulerChar K (Finset.Icc a (b + 1)) = ((b + 1).negOnePow : ℤ) • of (K.X (b + 1)) +
      eulerChar (K.stupidTrunc (ComplexShape.embeddingUpIntLE b)) (Finset.Icc a b) := by
  rw [← Order.succ_eq_add_one, ← Finset.insert_Icc_right_eq_Icc_succ (by simpa using hab),
    eulerChar_insert K (by simp), Order.succ_eq_add_one, eulerChar_def, eulerChar_def]
  congr 1
  -- In degrees `≤ b` the truncation has the terms of `K`.
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' := (Finset.mem_Icc.1 hn).2
  have := K.isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntLE b)
    (i := (b - n).natAbs) (i' := n)
    (by simp [Int.natAbs_of_nonneg (sub_nonneg.mpr hn')])
  rw [of_congr (asIso ((K.πStupidTrunc (ComplexShape.embeddingUpIntLE b)).f n))]

/-- A functor preserving binary biproducts sends the Euler characteristic of a complex to the Euler
characteristic of its termwise image. -/
@[simp]
theorem map_eulerChar {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [HasBinaryBiproducts D]
    [EssentiallySmall.{w'} D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesBiproductsOfShape WalkingPair F] (s : Finset ℤ) :
    map F (eulerChar K s) = eulerChar ((F.mapHomologicalComplex (.up ℤ)).obj K) s := by
  simp [eulerChar_def]

end Range

variable [Preadditive C] [HasBinaryBiproducts C] [EssentiallySmall.{w} C]
  (K : CochainComplex C ℤ)

/-- The Euler characteristic of the shift `K⟦m⟧` over `s` is `(-1)ᵐ` times the Euler
characteristic of `K` over the translate `s + m`. -/
theorem eulerChar_shift (m : ℤ) (s : Finset ℤ) :
    eulerChar (K⟦m⟧) s =
      (m.negOnePow : ℤ) • eulerChar K (s.map (Equiv.addRight m).toEmbedding) := by
  simpa [eulerChar] using (ofInvariant C).sum_negOnePow_obj_X_shift K m s

variable {K} {L : CochainComplex C ℤ}

/-- The Euler characteristic of a mapping cone is the Euler characteristic of the target minus that
of the source over the translated range: `χ(cone f) = χ(L) - χ(K)`. -/
theorem eulerChar_mappingCone (f : K ⟶ L) (s : Finset ℤ) :
    eulerChar (CochainComplex.mappingCone f) s =
      eulerChar L s - eulerChar K (s.map (Equiv.addRight (1 : ℤ)).toEmbedding) := by
  simpa [eulerChar] using (ofInvariant C).sum_negOnePow_obj_X_mappingCone f s

/-- The Euler characteristic of a mapping cone, for complexes supported on finite sets of degrees:
`χ(cone f) = χ(L) - χ(K)`, each summed over a finite set of degrees containing its support. -/
theorem eulerChar_mappingCone_of_isZero (f : K ⟶ L) {s t u : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero (K.X n)) (ht : ∀ n ∉ t, IsZero (L.X n))
    (hu : ∀ n ∉ u, IsZero ((CochainComplex.mappingCone f).X n)) :
    eulerChar (CochainComplex.mappingCone f) u = eulerChar L t - eulerChar K s := by
  -- Sum over a common range `v`, containing the supports of the cone and of `L`, and whose
  -- translate `v + 1` contains the support of `K`.
  set v : Finset ℤ := u ∪ t ∪ s.map (Equiv.addRight (-1 : ℤ)).toEmbedding with hv
  have hK : ∀ n, n ∉ v.map (Equiv.addRight (1 : ℤ)).toEmbedding → IsZero (K.X n) := fun n hn ↦
    hs n fun hns ↦ hn (Finset.mem_map_equiv.2 (by simp [hv, hns]))
  have hL : ∀ n ∉ v, IsZero (L.X n) := fun n hn ↦ ht n fun h ↦ hn (by simp [hv, h])
  have hcone : ∀ n ∉ v, IsZero ((CochainComplex.mappingCone f).X n) := fun n hn ↦
    hu n fun h ↦ hn (by simp [hv, h])
  rw [eulerChar_eq_eulerChar_of_isZero _ hu hcone, eulerChar_mappingCone,
    eulerChar_eq_eulerChar_of_isZero _ hL ht, eulerChar_eq_eulerChar_of_isZero _ hK hs]

/-- **A contractible complex has vanishing Euler characteristic**, over any finite set of degrees
containing its support. -/
theorem eulerChar_eq_zero_of_homotopy_id_zero_of_isZero (h : Homotopy (𝟙 K) 0) {s : Finset ℤ}
    (hs : ∀ n, n ∉ s → IsZero (K.X n)) : eulerChar K s = 0 := by
  simpa [eulerChar] using (ofInvariant C).sum_negOnePow_obj_X_eq_zero_of_homotopy_id_zero h hs

/-- **A contractible bounded complex has vanishing Euler characteristic.** -/
theorem eulerChar_eq_zero_of_homotopy_id_zero (h : Homotopy (𝟙 K) 0) (a b : ℤ) [K.IsStrictlyGE a]
    [K.IsStrictlyLE b] {s : Finset ℤ} (hs : Finset.Icc a b ⊆ s) : eulerChar K s = 0 :=
  eulerChar_eq_zero_of_homotopy_id_zero_of_isZero h
    fun _ hn => K.isZero_X_of_notMem_Icc a b fun h => hn (hs h)

/-- **Homotopy invariance of the Euler characteristic**, for complexes supported on finite sets of
degrees. -/
theorem eulerChar_eq_of_homotopyEquiv_of_isZero (e : HomotopyEquiv K L) {s t : Finset ℤ}
    (hs : ∀ n, n ∉ s → IsZero (K.X n)) (ht : ∀ n, n ∉ t → IsZero (L.X n)) :
    eulerChar K s = eulerChar L t := by
  simpa [eulerChar] using (ofInvariant C).sum_negOnePow_obj_X_eq_of_homotopyEquiv e hs ht

/-- **Homotopy invariance of the Euler characteristic of bounded complexes.** Homotopy equivalent
bounded complexes have the same Euler characteristic in split `K₀`, over any finite ranges of
degrees containing their respective bounding intervals. -/
theorem eulerChar_eq_of_homotopyEquiv (e : HomotopyEquiv K L) (a b a' b' : ℤ) [K.IsStrictlyGE a]
    [K.IsStrictlyLE b] [L.IsStrictlyGE a'] [L.IsStrictlyLE b'] {s t : Finset ℤ}
    (hs : Finset.Icc a b ⊆ s) (ht : Finset.Icc a' b' ⊆ t) : eulerChar K s = eulerChar L t :=
  eulerChar_eq_of_homotopyEquiv_of_isZero e
    (fun _ hn => K.isZero_X_of_notMem_Icc a b fun h => hn (hs h))
    fun _ hn => L.isZero_X_of_notMem_Icc a' b' fun h => hn (ht h)

end CochainComplex

end SplitK0

end TauCeti
