/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Basis
public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.ExteriorPower
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.TensorProduct
import TauCeti.Order.Hom.PowersetCard

/-!
# Vectors spanning the top weight space of a cocharacter

Let `l` be a cocharacter of an affine group and `V` a representation. A vector `v` is a *top weight
vector* of weight `n` (`BialgHom.IsTopWeightVector`) if it is nonzero, the weight-`n` space of `V`
is the line through `v`, and no weight of `V` is larger than `n`. Such vectors are stable under two
constructions.

* The tensor product of top weight vectors of weights `m` and `n`, if nonzero, is one of weight
  `m + n` (`BialgHom.IsTopWeightVector.tmul`).
* Let `Fᵃ V` be a step of the weight filtration, of dimension `d`. The line `⋀ᵈ Fᵃ V` in `⋀ᵈ V` is
  spanned by a top weight vector (`Module.Basis.isTopWeightVector_exteriorPower`). In coordinates,
  let `b` be a basis of weight vectors of `V`; then the wedge of the `b i` of weight at least `a`
  has a larger weight than the wedge of any other `d` vectors of `b`.

So each filtration step of `V` is encoded by a top weight vector in another representation, and
finitely many of them by one top weight vector in a tensor product.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.h, for the encoding of a subspace by a line in an
  exterior power.
-/

public section

open TauCeti Module
open scoped TensorProduct

namespace BialgHom

variable {R H V W : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [AddCommMonoid W] [Module R W] [Comodule R H W]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- A **top weight vector** of weight `n` for a cocharacter `l`: a nonzero vector `v` spanning the
weight-`n` space of a representation in which no weight is larger than `n`. -/
structure IsTopWeightVector (n : ℤ) (v : V) : Prop where
  /-- A top weight vector is nonzero. -/
  ne_zero : v ≠ 0
  /-- A top weight vector spans its weight space. -/
  cocharacterWeightSpace_eq : l.cocharacterWeightSpace V n = Submodule.span R {v}
  /-- The larger weight spaces vanish. -/
  cocharacterWeightSpace_eq_bot : ∀ i > n, l.cocharacterWeightSpace V i = ⊥

namespace IsTopWeightVector

variable {l} {m n : ℤ} {v : V} {w : W}

/-- A top weight vector of weight `n` lies in the weight-`n` space. -/
theorem mem_cocharacterWeightSpace (h : l.IsTopWeightVector n v) :
    v ∈ l.cocharacterWeightSpace V n :=
  h.cocharacterWeightSpace_eq ▸ Submodule.mem_span_singleton_self v

attribute [local instance] Comodule.tensor

/-- The tensor product of top weight vectors, if nonzero, is a top weight vector, and its weight is
the sum of the weights. -/
theorem tmul (hv : l.IsTopWeightVector m v) (hw : l.IsTopWeightVector n w)
    (hvw : v ⊗ₜ[R] w ≠ 0) : l.IsTopWeightVector (m + n) (v ⊗ₜ[R] w) where
  ne_zero := hvw
  cocharacterWeightSpace_eq := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (l.tmul_mem_cocharacterWeightSpace hv.mem_cocharacterWeightSpace
        hw.mem_cocharacterWeightSpace))
    rw [cocharacterWeightSpace_tensor_eq_iSup]
    refine iSup_le fun i ↦ ?_
    rcases lt_trichotomy i m with hi | rfl | hi
    · rw [hw.cocharacterWeightSpace_eq_bot _ (by omega), Submodule.map₂_bot_right]
      exact bot_le
    · rw [add_sub_cancel_left, hv.cocharacterWeightSpace_eq, hw.cocharacterWeightSpace_eq,
        Submodule.map₂_span_singleton_eq_map, Submodule.map_span, Set.image_singleton,
        TensorProduct.mk_apply]
    · rw [hv.cocharacterWeightSpace_eq_bot _ hi, Submodule.map₂_bot_left]
      exact bot_le
  cocharacterWeightSpace_eq_bot i hi := by
    rw [cocharacterWeightSpace_tensor_eq_iSup, iSup_eq_bot]
    intro j
    rcases lt_or_ge m j with hj | hj
    · rw [hv.cocharacterWeightSpace_eq_bot _ hj, Submodule.map₂_bot_left]
    · rw [hw.cocharacterWeightSpace_eq_bot _ (by omega), Submodule.map₂_bot_right]

end IsTopWeightVector

/-- In the trivial representation `R`, the vector `1` is a top weight vector of weight `0`. -/
theorem isTopWeightVector_trivial_one [Nontrivial R] :
    letI : Comodule R H R := Comodule.trivial
    l.IsTopWeightVector 0 (1 : R) := by
  let _ : Comodule R H R := Comodule.trivial
  refine ⟨one_ne_zero, ?_, fun i hi ↦ ?_⟩
  · rw [cocharacterWeightSpace_trivial, ite_eq_left rfl]
    exact Ideal.span_singleton_one.symm
  · rw [cocharacterWeightSpace_trivial, ite_eq_right hi.ne']

/-- In a basis of weight vectors, a vector whose weight is larger than that of every other basis
vector is a top weight vector. -/
theorem _root_.Module.Basis.isTopWeightVector [Nontrivial R] {ι : Type*} (b : Basis ι R V)
    {wt : ι → ℤ} (hb : ∀ i, b i ∈ l.cocharacterWeightSpace V (wt i)) {i : ι}
    (hi : ∀ j ≠ i, wt j < wt i) : l.IsTopWeightVector (wt i) (b i) where
  ne_zero := b.ne_zero i
  cocharacterWeightSpace_eq := by
    have h : {j | wt j = wt i} = {i} :=
      Set.ext fun j ↦ ⟨fun hj ↦ by_contra fun hji ↦ (hi j hji).ne hj, fun hj ↦ congrArg wt hj⟩
    rw [b.cocharacterWeightSpace_eq_span l hb, h, Set.image_singleton]
  cocharacterWeightSpace_eq_bot n hn := by
    have h : {j | wt j = n} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun j (hj : wt j = n) ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · exact hn.ne hj
      · exact ((hi j hji).trans hn).ne hj
    rw [b.cocharacterWeightSpace_eq_span l hb, h, Set.image_empty, Submodule.span_empty]

section ExteriorPower

attribute [local instance] Comodule.exteriorPower

/-- Let `s` be the set of all indices with `wt i ≥ a`. Every other set of the same size has a
smaller total weight. -/
private theorem sum_lt_sum_of_forall_mem_iff {ι : Type*} {wt : ι → ℤ} {a : ℤ} {s t : Finset ι}
    (hs : ∀ i, i ∈ s ↔ a ≤ wt i) (hcard : t.card = s.card) (hne : t ≠ s) :
    ∑ i ∈ t, wt i < ∑ i ∈ s, wt i := by
  classical
  have hdiff : (t \ s).card = (s \ t).card := Finset.card_sdiff_comm hcard
  have hpos : (t \ s).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun h ↦ hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  rw [← Finset.sum_sdiff_lt_sum_sdiff]
  calc ∑ i ∈ t \ s, wt i < ∑ _i ∈ t \ s, a :=
        Finset.sum_lt_sum_of_nonempty hpos fun i hi ↦
          not_le.mp fun h ↦ (Finset.mem_sdiff.mp hi).2 ((hs i).mpr h)
    _ = ∑ _i ∈ s \ t, a := by simp [hdiff]
    _ ≤ ∑ i ∈ s \ t, wt i :=
        Finset.sum_le_sum fun i hi ↦ (hs i).mp (Finset.mem_sdiff.mp hi).1

/-- **A step of the weight filtration gives a top weight vector in an exterior power.** Let `b` be a
basis of weight vectors, and let `s` be the set of the indices of weight at least `a`, so that the
`b i` with `i ∈ s` span the step at `a` (`Module.Basis.weightFiltration_eq_span`). The wedge of
these vectors is a top weight vector. -/
theorem _root_.Module.Basis.isTopWeightVector_exteriorPower {R H V : Type*} [CommRing R]
    [Nontrivial R] [CommRing H] [Bialgebra R H] [AddCommGroup V] [Module R V] [Comodule R H V]
    (l : H →ₐc[R] LaurentPolynomial R) {ι : Type*} [LinearOrder ι] (b : Basis ι R V) {wt : ι → ℤ}
    (hb : ∀ i, b i ∈ l.cocharacterWeightSpace V (wt i)) {d : ℕ} {s : Set.powersetCard ι d} {a : ℤ}
    (hs : ∀ i, i ∈ s.val ↔ a ≤ wt i) :
    l.IsTopWeightVector (∑ i ∈ s.val, wt i) (b.exteriorPower d s) := by
  have hwt (t : Set.powersetCard ι d) :
      b.exteriorPower d t ∈ l.cocharacterWeightSpace (⋀[R]^d V) (∑ i ∈ t.val, wt i) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      ← Set.powersetCard.sum_comp_ofFinEmbEquiv_symm]
    exact l.ιMulti_mem_cocharacterWeightSpace fun j ↦ hb _
  refine (b.exteriorPower d).isTopWeightVector l hwt fun t ht ↦ ?_
  exact sum_lt_sum_of_forall_mem_iff hs (t.prop.trans s.prop.symm) fun h ↦ ht (Subtype.ext h)

end ExteriorPower

end BialgHom
