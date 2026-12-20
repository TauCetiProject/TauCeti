/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# Vanishing of cohomology for filtered comodules

Let `H` be a flat bialgebra over `R`. This file proves that the vanishing of the Hochschild
cohomology in positive degrees passes from the graded pieces of an exhaustive ascending filtration
of a comodule to the comodule. There are three steps.

* A direct sum of comodules without cohomology in degree `n + 1` has no cohomology in this degree.
* The same holds for an extension of two comodules.
* The same holds for a directed union of subcomodules, because a cochain has coefficients in one
  member of the family.

A rational representation of a reductive group has a good filtration if it has an exhaustive
ascending filtration whose successive quotients are direct sums of induced modules `∇_λ`. Hence a
representation with a good filtration has no higher rational cohomology, as soon as the modules
`∇_λ` have none.

## Main results

* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_directSum`: direct sums.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_of_exact`: extensions.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_of_directed`: directed unions.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_of_filtration`: exhaustive filtrations.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.4.17 and II.4.16.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, VIII.5.1.
-/

public section

open scoped TensorProduct DirectSum
open CategoryTheory

namespace TauCeti.Comodule.Cohomology

universe u v w

variable {R : Type u} [CommRing R] {H : Type v}

section Vanishing

variable [Semiring H] [Bialgebra R H] {M : Type (max v w)} [AddCommGroup M] [Module R M]
  [Comodule R H M]

/-- The cohomology in degree `n + 1` vanishes if and only if each cocycle of degree `n + 1` is a
coboundary. -/
private theorem isZero_cohomology_succ_iff (n : ℕ) :
    Limits.IsZero (cohomology.{u, v, w} R H M (n + 1)) ↔
      ∀ z : hochschildCochains.{u, v, max v w} R H M (n + 1),
        hochschildDifferential R H M (n + 1) z = 0 →
          ∃ c : hochschildCochains.{u, v, max v w} R H M n, hochschildDifferential R H M n c = z :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).symm.trans
    (exactAt_hochschildComplex_succ_iff R H M n)

end Vanishing

section DirectSum

variable [Semiring H] [Bialgebra R H] {ι : Type w}
variable {M : Type (max v w)} [AddCommGroup M] [Module R M] [Comodule R H M]
variable (N : ι → Type (max v w)) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  [∀ i, Comodule R H (N i)]

variable {N} in
/-- If the identity of `M` is locally a finite sum of endomorphisms that factor through the
comodules `N i`, then a Hochschild cochain of `M` is the sum of its components. -/
private theorem exists_sum_cochainsMap_eq (j : ∀ i, Hom R H (N i) M) (p : ∀ i, Hom R H M (N i))
    (h : ∀ m : M, ∃ s : Finset ι, ∀ t, s ⊆ t → ∑ i ∈ t, j i (p i m) = m) (n : ℕ)
    (c : hochschildCochains.{u, v, max v w} R H M n) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      ∑ i ∈ t, cochainsMap.{u, v, w} (j i) n (cochainsMap.{u, v, w} (p i) n c) = c := by
  classical
  induction n with
  | zero =>
    simp only [cochainsMap_zero]
    exact h c
  | succ n ih =>
    simp only [cochainsMap_succ]
    induction c using TensorProduct.inductionOn with
    | add c c' hc hc' =>
      obtain ⟨s, hs⟩ := hc
      obtain ⟨s', hs'⟩ := hc'
      refine ⟨s ∪ s', fun t ht ↦ ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [hs t (Finset.union_subset_left ht), hs' t (Finset.union_subset_right ht)]
    | tmul c x =>
      obtain ⟨s, hs⟩ := ih c
      refine ⟨s, fun t ht ↦ ?_⟩
      exact (TensorProduct.sum_tmul t _ x).symm.trans (congrArg (· ⊗ₜ[R] x) (hs t ht))

/-- **A direct sum of comodules without cohomology in degree `n + 1` has no cohomology in this
degree.** -/
theorem isZero_cohomology_succ_directSum [DecidableEq ι] (n : ℕ)
    (h : ∀ i, Limits.IsZero (cohomology.{u, v, w} R H (N i) (n + 1))) :
    letI := directSum (R := R) (C := H) N
    Limits.IsZero (cohomology.{u, v, w} R H (⨁ i, N i) (n + 1)) := by
  let := directSum (R := R) (C := H) N
  let p (i : ι) : Hom R H (⨁ i, N i) (N i) := directSumDesc N fun k ↦
    if hk : k = i then hk ▸ Hom.id R H (N k) else 0
  have hp (m : ⨁ i, N i) : ∃ s : Finset ι, ∀ t, s ⊆ t →
      ∑ i ∈ t, directSumLof (R := R) (C := H) N i (p i m) = m := by
    induction m using DirectSum.induction_on with
    | zero => exact ⟨∅, fun t _ ↦ by simp only [map_zero, Finset.sum_const_zero]⟩
    | of k x =>
      refine ⟨{k}, fun t ht ↦ ?_⟩
      have hk (i : ι) : p i (DirectSum.lof R ι N k x) =
          (if hk : k = i then hk ▸ Hom.id R H (N k) else 0 : Hom R H (N k) (N i)) x :=
        directSumDesc_lof N _ k x
      rw [← DirectSum.lof_eq_of R, Finset.sum_eq_single k]
      · rw [hk, dite_eq_left rfl, directSumLof_apply]
        rfl
      · intro i _ hi
        rw [hk, dite_eq_right hi.symm]
        exact map_zero _
      · exact fun hk ↦ absurd (ht (Finset.mem_singleton_self k)) hk
    | add m m' hm hm' =>
      obtain ⟨s, hs⟩ := hm
      obtain ⟨s', hs'⟩ := hm'
      refine ⟨s ∪ s', fun t ht ↦ ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [hs t (Finset.union_subset_left ht), hs' t (Finset.union_subset_right ht)]
  refine (isZero_cohomology_succ_iff n).mpr fun z hz ↦ ?_
  obtain ⟨s, hs⟩ := exists_sum_cochainsMap_eq (directSumLof (R := R) (C := H) N) p hp (n + 1) z
  have hc (i : ι) : ∃ c : hochschildCochains.{u, v, max v w} R H (N i) n,
      hochschildDifferential R H (N i) n c = cochainsMap.{u, v, w} (p i) (n + 1) z := by
    refine (isZero_cohomology_succ_iff n).mp (h i) _ ?_
    rw [← LinearMap.comp_apply, hochschildDifferential_comp_cochainsMap, LinearMap.comp_apply, hz,
      map_zero]
  choose c hc using hc
  refine ⟨∑ i ∈ s, cochainsMap.{u, v, w} (directSumLof (R := R) (C := H) N i) n (c i), ?_⟩
  rw [map_sum, ← hs s subset_rfl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LinearMap.comp_apply, hochschildDifferential_comp_cochainsMap, LinearMap.comp_apply, hc]

end DirectSum

section Flat

variable [Semiring H] [Bialgebra R H] [Module.Flat R H]

/-- **An extension of two comodules without cohomology in degree `n + 1` has no cohomology in this
degree.** The statement is for unbundled morphisms, so that it applies to subcomodules with their
own additive group structure. -/
theorem isZero_cohomology_succ_of_exact {M₁ M₂ M₃ : Type (max v w)}
    [AddCommGroup M₁] [Module R M₁] [Comodule R H M₁] [AddCommGroup M₂] [Module R M₂]
    [Comodule R H M₂] [AddCommGroup M₃] [Module R M₃] [Comodule R H M₃]
    {f : Hom R H M₁ M₂} {g : Hom R H M₂ M₃} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (n : ℕ)
    (h₁ : Limits.IsZero (cohomology.{u, v, w} R H M₁ (n + 1)))
    (h₃ : Limits.IsZero (cohomology.{u, v, w} R H M₃ (n + 1))) :
    Limits.IsZero (cohomology.{u, v, w} R H M₂ (n + 1)) := by
  have hdf (k : ℕ) := LinearMap.congr_fun (hochschildDifferential_comp_cochainsMap.{u, v, w} f k)
  have hdg (k : ℕ) := LinearMap.congr_fun (hochschildDifferential_comp_cochainsMap.{u, v, w} g k)
  simp only [LinearMap.comp_apply] at hdf hdg
  refine (isZero_cohomology_succ_iff n).mpr fun z hz ↦ ?_
  obtain ⟨w₃, hw₃⟩ := (isZero_cohomology_succ_iff n).mp h₃ (cochainsMap.{u, v, w} g (n + 1) z)
    ((hdg (n + 1) z).trans ((congrArg _ hz).trans (map_zero _)))
  obtain ⟨w, rfl⟩ := cochainsMap_surjective hg n w₃
  obtain ⟨x, hx⟩ := (cochainsMap_exact hfg hg (n + 1)
    (z - hochschildDifferential R H M₂ n w)).mp (by rw [map_sub, ← hdg, hw₃, sub_self])
  obtain ⟨y, rfl⟩ := (isZero_cohomology_succ_iff n).mp h₁ x (by
    refine cochainsMap_injective hf (n + 2) ?_
    rw [← hdf, hx, map_sub, hz, hochschildDifferential_hochschildDifferential, sub_self, map_zero])
  refine ⟨w + cochainsMap.{u, v, w} f n y, ?_⟩
  rw [map_add, hdf, hx, add_sub_cancel]

variable {M : Type (max v w)} [AddCommGroup M] [Module R M] [Comodule R H M]

private theorem coe_inclusion_apply {N P : Subcomodule R H M} (h : N ≤ P) (m : N) :
    (Subcomodule.inclusion h m : M) = m :=
  congrArg Subtype.val (Subcomodule.inclusion_apply h m)

/-- A Hochschild cochain of a directed union of subcomodules is a cochain of one of them. -/
private theorem exists_cochainsMap_subtype_eq {ι : Type*} (F : ι → Subcomodule R H M)
    (hF : Directed (· ≤ ·) F) (hM : ∀ m : M, ∃ i, m ∈ F i) (n : ℕ)
    (c : hochschildCochains.{u, v, max v w} R H M n) :
    ∃ i, ∃ c' : hochschildCochains.{u, v, max v w} R H (F i) n,
      cochainsMap.{u, v, w} (F i).subtype n c' = c := by
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := hM c
    exact ⟨i, (⟨c, hi⟩ : F i), (cochainsMap_zero_apply _ _).trans ((F i).subtype_apply _)⟩
  | succ n ih =>
    simp only [cochainsMap_succ]
    induction c using TensorProduct.inductionOn with
    | add c d hc hd =>
      obtain ⟨i, c', hc'⟩ := hc
      obtain ⟨j, d', hd'⟩ := hd
      obtain ⟨k, hik, hjk⟩ := hF i j
      have key {l : ι} (hl : F l ≤ F k)
          (x : hochschildCochains.{u, v, max v w} R H (F l) (n + 1)) :
          (cochainsMap.{u, v, w} (F k).subtype n).rTensor H
              ((cochainsMap.{u, v, w} (Subcomodule.inclusion hl) n).rTensor H x) =
            (cochainsMap.{u, v, w} (F l).subtype n).rTensor H x := by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← cochainsMap_comp]
        exact congrArg (fun f ↦ (cochainsMap.{u, v, w} f n).rTensor H x)
          (Hom.ext fun m ↦ ((F k).subtype_apply _).trans
            ((coe_inclusion_apply hl m).trans ((F l).subtype_apply m).symm))
      refine ⟨k, (cochainsMap.{u, v, w} (Subcomodule.inclusion hik) n).rTensor H c' +
        (cochainsMap.{u, v, w} (Subcomodule.inclusion hjk) n).rTensor H d', ?_⟩
      rw [map_add, key, key, hc', hd']
    | tmul c x =>
      obtain ⟨i, c', hc'⟩ := ih c
      exact ⟨i, c' ⊗ₜ[R] x, congrArg (· ⊗ₜ[R] x) hc'⟩

/-- **A directed union of subcomodules without cohomology in degree `n + 1` has no cohomology in
this degree.** -/
theorem isZero_cohomology_succ_of_directed {ι : Type*} (F : ι → Subcomodule R H M)
    (hF : Directed (· ≤ ·) F) (hM : ∀ m : M, ∃ i, m ∈ F i) (n : ℕ)
    (h : ∀ i, Limits.IsZero (cohomology.{u, v, w} R H (F i) (n + 1))) :
    Limits.IsZero (cohomology.{u, v, w} R H M (n + 1)) := by
  refine (isZero_cohomology_succ_iff n).mpr fun z hz ↦ ?_
  obtain ⟨i, z', rfl⟩ := exists_cochainsMap_subtype_eq F hF hM (n + 1) z
  have hz' : hochschildDifferential.{u, v, max v w} R H (F i) (n + 1) z' = 0 := by
    refine cochainsMap_injective (F i).subtype_injective (n + 2) ?_
    rw [map_zero, ← hz, ← LinearMap.comp_apply, ← hochschildDifferential_comp_cochainsMap,
      LinearMap.comp_apply]
  obtain ⟨c, rfl⟩ := (isZero_cohomology_succ_iff n).mp (h i) z' hz'
  exact ⟨cochainsMap.{u, v, w} (F i).subtype n c,
    LinearMap.congr_fun (hochschildDifferential_comp_cochainsMap (F i).subtype n) c⟩

/-- **A comodule with an exhaustive filtration has no cohomology in degree `n + 1` if the graded
pieces have none.** The filtration is `0 = F 0 ≤ F 1 ≤ ⋯`, and the comodule `Q i` is the quotient
of `F (i + 1)` by `F i` through the morphism `q i`. -/
theorem isZero_cohomology_succ_of_filtration (F : ℕ → Subcomodule R H M) (hF : Monotone F)
    (h0 : ∀ m ∈ F 0, m = 0) (hM : ∀ m : M, ∃ i, m ∈ F i)
    (Q : ℕ → Type (max v w)) [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
    [∀ i, Comodule R H (Q i)] (q : ∀ i, Hom R H (F (i + 1)) (Q i))
    (hq : ∀ i, Function.Surjective (q i)) (hker : ∀ i m, q i m = 0 ↔ (m : M) ∈ F i) (n : ℕ)
    (h : ∀ i, Limits.IsZero (cohomology.{u, v, w} R H (Q i) (n + 1))) :
    Limits.IsZero (cohomology.{u, v, w} R H M (n + 1)) := by
  refine isZero_cohomology_succ_of_directed F hF.directed_le hM n fun i ↦ ?_
  induction i with
  | zero =>
    refine (isZero_cohomology_succ_iff n).mpr fun z _ ↦ ⟨0, ?_⟩
    have hs (k : ℕ) : Subsingleton (hochschildCochains.{u, v, max v w} R H (F 0) k) := by
      induction k with
      | zero => exact ⟨fun a b ↦ Subtype.ext ((h0 _ a.property).trans (h0 _ b.property).symm)⟩
      | succ k ih => exact inferInstanceAs
          (Subsingleton (hochschildCochains.{u, v, max v w} R H (F 0) k ⊗[R] H))
    exact (hs (n + 1)).elim _ _
  | succ i ih =>
    let f : Hom R H (F i) (F (i + 1)) := Subcomodule.inclusion (hF i.le_succ)
    have hf (m : F i) : (f m : M) = m := coe_inclusion_apply _ m
    have hfq : Function.Exact f (q i) := fun m ↦ (hker i m).trans
      ⟨fun hm ↦ ⟨⟨m, hm⟩, Subtype.ext (hf _)⟩, by rintro ⟨x, rfl⟩; exact (hf x).symm ▸ x.property⟩
    exact isZero_cohomology_succ_of_exact (f := f) (g := q i)
      (fun a b hab ↦ Subtype.ext ((hf a).symm.trans ((congrArg Subtype.val hab).trans (hf b))))
      hfq (hq i) n ih (h i)

end Flat

end TauCeti.Comodule.Cohomology
