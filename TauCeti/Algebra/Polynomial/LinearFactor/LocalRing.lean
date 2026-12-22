/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Products of linear factors over a local ring

Over a field, a product of linear factors `∏ (X - aᵢ)` determines its roots `aᵢ` up to order
(`Polynomial.roots_multiset_prod_X_sub_C`). Over a local ring `R` this fails in general: over the
dual numbers `k[ε]` one has `X² = (X - ε) (X + ε)`. It holds again when the roots are
*residually distinct*, that is, when their images in the residue field are pairwise distinct.
Then the only roots of `∏ (X - aᵢ)` in `R` are the `aᵢ`, and a second factorization
`∏ (X - aᵢ) = ∏ (X - bᵢ)` lists the same roots in an order, which is unique and is already
determined by the residues: if `bᵢ` and `a_{τ i}` have the same residue for every `i`, then
`bᵢ = a_{τ i}`.

Locality is needed as well: over `ℚ × ℚ` the roots `(0, 0)` and `(1, 1)` have unit difference,
yet `(X - (0, 0)) (X - (1, 1)) = (X - (0, 1)) (X - (1, 0))`.

This is the root-matching step for characteristic polynomials over Artinian local algebras, such
as the Sen polynomial `∏ᵢ (T - wt_τ(δᵢ))` of a deformation of a trianguline representation over an
Artinian local `E`-algebra: when the residual weights are distinct, an equality of two such
factorizations matches the deformed roots by the permutation that matches their reductions.

## Main results

* `Polynomial.eq_of_isRoot_multiset_prod_X_sub_C`: over a local ring, a root of `∏ (X - aᵢ)`
  with the same residue as `aⱼ` is `aⱼ`, when the `aᵢ` are residually distinct.
* `Polynomial.isRoot_multiset_prod_X_sub_C_iff`: under the same hypothesis the roots of
  `∏ (X - aᵢ)` in `R` are exactly the `aᵢ`.
* `Polynomial.multiset_prod_X_sub_C_eq_iff`: a product of residually distinct linear factors
  determines the multiset of its roots.
* `Polynomial.prod_X_sub_C_eq_iff_exists_perm`, `Polynomial.existsUnique_perm_of_prod_X_sub_C_eq`:
  for families indexed by a finite type, two factorizations agree exactly when the roots differ by
  a permutation, which is then unique.
* `Polynomial.eq_comp_of_prod_X_sub_C_eq`: that permutation is any matching of the residues.

## References

* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), §3.7, Lemmas 3.7.4–3.7.7.
-/

public section

open IsLocalRing

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The image of a product of linear factors under a ring homomorphism is the product of the linear
factors at the images. -/
theorem map_multiset_prod_X_sub_C {S : Type*} [CommRing S] (f : R →+* S) (s : Multiset R) :
    ((s.map fun a ↦ X - C a).prod).map f = ((s.map f).map fun a ↦ X - C a).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by simp)

/-- Every element of `s` is a root of `∏_{a ∈ s} (X - a)`, over any commutative ring. -/
theorem isRoot_multiset_prod_X_sub_C_of_mem {s : Multiset R} {b : R} (hb : b ∈ s) :
    ((s.map fun a ↦ X - C a).prod).IsRoot b :=
  dvd_iff_isRoot.1 (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hb))

section Map

variable {K : Type*} [CommRing K] [IsDomain K] (f : R →+* K)

/-- **Images of roots.** If `f` maps into a domain, then a root of
`∏_{a ∈ s} (X - a)` has the same image under `f` as some element of `s`. -/
theorem exists_mem_map_eq_of_isRoot_multiset_prod_X_sub_C {s : Multiset R}
    {b : R} (hb : ((s.map fun a ↦ X - C a).prod).IsRoot b) : ∃ a ∈ s, f b = f a := by
  have h := congrArg f (eval_multiset_prod _ b ▸ hb.eq_zero)
  rw [map_zero, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
    Multiset.map_map] at h
  obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 h
  exact ⟨a, ha, sub_eq_zero.1 (by simpa using h0)⟩

/-- If `f` maps into a domain, two factorizations into linear factors have the same multiset of
images of roots under `f`. -/
theorem map_eq_of_multiset_prod_X_sub_C_eq {s t : Multiset R}
    (h : (s.map fun a ↦ X - C a).prod = (t.map fun a ↦ X - C a).prod) : s.map f = t.map f := by
  have h' := congrArg (fun p ↦ (p.map f).roots) h
  simpa only [map_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] using h'

end Map

variable [IsLocalRing R]

/-- **Root matching over a local ring.** Let `s` be a multiset whose elements have pairwise
distinct residues. A root `b` of `∏_{a ∈ s} (X - a)` with the same residue as some `a ∈ s`
equals `a`. -/
theorem eq_of_isRoot_multiset_prod_X_sub_C {s : Multiset R} (hs : (s.map (residue R)).Nodup)
    {a b : R} (ha : a ∈ s) (hb : ((s.map fun a ↦ X - C a).prod).IsRoot b)
    (hab : residue R b = residue R a) : b = a := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.map_cons, Multiset.nodup_cons] at hs
  rw [IsRoot.def, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_multiset_prod,
    eval_sub, eval_X, eval_C] at hb
  -- Every factor `b - a'` with `a' ∈ t` has residue `residue a - residue a' ≠ 0`.
  have hu : IsUnit ((t.map fun x ↦ X - C x).map (eval b)).prod := by
    rw [← residue_ne_zero_iff_isUnit, map_multiset_prod, Ne, Multiset.prod_eq_zero_iff,
      Multiset.map_map, Multiset.map_map]
    rintro h
    obtain ⟨x, hx, h0⟩ := Multiset.mem_map.1 h
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, map_sub, hab, sub_eq_zero] at h0
    exact hs.1 (h0 ▸ Multiset.mem_map_of_mem _ hx)
  exact sub_eq_zero.1 (hu.mul_left_eq_zero.1 hb)

/-- Over a local ring, the roots of a product of residually distinct linear factors
`∏_{a ∈ s} (X - a)` are exactly the elements of `s`. -/
theorem isRoot_multiset_prod_X_sub_C_iff {s : Multiset R} (hs : (s.map (residue R)).Nodup)
    {b : R} : ((s.map fun a ↦ X - C a).prod).IsRoot b ↔ b ∈ s := by
  refine ⟨fun hb ↦ ?_, isRoot_multiset_prod_X_sub_C_of_mem⟩
  obtain ⟨a, ha, hab⟩ := exists_mem_map_eq_of_isRoot_multiset_prod_X_sub_C (residue R) hb
  exact eq_of_isRoot_multiset_prod_X_sub_C hs ha hb hab ▸ ha

/-- **Uniqueness of factorizations with residually distinct roots.** Over a local ring, a product
of linear factors `∏_{a ∈ s} (X - a)` whose roots have pairwise distinct residues determines `s`. -/
theorem multiset_prod_X_sub_C_eq_iff {s t : Multiset R} (hs : (s.map (residue R)).Nodup) :
    (s.map fun a ↦ X - C a).prod = (t.map fun a ↦ X - C a).prod ↔ s = t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have ht : (t.map (residue R)).Nodup := map_eq_of_multiset_prod_X_sub_C_eq (residue R) h ▸ hs
  refine (Multiset.Nodup.ext (hs.of_map _) (ht.of_map _)).2 fun b ↦ ?_
  rw [← isRoot_multiset_prod_X_sub_C_iff hs, ← isRoot_multiset_prod_X_sub_C_iff ht, h]

section Fintype

variable {ι : Type*} [Fintype ι] {a b : ι → R}

/-- **Matching the roots by their residues.** Over a local ring, let `a` be a finite family with
pairwise distinct residues and `∏ᵢ (X - aᵢ) = ∏ᵢ (X - bᵢ)`. If `τ` matches the residues, so that
`bᵢ` and `a_{τ i}` have the same residue for every `i`, then `bᵢ = a_{τ i}` for every `i`. -/
theorem eq_comp_of_prod_X_sub_C_eq (ha : Function.Injective (residue R ∘ a))
    (h : ∏ i, (X - C (a i)) = ∏ i, (X - C (b i))) {τ : ι → ι}
    (hτ : ∀ i, residue R (b i) = residue R (a (τ i))) : b = a ∘ τ := by
  have hs : ((Finset.univ.val.map a).map (residue R)).Nodup := by
    rw [Multiset.map_map]
    exact Finset.univ.nodup.map ha
  have hprod : ((Finset.univ.val.map a).map fun x ↦ X - C x).prod = ∏ i, (X - C (b i)) := by
    rw [Multiset.map_map, ← h]
    rfl
  funext i
  refine eq_of_isRoot_multiset_prod_X_sub_C hs (Multiset.mem_map_of_mem _ (Finset.mem_univ _))
    ?_ (hτ i)
  rw [hprod, IsRoot.def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- **Root matching for indexed families.** Over a local ring, let `a` be a finite family with
pairwise distinct residues and `∏ᵢ (X - aᵢ) = ∏ᵢ (X - bᵢ)`. Then `b` is `a` composed with a unique
permutation. -/
theorem existsUnique_perm_of_prod_X_sub_C_eq (ha : Function.Injective (residue R ∘ a))
    (h : ∏ i, (X - C (a i)) = ∏ i, (X - C (b i))) : ∃! σ : Equiv.Perm ι, b = a ∘ σ := by
  -- The residues of `b` are those of `a`, so each `bᵢ` reduces to the residue of some `a_{τ i}`.
  have hres : Finset.univ.val.map (residue R ∘ b) = Finset.univ.val.map (residue R ∘ a) := by
    have hprod : ((Finset.univ.val.map b).map fun x ↦ X - C x).prod =
        ((Finset.univ.val.map a).map fun x ↦ X - C x).prod := by
      simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using h.symm
    simpa only [Multiset.map_map] using map_eq_of_multiset_prod_X_sub_C_eq (residue R) hprod
  have hτ (i : ι) : ∃ j, residue R (b i) = residue R (a j) := by
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1
      (hres ▸ Multiset.mem_map_of_mem (residue R ∘ b) (Finset.mem_univ_val i))
    exact ⟨j, hj.symm⟩
  choose τ hτ using hτ
  have hb : b = a ∘ τ := eq_comp_of_prod_X_sub_C_eq ha h hτ
  have hτinj : Function.Injective τ := by
    intro i j hij
    have hinj := (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1
      (hres ▸ Finset.univ.nodup.map ha)
    exact hinj i (Finset.mem_univ_val i) j (Finset.mem_univ_val j) (by simp [hτ, hij])
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτinj), hb, fun σ hσ ↦ ?_⟩
  ext i
  exact congrArg (· i) (ha.of_comp.comp_left (hσ.symm.trans hb))

/-- Over a local ring, if the family `a` has pairwise distinct residues, then
`∏ᵢ (X - aᵢ) = ∏ᵢ (X - bᵢ)` exactly when `b` is `a` composed with a permutation. -/
theorem prod_X_sub_C_eq_iff_exists_perm (ha : Function.Injective (residue R ∘ a)) :
    ∏ i, (X - C (a i)) = ∏ i, (X - C (b i)) ↔ ∃ σ : Equiv.Perm ι, b = a ∘ σ := by
  refine ⟨fun h ↦ (existsUnique_perm_of_prod_X_sub_C_eq ha h).exists, ?_⟩
  rintro ⟨σ, rfl⟩
  exact (Equiv.prod_comp σ fun i ↦ X - C (a i)).symm

end Fintype

end Polynomial
