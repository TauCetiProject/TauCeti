/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Base.Basic

/-!
# Height and integral relations among roots

The height of a root relative to a base of a root pairing is the sum of the coefficients of its
expansion in the simple roots. This file records that height respects every integral relation among
the roots: a vanishing integral combination of roots has a vanishing combination of heights, so two
integral combinations with the same value have the same combination of heights. When the roots span
the weight space, it also extends height to the linear functional which sums the coordinates in the
simple-root basis. Ahead of all this, it records that in characteristic zero a morphism of root
pairings sending simple roots to simple roots preserves heights and positivity (for example an
automorphism permuting the simple roots), and how reflection in a root changes height: reflection in
a simple root subtracts the corresponding Cartan integer.

## Main definitions

* `TauCeti.heightLinearMap` is the linear extension of root height to the weight
  space of a root system.

## Main results

* `RootPairing.Hom.height_indexEquiv` and `RootPairing.Hom.isPos_indexEquiv_iff`: over a
  coefficient ring of characteristic zero, a morphism of root pairings sending simple roots to
  simple roots preserves heights, and preserves and reflects positivity.
* `RootPairing.Base.height_map` and `RootPairing.Base.isPos_map_iff`: the case of an equivalence
  of root pairings and the transported base.
* `RootPairing.Base.height_eq_one_iff`: the roots of height one are exactly the simple roots.
* `RootPairing.Base.height_reflectionPerm` computes the height after an arbitrary root reflection;
  `RootPairing.Base.height_reflectionPerm_lt_iff` characterizes strict height decrease under a
  simple reflection by positivity of the corresponding Cartan integer.
* `RootPairing.Base.apply_root_eq_height_zsmul`: over a coefficient ring of characteristic zero,
  an additive homomorphism taking the value `c` on every simple root sends each root `α` to
  `ht(α) • c`.
* `TauCeti.sum_mul_height_eq_zero_of_sum_zsmul_root_eq_zero` says that height respects integral
  relations among roots.
* `TauCeti.sum_mul_height_eq_of_sum_zsmul_root_eq` compares the heights of two integral
  combinations of roots with the same value.

## References

The argument follows Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4--6.
-/

public section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

section Map

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P₂ : RootPairing ι₂ R M₂ N₂}

/-- **A morphism of root pairings sending simple roots to simple roots preserves heights**, over a
coefficient ring of characteristic zero. Its weight map need be neither injective nor surjective. -/
theorem _root_.RootPairing.Hom.height_indexEquiv [CharZero R] {b : P.Base} {b' : P₂.Base}
    (f : P.Hom P₂) (hb : ∀ j ∈ b.support, f.indexEquiv j ∈ b'.support) (i : ι) :
    b'.height (f.indexEquiv i) = b.height i := by
  obtain ⟨c, hcsupp, -, hc⟩ := b.exists_root_eq_sum_int i
  -- The coefficients of the image root are those of the root, read along the bijection of indices.
  have hc' (k : ι₂) (hk : k ∉ f.indexEquiv '' b.support) : (c ∘ f.indexEquiv.symm) k = 0 :=
    Function.support_subset_iff'.mp hcsupp _ (by simpa [Equiv.image_eq_preimage_symm] using hk)
  have hcb (j : ι) : (c ∘ f.indexEquiv.symm) (f.indexEquiv j) = c j := by
    rw [Function.comp_apply, f.indexEquiv.symm_apply_apply]
  have hroot : P₂.root (f.indexEquiv i) =
      ∑ k ∈ b'.support, (c ∘ f.indexEquiv.symm) k • P₂.root k := by
    rw [← Hom.root_weightMap_apply, hc, map_sum]
    refine Finset.sum_of_injOn f.indexEquiv f.indexEquiv.injective.injOn hb
      (fun k _ hk ↦ by rw [hc' k hk, zero_smul]) fun j _ ↦ ?_
    rw [map_zsmul, Hom.root_weightMap_apply, hcb]
  rw [height_eq_sum hroot, height_eq_sum hc]
  exact (Finset.sum_of_injOn f.indexEquiv f.indexEquiv.injective.injOn hb
    (fun k _ hk ↦ hc' k hk) fun j _ ↦ (hcb j).symm).symm

/-- **A morphism of root pairings sending simple roots to simple roots preserves and reflects
positivity**, over a coefficient ring of characteristic zero. -/
theorem _root_.RootPairing.Hom.isPos_indexEquiv_iff [CharZero R] {b : P.Base} {b' : P₂.Base}
    (f : P.Hom P₂) (hb : ∀ j ∈ b.support, f.indexEquiv j ∈ b'.support) (i : ι) :
    b'.IsPos (f.indexEquiv i) ↔ b.IsPos i := by
  rw [isPos_iff, isPos_iff, f.height_indexEquiv hb]

/-- **Heights are transported along equivalences of root pairings.** The image of a root under an
equivalence `e` has, relative to the transported base `b.map e`, the height of the original root
relative to `b`. -/
@[simp]
theorem height_map [CharZero R] (b : P.Base) (e : P.Equiv P₂) (i : ι) :
    (b.map e).height (e.indexEquiv i) = b.height i := by
  classical
  refine e.toHom.height_indexEquiv (fun j hj ↦ ?_) i
  rw [support_map_eq]
  exact Finset.mem_image_of_mem _ hj

/-- **Positivity is transported along equivalences of root pairings.** -/
@[simp]
theorem isPos_map_iff [CharZero R] (b : P.Base) (e : P.Equiv P₂) (i : ι) :
    (b.map e).IsPos (e.indexEquiv i) ↔ b.IsPos i := by
  rw [isPos_iff, isPos_iff, height_map]

end Map

/-- **The roots of height one are exactly the simple roots.** -/
theorem height_eq_one_iff [CharZero R] (b : P.Base) {i : ι} :
    b.height i = 1 ↔ i ∈ b.support := by
  classical
  refine ⟨fun h ↦ ?_, height_one_of_mem_support⟩
  -- Write `αᵢ = ± ∑ fⱼ αⱼ` with `fⱼ ∈ ℕ`: height one forces the sign `+` and a single `fⱼ = 1`.
  obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg i
  · have hsum : ∑ j ∈ b.support, f j = 1 := by
      rw [height_eq_sum (f := fun j ↦ (f j : ℤ)) (by simp [hf, natCast_zsmul])] at h
      exact_mod_cast h
    obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have hfj : f j = 1 := by
      have := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hj
      omega
    have hrest : ∀ k ∈ b.support, k ≠ j → f k = 0 := by
      rw [← Finset.add_sum_erase _ _ hj, hfj, add_eq_left, Finset.sum_eq_zero_iff] at hsum
      exact fun k hk hkj ↦ hsum k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
    have hroot : P.root i = P.root j := by
      rw [hf, Finset.sum_eq_single_of_mem j hj fun k hk hkj ↦ by rw [hrest k hk hkj, zero_smul],
        hfj, one_smul]
    exact P.root.injective hroot ▸ hj
  · rw [height_eq_sum (f := fun j ↦ -(f j : ℤ)) (by simp [hf, natCast_zsmul])] at h
    have : ∑ j ∈ b.support, -(f j : ℤ) ≤ 0 := Finset.sum_nonpos fun _ _ ↦ by omega
    omega

/-- **A map constant on the simple roots is the height acting on that constant.** Over a
coefficient ring of characteristic zero, where the height of a root is defined, an additive
homomorphism `g` from the weight space that takes the value `c` on every simple root sends each
root `α` to `ht(α) • c`. As for `map_zsmul`, the target `A` need only be a subtraction monoid: it
need not be commutative, nor a group. -/
theorem apply_root_eq_height_zsmul [CharZero R] (b : P.Base) {F A : Type*}
    [SubtractionMonoid A] [FunLike F M A] [AddMonoidHomClass F M A] (g : F) {c : A}
    (hg : ∀ j ∈ b.support, g (P.root j) = c) (i : ι) :
    g (P.root i) = b.height i • c := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  rw [hf, b.height_eq_sum hf]
  -- `A` need not be commutative, so add the simple roots in one at a time; `ℤ`-multiples of
  -- `c = g αⱼ` add up because those of `αⱼ` do.
  suffices ∀ s ⊆ b.support, g (∑ j ∈ s, f j • P.root j) = (∑ j ∈ s, f j) • c from this _ le_rfl
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, map_add,
      ih ((Finset.subset_insert j s).trans hs), ← hg j (hs (Finset.mem_insert_self j s)),
      ← map_zsmul g, ← map_zsmul g, add_zsmul, map_add]

section Reflection

variable [CharZero R] [P.IsCrystallographic] (b : P.Base)

/-- Reflection in the root indexed by `i` changes the height of `j` by the Cartan integer
`P.pairingIn ℤ j i` times the height of `i`. -/
lemma height_reflectionPerm (i j : ι) :
    b.height (P.reflectionPerm i j) = b.height j - P.pairingIn ℤ j i * b.height i := by
  rw [b.height_add_zsmul (i := j) (j := i) (z := -P.pairingIn ℤ j i)
    (by rw [root_reflectionPerm, reflection_apply_root' ℤ]; module)]
  simp [sub_eq_add_neg]

/-- Reflection in a simple root subtracts the corresponding Cartan integer from the height. -/
@[simp]
lemma height_reflectionPerm_of_mem_support {i j : ι} (hi : i ∈ b.support) :
    b.height (P.reflectionPerm i j) = b.height j - P.pairingIn ℤ j i := by
  rw [height_reflectionPerm, height_one_of_mem_support hi, mul_one]

/-- Reflection in a simple root strictly decreases height exactly when the corresponding Cartan
integer is positive. -/
lemma height_reflectionPerm_lt_iff {i j : ι} (hi : i ∈ b.support) :
    b.height (P.reflectionPerm i j) < b.height j ↔ 0 < P.pairingIn ℤ j i := by
  simp [hi]

end Reflection

end RootPairing.Base

namespace TauCeti

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

section HeightLinearMap

variable [P.IsRootSystem]

/-- **The height functional on the weight space of a root system.** A base of a root system is a
basis of its weight space; summing the coordinates in that basis extends the integer-valued height
of roots to an `R`-linear map on the whole weight space. -/
noncomputable def heightLinearMap (b : P.Base) : M →ₗ[R] R :=
  b.toWeightBasis.sumCoords

/-- The height functional is the coordinate sum in the simple-root basis. -/
theorem heightLinearMap_apply (b : P.Base) (m : M) :
    heightLinearMap P b m = (b.toWeightBasis.repr m).sum fun _ ↦ id := by
  rw [heightLinearMap, Module.Basis.coe_sumCoords]

/-- The height functional sends every simple root to one. -/
@[simp]
theorem heightLinearMap_simpleRoot (b : P.Base) (i : b.support) :
    heightLinearMap P b (P.root i) = 1 := by
  simpa only [heightLinearMap, b.toWeightBasis_apply] using
    b.toWeightBasis.sumCoords_self_apply i

/-- On a root, the height functional agrees with the integer-valued height of the root. -/
@[simp]
theorem heightLinearMap_root [CharZero R] (b : P.Base) (i : ι) :
    heightLinearMap P b (P.root i) = (b.height i : R) := by
  have hval := b.apply_root_eq_height_zsmul (heightLinearMap P b) (c := 1)
    (fun j hj ↦ heightLinearMap_simpleRoot P b ⟨j, hj⟩) i
  rwa [Int.smul_one_eq_cast] at hval

end HeightLinearMap

variable [CharZero R]

/-- If an integral combination of roots vanishes, the same combination of their heights
vanishes. -/
theorem sum_mul_height_eq_zero_of_sum_zsmul_root_eq_zero (b : P.Base) {s : Finset ι} {e : ι → ℤ}
    (he : ∑ i ∈ s, e i • P.root i = 0) :
    ∑ i ∈ s, e i * b.height i = 0 := by
  classical
  -- Expand the roots in the simple roots and use their linear independence.
  choose g _hgsupp _hgsign hg using fun i : ι ↦ b.exists_root_eq_sum_int i
  have hcomb : ∑ j ∈ b.support, (∑ i ∈ s, e i * g i j) • P.root j = 0 := by
    rw [← he]
    simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.smul_sum, ← hg i]
  have hczero : ∀ j ∈ b.support, (∑ i ∈ s, e i * g i j) = 0 :=
    linearIndepOn_iff'.mp (b.linearIndepOn_root.restrict_scalars' ℤ) b.support
      (fun j ↦ ∑ i ∈ s, e i * g i j) (fun _ h ↦ h) hcomb
  calc ∑ i ∈ s, e i * b.height i
      = ∑ i ∈ s, ∑ j ∈ b.support, e i * g i j :=
        Finset.sum_congr rfl fun i _ ↦ by rw [b.height_eq_sum (hg i), Finset.mul_sum]
    _ = ∑ j ∈ b.support, ∑ i ∈ s, e i * g i j := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero hczero

/-- Two integral combinations of roots with the same value have the same combination of
heights. -/
theorem sum_mul_height_eq_of_sum_zsmul_root_eq (b : P.Base) {s t : Finset ι} {e f : ι → ℤ}
    (h : ∑ i ∈ s, e i • P.root i = ∑ i ∈ t, f i • P.root i) :
    ∑ i ∈ s, e i * b.height i = ∑ i ∈ t, f i * b.height i := by
  classical
  -- Extend both coefficient functions by zero to `s ∪ t`, where the two combinations can be
  -- subtracted from one another.
  have key := sum_mul_height_eq_zero_of_sum_zsmul_root_eq_zero P b (s := s ∪ t)
    (e := fun i ↦ (if i ∈ s then e i else 0) - (if i ∈ t then f i else 0)) ?_
  · simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, sub_eq_zero] at key
    exact key
  · simp_rw [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, h, sub_self]

end TauCeti
