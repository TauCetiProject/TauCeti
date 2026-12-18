/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import Mathlib.GroupTheory.NoncommPiCoprod
import TauCeti.GroupTheory.Coxeter.Length

/-!
# Products of Coxeter systems

A finite product of Coxeter groups is a Coxeter group. For a finite family of Coxeter systems
`cs k : CoxeterSystem (M k) (W k)`, the simple reflections of `∏ k, W k` are those of the factors,
so they are indexed by `Σ k, B k`. The Coxeter matrix has the blocks `M k` on the diagonal, and the
entry `2` at indices of different factors. The length of an element of the product is the sum of
the lengths of its components, and the Bruhat order is the componentwise Bruhat order. The empty
product is the trivial group with no simple reflections.

This is the external counterpart of `CoxeterSystem.piParabolicMulEquiv`, which splits a given
Coxeter group along a partition of its simple reflections.

## Main definitions

* `CoxeterMatrix.sigma`: the Coxeter matrix with diagonal blocks `M k`.
* `CoxeterSystem.pi`: the product of finitely many Coxeter systems.

## Main results

* `CoxeterSystem.length_pi`: the length is the sum of the lengths of the components.
* `CoxeterSystem.bruhatLE_pi_iff`: the Bruhat order is the componentwise order.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter IV, §1, no. 9.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Chapter 2.
-/

public section

open Function

variable {κ : Type*} [DecidableEq κ] {B : κ → Type*}

namespace CoxeterMatrix

/-- The **Coxeter matrix with diagonal blocks `M k`**, on the disjoint union of their index types:
its entry at two indices of the same block `k` is that of `M k`, and its entry at indices of
different blocks is `2`. -/
def sigma (M : ∀ k, CoxeterMatrix (B k)) : CoxeterMatrix (Σ k, B k) where
  M := Matrix.of fun i j ↦ if h : i.1 = j.1 then M j.1 (h ▸ i.2) j.2 else 2
  isSymm := Matrix.IsSymm.ext fun ⟨k, i⟩ ⟨l, j⟩ ↦ by
    by_cases h : k = l
    · subst h
      simp [(M k).symmetric i j]
    · simp [h, Ne.symm h]
  diagonal := by simp
  off_diagonal := by
    rintro ⟨k, i⟩ ⟨l, j⟩ h
    by_cases hkl : k = l
    · subst hkl
      simpa using (M k).off_diagonal i j fun hij ↦ h (by rw [hij])
    · simp [hkl]

variable (M : ∀ k, CoxeterMatrix (B k))

/-- The entries of a diagonal block. -/
@[simp]
theorem sigma_apply_same (k : κ) (i j : B k) : sigma M ⟨k, i⟩ ⟨k, j⟩ = M k i j := by
  simp [sigma]

/-- The entries outside the diagonal blocks are `2`. -/
theorem sigma_apply_of_ne {k l : κ} (h : k ≠ l) (i : B k) (j : B l) :
    sigma M ⟨k, i⟩ ⟨l, j⟩ = 2 := by
  simp [sigma, h]

end CoxeterMatrix

namespace CoxeterSystem

variable {M : ∀ k, CoxeterMatrix (B k)} {W : κ → Type*} [∀ k, Group (W k)]
  (cs : ∀ k, CoxeterSystem (M k) (W k))

private theorem isLiftable_mulSingle_simple :
    (CoxeterMatrix.sigma M).IsLiftable fun i ↦ Pi.mulSingle i.1 ((cs i.1).simple i.2) := by
  rintro ⟨k, i⟩ ⟨l, j⟩
  by_cases h : k = l
  · subst h
    simp [← Pi.mulSingle_mul, ← Pi.mulSingle_pow]
  · rw [CoxeterMatrix.sigma_apply_of_ne M h, (Pi.mulSingle_commute h _ _).mul_pow]
    simp [← Pi.mulSingle_pow]

/-- The homomorphism from a factor to the Coxeter group of the block matrix. -/
private noncomputable def toSigmaGroup (k : κ) : W k →* (CoxeterMatrix.sigma M).Group :=
  (cs k).parabolicHom (CoxeterMatrix.sigma M).toCoxeterSystem (f := Sigma.mk k) fun i j ↦
    (CoxeterMatrix.sigma_apply_same M k i j).symm

private theorem toSigmaGroup_simple (k : κ) (i : B k) :
    toSigmaGroup cs k ((cs k).simple i) = (CoxeterMatrix.sigma M).simple ⟨k, i⟩ := by
  simp [toSigmaGroup]

private theorem pairwise_commute_toSigmaGroup : Pairwise fun k l ↦ ∀ (u : W k) (v : W l),
    Commute (toSigmaGroup cs k u) (toSigmaGroup cs l v) := by
  intro k l hkl u v
  induction u using (cs k).simple_induction with
  | one => simp
  | mul u u' hu hu' =>
    rw [map_mul]
    exact hu.mul_left hu'
  | simple i =>
  induction v using (cs l).simple_induction with
  | one => simp
  | mul v v' hv hv' =>
    rw [map_mul]
    exact hv.mul_right hv'
  | simple j =>
  simpa only [toSigmaGroup_simple, CoxeterMatrix.toCoxeterSystem_simple] using
    (CoxeterMatrix.sigma M).toCoxeterSystem.commute_simple_of_eq_two
      (CoxeterMatrix.sigma_apply_of_ne M hkl i j)

variable [Fintype κ]

/-- **A finite product of Coxeter systems is a Coxeter system**, whose simple reflections are
those of the factors. -/
protected noncomputable def pi : CoxeterSystem (CoxeterMatrix.sigma M) (∀ k, W k) :=
  ⟨MonoidHom.toMulEquiv
    (MonoidHom.noncommPiCoprod (toSigmaGroup cs) (pairwise_commute_toSigmaGroup cs))
    ((CoxeterMatrix.sigma M).toCoxeterSystem.lift ⟨_, isLiftable_mulSingle_simple cs⟩)
    (MonoidHom.pi_ext fun k u ↦ by
      refine DFunLike.congr_fun (f := (MonoidHom.comp _ _).comp (MonoidHom.mulSingle W k))
        (g := (MonoidHom.id _).comp (MonoidHom.mulSingle W k)) ((cs k).ext_simple fun i ↦ ?_) u
      simp only [MonoidHom.comp_apply, MonoidHom.mulSingle_apply, MonoidHom.id_apply,
        MonoidHom.noncommPiCoprod_mulSingle, toSigmaGroup_simple]
      exact lift_apply_simple _ (isLiftable_mulSingle_simple cs) ⟨k, i⟩)
    ((CoxeterMatrix.sigma M).toCoxeterSystem.ext_simple fun i ↦ by
      rw [MonoidHom.comp_apply, lift_apply_simple, MonoidHom.noncommPiCoprod_mulSingle,
        toSigmaGroup_simple]
      simp)⟩

/-- The simple reflections of a product are those of the factors. -/
@[simp]
theorem pi_simple (i : Σ k, B k) :
    (CoxeterSystem.pi cs).simple i = Pi.mulSingle i.1 ((cs i.1).simple i.2) :=
  lift_apply_simple _ (isLiftable_mulSingle_simple cs) i

/-- The length is at most the sum of the lengths of the components: multiply together the components
in `s` one at a time. -/
private theorem length_pi_le (s : Finset κ) (w : ∀ k, W k) (hw : ∀ k ∉ s, w k = 1) :
    (CoxeterSystem.pi cs).length w ≤ ∑ k ∈ s, (cs k).length (w k) := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    obtain rfl : w = 1 := funext fun k ↦ hw k (by simp)
    simp
  | insert a s ha ih =>
    have hsplit : w = Pi.mulSingle a (w a) * update w a 1 := by
      ext k
      by_cases hk : k = a
      · subst hk
        simp
      · simp [hk]
    have h₁ : (CoxeterSystem.pi cs).length (Pi.mulSingle a (w a)) ≤ (cs a).length (w a) :=
      (cs a).length_apply_le_of_map_simple (CoxeterSystem.pi cs) (MonoidHom.mulSingle W a)
        (Sigma.mk a) (by simp) (w a)
    have h₂ := ih (update w a 1) fun k hk ↦ by
      by_cases hka : k = a
      · subst hka
        simp
      · simpa [hka] using hw k (by simp [hka, hk])
    have h₃ : ∑ k ∈ s, (cs k).length (update w a 1 k) = ∑ k ∈ s, (cs k).length (w k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [update_of_ne (ne_of_mem_of_not_mem hk ha)]
    rw [Finset.sum_insert ha, ← h₃]
    calc (CoxeterSystem.pi cs).length w
        = (CoxeterSystem.pi cs).length (Pi.mulSingle a (w a) * update w a 1) := by rw [← hsplit]
      _ ≤ _ := ((CoxeterSystem.pi cs).length_mul_le _ _).trans (add_le_add h₁ h₂)

/-- The sum of the lengths of the components of the product of a word is at most the length of the
word: a simple reflection changes one component, and its length by at most one. -/
private theorem sum_length_wordProd_pi_le (ω : List (Σ k, B k)) :
    ∑ k, (cs k).length ((CoxeterSystem.pi cs).wordProd ω k) ≤ ω.length := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hle (k : κ) : (cs k).length ((CoxeterSystem.pi cs).wordProd (i :: ω) k) ≤
        (if k = i.1 then 1 else 0) + (cs k).length ((CoxeterSystem.pi cs).wordProd ω k) := by
      rw [wordProd_cons, Pi.mul_apply, pi_simple]
      refine ((cs k).length_mul_le _ _).trans (Nat.add_le_add_right ?_ _)
      split_ifs with h
      · subst h
        simp
      · simp [h]
    refine (Finset.sum_le_sum fun k _ ↦ hle k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i.1, List.length_cons]
    simp only [Finset.mem_univ, ite_true]
    omega

/-- **The length in a product of Coxeter systems is the sum of the lengths of the components.** -/
theorem length_pi (w : ∀ k, W k) :
    (CoxeterSystem.pi cs).length w = ∑ k, (cs k).length (w k) := by
  refine (length_pi_le cs Finset.univ w (by simp)).antisymm ?_
  obtain ⟨ω, hω, rfl⟩ := (CoxeterSystem.pi cs).exists_isReduced w
  rw [hω.eq]
  exact sum_length_wordProd_pi_le cs ω

/-- A reflection of a factor is a reflection of the product. -/
theorem IsReflection.pi_mulSingle {k : κ} {t : W k} (ht : (cs k).IsReflection t) :
    (CoxeterSystem.pi cs).IsReflection (Pi.mulSingle k t) := by
  obtain ⟨w, i, rfl⟩ := ht
  exact ⟨Pi.mulSingle k w, ⟨k, i⟩, by simp [Pi.mulSingle_mul, Pi.mulSingle_inv]⟩

/-- The reflections of a product are the reflections of the factors. -/
theorem isReflection_pi_iff {t : ∀ k, W k} :
    (CoxeterSystem.pi cs).IsReflection t ↔
      ∃ k, ∃ t' : W k, (cs k).IsReflection t' ∧ t = Pi.mulSingle k t' := by
  constructor
  · rintro ⟨w, ⟨k, i⟩, rfl⟩
    refine ⟨k, w k * (cs k).simple i * (w k)⁻¹, ⟨w k, i, rfl⟩, ?_⟩
    ext l
    by_cases h : l = k
    · subst h
      simp
    · simp [h]
  · rintro ⟨k, t', ht', rfl⟩
    exact ht'.pi_mulSingle cs

/-- Changing one component along the Bruhat order of its factor moves up in the product. -/
private theorem bruhatLE_update {u w : ∀ k, W k} {k : κ} {a b : W k} (h : (cs k).BruhatLE a b)
    (hu : u = update w k a) : (CoxeterSystem.pi cs).BruhatLE u (update w k b) := by
  subst hu
  rw [bruhatLE_iff_reflTransGen] at h
  induction h with
  | refl => exact bruhatLE_refl _ _
  | @tail b c _ hbc ih =>
    obtain ⟨t, ht, rfl, hlt⟩ := (bruhatStep_iff _).mp hbc
    refine ih.tail ((bruhatStep_iff _).mpr ⟨Pi.mulSingle k t, ht.pi_mulSingle cs, ?_, ?_⟩)
    · ext l
      by_cases hl : l = k
      · subst hl
        simp
      · simp [hl]
    · rw [length_pi, length_pi]
      refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨k, Finset.mem_univ k, by simpa using hlt⟩
      by_cases hl : l = k
      · subst hl
        simpa using hlt.le
      · simp [hl]

/-- **The Bruhat order of a product of Coxeter systems is the componentwise Bruhat order.** -/
@[simp]
theorem bruhatLE_pi_iff {u w : ∀ k, W k} :
    (CoxeterSystem.pi cs).BruhatLE u w ↔ ∀ k, (cs k).BruhatLE (u k) (w k) := by
  constructor
  · intro h k
    rw [bruhatLE_iff_reflTransGen] at h
    induction h with
    | refl => exact bruhatLE_refl _ _
    | @tail v w _ hvw ih =>
      refine ih.trans ?_
      obtain ⟨t, ht, rfl, hlt⟩ := (bruhatStep_iff _).mp hvw
      obtain ⟨l, t', ht', rfl⟩ := (isReflection_pi_iff cs).mp ht
      by_cases hkl : k = l
      · subst hkl
        refine BruhatStep.bruhatLE ((bruhatStep_iff _).mpr ⟨t', ht', by simp, ?_⟩)
        rw [length_pi, length_pi] at hlt
        -- The lengths of the other components do not change.
        by_contra hk
        refine hlt.not_ge (Finset.sum_le_sum fun m _ ↦ ?_)
        by_cases hm : m = k
        · subst hm
          exact not_lt.mp hk
        · simp [hm]
      · simp [hkl, bruhatLE_refl]
  · intro h
    -- Replace the components of `u` by those of `w` one at a time.
    suffices H : ∀ s : Finset κ, (CoxeterSystem.pi cs).BruhatLE u (s.piecewise w u) by
      simpa using H Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using bruhatLE_refl _ _
    | insert a s ha ih =>
      rw [Finset.piecewise_insert]
      refine ih.trans (bruhatLE_update cs (h a) ?_)
      rw [← Finset.piecewise_eq_of_notMem s w u ha, update_eq_self]

end CoxeterSystem
