/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.Distribution.Convergence
public import TauCeti.Probability.FreeProbability.Variables

/-!
# A criterion for asymptotic freeness

Let `a t i`, `i : ι`, be families in algebras `A t` with linear functionals `φ t`, and let `b` be a
freely independent family in an algebra with a unital functional `ψ`. The joint moments of `b` are
determined by the moments of its members through the vanishing of `ψ` on alternating products of
centred elements. This file proves the corresponding criterion for limits: the family `a t`
converges in moments to `b` if the moments of each `a t i` converge to those of `b i` and `φ t`
tends to zero on every alternating product of the centred powers `a t i ^ k - φ t (a t i ^ k)`.

For an alternating word of powers, uncentring the factors one at a time changes the value by words
with fewer factors, so convergence follows by induction on the number of factors. In a word which is
not alternating two neighbouring powers merge.

## Main results

* `TauCeti.IsFreelyIndependentElements.tendstoInMoments`: the criterion.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Cambridge University
  Press, 2006, Lecture 5.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.4.
-/

public section

open Filter Topology

namespace TauCeti

variable {R T ι : Type*} [CommRing R]

/-- The product of the powers of a family prescribed by a word of labels and exponents. -/
private def powerWord {A : Type*} [Monoid A] (a : ι → A) (w : List (ι × ℕ)) : A :=
  (w.map fun x ↦ a x.1 ^ x.2).prod

/-- The product of the centred powers of a family prescribed by a word of labels and exponents. -/
private def centredWord {A : Type*} [Ring A] [Algebra R A] (φ : A →ₗ[R] R) (a : ι → A)
    (w : List (ι × ℕ)) : A :=
  (w.map fun x ↦ a x.1 ^ x.2 - algebraMap R A (φ (a x.1 ^ x.2))).prod

private theorem powerWord_append {A : Type*} [Monoid A] (a : ι → A) (u v : List (ι × ℕ)) :
    powerWord a (u ++ v) = powerWord a u * powerWord a v := by
  simp [powerWord]

/-- A word of powers is the product of the word of labels it spells. -/
private theorem powerWord_eq_prod_map_flatMap {A : Type*} [Monoid A] (a : ι → A)
    (w : List (ι × ℕ)) :
    powerWord a w = ((w.flatMap fun x ↦ List.replicate x.2 x.1).map a).prod := by
  induction w with
  | nil => rfl
  | cons x w ih => simpa [powerWord] using congr(a x.1 ^ x.2 * $ih)

/-- Adjacent powers with the same label merge, so that every word of powers spells the same word of
labels as an alternating one which is not longer. -/
private theorem exists_isChain_flatMap_replicate_eq (w : List (ι × ℕ)) : ∃ w' : List (ι × ℕ),
    w'.length ≤ w.length ∧ (w'.map Prod.fst).IsChain (· ≠ ·) ∧
      (w.flatMap fun x ↦ List.replicate x.2 x.1) = w'.flatMap fun x ↦ List.replicate x.2 x.1 := by
  induction w with
  | nil => exact ⟨[], le_rfl, by simp, rfl⟩
  | cons x w ih =>
    obtain ⟨w', hlen, hchain, heq⟩ := ih
    rcases w' with _ | ⟨y, v⟩
    · exact ⟨[x], by simp, by simp, by simp [heq]⟩
    by_cases hxy : x.1 = y.1
    · exact ⟨(y.1, x.2 + y.2) :: v, by simpa using hlen.trans (Nat.le_succ _),
        by simpa using hchain, by simp [heq, hxy, ← List.append_assoc]⟩
    · exact ⟨x :: y :: v, by simpa using hlen, by simpa [hxy] using hchain, by simp [heq]⟩

variable {A : T → Type*} {B : Type*} [∀ t, Ring (A t)] [∀ t, Algebra R (A t)] [Ring B] [Algebra R B]
  {φ : (t : T) → A t →ₗ[R] R} {a : (t : T) → ι → A t} {l : Filter T}
  {ψ : B →ₗ[R] R} {b : ι → B}

/-- Moving a letter from the centred to the uncentred part of a mixed word adds a multiple of the
word without that letter. -/
private theorem apply_powerWord_mul_centredWord_cons (φ : B →ₗ[R] R) (b : ι → B)
    (u : List (ι × ℕ)) (x : ι × ℕ) (v : List (ι × ℕ)) :
    φ (powerWord b (u ++ [x]) * centredWord φ b v) = φ (powerWord b u * centredWord φ b (x :: v)) +
      φ (b x.1 ^ x.2) * φ (powerWord b u * centredWord φ b v) := by
  simp only [powerWord_append, centredWord, List.map_cons, List.prod_cons, sub_mul, mul_sub,
    map_sub]
  rw [← Algebra.smul_def, mul_smul_comm, map_smul, smul_eq_mul, sub_add_cancel]
  simp [powerWord, mul_assoc]

/-- Alternating words in the centred powers of a free family have expectation zero. -/
private theorem IsFreelyIndependentElements.apply_centredWord_eq_zero
    (hb : IsFreelyIndependentElements ψ b) (hψ : ψ 1 = 1) {w : List (ι × ℕ)} (hw : w ≠ [])
    (hchain : (w.map Prod.fst).IsChain (· ≠ ·)) : ψ (centredWord ψ b w) = 0 := by
  have h := isFreelyIndependentElements_iff_polynomial.1 hb
    (w.map fun x ↦ (x.1, Polynomial.X ^ x.2 - Polynomial.C (ψ (b x.1 ^ x.2)))) (by simpa using hw)
    (by simpa [Function.comp_def] using hchain)
    (by simp [Algebra.algebraMap_eq_smul_one, hψ])
  simpa [centredWord, Function.comp_def] using h

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- Convergence of the mixed words `powerWord u * centredWord v` passes from the split `(u, x :: v)`
to the split `(u ++ [x], v)`, and conversely, once it is known for `(u, v)`. -/
private theorem tendsto_powerWord_mul_centredWord_cons_iff
    (hpow : ∀ i k, Tendsto (fun t ↦ φ t (a t i ^ k)) l (𝓝 (ψ (b i ^ k))))
    {u v : List (ι × ℕ)} (x : ι × ℕ)
    (h : Tendsto (fun t ↦ φ t (powerWord (a t) u * centredWord (φ t) (a t) v)) l
      (𝓝 (ψ (powerWord b u * centredWord ψ b v)))) :
    Tendsto (fun t ↦ φ t (powerWord (a t) u * centredWord (φ t) (a t) (x :: v))) l
        (𝓝 (ψ (powerWord b u * centredWord ψ b (x :: v)))) ↔
      Tendsto (fun t ↦ φ t (powerWord (a t) (u ++ [x]) * centredWord (φ t) (a t) v)) l
        (𝓝 (ψ (powerWord b (u ++ [x]) * centredWord ψ b v))) := by
  have hx := (hpow x.1 x.2).mul h
  simp only [apply_powerWord_mul_centredWord_cons]
  refine ⟨fun h' ↦ h'.add hx, fun h' ↦ ?_⟩
  simpa only [add_sub_cancel_right] using h'.sub hx

/-- If all shorter words of powers converge, so do all shorter mixed words. -/
private theorem tendsto_powerWord_mul_centredWord
    (hpow : ∀ i k, Tendsto (fun t ↦ φ t (a t i ^ k)) l (𝓝 (ψ (b i ^ k)))) {m : ℕ}
    (hm : ∀ w : List (ι × ℕ), w.length ≤ m →
      Tendsto (fun t ↦ φ t (powerWord (a t) w)) l (𝓝 (ψ (powerWord b w))))
    (u v : List (ι × ℕ)) (huv : u.length + v.length ≤ m) :
    Tendsto (fun t ↦ φ t (powerWord (a t) u * centredWord (φ t) (a t) v)) l
      (𝓝 (ψ (powerWord b u * centredWord ψ b v))) := by
  induction v generalizing u with
  | nil => simpa [centredWord] using hm u (by simpa using huv)
  | cons x v ih =>
    rw [List.length_cons] at huv
    refine (tendsto_powerWord_mul_centredWord_cons_iff hpow x (ih u (by omega))).2
      (ih (u ++ [x]) ?_)
    rw [List.length_append, List.length_singleton]
    omega

/-- All words of powers converge, by induction on the length. -/
private theorem tendsto_powerWord (hb : IsFreelyIndependentElements ψ b) (hψ : ψ 1 = 1)
    (hφ : Tendsto (fun t ↦ φ t 1) l (𝓝 1))
    (hpow : ∀ i k, Tendsto (fun t ↦ φ t (a t i ^ k)) l (𝓝 (ψ (b i ^ k))))
    (hcentred : ∀ w : List (ι × ℕ), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
      Tendsto (fun t ↦ φ t (centredWord (φ t) (a t) w)) l (𝓝 0)) (m : ℕ) :
    ∀ w : List (ι × ℕ), w.length ≤ m →
      Tendsto (fun t ↦ φ t (powerWord (a t) w)) l (𝓝 (ψ (powerWord b w))) := by
  induction m with
  | zero =>
    intro w hw
    simpa [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw), powerWord, hψ] using hφ
  | succ m ih =>
    intro w hw
    obtain ⟨w', hlen, hchain, heq⟩ := exists_isChain_flatMap_replicate_eq w
    simp only [powerWord_eq_prod_map_flatMap, heq]
    simp only [← powerWord_eq_prod_map_flatMap]
    by_cases hm : w'.length ≤ m
    · exact ih w' hm
    have hne : w' ≠ [] := by
      rintro rfl
      simp at hm
    -- Move the letters of `w'` one by one from the centred to the uncentred part of the word.
    have key (u v : List (ι × ℕ)) (huv : u ++ v = w') :
        Tendsto (fun t ↦ φ t (powerWord (a t) u * centredWord (φ t) (a t) v)) l
          (𝓝 (ψ (powerWord b u * centredWord ψ b v))) := by
      induction u using List.reverseRecOn generalizing v with
      | nil =>
        obtain rfl : v = w' := huv
        simpa [powerWord, hb.apply_centredWord_eq_zero hψ hne hchain] using hcentred v hne hchain
      | append_singleton u x ihu =>
        have hsplit : u ++ x :: v = w' := by rw [← huv, List.append_cons]
        refine (tendsto_powerWord_mul_centredWord_cons_iff hpow x
          (tendsto_powerWord_mul_centredWord hpow ih u v ?_)).1 (ihu (x :: v) hsplit)
        have := congr(List.length $hsplit)
        rw [List.length_append, List.length_cons] at this
        omega
    simpa [centredWord] using key w' [] (List.append_nil w')

/-- **A criterion for asymptotic freeness.** Let `b` be a freely independent family for a unital
functional `ψ`. Families `a t` converge in moments to `b` if the moments of every single `a t i`
converge to those of `b i`, and the functionals `φ t` tend to zero on every alternating product of
centred powers of the `a t i`. The normalization `φ t 1 → 1` is the zeroth moment of any `a t i`; it
is a separate hypothesis only because `ι` may be empty. -/
theorem IsFreelyIndependentElements.tendstoInMoments (hb : IsFreelyIndependentElements ψ b)
    (hψ : ψ 1 = 1) (hφ : Tendsto (fun t ↦ φ t 1) l (𝓝 1))
    (hpow : ∀ i k, Tendsto (fun t ↦ φ t (a t i ^ k)) l (𝓝 (ψ (b i ^ k))))
    (hcentred : ∀ w : List (ι × ℕ), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
      Tendsto (fun t ↦ φ t (w.map fun x ↦
        a t x.1 ^ x.2 - algebraMap R (A t) (φ t (a t x.1 ^ x.2))).prod) l (𝓝 0)) :
    TendstoInMoments φ a l ψ b := by
  refine tendstoInMoments_iff.2 fun w ↦ ?_
  simpa [powerWord, Function.comp_def] using
    tendsto_powerWord hb hψ hφ hpow hcentred w.length (w.map fun i ↦ (i, 1)) (by simp)

end TauCeti
