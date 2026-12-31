/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.Form
public import TauCeti.QuantumGroups.TwoSidedBoson.System.Classes

import TauCeti.QuantumGroups.QuantumInteger.LeadingTerm
import TauCeti.RingTheory.Ideal.Operations.LinearMap
import TauCeti.RingTheory.Localization.Submodule

/-!
# The classes of a two-sided boson system are orthonormal

Let `S` be a `TauCeti.BosonSystem` on a vector space `V` over a field `K`, and let `A` be a
commutative local ring that acts on `V` through an algebra structure on `K`, with maximal ideal `𝔪`
such that every parameter of `S` is the image of an element of `𝔪`. Let `φ` be a bilinear form for
which, at every index `i`, left multiplication and `cᵢ` times left removal are adjoint to each
other, on both sides, for constants `cᵢ`. On Lusztig's half algebra Kashiwara's form is such a form
with `cᵢ = 1`, and Lusztig's form is one with `cᵢ = (1 - pᵢ²)⁻¹`.

If `φ u u` and the `cᵢ` are in the image of `A`, then `φ` maps `L_β × L_β` into the image of `A`,
`Fᵢ` and `cᵢ Eᵢ` are adjoint modulo `𝔪`, and different classes are orthogonal modulo `𝔪`. If `φ u u`
and the `cᵢ` are congruent to `1` modulo `𝔪`, then the classes are orthonormal modulo `𝔪`.

## Main results

All results use the condition on the parameters and the adjointness. Unless something else is said,
they also assume that `φ u u` and the `cᵢ` are in the image of `A`.

* `TauCeti.BosonSystem.apply_eq_zero_of_ne`: the lattices of different degrees are orthogonal,
  without a condition on `φ u u` and the `cᵢ`.
* `TauCeti.BosonSystem.apply_mem_coeSubmodule_of_mem_wordLattice`,
  `TauCeti.BosonSystem.apply_mem_coeSubmodule_left_of_mem_wordLattice`: `φ` maps `L × J L` and
  `J L × L` into the image of `J`, for the sum `L` of the lattices of all degrees
  (`TauCeti.wordLattice`) and every ideal `J` of `A`. For `J = A` this is the integrality of `φ`.
* `TauCeti.BosonSystem.apply_mem_coeSubmodule`, `TauCeti.BosonSystem.apply_mem_coeSubmodule_left`:
  the same for the lattices `L_β`, `L_γ` of two degrees.
* `TauCeti.BosonSystem.apply_F_sub_mul_apply_E_mem`,
  `TauCeti.BosonSystem.apply_F_sub_mul_apply_E_mem_of_mem_wordLattice`:
  `φ (Fᵢ x) y ≡ cᵢ φ x (Eᵢ y)` modulo `𝔪`, for `x` and `y` in the lattices of two degrees, and
  for `x` and `y` in `L`.
* `TauCeti.BosonSystem.apply_sub_apply_mem_of_sub_mem`: modulo the image of an ideal `J`, the form
  depends only on the classes of `x` and `y` in `L` modulo `J L`.
* `TauCeti.BosonSystem.apply_mem_of_sub_notMem`: members `x`, `y` of the classes of one degree have
  `φ x y ≡ 0` modulo `𝔪` if they are not congruent modulo `𝔪`.
* `TauCeti.BosonSystem.apply_sub_one_mem`: `φ x y ≡ 1` modulo `𝔪` if `x` is a member of a class and
  `y` is congruent to `x` modulo `𝔪 L`, provided that `φ u u` and the `cᵢ` are congruent to `1`
  modulo `𝔪`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §5.
-/

public section

noncomputable section

namespace TauCeti

namespace BosonSystem

open Finset Finsupp _root_.IsLocalRing TwoSidedBoson

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V] {S : BosonSystem I K V}
  {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K]

variable [Module A V] [IsScalarTower A K V]

omit [IsLocalRing A] in
/-- To bound a linear form on a lattice, it is enough to do so on the words. -/
private theorem apply_mem_of_forall_isWord {N : Submodule A K} (f : V →ₗ[K] K) {β : I →₀ ℕ}
    (h : ∀ w, S.IsWord β w → f w ∈ N) {x : V} (hx : x ∈ S.lattice A β) : f x ∈ N := by
  have hle : S.lattice A β ≤ N.comap (f.restrictScalars A) :=
    contentWordLattice_le_iff.2 fun w hw => by
      rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
      exact h w hw
  have h1 := hle hx
  rwa [Submodule.mem_comap, LinearMap.restrictScalars_apply] at h1

omit [IsLocalRing A] in
/-- To bound a `K`-bilinear form on the sum of the lattices, it is enough to do so on the lattices
of any two degrees. -/
private theorem apply_mem_of_forall_lattice (ψ : LinearMap.BilinForm K V) (N : Submodule A K)
    (h : ∀ β γ : I →₀ ℕ, ∀ x ∈ S.lattice A β, ∀ y ∈ S.lattice A γ, ψ x y ∈ N) {x y : V}
    (hx : x ∈ wordLattice A S.F S.u) (hy : y ∈ wordLattice A S.F S.u) : ψ x y ∈ N := by
  have hw (w : List I) :
      (w.map S.F).prod S.u ∈ S.lattice A (w.map fun i => single i 1).sum :=
    (isOperatorWord_iff_exists_list.2 ⟨w, rfl, rfl⟩).mem_contentWordLattice
  rw [wordLattice_def] at hx hy
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span N _ _ (ψ.restrictScalars₁₂ A A) ?_ x y hx hy
  rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩
  exact (h _ _ _ (hw w) _ (hw w') :)

variable (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
include hpA

/-- To bound a `K`-bilinear form on two lattices, it is enough to do so on the divided powers of
vectors killed by `Lᵢ`. -/
private theorem apply_mem_of_forall_dividedLeft (ψ : LinearMap.BilinForm K V) (N : Submodule A K)
    (i : I) (β γ : I →₀ ℕ)
    (h : ∀ (n k : ℕ) (δ ε : I →₀ ℕ) (z w : V), β = δ + single i n → γ = ε + single i k →
      z ∈ S.lattice A δ → w ∈ S.lattice A ε → (S.boson i).removeLeft z = 0 →
      (S.boson i).removeLeft w = 0 →
      ψ ((S.boson i).dividedLeft n z) ((S.boson i).dividedLeft k w) ∈ N)
    {x y : V} (hx : x ∈ S.lattice A β) (hy : y ∈ S.lattice A γ) : ψ x y ∈ N := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span N _ _ (ψ.restrictScalars₁₂ A A) ?_ x y
    (lattice_le_span_dividedLeft hpA i β hx) (lattice_le_span_dividedLeft hpA i γ hy)
  rintro _ ⟨n, δ, z, hβ, hz, hLz, rfl⟩ _ ⟨k, ε, w, hγ, hw, hLw, rfl⟩
  exact h n k δ ε z w hβ hγ hz hw hLz hLw

variable {φ : LinearMap.BilinForm K V} {c : I → K}
  (hl : ∀ i, LinearMap.IsAdjointPair φ φ (S.boson i).mulLeft
    (c i • (S.boson i).removeLeft : Module.End K V))
  (hr : ∀ i, LinearMap.IsAdjointPair φ φ (c i • (S.boson i).removeLeft : Module.End K V)
    (S.boson i).mulLeft)
include hl hr

omit [Module A V] [IsScalarTower A K V] in
/-- The values of the form on divided powers of vectors killed by `Lᵢ`, with the image of an
element `r` that is congruent to `1` modulo the maximal ideal as a factor. -/
private theorem apply_dividedLeft {i : I} {z w : V} (hLz : (S.boson i).removeLeft z = 0)
    (hLw : (S.boson i).removeLeft w = 0) (n k : ℕ) :
    ∃ r : A, r - 1 ∈ maximalIdeal A ∧
      φ ((S.boson i).dividedLeft n z) ((S.boson i).dividedLeft k w) =
        if n = k then c i ^ n * algebraMap A K r * φ z w else 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨1, by simp, by simp⟩
  have hq := (S.isStringOperators i).isGenericQuantumParameter hLz hz0
  obtain ⟨a, ha, h⟩ := (IsLocalization.mem_coeSubmodule K _).1
    (prod_inv_sum_range_pow_two_mul_sub_one_mem (hpA i) n)
  refine ⟨a + 1, by simpa using ha, ?_⟩
  rw [map_add (algebraMap A K), map_one (algebraMap A K), h, sub_add_cancel]
  exact apply_dividedLeft_dividedLeft (hl i) (hr i) hLz hLw hq.sub_inv_ne_zero n k

/-- The step from `v` to `Fᵢ v` in the induction on the degree: to bound `φ (Fᵢ v) y`, it is enough
to bound the values of `φ` on divided powers of vectors killed by `Lᵢ`, which are multiples of
values of `φ` on lattices of lower degrees. -/
private theorem apply_F_mem {N : Submodule A K} {i : I} {β γ : I →₀ ℕ} {v y : V}
    (hv : v ∈ S.lattice A β) (hy : y ∈ S.lattice A γ)
    (h : ∀ (n : ℕ) (δ ε : I →₀ ℕ) (z w : V) (r : A), β = δ + single i n →
      γ = ε + single i (n + 1) → z ∈ S.lattice A δ → w ∈ S.lattice A ε →
      c i ^ (n + 1) * algebraMap A K r * φ z w ∈ N) :
    φ (S.F i v) y ∈ N := by
  have h1 := apply_mem_of_forall_dividedLeft hpA (φ.comp (S.F i)) N i β γ
    (fun n k δ ε z w hβ hγ hz hw hLz hLw => ?_) hv hy
  · rwa [LinearMap.comp_apply] at h1
  rw [LinearMap.comp_apply, (S.isStringOperators i).F_dividedLeft n z hLz]
  obtain ⟨r, -, h2⟩ := apply_dividedLeft hpA hl hr hLz hLw (n + 1) k
  rw [h2]
  split_ifs with hnk
  · subst hnk
    exact h n δ ε z w r hβ hγ hz hw
  · exact zero_mem _

/-- **The lattices of different degrees are orthogonal.** Let every parameter be the image of an
element of the maximal ideal of the local ring `A`, which acts on `V` through `K`, and let left
multiplication and `cᵢ` times left removal be adjoint to each other for `φ`, on both sides, at every
index `i`. Then `φ x y = 0` for `x`, `y` in the lattices of different degrees. -/
theorem apply_eq_zero_of_ne {β γ : I →₀ ℕ} (hβγ : β ≠ γ) {x y : V} (hx : x ∈ S.lattice A β)
    (hy : y ∈ S.lattice A γ) : φ x y = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, β.degree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing β γ x y with
  | _ n ih =>
  suffices h : φ.flip y x ∈ (⊥ : Submodule A K) by simpa using h
  refine apply_mem_of_forall_isWord (φ.flip y) (fun w hw => ?_) hx
  rw [LinearMap.flip_apply]
  rcases isOperatorWord_iff_eq_or_exists.1 hw with ⟨rfl, rfl⟩ | ⟨i, δ, v, rfl, hv, rfl⟩
  · refine apply_mem_of_forall_isWord (φ S.u) (fun w' hw' => ?_) hy
    rcases isOperatorWord_iff_eq_or_exists.1 hw' with ⟨rfl, -⟩ | ⟨i, ε, v, rfl, hv, rfl⟩
    · exact absurd rfl hβγ
    · refine apply_mem_of_forall_dividedLeft hpA (φ.compl₂ (S.F i)) ⊥ i 0 _
        (fun n k δ ε z w h0 _ _ _ hLz hLw => ?_) hw.mem_contentWordLattice
        hv.mem_contentWordLattice
      obtain rfl : n = 0 := by
        have h1 := DFunLike.congr_fun h0 i
        simp only [FunLike.coe_zero, Pi.zero_apply, add_apply, single_eq_same] at h1
        omega
      rw [LinearMap.compl₂_apply, (S.isStringOperators i).F_dividedLeft k w hLw]
      obtain ⟨r, -, h⟩ := apply_dividedLeft hpA hl hr hLz hLw 0 (k + 1)
      rw [h, ite_eq_right (by omega)]
      exact zero_mem _
  · refine apply_F_mem hpA hl hr hv.mem_contentWordLattice hy
      fun n δ' ε z w r hδ hγ hz hw => ?_
    have hne : δ' ≠ ε := by
      rintro rfl
      exact hβγ (by rw [hδ, hγ, add_assoc, ← single_add])
    rw [ih δ'.degree (by simp [← hn, hδ]) hne hz hw rfl, mul_zero]
    exact zero_mem _

variable (hu : φ S.u S.u ∈ (algebraMap A K).range) (hc : ∀ i, c i ∈ (algebraMap A K).range)
include hu hc

/-- The form is integral on the lattices. This is the case `J = A` of `apply_mem_coeSubmodule`. -/
private theorem apply_mem_one {β : I →₀ ℕ} {x y : V} (hx : x ∈ S.lattice A β)
    (hy : y ∈ S.lattice A β) : φ x y ∈ (1 : Submodule A K) := by
  obtain ⟨n, hn⟩ : ∃ n, β.degree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing β x y with
  | _ n ih =>
  suffices h : φ.flip y x ∈ (1 : Submodule A K) by rwa [LinearMap.flip_apply] at h
  refine apply_mem_of_forall_isWord (φ.flip y) (fun w hw => ?_) hx
  rw [LinearMap.flip_apply]
  rcases isOperatorWord_iff_eq_or_exists.1 hw with ⟨rfl, rfl⟩ | ⟨i, γ, v, rfl, hv, rfl⟩
  · rw [lattice, contentWordLattice_zero] at hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a (Submodule.mem_one.2 (RingHom.mem_range.1 hu))
  · refine apply_F_mem hpA hl hr hv.mem_contentWordLattice hy
      fun n δ ε z w r hγ hβ hz hw => ?_
    obtain rfl : δ = ε := by
      rw [hγ, add_assoc, ← single_add] at hβ
      exact add_right_cancel hβ
    have hzw : φ z w ∈ (algebraMap A K).range :=
      RingHom.mem_range.2 (Submodule.mem_one.1 (ih δ.degree (by simp [← hn, hγ]) hz hw rfl))
    exact Submodule.mem_one.2 (RingHom.mem_range.1
      (mul_mem (mul_mem (pow_mem (hc i) _) (RingHom.mem_range_self _ r)) hzw))

/-- The form is integral on the sum of the lattices. This is the case `J = A` of
`apply_mem_coeSubmodule_of_mem_wordLattice`. -/
private theorem apply_mem_one_of_mem_wordLattice {x y : V} (hx : x ∈ wordLattice A S.F S.u)
    (hy : y ∈ wordLattice A S.F S.u) : φ x y ∈ (1 : Submodule A K) := by
  refine apply_mem_of_forall_lattice (S := S) φ 1 (fun β γ x hx y hy => ?_) hx hy
  rcases eq_or_ne β γ with rfl | h
  · exact apply_mem_one hpA hl hr hu hc hx hy
  · rw [apply_eq_zero_of_ne hpA hl hr h hx hy]
    exact zero_mem _

/-- **The form is integral on the sum `L = wordLattice A S.F S.u` of the lattices.** Let every
parameter be the image of an element of the maximal ideal of the local ring `A`, which acts on `V`
through `K`, let left multiplication and `cᵢ` times left removal be adjoint to each other for `φ`,
on both sides, at every index `i`, and let `φ u u` and the `cᵢ` be in the image of `A`. Then `φ`
maps `L × J L` into the image of `J`, for every ideal `J` of `A`. -/
theorem apply_mem_coeSubmodule_of_mem_wordLattice {J : Ideal A} {x y : V}
    (hx : x ∈ wordLattice A S.F S.u) (hy : y ∈ J • wordLattice A S.F S.u) :
    φ x y ∈ IsLocalization.coeSubmodule K J := by
  have h := Submodule.map_mem_smul (g := φ x)
    (fun _ hy => apply_mem_one_of_mem_wordLattice hpA hl hr hu hc hx hy) hy
  rwa [← IsLocalization.coeSubmodule_mul_eq_smul, mul_one] at h

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`, which
acts on `V` through `K`, let left multiplication and `cᵢ` times left removal be adjoint to each
other for `φ`, on both sides, at every index `i`, and let `φ u u` and the `cᵢ` be in the image of
`A`. Then `φ` maps `J L × L` into the image of `J`, for the sum `L = wordLattice A S.F S.u` of the
lattices and every ideal `J` of `A`. -/
theorem apply_mem_coeSubmodule_left_of_mem_wordLattice {J : Ideal A} {x y : V}
    (hx : x ∈ J • wordLattice A S.F S.u) (hy : y ∈ wordLattice A S.F S.u) :
    φ x y ∈ IsLocalization.coeSubmodule K J := by
  have h := Submodule.map_mem_smul (g := φ.flip y) (L' := (1 : Submodule A K))
    (fun x hx => by simpa using apply_mem_one_of_mem_wordLattice hpA hl hr hu hc hx hy) hx
  rwa [← IsLocalization.coeSubmodule_mul_eq_smul, mul_one, LinearMap.flip_apply] at h

/-- **The form is integral on the lattices.** Let every parameter be the image of an element of the
maximal ideal of the local ring `A`, which acts on `V` through `K`, let left multiplication and `cᵢ`
times left removal be adjoint to each other for `φ`, on both sides, at every index `i`, and let
`φ u u` and the `cᵢ` be in the image of `A`. Then `φ` maps `L_β × L_γ` into the image of `A`, and
more generally `L_β × J L_γ` into the image of `J`, for all degrees `β`, `γ` and every ideal `J` of
`A`. -/
theorem apply_mem_coeSubmodule {J : Ideal A} {β γ : I →₀ ℕ} {x y : V}
    (hx : x ∈ S.lattice A β) (hy : y ∈ J • S.lattice A γ) :
    φ x y ∈ IsLocalization.coeSubmodule K J :=
  apply_mem_coeSubmodule_of_mem_wordLattice hpA hl hr hu hc
    (contentWordLattice_le_wordLattice β hx)
    (Submodule.smul_mono le_rfl (contentWordLattice_le_wordLattice γ) hy)

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`, which
acts on `V` through `K`, let left multiplication and `cᵢ` times left removal be adjoint to each
other for `φ`, on both sides, at every index `i`, and let `φ u u` and the `cᵢ` be in the image of
`A`. Then `φ` maps `J L_β × L_γ` into the image of `J`, for all degrees `β`, `γ` and every ideal `J`
of `A`. -/
theorem apply_mem_coeSubmodule_left {J : Ideal A} {β γ : I →₀ ℕ} {x y : V}
    (hx : x ∈ J • S.lattice A β) (hy : y ∈ S.lattice A γ) :
    φ x y ∈ IsLocalization.coeSubmodule K J :=
  apply_mem_coeSubmodule_left_of_mem_wordLattice hpA hl hr hu hc
    (Submodule.smul_mono le_rfl (contentWordLattice_le_wordLattice β) hx)
    (contentWordLattice_le_wordLattice γ hy)

/-- **`Fᵢ` and `cᵢ Eᵢ` are adjoint modulo the maximal ideal.** Let every parameter be the image of
an element of the maximal ideal `𝔪` of the local ring `A`, which acts on `V` through `K`, let left
multiplication and `cᵢ` times left removal be adjoint to each other for `φ`, on both sides, at every
index `i`, and let `φ u u` and the `cᵢ` be in the image of `A`. If `x` and `y` are in the lattices
of any degrees `β` and `γ`, then `φ (Fᵢ x) y ≡ cᵢ φ x (Eᵢ y)` modulo `𝔪`. -/
theorem apply_F_sub_mul_apply_E_mem {β γ : I →₀ ℕ} {i : I} {x y : V} (hx : x ∈ S.lattice A β)
    (hy : y ∈ S.lattice A γ) :
    φ (S.F i x) y - c i * φ x (S.E i y) ∈ IsLocalization.coeSubmodule K (maximalIdeal A) := by
  have h := apply_mem_of_forall_dividedLeft hpA (φ.comp (S.F i) - c i • φ.compl₂ (S.E i))
    (IsLocalization.coeSubmodule K (maximalIdeal A)) i _ _
    (fun n k δ ε z w _ _ hz hw hLz hLw => ?_) hx hy
  · simpa using h
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, (S.isStringOperators i).F_dividedLeft n z hLz, smul_eq_mul]
  obtain ⟨r, hr1, h1⟩ := apply_dividedLeft hpA hl hr hLz hLw (n + 1) k
  rw [h1]
  rcases k with _ | k
  · simp [(S.isStringOperators i).E_eq_zero w hLw]
  obtain ⟨r', hr2, h2⟩ := apply_dividedLeft hpA hl hr hLz hLw n k
  rw [(S.isStringOperators i).E_dividedLeft_succ k w hLw, h2]
  by_cases hnk : n = k
  · subst hnk
    have hzw : φ z w ∈ (algebraMap A K).range :=
      RingHom.mem_range.2 (Submodule.mem_one.1 (apply_mem_one_of_mem_wordLattice hpA hl hr hu hc
        (contentWordLattice_le_wordLattice δ hz) (contentWordLattice_le_wordLattice ε hw)))
    have hcz : c i ^ (n + 1) * φ z w ∈ (1 : Submodule A K) :=
      Submodule.mem_one.2 (RingHom.mem_range.1 (mul_mem (pow_mem (hc i) (n + 1)) hzw))
    have hrr : algebraMap A K r - algebraMap A K r' ∈
        IsLocalization.coeSubmodule K (maximalIdeal A) :=
      (IsLocalization.mem_coeSubmodule K _).2
        ⟨r - r', by simpa using sub_mem hr1 hr2, map_sub _ _ _⟩
    have h3 := Submodule.mul_mem_mul hrr hcz
    rw [mul_one] at h3
    rw [ite_eq_left rfl, ite_eq_left rfl]
    convert h3 using 1
    ring
  · simp [hnk]

/-- **`Fᵢ` and `cᵢ Eᵢ` are adjoint modulo the maximal ideal on the sum
`L = wordLattice A S.F S.u` of the lattices.** Let every parameter be the image of an element of the
maximal ideal `𝔪` of the local ring `A`, which acts on `V` through `K`, let left multiplication and
`cᵢ` times left removal be adjoint to each other for `φ`, on both sides, at every index `i`, and let
`φ u u` and the `cᵢ` be in the image of `A`. If `x` and `y` are in `L`, then
`φ (Fᵢ x) y ≡ cᵢ φ x (Eᵢ y)` modulo `𝔪`. -/
theorem apply_F_sub_mul_apply_E_mem_of_mem_wordLattice {i : I} {x y : V}
    (hx : x ∈ wordLattice A S.F S.u) (hy : y ∈ wordLattice A S.F S.u) :
    φ (S.F i x) y - c i * φ x (S.E i y) ∈ IsLocalization.coeSubmodule K (maximalIdeal A) := by
  have h := apply_mem_of_forall_lattice (S := S) (φ.comp (S.F i) - c i • φ.compl₂ (S.E i))
    (IsLocalization.coeSubmodule K (maximalIdeal A)) (fun β γ x hx y hy => ?_) hx hy
  · simpa using h
  · simpa using apply_F_sub_mul_apply_E_mem (i := i) hpA hl hr hu hc hx hy

/-- **The form is well defined on congruence classes.** Let every parameter be the image of an
element of the maximal ideal of the local ring `A`, which acts on `V` through `K`, let left
multiplication and `cᵢ` times left removal be adjoint to each other for `φ`, on both sides, at every
index `i`, and let `φ u u` and the `cᵢ` be in the image of `A`. Let `L = wordLattice A S.F S.u` be
the sum of the lattices and `J` an ideal of `A`. If `x ≡ x'` and `y ≡ y'` modulo `J L`, with `x'`
and `y` in `L`, then `φ x y ≡ φ x' y'` modulo the image of `J`. Then `x` and `y'` are in `L` too, so
`φ` induces a form on `L / J L` with values in `A / J` if `A` is a subring of `K`. -/
theorem apply_sub_apply_mem_of_sub_mem {J : Ideal A} {x x' y y' : V}
    (hx' : x' ∈ wordLattice A S.F S.u) (hy : y ∈ wordLattice A S.F S.u)
    (hxx' : x - x' ∈ J • wordLattice A S.F S.u) (hyy' : y - y' ∈ J • wordLattice A S.F S.u) :
    φ x y - φ x' y' ∈ IsLocalization.coeSubmodule K J := by
  have h1 := apply_mem_coeSubmodule_left_of_mem_wordLattice hpA hl hr hu hc hxx' hy
  have h2 := apply_mem_coeSubmodule_of_mem_wordLattice hpA hl hr hu hc hx' hyy'
  simpa using add_mem h1 h2

/-- **Different classes are orthogonal.** Let every parameter be the image of an element of the
maximal ideal `𝔪` of the local ring `A`, which acts on `V` through `K`, let left multiplication and
`cᵢ` times left removal be adjoint to each other for `φ`, on both sides, at every index `i`, and let
`φ u u` and the `cᵢ` be in the image of `A`. If the members `x`, `y` of the classes of the same
degree are not congruent modulo `𝔪`, then `φ x y ≡ 0` modulo `𝔪`. -/
theorem apply_mem_of_sub_notMem {β : I →₀ ℕ} {x y : V} (hx : x ∈ S.classes A β)
    (hy : y ∈ S.classes A β) (hxy : x - y ∉ maximalIdeal A • S.lattice A β) :
    φ x y ∈ IsLocalization.coeSubmodule K (maximalIdeal A) := by
  obtain ⟨w, hw, h⟩ := mem_contentWordClasses.1 hx
  have h1 := apply_sub_apply_mem_of_sub_mem hpA hl hr hu hc
    (contentWordLattice_le_wordLattice β hw.mem_contentWordLattice)
    (contentWordLattice_le_wordLattice β (mem_contentWordLattice_of_mem_contentWordClasses hy))
    (Submodule.smul_mono le_rfl (contentWordLattice_le_wordLattice β) h) (y' := y) (by simp)
  replace hxy : w - y ∉ maximalIdeal A • S.lattice A β := fun h2 =>
    hxy (by simpa using add_mem h h2)
  suffices h2 : φ w y ∈ IsLocalization.coeSubmodule K (maximalIdeal A) by
    simpa using add_mem h1 h2
  clear h1 h hx
  induction hw generalizing y with
  | nil =>
    obtain ⟨w, hw, h⟩ := mem_contentWordClasses.1 hy
    rw [isOperatorWord_zero.1 hw] at h
    exact absurd (by simpa using neg_mem h) hxy
  | @cons i β v hv ih =>
    have h1 := apply_F_sub_mul_apply_E_mem (i := i) hpA hl hr hu hc hv.mem_contentWordLattice
      (mem_contentWordLattice_of_mem_contentWordClasses hy)
    suffices h2 : φ v (S.E i y) ∈ IsLocalization.coeSubmodule K (maximalIdeal A) by
      have hci : c i ∈ (1 : Submodule A K) :=
        Submodule.mem_one.2 (RingHom.mem_range.1 (hc i))
      have h3 := Submodule.mul_mem_mul h2 hci
      rw [mul_one, mul_comm] at h3
      simpa using add_mem h1 h3
    rcases E_mem_smul_lattice_or hpA i hy with h | ⟨h, -⟩
    · exact apply_mem_coeSubmodule hpA hl hr hu hc hv.mem_contentWordLattice h
    · refine ih h fun h2 => hxy ?_
      exact (E_sub_mem_iff_F_sub_mem hpA hv.mem_contentWordClasses hy).1 (by simpa using neg_mem h2)

omit hu hc in
/-- **The classes have norm one.** Let every parameter be the image of an element of the maximal
ideal `𝔪` of the local ring `A`, which acts on `V` through `K`, let left multiplication and `cᵢ`
times left removal be adjoint to each other for `φ`, on both sides, at every index `i`, and let
`φ u u` and the `cᵢ` be congruent to `1` modulo `𝔪`. If `x` is a member of the classes of some
degree and `y` is congruent to `x` modulo `𝔪 L`, for the sum `L = wordLattice A S.F S.u` of the
lattices, then `φ x y ≡ 1` modulo `𝔪`. -/
theorem apply_sub_one_mem (hu : φ S.u S.u - 1 ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
    (hc : ∀ i, c i - 1 ∈ IsLocalization.coeSubmodule K (maximalIdeal A)) {β : I →₀ ℕ} {x y : V}
    (hx : x ∈ S.classes A β) (hxy : x - y ∈ maximalIdeal A • wordLattice A S.F S.u) :
    φ x y - 1 ∈ IsLocalization.coeSubmodule K (maximalIdeal A) := by
  have hle : IsLocalization.coeSubmodule K (maximalIdeal A) ≤ 1 :=
    (IsLocalization.coeSubmodule_mono K le_top).trans_eq (IsLocalization.coeSubmodule_top K)
  have h1 : (1 : K) ∈ (1 : Submodule A K) := Submodule.mem_one.2 ⟨1, map_one _⟩
  have hu' : φ S.u S.u ∈ (algebraMap A K).range :=
    RingHom.mem_range.2 (Submodule.mem_one.1 ((Submodule.sub_mem_iff_left _ h1).1 (hle hu)))
  have hc' (i : I) : c i ∈ (algebraMap A K).range :=
    RingHom.mem_range.2 (Submodule.mem_one.1 ((Submodule.sub_mem_iff_left _ h1).1 (hle (hc i))))
  clear h1 hle
  obtain ⟨w, hw, h⟩ := mem_contentWordClasses.1 hx
  replace h := Submodule.smul_mono le_rfl (contentWordLattice_le_wordLattice β) h
  have hy : y ∈ wordLattice A S.F S.u := by
    simpa using sub_mem (contentWordLattice_le_wordLattice β
      (mem_contentWordLattice_of_mem_contentWordClasses hx)) (Submodule.smul_le_right hxy)
  have h1 := apply_sub_apply_mem_of_sub_mem hpA hl hr hu' hc'
    (contentWordLattice_le_wordLattice β hw.mem_contentWordLattice) hy h
    (y' := w) (by simpa using sub_mem h hxy)
  suffices h2 : φ w w - 1 ∈ IsLocalization.coeSubmodule K (maximalIdeal A) by
    simpa using add_mem h1 h2
  clear h1 h hxy hx hy
  induction hw with
  | nil => exact hu
  | @cons i β v hv ih =>
    have h1 := apply_F_sub_mul_apply_E_mem (i := i) hpA hl hr hu' hc' hv.mem_contentWordLattice
      (hv.cons i).mem_contentWordLattice
    rw [E_F_eq_self] at h1
    have hv1 := apply_mem_one hpA hl hr hu' hc' hv.mem_contentWordLattice
      hv.mem_contentWordLattice
    have h2 := Submodule.mul_mem_mul (hc i) hv1
    rw [mul_one] at h2
    convert add_mem h1 (add_mem h2 ih) using 1
    ring

end BosonSystem

end TauCeti
