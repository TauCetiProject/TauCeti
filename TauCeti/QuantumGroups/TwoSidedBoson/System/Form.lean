/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.Form
public import TauCeti.QuantumGroups.TwoSidedBoson.System.Classes

import TauCeti.RingTheory.Ideal.Operations.LinearMap
import TauCeti.RingTheory.LocalRing.LeadingZPow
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

All results use the condition on the parameters, and all except the first the adjointness. Unless
something else is said, the others also assume that `φ u u` and the `cᵢ` are in the image of `A`.

* `TauCeti.BosonSystem.lattice_le_span_dividedLeft`: the lattices are spanned by the divided powers
  `l^(n) z` of vectors `z` of the lattices with `L z = 0`.
* `TauCeti.BosonSystem.apply_mem_coeSubmodule`, `TauCeti.BosonSystem.apply_mem_coeSubmodule_left`:
  `φ` maps `L_β × J L_β` and `J L_β × L_β` into the image of `J`, for every ideal `J` of `A`. For
  `J = A` this is the integrality of `φ`.
* `TauCeti.BosonSystem.apply_F_sub_mul_apply_E_mem`: `φ (Fᵢ x) y ≡ cᵢ φ x (Eᵢ y)` modulo `𝔪`.
* `TauCeti.BosonSystem.apply_mem_of_sub_notMem`: members `x`, `y` of the classes of one degree have
  `φ x y ≡ 0` modulo `𝔪` if they are not congruent modulo `𝔪`.
* `TauCeti.BosonSystem.apply_sub_one_mem`: they have `φ x y ≡ 1` modulo `𝔪` if they are congruent,
  provided that `φ u u` and the `cᵢ` are congruent to `1` modulo `𝔪`.
* `TauCeti.BosonSystem.apply_eq_zero_of_ne`: the lattices of different degrees are orthogonal,
  without a condition on `φ u u` and the `cᵢ`.
* `TauCeti.BosonSystem.apply_mem_coeSubmodule_of_mem_iSup`: `φ` is integral on the sum of the
  lattices of all degrees.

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

/-- The norms of the divided powers are congruent to `1` modulo the maximal ideal. -/
private theorem prod_inv_sub_one_mem {p : K}
    (hp : p ∈ IsLocalization.coeSubmodule K (maximalIdeal A)) (n : ℕ) :
    ∏ s ∈ range n, (∑ k ∈ range (s + 1), p ^ (2 * k))⁻¹ - 1 ∈
      IsLocalization.coeSubmodule K (maximalIdeal A) := by
  have h1 : algebraMap A K 1 ≠ 0 := by simp
  obtain ⟨t, ht, rfl⟩ := (IsLocalization.mem_coeSubmodule K _).1 hp
  rw [← hasLeadingZPow_zero_iff_sub_one_mem h1]
  have h := HasLeadingZPow.prod h1 (range n) (d := fun _ => 0)
    (x := fun s => (∑ k ∈ range (s + 1), algebraMap A K t ^ (2 * k))⁻¹) fun s _ => ?_
  · simpa using h
  have h2 : HasLeadingZPow (1 : A) 0 (∑ k ∈ range (s + 1), algebraMap A K t ^ (2 * k)) := by
    rw [hasLeadingZPow_zero_iff_sub_one_mem h1, IsLocalization.mem_coeSubmodule]
    refine ⟨∑ k ∈ range s, t ^ (2 * (k + 1)), sum_mem fun k _ =>
      Ideal.pow_mem_of_mem _ ht _ (by omega), ?_⟩
    simp [sum_range_succ']
  simpa using h2.inv

variable [Module A V] [IsScalarTower A K V]
  (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
include hpA

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`, which
acts on `V` through `K`. Then every vector of the lattice of degree `β` is an `A`-combination of
divided powers `l^(n) z` for the index `i`, where `z` is a vector of the lattice of degree
`β - n αᵢ` with `L z = 0`. -/
theorem lattice_le_span_dividedLeft (i : I) (β : I →₀ ℕ) :
    S.lattice A β ≤ Submodule.span A {x | ∃ (n : ℕ) (δ : I →₀ ℕ) (z : V), β = δ + single i n ∧
      z ∈ S.lattice A δ ∧ (S.boson i).removeLeft z = 0 ∧ x = (S.boson i).dividedLeft n z} := by
  obtain ⟨n, hn⟩ : ∃ n, β i = n := ⟨_, rfl⟩
  induction n generalizing β with
  | zero =>
    intro x hx
    have hL := S.removeLeft_pow (i := i) (mem_piece_of_mem_lattice hx)
    rw [hn, zero_add, pow_one] at hL
    exact Submodule.subset_span ⟨0, β, x, by simp, hx, hL, by simp⟩
  | succ n ih =>
    obtain ⟨γ, rfl⟩ : ∃ γ, β = γ + single i 1 := ⟨β - single i 1,
      (Finsupp.sub_add_single_one_cancel (by omega)).symm⟩
    intro x hx
    have hE := E_mem_lattice hpA i hx
    rw [← sub_add_cancel x (S.F i (S.E i x))]
    refine add_mem (Submodule.subset_span ⟨0, _, _, by simp,
      sub_mem hx (apply_mem_contentWordLattice i hE), (S.isStringOperators i).removeLeft_sub x,
      by simp⟩) ?_
    have h1 := Submodule.mem_map_of_mem (f := (S.F i).restrictScalars A)
      (ih γ (by simpa using hn) hE)
    rw [LinearMap.restrictScalars_apply, Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨n, δ, z, rfl, hz, hLz, rfl⟩, rfl⟩
    exact ⟨n + 1, δ, z, by rw [single_add, add_assoc], hz, hLz, by
      rw [LinearMap.restrictScalars_apply, (S.isStringOperators i).F_dividedLeft n z hLz]⟩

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
/-- The values of the form on divided powers of vectors killed by `Lᵢ`, with a factor `r` that is
congruent to `1` modulo the maximal ideal. -/
private theorem apply_dividedLeft {i : I} {z w : V} (hLz : (S.boson i).removeLeft z = 0)
    (hLw : (S.boson i).removeLeft w = 0) (n k : ℕ) :
    ∃ r : K, r - 1 ∈ IsLocalization.coeSubmodule K (maximalIdeal A) ∧
      φ ((S.boson i).dividedLeft n z) ((S.boson i).dividedLeft k w) =
        if n = k then c i ^ n * r * φ z w else 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨1, by simp, by simp⟩
  have hq := (S.isStringOperators i).isGenericQuantumParameter hLz hz0
  exact ⟨_, prod_inv_sub_one_mem (hpA i) n,
    apply_dividedLeft_dividedLeft (hl i) (hr i) hLz hLw hq.sub_inv_ne_zero n k⟩

/-- **The lattices of different degrees are orthogonal.** Let every parameter be the image of an
element of the maximal ideal of the local ring `A`, which acts on `V` through `K`, and let left
multiplication and `cᵢ` times left removal be adjoint to each other for `φ`, on both sides, at every
index `i`. Then `φ x y = 0` for `x`, `y` in the lattices of different degrees. -/
theorem apply_eq_zero_of_ne {β γ : I →₀ ℕ} (hβγ : β ≠ γ) {x y : V} (hx : x ∈ S.lattice A β)
    (hy : y ∈ S.lattice A γ) : φ x y = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, β.degree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing β γ x y with
  | _ n ih =>
  have hle : S.lattice A β ≤ (⊥ : Submodule A K).comap ((φ.flip y).restrictScalars A) := by
    refine contentWordLattice_le_iff.2 fun w hw => ?_
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.flip_apply]
    rcases isOperatorWord_iff_eq_or_exists.1 hw with ⟨rfl, rfl⟩ | ⟨i, δ, v, rfl, hv, rfl⟩
    · have hle' : S.lattice A γ ≤ (⊥ : Submodule A K).comap ((φ S.u).restrictScalars A) := by
        refine contentWordLattice_le_iff.2 fun w' hw' => ?_
        rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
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
      simpa using hle' hy
    · refine apply_mem_of_forall_dividedLeft hpA (φ.comp (S.F i)) ⊥ i _ _
        (fun n k δ' ε z w hδ hγ hz hw hLz hLw => ?_) hv.mem_contentWordLattice hy
      rw [LinearMap.comp_apply, (S.isStringOperators i).F_dividedLeft n z hLz]
      obtain ⟨r, -, h⟩ := apply_dividedLeft hpA hl hr hLz hLw (n + 1) k
      rw [h]
      split_ifs with hnk
      · subst hnk
        have hne : δ' ≠ ε := by
          rintro rfl
          exact hβγ (by rw [hδ, hγ, add_assoc, ← single_add])
        rw [ih δ'.degree (by simp [← hn, hδ]) hne hz hw rfl, mul_zero]
        exact zero_mem _
      · exact zero_mem _
  simpa using hle hx

variable (hu : φ S.u S.u ∈ (algebraMap A K).range) (hc : ∀ i, c i ∈ (algebraMap A K).range)
include hu hc

/-- The form is integral on the lattices. This is the case `J = A` of `apply_mem_coeSubmodule`. -/
private theorem apply_mem_one {β : I →₀ ℕ} {x y : V} (hx : x ∈ S.lattice A β)
    (hy : y ∈ S.lattice A β) : φ x y ∈ (1 : Submodule A K) := by
  obtain ⟨n, hn⟩ : ∃ n, β.degree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing β x y with
  | _ n ih =>
  have hle : S.lattice A β ≤ (1 : Submodule A K).comap ((φ.flip y).restrictScalars A) := by
    refine contentWordLattice_le_iff.2 fun w hw => ?_
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.flip_apply]
    rcases isOperatorWord_iff_eq_or_exists.1 hw with ⟨rfl, rfl⟩ | ⟨i, γ, v, rfl, hv, rfl⟩
    · rw [lattice, contentWordLattice_zero] at hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ a (Submodule.mem_one.2 hu)
    · refine apply_mem_of_forall_dividedLeft hpA (φ.comp (S.F i)) 1 i _ _
        (fun n k δ ε z w hγ hβ hz hw hLz hLw => ?_) hv.mem_contentWordLattice hy
      rw [LinearMap.comp_apply, (S.isStringOperators i).F_dividedLeft n z hLz]
      obtain ⟨r, hr1, h⟩ := apply_dividedLeft hpA hl hr hLz hLw (n + 1) k
      rw [h]
      split_ifs with hnk
      · subst hnk
        obtain rfl : δ = ε := by
          rw [hγ, add_assoc, ← single_add] at hβ
          exact add_right_cancel hβ
        obtain ⟨a, -, ha⟩ := (IsLocalization.mem_coeSubmodule K _).1 hr1
        have hr : r ∈ (algebraMap A K).range := ⟨a + 1, by simp [ha]⟩
        have hz1 := Submodule.mem_one.1 (ih δ.degree (by simp [← hn, hγ]) hz hw rfl)
        exact Submodule.mem_one.2 (mul_mem (mul_mem (pow_mem (hc i) _) hr) hz1)
      · exact zero_mem _
  simpa using hle hx

/-- **The form is integral on the lattices.** Let every parameter be the image of an element of the
maximal ideal of the local ring `A`, which acts on `V` through `K`, let left multiplication and `cᵢ`
times left removal be adjoint to each other for `φ`, on both sides, at every index `i`, and let
`φ u u` and the `cᵢ` be in the image of `A`. Then `φ` maps `L_β × L_β` into the image of `A`, and
more generally `L_β × J L_β` into the image of `J`, for every ideal `J` of `A`. -/
theorem apply_mem_coeSubmodule {J : Ideal A} {β : I →₀ ℕ} {x y : V}
    (hx : x ∈ S.lattice A β) (hy : y ∈ J • S.lattice A β) :
    φ x y ∈ IsLocalization.coeSubmodule K J := by
  have h := Submodule.map_mem_smul (g := φ x)
    (fun _ hy => apply_mem_one hpA hl hr hu hc hx hy) hy
  rwa [← IsLocalization.coeSubmodule_mul_eq_smul, mul_one] at h

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`, which
acts on `V` through `K`, let left multiplication and `cᵢ` times left removal be adjoint to each
other for `φ`, on both sides, at every index `i`, and let `φ u u` and the `cᵢ` be in the image of
`A`. Then `φ` maps `J L_β × L_β` into the image of `J`, for every ideal `J` of `A`. -/
theorem apply_mem_coeSubmodule_left {J : Ideal A} {β : I →₀ ℕ} {x y : V}
    (hx : x ∈ J • S.lattice A β) (hy : y ∈ S.lattice A β) :
    φ x y ∈ IsLocalization.coeSubmodule K J := by
  have h := Submodule.map_mem_smul (g := φ.flip y) (L' := (1 : Submodule A K))
    (fun x hx => by simpa using apply_mem_one hpA hl hr hu hc hx hy) hx
  rwa [← IsLocalization.coeSubmodule_mul_eq_smul, mul_one, LinearMap.flip_apply] at h

/-- **The form is integral on the sum `L = ⨆ β, L_β` of the lattices.** Let every parameter be the
image of an element of the maximal ideal of the local ring `A`, which acts on `V` through `K`, let
left multiplication and `cᵢ` times left removal be adjoint to each other for `φ`, on both sides, at
every index `i`, and let `φ u u` and the `cᵢ` be in the image of `A`. Then `φ` maps `L × J L` into
the image of `J`, for every ideal `J` of `A`. -/
theorem apply_mem_coeSubmodule_of_mem_iSup {J : Ideal A} {x y : V}
    (hx : x ∈ ⨆ β, S.lattice A β) (hy : y ∈ J • ⨆ β, S.lattice A β) :
    φ x y ∈ IsLocalization.coeSubmodule K J := by
  have key (y : V) (hy : y ∈ ⨆ β, S.lattice A β) : φ x y ∈ (1 : Submodule A K) := by
    induction hx using Submodule.iSup_induction' with
    | zero => simp only [map_zero, LinearMap.zero_apply, zero_mem]
    | add x x' _ _ h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
    | mem β x hx =>
      induction hy using Submodule.iSup_induction' with
      | zero => simp only [map_zero, zero_mem]
      | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
      | mem γ y hy =>
        rcases eq_or_ne β γ with rfl | h
        · exact apply_mem_one hpA hl hr hu hc hx hy
        · rw [apply_eq_zero_of_ne hpA hl hr h hx hy]
          exact zero_mem _
  have h := Submodule.map_mem_smul (g := φ x) key hy
  rwa [← IsLocalization.coeSubmodule_mul_eq_smul, mul_one] at h

/-- **`Fᵢ` and `cᵢ Eᵢ` are adjoint modulo the maximal ideal.** Let every parameter be the image of
an element of the maximal ideal `𝔪` of the local ring `A`, which acts on `V` through `K`, let left
multiplication and `cᵢ` times left removal be adjoint to each other for `φ`, on both sides, at every
index `i`, and let `φ u u` and the `cᵢ` be in the image of `A`. If `x` is in the lattice of degree
`β` and `y` in that of degree `β + αᵢ`, then `φ (Fᵢ x) y ≡ cᵢ φ x (Eᵢ y)` modulo `𝔪`. -/
theorem apply_F_sub_mul_apply_E_mem {β : I →₀ ℕ} {i : I} {x y : V} (hx : x ∈ S.lattice A β)
    (hy : y ∈ S.lattice A (β + single i 1)) :
    φ (S.F i x) y - c i * φ x (S.E i y) ∈ IsLocalization.coeSubmodule K (maximalIdeal A) := by
  have h := apply_mem_of_forall_dividedLeft hpA (φ.comp (S.F i) - c i • φ.compl₂ (S.E i))
    (IsLocalization.coeSubmodule K (maximalIdeal A)) i _ _
    (fun n k δ ε z w hβ hγ hz hw hLz hLw => ?_) hx hy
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
    obtain rfl : δ = ε := by
      rw [hβ, add_assoc, ← single_add] at hγ
      exact add_right_cancel hγ
    have hzw := Submodule.mem_one.1 (apply_mem_one hpA hl hr hu hc hz hw)
    have hcz : c i ^ (n + 1) * φ z w ∈ (1 : Submodule A K) :=
      Submodule.mem_one.2 (mul_mem (pow_mem (hc i) (n + 1)) hzw)
    have h3 := Submodule.mul_mem_mul (sub_mem hr1 hr2) hcz
    rw [mul_one] at h3
    rw [ite_eq_left rfl, ite_eq_left rfl]
    convert h3 using 1
    ring
  · simp [hnk]

/-- The form is constant on classes, modulo the maximal ideal. -/
private theorem apply_sub_apply_mem {β : I →₀ ℕ} {x x' y y' : V} (hx' : x' ∈ S.lattice A β)
    (hy : y ∈ S.lattice A β) (hxx' : x - x' ∈ maximalIdeal A • S.lattice A β)
    (hyy' : y - y' ∈ maximalIdeal A • S.lattice A β) :
    φ x y - φ x' y' ∈ IsLocalization.coeSubmodule K (maximalIdeal A) := by
  have h1 := apply_mem_coeSubmodule_left hpA hl hr hu hc hxx' hy
  have h2 := apply_mem_coeSubmodule hpA hl hr hu hc hx' hyy'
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
  have h1 := apply_sub_apply_mem hpA hl hr hu hc hw.mem_contentWordLattice
    (mem_contentWordLattice_of_mem_contentWordClasses hy) h (y' := y) (by simp)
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
    have h1 := apply_F_sub_mul_apply_E_mem hpA hl hr hu hc hv.mem_contentWordLattice
      (mem_contentWordLattice_of_mem_contentWordClasses hy)
    suffices h2 : φ v (S.E i y) ∈ IsLocalization.coeSubmodule K (maximalIdeal A) by
      have hci : c i ∈ (1 : Submodule A K) := Submodule.mem_one.2 (hc i)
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
`φ u u` and the `cᵢ` be congruent to `1` modulo `𝔪`. If the members `x`, `y` of the classes of the
same degree are congruent modulo `𝔪`, then `φ x y ≡ 1` modulo `𝔪`. -/
theorem apply_sub_one_mem (hu : φ S.u S.u - 1 ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
    (hc : ∀ i, c i - 1 ∈ IsLocalization.coeSubmodule K (maximalIdeal A)) {β : I →₀ ℕ} {x y : V}
    (hx : x ∈ S.classes A β) (hxy : x - y ∈ maximalIdeal A • S.lattice A β) :
    φ x y - 1 ∈ IsLocalization.coeSubmodule K (maximalIdeal A) := by
  have hrange {r : K} (hr : r - 1 ∈ IsLocalization.coeSubmodule K (maximalIdeal A)) :
      r ∈ (algebraMap A K).range := by
    obtain ⟨a, -, ha⟩ := (IsLocalization.mem_coeSubmodule K _).1 hr
    exact ⟨a + 1, by simp [ha]⟩
  have hu' := hrange hu
  have hc' (i : I) := hrange (hc i)
  obtain ⟨w, hw, h⟩ := mem_contentWordClasses.1 hx
  have hy : y ∈ S.lattice A β := by
    simpa using sub_mem (mem_contentWordLattice_of_mem_contentWordClasses hx)
      (Submodule.smul_le_right hxy)
  have h1 := apply_sub_apply_mem hpA hl hr hu' hc' hw.mem_contentWordLattice hy h
    (y' := w) (by simpa using sub_mem h hxy)
  suffices h2 : φ w w - 1 ∈ IsLocalization.coeSubmodule K (maximalIdeal A) by
    simpa using add_mem h1 h2
  clear h1 h hxy hx hy
  induction hw with
  | nil => exact hu
  | @cons i β v hv ih =>
    have h1 := apply_F_sub_mul_apply_E_mem hpA hl hr hu' hc' hv.mem_contentWordLattice
      (hv.cons i).mem_contentWordLattice
    rw [E_F_eq_self] at h1
    have hv1 : φ v v ∈ (1 : Submodule A K) := Submodule.mem_one.2 (hrange ih)
    have h2 := Submodule.mul_mem_mul (hc i) hv1
    rw [mul_one] at h2
    convert add_mem h1 (add_mem h2 ih) using 1
    ring

end BosonSystem

end TauCeti
