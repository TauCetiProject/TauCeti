/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Grading

import TauCeti.Data.Finsupp.Order
import TauCeti.QuantumGroups.HalfAlgebra.Serre.RankOne
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Strings
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# The weights of a minimal kernel element in the Serre half

At a generic parameter the comparison from the Serre half to Lusztig's half has homogeneous
kernel because diagonal scalings separate distinct multidegrees. The left and right skew
derivatives lower the multidegree by the corresponding simple root, so they kill a homogeneous
kernel element of least height. The rank-one adjoint strings then force each of its simple
coroot pairings to be nonpositive.

The rank-one argument uses the adjoint strings of I. Heckenberger, *Lusztig isomorphisms for
Drinfel'd doubles of bosonizations of Nichols algebras of diagonal type*, J. Algebra 323 (2010),
Lemmas 4.30–4.31 and 6.5.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti

open _root_.DirectSum Finsupp

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]
  {D : CartanDatum I X Y} {q : K}

local notation "H" => HalfSerre D q
local notation "G" => halfSerreGradedPiece D q

private theorem scale_update_of_mem (j : I) (t : K) {ν : I →₀ ℕ} {x : H} (hx : x ∈ G ν) :
    halfSerreScale D q (Function.update 1 j t) x = t ^ ν j • x := by
  rw [halfSerreScale_of_mem_gradedPiece D q _ hx, Finsupp.prod_eq_single j]
  · simp
  · intro k _ hkj
    simp [Function.update_of_ne hkj]
  · simp

private theorem proj_scale_update (j : I) (t : K) (μ : I →₀ ℕ) (x : H) :
    GradedAlgebra.proj G μ (halfSerreScale D q (Function.update 1 j t) x) =
      t ^ μ j • GradedAlgebra.proj G μ x := by
  induction x using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, smul_add]
  | @homogeneous ν x =>
    rw [scale_update_of_mem j t x.property, map_smul]
    rcases eq_or_ne ν μ with rfl | hν
    · rfl
    · rw [TauCeti.GradedAlgebra.proj_of_mem_ne x.property hν]
      simp

private theorem degree_eq_add_single_of_proj_ne_zero (i : I) (f : H →ₗ[K] H)
    (hgen : ∀ j, IsGenericQuantumParameter (q ^ D.symmetrizer j))
    (hcov : ∀ c x, f (halfSerreScale D q c x) = c i • halfSerreScale D q c (f x))
    {ν μ : I →₀ ℕ} {x : H} (hx : x ∈ G ν)
    (hμ : GradedAlgebra.proj G μ (f x) ≠ 0) : ν = μ + single i 1 := by
  ext j
  let t := q ^ D.symmetrizer j
  have h := congrArg (GradedAlgebra.proj G μ) (hcov (Function.update 1 j t) x)
  rw [scale_update_of_mem j t hx, map_smul, map_smul, map_smul, proj_scale_update, smul_smul] at h
  have hpow := (smul_left_injective K hμ) h
  apply (hgen j).pow_injective
  rcases eq_or_ne j i with rfl | hji
  · simpa [pow_add, mul_comm] using hpow
  · simpa [Function.update_of_ne hji.symm, Finsupp.single_eq_of_ne hji] using hpow

omit [DecidableEq I] in
private theorem exists_mem_gradedPiece_of_covariant (i : I) (f : H →ₗ[K] H)
    (hgen : ∀ j, IsGenericQuantumParameter (q ^ D.symmetrizer j))
    (hcov : ∀ c x, f (halfSerreScale D q c x) = c i • halfSerreScale D q c (f x))
    {ν : I →₀ ℕ} {x : H} (hx : x ∈ G ν) (hn : f x ≠ 0) :
    ∃ μ, ν = μ + single i 1 ∧ f x ∈ G μ := by
  classical
  let d := decompose G (f x)
  have hs : d.support.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h =>
    hn (by simpa [d] using congrArg (decompose G).symm (DFinsupp.support_eq_empty.mp h))
  obtain ⟨μ, hμ⟩ := hs
  have hdegree {κ} (hκ : κ ∈ d.support) : ν = κ + single i 1 :=
    degree_eq_add_single_of_proj_ne_zero i f hgen hcov hx
      ((GradedAlgebra.mem_support_iff _ _ _).mp hκ)
  have hsingle : d.support = {μ} := by
    ext κ
    simp only [Finset.mem_singleton]
    exact ⟨fun hκ => add_right_cancel ((hdegree hκ).symm.trans (hdegree hμ)),
      fun hκ => hκ ▸ hμ⟩
  refine ⟨μ, hdegree hμ, ?_⟩
  rw [← sum_support_decompose G (f x), hsingle, Finset.sum_singleton]
  exact (d μ).property

variable (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

private theorem halfSerreToHalf_sum_component_eq_zero
    (hgen : ∀ j, IsGenericQuantumParameter (q ^ D.symmetrizer j)) {ν : I →₀ ℕ} {s : Finset (I →₀ ℕ)}
    (z : ∀ μ, G μ) (hν : ν ∈ s)
    (hz : halfSerreToHalf D q hfac (∑ μ ∈ s, (z μ : H)) = 0) :
    halfSerreToHalf D q hfac (z ν) = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    by_cases h : s = {ν}
    · simpa [h] using hz
    obtain ⟨μ, hμ, hμν⟩ : ∃ μ ∈ s, μ ≠ ν := by
      by_contra! hn
      exact h (Finset.eq_singleton_iff_unique_mem.mpr ⟨hν, hn⟩)
    obtain ⟨j, hj⟩ : ∃ j, ν j ≠ μ j := by
      by_contra! he
      exact hμν (Finsupp.ext he).symm
    let t := q ^ D.symmetrizer j
    let a : (I →₀ ℕ) → K := fun κ => t ^ κ j - t ^ μ j
    -- Subtract the eigenvalue at μ times the original sum to eliminate the μ component.
    let w : ∀ κ, G κ := fun κ => a κ • z κ
    have hsum : ∑ κ ∈ s.erase μ, (w κ : H) =
        halfSerreScale D q (Function.update 1 j t) (∑ κ ∈ s, (z κ : H)) -
          t ^ μ j • (∑ κ ∈ s, (z κ : H)) := by
      have hterm (κ) : halfSerreScale D q (Function.update 1 j t) (z κ) -
          t ^ μ j • (z κ : H) = (w κ : H) := by
        rw [scale_update_of_mem j t (z κ).property, ← sub_smul]
        simp only [w, a, Submodule.coe_smul]
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      simp_rw [hterm]
      rw [← Finset.sum_erase_add _ _ hμ]
      simp [w, a]
    have hzero := ih (s.erase μ) (Finset.erase_ssubset hμ) w
      (Finset.mem_erase.mpr ⟨hμν.symm, hν⟩) (by
        rw [hsum, map_sub, ← halfScale_halfSerreToHalf, map_smul, hz]
        simp)
    have ha : a ν ≠ 0 := sub_ne_zero.mpr ((hgen j).pow_injective.ne hj)
    exact (smul_eq_zero.mp (by simpa [w] using hzero)).resolve_left ha

/-- At a generic parameter the comparison to Lusztig's half kills each homogeneous component
of every element in its kernel. -/
theorem halfSerreToHalf_proj_eq_zero (hgen : ∀ j, IsGenericQuantumParameter (q ^ D.symmetrizer j))
    {x : H}
    (hx : halfSerreToHalf D q hfac x = 0) (ν : I →₀ ℕ) :
    halfSerreToHalf D q hfac (GradedAlgebra.proj G ν x) = 0 := by
  classical
  by_cases hn : GradedAlgebra.proj G ν x = 0
  · simp [hn]
  rw [GradedAlgebra.proj_apply]
  exact halfSerreToHalf_sum_component_eq_zero hfac hgen (decompose G x)
    ((GradedAlgebra.mem_support_iff _ _ _).mpr hn) (by rwa [sum_support_decompose])

/-- A nonzero homogeneous vector killed by both simple-root skew derivatives has nonpositive
pairing with that simple coroot. The right derivative places the vector in the subalgebra
generated by adjoint strings, where the adjoint action is locally nilpotent. -/
theorem weight_cartan_nonpos_of_halfSerreRemove_eq_zero_of_halfSerreRemoveRight_eq_zero {i : I}
    (ht : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {ν : I →₀ ℕ} {x : H} (hx : x ∈ G ν) (hn : x ≠ 0)
    (hL : halfSerreRemove D q hfac i x = 0) (hR : halfSerreRemoveRight D q hfac i x = 0) :
    Finsupp.weight (D.cartan i) ν ≤ 0 := by
  classical
  have hgeom (n : ℕ) : ∑ m ∈ Finset.range (n + 1), cartanBraiding D q i i ^ m ≠ 0 := by
    rw [cartanBraiding_self]
    intro hsum
    have h := geom_sum_mul ((q ^ D.symmetrizer i) ^ 2) (n + 1)
    rw [hsum, zero_mul] at h
    exact (ht.pow (by decide : 0 < 2)).pow_ne_one (Nat.succ_pos n) (sub_eq_zero.mp h.symm)
  have hc : x ∈ halfSerreStringSubalgebra D q i := by
    rw [← Subalgebra.mem_toSubmodule, toSubmodule_halfSerreStringSubalgebra hfac i hgeom]
    exact LinearMap.mem_ker.mpr hR
  obtain ⟨n, hn'⟩ := exists_halfSerreAd_iterate_eq_zero (hfac i) hc
  have hz : ∃ n, (halfSerreAd D q i)^[n] x = 0 := ⟨n, hn' 0⟩
  have hfind : Nat.find hz ≠ 0 := fun h => hn (by simpa [h] using Nat.find_spec hz)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hfind
  have hne := Nat.find_min hz (by omega : r < Nat.find hz)
  have hrzero : (halfSerreAd D q i)^[r + 1] x = 0 := by
    simpa only [hr, Nat.succ_eq_add_one] using Nat.find_spec hz
  have heq := eq_neg_of_halfSerreRemove_eq_zero_of_halfSerreAd_iterate hfac ht hL
    (halfSerreScale_cartanBraiding_of_mem_gradedPiece D q i ht.ne_zero hx)
    hne hrzero
  omega

private theorem eq_zero_of_mem_gradedPiece_of_degree_lt_two {ν : I →₀ ℕ} {x : H}
    (hx : x ∈ G ν) (hdeg : ν.degree < 2)
    (hker : halfSerreToHalf D q hfac x = 0) (hL : ∀ i, halfSerreRemove D q hfac i x = 0) :
    x = 0 := by
  rcases eq_or_ne ν 0 with rfl | hν
  · rw [halfSerreGradedPiece_zero] at hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have ha : a = 0 := by
      simpa using congrArg (halfAugmentation _ _) hker
    simp [ha]
  obtain ⟨i, hi⟩ := support_nonempty_iff.mpr hν
  have hle : single i 1 ≤ ν := single_one_le_iff.mpr hi
  have heq : ν = single i 1 := by
    by_contra h
    have hlt := Finsupp.degree_strictMono (lt_of_le_of_ne hle (Ne.symm h))
    simp only [degree_single] at hlt
    omega
  rw [heq, halfSerreGradedPiece_single] at hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have ha : a = 0 := by
    simpa using congrArg (halfSerreAugmentation D q) (hL i)
  simp [ha]

private theorem exists_minimal_graded_kernel
    (hgen : ∀ j, IsGenericQuantumParameter (q ^ D.symmetrizer j))
    (hf : ¬ Function.Injective (halfSerreToHalf D q hfac)) :
    ∃ (ν : I →₀ ℕ) (x : H), x ∈ G ν ∧ x ≠ 0 ∧ halfSerreToHalf D q hfac x = 0 ∧
      ∀ (μ : I →₀ ℕ) (y : H), μ.degree < ν.degree → y ∈ G μ →
        halfSerreToHalf D q hfac y = 0 → y = 0 := by
  classical
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hf
  let z := a - b
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hker : halfSerreToHalf D q hfac z = 0 := by simp [z, hab]
  have hproj : ∃ ν, GradedAlgebra.proj G ν z ≠ 0 := by
    by_contra! h
    apply hz
    rw [← sum_support_decompose G z]
    exact Finset.sum_eq_zero fun j _ => h j
  let P (n : ℕ) := ∃ (ν : I →₀ ℕ) (x : H),
    ν.degree = n ∧ x ∈ G ν ∧ x ≠ 0 ∧ halfSerreToHalf D q hfac x = 0
  have hex : ∃ n, P n := by
    obtain ⟨ν, hn⟩ := hproj
    exact ⟨ν.degree, ν, GradedAlgebra.proj G ν z, rfl, TauCeti.GradedAlgebra.proj_mem G ν z, hn,
      halfSerreToHalf_proj_eq_zero hfac hgen hker ν⟩
  obtain ⟨ν, x, hν, hx, hn, hfx⟩ := Nat.find_spec hex
  refine ⟨ν, x, hx, hn, hfx, fun μ y hlt hy hfy => ?_⟩
  by_contra hy₀
  exact Nat.find_min hex (hν ▸ hlt) ⟨μ, y, rfl, hy, hy₀, hfy⟩

/-- If the Serre presentation fails to inject into Lusztig's half, its kernel contains a nonzero
homogeneous vector of least height among the nonzero homogeneous kernel elements.
Its height is at least two, all left and right skew derivatives kill it, and its degree
pairs nonpositively with every simple coroot. -/
theorem exists_halfSerreToHalf_eq_zero_of_not_injective
    (hgen : ∀ j, IsGenericQuantumParameter (q ^ D.symmetrizer j))
    (hf : ¬ Function.Injective (halfSerreToHalf D q hfac)) :
    ∃ (ν : I →₀ ℕ) (x : H), x ∈ G ν ∧ x ≠ 0 ∧ halfSerreToHalf D q hfac x = 0 ∧
      2 ≤ ν.degree ∧ (∀ i, halfSerreRemove D q hfac i x = 0) ∧
      (∀ i, halfSerreRemoveRight D q hfac i x = 0) ∧
      (∀ i, Finsupp.weight (D.cartan i) ν ≤ 0) ∧
      ∀ (μ : I →₀ ℕ) (y : H), μ.degree < ν.degree → y ∈ G μ →
        halfSerreToHalf D q hfac y = 0 → y = 0 := by
  obtain ⟨ν, x, hx, hn, hker, hmin⟩ := exists_minimal_graded_kernel hfac hgen hf
  have hkill (i : I) (f : H →ₗ[K] H)
      (hcov : ∀ c y, f (halfSerreScale D q c y) = c i • halfSerreScale D q c (f y))
      (hf : halfSerreToHalf D q hfac (f x) = 0) : f x = 0 := by
    by_contra hy
    obtain ⟨μ, hdegree, hmem⟩ := exists_mem_gradedPiece_of_covariant i f hgen hcov hx hy
    exact hy (hmin μ (f x) (by simp [hdegree]) hmem hf)
  have hL (i : I) : halfSerreRemove D q hfac i x = 0 :=
    hkill i (halfSerreRemove D q hfac i).toLinearMap (halfSerreRemove_halfSerreScale hfac i) (by
      rw [SigmaDerivation.coe_toLinearMap, ← halfRemove_halfSerreToHalf, hker, map_zero])
  have hR (i : I) : halfSerreRemoveRight D q hfac i x = 0 :=
    hkill i (halfSerreRemoveRight D q hfac i) (halfSerreRemoveRight_halfSerreScale hfac i) (by
      rw [← halfRemoveRight_halfSerreToHalf, hker, map_zero])
  have hheight : 2 ≤ ν.degree := by
    by_contra! hlt
    exact hn (eq_zero_of_mem_gradedPiece_of_degree_lt_two hfac hx hlt hker hL)
  exact ⟨ν, x, hx, hn, hker, hheight, hL, hR,
    fun i => weight_cartan_nonpos_of_halfSerreRemove_eq_zero_of_halfSerreRemoveRight_eq_zero
      hfac (hgen i) hx hn (hL i) (hR i), hmin⟩

end TauCeti
