/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.DotOrbit
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.LowerWall
import TauCeti.QuantumGroups.RootOfUnity.ReductiveAlcove.Basic

/-!
# Lower walls with dominant weights, if the affine wall carries one

Let `P` be a finite, reduced, irreducible, crystallographic root pairing over a linearly ordered
field, with a base `b`, Weyl vector `ρ`, a symmetrizer `d` and a level `ℓ > 0`. The alcoves of the
level-`ℓ` affine Weyl group are cut out by the hyperplanes `⟨x, β^∨⟩ = n ℓ_β`, and a weight is
integral when it pairs to an integer with every simple coroot, so these are the weights of the
simply connected root datum.

`RootPairing.Base.exists_dominant_coroot'_add_weylVector_eq_mul_rootLevel`: suppose that the affine
wall `⟨x, θ^∨⟩ = ℓ_θ` contains `z + ρ` for some dominant integral `z`, where `θ` is the highest root
of the level-`ℓ` pairing. Then for every dominant integral `x` with `x + ρ` on no wall and outside
the fundamental alcove, there is a dominant integral `y` such that `y + ρ` lies on exactly one
hyperplane, that hyperplane is below `x + ρ`, and no hyperplane separates `x + ρ` from `y + ρ`. So
the alcove of `x + ρ` has a lower wall whose open facet contains `y + ρ`. That `ρ` lies in the
fundamental alcove of the level-`ℓ` pairing follows from the existence of such an `x`
(`RootPairing.Base.weylVector_mem_fundamentalAlcove_levelPairing`).

The symmetrizer `d` is arbitrary here. Under the standard normalization, `d = 1` on the short roots,
the condition that `ρ` lies in the fundamental alcove is Sawin's bound on `ℓ`.

## The hypothesis on the affine wall

* It holds when `ρ` lies in the fundamental alcove and `⟨u, θ^∨⟩ = 1` for some dominant integral
  `u`, that is, when some coefficient of `θ^∨` is `1`
  (`RootPairing.Base.exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_one`).
* It holds when `2` and `3` are values of `θ^∨` on dominant integral weights and
  `⟨ρ, θ^∨⟩ + 2 ≤ ℓ_θ`
  (`RootPairing.Base.exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_two_of_eq_three`).
* It is necessary if `ρ` lies in the fundamental alcove
  (`RootPairing.Base.exists_dominant_coroot'_highestRoot_add_weylVector_eq`).
* It does not follow from `ρ` lying in the fundamental alcove. In type `E₈` with the standard
  normalization `d = 1`, at `ℓ = 30`, the smallest value of `⟨z + ρ, θ^∨⟩` for dominant integral `z`
  is `29`, and the next one is `31`, since every coefficient of `θ^∨` is at least `2`.

Integral weights cannot be replaced by the weights of a smaller lattice: for `PGL₂` with `d = 1`, at
`ℓ = 4`, no wall contains `y + ρ` for `y` in the root lattice.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), Theorem 2 and Lemma 11.
-/

public section

open Set TauCeti

namespace RootPairing.Base

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Finite ι] [Nonempty ι]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  [Invertible (2 : K)] {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ] (b : P.Base)

omit [Invertible (2 : K)] [P.IsIrreducible] in
/-- The highest root of `P_ℓ` is nonnegative at a weight where every simple coroot is. -/
private theorem root'_highestRoot_levelPairing_nonneg {u : M}
    (hu : ∀ i ∈ b.support, 0 ≤ P.coroot' i u) :
    0 ≤ (P.levelPairing hd ℓ).root' (b.levelPairing hd ℓ).highestRoot u := by
  rw [root'_levelPairing]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (coroot'_nonneg_of_mem_posRoots P b ((mem_dominantChamber P b u).mpr hu)
      ((mem_posRoots P b _).mpr
        ((isPos_levelPairing_iff hd ℓ b _).mp (b.levelPairing hd ℓ).isPos_highestRoot)))

omit [P.IsIrreducible] in
/-- If `ρ` lies in the fundamental alcove of `P_ℓ` and the affine wall contains `z + ρ` with `z`
dominant integral, then every wall of this alcove contains in its open facet a point which is
integral on every coroot. -/
private theorem exists_integral_mem_facet
    (hρ : weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ)) {z : M}
    (hz : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n)
    (hzθ : P.coroot' (b.levelPairing hd ℓ).highestRoot (z + weylVector P b) =
      rootLevel d ℓ (b.levelPairing hd ℓ).highestRoot)
    (k : Option (b.levelPairing hd ℓ).support) :
    ∃ y : M, (∀ j, ∃ n : ℤ, P.coroot' j y = n) ∧ (b.levelPairing hd ℓ).affineSimpleRoot k y = 0 ∧
      ∀ l ≠ k, 0 < (b.levelPairing hd ℓ).affineSimpleRoot l y := by
  classical
  set ρ := weylVector P b
  have hl (j : ι) : (0 : K) < rootLevel d ℓ j := by exact_mod_cast rootLevel_pos j
  rcases k with _ | ⟨i, hi⟩
  · refine ⟨z + ρ, P.exists_intCast_eq_coroot'_of_forall_mem_support b fun i hi ↦ ?_, ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hz i hi
      exact ⟨n + 1, by
        rw [coroot'_add_weylVector P b hi, hn, Int.cast_add, Int.cast_natCast, Int.cast_one]⟩
    · rw [affineSimpleRoot_none, root'_levelPairing, hzθ, inv_mul_cancel₀ (hl _).ne', sub_self]
    · rintro (_ | ⟨l, hl'⟩) h
      · exact absurd rfl h
      · obtain ⟨n, hn⟩ := hz l (by simpa using hl')
        rw [affineSimpleRoot_some, root'_levelPairing,
          coroot'_add_weylVector P b (by simpa using hl'), hn]
        exact mul_pos (inv_pos.mpr (hl _)) (by positivity)
  · have hi' : i ∈ b.support := by simpa using hi
    -- subtract the `i`-th fundamental weight from `ρ`
    obtain ⟨u, hu⟩ := b.flip.exists_forall_root'_eq fun l ↦ if l = i then (1 : K) else 0
    have hu' : ∀ l ∈ b.support, P.coroot' l u = if l = i then 1 else 0 := fun l hl ↦ by
      rw [← flip_root']
      exact hu l (by simpa using hl)
    have hv : ∀ l ∈ b.support, P.coroot' l (ρ - u) = if l = i then 0 else 1 := fun l hl ↦ by
      rw [map_sub, coroot'_weylVector P b hl, hu' l hl]
      split_ifs <;> simp
    refine ⟨ρ - u, P.exists_intCast_eq_coroot'_of_forall_mem_support b fun l hl ↦
      ⟨if l = i then 0 else 1, by rw [hv l hl]; split_ifs <;> simp⟩, ?_, ?_⟩
    · rw [affineSimpleRoot_some, root'_levelPairing, hv i hi', ite_eq_left rfl, mul_zero]
    · rintro (_ | ⟨l, hl'⟩) h
      · -- `⟨u, θ^∨⟩ ≥ 0`, so `⟨ρ, θ^∨⟩ < ℓ_θ` gives `⟨ρ - u, θ^∨⟩ < ℓ_θ`
        have h1 := b.root'_highestRoot_levelPairing_nonneg hd (ℓ := ℓ) (u := u) fun l hl ↦ by
          rw [hu' l hl]; split_ifs <;> simp
        rw [affineSimpleRoot_none, map_sub]
        linarith [((mem_fundamentalAlcove _ _).mp hρ).2]
      · have hli : l ≠ i := by simpa using h
        rw [affineSimpleRoot_some, root'_levelPairing, hv l (by simpa using hl'), ite_eq_right hli,
          mul_one]
        exact inv_pos.mpr (hl _)

/-- **If some dominant integral `x + ρ` is on no wall of `W_ℓ`, then `ρ` lies in the fundamental
alcove of `P_ℓ`**, for a finite, reduced, irreducible, crystallographic root pairing over a linearly
ordered field and `ℓ > 0`: the orbit of `x + ρ` has a point `v + ρ` in that alcove, with `v`
dominant integral. -/
theorem weylVector_mem_fundamentalAlcove_levelPairing {x : M}
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n)
    (hreg : ∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) :
    weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) := by
  obtain ⟨v, ⟨hv, -⟩, -⟩ :=
    b.existsUnique_dotAction_add_weylVector_mem_fundamentalAlcove_levelPairing hd
      (fun i hi ↦ by obtain ⟨n, hn⟩ := hx i hi; exact ⟨n, by rw [hn, Int.cast_natCast]⟩) hreg
  have h0 := nonempty_rootLevelAlcove_iff.mp
    ⟨v, (mem_rootLevelAlcove_iff_add_weylVector_mem_fundamentalAlcove hd).mpr hv⟩
  simpa using ((mem_rootLevelAlcove_iff_add_weylVector_mem_fundamentalAlcove hd).mp h0).2

/-- **If the affine wall carries a dominant weight, then so does a lower wall of every alcove which
meets the dominant weights and is not the fundamental one.** Let `P` be a finite, reduced,
irreducible, crystallographic root pairing over a linearly ordered field and `ℓ > 0`. Suppose that
`⟨z + ρ, θ^∨⟩ = ℓ_θ` for some dominant integral `z`, where `θ` is the highest root of `P_ℓ`. Let `x`
be dominant integral with `x + ρ` on no wall of `W_ℓ` and outside the fundamental alcove. Then there
are a dominant integral `y`, a positive root `βⱼ` and `n ≥ 1` such that:
* `⟨y + ρ, βⱼ^∨⟩ = n ℓ_j < ⟨x + ρ, βⱼ^∨⟩`;
* `y + ρ` lies on no other hyperplane `⟨·, βᵢ^∨⟩ = m ℓ_i` with `βᵢ` positive;
* no hyperplane separates `x + ρ` from `y + ρ`.

That `ρ` lies in the fundamental alcove of `P_ℓ` is not assumed: it follows from the existence of
`x`. With the standard normalization of the symmetrizer, `d = 1` on the short roots, this condition
is Sawin's bound on `ℓ`. -/
theorem exists_dominant_coroot'_add_weylVector_eq_mul_rootLevel {z : M}
    (hz : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n)
    (hzθ : P.coroot' (b.levelPairing hd ℓ).highestRoot (z + weylVector P b) =
      rootLevel d ℓ (b.levelPairing hd ℓ).highestRoot) {x : M}
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n)
    (hreg : ∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j)
    (hxA : x + weylVector P b ∉ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ)) :
    ∃ y, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i y = n) ∧ ∃ (j : ι) (n : ℤ), b.IsPos j ∧ 1 ≤ n ∧
      P.coroot' j (y + weylVector P b) = n * rootLevel d ℓ j ∧
      n * rootLevel d ℓ j < P.coroot' j (x + weylVector P b) ∧
      (∀ i (m : ℤ), b.IsPos i → P.coroot' i (y + weylVector P b) = m * rootLevel d ℓ i →
        i = j ∧ m = n) ∧
      ∀ i (m : ℤ), (m * rootLevel d ℓ i < P.coroot' i (x + weylVector P b) →
          m * rootLevel d ℓ i ≤ P.coroot' i (y + weylVector P b)) ∧
        (P.coroot' i (x + weylVector P b) < m * rootLevel d ℓ i →
          P.coroot' i (y + weylVector P b) ≤ m * rootLevel d ℓ i) := by
  set ρ := weylVector P b
  have hl (j : ι) : (0 : K) < rootLevel d ℓ j := by exact_mod_cast rootLevel_pos j
  have hroot (j : ι) (v : M) := P.root'_levelPairing_eq_div hd ℓ j v
  obtain ⟨v, ⟨⟨-, hyA⟩, g, hg, hvg⟩, -⟩ :=
    b.existsUnique_dotAction_add_weylVector_mem_fundamentalAlcove_levelPairing hd
      (fun i hi ↦ by obtain ⟨n, hn⟩ := hx i hi; exact ⟨n, by rw [hn, Int.cast_natCast]⟩) hreg
  have hρ := b.weylVector_mem_fundamentalAlcove_levelPairing hd hx hreg
  rw [hvg, AffineEquiv.dotAction_apply, sub_add_cancel] at hyA
  have hinv : g⁻¹ (g (x + ρ)) = x + ρ := by
    rw [AffineEquiv.inv_def, AffineEquiv.symm_apply_apply]
  choose w hwi hw0 hw using exists_integral_mem_facet hd b hρ hz hzθ
  obtain ⟨k, j, n, hj, hn, hjn, hlt, hpos, huniq, hcl⟩ :=
    (b.levelPairing hd ℓ).exists_root'_apply_eq_intCast_of_apply_notMem_fundamentalAlcove
      (inv_mem hg) hyA
      (fun i hi ↦ by
        have hi' : i ∈ b.support := by simpa using hi
        obtain ⟨n, hn⟩ := hx i hi'
        rw [hinv, hroot, coroot'_add_weylVector P b hi', hn]
        exact div_pos (by positivity) (hl i))
      (by rwa [hinv]) hw0 hw
  rw [hinv] at hlt hcl
  simp only [isPos_levelPairing_iff] at hj hpos huniq
  simp only [hroot] at hlt hpos hcl
  refine ⟨g⁻¹ (w k) - ρ, fun i hi ↦ ?_, j, n, hj, hn, ?_⟩
  · obtain ⟨m, hm⟩ := P.exists_intCast_eq_coroot'_apply_of_mem_affineWeylGroup_levelPairing hd ℓ
      (inv_mem hg) (hwi k) i
    have h := (div_pos_iff_of_pos_right (hl i)).mp (hpos i (b.isPos_of_mem_support hi))
    rw [hm, Int.cast_pos] at h
    exact P.exists_natCast_eq_coroot'_sub_weylVector b hi hm h
  · rw [sub_add_cancel]
    refine ⟨(P.root'_levelPairing_eq_intCast_iff hd ℓ).mp hjn, (lt_div_iff₀ (hl j)).mp hlt,
      fun i m hi him ↦ huniq i m hi ((P.root'_levelPairing_eq_intCast_iff hd ℓ).mpr him),
      fun i m ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · exact (le_div_iff₀ (hl i)).mp ((hcl i m).1 ((lt_div_iff₀ (hl i)).mpr h))
    · exact (div_le_iff₀ (hl i)).mp ((hcl i m).2 ((div_lt_iff₀ (hl i)).mpr h))

/-- Let `ρ` lie in the fundamental alcove of `P_ℓ`, and let `s` be the image of `ρ` under the
reflection in its affine wall. Then `s - ρ`, the image of `0` under the dot action of that
reflection, is dominant integral, and `s` is on no wall and outside the fundamental alcove. -/
private theorem affineCoreflection_highestRoot_weylVector_sub
    (hρ : weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ)) {s : M}
    (hs : s = (P.levelPairing hd ℓ).affineCoreflection (b.levelPairing hd ℓ).highestRoot 1
      (weylVector P b)) :
    (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (s - weylVector P b) = n) ∧
      (∀ j (n : ℤ), P.coroot' j s ≠ n * rootLevel d ℓ j) ∧
      s ∉ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) := by
  have hl (j : ι) : (0 : K) < rootLevel d ℓ j := by exact_mod_cast rootLevel_pos j
  have hroot (j : ι) (v : M) := P.root'_levelPairing_eq_div hd ℓ j v
  have hsW : (P.levelPairing hd ℓ).affineCoreflection (b.levelPairing hd ℓ).highestRoot 1 ∈
      (P.levelPairing hd ℓ).affineWeylGroup := by
    simpa using (P.levelPairing hd ℓ).affineCoreflection_mem_affineWeylGroup
      (b.levelPairing hd ℓ).highestRoot 1
  have hρint : ∀ j, ∃ n : ℤ, P.coroot' j (weylVector P b) = n := fun j ↦
    ⟨b.flip.height j, coroot'_weylVector_eq_height_flip P b j⟩
  refine ⟨fun i hi ↦ ?_, fun j n hjn ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨m, hm⟩ := P.exists_intCast_eq_coroot'_apply_of_mem_affineWeylGroup_levelPairing hd ℓ hsW
      hρint i
    have hpos := (b.levelPairing hd ℓ).root'_affineCoreflection_highestRoot_pos hρ
      ((isPos_levelPairing_iff hd ℓ b i).mpr (b.isPos_of_mem_support hi))
    rw [hroot, hm, div_pos_iff_of_pos_right (hl i), Int.cast_pos] at hpos
    exact P.exists_natCast_eq_coroot'_sub_weylVector b hi (by rw [hs, hm]) hpos
  · refine (P.levelPairing hd ℓ).root'_apply_ne_intCast_of_mem_affineWeylGroup hsW
      (root'_ne_intCast_of_mem_fundamentalAlcove hρ) j n ?_
    rw [← hs]
    exact (P.root'_levelPairing_eq_intCast_iff hd ℓ).mpr hjn
  · have h1 := ((mem_fundamentalAlcove _ _).mp hmem).2
    have h2 := ((mem_fundamentalAlcove _ _).mp hρ).2
    rw [hs, root'_affineCoreflection_self, mul_one] at h1
    linarith

/-- **The hypothesis on the affine wall in
`RootPairing.Base.exists_dominant_coroot'_add_weylVector_eq_mul_rootLevel` is necessary.** Let `P`
be a finite, reduced, irreducible, crystallographic root pairing over a linearly ordered field and
`ℓ > 0`. Suppose that `ρ` lies in the fundamental alcove of `P_ℓ`, and that below every dominant
integral `x` with `x + ρ` on no wall and outside the fundamental alcove there is a hyperplane `⟨·,
βⱼ^∨⟩ = n ℓ_j`, with `βⱼ` positive and `n ≥ 1`, containing `y + ρ` for a dominant integral `y`. Then
`⟨z + ρ, θ^∨⟩ = ℓ_θ` for a dominant integral `z`. -/
theorem exists_dominant_coroot'_highestRoot_add_weylVector_eq
    (hρ : weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ))
    (h : ∀ x : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) →
      (∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) →
      x + weylVector P b ∉ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) →
      ∃ y : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i y = n) ∧ ∃ (j : ι) (n : ℤ), b.IsPos j ∧
        1 ≤ n ∧ P.coroot' j (y + weylVector P b) = n * rootLevel d ℓ j ∧
        n * rootLevel d ℓ j < P.coroot' j (x + weylVector P b)) :
    ∃ z : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      P.coroot' (b.levelPairing hd ℓ).highestRoot (z + weylVector P b) =
        rootLevel d ℓ (b.levelPairing hd ℓ).highestRoot := by
  set θ := (b.levelPairing hd ℓ).highestRoot
  have hl (j : ι) : (0 : K) < rootLevel d ℓ j := by exact_mod_cast rootLevel_pos j
  have hroot (j : ι) (v : M) := P.root'_levelPairing_eq_div hd ℓ j v
  have hρθ0 := root'_pos_of_isPos ((mem_fundamentalAlcove _ _).mp hρ).1
    (b.levelPairing hd ℓ).isPos_highestRoot
  -- apply the hypothesis to the image of `0` under the dot action of the reflection in the affine
  -- wall
  obtain ⟨s, hs⟩ : ∃ s, s = (P.levelPairing hd ℓ).affineCoreflection θ 1 (weylVector P b) :=
    ⟨_, rfl⟩
  obtain ⟨hdom, hreg, hout⟩ := affineCoreflection_highestRoot_weylVector_sub hd b hρ hs
  obtain ⟨y, hy, j, n, hj, hn, hyn, hlt⟩ := h (s - weylVector P b) hdom
    (by simpa only [sub_add_cancel] using hreg) (by rwa [sub_add_cancel])
  -- the hyperplane below it is the affine wall
  rw [sub_add_cancel] at hlt
  have hlt' : (n : K) < (P.levelPairing hd ℓ).root' j s := by
    rw [hroot]; exact (lt_div_iff₀ (hl j)).mpr hlt
  have hn' : (1 : K) ≤ n := by exact_mod_cast hn
  have hjθ : j = θ := by
    by_contra hne
    exact (hn'.trans_lt hlt').not_ge
      (by
        rw [hs]
        exact (b.levelPairing hd ℓ).root'_affineCoreflection_highestRoot_le_one
          (fundamentalAlcove_subset_closedFundamentalAlcove _ _ hρ)
          ((isPos_levelPairing_iff hd ℓ b j).mpr hj) hne)
  rw [hjθ, hs, root'_affineCoreflection_self, mul_one] at hlt'
  have hn2 : n < 2 := by
    have : (n : K) < 2 := by linarith
    exact_mod_cast this
  obtain rfl : n = 1 := by omega
  exact ⟨y, hy, by rw [← hjθ, hyn, Int.cast_one, one_mul]⟩

end RootPairing.Base
