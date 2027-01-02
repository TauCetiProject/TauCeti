/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Face counts and vertex bounds for finite two-dimensional pseudomanifolds

The ridge condition alone gives `3F = 2E`. For a finite pure two-dimensional complex,
`χ = V - E + F`, hence `E = 3(V - χ)` and `F = 2(V - χ)` as integer identities.
The injection of edges into pairs of vertices gives `V² - 7V + 6χ ≥ 0`.

For a nonvoid complex the Euler-characteristic-zero case gives the bound `7 ≤ V`.
Cases 5(b) and 5(c), of Euler characteristic one and two, are proved as bounds `6 ≤ V`
and `4 ≤ V`, rather than disjunctions: purity excludes the small branch in case 5(b);
in case 5(c), three vertices would force two triangles although there is at most one.
Nonvoidness is explicit: the void complex is pure and has Euler characteristic zero.
No combinatorial-manifold condition or bridge to the ridge condition is used.

Reference: GeometricTopology roadmap §11.3, Check The torus, at revision
`0d068c65b5d2421c1d2edd85ac90b026fdc32e7a`, lines 10869–10873.
-/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-- The number of faces of dimension `n`, with value zero for an infinite face set. -/
@[expose]
noncomputable def faceCount (K : PreAbstractSimplicialComplex ι) (n : ℕ) : ℕ :=
  {σ | σ ∈ K ∧ σ.card = n + 1}.ncard

/-- Counting singleton faces is the same as counting vertices which actually occur. -/
theorem faceCount_zero_eq_ncard_vertices (K : PreAbstractSimplicialComplex ι) :
    K.faceCount 0 = {v | ({v} : Finset ι) ∈ K}.ncard := by
  classical
  have hs : (fun v : ι ↦ ({v} : Finset ι)) '' {v | ({v} : Finset ι) ∈ K} =
      {σ | σ ∈ K ∧ σ.card = 1} := by
    ext σ
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.card_eq_one]
    aesop
  simpa [faceCount, hs] using
    Set.ncard_image_of_injective {v | ({v} : Finset ι) ∈ K} Finset.singleton_injective

/-- Faces of dimension `n` inject into the `(n + 1)`-subsets of the actual vertex set. -/
theorem faceCount_le_choose (hK : K.faces.Finite) (n : ℕ) :
    K.faceCount n ≤ (K.faceCount 0).choose (n + 1) := by
  classical
  have hV : {v | ({v} : Finset ι) ∈ K}.Finite :=
    hK.preimage Finset.singleton_injective.injOn
  have hN : {σ | σ ∈ K ∧ σ.card = n + 1}.Finite :=
    hK.subset fun _ h ↦ h.1
  have hsub : hN.toFinset ⊆ hV.toFinset.powersetCard (n + 1) := by
    intro σ hσ
    obtain ⟨hσK, hcard⟩ := hN.mem_toFinset.mp hσ
    refine Finset.mem_powersetCard.mpr ⟨?_, hcard⟩
    intro v hv
    exact hV.mem_toFinset.mpr (singleton_mem_of_mem hσK hv)
  rw [faceCount, Set.ncard_eq_toFinset_card _ hN]
  simpa [Finset.card_powersetCard, faceCount_zero_eq_ncard_vertices,
    Set.ncard_eq_toFinset_card _ hV] using Finset.card_le_card hsub

/-- Nonvoid purity supplies at least as many vertices as a top-dimensional face. -/
theorem IsPure.add_one_le_faceCount_zero {n : ℕ} (h : IsPure K n)
    (hK : K.faces.Finite) (hne : K.faces.Nonempty) : n + 1 ≤ K.faceCount 0 := by
  classical
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨τ, hτ, -, hcard⟩ := h.exists_coface hσ
  have hV : {v | ({v} : Finset ι) ∈ K}.Finite :=
    hK.preimage Finset.singleton_injective.injOn
  have hsub : τ ⊆ hV.toFinset := fun v hv ↦
    hV.mem_toFinset.mpr (singleton_mem_of_mem hτ hv)
  rw [faceCount_zero_eq_ncard_vertices, Set.ncard_eq_toFinset_card _ hV, ← hcard]
  exact Finset.card_le_card hsub

/-- Double counting the triangle-edge incidences gives `3F = 2E`. Purity is not needed. -/
theorem IsPseudomanifoldOfDim.three_mul_faceCount_two (h : IsPseudomanifoldOfDim K 2)
    (hK : K.faces.Finite) : 3 * K.faceCount 2 = 2 * K.faceCount 1 := by
  classical
  have hE : {σ | σ ∈ K ∧ σ.card = 2}.Finite := hK.subset fun _ h ↦ h.1
  have hF : {τ | τ ∈ K ∧ τ.card = 3}.Finite := hK.subset fun _ h ↦ h.1
  have ha : ∀ σ ∈ hE.toFinset,
      (hF.toFinset.bipartiteAbove (fun σ τ : Finset ι ↦ σ ⊆ τ) σ).card = 2 := by
    intro σ hσ
    obtain ⟨hσK, hcard⟩ := hE.mem_toFinset.mp hσ
    rw [← Set.ncard_coe_finset, Finset.coe_bipartiteAbove]
    simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      and_assoc, and_left_comm, and_comm] using (isPseudomanifoldOfDim_iff.mp h) (Or.inr hσK) hcard
  have hb : ∀ τ ∈ hF.toFinset,
      (hE.toFinset.bipartiteBelow (fun σ τ : Finset ι ↦ σ ⊆ τ) τ).card = 3 := by
    intro τ hτ
    obtain ⟨hτK, hcard⟩ := hF.mem_toFinset.mp hτ
    rw [← Set.ncard_coe_finset, Finset.coe_bipartiteBelow]
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hs := ncard_subfaces (K := K) (k := 2) (by decide) hτK
    rw [hcard] at hs
    norm_num at hs
    simpa only [and_assoc, and_left_comm, and_comm] using hs
  have hc := Finset.card_mul_eq_card_mul (r := fun σ τ : Finset ι ↦ σ ⊆ τ) ha hb
  simpa [faceCount, Set.ncard_eq_toFinset_card _ hE,
    Set.ncard_eq_toFinset_card _ hF, Nat.mul_comm] using hc.symm

/-- The Euler characteristic of a finite pure two-complex is `V - E + F`. -/
theorem IsPure.eulerChar_eq_faceCount (h : IsPure K 2) (hK : K.faces.Finite) :
    K.eulerChar = (K.faceCount 0 : ℤ) - K.faceCount 1 + K.faceCount 2 := by
  have hc := K.eulerChar_eq_sum_ncard hK (N := 3) fun σ hσ ↦ h.card_le hσ
  simpa [Finset.sum_range_succ, faceCount, sub_eq_add_neg, add_assoc] using hc

/-- The number of edges is `3(V - χ)`; subtraction is in the integers. -/
theorem IsPseudomanifoldOfDim.faceCount_one_eq (h : IsPseudomanifoldOfDim K 2)
    (hK : K.faces.Finite) (hp : IsPure K 2) :
    (K.faceCount 1 : ℤ) = 3 * ((K.faceCount 0 : ℤ) - K.eulerChar) := by
  have hc : 3 * (K.faceCount 2 : ℤ) = 2 * (K.faceCount 1 : ℤ) := by
    exact_mod_cast h.three_mul_faceCount_two hK
  have he := hp.eulerChar_eq_faceCount hK
  linarith

/-- The number of triangles is `2(V - χ)`; subtraction is in the integers. -/
theorem IsPseudomanifoldOfDim.faceCount_two_eq (h : IsPseudomanifoldOfDim K 2)
    (hK : K.faces.Finite) (hp : IsPure K 2) :
    (K.faceCount 2 : ℤ) = 2 * ((K.faceCount 0 : ℤ) - K.eulerChar) := by
  have hc : 3 * (K.faceCount 2 : ℤ) = 2 * (K.faceCount 1 : ℤ) := by
    exact_mod_cast h.three_mul_faceCount_two hK
  have he := hp.eulerChar_eq_faceCount hK
  linarith

/-- Twice the edge count is at most `V(V - 1)`, with no truncated subtraction. -/
theorem two_mul_faceCount_one_le (hK : K.faces.Finite) :
    2 * (K.faceCount 1 : ℤ) ≤ (K.faceCount 0 : ℤ) * ((K.faceCount 0 : ℤ) - 1) := by
  have hc := faceCount_le_choose hK 1
  have hm := Nat.two_mul_choose_two (K.faceCount 0)
  by_cases hv : K.faceCount 0 = 0
  · simp only [hv, Nat.choose_zero_succ] at hc
    simp [hv, Nat.eq_zero_of_le_zero hc]
  · have hv1 : 1 ≤ K.faceCount 0 := by omega
    have hn : 2 * K.faceCount 1 ≤ K.faceCount 0 * (K.faceCount 0 - 1) := by
      nlinarith
    have hn' : 2 * (K.faceCount 1 : ℤ) ≤
        (K.faceCount 0 : ℤ) * ((K.faceCount 0 - 1 : ℕ) : ℤ) := by exact_mod_cast hn
    simpa [Nat.cast_sub hv1] using hn'

/-- The quadratic vertex constraint for a finite pure two-dimensional pseudomanifold. -/
theorem IsPseudomanifoldOfDim.faceCount_zero_quadratic (h : IsPseudomanifoldOfDim K 2)
    (hK : K.faces.Finite) (hp : IsPure K 2) :
    0 ≤ (K.faceCount 0 : ℤ) ^ 2 - 7 * K.faceCount 0 + 6 * K.eulerChar := by
  have he := h.faceCount_one_eq hK hp
  have hb := two_mul_faceCount_one_le hK
  nlinarith

/-- Euler characteristic zero requires at least seven vertices when the vertex count is positive. -/
theorem IsPseudomanifoldOfDim.seven_le_faceCount_zero (h : IsPseudomanifoldOfDim K 2)
    (hp : IsPure K 2) (hχ : K.eulerChar = 0)
    (hv : 0 < K.faceCount 0) : 7 ≤ K.faceCount 0 := by
  classical
  have hV : {v | ({v} : Finset ι) ∈ K}.Finite := Set.finite_of_ncard_pos (by
    simpa only [faceCount_zero_eq_ncard_vertices] using hv)
  have hK : K.faces.Finite := hV.toFinset.powerset.finite_toSet.subset (by
    intro σ hσ
    refine Finset.mem_powerset.mpr fun v hv ↦ ?_
    exact hV.mem_toFinset.mpr (singleton_mem_of_mem hσ hv))
  have hq := h.faceCount_zero_quadratic hK hp
  rw [hχ] at hq
  have hv' : (0 : ℤ) < K.faceCount 0 := by exact_mod_cast hv
  by_contra hn
  have hn' : (K.faceCount 0 : ℤ) < 7 := by exact_mod_cast (by omega : K.faceCount 0 < 7)
  have hm := mul_pos hv' (show (0 : ℤ) < 7 - K.faceCount 0 by linarith)
  nlinarith [hn']

/-- The nonvoid Euler-characteristic-zero consumer form of the seven-vertex bound. -/
theorem IsPseudomanifoldOfDim.seven_le_faceCount_zero_of_nonempty
    (h : IsPseudomanifoldOfDim K 2) (hK : K.faces.Finite) (hp : IsPure K 2)
    (hχ : K.eulerChar = 0) (hne : K.faces.Nonempty) : 7 ≤ K.faceCount 0 := by
  exact h.seven_le_faceCount_zero hp hχ (by
    have := hp.add_one_le_faceCount_zero hK hne
    omega)

/-- In characteristic one, nonvoidness follows from the characteristic, and purity excludes
at most one vertex. Thus the projective-plane bound is a lower bound, not a disjunction. -/
theorem IsPseudomanifoldOfDim.six_le_faceCount_zero (h : IsPseudomanifoldOfDim K 2)
    (hp : IsPure K 2) (hχ : K.eulerChar = 1) : 6 ≤ K.faceCount 0 := by
  have hK : K.faces.Finite := by
    by_contra hK
    have hz := eulerChar_eq_zero_of_infinite hK
    omega
  by_cases hne : K.faces.Nonempty
  · have hv := hp.add_one_le_faceCount_zero hK hne
    have hq := h.faceCount_zero_quadratic hK hp
    rw [hχ] at hq
    by_contra hn
    have hlow : (1 : ℤ) < K.faceCount 0 := by
      exact_mod_cast (by omega : 1 < K.faceCount 0)
    have hhigh : (K.faceCount 0 : ℤ) < 6 := by
      exact_mod_cast (by omega : K.faceCount 0 < 6)
    have hm := mul_pos (show (0 : ℤ) < K.faceCount 0 - 1 by linarith)
      (show (0 : ℤ) < 6 - K.faceCount 0 by linarith)
    nlinarith [hlow, hhigh]
  · simp [eulerChar_def, Set.not_nonempty_iff_eq_empty.mp hne] at hχ

/-- In characteristic two, three vertices would require two distinct triangles,
so are impossible. -/
theorem IsPseudomanifoldOfDim.four_le_faceCount_zero (h : IsPseudomanifoldOfDim K 2)
    (hp : IsPure K 2) (hχ : K.eulerChar = 2) : 4 ≤ K.faceCount 0 := by
  have hK : K.faces.Finite := by
    by_contra hK
    have hz := eulerChar_eq_zero_of_infinite hK
    omega
  have hne : K.faces.Nonempty := by
    by_contra hne
    simp [eulerChar_def, Set.not_nonempty_iff_eq_empty.mp hne] at hχ
  have hv := hp.add_one_le_faceCount_zero hK hne
  by_contra hn
  have hc : K.faceCount 0 = 3 := by omega
  have ht := faceCount_le_choose hK 2
  rw [hc] at ht
  norm_num at ht
  have hf := h.faceCount_two_eq hK hp
  rw [hχ, hc] at hf
  norm_num at hf
  have ht' : (K.faceCount 2 : ℤ) ≤ 1 := by exact_mod_cast ht
  linarith [ht']

end PreAbstractSimplicialComplex
