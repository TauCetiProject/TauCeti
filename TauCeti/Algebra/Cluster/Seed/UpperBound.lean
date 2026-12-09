/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.PairExchange.Local
public import TauCeti.Algebra.Cluster.Seed.Word
public import TauCeti.Algebra.Cluster.UpperBound.Lattice

import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Rank
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# Upper bounds of realized cluster seeds

The upper bound is the intersection of the initial chart and every admitted adjacent
chart, with the same choice of frozen inverses in each chart. In a total mutation
family this agrees with `Mutation.upperBound`. Thus three-chart inclusions in that family
identify the upper bound with the intersection of the charts along all mutation words
and give Laurent membership of their coordinates. In a division ring with all frozen
coordinates inverted, the local inclusions hold whenever every reachable commuting pair
satisfies simultaneous divisibility. Full column rank supplies this condition.

The initial and adjacent chart intersection follows Berenstein–Fomin–Zelevinsky,
*Cluster algebras III: Upper bounds and double Bruhat cells*, Definition 1.1.
For invariance and the intersection of reachable charts, see Theorem 1.5 and
Corollaries 1.7 and 1.9 of that work, and Berenstein–Zelevinsky,
*Quantum cluster algebras*, Theorem 5.1 and the intersection formula following it.
The word argument uses the order-theoretic upper-bound lemmas of `TauCeti.Mutation`.
-/

public section

namespace TauCeti.Seed

section Semiring

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
  [Fintype I] [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

variable {s t : Seed c row u B} {k : K} {S : Set {i : I // i ∉ Set.range row}}

/-- The intersection of the initial chart with every admitted neighboring chart.
The same subset of frozen coordinates is inverted in each chart. -/
noncomputable def upperBound (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row}) :
    Subalgebra R B :=
  s.chartAlgebra S ⊓ ⨅ (k : K) (t : Seed c row u B) (_ : s.IsMutation k t), t.chartAlgebra S

/-- The upper bound is the meet of the initial chart and the charts of the admitted
one-step mutations. -/
theorem upperBound_def (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row}) :
    s.upperBound S =
      s.chartAlgebra S ⊓ ⨅ (k : K) (t : Seed c row u B) (_ : s.IsMutation k t), t.chartAlgebra S :=
  (rfl)

/-- An algebra lies in the upper bound exactly when it lies in the initial chart
and in every admitted neighbor's chart. -/
@[simp]
theorem le_upperBound_iff {A : Subalgebra R B} :
    A ≤ s.upperBound S ↔
      A ≤ s.chartAlgebra S ∧ ∀ k t, s.IsMutation k t → A ≤ t.chartAlgebra S := by
  simp only [upperBound_def, le_inf_iff, le_iInf_iff]

/-- Membership in the upper bound is membership in the initial and all admitted adjacent
chart algebras. -/
@[simp]
theorem mem_upperBound {x : B} :
    x ∈ s.upperBound S ↔
      x ∈ s.chartAlgebra S ∧ ∀ k t, s.IsMutation k t → x ∈ t.chartAlgebra S := by
  simp only [upperBound_def, Algebra.mem_inf, Algebra.mem_iInf]

/-- The upper bound is contained in the initial chart algebra. -/
theorem upperBound_le_chartAlgebra (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row}) :
    s.upperBound S ≤ s.chartAlgebra S :=
  (le_upperBound_iff.mp le_rfl).1

/-- The upper bound is contained in every admitted adjacent chart algebra. -/
theorem IsMutation.upperBound_le_chartAlgebra (h : s.IsMutation k t)
    (S : Set {i : I // i ∉ Set.range row}) : s.upperBound S ≤ t.chartAlgebra S :=
  (le_upperBound_iff.mp le_rfl).2 k t h

/-- Selecting more frozen inverses enlarges the upper bound. -/
theorem upperBound_mono {T : Set {i : I // i ∉ Set.range row}} (hST : S ⊆ T) :
    s.upperBound S ≤ s.upperBound T :=
  le_upperBound_iff.mpr ⟨(s.upperBound_le_chartAlgebra S).trans (s.chartAlgebra_mono hST),
    fun _ _ h ↦ (h.upperBound_le_chartAlgebra S).trans (chartAlgebra_mono _ hST)⟩

/-- Each initial coordinate belongs to the upper bound, with any choice of frozen inverses. -/
theorem coordinate_mem_upperBound (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    (i : I) : (s.chart.monomial (Finsupp.single i 1) : B) ∈ s.upperBound S :=
  mem_upperBound.mpr ⟨s.coordinate_mem_chartAlgebra S i,
    fun _ _ h ↦ h.symm.coordinate_mem_chartAlgebra S i⟩

/-- Each coordinate of an admitted adjacent seed already belongs to the initial upper bound. -/
theorem IsMutation.coordinate_mem_upperBound (h : s.IsMutation k t)
    (S : Set {i : I // i ∉ Set.range row}) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : B) ∈ s.upperBound S :=
  mem_upperBound.mpr ⟨h.coordinate_mem_chartAlgebra S i,
    fun _ _ h' ↦ h'.symm.second_coordinate_mem_chartAlgebra h S i⟩

/-- The inverse of a selected frozen coordinate belongs to the upper bound. -/
theorem inv_frozen_mem_upperBound (s : Seed c row u B)
    {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) ∈ s.upperBound S := by
  refine mem_upperBound.mpr ⟨s.inv_frozen_mem_chartAlgebra S j hj, fun k t ht ↦ ?_⟩
  rw [← ht.coordinate_eq_of_ne j.val (fun he ↦ j.property ⟨k, he.symm⟩)]
  exact t.inv_frozen_mem_chartAlgebra S j hj

/-- An injective ambient algebra map that reflects units transports the upper bound.
In particular this applies to ambient algebra equivalences. -/
@[simp]
theorem upperBound_map {C : Type*} [Semiring C] [Algebra R C]
    (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    (f : B →ₐ[R] C) (hf : Function.Injective f) [IsLocalHom f] :
    (s.map f hf).upperBound S = (s.upperBound S).map f := by
  have hmem (t : Seed c row u B) (x : B) :
      f x ∈ (t.map f hf).chartAlgebra S ↔ x ∈ t.chartAlgebra S := by
    rw [chartAlgebra_map, Subalgebra.mem_map]
    exact ⟨fun ⟨y, hy, he⟩ ↦ hf he ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  ext y
  rw [mem_upperBound, Subalgebra.mem_map]
  constructor
  · intro ⟨hy, hadj⟩
    rw [chartAlgebra_map, Subalgebra.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, mem_upperBound.mpr ⟨hx, fun k t ht ↦ (hmem t x).mp (hadj k _ (ht.map f hf))⟩,
      rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hinit, hadj⟩ := mem_upperBound.mp hx
    refine ⟨(hmem s x).mpr hinit, fun k t ht ↦ ?_⟩
    have hu := ht.isUnit_exchangeElement
    rw [exchangeElement_map, isUnit_map_iff] at hu
    obtain ⟨v, hv⟩ := (s.exists_isMutation_iff k).mpr hu
    rw [ht.eq (hv.map f hf)]
    exact (hmem v x).mpr (hadj k v hv)

/-- Changing coefficient presentations over the same scalar semiring preserves the upper
bound, even when the map of coefficient systems identifies coefficients. -/
@[simp]
theorem upperBound_mapCoefficients {𝕂' : Type*} [CommMonoidWithZero 𝕂']
    {c' : CoefficientSystem 𝕂' R} (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (f : c.Hom c') :
    (s.mapCoefficients f).upperBound S = s.upperBound S := by
  have hchart (t : Seed c row u B) : (t.mapCoefficients f).chartAlgebra S = t.chartAlgebra S := by
    simp only [chartAlgebra_def, mapCoefficients_monomial]
  ext x
  simp only [mem_upperBound, hchart, and_congr_right_iff]
  intro _
  constructor
  · intro hadj k t ht
    rw [← hchart t]
    exact hadj k _ (ht.mapCoefficients f)
  · intro hadj k t ht
    have hu := ht.isUnit_exchangeElement
    rw [exchangeElement_mapCoefficients] at hu
    obtain ⟨v, hv⟩ := (s.exists_isMutation_iff k).mpr hu
    rw [ht.eq (hv.mapCoefficients f), hchart]
    exact hadj k v hv

/-- When all directions have mutation targets in the given family, the seed upper bound is
the upper bound of that family's chart algebras. -/
theorem upperBound_eq_mutation_upperBound {V : Type*} (seed : V → Seed c row u B)
    (μ : K → V → V) (hμ : ∀ k v, (seed v).IsMutation k (seed (μ k v)))
    (S : Set {i : I // i ∉ Set.range row}) (v : V) :
    (seed v).upperBound S = Mutation.upperBound μ (fun w ↦ (seed w).chartAlgebra S) v := by
  apply le_antisymm
  · exact (Mutation.le_upperBound_iff _ _).mpr ⟨(seed v).upperBound_le_chartAlgebra S,
      fun k ↦ (hμ k v).upperBound_le_chartAlgebra S⟩
  · refine le_upperBound_iff.mpr ⟨Mutation.upperBound_le _ _ _, fun k t ht ↦ ?_⟩
    rw [ht.eq (hμ k v)]
    exact Mutation.upperBound_le_mutation _ _ v k

section Total

variable {V : Type*} (seed : V → Seed c row u B) (μ : K → V → V)
  (hstep : ∀ k v, (seed v).IsMutation k (seed (μ k v)))
  (S : Set {i : I // i ∉ Set.range row})
  (hlocal : ∀ v i j, i ≠ j →
    (seed v).chartAlgebra S ⊓ (seed (μ i v)).chartAlgebra S ⊓ (seed (μ j v)).chartAlgebra S ≤
      (seed (μ j (μ i v))).chartAlgebra S)

include hstep hlocal

/-- The three-chart inclusions for distinct mutation directions give equality of the seed
upper bounds across an edge of a total mutation family. -/
theorem upperBound_eq_of_local (v : V) (k : K) :
    (seed (μ k v)).upperBound S = (seed v).upperBound S := by
  -- Mutation is involutive on realized seeds, even if it is not involutive on the indices.
  let step (j : K) (a : Set.range seed) :=
    Set.rangeFactorization seed (μ j (Set.rangeSplitting seed a))
  have hmutation (j : K) (a : Set.range seed) : a.val.IsMutation j (step j a).val := by
    simpa only [step, Set.subtypeVal_rangeFactorization, Set.apply_rangeSplitting] using
      hstep j (Set.rangeSplitting seed a)
  have hstepOnRange (j : K) (w : V) :
      step j (Set.rangeFactorization seed w) = Set.rangeFactorization seed (μ j w) :=
    Subtype.ext ((hmutation j (Set.rangeFactorization seed w)).eq (hstep j w))
  have hinvol (j : K) : Function.Involutive (step j) := fun a ↦
    Subtype.ext ((hmutation j (step j a)).eq (hmutation j a).symm)
  have h := Mutation.upperBound_mutation step (fun a ↦ a.val.chartAlgebra S) hinvol (by
    intro a i j hij
    obtain ⟨w, rfl⟩ := Set.rangeFactorization_surjective a
    simpa only [hstepOnRange, Set.subtypeVal_rangeFactorization] using hlocal w i j hij)
      (Set.rangeFactorization seed v) k
  simpa only [← upperBound_eq_mutation_upperBound Subtype.val step hmutation S,
    hstepOnRange, Set.subtypeVal_rangeFactorization] using h

private theorem mutation_upperBound_eq_of_local (v : V) (k : K) :
    Mutation.upperBound μ (fun w ↦ (seed w).chartAlgebra S) (μ k v) =
      Mutation.upperBound μ (fun w ↦ (seed w).chartAlgebra S) v := by
  rw [← upperBound_eq_mutation_upperBound seed μ hstep S,
    ← upperBound_eq_mutation_upperBound seed μ hstep S]
  exact upperBound_eq_of_local seed μ hstep S hlocal v k

/-- The three-chart inclusions give invariance of the seed upper bound along every mutation
word in the total family. -/
theorem upperBound_foldl_eq_of_local (v : V) (w : List K) :
    (seed (w.foldl (fun t k ↦ μ k t) v)).upperBound S = (seed v).upperBound S := by
  rw [upperBound_eq_mutation_upperBound seed μ hstep S,
    upperBound_eq_mutation_upperBound seed μ hstep S]
  exact Mutation.upperBound_foldl μ _
    (mutation_upperBound_eq_of_local seed μ hstep S hlocal) v w

/-- The three-chart inclusions identify the seed upper bound with the intersection of the
charts reached by all mutation words in the total family. -/
theorem upperBound_eq_iInf_chartAlgebra_foldl_of_local (v : V) :
    (seed v).upperBound S =
      ⨅ w : List K, (seed (w.foldl (fun t k ↦ μ k t) v)).chartAlgebra S := by
  rw [upperBound_eq_mutation_upperBound seed μ hstep S]
  exact Mutation.upperBound_eq_iInf_foldl μ _
    (mutation_upperBound_eq_of_local seed μ hstep S hlocal) v

/-- Under the three-chart inclusions, each coordinate reached by a mutation word is
Laurent in every chart reached from the same initial seed, with the chosen frozen inverses. -/
theorem coordinate_foldl_mem_chartAlgebra_of_local (v : V) (p w : List K) (i : I) :
    ((seed (w.foldl (fun t k ↦ μ k t) v)).chart.monomial (Finsupp.single i 1) : B) ∈
      (seed (p.foldl (fun t k ↦ μ k t) v)).chartAlgebra S := by
  have hi := (seed (w.foldl (fun t k ↦ μ k t) v)).coordinate_mem_upperBound S i
  rw [upperBound_foldl_eq_of_local seed μ hstep S hlocal,
    upperBound_eq_iInf_chartAlgebra_foldl_of_local seed μ hstep S hlocal] at hi
  exact Algebra.mem_iInf.mp hi p

end Total

/-- If the upper bound with frozen inverse set `S` is invariant along reachability, it is
the intersection of the reachable charts with those same inverses. -/
theorem upperBound_eq_iInf_chartAlgebra_reachable_of_invariant (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hinv : ∀ t, s.Reachable t → t.upperBound S = s.upperBound S) :
    s.upperBound S = ⨅ (t : Seed c row u B) (_ : s.Reachable t), t.chartAlgebra S := by
  refine le_antisymm (le_iInf₂ fun t ht ↦ ?_) (le_upperBound_iff.mpr ⟨?_, ?_⟩)
  · rw [← hinv t ht]
    exact t.upperBound_le_chartAlgebra S
  · exact iInf₂_le _ (.refl s)
  · exact fun _ t ht ↦ iInf₂_le _ ht.step.reachable

end Semiring

section DivisionRing

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [DivisionRing D] [Algebra R D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- For an admissible seed, simultaneous divisibility at every reachable commuting pair
makes the upper bound with all frozen coordinates inverted invariant along reachability. -/
theorem upperBound_eq_of_reachable_of_pairExchangeDivisibility (s : Seed c row u D)
    (hs : s.Admissible)
    (hdiv : ∀ a, s.Reachable a → ∀ {i j : K} (hne : i ≠ j)
      (hzero : a.state.exchange.matrix (row i) j = 0), a.PairExchangeDivisibility hne hzero)
    {t : Seed c row u D} (ht : s.Reachable t) :
    t.upperBound Set.univ = s.upperBound Set.univ := by
  let A := {a : Seed c row u D | s.Reachable a}
  have hA : IsTotal A :=
    { isUnit_exchangeElement := fun {a} ha ↦
        (admissible_iff_isUnit_exchangeElement a).mp (ha.admissible_iff.mpr hs)
      mem_of_isMutation := fun {_ _ _} ha h ↦ ha.trans h.step.reachable }
  obtain ⟨w, hw⟩ := (hA.reachable_iff ⟨s, .refl s⟩ t).mp ht
  rw [← hw, IsTotal.mutationWord_eq_foldl]
  refine upperBound_foldl_eq_of_local Subtype.val
    (fun k a ↦ hA.mutation a k) (fun k a ↦ hA.isMutation_mutation a k) Set.univ
    (fun a i j hij ↦ ?_) ⟨s, .refl s⟩ w
  exact (hA.isMutation_mutation a i).chartAlgebra_inf_inf_le_of_pairExchangeDivisibility
    (hA.isMutation_mutation a j) (hA.isMutation_mutation (hA.mutation a i) j) hij
    (hdiv a.val a.property hij)

/-- Under full column rank, the upper bound with all frozen coordinates inverted is
invariant across all reachable seeds. -/
theorem upperBound_eq_of_reachable (s : Seed c row u D)
    (hrank : LinearIndependent ℚ (s.state.exchange.matrix.map (Int.castRingHom ℚ)).col)
    {t : Seed c row u D} (ht : s.Reachable t) :
    t.upperBound Set.univ = s.upperBound Set.univ := by
  have hs : s.Admissible := admissible_iff.mpr fun k hk ↦ (hrank.ne_zero k (by
    ext i
    simp [Matrix.col_apply, hk i])).elim
  refine s.upperBound_eq_of_reachable_of_pairExchangeDivisibility hs
    (fun a ha i j hij hzero ↦ ?_) ht
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ha
  have hli : LinearIndependent ℚ (a.state.exchange.matrix.map (Int.castRingHom ℚ)).col := by
    rw [hw.state_eq, ExchangeData.mutationWord_exchange, ExchangeMatrix.mutationWord_matrix]
    exact (s.state.exchange.linearIndependent_col_matrixMutationWord_iff (R := ℚ) w).mpr hrank
  have hpair := (a.state.exchange.matrix.linearIndependent_col_int_of_rat hli).comp ![i, j]
    (Matrix.injective_pair_iff_ne.mpr hij)
  exact a.pairExchangeDivisibility_of_linearIndependent hij hzero (by
    convert hpair using 1
    funext k
    fin_cases k <;> rfl)

/-- Under full column rank, the upper bound equals the intersection of the reachable
chart algebras, with all frozen coordinates inverted on both sides. -/
theorem upperBound_eq_iInf_chartAlgebra_reachable (s : Seed c row u D)
    (hrank : LinearIndependent ℚ (s.state.exchange.matrix.map (Int.castRingHom ℚ)).col) :
    s.upperBound Set.univ =
      ⨅ (t : Seed c row u D) (_ : s.Reachable t), t.chartAlgebra Set.univ :=
  s.upperBound_eq_iInf_chartAlgebra_reachable_of_invariant Set.univ
    fun _ ht ↦ s.upperBound_eq_of_reachable hrank ht

end DivisionRing

end TauCeti.Seed
