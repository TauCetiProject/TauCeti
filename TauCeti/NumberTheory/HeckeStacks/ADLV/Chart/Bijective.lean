/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.Chart.Basic
import TauCeti.NumberTheory.HeckeStacks.ADLV.StratumNonempty

/-!
# The chart of a stratum of superbasic lattices is bijective

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}` and an element `ϖ` of valuation `1`,
let `σ` be a ring endomorphism of `K` preserving `v`, let `m` be coprime to `h`, and let
`Φ = TauCeti.ADLV.superbasicFrobenius m σ ϖ` be the superbasic Frobenius on `K^h`. Let `E = (A, φ)`
be an extended semi-module for `μ` with set of chart indices `V`. The *stratum* of `E` is the set of
the lattices `M` of Hodge type `μ` with set of leading indices `A` and function `φ_M = φ`.

Let `τ : k → K` pick one integral element in each residue class modulo the maximal ideal, for
instance the Teichmüller representatives when `K` is the fraction field of the Witt vectors of a
perfect field `k`. This file proves that `t ↦ E.chartLattice v σ ϖ (τ ∘ t)`
(`TauCeti.ExtendedSemiModule.chartLattice`) is a bijection onto the stratum from the set of
the `t ∈ k^V` whose chart lattice has Hodge type `μ`. This set is not empty, and it is all of `k^V`
if `E` is cyclic. This is the statement on points of [Vie06, Theorem 4.3], from which the dimension
`|V|` of the stratum is deduced. The field `K` need not be complete, `σ` need not be surjective and
`k` need not be algebraically closed.

## The proof

Let `n = φ a`. A vector `z` of leading index at least `c` with `z, ϖ^(-n) Φ z ∈ M` has leading index
at least `c + 1` if `φ c < n` (`TauCeti.ADLV.leadingIndices_superlevel`), and it can be changed to
one of leading index at least `c + 1` if `n ≤ φ c`.

*Injectivity.* Let `F` and `G` be chart families for `x` and `y` with the same lattice. By induction
on `j`, the vectors `F a` and `G a` agree up to leading index `a + j`, and `x` and `y` agree at the
`(a, c) ∈ V` with `c < a + j`. In the step, `F a - G a` is `(x - y) (a, a + j) G (a + j)` up to
leading index `a + j + 1`. If `(a, a + j) ∈ V`, then `φ (a + j) < φ a`, so that `a + j` is not the
leading index of `F a - G a`.

*Surjectivity.* Given `M`, one finds by induction on `j` coordinates `x`, a chart family `F` and
vectors `z a ∈ M` with `ϖ^(-φ a) Φ (z a) ∈ M` that agree with `F a` up to leading index `a + j`. If
`φ a ≤ φ (a + j)`, then `z a` can be changed to agree with any change of `F a`. Otherwise `F a` has
to be changed to `z a`. If `(a, a + j) ∈ V`, this is done by changing `x (a, a + j)`. If not, the
chart relation for `a` shows that the change of the predecessor of `a` has this effect.

## Main results

* `TauCeti.ExtendedSemiModule.eq_of_chartLattice_eq`: the coordinates are determined by the lattice.
* `TauCeti.ExtendedSemiModule.exists_chartLattice_eq`: all lattices of the stratum are chart
  lattices.
* `TauCeti.ExtendedSemiModule.bijOn_chartLattice`: the chart is bijective.
* `TauCeti.ExtendedSemiModule.IsCyclic.bijOn_chartLattice`: for cyclic `E` it is defined on `k^V`.
* `TauCeti.ExtendedSemiModule.exists_hasHodgeType_chartLattice`: its domain is not empty.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Theorem 4.3.
-/

public section

namespace TauCeti.ExtendedSemiModule

open ADLV Module Submodule

variable {m h : ℕ} {μ : Fin h → ℕ} {E : ExtendedSemiModule m h μ} {a : ℤ}
  {K : Type*} [Field K] [NeZero h] {v : AddValuation K (WithTop ℤ)} {σ : K →+* K} {ϖ : K}
  {x y : E.chartIndices → K} {F G : ℤ → Fin h → K} {J : ℕ}
  {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)}

/-- For a lattice `M` with function `φ_M = φ`, a vector `z` with `ϖ ^ (-n) Φ z ∈ M` of leading index
at least `c`, where `φ c < n`, has leading index at least `c + 1`. -/
private theorem mem_leadingIndexSubmodule_add_one_of_φ_lt (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hΦ : ∀ z ∈ M, superbasicFrobenius m σ ϖ z ∈ M)
    (hAM : leadingIndices v (M : Set (Fin h → K)) = E.A)
    (hφM : frobeniusDivisibility v m σ ϖ M = E.φ) {n : ℕ} {c : ℤ} (hc : E.φ c < n)
    {z : Fin h → K} (hz : z ∈ superlevel hσ m ϖ M n) (hzc : z ∈ leadingIndexSubmodule v h c) :
    z ∈ leadingIndexSubmodule v h (c + 1) := by
  refine mem_leadingIndexSubmodule_add_one_of_notMem (fun hmem => ?_) hz hzc
  rw [leadingIndices_superlevel hσ hϖ (hAM ▸ E.isNormalizedSemiModule.bddBelow) hΦ, hφM] at hmem
  exact hc.not_ge hmem

omit [NeZero h] in
/-- If the coordinates `x` vanish at the chart indices `(a, c)` with `c ≤ d`, then the third term of
the chart relation for `a` has leading index larger than `d`. -/
private theorem chartSum_mem_leadingIndexSubmodule_of_eq_zero (hx : ∀ p, 0 ≤ v (x p))
    (hF : ∀ c ∈ E.A, F c ∈ leadingIndexSubmodule v h c) {d : ℤ}
    (h0 : ∀ c (hc : (a, c) ∈ E.chartIndices), c ≤ d → x ⟨(a, c), hc⟩ = 0) :
    E.chartSum x F a ∈ leadingIndexSubmodule v h (d + 1) :=
  chartSum_mem_of_smul_mem fun c hc => by
    rcases le_or_gt c d with hcd | hcd
    · simp [h0 c hc hcd]
    · exact AddValuation.smul_mem_of_nonneg (hx _) (leadingIndexSubmodule_antitone
        (Int.add_one_le_of_lt hcd) (hF c (E.mem_chartIndices.mp hc).2.1))

omit [NeZero h] in
/-- If the coordinates `x` vanish at the chart indices `(a, c)` with `c < d`, then the third term of
the chart relation for `a` is `x (a, d) F d` up to leading index larger than `d`. -/
private theorem chartSum_sub_smul_mem_leadingIndexSubmodule_of_eq_zero (hx : ∀ p, 0 ≤ v (x p))
    (hF : ∀ c ∈ E.A, F c ∈ leadingIndexSubmodule v h c) {d : ℤ} (hd : (a, d) ∈ E.chartIndices)
    (h0 : ∀ c (hc : (a, c) ∈ E.chartIndices), c < d → x ⟨(a, c), hc⟩ = 0) :
    E.chartSum x F a - x ⟨(a, d), hd⟩ • F d ∈ leadingIndexSubmodule v h (d + 1) := by
  classical
  have hsingle : E.chartSum (Pi.single ⟨(a, d), hd⟩ (x ⟨(a, d), hd⟩)) F a =
      x ⟨(a, d), hd⟩ • F d := by
    rw [chartSum_eq_smul hd fun c hc hcd => by simp [hcd], Pi.single_eq_same]
  rw [← hsingle, ← Pi.sub_apply, ← chartSum_sub_left]
  refine chartSum_mem_leadingIndexSubmodule_of_eq_zero (fun p => ?_) hF fun c hc hcd => ?_
  · rcases eq_or_ne p ⟨(a, d), hd⟩ with rfl | hp
    · simp
    · simpa [hp] using hx p
  · rcases hcd.eq_or_lt with rfl | hcd
    · simp
    · simp [hcd.ne, h0 c hc hcd]

/-! ### The chart is injective -/

/-- If two chart families `F` and `G` agree to depth `j < J` at all elements of `A`, and to depth
`j + 1` at the predecessors of `a`, then `F a - G a` is the third term for the difference of the
coordinates, up to leading index `a + j + 1`. -/
private theorem sub_sub_chartSum_mem_leadingIndexSubmodule (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hx : ∀ p, 0 ≤ v (x p)) (hF : E.IsChartFamily v σ ϖ x J F) (hG : E.IsChartFamily v σ ϖ y J G)
    {j : ℕ} (hj : j < J) (hFG : ∀ a ∈ E.A, (F - G) a ∈ leadingIndexSubmodule v h (a + j))
    (ha : a ∈ E.A)
    (h1 : a - h ∈ E.A → (F - G) (a - h) ∈ leadingIndexSubmodule v h (a - h + (j + 1 : ℕ)))
    (h2 : a ∈ residueBasis h E.A → a ≠ E.chartTop → (F - G) (a - m + E.chartShift * h) ∈
      leadingIndexSubmodule v h (a - m + E.chartShift * h + (j + 1 : ℕ))) :
    (F - G) a - E.chartSum (x - y) G a ∈ leadingIndexSubmodule v h (a + (j + 1 : ℕ)) := by
  have hle : a + (j + 1 : ℕ) ≤ a + J := by gcongr; exact hj
  convert add_mem (add_mem (leadingIndexSubmodule_antitone hle
    (hF.sub_sub_chartStep_mem_leadingIndexSubmodule hG ha))
    (chartSum_mem_leadingIndexSubmodule (a := a) hx hFG))
    (chartStep_mem_leadingIndexSubmodule hσ hϖ ha h1 h2) using 1
  simp only [chartSum_sub, chartSum_sub_left, Pi.sub_apply]
  abel

/-- The induction step for the injectivity of the chart: if two coordinate vectors have the same
chart lattice, then their chart families agree to every depth `j`, and the coordinates agree at all
chart indices `(a, c)` with `c < a + j`. -/
private theorem sub_mem_and_eq_of_chartLattice_eq (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hmh : m.Coprime h) (hx : ∀ p, 0 ≤ v (x p)) (hy : ∀ p, 0 ≤ v (y p))
    (hxy : ∀ p, 0 < v (x p - y p) → x p = y p)
    (hφ : frobeniusDivisibility v m σ ϖ (E.chartLattice v σ ϖ x) = E.φ)
    (heq : E.chartLattice v σ ϖ x = E.chartLattice v σ ϖ y) (hJ : E.chartDepth ≤ J)
    (hF : E.IsChartFamily v σ ϖ x J F) (hG : E.IsChartFamily v σ ϖ y J G) {j : ℕ} (hj : j ≤ J) :
    ∀ a ∈ E.A, (F - G) a ∈ leadingIndexSubmodule v h (a + j) ∧
      ∀ c (hc : (a, c) ∈ E.chartIndices), c < a + j → x ⟨(a, c), hc⟩ = y ⟨(a, c), hc⟩ := by
  induction j with
  | zero =>
    refine fun a ha => ⟨by simpa using sub_mem (hF.mem a ha) (hG.mem a ha), fun c hc hca => ?_⟩
    have := (E.mem_chartIndices.mp hc).2.2.1
    simp only [Nat.cast_zero, add_zero] at hca this
    omega
  | succ j ih =>
    have ih := ih (by omega)
    refine chart_induction hmh fun a ha h1 h2 => ?_
    have hv (p) : 0 ≤ v ((x - y) p) := v.map_le_sub (hx p) (hy p)
    have h0 (c : ℤ) (hc : (a, c) ∈ E.chartIndices) (hca : c < a + j) :
        (x - y) ⟨(a, c), hc⟩ = 0 := sub_eq_zero.mpr ((ih a ha).2 c hc hca)
    -- Up to larger leading index `F a - G a` is the third term for `x - y`.
    have hsub := sub_sub_chartSum_mem_leadingIndexSubmodule hσ hϖ hx hF hG hj
      (fun c hc => (ih c hc).1) ha (fun h => (h1 h).1) fun hb hne => (h2 hb hne).1
    rw [Nat.cast_succ, ← add_assoc] at hsub ⊢
    by_cases hV : (a, a + (j : ℤ)) ∈ E.chartIndices
    · have hlt := (E.mem_chartIndices.mp hV).2.2.2.1
      have hajA := (E.mem_chartIndices.mp hV).2.1
      obtain ⟨n, hn⟩ := E.exists_φ_eq_coe ha
      have hmem : (F - G) a ∈ leadingIndexSubmodule v h (a + j + 1) :=
        mem_leadingIndexSubmodule_add_one_of_φ_lt hσ hϖ
          (fun _ => superbasicFrobenius_mem_chartLattice hσ hϖ hmh hx)
          (leadingIndices_chartLattice hσ hϖ hmh hx)
          hφ (hn ▸ hlt)
          (sub_mem (hF.mem_superlevel hσ hϖ hmh hx hJ hn.ge)
            (heq ▸ hG.mem_superlevel hσ hϖ hmh hy hJ hn.ge)) (ih a ha).1
      have hsmul : (x - y) ⟨_, hV⟩ • G (a + j) ∈ leadingIndexSubmodule v h (a + j + 1) := by
        convert sub_mem (sub_mem hmem hsub)
          (chartSum_sub_smul_mem_leadingIndexSubmodule_of_eq_zero hv hG.mem hV h0) using 1
        abel
      have hpos : 0 < v ((x - y) ⟨_, hV⟩) := by
        refine (hv _).lt_of_ne fun h0 => ?_
        rw [mem_leadingIndexSubmodule, leadingIndex_smul (k := 0) h0.symm,
          hG.leadingIndex_eq (E.chartDepth_pos.trans_le hJ).ne' hσ hϖ hmh hy _ hajA,
          ← WithTop.coe_add, WithTop.coe_le_coe] at hsmul
        omega
      refine ⟨hmem, fun c hc hca => ?_⟩
      rcases (Int.lt_add_one_iff.mp hca).eq_or_lt with rfl | hca
      exacts [hxy _ hpos, (ih a ha).2 c hc hca]
    · refine ⟨?_, fun c hc hca => (ih a ha).2 c hc ((Int.lt_add_one_iff.mp hca).lt_of_ne ?_)⟩
      · rw [← sub_add_cancel ((F - G) a) (E.chartSum (x - y) G a)]
        refine add_mem hsub (chartSum_mem_leadingIndexSubmodule_of_eq_zero hv hG.mem fun c hc hca =>
          h0 c hc (hca.lt_of_ne ?_))
        rintro rfl
        exact hV hc
      · rintro rfl
        exact hV hc

/-- **The chart is injective.** Let `x` and `y` be integral coordinates that are equal wherever they
are congruent modulo the maximal ideal. If they have the same chart lattice `M`, and `φ_M = φ`, then
`x = y`. The last condition holds if `M` has Hodge type `μ`
(`TauCeti.ExtendedSemiModule.frobeniusDivisibility_chartLattice`). -/
theorem eq_of_chartLattice_eq (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (hmh : m.Coprime h)
    (hx : ∀ p, 0 ≤ v (x p)) (hy : ∀ p, 0 ≤ v (y p)) (hxy : ∀ p, 0 < v (x p - y p) → x p = y p)
    (hφ : frobeniusDivisibility v m σ ϖ (E.chartLattice v σ ϖ x) = E.φ)
    (heq : E.chartLattice v σ ϖ x = E.chartLattice v σ ϖ y) : x = y := by
  funext ⟨⟨a, c⟩, hc⟩
  let J := E.chartDepth + (c - a + 1).toNat
  obtain ⟨F, hF⟩ := exists_isChartFamily hσ hϖ hmh hx J
  obtain ⟨G, hG⟩ := exists_isChartFamily hσ hϖ hmh hy J
  refine (sub_mem_and_eq_of_chartLattice_eq hσ hϖ hmh hx hy hxy hφ heq (Nat.le_add_right _ _) hF hG
    le_rfl a (E.mem_chartIndices.mp hc).1).2 c hc ?_
  omega

/-! ### The chart is surjective -/

section Predecessor

variable {j : ℕ} (hmh : m.Coprime h) (haj : E.φ (a + j) < E.φ a)
  (hV : (a, a + (j : ℤ)) ∉ E.chartIndices)
include haj hV

omit [NeZero h] in
/-- If `φ (a + j) < φ a` and `(a, a + j)` is not a chart index, then `φ (a + j) ≤ φ (a - h)`. -/
private theorem φ_add_le_φ_sub : E.φ (a + j) ≤ E.φ (a - h) := by
  by_contra! hlt
  refine hV (E.mem_chartIndices.mpr
    ⟨E.φ_ne_bot_iff.mp (ne_bot_of_gt haj), E.φ_ne_bot_iff.mp (ne_bot_of_gt hlt), ?_, haj, hlt⟩)
  rcases eq_or_ne j 0 with rfl | hj
  · simp at haj
  · simp only
    omega

include hmh

omit [NeZero h] in
/-- The greatest element of the residue basis does not have the property of
`TauCeti.ExtendedSemiModule.φ_add_le_φ_sub`. -/
private theorem ne_chartTop : a ≠ E.chartTop := by
  rintro rfl
  have hle := φ_add_le_φ_sub haj hV
  rw [(E.φ_eq_bot_iff _).mpr (mem_residueBasis.mp E.chartTop_mem_residueBasis).2, le_bot_iff,
    E.φ_eq_bot_iff] at hle
  exact hle (Ici_chartTop_subset hmh (by simp))

/-- If `φ (a + j) < φ a` and `(a, a + j)` is not a chart index, then the first inequality also holds
for the predecessor of `a`. So two families that agree where the inequality holds have the same
first term at `a`. -/
private theorem chartStep_eq_of_notMem
    (hFG : ∀ a ∈ E.A, E.φ (a + j) < E.φ a → F a = G a) :
    E.chartStep σ ϖ F a = E.chartStep σ ϖ G a := by
  have hA := E.isNormalizedSemiModule
  have ha : a ∈ E.A := E.φ_ne_bot_iff.mp (ne_bot_of_gt haj)
  have hle := φ_add_le_φ_sub haj hV
  refine chartStep_congr ha (fun hah => hFG _ hah ?_) fun hb _ => ?_
  · by_cases hahj : a - h + j ∈ E.A
    · have hlt := E.φ_lt_φ_add_h hahj
      rw [show a - h + j + h = a + j by ring] at hlt
      exact hlt.trans_le hle
    · rw [(E.φ_eq_bot_iff _).mpr hahj, bot_lt_iff_ne_bot]
      exact E.φ_ne_bot_iff.mpr hah
  · have hbA := Ici_add_chartShift_subset hmh hb Set.self_mem_Ici
    refine hFG _ hbA (lt_of_not_ge fun hge => ?_)
    rw [(E.φ_eq_bot_iff _).mpr (mem_residueBasis.mp hb).2, le_bot_iff, E.φ_eq_bot_iff] at hle
    rw [φ_add_mul_eq_of_chartShift_le hmh hb le_rfl] at hge
    have hcA := E.φ_ne_bot_iff.mp (ne_bot_of_le_ne_bot (WithBot.natCast_ne_bot _) hge)
    refine hle ?_
    convert (add_sub_mul_mem_iff_le_semiModuleJump E.h_pos hA.bddBelow hA.add_h_mem
      (hA.add_m_mem _ hcA) E.chartShift).mpr
        (by exact_mod_cast hge.trans (E.φ_le_semiModuleJump _ hcA)) using 1
    ring

end Predecessor

section Surjective

variable (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (hmh : m.Coprime h)
  (hΦ : ∀ z ∈ M, superbasicFrobenius m σ ϖ z ∈ M)
  (hAM : leadingIndices v (M : Set (Fin h → K)) = E.A)
  (hφM : frobeniusDivisibility v m σ ϖ M = E.φ) {z D : ℤ → Fin h → K} {j : ℕ}
include hσ hϖ hmh

/-- Let `D` be a family with `D a` of leading index at least `a + j`. The coordinates `x` can be
changed at the chart indices `(a, a + j)` in such a way that the third terms for a chart family `F`
change there by `D a - chartStep D a`, up to larger leading index. -/
private theorem exists_coordinates {C : Set K} (hC : ∀ c ∈ C, 0 ≤ v c)
    (hC' : ∀ c, 0 ≤ v c → ∃ d ∈ C, 0 < v (c - d)) (hx : ∀ p, x p ∈ C)
    (hF : E.IsChartFamily v σ ϖ x (j + 1) F)
    (hD : ∀ a ∈ E.A, D a ∈ leadingIndexSubmodule v h (a + j)) :
    ∃ y : E.chartIndices → K, (∀ p, y p ∈ C) ∧ (∀ p, p.val.2 ≠ p.val.1 + (j : ℤ) → y p = x p) ∧
      ∀ a (hV : (a, a + (j : ℤ)) ∈ E.chartIndices),
        D a - E.chartStep σ ϖ D a - (y ⟨_, hV⟩ - x ⟨_, hV⟩) • F (a + j) ∈
          leadingIndexSubmodule v h (a + j + 1) := by
  have hx' (p) := hC _ (hx p)
  have (p : E.chartIndices) : ∃ d ∈ C, (p.val.2 ≠ p.val.1 + j → d = x p) ∧
      (p.val.2 = p.val.1 + j → D p.val.1 - E.chartStep σ ϖ D p.val.1 - (d - x p) • F p.val.2 ∈
        leadingIndexSubmodule v h (p.val.2 + 1)) := by
    obtain ⟨⟨a, c⟩, hp⟩ := p
    obtain ⟨ha, hcA, -⟩ := E.mem_chartIndices.mp hp
    rcases ne_or_eq c (a + j) with hc | rfl
    · exact ⟨_, hx ⟨_, hp⟩, fun _ => rfl, fun h => absurd h hc⟩
    · have hlead := hF.leadingIndex_eq (Nat.succ_ne_zero j) hσ hϖ hmh hx' _ hcA
      obtain ⟨w, hw, hwD⟩ := exists_mem_sub_mem_leadingIndexSubmodule_add_one
        (M := span (AddValuation.toValuation v).integer {F (a + j)})
        (mem_leadingIndices.mpr ⟨_, mem_span_singleton_self _, hlead⟩)
        (sub_mem (hD a ha) (chartStep_mem_leadingIndexSubmodule hσ hϖ ha (hD _) fun hb _ =>
          hD _ (Ici_add_chartShift_subset hmh hb Set.self_mem_Ici)))
      obtain ⟨r, rfl⟩ := mem_span_singleton.mp hw
      obtain ⟨d, hdC, hd⟩ := hC' (x ⟨_, hp⟩ + r)
        (v.map_le_add (hx' _) ((AddValuation.mem_integer_toValuation_iff v).mp r.property))
      refine ⟨d, hdC, fun h => absurd rfl h, fun _ => ?_⟩
      convert add_mem hwD (smul_mem_leadingIndexSubmodule_add_one hd (hF.mem _ hcA)) using 1
      simp only [Subring.smul_def, sub_smul, add_smul]
      abel
  choose y hyC hyne hyeq using this
  exact ⟨y, hyC, hyne, fun a hV => hyeq ⟨_, hV⟩ rfl⟩

include hΦ hAM hφM

omit hmh in
/-- Let `z a ∈ M` have divisibility at least `φ a`. If `w a` is any vector that agrees with `z a` up
to leading index `a + j`, then `z a` can be changed so as to agree with `w a` up to leading index
`a + j + 1`, except possibly if `φ (a + j) < φ a`. -/
private theorem exists_sub_mem_leadingIndexSubmodule_add_one
    (hz : ∀ a ∈ E.A, ∀ n : ℕ, n ≤ E.φ a → z a ∈ superlevel hσ m ϖ M n) {w : ℤ → Fin h → K}
    (hzw : ∀ a ∈ E.A, (z - w) a ∈ leadingIndexSubmodule v h (a + j))
    (hw : ∀ a ∈ E.A, E.φ (a + j) < E.φ a → w a = z a) :
    ∃ z' : ℤ → Fin h → K, (∀ a ∈ E.A, ∀ n : ℕ, n ≤ E.φ a → z' a ∈ superlevel hσ m ϖ M n) ∧
      ∀ a ∈ E.A, (z' - w) a ∈ leadingIndexSubmodule v h (a + (j + 1 : ℕ)) := by
  have (a : ℤ) : ∃ y, a ∈ E.A → (∀ n : ℕ, n ≤ E.φ a → y ∈ superlevel hσ m ϖ M n) ∧
      y - w a ∈ leadingIndexSubmodule v h (a + (j + 1 : ℕ)) := by
    by_cases ha : a ∈ E.A
    · by_cases haj : E.φ (a + j) < E.φ a
      · exact ⟨z a, fun _ => ⟨hz a ha, by rw [hw a ha haj, sub_self]; exact zero_mem _⟩⟩
      · obtain ⟨n, hn⟩ := E.exists_φ_eq_coe ha
        have hmem : a + j ∈ leadingIndices v (superlevel hσ m ϖ M n : Set (Fin h → K)) := by
          rw [leadingIndices_superlevel hσ hϖ (hAM ▸ E.isNormalizedSemiModule.bddBelow) hΦ, hφM]
          exact hn ▸ not_lt.mp haj
        obtain ⟨y, hy, hyz⟩ := exists_mem_sub_mem_leadingIndexSubmodule_add_one hmem (hzw a ha)
        refine ⟨z a - y, fun _ => ⟨fun k hk => superlevel_antitone hσ hϖ
          (by rw [hn] at hk; exact_mod_cast hk) (sub_mem (hz a ha n hn.ge) hy), ?_⟩⟩
        rw [Nat.cast_succ, ← add_assoc]
        convert hyz using 1
        simp only [Pi.sub_apply]
        abel
    · exact ⟨0, fun h => absurd h ha⟩
  choose z' hz' using this
  exact ⟨z', fun a ha => (hz' a ha).1, fun a ha => (hz' a ha).2⟩

/-- Let `z a ∈ M` have divisibility at least `φ a`. If `φ (a + j) < φ a` and `(a, a + j)` is not a
chart index, then `a + j` is not a leading index of `z a - chartStep z a - chartSum x z a`. -/
private theorem sub_chartStep_sub_chartSum_mem_leadingIndexSubmodule (hx : ∀ p, 0 ≤ v (x p))
    (hz : ∀ a ∈ E.A, ∀ n : ℕ, n ≤ E.φ a → z a ∈ superlevel hσ m ϖ M n)
    (haj : E.φ (a + j) < E.φ a) (hV : (a, a + (j : ℤ)) ∉ E.chartIndices)
    (hB : z a - E.chartStep σ ϖ z a - E.chartSum x z a ∈ leadingIndexSubmodule v h (a + j)) :
    z a - E.chartStep σ ϖ z a - E.chartSum x z a ∈ leadingIndexSubmodule v h (a + j + 1) := by
  have ha : a ∈ E.A := E.φ_ne_bot_iff.mp (ne_bot_of_gt haj)
  have hle := φ_add_le_φ_sub haj hV
  have hzM (c : ℤ) (hc : c ∈ E.A) : z c ∈ M := by
    obtain ⟨n, hn⟩ := E.exists_φ_eq_coe hc
    exact superlevel_le hσ n (hz c hc n hn.ge)
  by_cases hah : a - h ∈ E.A
  · -- All terms have divisibility at least `φ (a - h) + 1`, which is larger than `φ (a + j)`.
    obtain ⟨k, hk⟩ := E.exists_φ_eq_coe hah
    have hka := E.φ_add_h (a - h)
    rw [sub_add_cancel, hk] at hka
    refine mem_leadingIndexSubmodule_add_one_of_φ_lt hσ hϖ hΦ hAM hφM (n := k + 1)
      ((hle.trans hk.le).trans_lt (by exact_mod_cast k.lt_succ_self))
      (sub_mem (sub_mem (hz a ha _ (by exact_mod_cast hka)) ?_) (chartSum_mem hx fun c hc => ?_)) hB
    · rw [chartStep_of_sub_mem hah, smul_mem_superlevel_succ_iff hσ hϖ (hzM _ hah)]
      exact hz _ hah k hk.ge
    · obtain ⟨-, hcA, -, -, hlt⟩ := E.mem_chartIndices.mp hc
      refine hz c hcA _ ?_
      obtain ⟨n, hn⟩ := E.exists_φ_eq_coe hcA
      rw [hk, hn] at hlt
      rw [hn]
      exact_mod_cast hlt
  · -- All terms lie in `M`, and `a + j ∉ A`.
    have haB := mem_residueBasis.mpr ⟨ha, hah⟩
    rw [(E.φ_eq_bot_iff _).mpr hah, le_bot_iff, E.φ_eq_bot_iff, ← hAM] at hle
    refine mem_leadingIndexSubmodule_add_one_of_notMem hle
      (sub_mem (sub_mem (hzM a ha) ?_) (chartSum_mem hx fun c hc =>
        hzM c (E.mem_chartIndices.mp hc).2.1)) hB
    rw [chartStep_of_mem_residueBasis haB (ne_chartTop hmh haj hV)]
    exact ((mem_superlevel hσ).mp (hz _ (Ici_add_chartShift_subset hmh haB Set.self_mem_Ici) _
      (φ_add_mul_eq_of_chartShift_le hmh haB le_rfl).ge)).2

/-- Let the vectors `z a ∈ M` have divisibility at least `φ a` and agree with the chart family `F`
to depth `j`. If `φ (a + j) < φ a` and `(a, a + j)` is not a chart index, then the values of `z - F`
at `a` and its predecessor are related to depth `j + 1`. -/
private theorem sub_sub_chartStep_mem_leadingIndexSubmodule_of_notMem (hx : ∀ p, 0 ≤ v (x p))
    (hF : E.IsChartFamily v σ ϖ x (j + 1) F)
    (hz : ∀ a ∈ E.A, ∀ n : ℕ, n ≤ E.φ a → z a ∈ superlevel hσ m ϖ M n)
    (hzF : ∀ a ∈ E.A, (z - F) a ∈ leadingIndexSubmodule v h (a + j))
    (haj : E.φ (a + j) < E.φ a) (hV : (a, a + (j : ℤ)) ∉ E.chartIndices) :
    (z - F) a - E.chartStep σ ϖ (z - F) a ∈ leadingIndexSubmodule v h (a + j + 1) := by
  have ha : a ∈ E.A := E.φ_ne_bot_iff.mp (ne_bot_of_gt haj)
  have hrel := hF.relation a ha
  have hsum := chartSum_mem_leadingIndexSubmodule (a := a) hx hzF
  rw [Nat.cast_succ, ← add_assoc] at hrel
  rw [← add_assoc] at hsum
  have hdiff : (z - F) a - E.chartStep σ ϖ (z - F) a =
      z a - E.chartStep σ ϖ z a - E.chartSum x z a + (E.chartSum x (z - F) a -
        (F a - (E.chartStep σ ϖ F a + E.chartStart ϖ a + E.chartSum x F a))) := by
    simp only [chartStep_sub, chartSum_sub, Pi.sub_apply,
      chartStart_of_ne (ne_chartTop hmh haj hV)]
    abel
  rw [hdiff]
  refine add_mem
    (sub_chartStep_sub_chartSum_mem_leadingIndexSubmodule hσ hϖ hmh hΦ hAM hφM hx hz haj hV ?_)
    (sub_mem hsum hrel)
  rw [← sub_eq_iff_eq_add] at hdiff
  rw [← hdiff]
  exact sub_mem (sub_mem (hzF a ha) (chartStep_mem_leadingIndexSubmodule hσ hϖ ha (hzF _)
    fun hb _ => hzF _ (Ici_add_chartShift_subset hmh hb Set.self_mem_Ici)))
    (leadingIndexSubmodule_antitone (Int.le_add_one le_rfl) (sub_mem hsum hrel))

/-- The induction step for the surjectivity of the chart: the coordinates can be changed so that a
chart family agrees to depth `j + 1` with vectors `z a ∈ M` of divisibility at least `φ a`. -/
private theorem exists_isChartFamily_succ {C : Set K} (hC : ∀ c ∈ C, 0 ≤ v c)
    (hC' : ∀ c, 0 ≤ v c → ∃ d ∈ C, 0 < v (c - d)) (hx : ∀ p, x p ∈ C)
    (hF : E.IsChartFamily v σ ϖ x (j + 1) F)
    (hz : ∀ a ∈ E.A, ∀ n : ℕ, n ≤ E.φ a → z a ∈ superlevel hσ m ϖ M n)
    (hzF : ∀ a ∈ E.A, (z - F) a ∈ leadingIndexSubmodule v h (a + j)) :
    ∃ (y : E.chartIndices → K) (F' z' : ℤ → Fin h → K), (∀ p, y p ∈ C) ∧
      E.IsChartFamily v σ ϖ y (j + 1 + 1) F' ∧
      (∀ a ∈ E.A, ∀ n : ℕ, n ≤ E.φ a → z' a ∈ superlevel hσ m ϖ M n) ∧
      ∀ a ∈ E.A, (z' - F') a ∈ leadingIndexSubmodule v h (a + (j + 1 : ℕ)) := by
  classical
  have hx' (p) := hC _ (hx p)
  -- The change `D` of `F` is prescribed where `z a` cannot be changed to depth `j`.
  obtain ⟨D, hD⟩ := exists_eq_apply_chartStep (E := E) hmh σ ϖ
    fun a w => if E.φ (a + j) < E.φ a then (z - F) a else w
  have hDz (a : ℤ) (ha : a ∈ E.A) (haj : E.φ (a + j) < E.φ a) : D a = (z - F) a := by
    rw [hD a ha, ite_eq_left haj]
  have hDj : ∀ a ∈ E.A, D a ∈ leadingIndexSubmodule v h (a + j) := by
    refine chart_induction hmh fun a ha h1 h2 => ?_
    rw [hD a ha]
    split_ifs
    exacts [hzF a ha, chartStep_mem_leadingIndexSubmodule hσ hϖ ha h1 h2]
  obtain ⟨y, hyC, hyne, hyeq⟩ := exists_coordinates hσ hϖ hmh hC hC' hx hF hDj
  have hy (p) := hC _ (hyC p)
  have hv (p) : 0 ≤ v ((y - x) p) := v.map_le_sub (hy p) (hx' p)
  have hchange : ∀ a ∈ E.A, D a - E.chartStep σ ϖ D a - E.chartSum (y - x) F a ∈
      leadingIndexSubmodule v h (a + j + 1) := by
    intro a ha
    by_cases hV : (a, a + (j : ℤ)) ∈ E.chartIndices
    · convert sub_mem (hyeq a hV)
        (chartSum_sub_smul_mem_leadingIndexSubmodule_of_eq_zero hv hF.mem hV fun c hc hca =>
          sub_eq_zero.mpr (hyne ⟨_, hc⟩ hca.ne)) using 1
      simp only [Pi.sub_apply]
      abel
    · refine sub_mem ?_ (chartSum_mem_leadingIndexSubmodule_of_eq_zero hv hF.mem fun c hc _ =>
        sub_eq_zero.mpr (hyne ⟨_, hc⟩ fun hcj => hV ((show c = a + j from hcj) ▸ hc)))
      by_cases haj : E.φ (a + j) < E.φ a
      · rw [hDz a ha haj, chartStep_eq_of_notMem hmh haj hV hDz]
        exact sub_sub_chartStep_mem_leadingIndexSubmodule_of_notMem hσ hϖ hmh hΦ hAM hφM hx' hF hz
          hzF haj hV
      · rw [sub_eq_zero.mpr ((hD a ha).trans (ite_eq_right haj))]
        exact zero_mem _
  -- The family `F + D` is a chart family for the new coordinates to depth `j + 1`.
  have hFD : E.IsChartFamily v σ ϖ y (j + 1) (F + D) := by
    refine ⟨fun a ha => add_mem (hF.mem a ha)
      (leadingIndexSubmodule_antitone (by omega) (hDj a ha)), fun a ha => ?_⟩
    have h2 := hchange a ha
    rw [add_assoc] at h2
    convert sub_mem (add_mem (hF.relation a ha) h2)
      (chartSum_mem_leadingIndexSubmodule (a := a) hy hDj) using 1
    simp only [chartStep_add, chartSum_add, chartSum_sub_left, Pi.add_apply, Pi.sub_apply]
    abel
  obtain ⟨F', hF'⟩ := exists_isChartFamily (σ := σ) hσ hϖ hmh hy (j + 1 + 1)
  obtain ⟨z', hz', hz'F⟩ := exists_sub_mem_leadingIndexSubmodule_add_one hσ hϖ hΦ hAM hφM hz
    (w := F + D) (fun a ha => by simpa [sub_sub] using sub_mem (hzF a ha) (hDj a ha))
    fun a ha haj => by simp [hDz a ha haj]
  refine ⟨y, F', z', hyC, hF', hz', fun a ha => ?_⟩
  rw [Pi.sub_apply, ← sub_add_sub_cancel _ ((F + D) a)]
  exact add_mem (hz'F a ha) (hFD.sub_mem_leadingIndexSubmodule (hF'.mono (Nat.le_succ _)) hσ hϖ hmh
    hy a ha)

/-- **The chart is surjective.** Let `C` be a set of elements of `K` that meets every residue class
modulo the maximal ideal. Every lattice `M` stable under the superbasic Frobenius with set of
leading indices `A` and function `φ_M = φ` is a chart lattice with integral coordinates in `C`. -/
theorem exists_chartLattice_eq {C : Set K} (hC : ∀ c, 0 ≤ v c → ∃ d ∈ C, 0 < v (c - d)) :
    ∃ x : E.chartIndices → K, (∀ p, x p ∈ C ∧ 0 ≤ v (x p)) ∧ E.chartLattice v σ ϖ x = M := by
  -- The elements of `C` that are congruent to integral elements are integral.
  have hC' (c : K) (hc : 0 ≤ v c) : ∃ d, (d ∈ C ∧ 0 ≤ v d) ∧ 0 < v (c - d) := by
    obtain ⟨d, hdC, hd⟩ := hC c hc
    exact ⟨d, ⟨hdC, by simpa using v.map_le_sub hc hd.le⟩, hd⟩
  have key (j : ℕ) : ∃ (x : E.chartIndices → K) (F z : ℤ → Fin h → K),
      (∀ p, x p ∈ C ∧ 0 ≤ v (x p)) ∧ E.IsChartFamily v σ ϖ x (j + 1) F ∧
      (∀ a ∈ E.A, ∀ n : ℕ, n ≤ E.φ a → z a ∈ superlevel hσ m ϖ M n) ∧
      ∀ a ∈ E.A, (z - F) a ∈ leadingIndexSubmodule v h (a + j) := by
    induction j with
    | zero =>
      obtain ⟨d, hd, -⟩ := hC' 0 (by simp)
      obtain ⟨F, hF⟩ := exists_isChartFamily (E := E) (x := fun _ => d) hσ hϖ hmh
        (fun _ => hd.2) 1
      exact ⟨fun _ => d, F, 0, fun _ => hd, hF, fun _ _ _ _ => zero_mem _,
        fun a ha => by simpa using hF.mem a ha⟩
    | succ j ih =>
      obtain ⟨x, F, z, hx, hF, hz, hzF⟩ := ih
      exact exists_isChartFamily_succ hσ hϖ hmh hΦ hAM hφM (C := {d | d ∈ C ∧ 0 ≤ v d})
        (fun _ hd => hd.2) hC' hx hF hz hzF
  obtain ⟨x, F, z, hx, hF, hz, hzF⟩ := key E.chartDepth
  have hx' (p) := (hx p).2
  refine ⟨x, hx, eq_of_le_of_leadingIndices_subset ?_ ?_⟩
  · rw [← hF.span_image_eq (Nat.le_succ _) hσ hϖ hmh hx', span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := E.exists_φ_eq_coe ha
    rw [SetLike.mem_coe, ← sub_sub_cancel (z a) (F a)]
    exact sub_mem (superlevel_le hσ n (hz a ha n hn.ge)) (mem_of_Ici_subset_leadingIndices
      ((Ici_chartTop_subset hmh).trans hAM.superset)
      (mem_leadingIndexSubmodule.mp
        (leadingIndexSubmodule_add_le_leadingIndexSubmodule_chartTop le_rfl ha (hzF a ha))))
  · rw [hAM, leadingIndices_chartLattice hσ hϖ hmh hx']

end Surjective

/-! ### The chart is bijective -/

section Bijective

variable {k : Type*} {τ : k → K} (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (hmh : m.Coprime h)
  (hτ : ∀ t, 0 ≤ v (τ t)) (hτ' : ∀ c, 0 ≤ v c → ∃! t, 0 < v (c - τ t))
include hσ hϖ hmh hτ hτ'

/-- **Viehmann's chart** ([Vie06, Theorem 4.3], on points). Let `σ` preserve `v`, let `v(ϖ) = 1`,
let `m` be coprime to `h`, and let `τ : k → K` pick one integral element in each residue class
modulo the maximal ideal. Then `t ↦ E.chartLattice v σ ϖ (τ ∘ t)` is a bijection from the set of the
`t ∈ k^V` whose chart lattice has Hodge type `μ` onto the set of the lattices of Hodge type `μ` with
set of leading indices `E.A` and function `φ_M = E.φ`. -/
theorem bijOn_chartLattice :
    Set.BijOn (fun t : E.chartIndices → k => E.chartLattice v σ ϖ (τ ∘ t))
      {t | HasHodgeType v (superbasicFrobenius m σ ϖ) ϖ μ (E.chartLattice v σ ϖ (τ ∘ t))}
      {M | HasHodgeType v (superbasicFrobenius m σ ϖ) ϖ μ M ∧
        leadingIndices v (M : Set (Fin h → K)) = E.A ∧
        frobeniusDivisibility v m σ ϖ M = E.φ} := by
  refine ⟨fun t ht => ⟨ht, leadingIndices_chartLattice hσ hϖ hmh fun _ => hτ _,
    frobeniusDivisibility_chartLattice hσ hϖ hmh (fun _ => hτ _) ht⟩, fun t ht t' _ heq => ?_, ?_⟩
  · have hinj {r s : k} (hrs : 0 < v (τ r - τ s)) : r = s :=
      (hτ' (τ r) (hτ r)).unique (by simp) hrs
    funext p
    refine hinj ?_
    rw [show τ (t p) = τ (t' p) from congrFun (eq_of_chartLattice_eq hσ hϖ hmh (fun _ => hτ _)
      (fun _ => hτ _) (fun p hp => congrArg τ (hinj hp))
      (frobeniusDivisibility_chartLattice hσ hϖ hmh (fun _ => hτ _) ht) heq) p]
    simp
  · rintro M ⟨hM, hAM, hφM⟩
    obtain ⟨x, hx, rfl⟩ := exists_chartLattice_eq hσ hϖ hmh
      (fun _ hz => hM.apply_mem hσ (zero_le_one.trans_eq hϖ.symm) hz) hAM hφM
      (C := Set.range τ)
      fun c hc => (hτ' c hc).exists.elim fun t ht => ⟨_, ⟨t, rfl⟩, ht⟩
    choose t ht using fun p => (hx p).1
    obtain rfl : τ ∘ t = x := funext ht
    exact ⟨t, hM, rfl⟩

/-- For a cyclic extended semi-module, the chart is a bijection from `k^V` onto the set of the
lattices of Hodge type `μ` with set of leading indices `E.A` and function `φ_M = E.φ`
([Vie06, Theorem 4.3], on points). -/
theorem IsCyclic.bijOn_chartLattice (hE : E.IsCyclic) :
    Set.BijOn (fun t : E.chartIndices → k => E.chartLattice v σ ϖ (τ ∘ t)) Set.univ
      {M | HasHodgeType v (superbasicFrobenius m σ ϖ) ϖ μ M ∧
        leadingIndices v (M : Set (Fin h → K)) = E.A ∧
        frobeniusDivisibility v m σ ϖ M = E.φ} := by
  have huniv : {t : E.chartIndices → k | HasHodgeType v (superbasicFrobenius m σ ϖ) ϖ μ
      (E.chartLattice v σ ϖ (τ ∘ t))} = Set.univ :=
    Set.eq_univ_of_forall fun t => hE.hasHodgeType_chartLattice hσ hϖ hmh fun _ => hτ _
  exact huniv ▸ ExtendedSemiModule.bijOn_chartLattice hσ hϖ hmh hτ hτ'

/-- The domain of the chart is not empty: the chart lattice has Hodge type `μ` for some
`t ∈ k^V`. -/
theorem exists_hasHodgeType_chartLattice : ∃ t : E.chartIndices → k,
    HasHodgeType v (superbasicFrobenius m σ ϖ) ϖ μ (E.chartLattice v σ ϖ (τ ∘ t)) := by
  obtain ⟨M, hM⟩ := E.exists_hasHodgeType (σ := σ) hσ hϖ hmh
  obtain ⟨t, ht, -⟩ := (bijOn_chartLattice hσ hϖ hmh hτ hτ').surjOn hM
  exact ⟨t, ht⟩

end Bijective

end TauCeti.ExtendedSemiModule
