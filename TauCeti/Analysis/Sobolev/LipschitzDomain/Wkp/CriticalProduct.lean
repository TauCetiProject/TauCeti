/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Convergence
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.MeasureTheory.Function.Lp.BoundedConvergence
import TauCeti.Analysis.Sobolev.GraphStep.Derivative
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.NatCastDiv

/-!
# Products of Sobolev functions at critical exponents

Let `Ω` be a bounded Lipschitz domain in dimension `d`. The spaces `W^{n, d/(n+a)}(Ω)` with a fixed
integer `a` have the same scaling, and the derivatives of order `j ≤ n` of their elements lie in
`L^{d/(j+a)}(Ω)` by the Sobolev embedding, except that for `a = 0` the function itself need not be
bounded. This file shows that these spaces multiply as Hölder's inequality suggests: for
`m ≤ n₁, n₂` with `n₁ + a ≤ d`, `n₂ + b ≤ d` and `1 ≤ m + a + b < d`, a bilinear map sends

`W^{n₁, d/(n₁+a)}(Ω) × W^{n₂, d/(n₂+b)}(Ω)` to `W^{m, d/(m+a+b)}(Ω)`,

where a factor with `a = 0` (or `b = 0`) is required to be bounded. The map is continuous along
arbitrary filters, provided that a factor with `a = 0` converges boundedly in `L^∞`
(`TauCeti.BoundedTendstoLp`): it stays bounded and converges in the finite `Lʳ`, but it need not
converge in `L^∞`. For `a = b = 0` this is the product on the bounded elements of the critical space
`W^{m,d/m}`, for `a = 1`, `b = 0` it is multiplication of the derivative of such a function by
another one, and for `m = 0` it is Hölder's inequality.

The proof is an induction on `m` with directional weak derivatives: the Leibniz rule writes a
derivative of the product as a sum of products of the same kind in which `a` or `b` has increased by
one.

## Main results

* `TauCeti.TendstoWkp.bilin_of_critical`, `TauCeti.MemWkp.bilin_of_critical`: products on a bounded
  Lipschitz domain.
* `TauCeti.TendstoWkpLoc.bilin_of_critical`, `TauCeti.memWkp_bilin_of_critical_of_forall`: products
  in the local spaces of an arbitrary open set.
* `TauCeti.TendstoWkp.critical_of_le`, `TauCeti.MemWkp.critical_of_le`: the embeddings
  `W^{n, d/(n+a)} ⊆ W^{m, d/(m+a)}` on a bounded Lipschitz domain, for `m ≤ n`, `1 ≤ m + a` and
  `n + a ≤ d`. For `a = 0` the functions need not be bounded.
  `TauCeti.TendstoWkpLoc.critical_of_le` is the continuity of the embedding in the local spaces of
  an arbitrary open set, and `TauCeti.memWkp_critical_of_le_of_forall` is the embedding itself.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (Lemmas 3.1
  and 3.3).
-/

public section

open Bornology Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

variable {E E' F G H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Ω : Opens E} {μ : Measure E} {l : Filter ι} {m n n₁ n₂ a b : ℕ}

/-! ### The scale of derivatives -/

/-- Bounded convergence in the scale of the critical spaces: for every `j ≤ m`, the iterated
directional weak derivatives of order `j` converge boundedly in `L^{d/(j+a)}(Ω)`. A constant family
expresses membership. -/
private def TendstoScale (Ω : Opens E) (l : Filter ι) (μ : Measure E) :
    ℕ → ℕ → (ι → E → F) → (E → F) → Prop
  | 0, a, u, u₀ => BoundedTendstoLp (finrank ℝ E / a) u u₀ l (μ.restrict Ω)
  | m + 1, a, u, u₀ => BoundedTendstoLp (finrank ℝ E / a) u u₀ l (μ.restrict Ω) ∧
      ∀ e : E, ∃ (D : ι → E → F) (D₀ : E → F),
        (∀ᶠ i in l, HasWeakLineDerivOn μ Ω (u i) (D i) e) ∧
        HasWeakLineDerivOn μ Ω u₀ D₀ e ∧ TendstoScale Ω l μ m (a + 1) D D₀

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem TendstoScale.boundedTendstoLp {u : ι → E → F} {u₀ : E → F}
    (h : TendstoScale Ω l μ m a u u₀) :
    BoundedTendstoLp (finrank ℝ E / a) u u₀ l (μ.restrict Ω) := by
  cases m with
  | zero => exact h
  | succ m => exact h.1

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- On a set of finite measure, the functions of the scale converge boundedly in the smallest
exponent `d/(m+a)` of the scale. -/
private theorem TendstoScale.boundedTendstoLp_add [IsFiniteMeasure (μ.restrict (Ω : Set E))]
    {u : ι → E → F} {u₀ : E → F} (h : TendstoScale Ω l μ m a u u₀) :
    BoundedTendstoLp (finrank ℝ E / (m + a : ℕ)) u u₀ l (μ.restrict Ω) :=
  h.boundedTendstoLp.mono_exponent
    (ENNReal.div_le_div_left (Nat.cast_le.2 (Nat.le_add_left a m)) _)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem TendstoScale.of_succ {u : ι → E → F} {u₀ : E → F}
    (h : TendstoScale Ω l μ (m + 1) a u u₀) : TendstoScale Ω l μ m a u u₀ := by
  induction m generalizing a u u₀ with
  | zero => exact h.1
  | succ m ih =>
    refine ⟨h.1, fun e => ?_⟩
    obtain ⟨D, D₀, hD, hD₀, hDm⟩ := h.2 e
    exact ⟨D, D₀, hD, hD₀, ih hDm⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem TendstoScale.of_le {u : ι → E → F} {u₀ : E → F}
    (h : TendstoScale Ω l μ n a u u₀) (hmn : m ≤ n) : TendstoScale Ω l μ m a u u₀ := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih h.of_succ

omit [FiniteDimensional ℝ E] in
private theorem TendstoScale.add {u w : ι → E → F} {u₀ w₀ : E → F}
    (hu : TendstoScale Ω l μ m a u u₀) (hw : TendstoScale Ω l μ m a w w₀) :
    TendstoScale Ω l μ m a (fun i => u i + w i) (u₀ + w₀) := by
  induction m generalizing a u u₀ w w₀ with
  | zero => exact BoundedTendstoLp.add hu hw
  | succ m ih =>
    refine ⟨hu.1.add hw.1, fun e => ?_⟩
    obtain ⟨D, D₀, hD, hD₀, hDm⟩ := hu.2 e
    obtain ⟨D', D₀', hD', hD₀', hDm'⟩ := hw.2 e
    exact ⟨_, _, by filter_upwards [hD, hD'] with i hi hi' using hi.add hi',
      hD₀.add hD₀', ih hDm hDm'⟩

/-- The Leibniz rule in the scale of critical exponents. -/
private theorem hasWeakLineDerivOn_bilin [μ.IsAddHaarMeasure] [CompleteSpace H]
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] (B : F →L[ℝ] G →L[ℝ] H)
    (hab : a + b + 2 ≤ finrank ℝ E) {f D : E → F} {g D' : E → G} {e : E}
    (hf : HasWeakLineDerivOn μ Ω f D e) (hg : HasWeakLineDerivOn μ Ω g D' e)
    (hfa : MemLp f (finrank ℝ E / a) (μ.restrict Ω))
    (hDa : MemLp D (finrank ℝ E / (a + 1 : ℕ)) (μ.restrict Ω))
    (hgb : MemLp g (finrank ℝ E / b) (μ.restrict Ω))
    (hDb : MemLp D' (finrank ℝ E / (b + 1 : ℕ)) (μ.restrict Ω)) :
    HasWeakLineDerivOn μ Ω (fun x => B (f x) (g x))
      (fun x => B (D x) (g x) + B (f x) (D' x)) e := by
  have hd : finrank ℝ E ≠ 0 := by omega
  -- A bounded factor is used with the finite exponent `d`.
  have hpq {i j : ℕ} (hij : i + j ≤ finrank ℝ E) :
      ((finrank ℝ E : ℝ≥0∞) / i)⁻¹ + ((finrank ℝ E : ℝ≥0∞) / j)⁻¹ ≤ 1 := by
    rw [ENNReal.inv_div (by simp) (by simp [hd]), ENNReal.inv_div (by simp) (by simp [hd]),
      ← ENNReal.add_div]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact_mod_cast hij
  have : Fact ((1 : ℝ≥0∞) ≤ finrank ℝ E / (max a 1 : ℕ)) :=
    ⟨(ENNReal.one_le_natCast_div_natCast_iff hd).2 (by omega)⟩
  have : Fact ((1 : ℝ≥0∞) ≤ finrank ℝ E / (max b 1 : ℕ)) :=
    ⟨(ENNReal.one_le_natCast_div_natCast_iff hd).2 (by omega)⟩
  have : Fact ((1 : ℝ≥0∞) ≤ finrank ℝ E / (a + 1 : ℕ)) :=
    ⟨(ENNReal.one_le_natCast_div_natCast_iff hd).2 (by omega)⟩
  have : Fact ((1 : ℝ≥0∞) ≤ finrank ℝ E / (b + 1 : ℕ)) :=
    ⟨(ENNReal.one_le_natCast_div_natCast_iff hd).2 (by omega)⟩
  have hne {c : ℕ} (hc : c ≠ 0) := ENNReal.natCast_div_natCast_ne_top (d := finrank ℝ E) hc
  have hf' := hfa.mono_exponent (ENNReal.div_le_div_left (Nat.cast_le.2 (le_max_left a 1)) _)
  have hg' := hgb.mono_exponent (ENNReal.div_le_div_left (Nat.cast_le.2 (le_max_left b 1)) _)
  exact hf.bilin_of_memLp B (p := finrank ℝ E / (max a 1 : ℕ)) (p' := finrank ℝ E / (a + 1 : ℕ))
    (q := finrank ℝ E / (max b 1 : ℕ)) (q' := finrank ℝ E / (b + 1 : ℕ))
    (hne (by omega)) (hne (by omega)) (hne (by omega)) (hne (by omega))
    (hpq (by omega)) (hpq (by omega)) (hpq (by omega)) hg
    (fun K _ hKΩ => hf'.mono_measure (Measure.restrict_mono_set μ hKΩ))
    (fun K _ hKΩ => hDa.mono_measure (Measure.restrict_mono_set μ hKΩ))
    (fun K _ hKΩ => hg'.mono_measure (Measure.restrict_mono_set μ hKΩ))
    fun K _ hKΩ => hDb.mono_measure (Measure.restrict_mono_set μ hKΩ)

/-- The scale is multiplicative: Hölder's inequality and the Leibniz rule. -/
private theorem TendstoScale.bilin [μ.IsAddHaarMeasure] [CompleteSpace H]
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] (B : F →L[ℝ] G →L[ℝ] H)
    (hm : m + a + b < finrank ℝ E) {f : ι → E → F} {f₀ : E → F} {g : ι → E → G} {g₀ : E → G}
    (hf : TendstoScale Ω l μ m a f f₀) (hg : TendstoScale Ω l μ m b g g₀) :
    TendstoScale Ω l μ m (a + b) (fun i x => B (f i x) (g i x)) (fun x => B (f₀ x) (g₀ x)) := by
  have hd : finrank ℝ E ≠ 0 := by omega
  induction m generalizing a b f f₀ g g₀ with
  | zero =>
    have := ENNReal.HolderTriple.natCast_div hd a b
    exact BoundedTendstoLp.bilin B hf hg
  | succ m ih =>
    have := ENNReal.HolderTriple.natCast_div hd a b
    refine ⟨BoundedTendstoLp.bilin B hf.1 hg.1, fun e => ?_⟩
    obtain ⟨D, D₀, hD, hD₀, hDm⟩ := hf.2 e
    obtain ⟨D', D₀', hD', hD₀', hDm'⟩ := hg.2 e
    have h₁ := ih (by omega) hDm hg.of_succ
    have h₂ := ih (by omega) hf.of_succ hDm'
    rw [Nat.add_right_comm] at h₁
    refine ⟨_, _, ?_,
      hasWeakLineDerivOn_bilin B (by omega) hD₀ hD₀' hf.1.memLp_lim
        hDm.boundedTendstoLp.memLp_lim hg.1.memLp_lim hDm'.boundedTendstoLp.memLp_lim,
      h₁.add h₂⟩
    filter_upwards [hD, hD', hf.1.memLp, hDm.boundedTendstoLp.memLp, hg.1.memLp,
      hDm'.boundedTendstoLp.memLp] with i hDi hDi' hfi hDmi hgi hDmi'
    exact hasWeakLineDerivOn_bilin B (by omega) hDi hDi' hfi hDmi hgi hDmi'

omit [FiniteDimensional ℝ E] in
/-- Limits in the scale lie in `W^{m, d/(m+a)}`, and convergence in the scale implies convergence in
that space. -/
private theorem TendstoScale.tendstoWkp [CompleteSpace F]
    [IsFiniteMeasure (μ.restrict (Ω : Set E))]
    (hma : 1 ≤ m + a) (hmad : m + a ≤ finrank ℝ E) {u : ι → E → F} {u₀ : E → F}
    (h : TendstoScale Ω l μ m a u u₀) :
    MemWkp m (finrank ℝ E / (m + a : ℕ)) Ω u₀ μ ∧
      TendstoWkp m (finrank ℝ E / (m + a : ℕ)) Ω u u₀ l μ := by
  have hd : finrank ℝ E ≠ 0 := by omega
  induction m generalizing a u u₀ with
  | zero =>
    have h1 := (ENNReal.one_le_natCast_div_natCast_iff hd).2 hmad
    have hb := h.boundedTendstoLp_add
    have hloc {w : E → F} (hw : MemLp w (finrank ℝ E / (0 + a : ℕ)) (μ.restrict Ω)) :
        LocallyIntegrableOn w Ω μ :=
      IntegrableOn.locallyIntegrableOn (hw.integrable h1)
    refine ⟨memWkp_iff.2 ⟨hb.memLp_lim, fun n hn v => ?_⟩, tendstoWkp_zero_of_tendsto_eLpNorm
      (hb.memLp.mono fun i hi => hloc (hi.sub hb.memLp_lim))
      (hb.tendsto _ h1 le_rfl (ENNReal.natCast_div_natCast_ne_top (by omega)))⟩
    obtain rfl := Nat.le_zero.1 hn
    exact ⟨u₀, hb.memLp_lim, hasWeakIteratedLineDerivOn_self (hloc hb.memLp_lim) v⟩
  | succ m ih =>
    have hnat : m + (a + 1) = m + 1 + a := by omega
    have hb := h.boundedTendstoLp_add
    have htend := hb.tendsto _ ((ENNReal.one_le_natCast_div_natCast_iff hd).2 hmad) le_rfl
      (ENNReal.natCast_div_natCast_ne_top (by omega))
    have H (e : E) : ∃ (D : ι → E → F) (D₀ : E → F),
        (∀ᶠ i in l, HasWeakLineDerivOn μ Ω (u i) (D i) e) ∧ HasWeakLineDerivOn μ Ω u₀ D₀ e ∧
          MemWkp m (finrank ℝ E / (m + 1 + a : ℕ)) Ω D₀ μ ∧
          TendstoWkp m (finrank ℝ E / (m + 1 + a : ℕ)) Ω D D₀ l μ := by
      obtain ⟨D, D₀, hD, hD₀, hDm⟩ := h.2 e
      have := ih (by omega) (by omega) hDm
      rw [hnat] at this
      exact ⟨D, D₀, hD, hD₀, this⟩
    refine ⟨memWkp_succ_iff_forall_hasWeakLineDerivOn.2 ⟨hb.memLp_lim, fun e => ?_⟩,
      tendstoWkp_succ htend fun e => ?_⟩ <;>
      obtain ⟨D, D₀, hD, hD₀, hD₀m, hDt⟩ := H e
    · exact ⟨D₀, hD₀, hD₀m⟩
    · exact ⟨D, D₀, hD, hD₀, hDt⟩

/-- The Sobolev inequality in the scale: for `1 ≤ a < d`, bounded convergence in `L^{d/(a+1)}` of
functions and of their derivatives along a basis implies bounded convergence of the functions in
`L^{d/a}`. -/
private theorem boundedTendstoLp_of_hasWeakLineDerivOn_basis [μ.IsAddHaarMeasure]
    [FiniteDimensional ℝ F] (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E))
    (ha : a ≠ 0) (had : a + 1 ≤ finrank ℝ E) {f : ι → E → F} {f₀ : E → F}
    {D : Fin (finrank ℝ E) → ι → E → F} {D₀ : Fin (finrank ℝ E) → E → F}
    (hf : BoundedTendstoLp (finrank ℝ E / (a + 1 : ℕ)) f f₀ l (μ.restrict Ω))
    (hD : ∀ j, BoundedTendstoLp (finrank ℝ E / (a + 1 : ℕ)) (D j) (D₀ j) l (μ.restrict Ω))
    (hfD : ∀ j, ∀ᶠ i in l, HasWeakLineDerivOn μ Ω (f i) (D j i) (finBasis ℝ E j))
    (hfD₀ : ∀ j, HasWeakLineDerivOn μ Ω f₀ (D₀ j) (finBasis ℝ E j)) :
    BoundedTendstoLp (finrank ℝ E / a) f f₀ l (μ.restrict Ω) := by
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hd : finrank ℝ E ≠ 0 := by omega
  have h1 := (ENNReal.one_le_natCast_div_natCast_iff (a := a + 1) hd).2 had
  have hexp : ((finrank ℝ E : ℝ≥0∞) / a)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ =
      ((finrank ℝ E : ℝ≥0∞) / (a + 1 : ℕ))⁻¹ := by
    simpa using (ENNReal.HolderTriple.natCast_div hd a 1).inv_add_inv_eq_inv
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_hasWeakLineDerivOn_basis (F := F) (μ := μ) h1
    (ENNReal.natCast_div_natCast_ne_top ha) hexp hΩ hb (finBasis ℝ E)
  have hmem {w : E → F} {w' : Fin (finrank ℝ E) → E → F}
      (hw : MemLp w (finrank ℝ E / (a + 1 : ℕ)) (μ.restrict Ω))
      (hw' : ∀ j, MemLp (w' j) (finrank ℝ E / (a + 1 : ℕ)) (μ.restrict Ω))
      (hww' : ∀ j, HasWeakLineDerivOn μ Ω w (w' j) (finBasis ℝ E j)) :
      MemLp w (finrank ℝ E / a) (μ.restrict Ω) :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 <| (hC hw hw' hww').trans_lt <|
      ENNReal.mul_lt_top ENNReal.coe_lt_top <| ENNReal.add_lt_top.2
        ⟨hw.eLpNorm_lt_top, ENNReal.sum_lt_top.2 fun j _ => (hw' j).eLpNorm_lt_top⟩
  have hDm := eventually_all.2 fun j => (hD j).memLp
  have hfD' := eventually_all.2 hfD
  refine boundedTendstoLp_of_tendsto
    (by filter_upwards [hf.memLp, hDm, hfD'] with i hi hDi hfDi using hmem hi hDi hfDi)
    (hmem hf.memLp_lim (fun j => (hD j).memLp_lim) hfD₀) ?_
  have hne : (finrank ℝ E : ℝ≥0∞) / (a + 1 : ℕ) ≠ ∞ :=
    ENNReal.natCast_div_natCast_ne_top (by omega)
  have hlim := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) ((hf.tendsto _ h1 le_rfl hne).add
    (tendsto_finsetSum Finset.univ fun j _ => (hD j).tendsto _ h1 le_rfl hne))
    (.inr ENNReal.coe_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Finset.sum_const_zero, add_zero, mul_zero] using hlim)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hf.memLp, hDm, hfD'] with i hi hDi hfDi
  exact hC (hi.sub hf.memLp_lim) (fun j => (hDi j).sub (hD j).memLp_lim)
    fun j => (hfDi j).sub (hfD₀ j)

omit [FiniteDimensional ℝ E] in
/-- The directional weak derivatives of a family that converges in `W^{n+1,p}` converge in
`W^{n,p}`. -/
private theorem exists_hasWeakLineDerivOn_tendstoWkp {p : ℝ≥0∞} {f : ι → E → F} {f₀ : E → F}
    (hf : ∀ᶠ i in l, MemWkp (n + 1) p Ω (f i) μ) (hf₀ : MemWkp (n + 1) p Ω f₀ μ)
    (h : TendstoWkp (n + 1) p Ω f f₀ l μ) (e : E) :
    ∃ (D : ι → E → F) (D₀ : E → F),
      (∀ᶠ i in l, HasWeakLineDerivOn μ Ω (f i) (D i) e) ∧ HasWeakLineDerivOn μ Ω f₀ D₀ e ∧
        (∀ᶠ i in l, MemWkp n p Ω (D i) μ) ∧ MemWkp n p Ω D₀ μ ∧ TendstoWkp n p Ω D D₀ l μ := by
  obtain ⟨D, hD⟩ := skolem.1 <|
    hf.mono fun _ hi => (memWkp_succ_iff_forall_hasWeakLineDerivOn.1 hi).2 e
  obtain ⟨D₀, hD₀, hD₀n⟩ := (memWkp_succ_iff_forall_hasWeakLineDerivOn.1 hf₀).2 e
  have hDw := hD.mono fun _ hi => hi.1
  exact ⟨D, D₀, hDw, hD₀, hD.mono fun _ hi => hi.2, hD₀n, h.of_hasWeakLineDerivOn hDw hD₀⟩

/-- The iterated Sobolev embedding: convergence in `W^{n, d/(n+a)}` on a bounded Lipschitz domain is
convergence in the scale. For `a = 0` bounded convergence of the functions is an assumption. -/
private theorem tendstoScale_of_tendstoWkp [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E))
    (hna : n + a ≤ finrank ℝ E) (hd : finrank ℝ E ≠ 0) {f : ι → E → F} {f₀ : E → F}
    (hf0 : a = 0 → BoundedTendstoLp ∞ f f₀ l (μ.restrict Ω))
    (hf : ∀ᶠ i in l, MemWkp n (finrank ℝ E / (n + a : ℕ)) Ω (f i) μ)
    (hf₀ : MemWkp n (finrank ℝ E / (n + a : ℕ)) Ω f₀ μ)
    (h : TendstoWkp n (finrank ℝ E / (n + a : ℕ)) Ω f f₀ l μ) :
    TendstoScale Ω l μ n a f f₀ := by
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have htop : (finrank ℝ E : ℝ≥0∞) / (0 : ℕ) = ∞ := by
    rw [Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast hd)]
  induction n generalizing a f f₀ with
  | zero =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [TendstoScale, htop]
      exact hf0 rfl
    · rw [Nat.zero_add] at hf hf₀ h
      exact boundedTendstoLp_of_tendsto (hf.mono fun _ hi => hi.memLp) hf₀.memLp
        h.tendsto_eLpNorm
  | succ n ih =>
    have hnat : n + 1 + a = n + (a + 1) := by omega
    rw [hnat] at hf hf₀ h
    -- The derivatives are in the scale by induction.
    have hD (e : E) : ∃ (D : ι → E → F) (D₀ : E → F),
        (∀ᶠ i in l, HasWeakLineDerivOn μ Ω (f i) (D i) e) ∧ HasWeakLineDerivOn μ Ω f₀ D₀ e ∧
          TendstoScale Ω l μ n (a + 1) D D₀ := by
      obtain ⟨D, D₀, hD, hD₀, hDn, hD₀n, hDt⟩ := exists_hasWeakLineDerivOn_tendstoWkp hf hf₀ h e
      exact ⟨D, D₀, hD, hD₀, ih (by omega) (by simp) hDn hD₀n hDt⟩
    refine ⟨?_, hD⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [htop]
      exact hf0 rfl
    -- For `a ≥ 1` the Sobolev inequality improves `L^{d/(a+1)}` to `L^{d/a}`.
    have hfa := (ih (by omega) (by simp) (hf.mono fun _ hi => hi.of_le n.le_succ)
      (hf₀.of_le n.le_succ) (h.of_le n.le_succ)).boundedTendstoLp
    choose D D₀ hDw hD₀w hDs using fun j => hD (finBasis ℝ E j)
    exact boundedTendstoLp_of_hasWeakLineDerivOn_basis hΩ hb ha.ne' (by omega) hfa
      (fun j => (hDs j).boundedTendstoLp) hDw hD₀w

/-! ### Products on bounded Lipschitz domains -/

section Product

variable [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [CompleteSpace H]

private theorem bilin_of_critical (B : F →L[ℝ] G →L[ℝ] H)
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E))
    (hmn₁ : m ≤ n₁) (hmn₂ : m ≤ n₂) (ha : n₁ + a ≤ finrank ℝ E) (hb' : n₂ + b ≤ finrank ℝ E)
    (hm : 1 ≤ m + a + b) (hmd : m + a + b < finrank ℝ E)
    {f : ι → E → F} {f₀ : E → F} {g : ι → E → G} {g₀ : E → G}
    (hf0 : a = 0 → BoundedTendstoLp ∞ f f₀ l (μ.restrict Ω))
    (hg0 : b = 0 → BoundedTendstoLp ∞ g g₀ l (μ.restrict Ω))
    (hf : ∀ᶠ i in l, MemWkp n₁ (finrank ℝ E / (n₁ + a : ℕ)) Ω (f i) μ)
    (hf₀ : MemWkp n₁ (finrank ℝ E / (n₁ + a : ℕ)) Ω f₀ μ)
    (hg : ∀ᶠ i in l, MemWkp n₂ (finrank ℝ E / (n₂ + b : ℕ)) Ω (g i) μ)
    (hg₀ : MemWkp n₂ (finrank ℝ E / (n₂ + b : ℕ)) Ω g₀ μ)
    (hft : TendstoWkp n₁ (finrank ℝ E / (n₁ + a : ℕ)) Ω f f₀ l μ)
    (hgt : TendstoWkp n₂ (finrank ℝ E / (n₂ + b : ℕ)) Ω g g₀ l μ) :
    MemWkp m (finrank ℝ E / (m + a + b : ℕ)) Ω (fun x => B (f₀ x) (g₀ x)) μ ∧
      TendstoWkp m (finrank ℝ E / (m + a + b : ℕ)) Ω (fun i x => B (f i x) (g i x))
        (fun x => B (f₀ x) (g₀ x)) l μ := by
  have hd : finrank ℝ E ≠ 0 := by omega
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have key := (((tendstoScale_of_tendstoWkp hΩ hb ha hd hf0 hf hf₀ hft).of_le hmn₁).bilin B hmd
    ((tendstoScale_of_tendstoWkp hΩ hb hb' hd hg0 hg hg₀ hgt).of_le hmn₂)).tendstoWkp
      (by omega) (by omega)
  rw [← Nat.add_assoc] at key
  exact key

/-- **Continuity of critical products.** Let `Ω` be a bounded Lipschitz domain in dimension `d`, let
`m ≤ n₁, n₂` with `n₁ + a ≤ d`, `n₂ + b ≤ d` and `1 ≤ m + a + b < d`, and let `B` be bilinear. If
`f i → f₀` in `W^{n₁, d/(n₁+a)}(Ω)` and `g i → g₀` in `W^{n₂, d/(n₂+b)}(Ω)`, then
`B (f i, g i) → B (f₀, g₀)` in `W^{m, d/(m+a+b)}(Ω)`. If `a = 0`, the `f i` are moreover assumed to
converge boundedly in `L^∞`, and likewise for `b = 0` and the `g i`. -/
theorem TendstoWkp.bilin_of_critical (B : F →L[ℝ] G →L[ℝ] H)
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E))
    (hmn₁ : m ≤ n₁) (hmn₂ : m ≤ n₂) (ha : n₁ + a ≤ finrank ℝ E) (hb' : n₂ + b ≤ finrank ℝ E)
    (hm : 1 ≤ m + a + b) (hmd : m + a + b < finrank ℝ E)
    {f : ι → E → F} {f₀ : E → F} {g : ι → E → G} {g₀ : E → G}
    (hf0 : a = 0 → BoundedTendstoLp ∞ f f₀ l (μ.restrict Ω))
    (hg0 : b = 0 → BoundedTendstoLp ∞ g g₀ l (μ.restrict Ω))
    (hf : ∀ᶠ i in l, MemWkp n₁ (finrank ℝ E / (n₁ + a : ℕ)) Ω (f i) μ)
    (hf₀ : MemWkp n₁ (finrank ℝ E / (n₁ + a : ℕ)) Ω f₀ μ)
    (hg : ∀ᶠ i in l, MemWkp n₂ (finrank ℝ E / (n₂ + b : ℕ)) Ω (g i) μ)
    (hg₀ : MemWkp n₂ (finrank ℝ E / (n₂ + b : ℕ)) Ω g₀ μ)
    (hft : TendstoWkp n₁ (finrank ℝ E / (n₁ + a : ℕ)) Ω f f₀ l μ)
    (hgt : TendstoWkp n₂ (finrank ℝ E / (n₂ + b : ℕ)) Ω g g₀ l μ) :
    TendstoWkp m (finrank ℝ E / (m + a + b : ℕ)) Ω (fun i x => B (f i x) (g i x))
      (fun x => B (f₀ x) (g₀ x)) l μ :=
  (TauCeti.bilin_of_critical B hΩ hb hmn₁ hmn₂ ha hb' hm hmd hf0 hg0 hf hf₀ hg hg₀ hft hgt).2

/-- **Critical products.** Let `Ω` be a bounded Lipschitz domain in dimension `d`, let `m ≤ n₁, n₂`
with `n₁ + a ≤ d`, `n₂ + b ≤ d` and `1 ≤ m + a + b < d`, and let `B` be bilinear. If
`f ∈ W^{n₁, d/(n₁+a)}(Ω)` and `g ∈ W^{n₂, d/(n₂+b)}(Ω)`, then `B (f, g) ∈ W^{m, d/(m+a+b)}(Ω)`,
provided that `f` is bounded if `a = 0` and `g` is bounded if `b = 0`. -/
theorem MemWkp.bilin_of_critical (B : F →L[ℝ] G →L[ℝ] H)
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E))
    (hmn₁ : m ≤ n₁) (hmn₂ : m ≤ n₂) (ha : n₁ + a ≤ finrank ℝ E) (hb' : n₂ + b ≤ finrank ℝ E)
    (hm : 1 ≤ m + a + b) (hmd : m + a + b < finrank ℝ E) {f : E → F} {g : E → G}
    (hf0 : a = 0 → MemLp f ∞ (μ.restrict Ω)) (hg0 : b = 0 → MemLp g ∞ (μ.restrict Ω))
    (hf : MemWkp n₁ (finrank ℝ E / (n₁ + a : ℕ)) Ω f μ)
    (hg : MemWkp n₂ (finrank ℝ E / (n₂ + b : ℕ)) Ω g μ) :
    MemWkp m (finrank ℝ E / (m + a + b : ℕ)) Ω (fun x => B (f x) (g x)) μ :=
  (TauCeti.bilin_of_critical (ι := Unit) (l := ⊤) B hΩ hb hmn₁ hmn₂ ha hb' hm hmd
    (fun h => boundedTendstoLp_const (hf0 h)) (fun h => boundedTendstoLp_const (hg0 h))
    (.of_forall fun _ => hf) hf (.of_forall fun _ => hg) hg
    (tendstoWkp_const f) (tendstoWkp_const g)).1

end Product

/-! ### The critical embeddings on bounded Lipschitz domains -/

section Embedding

variable [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]

/-- The critical embeddings and their continuity. For `a ≥ 1` they are read off the scale. For
`a = 0` the functions need not be bounded, but they and their first derivatives lie in spaces with
`a = 1`. -/
private theorem critical_of_le (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hmn : m ≤ n) (hm : 1 ≤ m + a) (hna : n + a ≤ finrank ℝ E)
    {f : ι → E → F} {f₀ : E → F}
    (hf : ∀ᶠ i in l, MemWkp n (finrank ℝ E / (n + a : ℕ)) Ω (f i) μ)
    (hf₀ : MemWkp n (finrank ℝ E / (n + a : ℕ)) Ω f₀ μ)
    (h : TendstoWkp n (finrank ℝ E / (n + a : ℕ)) Ω f f₀ l μ) :
    MemWkp m (finrank ℝ E / (m + a : ℕ)) Ω f₀ μ ∧
      TendstoWkp m (finrank ℝ E / (m + a : ℕ)) Ω f f₀ l μ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hd : finrank ℝ E ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hm)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hfm := (tendstoScale_of_tendstoWkp (a := 1) hΩ hb hna hd (by simp)
      (hf.mono fun _ hi => hi.of_le n.le_succ) (hf₀.of_le n.le_succ)
      (h.of_le n.le_succ)).boundedTendstoLp.mono_exponent
        (ENNReal.div_le_div_left (Nat.cast_le.2 hm) _)
    have H (e : E) : ∃ (D : ι → E → F) (D₀ : E → F),
        (∀ᶠ i in l, HasWeakLineDerivOn μ Ω (f i) (D i) e) ∧ HasWeakLineDerivOn μ Ω f₀ D₀ e ∧
          MemWkp m (finrank ℝ E / (m + 1 : ℕ)) Ω D₀ μ ∧
          TendstoWkp m (finrank ℝ E / (m + 1 : ℕ)) Ω D D₀ l μ := by
      obtain ⟨D, D₀, hD, hD₀, hDn, hD₀n, hDt⟩ := exists_hasWeakLineDerivOn_tendstoWkp hf hf₀ h e
      exact ⟨D, D₀, hD, hD₀, ((tendstoScale_of_tendstoWkp (a := 1) hΩ hb hna hd (by simp) hDn hD₀n
        hDt).of_le (Nat.le_of_succ_le_succ hmn)).tendstoWkp (by omega) (by omega)⟩
    refine ⟨memWkp_succ_iff_forall_hasWeakLineDerivOn.2 ⟨hfm.memLp_lim, fun e => ?_⟩,
      tendstoWkp_succ (hfm.tendsto _ ((ENNReal.one_le_natCast_div_natCast_iff hd).2 (by omega))
        le_rfl (ENNReal.natCast_div_natCast_ne_top (by omega))) fun e => ?_⟩ <;>
      obtain ⟨D, D₀, hD, hD₀, hD₀m, hDt⟩ := H e
    · exact ⟨D₀, hD₀, hD₀m⟩
    · exact ⟨D, D₀, hD, hD₀, hDt⟩
  · exact ((tendstoScale_of_tendstoWkp hΩ hb hna hd (fun h => absurd h ha.ne') hf hf₀ h).of_le
      hmn).tendstoWkp hm (by omega)

/-- **The critical Sobolev embeddings are continuous.** On a bounded Lipschitz domain in dimension
`d`, convergence in `W^{n, d/(n+a)}` implies convergence in `W^{m, d/(m+a)}` for `m ≤ n` with
`1 ≤ m + a` and `n + a ≤ d`. -/
theorem TendstoWkp.critical_of_le (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hmn : m ≤ n) (hm : 1 ≤ m + a) (hna : n + a ≤ finrank ℝ E)
    {f : ι → E → F} {f₀ : E → F}
    (hf : ∀ᶠ i in l, MemWkp n (finrank ℝ E / (n + a : ℕ)) Ω (f i) μ)
    (hf₀ : MemWkp n (finrank ℝ E / (n + a : ℕ)) Ω f₀ μ)
    (h : TendstoWkp n (finrank ℝ E / (n + a : ℕ)) Ω f f₀ l μ) :
    TendstoWkp m (finrank ℝ E / (m + a : ℕ)) Ω f f₀ l μ :=
  (TauCeti.critical_of_le hΩ hb hmn hm hna hf hf₀ h).2

/-- **The critical Sobolev embeddings.** On a bounded Lipschitz domain in dimension `d`,
`W^{n, d/(n+a)} ⊆ W^{m, d/(m+a)}` for `m ≤ n` with `1 ≤ m + a` and `n + a ≤ d`. For `a = 0` this is
`W^{n, d/n} ⊆ W^{m, d/m}`, whose elements need not be bounded. -/
theorem MemWkp.critical_of_le (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hmn : m ≤ n) (hm : 1 ≤ m + a) (hna : n + a ≤ finrank ℝ E)
    {f : E → F} (hf : MemWkp n (finrank ℝ E / (n + a : ℕ)) Ω f μ) :
    MemWkp m (finrank ℝ E / (m + a : ℕ)) Ω f μ :=
  (TauCeti.critical_of_le (ι := Unit) (l := ⊤) hΩ hb hmn hm hna (.of_forall fun _ => hf) hf
    (tendstoWkp_const f)).1

end Embedding

/-! ### Products in the local spaces -/

section Local

variable [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [CompleteSpace H]

/-- **Critical products, locally.** Let `Ω` be an open set in dimension `d`, let `m ≤ n₁, n₂` with
`n₁ + a ≤ d`, `n₂ + b ≤ d` and `1 ≤ m + a + b < d`, and let `B` be bilinear. If `f` lies in
`W^{n₁, d/(n₁+a)}` and `g` in `W^{n₂, d/(n₂+b)}` on every open `W` with compact closure in `Ω`, then
`B (f, g)` lies in `W^{m, d/(m+a+b)}` on every such `W`, provided that `f` is locally bounded if
`a = 0` and `g` is locally bounded if `b = 0`. -/
theorem memWkp_bilin_of_critical_of_forall (B : F →L[ℝ] G →L[ℝ] H)
    (hmn₁ : m ≤ n₁) (hmn₂ : m ≤ n₂) (ha : n₁ + a ≤ finrank ℝ E) (hb : n₂ + b ≤ finrank ℝ E)
    (hm : 1 ≤ m + a + b) (hmd : m + a + b < finrank ℝ E) {f : E → F} {g : E → G}
    (hf0 : a = 0 → ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemLp f ∞ (μ.restrict W))
    (hg0 : b = 0 → ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemLp g ∞ (μ.restrict W))
    (hf : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemWkp n₁ (finrank ℝ E / (n₁ + a : ℕ)) W f μ)
    (hg : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemWkp n₂ (finrank ℝ E / (n₂ + b : ℕ)) W g μ)
    {W : Opens E} (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    MemWkp m (finrank ℝ E / (m + a + b : ℕ)) W (fun x => B (f x) (g x)) μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨ν, hν⟩ := exists_norm_eq E zero_le_one
  refine memWkp_of_forall_mem_closure hW fun x hx => ?_
  obtain ⟨V, hxV, hVL, hVb, hV, hVΩ⟩ :=
    exists_isLipschitzDomain_isCompact_closure_subset hν (hWΩ hx)
  exact ⟨V, hxV, MemWkp.bilin_of_critical B hVL hVb hmn₁ hmn₂ ha hb hm hmd
    (fun h => hf0 h V hV hVΩ)
    (fun h => hg0 h V hV hVΩ) (hf V hV hVΩ) (hg V hV hVΩ)⟩

/-- **Continuity of critical products, locally.** Let `Ω` be an open set in dimension `d`, let
`m ≤ n₁, n₂` with `n₁ + a ≤ d`, `n₂ + b ≤ d` and `1 ≤ m + a + b < d`, and let `B` be bilinear. If
`f i → f₀` in `W^{n₁, d/(n₁+a)}_loc(Ω)` and `g i → g₀` in `W^{n₂, d/(n₂+b)}_loc(Ω)`, then
`B (f i, g i) → B (f₀, g₀)` in `W^{m, d/(m+a+b)}_loc(Ω)`. If `a = 0`, the `f i` are moreover assumed
to converge boundedly in `L^∞` on every open `W` with compact closure in `Ω`, and likewise for
`b = 0` and the `g i`. -/
theorem TendstoWkpLoc.bilin_of_critical (B : F →L[ℝ] G →L[ℝ] H)
    (hmn₁ : m ≤ n₁) (hmn₂ : m ≤ n₂) (ha : n₁ + a ≤ finrank ℝ E) (hb : n₂ + b ≤ finrank ℝ E)
    (hm : 1 ≤ m + a + b) (hmd : m + a + b < finrank ℝ E)
    {f : ι → E → F} {f₀ : E → F} {g : ι → E → G} {g₀ : E → G}
    (hf0 : a = 0 → ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      BoundedTendstoLp ∞ f f₀ l (μ.restrict W))
    (hg0 : b = 0 → ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      BoundedTendstoLp ∞ g g₀ l (μ.restrict W))
    (hf : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      ∀ᶠ i in l, MemWkp n₁ (finrank ℝ E / (n₁ + a : ℕ)) W (f i) μ)
    (hf₀ : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemWkp n₁ (finrank ℝ E / (n₁ + a : ℕ)) W f₀ μ)
    (hg : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      ∀ᶠ i in l, MemWkp n₂ (finrank ℝ E / (n₂ + b : ℕ)) W (g i) μ)
    (hg₀ : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemWkp n₂ (finrank ℝ E / (n₂ + b : ℕ)) W g₀ μ)
    (hft : TendstoWkpLoc n₁ (finrank ℝ E / (n₁ + a : ℕ)) Ω f f₀ l μ)
    (hgt : TendstoWkpLoc n₂ (finrank ℝ E / (n₂ + b : ℕ)) Ω g g₀ l μ) :
    TendstoWkpLoc m (finrank ℝ E / (m + a + b : ℕ)) Ω (fun i x => B (f i x) (g i x))
      (fun x => B (f₀ x) (g₀ x)) l μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨ν, hν⟩ := exists_norm_eq E zero_le_one
  refine tendstoWkpLoc_of_forall_mem
    ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hmd.le) fun x hx => ?_
  obtain ⟨V, hxV, hVL, hVb, hV, hVΩ⟩ := exists_isLipschitzDomain_isCompact_closure_subset hν hx
  exact ⟨V, hxV, TendstoWkp.bilin_of_critical B hVL hVb hmn₁ hmn₂ ha hb hm hmd
    (fun h => hf0 h V hV hVΩ)
    (fun h => hg0 h V hV hVΩ) (hf V hV hVΩ) (hf₀ V hV hVΩ) (hg V hV hVΩ)
    (hg₀ V hV hVΩ) (hft.tendstoWkp hV hVΩ) (hgt.tendstoWkp hV hVΩ)⟩

/-- **The critical Sobolev embeddings, locally.** Let `Ω` be an open set in dimension `d`, and let
`m ≤ n` with `1 ≤ m + a` and `n + a ≤ d`. If `f` lies in `W^{n, d/(n+a)}` on every open `W` with
compact closure in `Ω`, then it lies in `W^{m, d/(m+a)}` on every such `W`. -/
theorem memWkp_critical_of_le_of_forall (hmn : m ≤ n) (hm : 1 ≤ m + a)
    (hna : n + a ≤ finrank ℝ E) {f : E → F}
    (hf : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemWkp n (finrank ℝ E / (n + a : ℕ)) W f μ)
    {W : Opens E} (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    MemWkp m (finrank ℝ E / (m + a : ℕ)) W f μ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨ν, hν⟩ := exists_norm_eq E zero_le_one
  refine memWkp_of_forall_mem_closure hW fun x hx => ?_
  obtain ⟨V, hxV, hVL, hVb, hV, hVΩ⟩ :=
    exists_isLipschitzDomain_isCompact_closure_subset hν (hWΩ hx)
  exact ⟨V, hxV, MemWkp.critical_of_le hVL hVb hmn hm hna (hf V hV hVΩ)⟩

/-- **Continuity of the critical Sobolev embeddings, locally.** On an open set in dimension `d`,
convergence in `W^{n, d/(n+a)}_loc` implies convergence in `W^{m, d/(m+a)}_loc` for `m ≤ n` with
`1 ≤ m + a` and `n + a ≤ d`. -/
theorem TendstoWkpLoc.critical_of_le (hmn : m ≤ n) (hm : 1 ≤ m + a) (hna : n + a ≤ finrank ℝ E)
    {f : ι → E → F} {f₀ : E → F}
    (hf : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      ∀ᶠ i in l, MemWkp n (finrank ℝ E / (n + a : ℕ)) W (f i) μ)
    (hf₀ : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemWkp n (finrank ℝ E / (n + a : ℕ)) W f₀ μ)
    (h : TendstoWkpLoc n (finrank ℝ E / (n + a : ℕ)) Ω f f₀ l μ) :
    TendstoWkpLoc m (finrank ℝ E / (m + a : ℕ)) Ω f f₀ l μ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨ν, hν⟩ := exists_norm_eq E zero_le_one
  refine tendstoWkpLoc_of_forall_mem
    ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 (by omega)) fun x hx => ?_
  obtain ⟨V, hxV, hVL, hVb, hV, hVΩ⟩ := exists_isLipschitzDomain_isCompact_closure_subset hν hx
  exact ⟨V, hxV, TendstoWkp.critical_of_le hVL hVb hmn hm hna (hf V hV hVΩ) (hf₀ V hV hVΩ)
    (h.tendstoWkp hV hVΩ)⟩

end Local

end TauCeti
