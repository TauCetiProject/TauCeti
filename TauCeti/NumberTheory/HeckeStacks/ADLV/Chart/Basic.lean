/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.FrobeniusDivisibility
public import TauCeti.NumberTheory.HeckeStacks.ADLV.MonomialLattice
public import TauCeti.NumberTheory.NumericalSemigroup.ExtendedSemiModule

/-!
# The lattices of an extended semi-module with given chart coordinates

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}`, valuation ring `O` and an element
`ϖ` of valuation `1`, let `σ` be a ring endomorphism of `K` preserving `v`, let `m` be coprime to
`h`, and let `Φ = TauCeti.ADLV.superbasicFrobenius m σ ϖ` be the superbasic Frobenius on `K^h`.
Let `E = (A, φ)` be an extended semi-module for `μ` and let `V` be its set of chart indices
(`TauCeti.ExtendedSemiModule.chartIndices`). Following Viehmann, this file attaches to integral
coordinates `x ∈ O^V` a lattice `M ⊆ K^h` with set of leading indices `A` and with `φ ≤ φ_M`.

## The construction

Let `y` be the greatest element of the residue basis of `A` and let `N` be large. Consider the
*chart relations* for vectors `F a`, `a ∈ A`:

* `F a = ϖ F (a - h) + ∑ x (a, c) F c` if `a - h ∈ A`;
* `F y = e_y + ∑ x (y, c) F c`;
* `F b = ϖ^(-N) Φ (F (b - m + N h)) + ∑ x (b, c) F c` for the other elements `b` of the residue
  basis.

The sums are over the `c` with `(a, c) ∈ V`, for which `c > a`. The three terms are
`TauCeti.ExtendedSemiModule.chartStep`, `TauCeti.ExtendedSemiModule.chartStart` and
`TauCeti.ExtendedSemiModule.chartSum`. A solution of all relations is a limit in `K^h`. However, the
lattice spanned by the `F a` contains all vectors of leading index at least `y`, and so it is enough
to solve the relations up to such vectors. We say that `F` is a *chart family* to depth `J` if the
relation for `a` holds up to a vector of leading index at least `a + J`
(`TauCeti.ExtendedSemiModule.IsChartFamily`). Chart families exist to every depth, any two agree to
the same depth, and at depth `TauCeti.ExtendedSemiModule.chartDepth` they all span the same lattice.
So `K` need not be complete.

The three terms, and the solution of the relations by iteration starting from `0`
(`TauCeti.ExtendedSemiModule.chartFamily`), are defined over every commutative ring `K` with an
endomorphism `σ`, and if `ϖ` is a unit they commute with ring homomorphisms compatible with the
endomorphisms `σ` (`TauCeti.ExtendedSemiModule.comp_chartFamily`). Over a field with a valuation as
above and for integral coordinates, the `J`-th iterate is a chart family to depth `J`.

The arguments use induction along the relations (`TauCeti.ExtendedSemiModule.chart_induction`): the
class of `b` modulo `h` is one step further from the class of `y`, in steps of `m`, than the class
of `b - m + N h`.

## Main definitions

* `TauCeti.ExtendedSemiModule.chartFamily`: the iterated solutions of the chart relations, over a
  commutative ring.
* `TauCeti.ExtendedSemiModule.IsChartFamily`: families that satisfy the chart relations to a given
  depth.
* `TauCeti.ExtendedSemiModule.chartLattice`: the span of all chart families with coordinates `x` to
  depth `chartDepth`, a lattice if `x` is integral.

## Main results

* `TauCeti.ExtendedSemiModule.comp_chartFamily`: base change of the iterated solutions.
* `TauCeti.ExtendedSemiModule.isChartFamily_chartFamily` and
  `TauCeti.ExtendedSemiModule.IsChartFamily.sub_mem_leadingIndexSubmodule`: existence and uniqueness
  of chart families to a given depth.
* `TauCeti.ExtendedSemiModule.leadingIndices_chartLattice`: the set of leading indices of a chart
  lattice is `A`.
* `TauCeti.ExtendedSemiModule.φ_le_frobeniusDivisibility_chartLattice`: the function `φ_M` of a
  chart lattice `M` is at least `φ`.
* `TauCeti.ExtendedSemiModule.IsChartFamily.span_image_residueBasis_eq`: the values of a chart
  family on the residue basis generate the chart lattice, and
  `TauCeti.ExtendedSemiModule.IsChartFamily.map_det_eq_zero`: their determinant has valuation `0`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Theorem 4.3.
-/

public section

namespace TauCeti.ExtendedSemiModule

open ADLV Module Submodule

variable {m h : ℕ} {μ : Fin h → ℕ} (E : ExtendedSemiModule m h μ) {a b c : ℤ}

/-! ### The order of the construction -/

/-- The greatest element of the residue basis of `A`. All larger integers lie in `A`
(`TauCeti.ExtendedSemiModule.Ici_chartTop_subset`). -/
noncomputable def chartTop : ℤ :=
  sSup (residueBasis h E.A)

/-- A number `N` so large that `[b - m + N h, ∞) ⊆ A` for every `b` in the residue basis of `A`
(`TauCeti.ExtendedSemiModule.Ici_add_chartShift_subset`). -/
noncomputable def chartShift : ℕ :=
  (E.chartTop + m - sInf E.A).toNat

/-- A depth `J ≠ 0` with `chartTop ≤ a + J` for every `a ∈ A`
(`TauCeti.ExtendedSemiModule.chartTop_le_add_chartDepth`). The vectors of leading index at least
`chartTop` lie in all lattices whose set of leading indices is `A`. -/
noncomputable def chartDepth : ℕ :=
  (E.chartTop - sInf E.A).toNat + 1

/-- The number `chartDepth` is positive. -/
theorem chartDepth_pos : 0 < E.chartDepth := by
  rw [chartDepth]
  omega

private theorem bddAbove_residueBasis : BddAbove (residueBasis h E.A) :=
  (finite_residueBasis E.isNormalizedSemiModule.add_h_mem).bddAbove

/-- The integer `chartTop` lies in the residue basis of `A`. -/
theorem chartTop_mem_residueBasis : E.chartTop ∈ residueBasis h E.A :=
  Int.csSup_mem ⟨_, (isLeast_residueBasis_sInf E.h_pos E.isNormalizedSemiModule.nonempty
    E.isNormalizedSemiModule.bddBelow).1⟩ E.bddAbove_residueBasis

variable {E}

/-- The elements of the residue basis of `A` are at most `chartTop`. -/
theorem le_chartTop (hb : b ∈ residueBasis h E.A) : b ≤ E.chartTop :=
  le_csSup E.bddAbove_residueBasis hb

variable (E) in
/-- The greatest element of the residue basis is nonnegative. -/
theorem chartTop_nonneg : 0 ≤ E.chartTop := by
  -- The sum of the residue basis of a normalized semi-module is `h (h - 1) / 2`.
  have hfin := finite_residueBasis E.isNormalizedSemiModule.add_h_mem
  have hh : (1 : ℤ) ≤ h := by exact_mod_cast E.h_pos
  by_contra! hneg
  have hsum : ∑ᶠ b ∈ residueBasis h E.A, b < 0 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact Finset.sum_neg (fun b hb => (le_chartTop (hfin.mem_toFinset.mp hb)).trans_lt hneg)
      ⟨_, hfin.mem_toFinset.mpr E.chartTop_mem_residueBasis⟩
  nlinarith [E.isNormalizedSemiModule.two_mul_finsum_residueBasis]

/-- If `a - h ∈ A`, then `a` is not `chartTop`. -/
theorem ne_chartTop_of_sub_mem (ha : a - h ∈ E.A) : a ≠ E.chartTop := by
  rintro rfl
  exact (mem_residueBasis.mp E.chartTop_mem_residueBasis).2 ha

/-- All integers from `chartTop` on lie in `A`. -/
theorem Ici_chartTop_subset (hmh : m.Coprime h) : Set.Ici E.chartTop ⊆ E.A := by
  obtain ⟨y, hy, hyA⟩ := E.isNormalizedSemiModule.exists_mem_residueBasis_Ici_subset E.h_pos hmh
  exact (Set.Ici_subset_Ici.mpr (le_chartTop hy)).trans hyA

/-- Adding `chartDepth` to an element of `A` gives at least `chartTop`. -/
theorem chartTop_le_add_chartDepth (ha : a ∈ E.A) : E.chartTop ≤ a + E.chartDepth := by
  have := csInf_le E.isNormalizedSemiModule.bddBelow ha
  rw [chartDepth]
  omega

/-- For `b` in the residue basis of `A` and `N = chartShift`, all integers from `b - m + N h` on lie
in `A`. -/
theorem Ici_add_chartShift_subset (hmh : m.Coprime h) (hb : b ∈ residueBasis h E.A) :
    Set.Ici (b - m + E.chartShift * h) ⊆ E.A := by
  refine (Set.Ici_subset_Ici.mpr ?_).trans (Ici_chartTop_subset hmh)
  have := csInf_le E.isNormalizedSemiModule.bddBelow (residueBasis_subset hb)
  have hh : (1 : ℤ) ≤ h := by exact_mod_cast E.h_pos
  rw [chartShift]
  nlinarith [Int.self_le_toNat (E.chartTop + m - sInf E.A),
    Int.natCast_nonneg (E.chartTop + m - sInf E.A).toNat]

/-- The value of `φ` at `b - m + n h`, for `b` in the residue basis and `n ≥ chartShift`, is `n`. -/
theorem φ_add_mul_eq_of_chartShift_le (hmh : m.Coprime h) (hb : b ∈ residueBasis h E.A) {n : ℕ}
    (hn : E.chartShift ≤ n) : E.φ (b - m + n * h) = n := by
  refine E.φ_eq_of_mem_residueBasis ((Set.Ici_subset_Ici.mpr ?_).trans
    (Ici_add_chartShift_subset hmh hb)) (by rwa [add_right_comm, sub_add_cancel,
      add_sub_cancel_right])
  gcongr

/-- The number of steps from the class of `y` to the class of `a` modulo `h`, in steps of `m`. -/
private noncomputable def position (m h : ℕ) (y a : ℤ) : ℕ :=
  (((a - y : ℤ) : ZMod h) * (m : ZMod h)⁻¹).val

/-- The position only depends on the class modulo `h`. -/
private theorem position_add_mul (y a n : ℤ) :
    position m h y (a + n * h) = position m h y a := by
  simp [position]

/-- The position of `a + m` is one more than that of `a`, unless `a + m` is in the class of `y`. -/
private theorem position_add_m [NeZero h] (y : ℤ) (hmh : m.Coprime h)
    (hne : ¬a + m ≡ y [ZMOD h]) : position m h y (a + m) = position m h y a + 1 := by
  have hm : (m : ZMod h) * (m : ZMod h)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one m hmh
  set p := ((a - y : ℤ) : ZMod h) * (m : ZMod h)⁻¹ with hp
  have hstep : ((a + m - y : ℤ) : ZMod h) * (m : ZMod h)⁻¹ = ((p.val + 1 : ℕ) : ZMod h) := by
    rw [Nat.cast_succ, ZMod.natCast_zmod_val, hp, ← hm]
    push_cast
    ring
  -- The position does not wrap around, as `a + m` is not in the class of `y`.
  have hlt : p.val + 1 ≠ h := fun H => hne <| (ZMod.intCast_eq_intCast_iff _ _ _).mp <| by
    rw [H, ZMod.natCast_self] at hstep
    have := (IsUnit.of_mul_eq_one_right _ hm).mul_left_eq_zero.mp hstep
    simpa [sub_eq_zero] using this
  rw [position, position, hstep, ZMod.val_natCast, Nat.mod_eq_of_lt]
  exact lt_of_le_of_ne (ZMod.val_lt p) hlt

/-- **Induction along the chart relations.** A property of the elements of `A` holds if it passes
from `a - h ∈ A` to `a`, and from `b - m + N h` to each element `b` of the residue basis other than
the greatest one, where it must hold outright. -/
theorem chart_induction (hmh : m.Coprime h) {P : ℤ → Prop}
    (H : ∀ a ∈ E.A, (a - h ∈ E.A → P (a - h)) →
      (a ∈ residueBasis h E.A → a ≠ E.chartTop → P (a - m + E.chartShift * h)) → P a) :
    ∀ a ∈ E.A, P a := by
  have : NeZero h := ⟨E.h_pos.ne'⟩
  have hA := E.isNormalizedSemiModule
  -- Induct on the position of the class modulo `h`, and in each class on the distance to `min A`.
  suffices ∀ p n : ℕ, ∀ a ∈ E.A, position m h E.chartTop a = p → (a - sInf E.A).toNat = n → P a
    from fun a ha => this _ _ a ha rfl rfl
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ihp =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      rintro a ha rfl rfl
      refine H a ha (fun hah => ihn _ ?_ _ hah ?_ rfl) fun hb hne => ?_
      · have := csInf_le hA.bddBelow hah
        have := E.h_pos
        omega
      · simpa [sub_eq_add_neg] using position_add_mul (m := m) (h := h) E.chartTop a (-1)
      · refine ihp _ ?_ _ _ (Ici_add_chartShift_subset hmh hb Set.self_mem_Ici) rfl rfl
        rw [position_add_mul]
        have hmod : ¬a - m + m ≡ E.chartTop [ZMOD h] := fun hmod => hne <|
          eq_of_mem_residueBasis_of_modEq hA.add_h_mem hb E.chartTop_mem_residueBasis
            (by simpa using hmod)
        have := position_add_m E.chartTop hmh hmod
        rw [sub_add_cancel] at this
        omega

/-! ### The chart relations -/

section CommRing

variable {K L : Type*} [CommRing K] [CommRing L]

variable (E) in
open Classical in
/-- The first term of the chart relation for `a ∈ A`: it is `ϖ F (a - h)` if `a - h ∈ A`, it is
`ϖ^(-N) Φ (F (a - m + N h))` if `a` lies in the residue basis and is not its greatest element, and
it is `0` at the greatest element of the residue basis. The inverse of `ϖ^N` is taken in the ring
`K`, and is meaningful if `ϖ` is a unit. -/
noncomputable def chartStep [NeZero h] (σ : K →+* K) (ϖ : K) (F : ℤ → Fin h → K) (a : ℤ) :
    Fin h → K :=
  if a - h ∈ E.A then ϖ • F (a - h) else if a = E.chartTop then 0 else
    Ring.inverse (ϖ ^ E.chartShift) • superbasicFrobenius m σ ϖ (F (a - m + E.chartShift * h))

variable (E) in
/-- The second term of the chart relation for `a ∈ A`: it is the basis vector
`e_a = ϖ ^ ⌊a / h⌋ e_{a mod h}` if `a` is the greatest element of the residue basis, which is
nonnegative (`TauCeti.ExtendedSemiModule.chartTop_nonneg`), and `0` otherwise. -/
noncomputable def chartStart [NeZero h] (ϖ : K) : ℤ → Fin h → K :=
  Pi.single E.chartTop
    (Pi.single (Int.divModEquiv h E.chartTop).2 (ϖ ^ (Int.divModEquiv h E.chartTop).1.toNat))

variable (E) in
/-- The third term of the chart relation for `a ∈ A`: the sum of the `x (a, c) F c` over the `c`
for which `(a, c)` is a chart index. -/
noncomputable def chartSum (x : E.chartIndices → K) (F : ℤ → Fin h → K) (a : ℤ) : Fin h → K :=
  ∑ᶠ c : {c // (a, c) ∈ E.chartIndices}, x ⟨(a, c), c.property⟩ • F c

section ChartStep

variable [NeZero h] {σ : K →+* K} {τ : L →+* L} {f : K →+* L} {ϖ : K} {F G : ℤ → Fin h → K}

/-- The first term of the chart relation for `a` is `ϖ F (a - h)` if `a - h ∈ A`. -/
theorem chartStep_of_sub_mem (ha : a - h ∈ E.A) : E.chartStep σ ϖ F a = ϖ • F (a - h) := by
  simp [chartStep, ha]

/-- The first term of the chart relation is `0` at the greatest element of the residue basis. -/
@[simp]
theorem chartStep_chartTop : E.chartStep σ ϖ F E.chartTop = 0 := by
  simp [chartStep, (mem_residueBasis.mp E.chartTop_mem_residueBasis).2]

/-- The first term of the chart relation for an element `b` of the residue basis other than the
greatest one is `ϖ^(-N) Φ (F (b - m + N h))`, with `N = chartShift`. -/
theorem chartStep_of_mem_residueBasis (hb : b ∈ residueBasis h E.A) (hne : b ≠ E.chartTop) :
    E.chartStep σ ϖ F b =
      Ring.inverse (ϖ ^ E.chartShift) •
        superbasicFrobenius m σ ϖ (F (b - m + E.chartShift * h)) := by
  simp [chartStep, (mem_residueBasis.mp hb).2, hne]

/-- The first term of the chart relation is compatible with differences of families. -/
theorem chartStep_sub : E.chartStep σ ϖ (F - G) = E.chartStep σ ϖ F - E.chartStep σ ϖ G := by
  ext1 a
  simp only [chartStep, Pi.sub_apply]
  split_ifs <;> simp [smul_sub]

/-- The first term of the chart relation is additive in the family. -/
theorem chartStep_add : E.chartStep σ ϖ (F + G) = E.chartStep σ ϖ F + E.chartStep σ ϖ G := by
  ext1 a
  simp only [chartStep, Pi.add_apply]
  split_ifs <;> simp [smul_add]

/-- For `a ∈ A`, the first term at `a` only depends on the values of the family at the predecessors
of `a`. -/
theorem chartStep_congr (ha : a ∈ E.A) (h1 : a - h ∈ E.A → F (a - h) = G (a - h))
    (h2 : a ∈ residueBasis h E.A → a ≠ E.chartTop →
      F (a - m + E.chartShift * h) = G (a - m + E.chartShift * h)) :
    E.chartStep σ ϖ F a = E.chartStep σ ϖ G a := by
  simp only [chartStep]
  split_ifs with h3 h4
  · rw [h1 h3]
  · rfl
  · rw [h2 (mem_residueBasis.mpr ⟨ha, h3⟩) h4]

/-- For `m` coprime to `h`, the equations `F a = g a (chartStep F a)`, for `a ∈ A`, have a solution
for all functions `g a`. -/
theorem exists_eq_apply_chartStep (hmh : m.Coprime h) (σ : K →+* K) (ϖ : K)
    (g : ℤ → (Fin h → K) → Fin h → K) :
    ∃ F : ℤ → Fin h → K, ∀ a ∈ E.A, F a = g a (E.chartStep σ ϖ F a) := by
  classical
  let R (b a : ℤ) : Prop := a ∈ E.A ∧ (b = a - h ∧ a - h ∈ E.A ∨
    b = a - m + E.chartShift * h ∧ a ∈ residueBasis h E.A ∧ a ≠ E.chartTop)
  have hR : WellFounded R := by
    have key : ∀ a ∈ E.A, Acc R a := chart_induction hmh fun a _ h1 h2 => ⟨a, by
      rintro b ⟨-, ⟨rfl, hb⟩ | ⟨rfl, hb, hne⟩⟩
      exacts [h1 hb, h2 hb hne]⟩
    exact ⟨fun a => ⟨a, fun b hb => by
      obtain ⟨-, ⟨rfl, hb⟩ | ⟨rfl, hb, -⟩⟩ := hb
      exacts [key _ hb, key _ (Ici_add_chartShift_subset hmh hb Set.self_mem_Ici)]⟩⟩
  let T (a : ℤ) (f : ∀ b, R b a → Fin h → K) : Fin h → K :=
    g a (E.chartStep σ ϖ (fun b => if hb : R b a then f b hb else 0) a)
  refine ⟨hR.fix T, fun a ha => ?_⟩
  rw [hR.fix_eq]
  refine congrArg (g a) (chartStep_congr ha (fun h1 => ?_) fun hb hne => ?_)
  · exact dite_eq_left ⟨ha, .inl ⟨rfl, h1⟩⟩
  · exact dite_eq_left ⟨ha, .inr ⟨rfl, hb, hne⟩⟩

/-- If `ϖ` is a unit, ring homomorphisms compatible with `σ` carry the first term of the chart
relation over `K` to that over `L`. -/
theorem comp_chartStep (hf : f.comp σ = τ.comp f) (hϖ : IsUnit ϖ) (F : ℤ → Fin h → K) (a : ℤ) :
    f ∘ E.chartStep σ ϖ F a = E.chartStep τ (f ϖ) (fun c => f ∘ F c) a := by
  simp only [chartStep]
  split_ifs
  · ext; simp
  · ext; simp
  · rw [← comp_superbasicFrobenius hf, ← map_pow, ← (hϖ.pow _).map_ringInverse]
    ext; simp

end ChartStep

section ChartStart

variable [NeZero h] {ϖ : K}

/-- The second term of the chart relation at the greatest element `y` of the residue basis is
`ϖ ^ ⌊y / h⌋ e_{y mod h}`. Over a field this is `TauCeti.ADLV.indexVector h ϖ y`
(`TauCeti.ExtendedSemiModule.chartStart_chartTop`). -/
theorem chartStart_chartTop_eq_single : E.chartStart ϖ E.chartTop =
    Pi.single (Int.divModEquiv h E.chartTop).2 (ϖ ^ (Int.divModEquiv h E.chartTop).1.toNat) := by
  rw [chartStart, Pi.single_eq_same]

/-- The second term of the chart relation is `0` away from the greatest element of the residue
basis. -/
theorem chartStart_of_ne (ha : a ≠ E.chartTop) : E.chartStart ϖ a = 0 := by
  simp [chartStart, ha]

/-- Ring homomorphisms carry the second term of the chart relation over `K` to that over `L`. -/
theorem comp_chartStart (f : K →+* L) (ϖ : K) (a : ℤ) :
    f ∘ E.chartStart ϖ a = E.chartStart (f ϖ) a := by
  rcases eq_or_ne a E.chartTop with rfl | hne
  · ext i
    simp [chartStart_chartTop_eq_single, Pi.single_apply, apply_ite f]
  · ext i
    simp [chartStart_of_ne hne]

end ChartStart

section ChartSum

variable {x : E.chartIndices → K} {F G : ℤ → Fin h → K}

/-- The third term of the chart relation for `a` is the sum of the `x (a, c) F c` over the `c` for
which `(a, c)` is a chart index. There are finitely many such `c`
(`TauCeti.ExtendedSemiModule.finite_setOf_mk_mem_chartIndices`). -/
theorem chartSum_apply (x : E.chartIndices → K) (F : ℤ → Fin h → K) (a : ℤ) :
    E.chartSum x F a = ∑ᶠ c : {c // (a, c) ∈ E.chartIndices}, x ⟨(a, c), c.property⟩ • F c :=
  (rfl)

/-- The third term of the chart relation is compatible with differences of families. -/
theorem chartSum_sub : E.chartSum x (F - G) = E.chartSum x F - E.chartSum x G := by
  ext1 a
  have := (E.finite_setOf_mk_mem_chartIndices a).to_subtype
  simp only [chartSum_apply, Pi.sub_apply, smul_sub]
  exact finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)

/-- The third term of the chart relation is additive in the family. -/
theorem chartSum_add : E.chartSum x (F + G) = E.chartSum x F + E.chartSum x G := by
  ext1 a
  have := (E.finite_setOf_mk_mem_chartIndices a).to_subtype
  simp only [chartSum_apply, Pi.add_apply, smul_add]
  exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

/-- The third term of the chart relation is compatible with differences of coordinates. -/
theorem chartSum_sub_left (x y : E.chartIndices → K) (F : ℤ → Fin h → K) :
    E.chartSum (x - y) F = E.chartSum x F - E.chartSum y F := by
  ext1 a
  have := (E.finite_setOf_mk_mem_chartIndices a).to_subtype
  simp only [chartSum_apply, Pi.sub_apply, sub_smul]
  exact finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)

/-- If only one coordinate `x (a, c)` is nonzero, then the third term of the chart relation for `a`
is `x (a, c) F c`. -/
theorem chartSum_eq_smul (hc : (a, c) ∈ E.chartIndices)
    (hx : ∀ d (hd : (a, d) ∈ E.chartIndices), d ≠ c → x ⟨(a, d), hd⟩ = 0) :
    E.chartSum x F a = x ⟨(a, c), hc⟩ • F c := by
  rw [chartSum_apply, finsum_eq_single _ ⟨c, hc⟩ fun d hd => ?_]
  rw [hx d d.property fun hdc => hd (Subtype.ext hdc), zero_smul]

/-- If `φ` rises by one from `a` to `a + h`, then there are no chart indices `(a + h, c)`, and the
third term of the chart relation for `a + h` is `0`. -/
theorem chartSum_add_h_eq_zero (ha : E.φ (a + h) = E.φ a + 1) : E.chartSum x F (a + h) = 0 := by
  have : IsEmpty {c // (a + h, c) ∈ E.chartIndices} :=
    ⟨fun c => notMem_chartIndices_of_φ_le (by simpa using ha.le) c c.property⟩
  rw [chartSum_apply, finsum_of_isEmpty]

/-- A submodule containing the `x (a, c) F c`, for all chart indices `(a, c)`, contains the third
term of the chart relation for `a`. -/
theorem chartSum_mem_of_smul_mem {R : Type*} [Semiring R] [Module R K]
    {N : Submodule R (Fin h → K)}
    (hF : ∀ c (hc : (a, c) ∈ E.chartIndices), x ⟨(a, c), hc⟩ • F c ∈ N) : E.chartSum x F a ∈ N :=
  finsum_induction (· ∈ N) N.zero_mem (fun _ _ => N.add_mem) fun c => hF c c.property

/-- Ring homomorphisms carry the third term of the chart relation over `K` to that over `L`. -/
theorem comp_chartSum (f : K →+* L) (x : E.chartIndices → K) (F : ℤ → Fin h → K) (a : ℤ) :
    f ∘ E.chartSum x F a = E.chartSum (f ∘ x) (fun c => f ∘ F c) a := by
  have := (E.finite_setOf_mk_mem_chartIndices a).to_subtype
  have hf (z : Fin h → K) : f ∘ z = f.toAddMonoidHom.compLeft (Fin h) z := by
    ext
    simp
  rw [chartSum_apply, chartSum_apply, hf, AddMonoidHom.map_finsum _ (Set.toFinite _)]
  refine finsum_congr fun c => ?_
  ext
  simp

end ChartSum

/-! ### Solving the chart relations by iteration -/

section ChartFamily

variable [NeZero h] (hmh : m.Coprime h) {σ : K →+* K} {τ : L →+* L} {f : K →+* L} {ϖ : K}
  {x : E.chartIndices → K}

variable (σ ϖ x) in
/-- The `J`-th approximate solution of the chart relations with coordinates `x`: it is `0` for
`J = 0`, and the `(J + 1)`-st one solves the relations exactly, for `a ∈ A`, with the values of the
`J`-th one in the third term `chartSum`. This only uses the ring structure of `K`. Over a field with
a valuation `v` that `σ` preserves, with `v ϖ = 1` and integral coordinates `x`, it is a chart
family to depth `J` (`TauCeti.ExtendedSemiModule.isChartFamily_chartFamily`). Its values outside `A`
are `0`. -/
noncomputable def chartFamily : ℕ → ℤ → Fin h → K
  | 0 => 0
  | J + 1 => E.A.indicator (exists_eq_apply_chartStep (E := E) hmh σ ϖ
      fun a z => z + E.chartStart ϖ a + E.chartSum x (chartFamily J) a).choose

/-- The approximate solution of the chart relations of index `0` is `0`. -/
@[simp]
theorem chartFamily_zero : chartFamily hmh σ ϖ x 0 = 0 :=
  (rfl)

/-- The approximate solutions of the chart relations are `0` outside `A`. -/
theorem chartFamily_of_notMem (J : ℕ) (ha : a ∉ E.A) : chartFamily hmh σ ϖ x J a = 0 := by
  cases J with
  | zero => rw [chartFamily_zero, Pi.zero_apply]
  | succ J => exact Set.indicator_of_notMem ha _

/-- The relation between two successive approximate solutions of the chart relations, at `a ∈ A`. -/
theorem chartFamily_succ (J : ℕ) (ha : a ∈ E.A) : chartFamily hmh σ ϖ x (J + 1) a =
    E.chartStep σ ϖ (chartFamily hmh σ ϖ x (J + 1)) a + E.chartStart ϖ a +
      E.chartSum x (chartFamily hmh σ ϖ x J) a := by
  have hex := exists_eq_apply_chartStep (E := E) hmh σ ϖ
    fun a z => z + E.chartStart ϖ a + E.chartSum x (chartFamily hmh σ ϖ x J) a
  -- On `A` the approximate solution is the chosen family `G`, which solves the equations.
  obtain ⟨G, hG, hGA⟩ : ∃ G : ℤ → Fin h → K, (∀ c ∈ E.A, G c = E.chartStep σ ϖ G c +
      E.chartStart ϖ c + E.chartSum x (chartFamily hmh σ ϖ x J) c) ∧
      ∀ c ∈ E.A, chartFamily hmh σ ϖ x (J + 1) c = G c :=
    ⟨hex.choose, hex.choose_spec, fun c hc => by rw [chartFamily, Set.indicator_of_mem hc]⟩
  rw [chartStep_congr ha (hGA _) fun hb _ =>
    hGA _ (Ici_add_chartShift_subset hmh hb Set.self_mem_Ici), hGA a ha]
  exact hG a ha

/-- **Uniqueness of the approximate solutions.** The approximate solution of the chart relations of
index `J + 1` is the only family that vanishes outside `A` and solves the relations for `a ∈ A` with
the values of the `J`-th one in the third term. -/
theorem eq_chartFamily_succ {J : ℕ} {G : ℤ → Fin h → K} (hG₀ : ∀ a ∉ E.A, G a = 0)
    (hG : ∀ a ∈ E.A, G a = E.chartStep σ ϖ G a + E.chartStart ϖ a +
      E.chartSum x (chartFamily hmh σ ϖ x J) a) : G = chartFamily hmh σ ϖ x (J + 1) := by
  funext a
  by_cases ha : a ∈ E.A
  · refine chart_induction (P := fun a => G a = chartFamily hmh σ ϖ x (J + 1) a) hmh
      (fun a ha h1 h2 => ?_) a ha
    rw [hG a ha, chartFamily_succ hmh J ha, chartStep_congr ha h1 h2]
  · rw [hG₀ a ha, chartFamily_of_notMem hmh _ ha]

/-- **Base change of the approximate solutions.** If `ϖ` is a unit, ring homomorphisms compatible
with `σ` carry the approximate solutions of the chart relations over `K` to those over `L`. -/
theorem comp_chartFamily (hf : f.comp σ = τ.comp f) (hϖ : IsUnit ϖ) (J : ℕ) (a : ℤ) :
    f ∘ chartFamily hmh σ ϖ x J a = chartFamily hmh τ (f ϖ) (f ∘ x) J a := by
  induction J generalizing a with
  | zero => ext; simp
  | succ J ih =>
    refine congrFun (eq_chartFamily_succ (G := fun c => f ∘ chartFamily hmh σ ϖ x (J + 1) c) hmh
      (fun c hc => ?_) fun c hc => ?_) a
    · rw [chartFamily_of_notMem hmh _ hc]
      ext; simp
    · rw [← funext ih, ← comp_chartSum, ← comp_chartStart, ← comp_chartStep hf hϖ]
      nth_rw 1 [chartFamily_succ hmh J hc]
      ext; simp

end ChartFamily

end CommRing

/-! ### The leading indices of the terms -/

section LeadingIndex

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {σ : K →+* K} {ϖ : K}
  {x : E.chartIndices → K} {F G : ℤ → Fin h → K}

section

variable [NeZero h]

/-- The second term of the chart relation is the basis vector `e_y` at `y = chartTop`. -/
@[simp]
theorem chartStart_chartTop : E.chartStart ϖ E.chartTop = indexVector h ϖ E.chartTop := by
  rw [chartStart_chartTop_eq_single, indexVector_of_nonneg ϖ E.chartTop_nonneg]

/-- If the value of `F` at each predecessor `c` of `a` has leading index at least `c + j`, then the
first term of the chart relation for `a` has leading index at least `a + j`. -/
theorem chartStep_mem_leadingIndexSubmodule (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) {j : ℤ}
    (ha : a ∈ E.A)
    (h1 : a - h ∈ E.A → F (a - h) ∈ leadingIndexSubmodule v h (a - h + j))
    (h2 : a ∈ residueBasis h E.A → a ≠ E.chartTop →
      F (a - m + E.chartShift * h) ∈ leadingIndexSubmodule v h (a - m + E.chartShift * h + j)) :
    E.chartStep σ ϖ F a ∈ leadingIndexSubmodule v h (a + j) := by
  simp only [chartStep]
  split_ifs with h3 h4
  · exact smul_mem_leadingIndexSubmodule (k := 1) (WithTop.coe_one.trans hϖ.symm).le
      (by linarith) (h1 h3)
  · exact zero_mem _
  · rw [Ring.inverse_eq_inv']
    exact inv_pow_smul_superbasicFrobenius_mem_leadingIndexSubmodule hσ hϖ (by linarith)
      (h2 (mem_residueBasis.mpr ⟨ha, h3⟩) h4)

/-- If `F c` has leading index at least `c + j` for all `c ∈ A`, then the first term of the chart
relation for `a ∈ A` has leading index at least `a + j`. -/
theorem chartStep_mem_leadingIndexSubmodule_of_forall_mem (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hmh : m.Coprime h) {j : ℤ} (hF : ∀ c ∈ E.A, F c ∈ leadingIndexSubmodule v h (c + j))
    (ha : a ∈ E.A) : E.chartStep σ ϖ F a ∈ leadingIndexSubmodule v h (a + j) :=
  chartStep_mem_leadingIndexSubmodule hσ hϖ ha (hF _) fun hb _ =>
    hF _ (Ici_add_chartShift_subset hmh hb Set.self_mem_Ici)

/-- If `F a - chartStep F a` has leading index at least `a + j` for all `a ∈ A`, then so has `F a`
for all `a ∈ A`. -/
theorem mem_leadingIndexSubmodule_of_forall_sub_chartStep_mem (hσ : ∀ c, v (σ c) = v c)
    (hϖ : v ϖ = 1) (hmh : m.Coprime h) {j : ℤ}
    (hF : ∀ a ∈ E.A, F a - E.chartStep σ ϖ F a ∈ leadingIndexSubmodule v h (a + j)) :
    ∀ a ∈ E.A, F a ∈ leadingIndexSubmodule v h (a + j) := by
  refine chart_induction hmh fun a ha h1 h2 => ?_
  rw [← sub_add_cancel (F a) (E.chartStep σ ϖ F a)]
  exact add_mem (hF a ha) (chartStep_mem_leadingIndexSubmodule hσ hϖ ha h1 h2)

/-- The second term of the chart relation for `a` has leading index at least `a`. -/
theorem chartStart_mem_leadingIndexSubmodule (hϖ : v ϖ = 1) (a : ℤ) :
    E.chartStart ϖ a ∈ leadingIndexSubmodule v h a := by
  rcases eq_or_ne a E.chartTop with rfl | hne
  · rw [chartStart_chartTop, mem_leadingIndexSubmodule, leadingIndex_indexVector hϖ]
  · simp [chartStart_of_ne hne]

end

/-- A submodule containing the `F c`, for all chart indices `(a, c)`, contains the third term of the
chart relation for `a`, if the coordinates are integral. -/
theorem chartSum_mem (hx : ∀ p, 0 ≤ v (x p))
    {N : Submodule (AddValuation.toValuation v).integer (Fin h → K)}
    (hF : ∀ c, (a, c) ∈ E.chartIndices → F c ∈ N) : E.chartSum x F a ∈ N :=
  chartSum_mem_of_smul_mem fun c hc => AddValuation.smul_mem_of_nonneg (hx _) (hF c hc)

/-- If the coordinates are integral and `F c` has leading index at least `c + j` for all `c ∈ A`,
then the third term of the chart relation for `a` has leading index at least `a + j + 1`. -/
theorem chartSum_mem_leadingIndexSubmodule (hx : ∀ p, 0 ≤ v (x p)) {j : ℤ}
    (hF : ∀ c ∈ E.A, F c ∈ leadingIndexSubmodule v h (c + j)) :
    E.chartSum x F a ∈ leadingIndexSubmodule v h (a + (j + 1)) :=
  chartSum_mem hx fun c hc => by
    obtain ⟨-, hcA, hac, -⟩ := E.mem_chartIndices.mp hc
    exact leadingIndexSubmodule_antitone (by simp only at hac; omega) (hF c hcA)

/-- Let the coordinates be integral and let `F c` have leading index at least `c` for all `c ∈ A`.
If the coordinates vanish at the chart indices `(a, c)` with `c ≤ d`, then the third term of the
chart relation for `a` has leading index at least `d + 1`. -/
theorem chartSum_mem_leadingIndexSubmodule_of_eq_zero (hx : ∀ p, 0 ≤ v (x p))
    (hF : ∀ c ∈ E.A, F c ∈ leadingIndexSubmodule v h c) {d : ℤ}
    (h0 : ∀ c (hc : (a, c) ∈ E.chartIndices), c ≤ d → x ⟨(a, c), hc⟩ = 0) :
    E.chartSum x F a ∈ leadingIndexSubmodule v h (d + 1) :=
  chartSum_mem_of_smul_mem fun c hc => by
    rcases le_or_gt c d with hcd | hcd
    · simp [h0 c hc hcd]
    · exact AddValuation.smul_mem_of_nonneg (hx _) (leadingIndexSubmodule_antitone
        (Int.add_one_le_of_lt hcd) (hF c (E.mem_chartIndices.mp hc).2.1))

/-- Let the coordinates be integral and let `F c` have leading index at least `c` for all `c ∈ A`.
If `(a, d)` is a chart index and the coordinates vanish at the chart indices `(a, c)` with `c < d`,
then the third term of the chart relation for `a` is `x (a, d) F d` up to a vector of leading index
at least `d + 1`. -/
theorem chartSum_sub_smul_mem_leadingIndexSubmodule_of_eq_zero (hx : ∀ p, 0 ≤ v (x p))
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

end LeadingIndex

/-! ### Families satisfying the chart relations approximately -/

section Family

variable {K : Type*} [Field K] [NeZero h] {v : AddValuation K (WithTop ℤ)} {σ : K →+* K} {ϖ : K}
  {x x' : E.chartIndices → K} {F G : ℤ → Fin h → K} {J J' : ℕ}

variable (E v σ ϖ x) in
/-- The family `F` satisfies the chart relations with coordinates `x` up to depth `J`: for every
`a ∈ A` the leading index of `F a` is at least `a`, and `F a` is the sum of the two terms
`chartStep` and `chartSum` and, if `a` is the greatest element of the residue basis, of the basis
vector `e_a`, up to a vector of leading index at least `a + J`. -/
structure IsChartFamily (J : ℕ) (F : ℤ → Fin h → K) : Prop where
  /-- The leading index of `F a` is at least `a`. -/
  mem : ∀ a ∈ E.A, F a ∈ leadingIndexSubmodule v h a
  /-- The chart relation for `a` holds up to depth `J`. -/
  relation : ∀ a ∈ E.A, F a - (E.chartStep σ ϖ F a + E.chartStart ϖ a + E.chartSum x F a) ∈
    leadingIndexSubmodule v h (a + J)

/-- A chart family to depth `J` is a chart family to every smaller depth. -/
theorem IsChartFamily.mono (hF : E.IsChartFamily v σ ϖ x J F) (hJ : J' ≤ J) :
    E.IsChartFamily v σ ϖ x J' F :=
  ⟨hF.mem, fun a ha => leadingIndexSubmodule_antitone (by gcongr) (hF.relation a ha)⟩

/-- For chart families `F` and `G` to depth `J` with coordinates `x` and `x'`, the family `F - G`
satisfies the relation `(F - G) a = chartStep (F - G) a + (chartSum x F a - chartSum x' G a)` up to
a vector of leading index at least `a + J`. The basis vector `e_y` cancels. -/
theorem IsChartFamily.sub_sub_chartStep_mem_leadingIndexSubmodule (hF : E.IsChartFamily v σ ϖ x J F)
    (hG : E.IsChartFamily v σ ϖ x' J G) (ha : a ∈ E.A) :
    (F - G) a - E.chartStep σ ϖ (F - G) a - (E.chartSum x F a - E.chartSum x' G a) ∈
      leadingIndexSubmodule v h (a + J) := by
  convert sub_mem (hF.relation a ha) (hG.relation a ha) using 1
  simp only [chartStep_sub, Pi.sub_apply]
  abel

/-- Two chart families `F` and `G` to depth `J` with the same integral coordinates agree up to depth
`J`: for all `a ∈ A` the leading index of `F a - G a` is at least `a + J`. -/
theorem IsChartFamily.sub_mem_leadingIndexSubmodule (hF : E.IsChartFamily v σ ϖ x J F)
    (hG : E.IsChartFamily v σ ϖ x J G) (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hmh : m.Coprime h) (hx : ∀ p, 0 ≤ v (x p)) :
    ∀ a ∈ E.A, F a - G a ∈ leadingIndexSubmodule v h (a + J) := by
  suffices ∀ j ≤ J, ∀ a ∈ E.A, (F - G) a ∈ leadingIndexSubmodule v h (a + j) from this J le_rfl
  intro j hj
  induction j with
  | zero => exact fun a ha => by simpa using sub_mem (hF.mem a ha) (hG.mem a ha)
  | succ j ih =>
    refine mem_leadingIndexSubmodule_of_forall_sub_chartStep_mem hσ hϖ hmh fun a ha => ?_
    rw [← sub_add_cancel (_ - _) (E.chartSum x (F - G) a)]
    have hle : a + (j + 1 : ℕ) ≤ a + J := by gcongr
    refine add_mem (leadingIndexSubmodule_antitone hle ?_) (by
      simpa using chartSum_mem_leadingIndexSubmodule hx (ih (by omega)))
    simpa [chartSum_sub] using hF.sub_sub_chartStep_mem_leadingIndexSubmodule hG ha

/-- **The approximate solutions of the chart relations are chart families**: if `σ` preserves `v`,
`v ϖ = 1` and the coordinates `x` are integral, the `J`-th one satisfies the relations up to depth
`J`. -/
theorem isChartFamily_chartFamily (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (hmh : m.Coprime h)
    (hx : ∀ p, 0 ≤ v (x p)) (J : ℕ) : E.IsChartFamily v σ ϖ x J (chartFamily hmh σ ϖ x J) := by
  induction J with
  | zero =>
    rw [chartFamily_zero]
    refine ⟨fun _ _ => zero_mem _, fun a _ => ?_⟩
    have h1 : E.chartStep σ ϖ 0 a = 0 := by simp [chartStep]
    have h2 : E.chartSum x 0 a = 0 := by simp [chartSum_apply]
    simpa [h1, h2] using chartStart_mem_leadingIndexSubmodule hϖ a
  | succ J hF =>
    have hG {a : ℤ} := chartFamily_succ (E := E) (σ := σ) (ϖ := ϖ) (x := x) hmh J (a := a)
    set F := chartFamily hmh σ ϖ x J
    set G := chartFamily hmh σ ϖ x (J + 1)
    have hGF : ∀ a ∈ E.A, (F - G) a ∈ leadingIndexSubmodule v h (a + J) := by
      refine mem_leadingIndexSubmodule_of_forall_sub_chartStep_mem hσ hϖ hmh fun a ha => ?_
      convert hF.relation a ha using 1
      rw [chartStep_sub, Pi.sub_apply, Pi.sub_apply, hG ha]
      abel
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [← sub_sub_cancel (F a) (G a)]
      exact sub_mem (hF.mem a ha) (leadingIndexSubmodule_antitone (by omega) (hGF a ha))
    · rw [Nat.cast_succ]
      convert chartSum_mem_leadingIndexSubmodule (a := a) hx hGF using 1
      rw [chartSum_sub, Pi.sub_apply]
      nth_rw 1 [hG ha]
      abel

/-- **The chart relations have a solution up to every depth**, for integral coordinates `x`. -/
theorem exists_isChartFamily (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (hmh : m.Coprime h)
    (hx : ∀ p, 0 ≤ v (x p)) (J : ℕ) : ∃ F, E.IsChartFamily v σ ϖ x J F :=
  ⟨_, isChartFamily_chartFamily hσ hϖ hmh hx J⟩

/-- For a chart family `F` to depth `J ≠ 0` with integral coordinates, the vector `F a` has leading
index `a` for all `a ∈ A`. -/
theorem IsChartFamily.leadingIndex_eq (hF : E.IsChartFamily v σ ϖ x J F) (hJ : J ≠ 0)
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (hmh : m.Coprime h) (hx : ∀ p, 0 ≤ v (x p)) :
    ∀ a ∈ E.A, leadingIndex v (F a) = a := by
  refine chart_induction hmh fun a ha h1 h2 => ?_
  -- Up to larger leading index `F a` is the sum of the first term and of the possible `e_a`.
  suffices leadingIndex v (E.chartStep σ ϖ F a + E.chartStart ϖ a) = a by
    have hlt : F a - (E.chartStep σ ϖ F a + E.chartStart ϖ a) ∈
        leadingIndexSubmodule v h (a + 1) := by
      rw [← sub_add_cancel (_ - _) (E.chartSum x F a)]
      refine add_mem ?_ (by simpa using
        chartSum_mem_leadingIndexSubmodule (j := 0) hx (by simpa using hF.mem))
      simpa only [sub_sub] using leadingIndexSubmodule_antitone (by omega) (hF.relation a ha)
    rw [← add_sub_cancel (E.chartStep σ ϖ F a + _) (F a), leadingIndex_add_eq_left_of_lt, this]
    rw [this]
    exact lt_of_lt_of_le (by exact_mod_cast lt_add_one a) (mem_leadingIndexSubmodule.mp hlt)
  by_cases haB : a ∈ residueBasis h E.A
  · rcases eq_or_ne a E.chartTop with rfl | hne
    · rw [chartStep_chartTop, zero_add, chartStart_chartTop, leadingIndex_indexVector hϖ]
    · rw [chartStep_of_mem_residueBasis haB hne, chartStart_of_ne hne, add_zero,
        Ring.inverse_eq_inv', leadingIndex_inv_pow_smul_superbasicFrobenius hσ hϖ, h2 haB hne,
        ← WithTop.coe_add]
      congr 1
      ring
  · have hah : a - h ∈ E.A := by simpa [ha] using haB
    rw [chartStep_of_sub_mem hah, chartStart_of_ne (ne_chartTop_of_sub_mem hah), add_zero,
      leadingIndex_smul (k := 1) hϖ, h1 hah, ← WithTop.coe_add]
    congr 1
    ring

/-! ### The lattice of a chart family -/

variable (E v σ ϖ x) in
/-- The `O`-submodule of `K^h` spanned by the vectors `F a`, `a ∈ A`, of all families `F` that
satisfy the chart relations with coordinates `x` up to depth `chartDepth`. If `σ` preserves `v`,
`v ϖ = 1`, `m` is coprime to `h` and the coordinates are integral, then it is a lattice with set of
leading indices `A` (`TauCeti.ExtendedSemiModule.fg_chartLattice`,
`TauCeti.ExtendedSemiModule.leadingIndices_chartLattice`), and it is spanned by the vectors of any
single such family (`TauCeti.ExtendedSemiModule.IsChartFamily.span_image_eq`). -/
noncomputable def chartLattice : Submodule (AddValuation.toValuation v).integer (Fin h → K) :=
  span _ {z | ∃ F, E.IsChartFamily v σ ϖ x E.chartDepth F ∧ ∃ a ∈ E.A, F a = z}

omit [NeZero h] in
/-- A vector of leading index at least `a + J`, for some `a ∈ A` and `J ≥ chartDepth`, has leading
index at least `chartTop`. -/
theorem leadingIndexSubmodule_add_le_leadingIndexSubmodule_chartTop {J : ℕ}
    (hJ : E.chartDepth ≤ J) (ha : a ∈ E.A) :
    leadingIndexSubmodule v h (a + J) ≤ leadingIndexSubmodule v h E.chartTop :=
  leadingIndexSubmodule_antitone (by have := chartTop_le_add_chartDepth ha; omega)

omit [NeZero h] in
/-- An `O`-submodule whose leading indices include `A` contains all vectors of leading index at
least `chartTop`. -/
theorem leadingIndexSubmodule_chartTop_le (hmh : m.Coprime h)
    {N : Submodule (AddValuation.toValuation v).integer (Fin h → K)}
    (hN : E.A ⊆ leadingIndices v (N : Set (Fin h → K))) :
    leadingIndexSubmodule v h E.chartTop ≤ N := fun _ hz =>
  mem_of_Ici_subset_leadingIndices ((Ici_chartTop_subset hmh).trans hN)
    (mem_leadingIndexSubmodule.mp hz)

/-- The span of a chart family is generated by its values on the residue basis, and has set of
leading indices `A`. -/
private theorem IsChartFamily.span_image_eq_and_leadingIndices_eq
    (hF : E.IsChartFamily v σ ϖ x J F) (hJ : E.chartDepth ≤ J) (hσ : ∀ c, v (σ c) = v c)
    (hϖ : v ϖ = 1) (hmh : m.Coprime h) (hx : ∀ p, 0 ≤ v (x p)) :
    span (AddValuation.toValuation v).integer (F '' E.A) = span _ (F '' residueBasis h E.A) ∧
      leadingIndices v (span (AddValuation.toValuation v).integer (F '' E.A) :
        Set (Fin h → K)) = E.A := by
  have hA := E.isNormalizedSemiModule
  have hbij := hA.toIsSemiModule.bijOn_semiModuleCycle hmh
  have hB (i : Fin h) : semiModuleCycle m h E.A i ∈ residueBasis h E.A := hbij.mapsTo i.isLt
  have hlead := hF.leadingIndex_eq (E.chartDepth_pos.trans_le hJ).ne' hσ hϖ hmh hx
  set S := span (AddValuation.toValuation v).integer (F '' residueBasis h E.A) with hS
  have hSrange : S = span _ (Set.range fun i : Fin h => F (semiModuleCycle m h E.A i)) := by
    rw [hS, hA.toIsSemiModule.image_residueBasis_eq_range hmh]
  have hAS : leadingIndices v (S : Set (Fin h → K)) = E.A := by
    ext a
    rw [hSrange, mem_leadingIndices_span_iff hϖ (fun i => hlead _ (residueBasis_subset (hB i)))
        fun i j hij => Fin.ext (eq_of_semiModuleCycle_modEq hmh i.isLt j.isLt hij),
      mem_iff_exists_mem_residueBasis_add_mul_eq (NeZero.pos h) hA.bddBelow hA.add_h_mem]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, hB i, t, by ring⟩
    · rintro ⟨b, hb, t, rfl⟩
      obtain ⟨i, hi, rfl⟩ := hbij.surjOn hb
      exact ⟨⟨i, hi⟩, t, by ring⟩
  have hle : span (AddValuation.toValuation v).integer (F '' E.A) = S := by
    refine le_antisymm (span_le.mpr ?_) (span_mono ?_)
    · rintro _ ⟨a, ha, rfl⟩
      -- Induct on `φ a`, which is larger than the values of `φ` that occur in the relation.
      obtain ⟨n, hn⟩ := E.exists_φ_eq_coe ha
      induction n using Nat.strong_induction_on generalizing a with
      | _ n ih =>
        by_cases haB : a ∈ residueBasis h E.A
        · exact subset_span ⟨a, haB, rfl⟩
        · have hah : a - h ∈ E.A := by simpa [ha] using haB
          have hlt {c : ℤ} (hc : c ∈ E.A) (hca : E.φ c < E.φ a) : F c ∈ S := by
            obtain ⟨k, hk⟩ := E.exists_φ_eq_coe hc
            exact ih k (by rw [hk, hn] at hca; exact_mod_cast hca) c hc hk
          have hrel := leadingIndexSubmodule_add_le_leadingIndexSubmodule_chartTop hJ ha
            (hF.relation a ha)
          rw [SetLike.mem_coe, ← sub_add_cancel (F a)
            (E.chartStep σ ϖ F a + E.chartStart ϖ a + E.chartSum x F a)]
          rw [chartStep_of_sub_mem hah, chartStart_of_ne (ne_chartTop_of_sub_mem hah), add_zero]
            at hrel ⊢
          refine add_mem (leadingIndexSubmodule_chartTop_le hmh hAS.superset hrel)
            (add_mem ?_ (chartSum_mem hx fun c hc => ?_))
          · exact AddValuation.smul_mem_of_nonneg (zero_le_one.trans_eq hϖ.symm)
              (hlt hah (by simpa using E.φ_lt_φ_add_h hah))
          · obtain ⟨-, hcA, -, hca, -⟩ := E.mem_chartIndices.mp hc
            exact hlt hcA hca
    · exact Set.image_mono residueBasis_subset
  exact ⟨hle, by rw [hle, hAS]⟩

/-- Every chart family to depth at least `chartDepth` with integral coordinates `x` spans the
lattice `chartLattice`. -/
theorem IsChartFamily.span_image_eq (hF : E.IsChartFamily v σ ϖ x J F) (hJ : E.chartDepth ≤ J)
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (hmh : m.Coprime h) (hx : ∀ p, 0 ≤ v (x p)) :
    span (AddValuation.toValuation v).integer (F '' E.A) = E.chartLattice v σ ϖ x := by
  have hF' := hF.mono hJ
  refine le_antisymm (span_mono ?_) (span_le.mpr ?_)
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨F, hF', a, ha, rfl⟩
  · rintro _ ⟨G, hG, a, ha, rfl⟩
    obtain ⟨-, hAF⟩ := hF.span_image_eq_and_leadingIndices_eq hJ hσ hϖ hmh hx
    rw [SetLike.mem_coe, ← sub_add_cancel (G a) (F a)]
    exact add_mem (leadingIndexSubmodule_chartTop_le hmh hAF.superset
      (leadingIndexSubmodule_add_le_leadingIndexSubmodule_chartTop le_rfl ha
        (hG.sub_mem_leadingIndexSubmodule hF' hσ hϖ hmh hx a ha)))
      (subset_span ⟨a, ha, rfl⟩)

/-- The values on the residue basis of `A` of a chart family to depth at least `chartDepth` with
integral coordinates generate the chart lattice. -/
theorem IsChartFamily.span_image_residueBasis_eq (hF : E.IsChartFamily v σ ϖ x J F)
    (hJ : E.chartDepth ≤ J) (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (hmh : m.Coprime h)
    (hx : ∀ p, 0 ≤ v (x p)) :
    span (AddValuation.toValuation v).integer (F '' residueBasis h E.A) =
      E.chartLattice v σ ϖ x :=
  (hF.span_image_eq_and_leadingIndices_eq hJ hσ hϖ hmh hx).1.symm.trans
    (hF.span_image_eq hJ hσ hϖ hmh hx)

/-- The vectors `F a`, `a ∈ A`, of a chart family `F` to depth at least `chartDepth` lie in the
chart lattice. -/
theorem IsChartFamily.mem_chartLattice (hF : E.IsChartFamily v σ ϖ x J F) (hJ : E.chartDepth ≤ J)
    (ha : a ∈ E.A) : F a ∈ E.chartLattice v σ ϖ x :=
  subset_span ⟨F, hF.mono hJ, a, ha, rfl⟩

section Lattice

variable (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (hmh : m.Coprime h) (hx : ∀ p, 0 ≤ v (x p))
include hσ hϖ hmh hx

/-- The set of leading indices of a chart lattice with integral coordinates is `A`. -/
theorem leadingIndices_chartLattice :
    leadingIndices v (E.chartLattice v σ ϖ x : Set (Fin h → K)) = E.A := by
  obtain ⟨F, hF⟩ := exists_isChartFamily hσ hϖ hmh hx E.chartDepth
  obtain ⟨-, hAF⟩ := hF.span_image_eq_and_leadingIndices_eq le_rfl hσ hϖ hmh hx
  rwa [hF.span_image_eq le_rfl hσ hϖ hmh hx] at hAF

/-- A chart lattice with integral coordinates is finitely generated over the valuation ring. -/
theorem fg_chartLattice : (E.chartLattice v σ ϖ x).FG := by
  obtain ⟨F, hF⟩ := exists_isChartFamily hσ hϖ hmh hx E.chartDepth
  exact hF.span_image_residueBasis_eq le_rfl hσ hϖ hmh hx ▸
    fg_span ((finite_residueBasis E.isNormalizedSemiModule.add_h_mem).image F)

/-- A chart lattice with integral coordinates contains all vectors of leading index at least
`chartTop`. -/
theorem leadingIndexSubmodule_chartTop_le_chartLattice :
    leadingIndexSubmodule v h E.chartTop ≤ E.chartLattice v σ ϖ x :=
  leadingIndexSubmodule_chartTop_le hmh (leadingIndices_chartLattice hσ hϖ hmh hx).superset

/-- Let `n ≤ φ a` and `J ≥ chartDepth`. Every vector of leading index at least `a + J` lies in the
`n`-th superlevel lattice of a chart lattice with integral coordinates. -/
theorem mem_superlevel_chartLattice_of_mem {n : ℕ} (hJ : E.chartDepth ≤ J) (hn : n ≤ E.φ a)
    {z : Fin h → K} (hz : z ∈ leadingIndexSubmodule v h (a + J)) :
    z ∈ superlevel hσ m ϖ (E.chartLattice v σ ϖ x) n := by
  have ha : a ∈ E.A := E.φ_ne_bot_iff.mp (ne_bot_of_le_ne_bot (WithBot.natCast_ne_bot n) hn)
  have htop := leadingIndexSubmodule_chartTop_le_chartLattice (E := E) hσ hϖ hmh hx
  refine (mem_superlevel hσ).mpr
    ⟨htop (leadingIndexSubmodule_add_le_leadingIndexSubmodule_chartTop hJ ha hz),
      htop (leadingIndexSubmodule_add_le_leadingIndexSubmodule_chartTop hJ
        (add_sub_mul_mem_of_le_φ hn) ?_)⟩
  exact inv_pow_smul_superbasicFrobenius_mem_leadingIndexSubmodule hσ hϖ (by linarith) hz

omit hσ hϖ hmh hx in
/-- For `a ∈ A`, a chart family `F` to depth `J` satisfies the relation
`F (a + h) = ϖ F a + chartSum x F (a + h)` up to a vector of leading index at least `a + h + J`. -/
theorem IsChartFamily.relation_add_h (hF : E.IsChartFamily v σ ϖ x J F) (ha : a ∈ E.A) :
    F (a + h) - (ϖ • F a + E.chartSum x F (a + h)) ∈ leadingIndexSubmodule v h (a + h + J) := by
  have hah := E.isNormalizedSemiModule.add_h_mem a ha
  have hmem : a + h - h ∈ E.A := by simpa using ha
  simpa [chartStep_of_sub_mem hmem, chartStart_of_ne (ne_chartTop_of_sub_mem hmem)] using
    hF.relation _ hah

/-- For large `a` the vector `ϖ ^ (-φ a) Φ (F a)` lies in the lattice of the chart family `F`. -/
private theorem IsChartFamily.mem_superlevel_of_mem_residueBasis
    (hF : E.IsChartFamily v σ ϖ x J F) (hJ : E.chartDepth ≤ J) (hb : b ∈ residueBasis h E.A)
    (k : ℕ) : F (b - m + (E.chartShift + k : ℕ) * h) ∈
      superlevel hσ m ϖ (E.chartLattice v σ ϖ x) (E.chartShift + k) := by
  have hφ (k : ℕ) := φ_add_mul_eq_of_chartShift_le hmh hb (Nat.le_add_right E.chartShift k)
  have hmem (k : ℕ) : b - m + (E.chartShift + k : ℕ) * h ∈ E.A :=
    E.φ_ne_bot_iff.mp (by rw [hφ]; exact WithBot.natCast_ne_bot _)
  induction k with
  | zero =>
    refine (mem_superlevel hσ).mpr ⟨hF.mem_chartLattice hJ (hmem 0), ?_⟩
    rcases eq_or_ne b E.chartTop with rfl | hne
    · exact leadingIndexSubmodule_chartTop_le_chartLattice hσ hϖ hmh hx
        (inv_pow_smul_superbasicFrobenius_mem_leadingIndexSubmodule hσ hϖ
          (by push_cast; linarith) (hF.mem _ (hmem 0)))
    · have hbA := residueBasis_subset hb
      have hrel := leadingIndexSubmodule_chartTop_le_chartLattice hσ hϖ hmh hx
        (leadingIndexSubmodule_add_le_leadingIndexSubmodule_chartTop hJ hbA (hF.relation b hbA))
      have := sub_mem (sub_mem (hF.mem_chartLattice hJ hbA) hrel) (chartSum_mem (a := b) hx
        fun c hc => hF.mem_chartLattice hJ (E.mem_chartIndices.mp hc).2.1)
      simpa [chartStart_of_ne hne, chartStep_of_mem_residueBasis hb hne,
        Ring.inverse_eq_inv'] using this
  | succ k ih =>
    have hadd : b - m + (E.chartShift + (k + 1) : ℕ) * h =
      b - m + (E.chartShift + k : ℕ) * h + h := by push_cast; ring
    have hrel := hF.relation_add_h (hmem k)
    rw [chartSum_add_h_eq_zero (by rw [← hadd, hφ, hφ]; norm_cast), add_zero] at hrel
    rw [hadd, ← sub_add_cancel (F _) (ϖ • F _)]
    exact add_mem (mem_superlevel_chartLattice_of_mem hσ hϖ hmh hx hJ (by rw [← hadd, hφ]) hrel)
      ((smul_mem_superlevel_succ_iff hσ hϖ (hF.mem_chartLattice hJ (hmem k))).mpr ih)

/-- **Divisibility of the vectors of a chart family.** Let `F` be a chart family to depth at least
`chartDepth` with integral coordinates. If `n ≤ φ a`, then the vectors `F a` and `ϖ ^ (-n) Φ (F a)`
lie in the chart lattice. -/
theorem IsChartFamily.mem_superlevel (hF : E.IsChartFamily v σ ϖ x J F) (hJ : E.chartDepth ≤ J)
    {n : ℕ} (hn : n ≤ E.φ a) : F a ∈ superlevel hσ m ϖ (E.chartLattice v σ ϖ x) n := by
  have hA := E.isNormalizedSemiModule
  have hh : (0 : ℤ) < h := by exact_mod_cast NeZero.pos h
  -- Beyond some bound every `a` is some `b - m + (N + k) h`; below it use descending induction.
  induction hk : (E.chartTop + E.chartShift * h - m - a).toNat
    using Nat.strong_induction_on generalizing a n with
  | _ k ih =>
    subst hk
    by_cases hle : E.chartTop + E.chartShift * h - m ≤ a
    · obtain ⟨b, ⟨hb, hmod⟩, -⟩ :=
        hA.toIsSemiModule.existsUnique_mem_residueBasis_modEq (NeZero.pos h) hmh (a + m)
      obtain ⟨t, ht⟩ := hmod.dvd
      have hbc := le_chartTop hb
      obtain ⟨k, rfl⟩ := Int.exists_add_of_le
        (le_of_mul_le_mul_left (by linarith) hh : (E.chartShift : ℤ) ≤ t)
      obtain rfl : a = b - m + (E.chartShift + k : ℕ) * h := by push_cast; linarith
      rw [φ_add_mul_eq_of_chartShift_le hmh hb (Nat.le_add_right _ _), Nat.cast_le] at hn
      exact superlevel_antitone hσ hϖ hn
        (hF.mem_superlevel_of_mem_residueBasis hσ hϖ hmh hx hJ hb k)
    · have ha : a ∈ E.A := E.φ_ne_bot_iff.mp (ne_bot_of_le_ne_bot (WithBot.natCast_ne_bot n) hn)
      have hn' : ((n + 1 : ℕ) : WithBot ℕ) ≤ E.φ (a + h) := by
        push_cast
        exact (add_le_add_left hn 1).trans (E.φ_add_h a)
      rw [← smul_mem_superlevel_succ_iff hσ hϖ (hF.mem_chartLattice hJ ha)]
      have h1 := ih _ (by omega) hn' rfl
      have h2 := mem_superlevel_chartLattice_of_mem hσ hϖ hmh hx hJ hn' (hF.relation_add_h ha)
      have h3 : E.chartSum x F (a + h) ∈ superlevel hσ m ϖ (E.chartLattice v σ ϖ x) (n + 1) :=
        chartSum_mem hx fun c hc => by
          obtain ⟨-, hcA, hac, -, h4⟩ := E.mem_chartIndices.mp hc
          simp only [add_sub_cancel_right] at hac h4
          refine ih _ (by omega) ?_ rfl
          obtain ⟨i, hi⟩ := E.exists_φ_eq_coe hcA
          have := hn.trans_lt h4
          rw [hi] at this ⊢
          norm_cast at this ⊢
      convert sub_mem (sub_mem h1 h2) h3 using 1
      abel

/-- A chart lattice with integral coordinates is stable under the superbasic Frobenius. -/
theorem superbasicFrobenius_mem_chartLattice {z : Fin h → K}
    (hz : z ∈ E.chartLattice v σ ϖ x) :
    superbasicFrobenius m σ ϖ z ∈ E.chartLattice v σ ϖ x := by
  have hle : E.chartLattice v σ ϖ x ≤ superlevel hσ m ϖ (E.chartLattice v σ ϖ x) 0 := by
    refine span_le.mpr ?_
    rintro _ ⟨F, hF, a, ha, rfl⟩
    refine hF.mem_superlevel hσ hϖ hmh hx le_rfl ?_
    obtain ⟨n, hn⟩ := E.exists_φ_eq_coe ha
    rw [hn]
    exact_mod_cast n.zero_le
  simpa using ((mem_superlevel hσ).mp (hle hz)).2

/-- For a chart family to depth at least `chartDepth` with integral coordinates, the matrix whose
rows are its `h` values on the cycle that runs through the residue basis of `A` has a determinant of
valuation `0`. -/
theorem IsChartFamily.map_det_eq_zero (hF : E.IsChartFamily v σ ϖ x J F) (hJ : E.chartDepth ≤ J) :
    v (Matrix.of fun i : Fin h => F (semiModuleCycle m h E.A i)).det = 0 := by
  have hspan := hF.span_image_residueBasis_eq hJ hσ hϖ hmh hx
  rw [E.isNormalizedSemiModule.toIsSemiModule.image_residueBasis_eq_range hmh] at hspan
  have hbij := E.isNormalizedSemiModule.toIsSemiModule.bijOn_semiModuleCycle hmh
  obtain ⟨n, hn, -⟩ := exists_map_det_eq_of_injective (v := v)
    (fun i => hF.leadingIndex_eq (E.chartDepth_pos.trans_le hJ).ne' hσ hϖ hmh hx _
      (residueBasis_subset (hbij.mapsTo i.isLt)))
    fun i j hij => Fin.ext (eq_of_semiModuleCycle_modEq hmh i.isLt j.isLt hij)
  -- The valuation is `0` because the set of leading indices `A` of the span is normalized.
  refine (isNormalizedSemiModule_leadingIndices_span_iff (m := m) hσ hϖ
    (v.ne_top_iff.mp (hn ▸ WithTop.coe_ne_top)) ?_).mp ?_
  · rw [hspan]
    exact fun _ => superbasicFrobenius_mem_chartLattice hσ hϖ hmh hx
  · rw [hspan, leadingIndices_chartLattice hσ hϖ hmh hx]
    exact E.isNormalizedSemiModule

/-- Viehmann's function of a chart lattice with integral coordinates is at least `φ`. -/
theorem φ_le_frobeniusDivisibility_chartLattice (a : ℤ) :
    E.φ a ≤ frobeniusDivisibility v m σ ϖ (E.chartLattice v σ ϖ x) a := by
  by_cases ha : a ∈ E.A
  · obtain ⟨F, hF⟩ := exists_isChartFamily hσ hϖ hmh hx E.chartDepth
    obtain ⟨n, hn⟩ := E.exists_φ_eq_coe ha
    rw [hn, coe_le_frobeniusDivisibility_iff hσ hϖ
      (leadingIndices_chartLattice hσ hϖ hmh hx ▸ E.isNormalizedSemiModule.bddBelow)
      fun _ => superbasicFrobenius_mem_chartLattice hσ hϖ hmh hx]
    have := (mem_superlevel hσ).mp (hF.mem_superlevel hσ hϖ hmh hx le_rfl hn.ge)
    exact ⟨F a, this.1, hF.leadingIndex_eq E.chartDepth_pos.ne' hσ hϖ hmh hx a ha, this.2⟩
  · simp [(E.φ_eq_bot_iff a).mpr ha]

end Lattice

end Family

end TauCeti.ExtendedSemiModule
