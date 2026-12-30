/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Computability.Pointclass.Analytical.Basic
import TauCeti.Computability.SingleOracle.FiniteUse
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.TypeTwo.Interpreter
import TauCeti.Data.PFun.Basic

/-!
# Boldface agreement between `Σ¹₁(z)` and analytic sets

A subset `A` of Baire space `ℕ → ℕ` is Mathlib's `MeasureTheory.AnalyticSet` if and only if it is
lightface `Σ¹₁` relative to some oracle stream `z : ℕ → ℕ`
(`TauCeti.AnalyticalPointset.analyticSet_iff_exists_isSigma11In`).

* From `Σ¹₁(z)` to analytic: by finite use of oracle programs, the set of pairs `(y, x)` on which
  `Code.eval (join (join z y) x) c 0` diverges is closed in `(ℕ → ℕ) × (ℕ → ℕ)`, hence Polish, and
  `A` is its projection to the first coordinate.
* From analytic to `Σ¹₁(z)`: a nonempty analytic subset of Baire space is the continuous image of
  `ℕ → ℕ` under some `f`, which is Type-2 computable relative to some advice `z`. Then `y ∈ A`
  holds iff some `x` satisfies `∀ n, f x n = y n`, expressed as the divergence of an unbounded
  search for a coordinate where `f x n ≠ y n`.

## Main results

* `TauCeti.AnalyticalPointset.IsSigma11In.analyticSet`: every `Σ¹₁(z)` subset of Baire space is
  analytic.
* `TauCeti.AnalyticalPointset.exists_isSigma11In_of_analyticSet`: every analytic subset of Baire
  space is `Σ¹₁(z)` for some `z`.
* `TauCeti.AnalyticalPointset.analyticSet_iff_exists_isSigma11In`: the boldface agreement theorem
  on Baire space.
* `TauCeti.AnalyticalPointset.analyticSet_compl_iff_exists_isPi11In`: the dual coanalytic form.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, 2009, Chapter 3E.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter IV.
-/

public section

open TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti.AnalyticalPointset

/-- The map `(y, x) ↦ join (join z y) x` is continuous on Baire space. -/
private theorem continuous_join_left (z : ℕ → ℕ) :
    Continuous fun p : (ℕ → ℕ) × (ℕ → ℕ) => join (join z p.1) p.2 := by
  refine continuous_pi fun n => ?_
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · simpa only [join_two_mul] using continuous_const (y := z m)
    · have hc : Continuous fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.1 m :=
        (continuous_apply m).comp continuous_fst
      simpa only [join_two_mul, join_two_mul_add_one] using hc
  · have hc : Continuous fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.2 k :=
      (continuous_apply k).comp continuous_snd
    simpa only [join_two_mul_add_one] using hc

/-- The divergence locus of an oracle program on `join (join z y) x` is closed. -/
private theorem isClosed_not_dom_eval (z : ℕ → ℕ) (c : Code) (n : ℕ) :
    IsClosed {p : (ℕ → ℕ) × (ℕ → ℕ) | ¬ (Code.eval (join (join z p.1) p.2 : ℕ →. ℕ) c n).Dom} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  have hdom : (Code.eval (join (join z p.1) p.2 : ℕ →. ℕ) c n).Dom := not_not.1 hp
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨m, hm⟩ := Code.exists_cylinder_mem_eval hv
  refine ⟨(fun q : (ℕ → ℕ) × (ℕ → ℕ) => join (join z q.1) q.2) ⁻¹'
      PiNat.cylinder (join (join z p.1) p.2) m, ?_, ?_, ?_⟩
  · intro q hq
    exact not_not.2 (Part.dom_iff_mem.2 ⟨v, hm _ hq⟩)
  · exact (PiNat.isOpen_cylinder (fun _ => ℕ) _ m).preimage (continuous_join_left z)
  · exact PiNat.self_mem_cylinder _ m

/-- Every `Σ¹₁(z)` subset of Baire space is analytic. -/
theorem IsSigma11In.analyticSet {z : ℕ → ℕ} {A : Set (ℕ → ℕ)}
    (hA : IsSigma11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A) :
    MeasureTheory.AnalyticSet A := by
  obtain ⟨c, hc⟩ := isSigma11In_iff.1 hA
  let S : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    {p | ¬ (Code.eval (join (join z p.1) p.2 : ℕ →. ℕ) c 0).Dom}
  have : PolishSpace S := (isClosed_not_dom_eval z c 0).polishSpace
  have hrange : Set.range (fun p : S => p.val.1) = A := by
    ext y
    simp only [Set.mem_range, Subtype.exists, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨y', x⟩, hx, rfl⟩
      exact (hc () y').2 ⟨x, by simpa using hx⟩
    · intro hy
      obtain ⟨x, hx⟩ := (hc () y).1 hy
      exact ⟨(y, x), by simpa using hx, rfl⟩
  rw [← hrange]
  exact MeasureTheory.analyticSet_range_of_polishSpace (continuous_fst.comp continuous_subtypeVal)

/-- Address map reading `join z x` inside `join (join z y) x`. -/
private def skipMiddleAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 * n else n

private theorem join_comp_skipMiddleAddr (z y x : ℕ → ℕ) :
    join (join z y) x ∘ skipMiddleAddr = join z x := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [skipMiddleAddr]
  · simp [skipMiddleAddr]

private theorem computable_skipMiddleAddr : Computable skipMiddleAddr := by
  open Primrec in
  exact (ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
    (nat_mul.comp (const 2) .id) .id).to_comp

/-- An unbounded search over a `{0, 1}`-valued test halts iff the test returns `0` somewhere. -/
private theorem dom_eval_rfind'_probe_iff {O : ℕ →. ℕ} {probe : Code} {p : ℕ → Prop}
    [DecidablePred p]
    (hprobe : ∀ n, Code.eval O probe (Nat.pair 0 n) =
      Part.some (if p n then 1 else 0)) :
    (Code.eval O (.comp (.rfind' probe) (.pair (.pair .left .right) .zero)) 0).Dom ↔
      ∃ n, ¬ p n := by
  rw [Code.eval_comp, Code.eval_pair_left_right_zero, PFun.some_bind, Code.eval_rfind',
    Part.dom_iff_mem]
  simp only [Part.mem_map_iff, Nat.add_zero]
  constructor
  · rintro ⟨_, n, hn, -⟩
    have hspec := Nat.rfind_spec hn
    simp only [hprobe] at hspec
    exact ⟨n, fun hp => by simp [hp] at hspec⟩
  · intro hex
    classical
    refine ⟨Nat.find hex, Nat.find hex, Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩, rfl⟩
    · simp [hprobe, Nat.find_spec hex]
    · simp [hprobe, not_not.1 (Nat.find_min hex hk)]

/-- From a Type-2 computation of `f` relative to `z`, build a program whose divergence on
`join (join z y) x` characterizes `f x = y`. -/
private theorem exists_code_eq_range_witness {eF : Code} {z : ℕ → ℕ} {f : (ℕ → ℕ) → ℕ → ℕ}
    (hf : ComputesIn z eF f) :
    ∃ c : Code, ∀ y x, ¬ (Code.eval (join (join z y) x : ℕ →. ℕ) c 0).Dom ↔ f x = y := by
  obtain ⟨cfAddr, hcfAddr⟩ := Code.exists_code_of_computable computable_skipMiddleAddr
  obtain ⟨cyAddr, hcyAddr⟩ := Code.exists_code_of_computable
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
      (Primrec.const 2)).to_comp
  obtain ⟨ceq, hceq⟩ := Code.exists_code_of_computable
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)) (Primrec.const 1) (Primrec.const 0)).to_comp
  let fCode : Code := eF.subst (.comp .oracle cfAddr)
  let yCode : Code := .comp .oracle cyAddr
  let probe : Code := .comp ceq (.pair (.comp fCode .right) (.comp yCode .right))
  refine ⟨.comp (.rfind' probe) (.pair (.pair .left .right) .zero), fun y x => ?_⟩
  have hprobe : ∀ n, Code.eval (join (join z y) x : ℕ →. ℕ) probe (Nat.pair 0 n) =
      Part.some (if f x n = y n then 1 else 0) := fun n => by
    have hfx : Code.eval (join (join z y) x : ℕ →. ℕ) fCode n = Part.some (f x n) := by
      have hsrc : Code.eval (join (join z y) x : ℕ →. ℕ) (.comp .oracle cfAddr) =
          (join z x : ℕ →. ℕ) := funext fun k => by
        rw [Code.eval_comp_oracle (hcfAddr _ k), PFun.coe_val, PFun.coe_val]
        exact congrArg Part.some (congrFun (join_comp_skipMiddleAddr z y x) k)
      rw [Code.eval_subst, hsrc, computesIn_iff.1 hf x n]
    have hyn : Code.eval (join (join z y) x : ℕ →. ℕ) yCode n = Part.some (y n) := by
      rw [Code.eval_comp_oracle (hcyAddr _ n), PFun.coe_val]
      have haddr : 4 * id n + 2 = 2 * (2 * n + 1) := by simp only [id_eq]; omega
      rw [haddr, join_two_mul, join_two_mul_add_one]
    rw [Code.eval_comp_pair
      (by rw [Code.eval_comp, Code.eval_right, Nat.unpair_pair, PFun.some_bind, hfx]
          exact Part.mem_some _)
      (by rw [Code.eval_comp, Code.eval_right, Nat.unpair_pair, PFun.some_bind, hyn]
          exact Part.mem_some _), hceq]
    simp
  rw [dom_eval_rfind'_probe_iff hprobe, not_exists]
  exact ⟨fun h => funext fun n => not_not.1 (h n), fun h n => by simp [h]⟩

/-- Every analytic subset of Baire space is `Σ¹₁(z)` for some oracle stream `z`. -/
theorem exists_isSigma11In_of_analyticSet {A : Set (ℕ → ℕ)}
    (hA : MeasureTheory.AnalyticSet A) :
    ∃ z : ℕ → ℕ, IsSigma11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A := by
  by_cases hne : A.Nonempty
  · obtain ⟨Y, tY, pY, g, hg, hrg⟩ := MeasureTheory.analyticSet_iff_exists_polishSpace_range.1 hA
    let _ : TopologicalSpace Y := tY
    let _ : PolishSpace Y := pY
    obtain ⟨y₀, hy₀⟩ := hne
    have : Nonempty Y := ⟨(hrg ▸ hy₀).choose⟩
    obtain ⟨h, hh, hsh⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
    have hrange : Set.range (g ∘ h) = A := by rw [Set.range_comp, hsh.range_eq, Set.image_univ, hrg]
    obtain ⟨z, hz⟩ := continuous_iff_exists_type2ComputableIn.1 (hg.comp hh)
    obtain ⟨eF, heF⟩ := type2ComputableIn_iff.1 hz
    obtain ⟨c, hc⟩ := exists_code_eq_range_witness heF
    refine ⟨z, isSigma11In_iff.2 ⟨c, fun () y => ?_⟩⟩
    rw [← hrange, Set.mem_range]
    exact exists_congr fun x => (hc y x).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨fun _ => 0, isSigma11In_iff.2 ⟨.zero, fun () _ => by simp⟩⟩

/-- **Boldface agreement on Baire space.** A subset of `ℕ → ℕ` is analytic if and only if it is
`Σ¹₁(z)` for some real `z : ℕ → ℕ`. -/
theorem analyticSet_iff_exists_isSigma11In (A : Set (ℕ → ℕ)) :
    MeasureTheory.AnalyticSet A ↔ ∃ z : ℕ → ℕ, IsSigma11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A :=
  ⟨exists_isSigma11In_of_analyticSet, fun ⟨_, h⟩ => h.analyticSet⟩

/-- **Boldface agreement for coanalytic sets.** A subset of `ℕ → ℕ` is coanalytic if and only if
it is `Π¹₁(z)` for some real `z : ℕ → ℕ`. -/
theorem analyticSet_compl_iff_exists_isPi11In (A : Set (ℕ → ℕ)) :
    MeasureTheory.AnalyticSet Aᶜ ↔ ∃ z : ℕ → ℕ, IsPi11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A := by
  simpa only [isPi11In_iff, Set.mem_compl_iff] using analyticSet_iff_exists_isSigma11In Aᶜ

end TauCeti.AnalyticalPointset
