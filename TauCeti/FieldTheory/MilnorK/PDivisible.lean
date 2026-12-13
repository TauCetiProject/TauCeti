/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.RingTheory.MilnorK.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.Frobenius.Range
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.FieldTheory.PurelyInseparable.PowerBasis
import TauCeti.RingTheory.MilnorK.Divisible
import TauCeti.RingTheory.MilnorK.Transfer.Norm

/-!
# `p`-divisibility of Milnor K-theory of fields of imperfection degree at most one

Let `F` be a field of characteristic `p > 0` and write `F ^ p` for its subfield of `p`-th powers.
If `F` has degree at most `p` over `F ^ p`, then the Milnor K-groups `K_nᴹ(F)` are `p`-divisible
for every `n ≥ 2`. This applies to every one-variable function field over a perfect field, in
particular to every global function field, where `[F : F ^ p] = p`. Degree one is excluded:
`K_1ᴹ(F) = Fˣ` is `p`-divisible only when `F` is perfect.

The proof is Bass and Tate's norm argument. Let `a, b ∈ Fˣ`. If `a = c ^ p` is a `p`-th power, then
`{a, b} = p {c, b}`. Otherwise let `α` be a `p`-th root of `a`, so that `F⟮α⟯ / F` is purely
inseparable of degree `p`. If `b` lies in the subfield `F ^ p(a)`, which is all of `F` when
`[F : F ^ p] ≤ p`, then `b` has a `p`-th root `β ∈ F⟮α⟯`, and the norm of `β` is `b`. The
projection formula for the simple transfer `N_{α/F}` and its identification with the norm in degree
one give

`{a, b} = {a} · N_{α/F}{β} = N_{α/F}({α ^ p} · {β}) = p N_{α/F}{α, β}`.

Every symbol of length at least two starts with a symbol `{a, b}`, so `K_nᴹ(F)` is `p`-divisible.

## Main results

* `TauCeti.MilnorK.exists_nsmul_eq_ofUnit_mul_ofUnit_of_mem_adjoin`: `{a, b} ∈ p K_2ᴹ(F)` when
  `b ∈ F ^ p(a)`, for any field of exponential characteristic `p`.
* `TauCeti.MilnorK.surjective_nsmul_degree_of_rank_le`: multiplication by `p` is onto `K_nᴹ(F)`
  for `n ≥ 2` when `[F : F ^ p] ≤ p`.
* `TauCeti.IsFunctionField.surjective_nsmul_milnorKDegree`: the same for every one-variable
  function field over a perfect field.

## References

* H. Bass and J. Tate, *The Milnor ring of a global field*, in *Algebraic K-theory II*, Lecture
  Notes in Mathematics 342 (1973), 349–446, Chapter I, Proposition 5.13 and its proof.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), §III.7.5: Definition 7.5 and the projection formula 7.5.2.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti

namespace MilnorK

variable {F : Type*} [Field F]

/-- If some `a ∈ F` is not a `p`-th power, then the exponential characteristic `p` is prime. -/
private theorem prime_of_notMem_fieldRange_frobenius (p : ℕ) [ExpChar F p] {a : F}
    (ha : a ∉ (frobenius F p).fieldRange) : p.Prime :=
  (expChar_is_prime_or_one F p).resolve_right (by
    rintro rfl
    exact ha ⟨a, by rw [frobenius_def, pow_one]⟩)

/-- If `a` is a `p`-th power, then `{a, b} = p {c, b}` with `c ^ p = a`. -/
private theorem exists_nsmul_eq_ofUnit_mul_ofUnit_of_mem_fieldRange (p : ℕ) [ExpChar F p]
    {a : Fˣ} (ha : (a : F) ∈ (frobenius F p).fieldRange) (b : Fˣ) :
    ∃ y ∈ degree F 2, p • y = ofUnit a * ofUnit b := by
  obtain ⟨c, hc⟩ := ha
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by rw [← hc, map_zero])
  exact exists_nsmul_eq_of_mem_span_mul (S := {a})
    (by rintro _ rfl; exact ⟨Units.mk0 c hc0, Units.ext (by simpa [frobenius_def] using hc)⟩)
    (Submodule.mul_mem_mul (Submodule.subset_span ⟨a, rfl, rfl⟩) (ofUnit_mem_degree_one b))

/-- The projection formula in the form used by the norm argument: if the image of `a ∈ Fˣ` in
`F⟮α⟯` is `u ^ p`, then `p N_{α/F}{u, v} = {a, N(v)}`. -/
private theorem nsmul_coe_simpleTransfer_ofUnit_mul_ofUnit {K : Type*} [Field K] [Algebra F K]
    {α : K} (h : IsIntegral F α) {p : ℕ} {a : Fˣ} {u : F⟮α⟯ˣ}
    (hu : Units.map (algebraMap F F⟮α⟯ : F →* F⟮α⟯) a = u ^ p) (v : F⟮α⟯ˣ) :
    p • (simpleTransfer h 2 ⟨ofUnit u * ofUnit v,
      SetLike.GradedMul.mul_mem (ofUnit_mem_degree_one _) (ofUnit_mem_degree_one _)⟩ : MilnorK F) =
      ofUnit a * ofUnit (Units.map (Algebra.norm F : F⟮α⟯ →* F) v) := by
  -- `N(res{a} · {v}) = {a} · N{v}`, and `res{a} = p {u}`.
  have hproj := coe_simpleTransfer_map_algebraMap_mul h (degreeOneEquiv (.ofMul a))
    (degreeOneEquiv (.ofMul v)) (p • ⟨ofUnit u * ofUnit v,
      SetLike.GradedMul.mul_mem (ofUnit_mem_degree_one _) (ofUnit_mem_degree_one _)⟩) (by
      simp only [Submodule.coe_smul_of_tower, coe_degreeOneEquiv, toMul_ofMul, map_ofUnit, hu,
        ofUnit_pow, smul_mul_assoc])
  simp only [simpleTransfer_degreeOneEquiv, coe_degreeOneEquiv, toMul_ofMul, map_nsmul,
    Submodule.coe_smul_of_tower] at hproj
  exact hproj

/-- **The Bass–Tate norm argument.** Let `F` have exponential characteristic `p`, and let
`a, b ∈ Fˣ` with `b` in the subfield `F ^ p(a)` generated by `a` over the `p`-th powers. Then the
symbol `{a, b}` is `p` times an element of `K_2ᴹ(F)`. -/
theorem exists_nsmul_eq_ofUnit_mul_ofUnit_of_mem_adjoin (p : ℕ) [ExpChar F p] {a b : Fˣ}
    (hb : (b : F) ∈ IntermediateField.adjoin (frobenius F p).fieldRange {(a : F)}) :
    ∃ y ∈ degree F 2, p • y = ofUnit a * ofUnit b := by
  by_cases ha : (a : F) ∈ (frobenius F p).fieldRange
  · exact exists_nsmul_eq_ofUnit_mul_ofUnit_of_mem_fieldRange p ha b
  have hp := prime_of_notMem_fieldRange_frobenius p ha
  have : Fact p.Prime := ⟨hp⟩
  -- Adjoin a `p`-th root `α` of `a`; then `F⟮α⟯ / F` has degree `p`.
  let K := AlgebraicClosure F
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap F K).injective p
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K a) hp.pos
  have hαF : α ∉ Set.range (algebraMap F K) := by
    rintro ⟨c, rfl⟩
    exact ha ⟨c, (algebraMap F K).injective (by rw [frobenius_def, map_pow, hα])⟩
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hdeg : Module.finrank F F⟮α⟯ = p := by
    rw [IntermediateField.adjoin.finrank hint, minpoly_eq_X_pow_sub_C_of_notMem_range hαF hα,
      natDegree_X_pow_sub_C]
  -- `b` has a `p`-th root `β ∈ F⟮α⟯`.
  obtain ⟨β, hβ, hβb⟩ := exists_pow_eq_algebraMap_of_mem_adjoin_fieldRange_frobenius p hα hb
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact a.ne_zero ((algebraMap F K).injective (by rw [← hα, zero_pow hp.ne_zero, map_zero]))
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact b.ne_zero ((algebraMap F K).injective (by rw [← hβb, zero_pow hp.ne_zero, map_zero]))
  let α' : F⟮α⟯ˣ := Units.mk0 ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩
    (ne_of_apply_ne Subtype.val (by simpa using hα0))
  let β' : F⟮α⟯ˣ := Units.mk0 ⟨β, hβ⟩ (ne_of_apply_ne Subtype.val (by simpa using hβ0))
  -- In `F⟮α⟯`, `a = α ^ p`, and the norm of `β` is `b`, since `N(β) ^ p = N(b) = b ^ p`.
  have hres : Units.map (algebraMap F F⟮α⟯ : F →* F⟮α⟯) a = α' ^ p :=
    Units.ext (Subtype.ext (by simp [α', hα]))
  have hnorm : Units.map (Algebra.norm F : F⟮α⟯ →* F) β' = b := by
    refine Units.ext (frobenius_inj F p ?_)
    have hβp : (β' : F⟮α⟯) ^ p = algebraMap F F⟮α⟯ b := Subtype.ext (by simpa [β'] using hβb)
    simp only [Units.coe_map, frobenius_def]
    rw [← map_pow, hβp, Algebra.norm_algebraMap, hdeg]
  exact ⟨_, Submodule.coe_mem _, by
    rw [nsmul_coe_simpleTransfer_ofUnit_mul_ofUnit hint hres β', hnorm]⟩

/-- If `[F : F ^ p] ≤ p`, then every symbol `{a, b}` of `K_2ᴹ(F)` is `p` times an element of
`K_2ᴹ(F)`. -/
private theorem exists_nsmul_eq_ofUnit_mul_ofUnit_of_rank_le (p : ℕ) [ExpChar F p]
    (hrank : Module.rank (frobenius F p).fieldRange F ≤ p) (a b : Fˣ) :
    ∃ y ∈ degree F 2, p • y = ofUnit a * ofUnit b := by
  by_cases ha : (a : F) ∈ (frobenius F p).fieldRange
  · exact exists_nsmul_eq_ofUnit_mul_ofUnit_of_mem_fieldRange p ha b
  have : Fact p.Prime := ⟨prime_of_notMem_fieldRange_frobenius p ha⟩
  -- `a` generates `F` over `F ^ p`, so `b ∈ F ^ p(a)`.
  have htop : IntermediateField.adjoin (frobenius F p).fieldRange {(a : F)} = ⊤ :=
    adjoin_simple_eq_top_of_rank_le (by simpa [Algebra.algebraMap_ofSubsemiring_apply] using ha)
      ⟨⟨_, a, rfl⟩, by simp [Algebra.algebraMap_ofSubsemiring_apply, frobenius_def]⟩ hrank
  exact exists_nsmul_eq_ofUnit_mul_ofUnit_of_mem_adjoin p (htop ▸ IntermediateField.mem_top)

/-- **`p`-divisibility of Milnor K-theory** (Bass–Tate): if `F` has exponential characteristic `p`
and `[F : F ^ p] ≤ p`, then multiplication by `p` is onto `K_nᴹ(F)` for every `n ≥ 2`. -/
theorem surjective_nsmul_degree_of_rank_le (p : ℕ) [ExpChar F p]
    (hrank : Module.rank (frobenius F p).fieldRange F ≤ p) {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective fun x : degree F n ↦ p • x := by
  rintro ⟨x, hx⟩
  suffices ∃ y ∈ degree F n, p • y = x by
    obtain ⟨y, hy, hyx⟩ := this
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  rw [degree_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨a, b, l, rfl⟩ : ∃ a b l', l = a :: b :: l' := by
      match l, hl with
      | a :: b :: l', _ => exact ⟨a, b, l', rfl⟩
      | [], hl | [_], hl =>
        simp only [Set.mem_ofPred_eq, List.length_nil, List.length_singleton] at hl
        omega
    obtain ⟨y, hy, hyab⟩ := exists_nsmul_eq_ofUnit_mul_ofUnit_of_rank_le p hrank a b
    have hlen : 2 + l.length = n := by
      simp only [Set.mem_ofPred_eq, List.length_cons] at hl
      omega
    refine ⟨y * symbol l, hlen ▸ SetLike.GradedMul.mul_mem hy (symbol_mem_degree l), ?_⟩
    rw [← smul_mul_assoc, hyab, symbol_cons, symbol_cons, mul_assoc]
  | zero => exact ⟨0, zero_mem _, smul_zero _⟩
  | add _ _ _ _ hx hx' =>
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hx'
    exact ⟨y + y', add_mem hy hy', smul_add _ _ _⟩
  | smul z _ _ hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨z • y, Submodule.smul_mem _ z hy, smul_comm _ _ _⟩

end MilnorK

namespace IsFunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The Milnor K-groups of a function field are `p`-divisible in degrees at least two**: for a
one-variable function field `F` over a perfect field, of exponential characteristic `p`,
multiplication by `p` is onto `K_nᴹ(F)` for every `n ≥ 2`. -/
theorem surjective_nsmul_milnorKDegree [PerfectField k] (hF : TauCeti.IsFunctionField k F)
    (p : ℕ) [ExpChar F p] {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective fun x : MilnorK.degree F n ↦ p • x := by
  have hfin := hF.finrank_fieldRange_frobenius p
  have : FiniteDimensional (frobenius F p).fieldRange F :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact expChar_pos F p)
  refine MilnorK.surjective_nsmul_degree_of_rank_le p ?_ hn
  rw [← Module.finrank_eq_rank, hfin]

end IsFunctionField

end TauCeti
