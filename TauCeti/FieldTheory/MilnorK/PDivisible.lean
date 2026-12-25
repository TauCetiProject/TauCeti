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
import TauCeti.RingTheory.MilnorK.Grading
import TauCeti.RingTheory.MilnorK.Transfer.Norm

/-!
# Unique `p`-divisibility of Milnor K-theory of fields of imperfection degree at most one

Let `F` be a field of characteristic `p > 0` and write `F ^ p` for its subfield of `p`-th powers. If
`F` has degree at most `p` over `F ^ p`, then the Milnor K-groups `K_nᴹ(F)` have no `p`-torsion, and
for `n ≥ 2` they are `p`-divisible, hence uniquely `p`-divisible. This applies to every one-variable
function field over a perfect field, in particular to every global function field, where
`[F : F ^ p] = p`. Degree one is excluded: `K_1ᴹ(F) = Fˣ` is `p`-divisible only when `F` is perfect.

The divisibility is Bass and Tate's norm argument. Let `a, b ∈ Fˣ`. If `a = c ^ p` is a `p`-th
power, then `{a, b} = p {c, b}`. Otherwise let `α` be a `p`-th root of `a`, so that `F⟮α⟯ / F` is
purely inseparable of degree `p`. If `b` lies in the subfield `F ^ p(a)`, which is all of `F` when
`[F : F ^ p] ≤ p`, then `b` has a `p`-th root `β ∈ F⟮α⟯`, and the norm of `β` is `b`. The projection
formula for the simple transfer `N_{α/F}` and its identification with the norm in degree one give

`{a, b} = {a} · N_{α/F}{β} = N_{α/F}({α ^ p} · {β}) = p N_{α/F}{α, β}`.

Every symbol of length at least two starts with a symbol `{a, b}`, so `K_nᴹ(F)` is `p`-divisible.

The absence of `p`-torsion holds for every field of characteristic `p`, by a theorem of Izhboldin.
When `[F : F ^ p] ≤ p` it follows from the divisibility and from the action of Frobenius, which is
multiplication by `p ^ n` on `K_nᴹ(F)`. If `F` is perfect, Frobenius is an automorphism, so
multiplication by `p ^ n` is bijective. Otherwise `F = F ^ p(a)` has degree `p` over `F ^ p`. Let
`ψ : K_nᴹ(F) ≃ K_nᴹ(F ^ p)` be induced by `x ↦ x ^ p`, and `N : K_nᴹ(F) → K_nᴹ(F ^ p)` the transfer.
The composite of `ψ` with the restriction to `F` is Frobenius, so applying `N` gives
`p ψ(y) = p ^ n N(y)`. If `p x = 0` and `n ≥ 2`, write `x = p y`; then
`ψ(x) = p ψ(y) = p ^ (n - 2) N(p ^ 2 y) = 0`, so `x = 0`.

## Main results

* `TauCeti.MilnorK.exists_nsmul_eq_ofUnit_mul_ofUnit_of_mem_adjoin`: `{a, b} ∈ p K_2ᴹ(F)` when
  `b ∈ F ^ p(a)`, for any field of exponential characteristic `p`.
* `TauCeti.MilnorK.surjective_nsmul_degree_of_rank_le`: multiplication by `p` is onto `K_nᴹ(F)`
  for `n ≥ 2` when `[F : F ^ p] ≤ p`.
* `TauCeti.MilnorK.injective_nsmul_degree_of_rank_le`: multiplication by `p` is injective on
  `K_nᴹ(F)` for every `n` when `[F : F ^ p] ≤ p`.
* `TauCeti.MilnorK.bijective_nsmul_degree_of_rank_le`: `K_nᴹ(F)` is uniquely `p`-divisible for
  `n ≥ 2` when `[F : F ^ p] ≤ p`.
* `TauCeti.IsFunctionField.bijective_nsmul_milnorKDegree`: the same for every one-variable
  function field over a perfect field.

## References

* H. Bass and J. Tate, *The Milnor ring of a global field*, in *Algebraic K-theory II*, Lecture
  Notes in Mathematics 342 (1973), 349–446, Chapter I, Proposition 5.13 and its proof.
* O. T. Izhboldin, *On p-torsion in K_*^M for fields of characteristic p*, in *Algebraic K-theory*,
  Advances in Soviet Mathematics 4 (1991), 129–144, for the absence of `p`-torsion over an arbitrary
  field of characteristic `p`; the argument here is different and needs `[F : F ^ p] ≤ p`.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), §III.7.5: Definition 7.5 and the projection formula 7.5.2.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti

namespace MilnorK

variable {F : Type*} [Field F]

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
  -- It suffices to write every symbol of length `n` as `p` times an element of `K_nᴹ(F)`.
  obtain ⟨y, hy, hyx⟩ := surjOn_degree_of_symbol_mem_image
    (DistribSMul.toAddMonoidHom (MilnorK F) p) (A := degree F n) (fun l hl ↦ by
      obtain ⟨a, b, l, rfl⟩ : ∃ a b l', l = a :: b :: l' := by
        match l, hl with
        | a :: b :: l', _ => exact ⟨a, b, l', rfl⟩
        | [], hl | [_], hl =>
          simp only [List.length_nil, List.length_singleton] at hl
          omega
      obtain ⟨y, hy, hyab⟩ := exists_nsmul_eq_ofUnit_mul_ofUnit_of_rank_le p hrank a b
      have hlen : 2 + l.length = n := by
        simp only [List.length_cons] at hl
        omega
      refine ⟨y * symbol l, hlen ▸ SetLike.GradedMul.mul_mem hy (symbol_mem_degree l), ?_⟩
      rw [DistribSMul.toAddMonoidHom_apply, ← smul_mul_assoc, hyab, symbol_cons, symbol_cons,
        mul_assoc]) hx
  exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

/-- Let `F = F ^ p(a)` with `a` not a `p`-th power, and let `ψ : K_nᴹ(F) → K_nᴹ(F ^ p)` be induced
by the isomorphism `x ↦ x ^ p`. The norm `f` from `F` to `F ^ p` satisfies `p ψ(x) = p ^ n f(x)`. -/
private theorem exists_nsmul_degreeMap_eq (p : ℕ) [ExpChar F p] {a : F}
    (ha : a ∉ (frobenius F p).fieldRange)
    (htop : (frobenius F p).fieldRange⟮a⟯ = ⊤) (n : ℕ) :
    ∃ f : degree F n →ₗ[ℤ] degree (frobenius F p).fieldRange n, ∀ x,
      p • degreeMap (frobenius F p).rangeRestrictField n x = p ^ n • f x := by
  have : Fact p.Prime := ⟨prime_of_notMem_fieldRange_frobenius p ha⟩
  let E := (frobenius F p).fieldRange
  have := isAlgebraic_fieldRange_frobenius p F
  have hint : IsIntegral E a := Algebra.IsIntegral.isIntegral a
  have hdeg : Module.finrank E E⟮a⟯ = p := by
    rw [IntermediateField.adjoin.finrank hint, minpoly_eq_X_pow_sub_C_of_notMem_range
      (p := p) (a := ⟨a ^ p, a, frobenius_def ..⟩)
      (by simpa [E, Algebra.algebraMap_ofSubsemiring_apply] using ha)
      (by simp [Algebra.algebraMap_ofSubsemiring_apply]),
      natDegree_X_pow_sub_C]
  -- `e : F ≃ F ^ p(a)` is the identity on underlying elements.
  let e : F →+* E⟮a⟯ :=
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq htop.symm) : F ≃ₐ[E] E⟮a⟯)
  -- Both composites send `x` to the element of `F ^ p(a)` with underlying element `x ^ p`.
  have he : (algebraMap E E⟮a⟯).comp (frobenius F p).rangeRestrictField =
      e.comp (frobenius F p) := RingHom.ext fun x ↦ Subtype.ext rfl
  refine ⟨simpleTransfer hint n ∘ₗ degreeMap e n, fun x ↦ ?_⟩
  have h := simpleTransfer_degreeMap_algebraMap hint
    (degreeMap (frobenius F p).rangeRestrictField n x)
  rw [hdeg, degreeMap_degreeMap, he, ← degreeMap_degreeMap, degreeMap_frobenius, map_nsmul,
    map_nsmul] at h
  exact h.symm

/-- **Absence of `p`-torsion in Milnor K-theory**: if `F` has exponential characteristic `p` and
`[F : F ^ p] ≤ p`, then multiplication by `p` is injective on `K_nᴹ(F)` for every `n`. -/
theorem injective_nsmul_degree_of_rank_le (p : ℕ) [ExpChar F p]
    (hrank : Module.rank (frobenius F p).fieldRange F ≤ p) (n : ℕ) :
    Function.Injective fun x : degree F n ↦ p • x := by
  refine (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := degree F n) p)).2 fun x hx ↦ ?_
  rw [nsmulAddMonoidHom_apply] at hx
  match n with
  | 0 =>
    obtain ⟨m, rfl⟩ := degreeZeroEquiv.surjective x
    rw [← map_nsmul, LinearEquiv.map_eq_zero_iff] at hx
    rw [LinearEquiv.map_eq_zero_iff]
    exact (smul_eq_zero.1 hx).resolve_left (expChar_ne_zero F p)
  | 1 =>
    obtain ⟨u, rfl⟩ := degreeOneEquiv.surjective x
    rw [← map_nsmul, LinearEquiv.map_eq_zero_iff] at hx
    have hu : (u.toMul : F) ^ p = 1 := by
      simpa using congrArg (fun v : Additive Fˣ ↦ (v.toMul : F)) hx
    have hu1 : u.toMul = 1 := Units.ext (frobenius_inj F p (by simpa [frobenius_def] using hu))
    rw [toMul_eq_one.1 hu1, map_zero]
  | n + 2 =>
    by_cases h : ∃ a : F, a ∉ (frobenius F p).fieldRange
    · obtain ⟨a, ha⟩ := h
      have : Fact p.Prime := ⟨prime_of_notMem_fieldRange_frobenius p ha⟩
      obtain ⟨f, hf⟩ := exists_nsmul_degreeMap_eq p ha (adjoin_simple_eq_top_of_rank_le
        (by simpa [Algebra.algebraMap_ofSubsemiring_apply] using ha)
        ⟨⟨_, a, rfl⟩, by simp [Algebra.algebraMap_ofSubsemiring_apply, frobenius_def]⟩ hrank)
        (n + 2)
      obtain ⟨y, rfl⟩ := surjective_nsmul_degree_of_rank_le p hrank (Nat.le_add_left 2 n) x
      refine degreeMap_injective_of_comp_eq_id (f := (frobenius F p).rangeRestrictField)
        (g := ((frobenius F p).rangeRestrictFieldEquiv.symm : _ →+* F))
        (RingHom.ext (frobenius F p).rangeRestrictFieldEquiv.symm_apply_apply) (n + 2) ?_
      -- `p ψ(y) = p ^ (n + 2) f(y) = p ^ n f(p ^ 2 y) = 0`, where `ψ` is induced by `F ≃ F ^ p`.
      rw [map_zero, map_nsmul, hf, pow_add, mul_smul, pow_two, mul_smul, ← map_nsmul f,
        ← map_nsmul f, hx, map_zero, smul_zero]
    · push Not at h
      have : PerfectRing F p := .ofSurjective F p h
      refine degreeMap_injective_of_comp_eq_id (frobeniusEquiv_symm_comp_frobenius F p) (n + 2) ?_
      rw [degreeMap_frobenius, pow_succ, mul_smul, hx, smul_zero, map_zero]

/-- **Unique `p`-divisibility of Milnor K-theory**: if `F` has exponential characteristic `p` and
`[F : F ^ p] ≤ p`, then multiplication by `p` is bijective on `K_nᴹ(F)` for every `n ≥ 2`. -/
theorem bijective_nsmul_degree_of_rank_le (p : ℕ) [ExpChar F p]
    (hrank : Module.rank (frobenius F p).fieldRange F ≤ p) {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective fun x : degree F n ↦ p • x :=
  ⟨injective_nsmul_degree_of_rank_le p hrank n, surjective_nsmul_degree_of_rank_le p hrank hn⟩

end MilnorK

namespace IsFunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The Milnor K-groups of a function field are uniquely `p`-divisible in degrees at least two**:
for a one-variable function field `F` over a perfect field, of exponential characteristic `p`,
multiplication by `p` is bijective on `K_nᴹ(F)` for every `n ≥ 2`. -/
theorem bijective_nsmul_milnorKDegree [PerfectField k] (hF : TauCeti.IsFunctionField k F)
    (p : ℕ) [ExpChar F p] {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective fun x : MilnorK.degree F n ↦ p • x :=
  MilnorK.bijective_nsmul_degree_of_rank_le p ((Cardinal.toNat_eq_iff (expChar_ne_zero F p)).1
    (hF.finrank_fieldRange_frobenius p)).le hn

end IsFunctionField

end TauCeti
