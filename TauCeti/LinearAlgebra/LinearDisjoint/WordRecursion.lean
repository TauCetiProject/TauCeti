/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearDisjoint
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The induction on words behind the PBW bases

Let `U` be an algebra over a commutative semiring `K`, with automorphisms `Tᵢ` and elements `d i n`,
for `i` and `n` in two index sets. For a word `ω = i₁ ⋯ iₗ` and indices `a₁, …, aₗ` for the factors,
consider the ordered monomial
`d i₁ a₁ · T_{i₁}(d i₂ a₂) ⋯ T_{i₁} ⋯ T_{iₗ₋₁}(d iₗ aₗ)`. The monomials are given by a family `M`
with the corresponding recursion on the word. Write `T_ω = T_{i₁} ⋯ T_{iₗ}`. This file gives
conditions for the monomials of `ω` to be linearly independent, and conditions for them to span the
elements `x` of a submodule `P` for which `T_ω⁻¹(x)` is in a second submodule `B`. The conditions
on the `d i n` are about one letter at a time. The only conditions on longer words are that the
monomials of the proper suffixes of `ω` are in `P`, or that `T_ω⁻¹` maps the monomials of `ω` into
`B`.

The intended application is to PBW monomials: `U` is a quantized enveloping algebra over a field,
the `Tᵢ` are Lusztig's braid operators, `d i n` is the divided power `Eᵢ^(n)` for `n` in `ℕ`,
`P` is the positive part of `U` or of its integral form, `B` is the nonpositive part of `U`, and
`ω` is a reduced word.

## Main results

* `TauCeti.linearIndependent_of_word_recursion`: the monomials are linearly independent.
* `TauCeti.mem_span_of_word_recursion`: the monomials span the `x ∈ P` with `T_ω⁻¹(x) ∈ B`.

## References

The two theorems abstract the standard argument for PBW monomials in quantized enveloping algebras.
Independence follows the proof of Theorem 3.6 in Tingley's article: apply `T_{i₁}⁻¹`, separate the
first factor from the others by the triangular decomposition, and use induction on the word. The
factorization of `P` along a word by induction from the case of one letter is the scheme of the
proof of (2.21) in Tanisaki's article, where the corresponding intersection is defined in (2.12).
The deduction of the spanning theorem from this factorization, with the linear map `ε` in the place
of the counit, is written for this file.

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Propositions 40.2.1 and 41.1.3 (the PBW monomials of a reduced word).
* P. Tingley, *Elementary construction of Lusztig's canonical basis*, arXiv:1602.04895, §3.
* T. Tanisaki, *Modules over quantized coordinate algebras and PBW-bases*, arXiv:1409.7973,
  Proposition 2.10 and its proof.
-/

public section

namespace TauCeti

open TensorProduct

variable {ι α K U : Type*} [CommSemiring K] [Semiring U] [Algebra K U] {T : ι → U ≃ₐ[K] U}
  {d : ι → α → U} {M : (ω : List ι) → (Fin ω.length → α) → U}
  (hnil : ∀ a, M [] a = 1)
  (hcons : ∀ i ω n (a : Fin ω.length → α),
    M (i :: ω) (Fin.cons n a : Fin (ω.length + 1) → α) = d i n * T i (M ω a))

include hnil hcons

/-- **Independence of ordered monomials.** Let `K` act faithfully on `U`, and let `B` and `P` be
`K`-submodules of `U`, at least one of them flat, for which the multiplication `B ⊗[K] P → U`, in
this order of the factors, is injective. Suppose that the elements `Tᵢ⁻¹(d i n)` are in `B`, that
the `d i n` are linearly independent for fixed `i`, and that the monomials of every proper suffix of
`ω` are in `P`. Then the monomials of `ω` are linearly independent. If `K` is a field, then every
submodule is flat, and `K` acts faithfully as soon as `U` is nontrivial. -/
theorem linearIndependent_of_word_recursion [FaithfulSMul K U] {B P : Submodule K U}
    (hBP : B.LinearDisjoint P) (hf : Module.Flat K B ∨ Module.Flat K P)
    (hB : ∀ i n, (T i).symm (d i n) ∈ B)
    (hd : ∀ i, LinearIndependent K (d i)) (ω : List ι)
    (hP : ∀ i τ, i :: τ <:+ ω → ∀ a, M τ a ∈ P) : LinearIndependent K (M ω) := by
  induction ω with
  | nil =>
    have : Unique (Fin ([] : List ι).length → α) := inferInstanceAs (Unique (Fin 0 → α))
    intro f g h
    rw [Finsupp.linearCombination_unique, Finsupp.linearCombination_unique, hnil,
      ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one] at h
    exact Finsupp.unique_ext (FaithfulSMul.algebraMap_injective K U h)
  | cons i ω ih =>
    have h1 : LinearIndependent K fun n => (⟨(T i).symm (d i n), hB i n⟩ : B) :=
      LinearIndependent.of_comp B.subtype
        ((hd i).map_injOn (T i).symm.toLinearMap (T i).symm.injective.injOn)
    have h2 : LinearIndependent K fun a => (⟨M ω a, hP i ω List.suffix_rfl a⟩ : P) :=
      LinearIndependent.of_comp P.subtype
        (ih fun j τ hτ => hP j τ (hτ.trans (List.suffix_cons i ω)))
    have h3 {κ : Type _} {b : α → B} {p : κ → P} (hb : LinearIndependent K b)
        (hp : LinearIndependent K p) :
        LinearIndependent K fun c : α × κ => T i ((b c.1 : U) * (p c.2 : U)) := by
      have h : LinearIndependent K fun c : α × κ => b c.1 ⊗ₜ[K] p c.2 :=
        hf.elim (fun _ => hb.tmul_of_flat_left hp) fun _ => hb.tmul_of_flat_right hp
      exact h.map_injOn ((T i).toLinearMap ∘ₗ Submodule.mulMap B P)
        ((T i).injective.comp hBP.injective).injOn
    have h4 := (h3 h1 h2).comp (Fin.consEquiv fun _ : Fin (ω.length + 1) => α).symm
      (Equiv.injective _)
    convert h4 using 1
    ext a
    conv_lhs => rw [← Fin.cons_self_tail a, hcons]
    simp [Fin.consEquiv]

variable {R : Type*} [CommSemiring R] [Algebra R K] [Algebra R U] [IsScalarTower R K U]
  {P : Submodule R U}

/-- Every element of `P` is a combination of products of a monomial of `ω` with an element of
`T_ω(P)`, if this holds for words of length one. -/
private theorem mem_span_mul_of_word_recursion
    (hstep : ∀ i, ∀ x ∈ P, x ∈ Submodule.span R {y | ∃ n, ∃ s ∈ P, y = d i n * T i s})
    (ω : List ι) : ∀ x ∈ P,
      x ∈ Submodule.span R {y | ∃ a, ∃ s ∈ P, y = M ω a * (ω.map T).prod s} := by
  induction ω with
  | nil => exact fun x hx => Submodule.subset_span ⟨finZeroElim, x, hx, by simp [hnil]⟩
  | cons i ω ih =>
    refine fun x hx => (Submodule.span_le.2 ?_ : _ ≤ _) (hstep i x hx)
    rintro _ ⟨n, s, hs, rfl⟩
    let L : U →ₗ[R] U :=
      LinearMap.mulLeft R (d i n) ∘ₗ (T i).toLinearMap.restrictScalars R
    have h := Submodule.apply_mem_span_image_of_mem_span L (ih s hs)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨a, s', hs', rfl⟩, rfl⟩
    refine ⟨(Fin.cons n a : Fin (ω.length + 1) → α), s', hs', ?_⟩
    rw [hcons]
    simp [L, mul_assoc]

/-- **Spanning by ordered monomials.** Let `K` be an algebra over a commutative semiring `R`. Let
`P` be an `R`-submodule of `U`, contained in a `K`-submodule `P'` with `1 ∈ P'`, and let `B` be a
`K`-submodule of `U` for which the multiplication `B ⊗[K] P' → U`, in this order of the factors, is
injective. Suppose that every element of `P` is a combination over `R` of products `d i n * Tᵢ(s)`
with `s ∈ P`, for each `i`, that a `K`-linear map `ε : P' → K` with `ε(1) = 1` maps `P` into the
image of `R`, and that `T_ω⁻¹` maps the monomials of `ω` into `B`. Then every `x ∈ P` with
`T_ω⁻¹(x) ∈ B` is a combination of these monomials over `R`. -/
theorem mem_span_of_word_recursion {B P' : Submodule K U}
    (hBP : B.LinearDisjoint P') (hPP' : ∀ x ∈ P, x ∈ P') (hP1 : 1 ∈ P')
    (hstep : ∀ i, ∀ x ∈ P, x ∈ Submodule.span R {y | ∃ n, ∃ s ∈ P, y = d i n * T i s})
    {ε : P' →ₗ[K] K} (hε1 : ε ⟨1, hP1⟩ = 1)
    (hε : ∀ x, ∀ hx : x ∈ P, ε ⟨x, hPP' x hx⟩ ∈ (algebraMap R K).rangeS) {ω : List ι}
    (hB : ∀ a, (ω.map T).prod.symm (M ω a) ∈ B) {x : U} (hx : x ∈ P)
    (hxB : (ω.map T).prod.symm x ∈ B) : x ∈ Submodule.span R (Set.range (M ω)) := by
  set V := (ω.map T).prod
  let E : B ⊗[K] P' →ₗ[K] U :=
    (TensorProduct.rid K U).toLinearMap ∘ₗ TensorProduct.map B.subtype ε
  have hE : ∀ b p, E (b ⊗ₜ p) = ε p • (b : U) := fun b p => by
    simp only [E, LinearMap.comp_apply, map_tmul, LinearEquiv.coe_toLinearMap, rid_tmul,
      Submodule.subtype_apply]
  -- Each `x ∈ P` has a preimage `τ` of `V⁻¹(x)` in `B ⊗ P'`, on which `id ⊗ ε` takes the value
  -- `V⁻¹(t)`, for a combination `t` of monomials.
  have key : ∀ y ∈ Submodule.span R {y | ∃ a, ∃ s ∈ P, y = M ω a * V s},
      ∃ t ∈ Submodule.span R (Set.range (M ω)), ∃ τ : B ⊗[K] P',
        Submodule.mulMap _ _ τ = V.symm y ∧ E τ = V.symm t := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, s, hs, rfl⟩ := hy
      obtain ⟨c, hc⟩ := hε s hs
      refine ⟨c • M ω a, Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩),
        ⟨_, hB a⟩ ⊗ₜ ⟨s, hPP' s hs⟩, by simp, ?_⟩
      rw [hE, ← hc, ← algebraMap_smul K c (M ω a), map_smul]
    | zero => exact ⟨0, zero_mem _, 0, by simp, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨t, ht, τ, h1, h2⟩ := hy
      obtain ⟨t', ht', τ', h1', h2'⟩ := hz
      exact ⟨t + t', add_mem ht ht', τ + τ', by simp [h1, h1'], by simp [h2, h2']⟩
    | smul c y _ hy =>
      obtain ⟨t, ht, τ, h1, h2⟩ := hy
      refine ⟨c • t, Submodule.smul_mem _ c ht, algebraMap R K c • τ, ?_, ?_⟩
      · rw [map_smul, h1, ← map_smul, algebraMap_smul]
      · rw [map_smul, h2, ← map_smul, algebraMap_smul]
  obtain ⟨t, ht, τ, h1, h2⟩ := key x (mem_span_mul_of_word_recursion hnil hcons hstep ω x hx)
  have hτ : τ = ⟨V.symm x, hxB⟩ ⊗ₜ ⟨1, hP1⟩ :=
    hBP.injective (h1.trans (by simp))
  rw [hτ, hE] at h2
  have : x = t := V.symm.injective (by simpa [hε1] using h2)
  exact this ▸ ht

end TauCeti
