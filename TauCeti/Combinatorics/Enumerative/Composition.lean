/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import TauCeti.Data.Finsupp.Single

/-!
# Order of the blocks of a composition, exponent vectors and quasi-shuffles

The block index of a position in a composition is monotone, and a position lies in one of
the first `k` blocks exactly when it precedes their total size. This lets the consecutive
blocks of an arbitrary composition be used as the level sets of a monotone function,
and hence as the blocks of a standard parabolic subgroup of a symmetric group.

Placing the parts of a composition `α = (a_0, …, a_(k-1))` at the letters `φ 0 < ⋯ < φ (k-1)` of a
linearly ordered alphabet gives the exponent vector `∑ᵢ single (φ i) (aᵢ)` of a monomial, and
`α` is recovered from it as its values on its support, read in increasing order
(`Composition.blocks_eq_map_sort_support`).

A *quasi-shuffle* of two compositions `α` and `β` with weight `γ` is a pair of strictly increasing
maps `f : Fin α.length → Fin γ.length` and `g : Fin β.length → Fin γ.length` such that every part of
`γ` is the sum of the parts of `α` and of `β` sent to it (`Composition.quasiShuffles`). Each part of
`γ` then receives a part of `α`, a part of `β`, or one of each, so the images of `f` and `g` cover
`Fin γ.length`. Reading `γ` from left to right, a quasi-shuffle is a shuffle of the parts of `α`
with those of `β` in which some parts of `α` are merged with the part of `β` that follows them.
The number of quasi-shuffles of `α` and `β` with weight `γ` is the multiplicity of the summand
`M_γ` in the product rule for the monomial quasisymmetric polynomials `M_α M_β`.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.1.
* M. E. Hoffman, *Quasi-shuffle products*, J. Algebraic Combin. 11 (2000), 49–68.
-/

public section

namespace Composition

variable {n : ℕ}

/-- Positions in a composition encounter its blocks in increasing order. -/
theorem index_mono (c : Composition n) : Monotone c.index := by
  intro a b hab
  exact Nat.find_mono (fun i hi ↦ ⟨lt_of_le_of_lt (Fin.le_def.mp hab) hi.1, hi.2⟩)

/-- A position lies in one of the first `k` blocks exactly when it precedes the total size of
those blocks. -/
theorem index_lt_iff (c : Composition n) (x : Fin n) (k : ℕ) :
    (c.index x : ℕ) < k ↔ (x : ℕ) < c.sizeUpTo k := by
  constructor
  · intro h
    exact (c.lt_sizeUpTo_index_succ x).trans_le (c.monotone_sizeUpTo h)
  · intro h
    by_contra hk
    exact ((c.monotone_sizeUpTo (not_lt.mp hk)).trans (c.sizeUpTo_index_le x)).not_gt h

/-- The block-coordinate equivalence embeds the indicated position of the indicated block. -/
@[simp]
theorem blocksFinEquiv_apply (c : Composition n)
    (x : Σ i : Fin c.length, Fin (c.blocksFun i)) :
    c.blocksFinEquiv x = c.embedding x.1 x.2 := (rfl)

/-- **A composition is recovered from an exponent vector of its shape.** If
`t = ∑ᵢ single (φ i) (aᵢ)` for a composition `α = (a_0, …, a_(k-1))` and a strictly increasing map
`φ : Fin k → σ`, the parts of `α` are the values of `t` at the letters of its support, in increasing
order. -/
theorem blocks_eq_map_sort_support {σ : Type*} [LinearOrder σ] (α : Composition n)
    {φ : Fin α.length → σ} (hφ : StrictMono φ) {t : σ →₀ ℕ}
    (ht : ∑ i, Finsupp.single (φ i) (α.blocksFun i) = t) :
    α.blocks = t.support.sort.map t := by
  rw [← Finsupp.mapDomain_equivFunOnFinite_symm] at ht
  subst ht
  rw [Finsupp.mapDomain_support_of_injective hφ.injective]
  have hsupp : (Finsupp.equivFunOnFinite.symm α.blocksFun).support = Finset.univ := by
    ext i
    simp [Nat.one_le_iff_ne_zero.mp (α.one_le_blocksFun i)]
  have hcard : (Finset.univ.image φ).card = α.length := by
    rw [Finset.card_image_of_injective _ hφ.injective, Finset.card_fin]
  rw [hsupp]
  refine List.ext_getElem (by simp [hcard]) fun i h₁ h₂ => ?_
  have hi : i < α.length := α.blocks_length ▸ h₁
  -- `φ` is the increasing enumeration of its image.
  have hget : (Finset.univ.image φ).sort[i]'(by simpa [hcard] using hi) = φ ⟨i, hi⟩ :=
    ((congrFun (Finset.orderEmbOfFin_unique hcard
      (fun j => Finset.mem_image_of_mem φ (Finset.mem_univ j)) hφ) ⟨i, hi⟩).trans
        (Finset.orderEmbOfFin_apply _ _ _)).symm
  rw [List.getElem_map, hget, Finsupp.mapDomain_apply_of_injective hφ.injective,
    Finsupp.coe_equivFunOnFinite_symm]
  simp only [← α.ofFn_blocksFun, List.getElem_ofFn]

/-! ### Quasi-shuffles -/

variable {m : ℕ}

open Classical in
/-- The **quasi-shuffles** of the compositions `α` of `n` and `β` of `m` with weight `γ`, a
composition of `n + m`: the pairs of strictly increasing maps `f : Fin α.length → Fin γ.length` and
`g : Fin β.length → Fin γ.length` such that each part of `γ` is the sum of the parts of `α` and of
`β` sent to it, `γ_t = ∑_(f i = t) α_i + ∑_(g j = t) β_j`. -/
noncomputable def quasiShuffles (α : Composition n) (β : Composition m)
    (γ : Composition (n + m)) :
    Finset ((Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length)) :=
  {p | StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ t, γ.blocksFun t =
    ∑ i with p.1 i = t, α.blocksFun i + ∑ j with p.2 j = t, β.blocksFun j}

@[simp]
theorem mem_quasiShuffles {α : Composition n} {β : Composition m} {γ : Composition (n + m)}
    {p : (Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length)} :
    p ∈ α.quasiShuffles β γ ↔ StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ t, γ.blocksFun t =
      ∑ i with p.1 i = t, α.blocksFun i + ∑ j with p.2 j = t, β.blocksFun j := by
  simp [quasiShuffles]

/-- Along a quasi-shuffle `(f, g)` of `α` and `β` with weight `γ`, a sum over the parts of `γ` of
an additive function of the part splits into the sums over the parts of `α` and of `β`:
`∑_t h_t (γ_t) = ∑_i h_(f i) (α_i) + ∑_j h_(g j) (β_j)`. -/
theorem sum_blocksFun_of_mem_quasiShuffles {M : Type*} [AddCommMonoid M] {α : Composition n}
    {β : Composition m} {γ : Composition (n + m)}
    {p : (Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length)}
    (hp : p ∈ α.quasiShuffles β γ) (h : Fin γ.length → ℕ →+ M) :
    ∑ t, h t (γ.blocksFun t) =
      ∑ i, h (p.1 i) (α.blocksFun i) + ∑ j, h (p.2 j) (β.blocksFun j) := by
  -- Regroup a sum over the parts `i` of `α` (or of `β`) by the part `g i` of `γ` they are sent to.
  have fiberwise {k : ℕ} (g : Fin k → Fin γ.length) (a : Fin k → ℕ) :
      ∑ t, ∑ i with g i = t, h t (a i) = ∑ i, h (g i) (a i) := by
    rw [← Finset.sum_fiberwise Finset.univ g fun i => h (g i) (a i)]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i hi => by
      rw [(Finset.mem_filter.mp hi).2]
  simp only [(mem_quasiShuffles.mp hp).2.2, map_add, map_sum, Finset.sum_add_distrib, fiberwise]

/-- **Every pair of strictly increasing maps with jointly surjective images is a quasi-shuffle.**
For strictly increasing maps `f : Fin α.length → Fin k` and `g : Fin β.length → Fin k` whose images
cover `Fin k`, the parts `∑_(f i = t) α_i + ∑_(g j = t) β_j` are positive and form a composition
`γ` of `n + m` with `k` parts, and `(f, g)` is a quasi-shuffle of `α` and `β` with weight `γ`. -/
theorem exists_mem_quasiShuffles {α : Composition n} {β : Composition m} {k : ℕ}
    {f : Fin α.length → Fin k} {g : Fin β.length → Fin k} (hf : StrictMono f) (hg : StrictMono g)
    (hfg : ∀ t, t ∈ Set.range f ∨ t ∈ Set.range g) :
    ∃ (γ : Composition (n + m)) (h : γ.length = k),
      (Fin.cast h.symm ∘ f, Fin.cast h.symm ∘ g) ∈ α.quasiShuffles β γ := by
  set w : Fin k → ℕ := fun t => ∑ i with f i = t, α.blocksFun i + ∑ j with g j = t, β.blocksFun j
    with hw
  -- A part of `α` or of `β` sent to `t` is at most the sum of all the parts sent to `t`.
  have le_sum {l : ℕ} (e : Fin l → Fin k) (a : Fin l → ℕ) (i : Fin l) :
      a i ≤ ∑ i' with e i' = e i, a i' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  have hpos (t : Fin k) : 0 < w t := by
    rcases hfg t with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact zero_lt_one.trans_le <| (α.one_le_blocksFun i).trans <|
        (le_sum f _ i).trans le_self_add
    · exact zero_lt_one.trans_le <| (β.one_le_blocksFun j).trans <|
        (le_sum g _ j).trans le_add_self
  have hsum : ∑ t, w t = n + m := by
    simp only [hw, Finset.sum_add_distrib, Finset.sum_fiberwise, α.sum_blocksFun, β.sum_blocksFun]
  let γ : Composition (n + m) :=
    ⟨List.ofFn w, fun hi => by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hi
      exact hpos t, by rw [List.sum_ofFn, hsum]⟩
  have hγ : γ.length = k := by rw [← blocks_length, List.length_ofFn]
  -- `γ.blocksFun` is `γ.blocks.get`, and the blocks of `γ` are `List.ofFn w`.
  have hγw (t : Fin γ.length) : γ.blocksFun t = w (Fin.cast hγ t) := List.get_ofFn w t
  refine ⟨γ, hγ, mem_quasiShuffles.mpr ⟨(Fin.cast_strictMono hγ.symm).comp hf,
    (Fin.cast_strictMono hγ.symm).comp hg, fun t => ?_⟩⟩
  simp only [hγw, hw, Function.comp_apply, Fin.ext_iff, Fin.val_cast]

/-- **Every pair of strictly increasing maps factors through a quasi-shuffle.** For strictly
increasing maps `φ : Fin α.length → σ` and `ψ : Fin β.length → σ` into a linear order, there are a
composition `γ` of `n + m`, a strictly increasing map `χ : Fin γ.length → σ` and a quasi-shuffle
`(f, g)` of `α` and `β` with weight `γ` such that `φ = χ ∘ f` and `ψ = χ ∘ g`: the map `χ` is the
increasing enumeration of the union of the images of `φ` and `ψ`. -/
theorem exists_mem_quasiShuffles_comp_eq {σ : Type*} [LinearOrder σ] {α : Composition n}
    {β : Composition m} {φ : Fin α.length → σ} {ψ : Fin β.length → σ} (hφ : StrictMono φ)
    (hψ : StrictMono ψ) :
    ∃ (γ : Composition (n + m)) (χ : Fin γ.length → σ)
      (p : (Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length)),
      StrictMono χ ∧ p ∈ α.quasiShuffles β γ ∧ χ ∘ p.1 = φ ∧ χ ∘ p.2 = ψ := by
  set S := Finset.univ.image φ ∪ Finset.univ.image ψ
  set e := S.orderIsoOfFin rfl
  have hφS (i : Fin α.length) : φ i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem φ (Finset.mem_univ i))
  have hψS (j : Fin β.length) : ψ j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem ψ (Finset.mem_univ j))
  set f : Fin α.length → Fin S.card := fun i => e.symm ⟨φ i, hφS i⟩
  set g : Fin β.length → Fin S.card := fun j => e.symm ⟨ψ j, hψS j⟩
  have hfg (t : Fin S.card) : t ∈ Set.range f ∨ t ∈ Set.range g := by
    rcases Finset.mem_union.mp (e t).property with h | h
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨i, e.symm_apply_eq.mpr (Subtype.ext hi)⟩
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨j, e.symm_apply_eq.mpr (Subtype.ext hj)⟩
  obtain ⟨γ, hγ, hmem⟩ := exists_mem_quasiShuffles
    (e.symm.strictMono.comp fun _ _ h => Subtype.mk_lt_mk.mpr (hφ h))
    (e.symm.strictMono.comp fun _ _ h => Subtype.mk_lt_mk.mpr (hψ h)) hfg
  refine ⟨γ, fun t => e (Fin.cast hγ t), _, (Subtype.strictMono_coe _).comp
    (e.strictMono.comp (Fin.cast_strictMono hγ)), hmem, ?_, ?_⟩ <;>
  ext <;> simp

end Composition
