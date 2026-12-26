/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.RingTheory.MilnorK.Basic
public import TauCeti.RingTheory.MilnorK.SteinbergPairing

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.FieldTheory.MilnorK.RestrictionKernel
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.RingTheory.MilnorK.Grading
import TauCeti.RingTheory.MilnorK.RatFunc

/-!
# Milnor symbols of algebraically independent elements

Let `M / k` be a field extension and let `(xᵢ)_{i ∈ ι}` be units of `M` that are algebraically
independent over `k`. For distinct indices `a₁, …, a_r` the Milnor symbols

`{x_{a₁}, …, x_{a_r}, x_j}`, `j ∉ {a₁, …, a_r}`,

are linearly independent over `ℤ` in `K_{r+1}ᴹ(M)`, and the symbol `{x_{a₁}, …, x_{a_r}}` has
infinite order in `K_rᴹ(M)`. Consequently the Milnor K-groups `K_nᴹ(M)`, `n ≥ 1`, have at least
as many elements as an infinite algebraically independent family, and every uncountable field `M`
has `#M ≤ #K_nᴹ(M)` for `n ≥ 1`. In particular the Milnor K-groups of positive degree of a
nonarchimedean local field are uncountable, since the field is
(`TauCeti.instUncountableOfIsNonarchimedeanLocalField`). The case `n = 1` is clear, as
`K_1ᴹ(M) = Mˣ`. In higher degrees the bound uses the transcendence degree: for a countable field
it fails, as `K_3ᴹ(𝔽_p(t)) = 0` by the theorem of Bass and Tate.

The proof is the residue argument of Bass and Tate. By extending the family to a transcendence
basis one may assume that `M` is algebraic over `k(x)`. Fix an index `j` and put
`K = k(x_i : i ≠ j)`. Then `x_j` is transcendental over `K` and `K(x_j)` is the rational function
field `K(t)`, `t ↦ x_j`. The residue at infinity `∂_∞ : K_{r+1}ᴹ(K(t)) → K_rᴹ(K)`
(`TauCeti.MilnorK.ratFuncInftyResidue`) is linear over `K_*ᴹ(K)` and has `∂_∞{t} = -1`, so it
sends a combination `∑ g_i {x_{a₁}, …, x_{a_r}, x_i}` to `-g_j {x_{a₁}, …, x_{a_r}}`, because
every entry other than `t` is a constant. A relation that holds in `K_{r+1}ᴹ(M)` already holds in
`K_{r+1}ᴹ(K(t))` up to a nonzero integer multiple, the degree of a finite subextension of the
algebraic extension `M / K(t)`
(`TauCeti.MilnorK.exists_finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero`).
So `d g_j {x_{a₁}, …, x_{a_r}} = 0` in `K_rᴹ(K)` for some `d ≠ 0`, and by induction on `r`, applied
to the family `(x_i)_{i ≠ j}` in `K`, the coefficient `g_j` vanishes. The induction starts at
`K_0ᴹ(K) = ℤ`.

## Main results

* `TauCeti.MilnorK.linearIndependent_symbol_ofFn_append`: for algebraically independent units
  `x` and an injective `a : Fin r → ι`, the symbols `{x_{a₁}, …, x_{a_r}, x_j}`, `j ∉ range a`,
  are linearly independent over `ℤ`.
* `TauCeti.MilnorK.not_isOfFinAddOrder_symbol_ofFn`: the symbol `{x_{a₁}, …, x_{a_r}}` has
  infinite additive order.
* `TauCeti.MilnorK.lift_cardinalMk_le_lift_cardinalMk_degree`: if the family is infinite, then
  `#ι ≤ #K_nᴹ(M)` for every `n ≥ 1`.
* `TauCeti.MilnorK.cardinalMk_le_cardinalMk_degree`: `#M ≤ #K_nᴹ(M)` for an uncountable field
  `M` and `n ≥ 1`.
* `TauCeti.MilnorK.uncountable_degree`: the Milnor K-groups `K_nᴹ(M)`, `n ≥ 1`, of an uncountable
  field are uncountable.
* `TauCeti.SymbolGroup.instUncountable`: in particular the symbol group `K₂(M)` of an uncountable
  field `M` is uncountable.

## References

* H. Bass and J. Tate, *The Milnor ring of a global field*, in *Algebraic K-theory II*, Lecture
  Notes in Mathematics 342 (1973), 349–446, Chapter I, §5.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), §III.7: Theorem 7.3 and Example 7.3.2, the residue sequence of
  Theorem 7.4, and Corollary 7.5.3.
-/

public section

open Function Module Cardinal IntermediateField

universe u v w

namespace TauCeti.MilnorK

variable {k : Type v} [Field k]

/-! ### Descent along a rational function field -/

section RatFunc

variable {M : Type u} [Field M] {K : Type*} [Field K] [Algebra K M] {t : M}

/-- If `M` is algebraic over `K(t)`, a homogeneous class of `K_*ᴹ(K(X))` that vanishes in
`K_*ᴹ(M)` under `X ↦ t` is killed by a nonzero integer. -/
private theorem exists_nsmul_eq_zero_of_map_algebraMap_eq_zero (ht : Transcendental K t)
    [Algebra.IsAlgebraic K⟮t⟯ M] {n : ℕ} {z : MilnorK (RatFunc K)}
    (hz : z ∈ degree (RatFunc K) n)
    (h : letI := ratFuncAlgebraOfTranscendental ht; map (algebraMap (RatFunc K) M) z = 0) :
    ∃ d : ℕ, d ≠ 0 ∧ d • z = 0 := by
  let _ := ratFuncAlgebraOfTranscendental ht
  have := isScalarTower_ratFuncAlgebraOfTranscendental ht
  have : Algebra.IsAlgebraic (RatFunc K) M := isAlgebraic_adjoin_algebraMap_X_iff.1 <| by
    rwa [algebraMap_ratFuncAlgebraOfTranscendental_X]
  obtain ⟨E, hE, hd⟩ := exists_finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero
    (L := M) (x := ⟨z, hz⟩) <| Subtype.ext <| by rw [coe_degreeMap]; exact h
  exact ⟨_, finrank_pos.ne', congrArg Subtype.val hd⟩

/-- A relation in `K_*ᴹ(M)` among symbols of length `r + 1` whose entries lift along `X ↦ t` to
units `zᵢ` of `K(X)` lifts to `K_*ᴹ(K(X))` up to a nonzero integer multiple, if `M` is algebraic
over `K(t)`. -/
private theorem exists_nsmul_sum_symbol_eq_zero (ht : Transcendental K t)
    [Algebra.IsAlgebraic K⟮t⟯ M] {ι J : Type*} {x : ι → Mˣ} {z : ι → (RatFunc K)ˣ}
    (hz : letI := ratFuncAlgebraOfTranscendental ht
      ∀ i, Units.map (algebraMap (RatFunc K) M : RatFunc K →* M) (z i) = x i)
    {r : ℕ} (a : Fin r → ι) (b : J → ι) (s : Finset J) (g : J → ℤ)
    (hg : ∑ j ∈ s, g j • symbol (List.ofFn (x ∘ a) ++ [x (b j)]) = 0) :
    ∃ d : ℕ, d ≠ 0 ∧ d • ∑ j ∈ s, g j • symbol (List.ofFn (z ∘ a) ++ [z (b j)]) = 0 := by
  let _ := ratFuncAlgebraOfTranscendental ht
  refine exists_nsmul_eq_zero_of_map_algebraMap_eq_zero ht (n := r + 1)
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_of_tower_mem _ _ <| by
      simpa using symbol_mem_degree (List.ofFn (z ∘ a) ++ [z (b j)])) ?_
  simpa [map_symbol, List.map_ofFn, Function.comp_def, hz] using hg

end RatFunc

/-! ### The residue argument -/

section Residue

/-- The statement, for the length `r`, that the Milnor symbol of `r` distinct members of an
algebraically independent family of units has infinite additive order. -/
private def SymbolNonTorsion (k : Type v) [Field k] (r : ℕ) : Prop :=
  ∀ ⦃L : Type u⦄ [Field L] [Algebra k L] ⦃ι : Type u⦄ (x : ι → Lˣ),
    AlgebraicIndependent k (fun i ↦ (x i : L)) → ∀ a : Fin r → ι, Injective a →
      ∀ m : ℤ, m • symbol (List.ofFn (x ∘ a)) = 0 → m = 0

variable {M : Type u} [Field M] [Algebra k M]

/-- The residue at infinity of `∑ᵢ gᵢ P {zᵢ}` in `K_*ᴹ(K(X))`, for a class `P` of `K_*ᴹ(K)`, with
`z_{j₀} = X` and constants `zᵢ` for `i ≠ j₀`, is `-g_{j₀} P`. -/
private theorem ratFuncInftyResidue_sum_map_C_mul_ofUnit {K : Type*} [Field K] {J : Type*}
    {s : Finset J} {j₀ : J} (hj₀ : j₀ ∈ s) (g : J → ℤ) (P : MilnorK K) {z : J → (RatFunc K)ˣ}
    (hz₀ : (z j₀ : RatFunc K) = RatFunc.X)
    (hz : ∀ i ≠ j₀, ∃ c : K, (z i : RatFunc K) = RatFunc.C c) :
    ratFuncInftyResidue K (∑ i ∈ s, g i • (map RatFunc.C P * ofUnit (z i))) = -(g j₀ • P) := by
  rw [map_sum, Finset.sum_eq_single j₀ (fun i _ hi ↦ ?_) (fun h ↦ (h hj₀).elim)]
  · rw [map_zsmul, ratFuncInftyResidue_map_C_mul, ratFuncInftyResidue_ofUnit, hz₀,
      RatFunc.intDegree_X]
    simp
  · obtain ⟨c, hc⟩ := hz i hi
    rw [map_zsmul, ratFuncInftyResidue_map_C_mul, ratFuncInftyResidue_ofUnit, hc,
      RatFunc.intDegree_C]
    simp

/-- Over a transcendence basis, the residue argument deduces the linear independence of the
symbols `{x_{a₁}, …, x_{a_r}, x_j}` from the statement `SymbolNonTorsion k r` in length `r`. -/
private theorem linearIndependent_of_isTranscendenceBasis {r : ℕ}
    (ih : SymbolNonTorsion.{u} k r) {ι : Type u} {x : ι → Mˣ}
    (hx : IsTranscendenceBasis k fun i ↦ (x i : M)) {a : Fin r → ι} (ha : Injective a) :
    LinearIndependent ℤ fun j : ↥(Set.range a)ᶜ ↦ symbol (List.ofFn (x ∘ a) ++ [x j]) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j₀ hj₀
  -- The field `K = k(x_i : i ≠ j₀)`, over which `t = x_{j₀}` is transcendental.
  set K := adjoin k ((fun i ↦ (x i : M)) '' {(j₀ : ι)}ᶜ)
  have ht : Transcendental K (x j₀ : M) :=
    transcendental_adjoin_iff.2 (hx.1.transcendental_adjoin (by simp))
  have := hx.isAlgebraic_adjoin_adjoin_image_compl j₀
  -- The units `x_i`, `i ≠ j₀`, of `K`, and their images in `K(X)` together with `X`.
  let y : {i : ι // i ≠ j₀} → Kˣ := fun i ↦
    Units.mk0 ⟨x i, subset_adjoin k _ ⟨i, i.property, rfl⟩⟩ (by simp [← Subtype.coe_ne_coe])
  let z : ι → (RatFunc K)ˣ := fun i ↦
    if h : i = j₀ then Units.mk0 RatFunc.X RatFunc.X_ne_zero
    else Units.map (RatFunc.C : K →+* RatFunc K) (y ⟨i, h⟩)
  let _ := ratFuncAlgebraOfTranscendental ht
  have := isScalarTower_ratFuncAlgebraOfTranscendental ht
  have hz (i : ι) : Units.map (algebraMap (RatFunc K) M : RatFunc K →* M) (z i) = x i := by
    ext
    by_cases h : i = j₀
    · subst h
      simp [z]
    · simp [z, h, y, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
  have ha₀ (i : Fin r) : a i ≠ j₀ := fun h ↦ j₀.property ⟨i, h⟩
  let a' : Fin r → {i : ι // i ≠ j₀} := fun i ↦ ⟨a i, ha₀ i⟩
  set P := symbol (List.ofFn (y ∘ a'))
  have hpre : symbol (List.ofFn (z ∘ a)) = map (RatFunc.C : K →+* RatFunc K) P := by
    rw [map_symbol, List.map_ofFn]
    congr 2
    funext i
    simp [z, ha₀ i, a']
  -- The relation, read in `K(X)`, is killed by some `d ≠ 0`.
  obtain ⟨d, hd0, hd⟩ := exists_nsmul_sum_symbol_eq_zero ht hz a Subtype.val s g hg
  -- Its residue at infinity `-g j₀ {x_{a₁}, …, x_{a_r}}` is then killed by `d`.
  have hres : ratFuncInftyResidue K (∑ i ∈ s, g i • symbol (List.ofFn (z ∘ a) ++ [z i])) =
      -(g j₀ • P) := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [symbol_append, symbol_singleton, hpre]]
    refine ratFuncInftyResidue_sum_map_C_mul_ofUnit hj₀ g P (by simp [z]) fun i hi ↦ ?_
    have hi' : (i : ι) ≠ j₀ := fun h ↦ hi (Subtype.ext h)
    exact ⟨y ⟨i, hi'⟩, by simp [z, hi']⟩
  have key : ((d : ℤ) * g j₀) • P = 0 := by
    have h := congrArg (ratFuncInftyResidue K) hd
    rw [map_nsmul, hres, map_zero, smul_neg, neg_eq_zero] at h
    rwa [mul_smul, natCast_zsmul]
  -- By the statement in length `r` for `(x_i)_{i ≠ j₀}` in `K`, `d g j₀ = 0`.
  have hy : AlgebraicIndependent k fun i ↦ (y i : K) := by
    refine .of_comp (IsScalarTower.toAlgHom k K M) ?_
    convert hx.1.comp _ Subtype.val_injective using 1
    ext i
    simp [y]
  have h := ih y hy a' (fun i j h ↦ ha (congrArg Subtype.val h)) _ key
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hd0)

/-- The symbol of `r` distinct members of an algebraically independent family of units has
infinite additive order, by induction on `r`. -/
private theorem symbolNonTorsion (r : ℕ) : SymbolNonTorsion.{u} k r := by
  induction r with
  | zero =>
    intro L _ _ ι x _ a _ m hm
    simpa using hm
  | succ r ih =>
    intro L _ _ ι x hx a ha m hm
    obtain ⟨T, y, f, hf, rfl, hT⟩ := hx.exists_isTranscendenceBasis_units
    have hli := linearIndependent_of_isTranscendenceBasis ih hT
      (hf.comp (ha.comp (Fin.castSucc_injective r)))
    -- The last entry is the member indexed by `a (last r)` of the family of length `r`.
    have hlast : f (a (Fin.last r)) ∈ (Set.range (f ∘ a ∘ Fin.castSucc))ᶜ := by
      rintro ⟨i, hi⟩
      exact (Fin.castSucc_lt_last i).ne (ha (hf hi))
    refine linearIndependent_iff'.1 hli {⟨_, hlast⟩} (fun _ ↦ m) ?_ _
      (Finset.mem_singleton_self _)
    rw [Finset.sum_singleton, ← hm, List.ofFn_succ', List.concat_eq_append]
    rfl

end Residue

/-! ### Linear independence and cardinality -/

variable {M : Type u} [Field M] [Algebra k M]

/-- **Symbols of algebraically independent elements are linearly independent.** Let `x` be a
family of units of `M` that is algebraically independent over `k`, and let `a : Fin r → ι` be
injective. Then the Milnor symbols `{x_{a₁}, …, x_{a_r}, x_j}` of `K_{r+1}ᴹ(M)`, for the indices
`j` outside the range of `a`, are linearly independent over `ℤ`. -/
theorem linearIndependent_symbol_ofFn_append {ι : Type*} {x : ι → Mˣ}
    (hx : AlgebraicIndependent k fun i ↦ (x i : M)) {r : ℕ} {a : Fin r → ι} (ha : Injective a) :
    LinearIndependent ℤ fun j : ↥(Set.range a)ᶜ ↦ symbol (List.ofFn (x ∘ a) ++ [x j]) := by
  obtain ⟨T, y, f, hf, rfl, hT⟩ := hx.exists_isTranscendenceBasis_units
  have hli := linearIndependent_of_isTranscendenceBasis (symbolNonTorsion r) hT (hf.comp ha)
  exact hli.comp (fun j : ↥(Set.range a)ᶜ ↦ ⟨f j, fun ⟨i, hi⟩ ↦ j.property ⟨i, hf hi⟩⟩)
    fun i j h ↦ Subtype.ext (hf (congrArg Subtype.val h))

/-- The Milnor symbol `{x_{a₁}, …, x_{a_r}}` of distinct members of a family of units that is
algebraically independent over `k` has infinite additive order in `K_rᴹ(M)`. -/
theorem not_isOfFinAddOrder_symbol_ofFn {ι : Type*} {x : ι → Mˣ}
    (hx : AlgebraicIndependent k fun i ↦ (x i : M)) {r : ℕ} {a : Fin r → ι} (ha : Injective a) :
    ¬IsOfFinAddOrder (symbol (List.ofFn (x ∘ a))) := by
  obtain ⟨T, y, f, hf, rfl, hT⟩ := hx.exists_isTranscendenceBasis_units
  rw [isOfFinAddOrder_iff_zsmul_eq_zero]
  rintro ⟨m, hm0, hm⟩
  exact hm0 (symbolNonTorsion r y hT.1 (f ∘ a) (hf.comp ha) m hm)

/-- An infinite family of units of `M` that is algebraically independent over `k` has at most as
many members as each Milnor K-group `K_nᴹ(M)` of positive degree has elements. -/
theorem lift_cardinalMk_le_lift_cardinalMk_degree {ι : Type w} [Infinite ι] {x : ι → Mˣ}
    (hx : AlgebraicIndependent k fun i ↦ (x i : M)) {n : ℕ} (hn : n ≠ 0) :
    Cardinal.lift.{u} #ι ≤ Cardinal.lift.{w} #(degree M n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  let e : Fin r ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  have hli := linearIndependent_symbol_ofFn_append hx e.injective
  have hc : #↥(Set.range e)ᶜ = #ι :=
    mk_compl_of_infinite _ ((Set.finite_range e).mk_lt_aleph0.trans_le (aleph0_le_mk ι))
  rw [← hc]
  refine lift_mk_le_lift_mk_of_injective
    (f := fun j ↦ (⟨_, by simpa using symbol_mem_degree (List.ofFn (x ∘ e) ++ [x j])⟩ :
      degree M (r + 1))) fun i j h ↦ hli.injective (congrArg Subtype.val h)

/-- An uncountable field `M` has at most as many elements as each of its Milnor K-groups
`K_nᴹ(M)` of positive degree. -/
theorem cardinalMk_le_cardinalMk_degree [Uncountable M] {n : ℕ} (hn : n ≠ 0) :
    #M ≤ #(degree M n) := by
  -- A transcendence basis over the countable prime subfield has the cardinality of `M`.
  obtain ⟨T, x, hx⟩ := exists_isTranscendenceBasis' (⊥ : Subfield M) M
  have hT : #T = #M := by simpa using hx.lift_cardinalMk_eq_of_aleph0_lt aleph0_lt_mk
  have : Infinite T := infinite_iff.2 (hT ▸ aleph0_lt_mk.le)
  exact hT.ge.trans <| by
    simpa using lift_cardinalMk_le_lift_cardinalMk_degree (k := (⊥ : Subfield M))
      (x := fun i ↦ Units.mk0 (x i) (hx.1.ne_zero i)) (by simpa using hx.1) hn

/-- **Milnor K-groups of uncountable fields are uncountable.** For an uncountable field `M`,
every Milnor K-group `K_nᴹ(M)` of positive degree is uncountable. -/
theorem uncountable_degree [Uncountable M] {n : ℕ} (hn : n ≠ 0) : Uncountable (degree M n) :=
  aleph0_lt_mk_iff.1 (aleph0_lt_mk.trans_le (cardinalMk_le_cardinalMk_degree hn))

end TauCeti.MilnorK

/-- The symbol group `K₂(M)` of an uncountable field `M` is uncountable, as the degree-two
Milnor K-group (`TauCeti.MilnorK.uncountable_degree`). -/
instance TauCeti.SymbolGroup.instUncountable {M : Type u} [Field M] [Uncountable M] :
    Uncountable (TauCeti.SymbolGroup M) :=
  (TauCeti.MilnorK.degreeTwoEquiv M).toEquiv.uncountable_iff.1
    (TauCeti.MilnorK.uncountable_degree two_ne_zero)
