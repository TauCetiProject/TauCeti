/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.RingTheory.MilnorK.Basic

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.FieldTheory.MilnorK.RestrictionKernel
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

/-- The ring homomorphism `K(X) → M`, `X ↦ t`, for `t` transcendental over `K`. -/
private noncomputable def ratFuncEval (ht : Transcendental K t) : RatFunc K →+* M :=
  (algebraMap K⟮t⟯ M).comp (RatFunc.algEquivOfTranscendental t ht : RatFunc K →+* K⟮t⟯)

/-- `X ↦ t` is the inclusion `K → M` on constants. -/
private theorem ratFuncEval_C (ht : Transcendental K t) (c : K) :
    ratFuncEval ht (RatFunc.C c) = algebraMap K M c := by
  simp [ratFuncEval, ← RatFunc.algebraMap_eq_C]

/-- `X ↦ t` sends `X` to `t`. -/
private theorem ratFuncEval_X (ht : Transcendental K t) : ratFuncEval ht RatFunc.X = t := by
  simp [ratFuncEval]

/-- If `M` is algebraic over `K(t)`, a homogeneous class of `K_*ᴹ(K(X))` that vanishes in
`K_*ᴹ(M)` under `X ↦ t` is killed by a nonzero integer. -/
private theorem exists_nsmul_eq_zero_of_map_ratFuncEval_eq_zero (ht : Transcendental K t)
    [Algebra.IsAlgebraic K⟮t⟯ M] {n : ℕ} {z : MilnorK (RatFunc K)}
    (hz : z ∈ degree (RatFunc K) n) (h : map (ratFuncEval ht) z = 0) :
    ∃ d : ℕ, d ≠ 0 ∧ d • z = 0 := by
  set e := RatFunc.algEquivOfTranscendental t ht
  obtain ⟨E, hE, hd⟩ := exists_finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero
    (L := M) (x := ⟨map (e : RatFunc K →+* K⟮t⟯) z, map_mem_degree _ hz⟩) <| Subtype.ext <| by
      rw [coe_degreeMap, map_map]
      exact h
  have h'' := congrArg (map (e.symm : K⟮t⟯ →+* RatFunc K)) (congrArg Subtype.val hd)
  rw [AddSubmonoidClass.coe_nsmul, ZeroMemClass.coe_zero, map_nsmul, map_map, map_zero,
    show ((e.symm : K⟮t⟯ →+* RatFunc K).comp (e : RatFunc K →+* K⟮t⟯)) = RingHom.id _ from
      RingHom.ext e.symm_apply_apply, map_id, RingHom.id_apply] at h''
  exact ⟨_, finrank_pos.ne', h''⟩

/-- A relation in `K_*ᴹ(M)` among symbols of length `r + 1` whose entries lift along `X ↦ t` to
units `zᵢ` of `K(X)` lifts to `K_*ᴹ(K(X))` up to a nonzero integer multiple, if `M` is algebraic
over `K(t)`. -/
private theorem exists_nsmul_sum_symbol_eq_zero (ht : Transcendental K t)
    [Algebra.IsAlgebraic K⟮t⟯ M] {ι J : Type*} {x : ι → Mˣ} {z : ι → (RatFunc K)ˣ}
    (hz : ∀ i, Units.map (ratFuncEval ht : RatFunc K →* M) (z i) = x i) {r : ℕ} (a : Fin r → ι)
    (b : J → ι) (s : Finset J) (g : J → ℤ)
    (hg : ∑ j ∈ s, g j • symbol (List.ofFn (x ∘ a) ++ [x (b j)]) = 0) :
    ∃ d : ℕ, d ≠ 0 ∧ d • ∑ j ∈ s, g j • symbol (List.ofFn (z ∘ a) ++ [z (b j)]) = 0 := by
  refine exists_nsmul_eq_zero_of_map_ratFuncEval_eq_zero ht (n := r + 1)
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_of_tower_mem _ _ <| by
      simpa using symbol_mem_degree (List.ofFn (z ∘ a) ++ [z (b j)])) ?_
  rw [← hg, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_symbol, List.map_append, List.map_ofFn, List.map_singleton,
    ← Function.comp_assoc, show (Units.map (ratFuncEval ht : RatFunc K →* M)) ∘ z = x from
      funext hz, hz]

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

/-- If `x` is a transcendence basis of `M / k`, then `M` is algebraic over `K(x_j)`, where
`K = k(x_i : i ≠ j)`. -/
private theorem isAlgebraic_adjoin_adjoin_image_compl {ι : Type*} {x : ι → M}
    (hx : IsTranscendenceBasis k x) (j : ι) :
    Algebra.IsAlgebraic (adjoin (adjoin k (x '' {j}ᶜ)) {x j}) M := by
  have h := hx.isAlgebraic_field
  rwa [← Set.image_univ, ← Set.compl_union_self {j}, Set.image_union, Set.image_singleton,
    ← adjoin_adjoin_left] at h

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
  have := isAlgebraic_adjoin_adjoin_image_compl hx j₀
  -- The units `x_i`, `i ≠ j₀`, of `K`, and their images in `K(X)` together with `X`.
  let y : {i : ι // i ≠ j₀} → Kˣ := fun i ↦
    Units.mk0 ⟨x i, subset_adjoin k _ ⟨i, i.property, rfl⟩⟩ (by simp [← Subtype.coe_ne_coe])
  let z : ι → (RatFunc K)ˣ := fun i ↦
    if h : i = j₀ then Units.mk0 RatFunc.X RatFunc.X_ne_zero
    else Units.map (RatFunc.C : K →+* RatFunc K) (y ⟨i, h⟩)
  have hz (i : ι) : Units.map (ratFuncEval ht : RatFunc K →* M) (z i) = x i := by
    ext
    by_cases h : i = j₀
    · subst h
      simp [z, ratFuncEval_X]
    · simp [z, h, y, ratFuncEval_C]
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
  have hy : AlgebraicIndependent k fun i ↦ (y i : K) :=
    .of_comp (IsScalarTower.toAlgHom k K M) (hx.1.comp _ Subtype.val_injective)
  have h := ih y hy a' (fun i j h ↦ ha (congrArg Subtype.val h)) _ key
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hd0)

/-- An algebraically independent family of units extends to a transcendence basis consisting of
units, indexed by a type in the universe of `M`. -/
private theorem exists_isTranscendenceBasis_units {ι : Type*} {x : ι → Mˣ}
    (hx : AlgebraicIndependent k fun i ↦ (x i : M)) :
    ∃ (T : Type u) (y : T → Mˣ) (f : ι → T), Injective f ∧ y ∘ f = x ∧
      IsTranscendenceBasis k fun i ↦ (y i : M) := by
  obtain ⟨S, hS, hT⟩ := exists_isTranscendenceBasis_superset hx.to_subtype_range
  refine ⟨S, fun s ↦ Units.mk0 s (hT.1.ne_zero s), fun i ↦ ⟨x i, hS ⟨i, rfl⟩⟩,
    fun i j h ↦ hx.injective (congrArg Subtype.val h), funext fun i ↦ Units.ext rfl, ?_⟩
  simpa using hT

/-- The symbol of `r` distinct members of an algebraically independent family of units has
infinite additive order, by induction on `r`. -/
private theorem symbolNonTorsion (r : ℕ) : SymbolNonTorsion.{u} k r := by
  induction r with
  | zero =>
    intro L _ _ ι x _ a _ m hm
    simpa using hm
  | succ r ih =>
    intro L _ _ ι x hx a ha m hm
    obtain ⟨T, y, f, hf, rfl, hT⟩ := exists_isTranscendenceBasis_units hx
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
  obtain ⟨T, y, f, hf, rfl, hT⟩ := exists_isTranscendenceBasis_units hx
  have hli := linearIndependent_of_isTranscendenceBasis (symbolNonTorsion r) hT (hf.comp ha)
  exact hli.comp (fun j : ↥(Set.range a)ᶜ ↦ ⟨f j, fun ⟨i, hi⟩ ↦ j.property ⟨i, hf hi⟩⟩)
    fun i j h ↦ Subtype.ext (hf (congrArg Subtype.val h))

/-- The Milnor symbol `{x_{a₁}, …, x_{a_r}}` of distinct members of a family of units that is
algebraically independent over `k` has infinite additive order in `K_rᴹ(M)`. -/
theorem not_isOfFinAddOrder_symbol_ofFn {ι : Type*} {x : ι → Mˣ}
    (hx : AlgebraicIndependent k fun i ↦ (x i : M)) {r : ℕ} {a : Fin r → ι} (ha : Injective a) :
    ¬IsOfFinAddOrder (symbol (List.ofFn (x ∘ a))) := by
  obtain ⟨T, y, f, hf, rfl, hT⟩ := exists_isTranscendenceBasis_units hx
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
  let F := (⊥ : Subfield M)
  obtain ⟨T, x, hx⟩ := exists_isTranscendenceBasis' F M
  have hF : #F ≤ ℵ₀ := mk_le_aleph0
  have hM : ℵ₀ < #M := aleph0_lt_mk
  have : Nonempty T := by
    by_contra h
    have := (hx.isEmpty_iff_isAlgebraic).1 (not_nonempty_iff.1 h)
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F M).not_gt (by simp [hF])
  have hT : #M ≤ #T := by
    have h := hx.lift_cardinalMk_eq_max_lift
    simp only [lift_id] at h
    rw [h] at hM ⊢
    have hT0 : ℵ₀ ≤ #T := by
      by_contra hT0
      exact hM.not_ge (max_le (max_le hF (not_le.1 hT0).le) le_rfl)
    exact max_le (max_le (hF.trans hT0) le_rfl) hT0
  have : Infinite T := infinite_iff.2 (hM.le.trans hT)
  exact hT.trans <| by
    simpa using lift_cardinalMk_le_lift_cardinalMk_degree (k := F)
      (x := fun i ↦ Units.mk0 (x i) (hx.1.ne_zero i)) (by simpa using hx.1) hn

/-- **Milnor K-groups of uncountable fields are uncountable.** For an uncountable field `M`,
every Milnor K-group `K_nᴹ(M)` of positive degree is uncountable. -/
theorem uncountable_degree [Uncountable M] {n : ℕ} (hn : n ≠ 0) : Uncountable (degree M n) :=
  aleph0_lt_mk_iff.1 (aleph0_lt_mk.trans_le (cardinalMk_le_cardinalMk_degree hn))

end TauCeti.MilnorK
