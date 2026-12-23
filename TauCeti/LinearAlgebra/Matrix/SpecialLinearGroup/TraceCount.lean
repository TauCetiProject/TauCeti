/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.Hyperbola
import TauCeti.GroupTheory.Coset.Avoidance
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect

/-!
# Elements of `SL₂(𝔽_q)` of a given trace

Over a finite field `F` with `q` elements, the elements of `SL₂(F)` of trace `t` number
`q (q - 1) + q N`, where `N` is the number of `a ∈ F` with `a (t - a) = 1`, that is, the number of
roots in `F` of `X² - t X + 1` (`TauCeti.ncard_setOf_SL_fin_two_trace_eq`). For `t = ±2` that
polynomial is `(X ∓ 1)²`, so there are exactly `q²` elements of trace `2` and `q²` of trace `-2`,
against `|SL₂(F)| = q (q² - 1)`.

A matrix of determinant one has distinct eigenvalues exactly when its trace is not `±2`
(`Matrix.separable_charpoly_iff_of_det_eq_one_fin_two`), so the elements with a repeated
eigenvalue make up the proportion at most `2 q / (q² - 1)` of `SL₂(F)`. Consequently, if `d`
homomorphisms `ρ i : Γ →* SL₂(F)` are each surjective and `2 d < q`, a single `γ ∈ Γ` has
`ρ i γ` of trace different from `±2`, hence with distinct eigenvalues, for every `i` at once
(`TauCeti.exists_forall_trace_ne_two_and_ne_neg_two_of_surjective` and
`TauCeti.exists_forall_separable_charpoly_of_surjective`). The `ρ i` need not be independent: the
image of `Γ` in `SL₂(F)ᵈ` may be any subdirect product, such as a diagonal.

The typical family comes from conjugation. If `H` is a normal subgroup of index `d` of a group
`G` and `ρ : H →* GL₂(F)` has image containing `SL₂(F)`, where `F` has at least four elements,
then conjugation by the `d` representatives of `G / H` gives `d` surjections from the commutator
subgroup of `H` onto `SL₂(F)`, which is perfect. So when `2 d < q`, some `τ` in the commutator
subgroup of `H` has every `G`-conjugate with distinct eigenvalues under `ρ`
(`TauCeti.exists_mem_commutator_forall_exists_separable_charpoly`). No condition on the
determinant of `ρ` is needed, since the commutator subgroup lies in its kernel.

For the mod `p` representations of an elliptic curve and its Galois conjugates, each with image
`SL₂(𝔽_p)`, this gives a Galois element with distinct eigenvalues in every conjugate; the
Frobenius elements in its conjugacy class witness decomposed genericity, as in the proof of
Lemma 8.2 of the OpenAI preprint
*Modularity of elliptic curves over imaginary quadratic fields* (4 October 2026), which treats
the curve and its single conjugate over an imaginary quadratic field.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti

variable {F : Type*} [Field F]

/-- An element of `SL₂(F)` of trace `t` is determined by its upper-left entry `a` and its
off-diagonal entries `(b, c)`, which satisfy `b c = a (t - a) - 1`. -/
private def traceSLFinTwoEquiv (t : F) :
    {A : SL(2, F) // (A : Matrix (Fin 2) (Fin 2) F).trace = t} ≃
      Σ a : F, {p : F × F // p.1 * p.2 = a * (t - a) - 1} where
  toFun := fun ⟨A, htr⟩ ↦ ⟨A 0 0, (A 0 1, A 1 0), by
    have hdet := A.det_coe
    rw [det_fin_two] at hdet
    rw [trace_fin_two] at htr
    linear_combination -hdet + A 0 0 * htr⟩
  invFun := fun ⟨a, (b, c), h⟩ ↦ ⟨⟨!![a, b; c, t - a], by
    rw [det_fin_two_of]
    linear_combination -h⟩, by rw [trace_fin_two_of]; ring⟩
  left_inv := fun ⟨A, htr⟩ ↦ by
    rw [trace_fin_two] at htr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← htr]
  right_inv := fun ⟨_, (_, _), _⟩ ↦ rfl

/-- **Elements of `SL₂(𝔽_q)` of trace `t`.** There are `q (q - 1) + q N` of them, where `N` is the
number of `a ∈ F` with `a (t - a) = 1`. For an infinite field both sides vanish. -/
theorem ncard_setOf_SL_fin_two_trace_eq (t : F) :
    {A : SL(2, F) | (A : Matrix (Fin 2) (Fin 2) F).trace = t}.ncard =
      Nat.card F * (Nat.card F - 1) + Nat.card F * {a : F | a * (t - a) = 1}.ncard := by
  rw [← Nat.card_coe_set_eq, Set.coe_ofPred, Nat.card_congr (traceSLFinTwoEquiv t)]
  rcases finite_or_infinite F with hF | hF
  · classical
    have := Fintype.ofFinite F
    have hfib (a : F) : Nat.card {p : F × F // p.1 * p.2 = a * (t - a) - 1} =
        Nat.card F - 1 + if a * (t - a) = 1 then Nat.card F else 0 := by
      rw [← Set.coe_ofPred, Nat.card_coe_set_eq, FiniteField.ncard_setOf_fst_mul_snd_eq,
        sub_eq_zero]
    rw [Nat.card_sigma]
    simp_rw [hfib]
    simp [Finset.sum_add_distrib, Finset.sum_ite, Set.ncard_eq_toFinset_card',
      Nat.card_eq_fintype_card, mul_comm]
  -- Over an infinite field every upper-left entry `a` occurs, for instance with `b = 1`.
  have : Infinite (Σ a : F, {p : F × F // p.1 * p.2 = a * (t - a) - 1}) :=
    Infinite.of_injective (fun a ↦ ⟨a, (1, a * (t - a) - 1), one_mul _⟩)
      fun _ _ h ↦ congrArg Sigma.fst h
  simp [Nat.card_eq_zero_of_infinite]

/-- If `u ^ 2 = 1`, then `SL₂(𝔽_q)` has `q²` elements of trace `2 u`: the polynomial
`X² - 2 u X + 1 = (X - u)²` has the single root `u`. -/
private theorem ncard_setOf_SL_fin_two_trace_eq_two_mul {u : F} (hu : u ^ 2 = 1) :
    {A : SL(2, F) | (A : Matrix (Fin 2) (Fin 2) F).trace = 2 * u}.ncard = Nat.card F ^ 2 := by
  have hroot : {a : F | a * (2 * u - a) = 1} = {u} := Set.ext fun a ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ha ↦ ?_, fun ha ↦ by rw [ha]; linear_combination hu⟩
    have : (a - u) ^ 2 = 0 := by linear_combination -ha + hu
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hq (n : ℕ) : n * (n - 1) + n = n ^ 2 := by
    cases n <;> simp [sq, Nat.mul_succ]
  rw [ncard_setOf_SL_fin_two_trace_eq, hroot, Set.ncard_singleton, mul_one, hq]

/-- **`SL₂(𝔽_q)` has `q²` elements of trace `2`.** For an infinite field both sides vanish. -/
theorem ncard_setOf_SL_fin_two_trace_eq_two :
    {A : SL(2, F) | (A : Matrix (Fin 2) (Fin 2) F).trace = 2}.ncard = Nat.card F ^ 2 := by
  simpa using ncard_setOf_SL_fin_two_trace_eq_two_mul (F := F) (u := 1) (one_pow 2)

/-- **`SL₂(𝔽_q)` has `q²` elements of trace `-2`.** For an infinite field both sides vanish. -/
theorem ncard_setOf_SL_fin_two_trace_eq_neg_two :
    {A : SL(2, F) | (A : Matrix (Fin 2) (Fin 2) F).trace = -2}.ncard = Nat.card F ^ 2 := by
  simpa using ncard_setOf_SL_fin_two_trace_eq_two_mul (F := F) (u := -1) (neg_one_sq)

/-- **A common element of trace different from `±2`.** Let `ρ i : Γ →* SL₂(𝔽_q)`, for `i` in a
finite type with `d` elements, be surjective homomorphisms. If `2 d < q = Nat.card F` (so `F` is
finite), some `γ` has `ρ i γ` of trace neither `2` nor `-2` for every `i`. The `ρ i` need not be
independent. -/
theorem exists_forall_trace_ne_two_and_ne_neg_two_of_surjective {Γ ι : Type*} [Group Γ]
    [Finite ι] (ρ : ι → Γ →* SL(2, F)) (hρ : ∀ i, Function.Surjective (ρ i))
    (hF : 2 * Nat.card ι < Nat.card F) :
    ∃ γ, ∀ i, (ρ i γ : Matrix (Fin 2) (Fin 2) F).trace ≠ 2 ∧
      (ρ i γ : Matrix (Fin 2) (Fin 2) F).trace ≠ -2 := by
  have := Fintype.ofFinite ι
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  set B : Set SL(2, F) := {A | (A : Matrix (Fin 2) (Fin 2) F).trace = 2} ∪
    {A | (A : Matrix (Fin 2) (Fin 2) F).trace = -2}
  have hB : B.ncard ≤ 2 * Nat.card F ^ 2 := (Set.ncard_union_le _ _).trans <| by
    rw [ncard_setOf_SL_fin_two_trace_eq_two, ncard_setOf_SL_fin_two_trace_eq_neg_two, two_mul]
  -- The bad set is the proportion at most `2 q² / (q (q² - 1))` of `SL₂(𝔽_q)`.
  have hsum : ∑ _ : ι, (B.ncard : ℚ) / Nat.card SL(2, F) < 1 := by
    have hq : (2 : ℚ) ≤ Nat.card F := by exact_mod_cast Finite.one_lt_card (α := F)
    have hd : 2 * (Nat.card ι : ℚ) + 1 ≤ Nat.card F := by exact_mod_cast hF
    have hB' : (B.ncard : ℚ) ≤ 2 * (Nat.card F : ℚ) ^ 2 := by exact_mod_cast hB
    have hSL : (Nat.card SL(2, F) : ℚ) = Nat.card F * ((Nat.card F : ℚ) ^ 2 - 1) := by
      rw [natCard_SL_fin_two]
      push_cast [Nat.one_le_pow _ _ Nat.card_pos]
      ring
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [hSL, mul_div_assoc', div_lt_one (by nlinarith)]
    nlinarith [Nat.cast_nonneg (α := ℚ) (Nat.card ι)]
  obtain ⟨γ, hγ⟩ := exists_forall_apply_notMem_of_sum_ncard_div_lt_one ρ hρ (fun _ ↦ B) hsum
  exact ⟨γ, fun i ↦ by simpa [B, not_or] using hγ i⟩

/-- **A common element with distinct eigenvalues.** Let `ρ i : Γ →* SL₂(𝔽_q)`, for `i` in a
finite type with `d` elements, be surjective homomorphisms. If `2 d < q = Nat.card F` (so `F` is
finite), some `γ` has `ρ i γ` with separable characteristic polynomial, that is, with distinct
eigenvalues, for every `i`. -/
theorem exists_forall_separable_charpoly_of_surjective {Γ ι : Type*} [Group Γ] [Finite ι]
    (ρ : ι → Γ →* SL(2, F)) (hρ : ∀ i, Function.Surjective (ρ i))
    (hF : 2 * Nat.card ι < Nat.card F) :
    ∃ γ, ∀ i, (ρ i γ : Matrix (Fin 2) (Fin 2) F).charpoly.Separable :=
  (exists_forall_trace_ne_two_and_ne_neg_two_of_surjective ρ hρ hF).imp fun γ h i ↦
    (separable_charpoly_iff_of_det_eq_one_fin_two (ρ i γ).det_coe).2 (h i)

/-- **A commutator whose conjugates all have distinct eigenvalues.** Let `ι : H →* G` be injective
with normal image of finite index `d`, and let `ρ : H →* GL₂(F)` have image containing `SL₂(F)`,
where `F` has at least four elements and `2 d < q = Nat.card F` (so `F` is finite). Then some `τ`
in the commutator subgroup of `H` has the following property: every conjugate `γ (ι τ) γ⁻¹` by
`γ ∈ G` is `ι ψ` for some `ψ` in the commutator subgroup of `H` such that `ρ ψ` has separable
characteristic polynomial, that is, distinct eigenvalues. -/
theorem exists_mem_commutator_forall_exists_separable_charpoly {G H : Type*} [Group G] [Group H]
    {ι : H →* G} (hι : Function.Injective ι) [ι.range.Normal] [ι.range.FiniteIndex]
    {ρ : H →* GL (Fin 2) F} (hρ : SpecialLinearGroup.toGL.range ≤ ρ.range)
    (hF4 : 4 ≤ Nat.card F) (hF : 2 * ι.range.index < Nat.card F) :
    ∃ τ ∈ commutator H, ∀ γ : G, ∃ ψ ∈ commutator H,
      ι ψ = γ * ι τ * γ⁻¹ ∧ (ρ ψ : Matrix (Fin 2) (Fin 2) F).charpoly.Separable := by
  have : Group.IsPerfect SL(2, F) :=
    ⟨SpecialLinearGroup.commutator_eq_top_of_four_le_natCard hF4⟩
  have : Group.IsPerfect (SpecialLinearGroup.toGL : SL(2, F) →* GL (Fin 2) F).range :=
    Group.IsPerfect.range _
  -- `α g` is conjugation by `g ∈ G`, transported to `H` along `ι`.
  let e := MonoidHom.ofInjective hι
  let α (g : G) : H ≃* H := (e.trans (MulAut.conjNormal g)).trans e.symm
  have hα (g : G) (h : H) : ι (α g h) = g * ι h * g⁻¹ := by
    simp [α, e, MonoidHom.apply_ofInjective_symm, MonoidHom.ofInjective_apply]
  -- On the commutator subgroup, `ρ ∘ α g` has determinant one, so it is a map to `SL₂(F)`.
  have hdet (g : G) (x : commutator H) : ρ (α g x) ∈ SpecialLinearGroup.toGL.range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    exact Group.Abelianization.commutator_le_ker
      ((GeneralLinearGroup.det.comp ρ).comp (α g).toMonoidHom) x.property
  let s (g : G) : commutator H →* SL(2, F) :=
    (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).symm.toMonoidHom.comp
      (((ρ.comp (α g).toMonoidHom).comp (commutator H).subtype).codRestrict _ (hdet g))
  have hs (g : G) (x : commutator H) : SpecialLinearGroup.toGL (s g x) = ρ (α g x) :=
    MonoidHom.apply_ofInjective_symm SpecialLinearGroup.toGL_injective _
  -- `SL₂(F)` is perfect and lies in the image of `ρ ∘ α g`, so it is the image of commutators.
  have hsurj (g : G) : Function.Surjective (s g) := by
    intro A
    have hle : SpecialLinearGroup.toGL.range ≤ (⊤ : Subgroup H).map (ρ.comp (α g).toMonoidHom) := by
      rw [← MonoidHom.range_eq_map, MonoidHom.range_comp,
        MonoidHom.range_eq_top_of_surjective (α g).toMonoidHom (α g).surjective,
        ← MonoidHom.range_eq_map]
      exact hρ
    obtain ⟨x, hx, hxA⟩ := (Subgroup.commutator_eq_self
      (H := SpecialLinearGroup.toGL.range)).ge.trans
        (Subgroup.commutator_le_map_commutator hle hle) ⟨A, rfl⟩
    exact ⟨⟨x, hx⟩, SpecialLinearGroup.toGL_injective ((hs g _).trans hxA)⟩
  -- One element is regular for the conjugations by all coset representatives at once.
  obtain ⟨x, hx⟩ := exists_forall_separable_charpoly_of_surjective
    (fun c : G ⧸ ι.range ↦ s c.out) (fun c ↦ hsurj _) (by rwa [← Subgroup.index_eq_card])
  refine ⟨x, x.property, fun γ ↦ ?_⟩
  -- Write `γ = g (ι h)⁻¹` with `g` the representative of `γ`, and conjugate `x` by `h` first.
  obtain ⟨⟨_, h, rfl⟩, hh⟩ := QuotientGroup.mk_out_eq_mul ι.range γ
  set g := (QuotientGroup.mk γ : G ⧸ ι.range).out
  have hcomm (f : H →* H) {y : H} (hy : y ∈ commutator H) : f y ∈ commutator H :=
    Subgroup.commutator_mono le_top le_top (map_commutator_eq f ▸ Subgroup.mem_map_of_mem f hy)
  refine ⟨α g (h⁻¹ * x * h), hcomm (α g).toMonoidHom
    ((inferInstance : (commutator H).Normal).conj_mem' _ x.property h),
    by simp [hα, hh, mul_assoc], ?_⟩
  simpa [map_mul, map_inv, Matrix.coe_units_inv, Matrix.charpoly_units_conj', ← hs] using
    hx (QuotientGroup.mk γ)

end TauCeti
