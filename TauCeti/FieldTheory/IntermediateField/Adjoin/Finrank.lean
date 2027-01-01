/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Relrank
public import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Degrees of composita of intermediate fields

The degree of the compositum of two intermediate fields is at most the product of their degrees
(`IntermediateField.finrank_sup_le`). This file iterates that bound over finitely many
intermediate fields, and deduces that adjoining finitely many elements gives an extension of
degree at most the product of the degrees of their minimal polynomials. In a finite extension
`L / K`, the degree `[L : K(x)]` is `[L : K] / deg x`.

Neither bound needs an algebraicity hypothesis: an infinite-dimensional compositum has `finrank`
equal to `0`, and so does the minimal polynomial of a transcendental element.

Along a nested sequence of intermediate fields `Eₙ`, the relative degree `[Eₙ(M) : Eₙ]` of the
compositum with a fixed finite extension `M` can only decrease, so it stabilizes: the degrees
`[Eₙ(M) : K]` are ultimately a fixed positive multiple of the degrees `[Eₙ : K]`. No normality
assumption is needed.

The file also shows that degrees of composita descend to finite subextensions: if `L / K` is
algebraic and `F` is a finite subextension of `M / K`, then `[L(F) : L]` is already attained as
`[L₀(F) : L₀]` for some finite subextension `L₀` of `L / K`. Unlike the bounds above, this
result needs the algebraicity hypothesis. It is the step used in the tower law for
`P`-extensions.

## Main results

* `IntermediateField.finrank_biSup_le_prod`, `IntermediateField.finrank_iSup_le_prod`:
  `[⨆ i, Eᵢ : K] ≤ ∏ i, [Eᵢ : K]` for finitely many intermediate fields `Eᵢ`.
* `IntermediateField.finrank_adjoin_simple`: `[K(x) : K] = deg x` for every `x`.
* `LinearIndependent.fintype_card_le_natDegree_minpoly`: for `x` integral over `K`, at most
  `deg x` elements of `K(x)` are linearly independent over `K`.
* `IntermediateField.finrank_adjoin_range_le_prod`: `[K(x₁, …, xₙ) : K] ≤ ∏ i, deg xᵢ`.
* `IntermediateField.finrank_div_natDegree_minpoly`: `[L : K] / deg x = [L : K(x)]` for `x` in a
  finite extension `L / K`.
* `IntermediateField.extendScalars_sup_right_eq_adjoin`: `D(A)` is `A ⊔ D` viewed over `D`.
* `IntermediateField.relfinrank_sup_le_finrank`: `[C(M) : C] ≤ [M : K]` for any intermediate
  field `C` and finite `M`.
* `IntermediateField.relfinrank_restrictScalars`: `[F : E]` as a relative degree over `K`.
* `IntermediateField.finrank_adjoin_insert`: the tower law
  `[K(S, b) : K] = [K(S) : K] [K(S)(b) : K(S)]`.
* `IntermediateField.relfinrank_sup_le_of_le`: if `A ≤ B` with `[B : A]` finite, then
  `[B(M) : B] ≤ [A(M) : A]`.
* `IntermediateField.exists_finrank_sup_eq_mul_finrank`: along a nested sequence `Eₙ`, eventually
  `[Eₙ(M) : K] = c * [Eₙ : K]` for a fixed `c` with `1 ≤ c ≤ [M : K]`.
* `IntermediateField.finrank_adjoin_eq_finrank_span`: if `s` spans the algebraic intermediate field
  `F` over `K`, then `[A(F) : A]` is the dimension of the `A`-span of `s`.
* `IntermediateField.exists_finiteDimensional_finrank_adjoin_eq`: for an algebraic extension
  `L / K` inside `M` and a finite subextension `F` of `M / K`, some finite subextension `L₀` of
  `L / K` has `[L₀(F) : L₀] = [L(F) : L]`.
-/

public section

open Module

namespace IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}

/-- The degree of the compositum of the intermediate fields `Eᵢ`, `i ∈ s`, is at most the product
of their degrees. -/
theorem finrank_biSup_le_prod (E : ι → IntermediateField K L) (s : Finset ι) :
    finrank K ↥(⨆ i ∈ s, E i) ≤ ∏ i ∈ s, finrank K (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show ⨆ i ∈ (∅ : Finset ι), E i = ⊥ by simp, IntermediateField.finrank_bot,
      Finset.prod_empty]
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.prod_insert ha]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- The degree of the compositum of finitely many intermediate fields `Eᵢ` is at most the product
of their degrees. -/
theorem finrank_iSup_le_prod [Fintype ι] (E : ι → IntermediateField K L) :
    finrank K ↥(⨆ i, E i) ≤ ∏ i, finrank K (E i) := by
  rw [show ⨆ i, E i = ⨆ i ∈ Finset.univ, E i by simp]
  exact finrank_biSup_le_prod E Finset.univ

/-- The degree of `K(x)` over `K` is the degree of the minimal polynomial of `x`. If `x` is
transcendental, both are `0`. For `x` integral over `K` this is Mathlib's
`IntermediateField.adjoin.finrank`. -/
theorem finrank_adjoin_simple (x : L) : finrank K K⟮x⟯ = (minpoly K x).natDegree := by
  by_cases hx : IsIntegral K x
  · exact adjoin.finrank hx
  · -- A transcendental element generates an infinite-dimensional extension.
    have : ¬FiniteDimensional K K⟮x⟯ := fun h ↦ hx <| by
      simpa using (IsIntegral.of_finite K (AdjoinSimple.gen K x)).map (val K⟮x⟯)
    rw [finrank_of_not_finite this, minpoly.eq_zero hx, Polynomial.natDegree_zero]

/-- Linearly independent elements of `K(x)`, for `x` integral over `K`, are at most as many as the
degree of the minimal polynomial of `x`. -/
theorem _root_.LinearIndependent.fintype_card_le_natDegree_minpoly [Fintype ι] {v : ι → L} {x : L}
    (hv : LinearIndependent K v) (hx : IsIntegral K x) (hmem : ∀ i, v i ∈ K⟮x⟯) :
    Fintype.card ι ≤ (minpoly K x).natDegree := by
  have := adjoin.finiteDimensional hx
  have h : LinearIndependent K fun i ↦ (⟨v i, hmem i⟩ : K⟮x⟯) := .of_comp K⟮x⟯.val.toLinearMap hv
  exact h.fintype_card_le_finrank.trans_eq (finrank_adjoin_simple x)

/-- Adjoining finitely many elements `xᵢ` gives an extension of degree at most the product of the
degrees of their minimal polynomials. If some `xᵢ` is transcendental, both sides are `0`. -/
theorem finrank_adjoin_range_le_prod [Fintype ι] (x : ι → L) :
    finrank K (adjoin K (Set.range x)) ≤ ∏ i, (minpoly K (x i)).natDegree := by
  rw [← Set.iUnion_singleton_eq_range, adjoin_iUnion]
  exact (finrank_iSup_le_prod _).trans_eq
    (Finset.prod_congr rfl fun i _ ↦ finrank_adjoin_simple (x i))

/-- For `x` in a finite extension `L / K`, `[L : K] / deg (minpoly K x) = [L : K⟮x⟯]`. -/
theorem finrank_div_natDegree_minpoly [FiniteDimensional K L] (x : L) :
    finrank K L / (minpoly K x).natDegree = finrank K⟮x⟯ L := by
  rw [← adjoin.finrank (.of_finite K x), finrank_div_finrank_cancel_left_of_nontrivial]

section Tower

/-- Extending scalars from `D` to its compositum with `A` amounts to adjoining `A` to `D`. -/
theorem extendScalars_sup_right_eq_adjoin (A D : IntermediateField K L) :
    extendScalars (le_sup_right : D ≤ A ⊔ D) = adjoin D (A : Set L) := by
  apply restrictScalars_injective K
  rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup, sup_comm, adjoin_self]

/-- Adjoining a finite extension `M` to any intermediate field `C` gives an extension of `C` of
degree at most `[M : K]`. Neither normality of `M` nor finiteness of `C` is needed. -/
theorem relfinrank_sup_le_finrank (C M : IntermediateField K L) [FiniteDimensional K M] :
    C.relfinrank (C ⊔ M) ≤ finrank K M := by
  rw [sup_comm, relfinrank_eq_finrank_of_le le_sup_right, extendScalars_sup_right_eq_adjoin]
  exact Cardinal.toNat_le_toNat (adjoin_rank_le_of_isAlgebraic_right C M)
    (Module.rank_lt_aleph0 K M)

/-- For an intermediate field `F` of `L` over `E`, the degree of `F` over `E` computed in the
lattice of intermediate fields of `L / K` is `[F : E]`. -/
@[simp]
theorem relfinrank_restrictScalars (E : IntermediateField K L) (F : IntermediateField E L) :
    relfinrank E (F.restrictScalars K) = finrank E F := by
  have h : E ≤ F.restrictScalars K := fun y hy ↦ by
    simpa using F.algebraMap_mem ⟨y, hy⟩
  rw [relfinrank_eq_finrank_of_le h,
    restrictScalars_injective K (extendScalars_restrictScalars h : _ = F.restrictScalars K)]

/-- **The tower law for adjoining one more element**: `[K(S, b) : K] = [K(S) : K] [K(S)(b) : K(S)]`
for any set `S` and element `b`. -/
theorem finrank_adjoin_insert (S : Set L) (b : L) :
    finrank K (adjoin K (insert b S)) =
      finrank K (adjoin K S) * finrank (adjoin K S) (adjoin K S)⟮b⟯ := by
  have hbig : adjoin K (insert b S) = ((adjoin K S)⟮b⟯).restrictScalars K := by
    rw [restrictScalars_adjoin_eq_sup, Set.insert_eq, adjoin_union, sup_comm]
  have hle : adjoin K S ≤ ((adjoin K S)⟮b⟯).restrictScalars K := by
    rw [restrictScalars_adjoin_eq_sup]
    exact le_sup_left
  rw [hbig, ← finrank_bot_mul_relfinrank hle, relfinrank_restrictScalars]

/-- A finite enlargement of the base cannot increase the relative degree of a compositum. -/
theorem relfinrank_sup_le_of_le {A B M : IntermediateField K L} (hAB : A ≤ B)
    (hpos : 0 < A.relfinrank B) : B.relfinrank (B ⊔ M) ≤ A.relfinrank (A ⊔ M) := by
  have hsup : B ⊔ (A ⊔ M) = B ⊔ M := by
    rw [← sup_assoc, sup_eq_left.mpr hAB]
  have hdeg := finrank_sup_le (extendScalars hAB) (extendScalars (le_sup_left : A ≤ A ⊔ M))
  rw [extendScalars_sup] at hdeg
  simp only [← relfinrank_eq_finrank_of_le, hsup] at hdeg
  rw [← relfinrank_mul_relfinrank hAB (le_sup_left : B ≤ B ⊔ M)] at hdeg
  exact Nat.le_of_mul_le_mul_left hdeg hpos

/-- Over a nested sequence of extensions, the degree of the compositum with a fixed finite
extension `M` is ultimately a fixed positive multiple of the degree of the base layer.
If a layer has infinite degree, both finranks are zero from that layer onward. -/
theorem exists_finrank_sup_eq_mul_finrank (M : IntermediateField K L) [FiniteDimensional K M]
    (E : ℕ → IntermediateField K L) (hE : Monotone E) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ Module.finrank K M ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Module.finrank K ↥(E n ⊔ M) = c * Module.finrank K (E n) := by
  classical
  by_cases hInf : ∃ n, ¬ FiniteDimensional K (E n)
  · obtain ⟨n₀, hn₀⟩ := hInf
    refine ⟨1, le_rfl, Module.finrank_pos, n₀, fun n hn ↦ ?_⟩
    have finrank_eq_zero (F : IntermediateField K L) (hF : E n₀ ≤ F) :
        Module.finrank K F = 0 := by
      apply Module.finrank_of_infinite_dimensional
      intro h
      exact hn₀ (FiniteDimensional.of_injective (inclusion hF).toLinearMap (inclusion hF).injective)
    rw [finrank_eq_zero _ (hE hn), finrank_eq_zero _ ((hE hn).trans le_sup_left), mul_zero]
  have : ∀ n, FiniteDimensional K (E n) := fun n ↦ not_not.mp (fun hn ↦ hInf ⟨n, hn⟩)
  let f (n : ℕ) := (E n).relfinrank (E n ⊔ M)
  have hanti : Antitone f := fun i j h ↦
    relfinrank_sup_le_of_le (hE h)
      (Nat.pos_of_dvd_of_pos ((E i).relfinrank_dvd_finrank_bot (E j)) Module.finrank_pos)
  let he : ∃ c : ℕ, c ∈ Set.range f := ⟨f 0, 0, rfl⟩
  obtain ⟨n₀, hn₀⟩ := Nat.find_spec he
  have h₀ (n : ℕ) (hn : n₀ ≤ n) : f n = f n₀ :=
    (hanti hn).antisymm (hn₀ ▸ Nat.find_min' he (Set.mem_range_self n))
  have hdeg (n : ℕ) : Module.finrank K ↥(E n ⊔ M) = Module.finrank K (E n) * f n :=
    (finrank_bot_mul_relfinrank le_sup_left).symm
  have hpos : 1 ≤ f n₀ := by
    have hdim := Module.finrank_pos (R := K) (M := ↥(E n₀ ⊔ M))
    by_contra! hn
    have hz : f n₀ = 0 := Nat.lt_one_iff.mp hn
    simp [hdeg, hz] at hdim
  exact ⟨f n₀, hpos, relfinrank_sup_le_finrank (E n₀) M, n₀,
    fun n hn ↦ by rw [hdeg, h₀ n hn, mul_comm]⟩

end Tower

section Descent

variable {M : Type*} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- If `s` spans the algebraic intermediate field `F` of `M / K` over `K`, then `[A(F) : A]` is
the dimension of the `A`-span of `s`, for every field `A` between `K` and `M`. -/
theorem finrank_adjoin_eq_finrank_span {A : Type*} [Field A] [Algebra K A] [Algebra A M]
    [IsScalarTower K A M] (F : IntermediateField K M) [Algebra.IsAlgebraic K F] {s : Set M}
    (hs : Submodule.span K s = Subalgebra.toSubmodule F.toSubalgebra) :
    finrank A (adjoin A (F : Set M)) = finrank A (Submodule.span A s) := by
  have hF : (F : Set M) = Submodule.span K s := by
    rw [hs, Subalgebra.coe_toSubmodule, IntermediateField.coe_toSubalgebra]
  rw [← finrank_eq_finrank_subalgebra, ← Subalgebra.finrank_toSubmodule,
    adjoin_intermediateField_toSubalgebra_of_isAlgebraic_right, Algebra.adjoin_coe_eq_span, hF,
    Submodule.span_span_of_tower]

/-- **Descent of the degree of a compositum.** Let `L / K` be algebraic, with `L ⊆ M`, and let `F`
be a finite subextension of `M / K`. Then some finite subextension `L₀` of `L / K` satisfies
`[L₀(F) : L₀] = [L(F) : L]`.

The hypothesis that `L / K` is algebraic is needed: for `K = 𝔽_p(x, y)` and
`L = K(t, (x + tᵖy)^{1/p})`, the field `K` is algebraically closed in `L`, while
`F = K(x^{1/p}, y^{1/p})` has `[L(F) : L] = p < p² = [F : K]`. -/
theorem exists_finiteDimensional_finrank_adjoin_eq [Algebra.IsAlgebraic K L]
    (F : IntermediateField K M) [FiniteDimensional K F] :
    ∃ L₀ : IntermediateField K L, FiniteDimensional K L₀ ∧
      finrank L₀ (adjoin L₀ (F : Set M)) = finrank L (adjoin L (F : Set M)) := by
  classical
  -- Take a finite `K`-spanning set `s` of `F` and a subset `b ⊆ s` that is an `L`-basis of
  -- `L(F)`; then `L₀` is generated by the coordinates in `b` of the elements of `s`.
  have hfin : Module.Finite K (Subalgebra.toSubmodule F.toSubalgebra) :=
    FiniteDimensional.subalgebra_toSubmodule inferInstance
  obtain ⟨s, hs, hsF⟩ := Submodule.fg_def.1 (Module.Finite.iff_fg.1 hfin)
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent L s
  have hb : b.Finite := hs.subset hbs
  have hc (x : s) : ∃ c : M → L, ∑ y ∈ hb.toFinset, c y • y = x := by
    refine (Submodule.mem_span_finset.1 ?_).imp fun _ h ↦ h.2
    rw [hb.coe_toFinset, hspan]
    exact Submodule.subset_span x.property
  choose c hcx using hc
  have : Finite s := hs.to_subtype
  let L₀ := adjoin K (Set.range fun p : s × hb.toFinset ↦ c p.1 p.2)
  have hL₀ : FiniteDimensional K L₀ :=
    finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  refine ⟨L₀, hL₀, ?_⟩
  have hspan₀ : Submodule.span L₀ s = Submodule.span L₀ b := by
    refine le_antisymm (Submodule.span_le.2 fun x hx ↦ ?_) (Submodule.span_mono hbs)
    have hsum : ∑ y ∈ hb.toFinset, c ⟨x, hx⟩ y • y = x := hcx ⟨x, hx⟩
    rw [SetLike.mem_coe, ← hsum]
    refine Submodule.sum_mem _ fun y hy ↦ ?_
    have hmem : c ⟨x, hx⟩ y ∈ L₀ := subset_adjoin K _ ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
    exact Submodule.smul_of_tower_mem _ (⟨_, hmem⟩ : L₀)
      (Submodule.subset_span (hb.mem_toFinset.1 hy))
  rw [finrank_adjoin_eq_finrank_span F hsF, finrank_adjoin_eq_finrank_span F hsF, hspan₀,
    ← hspan, finrank_span_set_eq_ncard hli,
    finrank_span_set_eq_ncard (hli.restrict_scalars' (R := L₀))]

end Descent

end IntermediateField
