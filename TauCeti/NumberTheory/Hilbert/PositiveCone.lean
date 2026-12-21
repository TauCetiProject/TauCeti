/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import Mathlib.Algebra.AffineMonoid.Irreducible
import TauCeti.NumberTheory.NumberField.Units.Dirichlet

/-!
# The totally positive cone of a lattice in a totally real field

Let `K` be a field and `Λ ⊆ K` a `ℤ`-submodule. Its **totally positive cone** is
`P_Λ = Λ_+ ∪ {0}`, where `Λ_+` is the set of totally positive elements of `Λ`
(`NumberField.IsTotallyPositive`: positive under every real embedding `τ_w`). At a cusp of a
Hilbert modular variety for a totally real field `K`, `Λ` is the character lattice and the
`q`-expansion of a holomorphic Hilbert modular form is a series in the monomials `q^ξ`, `ξ ∈ P_Λ`
(Koecher's principle). This file records the arithmetic of the exponent monoid `P_Λ`.

* `P_Λ` is an additive submonoid of `K`. When `K` is a totally real number field, it has no nonzero
  additive unit: a totally positive element is nonzero, and `ξ` and `-ξ` are never both totally
  positive.
* The trace `Tr_{K/ℚ}` is additive, positive on `Λ_+`, and, for finitely generated `Λ`, has finite
  sublevel sets on `P_Λ`: after clearing denominators by a nonzero integer `N`, every `N ξ` with
  `ξ ∈ P_Λ` and `Tr(ξ) ≤ c` is an algebraic integer whose conjugates are bounded by `|N| c`. This
  is the finiteness that lets formal series with exponents in `P_Λ` be multiplied, since both
  terms of a decomposition `ξ = a + b` in `P_Λ` have trace at most `Tr(ξ)`.
* Multiplication by a nonzero `x` with `x Λ ⊆ Λ` maps `P_Λ` into itself exactly when `x` is totally
  positive, as soon as `Λ_+` is nonempty. The totally positive multiplier units of `Λ` therefore act
  on `P_Λ` by additive automorphisms.
* For a nonzero fractional ideal `Λ` of a totally real field of degree greater than `1`, `P_Λ` is
  not finitely generated. If it were, it would be the cone of a finitely generated sublattice
  stable under the totally positive units. An element `ξ₀` of least trace in its totally positive
  part is irreducible, and so is every `v^n ξ₀` for a totally positive unit `v`. A unit large at
  one place has infinite order, so these are infinitely many irreducible elements, while a
  finitely generated monoid with no nontrivial unit has only finitely many.

## Main definitions

* `Submodule.totallyPositiveCone`: the cone `P_Λ = Λ_+ ∪ {0}` of a `ℤ`-submodule `Λ` of `K`, as an
  additive submonoid of `K`.
* `Submodule.instDistribMulActionMultiplierUnits`: the action of the totally positive multiplier
  units of `Λ` on `P_Λ` by additive automorphisms.

## Main results

* `Submodule.instSubsingletonAddUnitsTotallyPositiveCone`: over a totally real number field, `0` is
  the only additive unit of `P_Λ`.
* `Submodule.finite_setOf_mem_totallyPositiveCone_trace_le`: for finitely generated `Λ`, only
  finitely many elements of `P_Λ` have trace at most a given real number.
* `Submodule.forall_mul_mem_totallyPositiveCone_iff`: if `Λ_+` is nonempty, a nonzero `x` with
  `x Λ ⊆ Λ` maps `P_Λ` into itself exactly when `x` is totally positive.
* `Submodule.exists_natCast_mem`: a nonzero `𝓞 K`-submodule of `K` contains a positive integer,
  so its totally positive part is nonempty.
* `Submodule.addIrreducible_of_forall_trace_le`: an element of `Λ_+` of least trace is irreducible
  in `P_Λ`.
* `Submodule.not_isAddFG_totallyPositiveCone_of_not_isOfFinOrder`: `P_Λ` is not finitely generated
  when `Λ_+` is nonempty and `Λ` has a totally positive multiplier unit of infinite order.
* `Submodule.not_isAddFG_totallyPositiveCone`: for a totally real field of degree greater than `1`
  and a nonzero `𝓞 K`-submodule `I` of `K`, such as a nonzero fractional ideal, `P_I` is not
  finitely generated.

## References

* M. Dimitrov, *Compactifications arithmétiques des variétés de Hilbert et formes modulaires de
  Hilbert pour Γ₁(c, n)*, in *Geometric Aspects of Dwork Theory*, de Gruyter, 2004, §2,
  pp. 529–530, and the proof of Théorème 8.3, p. 547.
-/

public section

open NumberField NumberField.InfinitePlace
open scoped NumberField

namespace Submodule

variable {K : Type*} [Field K]

/-! ### The cone and its monoid structure -/

/-- The **totally positive cone** `P_Λ = Λ_+ ∪ {0}` of a `ℤ`-submodule `Λ` of a field `K`: the
elements of `Λ` that are `0` or totally positive. It is an additive submonoid of `K`, the monoid
of exponents of `q`-expansions at a Hilbert cusp with character lattice `Λ`. -/
def totallyPositiveCone (Λ : Submodule ℤ K) : AddSubmonoid K where
  carrier := {ξ | ξ ∈ Λ ∧ (ξ = 0 ∨ IsTotallyPositive ξ)}
  add_mem' := by
    rintro ξ η ⟨hξΛ, hξ⟩ ⟨hηΛ, hη⟩
    refine ⟨Λ.add_mem hξΛ hηΛ, ?_⟩
    rcases hξ with rfl | hξ
    · simpa using hη
    rcases hη with rfl | hη
    · simpa using Or.inr hξ
    exact Or.inr (hξ.add hη)
  zero_mem' := ⟨Λ.zero_mem, Or.inl rfl⟩

variable {Λ Λ' : Submodule ℤ K} {ξ x : K}

@[simp]
theorem mem_totallyPositiveCone :
    ξ ∈ Λ.totallyPositiveCone ↔ ξ ∈ Λ ∧ (ξ = 0 ∨ IsTotallyPositive ξ) :=
  Iff.rfl

/-- A totally positive element of `Λ` lies in `P_Λ`. -/
theorem mem_totallyPositiveCone_of_isTotallyPositive (hξΛ : ξ ∈ Λ) (hξ : IsTotallyPositive ξ) :
    ξ ∈ Λ.totallyPositiveCone :=
  ⟨hξΛ, Or.inr hξ⟩

theorem totallyPositiveCone_le_toAddSubmonoid (Λ : Submodule ℤ K) :
    Λ.totallyPositiveCone ≤ Λ.toAddSubmonoid :=
  fun _ hξ ↦ hξ.1

/-- A larger lattice has a larger totally positive cone. -/
@[gcongr]
theorem totallyPositiveCone_mono (h : Λ ≤ Λ') : Λ.totallyPositiveCone ≤ Λ'.totallyPositiveCone :=
  fun _ hξ ↦ ⟨h hξ.1, hξ.2⟩

/-- A nonzero element of `P_Λ` is totally positive. -/
theorem isTotallyPositive_of_mem_totallyPositiveCone (hξ : ξ ∈ Λ.totallyPositiveCone)
    (hξ₀ : ξ ≠ 0) : IsTotallyPositive ξ :=
  hξ.2.resolve_left hξ₀

section TotallyReal

variable [NumberField K] [IsTotallyReal K]

/-- `P_Λ` contains no pair `ξ, -ξ` except `0, 0`: at a real place `ξ` and `-ξ` cannot both be
positive. -/
theorem eq_zero_of_mem_totallyPositiveCone_of_neg_mem (hξ : ξ ∈ Λ.totallyPositiveCone)
    (hneg : -ξ ∈ Λ.totallyPositiveCone) : ξ = 0 := by
  by_contra hξ₀
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h₁ := isTotallyPositive_iff.mp (isTotallyPositive_of_mem_totallyPositiveCone hξ hξ₀) w
    (IsTotallyReal.isReal w)
  have h₂ := isTotallyPositive_iff.mp
    (isTotallyPositive_of_mem_totallyPositiveCone hneg (neg_ne_zero.mpr hξ₀)) w
    (IsTotallyReal.isReal w)
  rw [map_neg] at h₂
  linarith

/-- Over a totally real number field, `0` is the only additive unit of `P_Λ`. -/
instance instSubsingletonAddUnitsTotallyPositiveCone (Λ : Submodule ℤ K) :
    Subsingleton (AddUnits Λ.totallyPositiveCone) := by
  suffices h : ∀ u : AddUnits Λ.totallyPositiveCone, u = 0 from
    ⟨fun u v ↦ by rw [h u, h v]⟩
  intro u
  have hsum : ((u : Λ.totallyPositiveCone) : K) + ((↑(-u) : Λ.totallyPositiveCone) : K) = 0 := by
    rw [← AddSubmonoid.coe_add, AddUnits.add_neg, AddSubmonoid.coe_zero]
  have hneg : -((u : Λ.totallyPositiveCone) : K) ∈ Λ.totallyPositiveCone := by
    rw [neg_eq_of_add_eq_zero_right hsum]
    exact (↑(-u) : Λ.totallyPositiveCone).property
  exact AddUnits.ext (Subtype.ext (eq_zero_of_mem_totallyPositiveCone_of_neg_mem
    (u : Λ.totallyPositiveCone).property hneg))

/-! ### Finiteness of trace sublevel sets -/

/-- For a finitely generated `Λ`, only finitely many elements of `P_Λ` have trace at most `c`.
With the trace, which is additive and positive on `Λ_+` (`NumberField.IsTotallyPositive.trace_pos`),
this makes the trace a degree function with finite levels on `P_Λ`. -/
theorem finite_setOf_mem_totallyPositiveCone_trace_le (hΛ : Λ.FG) (c : ℝ) :
    {ξ | ξ ∈ Λ.totallyPositiveCone ∧ (Algebra.trace ℚ K ξ : ℝ) ≤ c}.Finite := by
  -- Clear denominators: a nonzero integer `N` makes `N • ξ` integral for every `ξ ∈ Λ`.
  obtain ⟨s, rfl⟩ := hΛ
  obtain ⟨N, hN, hs⟩ := exists_integral_multiples ℤ ℚ s
  have hint (ξ : K) (hξ : ξ ∈ span ℤ (s : Set K)) : IsIntegral ℤ (N • ξ) := by
    induction hξ using Submodule.span_induction with
    | mem x hx => exact hs x hx
    | zero => simpa using isIntegral_zero
    | add x y _ _ hx hy => simpa [smul_add] using hx.add hy
    | smul a x _ hx => rw [smul_comm]; exact hx.zsmul a
  -- The conjugates of `N • ξ` are bounded by `|N| * c`, as those of `ξ` are bounded by its trace.
  refine ((Embeddings.finite_of_norm_le K ℂ (|(N : ℝ)| * c)).preimage
    (smul_right_injective K hN).injOn).subset ?_
  rintro ξ ⟨⟨hξΛ, hξ⟩, hc⟩
  refine ⟨hint ξ hξΛ, fun φ ↦ ?_⟩
  rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases hξ with rfl | hξ
  · simpa using hc
  · exact (hξ.norm_le_trace φ).trans hc

end TotallyReal

/-! ### Multiplication by elements of `K` -/

/-- Multiplication by a totally positive `x` with `x Λ ⊆ Λ` maps `P_Λ` into itself. -/
theorem mul_mem_totallyPositiveCone (hx : IsTotallyPositive x) (hxΛ : ∀ η ∈ Λ, x * η ∈ Λ)
    (hξ : ξ ∈ Λ.totallyPositiveCone) : x * ξ ∈ Λ.totallyPositiveCone := by
  refine ⟨hxΛ ξ hξ.1, ?_⟩
  rcases hξ.2 with rfl | hξ
  · exact Or.inl (mul_zero x)
  · exact Or.inr (hx.mul hξ)

/-- Multiplication by a nonzero `x` that is not totally positive moves every totally positive
element out of every cone: `x ξ` is negative at a real place where `x` is negative. -/
theorem mul_notMem_totallyPositiveCone (Λ : Submodule ℤ K) (hx₀ : x ≠ 0)
    (hx : ¬IsTotallyPositive x) (hξ : IsTotallyPositive ξ) : x * ξ ∉ Λ.totallyPositiveCone := by
  rintro ⟨-, h⟩
  obtain ⟨w, hw, hneg⟩ := (not_isTotallyPositive_iff_exists_lt_zero hx₀).mp hx
  have hxξ : embedding_of_isReal hw (x * ξ) < 0 := by
    rw [map_mul]
    exact mul_neg_of_neg_of_pos hneg (isTotallyPositive_iff.mp hξ w hw)
  rcases h with h | h
  · rw [h, map_zero] at hxξ
    exact hxξ.false
  · exact (isTotallyPositive_iff.mp h w hw).not_gt hxξ

/-- Let `Λ` contain a totally positive element. A nonzero `x` with `x Λ ⊆ Λ` maps `P_Λ` into
itself exactly when `x` is totally positive. Each hypothesis is needed: `x = 0` maps `P_Λ` to
`{0}`; for `Λ = 0` multiplication by `-1` preserves `P_Λ = {0}`; and multiplication by the totally
positive `1/2` does not preserve `P_ℤ = ℕ`. -/
theorem forall_mul_mem_totallyPositiveCone_iff (hx₀ : x ≠ 0)
    (hxΛ : ∀ η ∈ Λ, x * η ∈ Λ) (hΛ : ∃ η ∈ Λ, IsTotallyPositive η) :
    (∀ ξ ∈ Λ.totallyPositiveCone, x * ξ ∈ Λ.totallyPositiveCone) ↔ IsTotallyPositive x := by
  refine ⟨fun h ↦ ?_, fun hx ξ hξ ↦ mul_mem_totallyPositiveCone hx hxΛ hξ⟩
  obtain ⟨η, hηΛ, hη⟩ := hΛ
  by_contra hx
  exact mul_notMem_totallyPositiveCone Λ hx₀ hx hη
    (h η (mem_totallyPositiveCone_of_isTotallyPositive hηΛ hη))

/-- The totally positive multiplier units of `Λ` (the totally positive `u ∈ Kˣ` with `u Λ = Λ`) act
on `P_Λ` by additive automorphisms, through multiplication in `K`. -/
instance instDistribMulActionMultiplierUnits (Λ : Submodule ℤ K) :
    DistribMulAction Λ.multiplierUnits Λ.totallyPositiveCone where
  smul u ξ := ⟨((u : Kˣ) : K) * ξ,
    mul_mem_totallyPositiveCone (mem_multiplierUnits.mp u.property).1
      (fun η hη ↦ ((mem_multiplierUnits.mp u.property).2 η).mp hη) ξ.property⟩
  one_smul ξ := Subtype.ext (one_mul (ξ : K))
  mul_smul u v ξ := Subtype.ext (mul_assoc ((u : Kˣ) : K) ((v : Kˣ) : K) ξ)
  smul_zero u := Subtype.ext (mul_zero ((u : Kˣ) : K))
  smul_add u ξ η := Subtype.ext (mul_add ((u : Kˣ) : K) ξ η)

@[simp]
theorem coe_multiplierUnits_smul (u : Λ.multiplierUnits) (ξ : Λ.totallyPositiveCone) :
    ((u • ξ : Λ.totallyPositiveCone) : K) = ((u : Kˣ) : K) * ξ :=
  rfl

/-! ### Fractional ideals: positive integers and infinite generation -/

/-- A nonzero `𝓞 K`-submodule `I` of a number field `K`, such as a nonzero fractional ideal,
contains a positive integer: the absolute norm of a nonzero principal ideal inside it. -/
theorem exists_natCast_mem [NumberField K] {I : Submodule (𝓞 K) K} (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ (n : K) ∈ I := by
  obtain ⟨x, hxI, hx₀⟩ := I.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb₀ : (algebraMap (𝓞 K) K b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hb)
  -- `a = b • (a / b)` is a nonzero element of `I ∩ 𝓞 K`.
  have haI : algebraMap (𝓞 K) K a ∈ I := by
    simpa [Algebra.smul_def, mul_div_cancel₀ _ hb₀] using I.smul_mem b hxI
  have ha₀ : a ≠ 0 := by rintro rfl; simp at hx₀
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.absNorm_mem (Ideal.span {a}))
  refine ⟨Ideal.absNorm (Ideal.span {a}), Nat.pos_of_ne_zero ?_, ?_⟩
  · rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  · have := I.smul_mem c haI
    rwa [Algebra.smul_def, ← map_mul, hc, map_natCast] at this

variable [NumberField K] [IsTotallyReal K]

/-- An element of `Λ_+` whose trace is least among the elements of `Λ_+` is irreducible in `P_Λ`:
in a decomposition into two nonzero elements of `P_Λ`, each summand would have smaller trace. -/
theorem addIrreducible_of_forall_trace_le {ξ : Λ.totallyPositiveCone}
    (hξ : IsTotallyPositive (ξ : K))
    (hmin : ∀ η ∈ Λ, IsTotallyPositive η → Algebra.trace ℚ K ξ ≤ Algebra.trace ℚ K η) :
    AddIrreducible ξ := by
  refine ⟨fun h ↦ hξ.ne_zero ?_, fun a b hab ↦ ?_⟩
  · rw [isAddUnit_iff_eq_zero.mp h, AddSubmonoid.coe_zero]
  simp only [isAddUnit_iff_eq_zero]
  by_contra! h
  have ha := isTotallyPositive_of_mem_totallyPositiveCone a.property
    (mt ZeroMemClass.coe_eq_zero.mp h.1)
  have hb := isTotallyPositive_of_mem_totallyPositiveCone b.property
    (mt ZeroMemClass.coe_eq_zero.mp h.2)
  have hsum := congrArg (fun η : Λ.totallyPositiveCone ↦ Algebra.trace ℚ K η) hab
  simp only [AddSubmonoid.coe_add, map_add] at hsum
  linarith [hmin a a.property.1 ha, hb.trace_pos]

/-- The case of `not_isAddFG_totallyPositiveCone_of_not_isOfFinOrder` for finitely generated `Λ`:
an element `ξ₀` of `Λ_+` of least trace and its translates `v^n ξ₀` are infinitely many irreducible
elements of `P_Λ`. -/
private theorem not_isAddFG_totallyPositiveCone_of_fg (hΛ : Λ.FG)
    (hpos : ∃ ξ ∈ Λ, IsTotallyPositive ξ) {v : Kˣ} (hv : v ∈ Λ.multiplierUnits)
    (hv' : ¬IsOfFinOrder v) : ¬IsAddFG Λ.totallyPositiveCone := by
  intro hfg
  obtain ⟨ξ₁, hξ₁Λ, hξ₁⟩ := hpos
  -- An element of `Λ_+` of least trace, among the finitely many of trace at most `Tr ξ₁`.
  obtain ⟨ξ₀, ⟨⟨hξ₀Λ, hξ₀⟩, -⟩, hmin⟩ := Set.exists_min_image
    {ξ | (ξ ∈ Λ ∧ IsTotallyPositive ξ) ∧ (Algebra.trace ℚ K ξ : ℝ) ≤ Algebra.trace ℚ K ξ₁}
    (Algebra.trace ℚ K)
    ((finite_setOf_mem_totallyPositiveCone_trace_le hΛ _).subset fun ξ hξ ↦
      ⟨mem_totallyPositiveCone_of_isTotallyPositive hξ.1.1 hξ.1.2, hξ.2⟩)
    ⟨ξ₁, ⟨hξ₁Λ, hξ₁⟩, le_rfl⟩
  have hmin' (η : K) (hηΛ : η ∈ Λ) (hη : IsTotallyPositive η) :
      Algebra.trace ℚ K ξ₀ ≤ Algebra.trace ℚ K η := by
    rcases le_total (Algebra.trace ℚ K η : ℝ) (Algebra.trace ℚ K ξ₁) with h | h
    · exact hmin η ⟨⟨hηΛ, hη⟩, h⟩
    · exact (hmin ξ₁ ⟨⟨hξ₁Λ, hξ₁⟩, le_rfl⟩).trans (by exact_mod_cast h)
  set p : Λ.totallyPositiveCone := ⟨ξ₀, mem_totallyPositiveCone_of_isTotallyPositive hξ₀Λ hξ₀⟩
  have hp : AddIrreducible p := addIrreducible_of_forall_trace_le hξ₀ hmin'
  -- The translates `v^n ξ₀` are irreducible and pairwise distinct.
  set u : Λ.multiplierUnits := ⟨v, hv⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ u ^ n • p) (fun m n hmn ↦ ?_)
    (fun n ↦ hp.map (DistribMulAction.toAddEquiv Λ.totallyPositiveCone (u ^ n)))
    finite_addIrreducible
  have h := congrArg (fun η : Λ.totallyPositiveCone ↦ (η : K)) hmn
  simp only [coe_multiplierUnits_smul, SubgroupClass.coe_pow, u] at h
  exact injective_pow_iff_not_isOfFinOrder.mpr hv' (Units.ext (mul_right_cancel₀ hξ₀.ne_zero h))

/-- Let `Λ_+` be nonempty, and let `v` be a totally positive multiplier unit of `Λ` of infinite
order. Then `P_Λ` is not finitely generated. If it were, generated by a finite set `S`, the
sublattice `Λ'` spanned by `S` would be finitely generated with `P_Λ' = P_Λ` and `v Λ' = Λ'`;
an element `ξ₀` of `Λ'_+` of least trace and its translates `v^n ξ₀` would be infinitely many
irreducible elements, whereas a finitely generated monoid without nontrivial additive units has
only finitely many. -/
theorem not_isAddFG_totallyPositiveCone_of_not_isOfFinOrder
    (hpos : ∃ ξ ∈ Λ, IsTotallyPositive ξ) {v : Kˣ} (hv : v ∈ Λ.multiplierUnits)
    (hv' : ¬IsOfFinOrder v) : ¬IsAddFG Λ.totallyPositiveCone := by
  intro hfg
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hfg
  have hSΛ (s : K) (hs : s ∈ (S : Set K)) : s ∈ Λ.totallyPositiveCone :=
    hS ▸ AddSubmonoid.subset_closure hs
  -- The sublattice spanned by the generators has the same cone.
  set Λ' := span ℤ (S : Set K)
  have hcone : Λ'.totallyPositiveCone = Λ.totallyPositiveCone :=
    le_antisymm (totallyPositiveCone_mono (span_le.mpr fun s hs ↦ (hSΛ s hs).1))
      (hS ▸ AddSubmonoid.closure_le.mpr fun s hs ↦ ⟨subset_span hs, (hSΛ s hs).2⟩)
  -- Every multiplier unit of `Λ` maps `Λ'` into itself, since it permutes `P_Λ = P_Λ'`.
  have hmul (u : Λ.multiplierUnits) (m : K) (hm : m ∈ Λ') : ((u : Kˣ) : K) * m ∈ Λ' := by
    induction hm using Submodule.span_induction with
    | mem s hs =>
      have h : ((u : Kˣ) : K) * s ∈ Λ'.totallyPositiveCone := by
        rw [hcone]
        exact (u • (⟨s, hSΛ s hs⟩ : Λ.totallyPositiveCone)).property
      exact h.1
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using Λ'.add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Λ'.smul_mem a hx
  have hv'' : v ∈ Λ'.multiplierUnits := by
    refine mem_multiplierUnits.mpr ⟨(mem_multiplierUnits.mp hv).1, fun m ↦ ⟨hmul ⟨v, hv⟩ m,
      fun hm ↦ ?_⟩⟩
    simpa [← mul_assoc] using hmul ⟨v, hv⟩⁻¹ _ hm
  obtain ⟨ξ₁, hξ₁Λ, hξ₁⟩ := hpos
  have hξ₁' : ξ₁ ∈ Λ'.totallyPositiveCone :=
    hcone ▸ mem_totallyPositiveCone_of_isTotallyPositive hξ₁Λ hξ₁
  exact not_isAddFG_totallyPositiveCone_of_fg (fg_span S.finite_toSet) ⟨ξ₁, hξ₁'.1, hξ₁⟩ hv'' hv'
    (hcone ▸ hfg)

/-- **The totally positive cone of a fractional ideal is not finitely generated.** Let `K` be a
totally real field of degree greater than `1`, and let `I` be a nonzero `𝓞 K`-submodule of `K`,
such as a nonzero fractional ideal. Then `P_I` is not finitely generated as an additive monoid.
For `K = ℚ` it can be: `P_{aℤ} = aℕ` for `a > 0`. -/
theorem not_isAddFG_totallyPositiveCone (hK : 1 < Fintype.card (InfinitePlace K))
    {I : Submodule (𝓞 K) K} (hI : I ≠ ⊥) :
    ¬IsAddFG (I.restrictScalars ℤ).totallyPositiveCone := by
  obtain ⟨n, hn, hnI⟩ := exists_natCast_mem hI
  have hpos : ∃ ξ ∈ I.restrictScalars ℤ, IsTotallyPositive ξ :=
    ⟨n, hnI, by exact_mod_cast isTotallyPositive_intCast (K := K) (Int.natCast_pos.mpr hn)⟩
  -- A totally positive unit which is large at one place has infinite order.
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  obtain ⟨u, hu, hu₀, -⟩ := NumberField.Units.exists_mem_one_lt_and_forall_ne_lt_one
    (totallyPositiveIntegerUnits (K := K)).index_ne_zero_of_finite hK w₀
  refine not_isAddFG_totallyPositiveCone_of_not_isOfFinOrder hpos
    (units_map_mem_multiplierUnits_restrictScalars I hu) fun hfin ↦ ?_
  obtain ⟨k, hk, huk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have h := congrArg (fun y : Kˣ ↦ w₀ (y : K)) huk
  simp only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one, Units.coe_map,
    MonoidHom.coe_ofClass] at h
  exact (one_lt_pow₀ hu₀ hk.ne').ne' h

end Submodule
