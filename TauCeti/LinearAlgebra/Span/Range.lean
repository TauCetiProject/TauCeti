/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Spans of indexed families

For two families of the same finite size, one inclusion of spans suffices for equality
if the smaller span comes from an independent family. For families in a submodule we
also transport membership in a selected span to the ambient module. A semilinear map whose range
spans its target vanishes only when the target is zero
(`LinearMap.eq_zero_iff_subsingleton_of_span_range_eq_top`).

For a linear form `φ`, the vectors `φ y • x - φ x • y` lie in the kernel of `φ`
(`LinearMap.apply_smul_sub_smul_eq_zero`). If `φ x` is a unit and the vectors `y i` span, then
`x` together with the vectors `φ (y i) • x - φ x • y i` spans
(`Submodule.span_range_cons_smul_sub_smul_eq_top`).

Scalar multiples of a spanning family span over any second scalar semiring
(`Submodule.span_range_smul_eq_top_of_span_range_eq_top`).

Replacing one member of a family by `x` gives the span of the other members together with `x`
(`Submodule.span_range_update`), and prepending `x` to a family adds the line of `x` to its span
(`Submodule.span_range_fin_cons`).

A family spans a finitely generated submodule exactly when all its members are linear combinations
of finitely many of them (`Submodule.finite_span_range_iff_exists_fin`).
-/

public section

open Module Submodule

/-- The span of a finite family is finitely generated. Used locally to infer finiteness for
the spans of families restricted to a finset. -/
local instance Module.Finite.span_range {R V I : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [Finite I]
    (v : I → V) : Module.Finite R (span R (Set.range v)) :=
  Module.Finite.span_of_finite R (Set.finite_range v)

/-- If an independent family lies in the span of a family of the same finite size,
the two spans coincide. -/
theorem LinearIndependent.span_range_eq_of_mem_span {ι K V : Type*} [Finite ι] [DivisionRing K]
    [AddCommGroup V] [Module K V] {u v : ι → V} (hv : LinearIndependent K v)
    (h : ∀ i, v i ∈ span K (Set.range u)) :
    span K (Set.range v) = span K (Set.range u) := by
  let := Fintype.ofFinite ι
  refine eq_of_le_of_finrank_le (span_le.mpr (Set.range_subset_iff.mpr h)) ?_
  rw [finrank_span_eq_card hv]
  exact finrank_range_le_card u

/-- A vector that differs from a multiple of a selected generator by an element of the
selected span belongs to that span also in the ambient module. -/
theorem Submodule.coe_mem_span_image_of_sub_smul_mem_span_image
    {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] (W : Submodule R M)
    {u : ι → W} {s : Set ι} {i : ι} {x : W} {r : R} (hi : i ∈ s)
    (h : x - r • u i ∈ span R (u '' s)) :
    (x : M) ∈ span R ((fun j ↦ (u j : M)) '' s) := by
  have hx := (sub_mem_iff_left _ (smul_mem _ r (subset_span (Set.mem_image_of_mem u hi)))).mp h
  simpa only [Set.image_image, subtype_apply] using apply_mem_span_image_of_mem_span W.subtype hx

/-- The `S`-multiples of an `S`-spanning family span over a second scalar semiring `R`. -/
theorem Submodule.span_range_smul_eq_top_of_span_range_eq_top {R S M ι : Type*}
    [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M] [Module S M]
    {V : ι → Type*} (f : ∀ i, V i → M)
    (h : span S (Set.range fun x : Σ i, V i ↦ f x.1 x.2) = ⊤) :
    span R (Set.range fun x : Σ t : S × ι, V t.2 ↦ x.1.1 • f x.1.2 x.2) = ⊤ := by
  refine eq_top_iff.2 fun x hx ↦ ?_
  replace hx : x ∈ span S (Set.range fun x : Σ i, V i ↦ f x.1 x.2) := h ▸ hx
  induction hx using closure_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ hy hz => exact add_mem hy hz
  | smul_mem c _ hy =>
    obtain ⟨⟨i, y⟩, rfl⟩ := hy
    exact subset_span ⟨⟨(c, i), y⟩, rfl⟩

/-- A semilinear map whose range spans its target vanishes exactly when the target is zero. -/
theorem LinearMap.eq_zero_iff_subsingleton_of_span_range_eq_top {R R₂ M M₂ : Type*} [Semiring R]
    [Semiring R₂] {σ : R →+* R₂} [AddCommMonoid M] [AddCommMonoid M₂] [Module R M]
    [Module R₂ M₂] (f : M →ₛₗ[σ] M₂) (h : span R₂ (Set.range f) = ⊤) :
    f = 0 ↔ Subsingleton M₂ := by
  refine ⟨fun hf ↦ ?_, fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  have hbot : span R₂ (Set.range f) = ⊥ :=
    span_eq_bot.mpr fun _ ⟨m, hm⟩ ↦ hm ▸ congrArg (· m) hf
  exact (Submodule.subsingleton_iff R₂).mp (subsingleton_iff_bot_eq_top.mp (hbot.symm.trans h))

/-- For a linear form `φ`, the vector `φ y • x - φ x • y` lies in the kernel of `φ`. -/
theorem LinearMap.apply_smul_sub_smul_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (φ : M →ₗ[R] R) (x y : M) : φ (φ y • x - φ x • y) = 0 := by
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

/-- Let `φ` be a linear form and `φ x` a unit. If the vectors `y i` span the module, so do `x`
and the vectors `φ (y i) • x - φ x • y i` of the kernel of `φ`. -/
theorem Submodule.span_range_cons_smul_sub_smul_eq_top {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {k : ℕ} (φ : M →ₗ[R] R) {x : M} {y : Fin k → M}
    (hx : IsUnit (φ x)) (hy : span R (Set.range y) = ⊤) :
    span R (Set.range (Fin.cons x fun i ↦ φ (y i) • x - φ x • y i : Fin (k + 1) → M)) = ⊤ := by
  set S := span R (Set.range (Fin.cons x fun i ↦ φ (y i) • x - φ x • y i : Fin (k + 1) → M))
  have h0 : x ∈ S := subset_span ⟨0, rfl⟩
  refine eq_top_iff.2 (hy.symm.le.trans (span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  have hi : φ (y i) • x - φ x • y i ∈ S := subset_span ⟨i.succ, rfl⟩
  have h := S.sub_mem (S.smul_mem (φ (y i)) h0) hi
  rw [sub_sub_cancel] at h
  exact (S.smul_mem_iff_of_isUnit hx).1 h

/-- Replacing the member `f j` of a family by `x` gives the span of the other members together
with `x`. -/
theorem Submodule.span_range_update {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [DecidableEq ι] (f : ι → M) (j : ι) (x : M) :
    span R (Set.range (Function.update f j x)) =
      span R (Set.range fun i : {i // i ≠ j} ↦ f i) ⊔ span R {x} := by
  rw [← span_union]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Subtype.exists]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = j
    · subst hi
      simp
    · exact Or.inl ⟨i, hi, by simp [hi]⟩
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by simp [hi]⟩
    · exact ⟨j, by simp⟩

/-- Prepending `x` to a family adds the span of `x` to the span of the family. -/
theorem Submodule.span_range_fin_cons {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (x : M) (v : Fin n → M) :
    span R (Set.range (Fin.cons x v : Fin (n + 1) → M)) = span R {x} ⊔ span R (Set.range v) := by
  rw [Fin.range_cons, Set.insert_eq, span_union]

/-- A family `u` spans a finitely generated submodule if and only if there are finitely many members
`u (s j)` of which every `u i` is a linear combination. -/
theorem Submodule.finite_span_range_iff_exists_fin {R ι M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {u : ι → M} :
    Module.Finite R (Submodule.span R (Set.range u)) ↔
      ∃ (n : ℕ) (s : Fin n → ι), ∀ i, ∃ c : Fin n → R, u i = ∑ j, c j • u (s j) := by
  rw [Module.Finite.iff_fg]
  refine ⟨fun h ↦ ?_, fun ⟨n, s, h⟩ ↦ ?_⟩
  · obtain ⟨t, ht, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 h
    choose s hs using fun j ↦ ht (t.equivFin.symm j).property
    refine ⟨_, s, fun i ↦ ?_⟩
    have hi : u i ∈ Submodule.span R (Set.range fun j ↦ u (s j)) := by
      have hr : (Set.range fun j ↦ u (s j)) = t := by
        simp only [hs]
        exact (t.equivFin.symm.surjective.range_comp _).trans Subtype.range_coe
      exact hr ▸ hspan ▸ Submodule.subset_span (Set.mem_range_self i)
    exact ((Submodule.mem_span_range_iff_exists_fun R).1 hi).imp fun _ hc ↦ hc.symm
  · rw [show Submodule.span R (Set.range u) = Submodule.span R (Set.range fun j ↦ u (s j)) from
      le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦
        (Submodule.mem_span_range_iff_exists_fun R).2 ((h i).imp fun _ hc ↦ hc.symm)))
        (Submodule.span_mono (Set.range_comp_subset_range s u))]
    exact Submodule.fg_span (Set.finite_range _)

section

open scoped Pointwise

variable {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (s : Set ι) [DecidablePred (· ∈ s)] (z : R)

/-- Keeping the vectors indexed by `s` and scaling the others by `z` generates the sum
of the span of the retained vectors and `z` times the original span. -/
theorem Set.span_range_ite_smul (v : ι → M) :
    span R (Set.range fun i ↦ (if i ∈ s then 1 else z) • v i) =
      span R (v '' s) ⊔ z • span R (Set.range v) := by
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, one_smul]
      exact mem_sup_left (subset_span (Set.mem_image_of_mem v hi))
    · rw [ite_eq_right hi]
      exact mem_sup_right (smul_mem_pointwise_smul _ _ _ (subset_span (Set.mem_range_self i)))
  · refine sup_le (span_le.mpr ?_) ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact subset_span ⟨i, by simp [hi]⟩
    rw [smul_span]
    refine span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ z (subset_span ⟨i, by simp [hi]⟩)
    exact subset_span ⟨i, by simp [hi]⟩

end
