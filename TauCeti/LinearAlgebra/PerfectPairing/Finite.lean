/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Finiteness of perfect pairings

If `p : M × N → R` is a perfect pairing and the scalars `R` and the module `M` are finite sets,
then so is `N`: the map `N → (M → R)` sending `y` to `x ↦ p x y` is injective.

Perfectly paired projective modules over a commutative semiring are finitely generated
(`LinearMap.IsPerfPair.finite_left_of_projective` and
`LinearMap.IsPerfPair.finite_right_of_projective`). In particular a projective module with a perfect
bilinear form is finitely generated. It is not enough that one of the modules is projective: the
free `ℤ`-module on a countably infinite set is perfectly paired with its dual, by a theorem of Specker.

Over a field, perfectly paired spaces are therefore finite-dimensional
(`LinearMap.IsPerfPair.finiteDimensional_left` and `LinearMap.IsPerfPair.finiteDimensional_right`)
and have equal dimension.
Thus a linear map between them is bijective exactly when it is injective
(`LinearMap.bijective_iff_injective_of_isPerfPair`).
-/

public section

open Module

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
  [Module R N]

/-- The right module of a perfect pairing over finite scalars with a finite left module is
finite. -/
theorem IsPerfPair.finite_right (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] [Finite R] [Finite M] :
    Finite N :=
  Finite.of_injective (fun y ↦ ⇑(p.flip y))
    (DFunLike.coe_injective.comp (IsPerfPair.bijective_right p).injective)

/-- The right module of a perfect pairing between two projective modules is finitely generated. -/
theorem IsPerfPair.finite_right_of_projective (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair]
    [Projective R M] [Projective R N] : Module.Finite R N := by
  classical
  obtain ⟨s, hs⟩ := Projective.out (R := R) (P := M)
  obtain ⟨t, ht⟩ := Projective.out (R := R) (P := N)
  -- The coordinates `y ↦ t y i` and `x ↦ s x j` are the pairings with some `w i` and `u j`.
  have hw (i : N) : ∃ x, ∀ y, p x y = t y i := ⟨_, LinearMap.congr_fun <|
    p.apply_symm_toPerfPair_self (FunLike.evalLinearMap R (N →₀ R) i ∘ₗ t)⟩
  have hu (j : M) : ∃ y, ∀ x, p x y = s x j :=
    ⟨_, p.apply_toPerfPair_flip (FunLike.evalLinearMap R (M →₀ R) j ∘ₗ s)⟩
  choose w hw using hw
  choose u hu using hu
  have hsw (i : N) (j : M) : s (w i) j = t (u j) i := by rw [← hu, hw]
  suffices h : {i | w i ≠ 0}.Finite by
    refine ⟨Submodule.fg_def.2 ⟨_, h, eq_top_iff.2 fun y _ ↦ ?_⟩⟩
    rw [← ht y, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <| Submodule.subset_span
      fun h0 : w i = 0 ↦ Finsupp.mem_support_iff.1 hi ?_
    simp [← hw, h0]
  by_contra hinf
  -- Otherwise there are nonzero `w (i 0), w (i 1), …` whose coordinates have disjoint supports.
  let r (i i' : N) : Prop := ∀ j, s (w i) j = 0 ∨ s (w i') j = 0
  have : Std.Symm r := ⟨fun _ _ h j ↦ (h j).symm⟩
  obtain ⟨i, hi, hr⟩ := exists_seq_of_forall_finset_exists' (fun i ↦ w i ≠ 0) r fun S _ ↦ by
    obtain ⟨i, hi, hiS⟩ := Set.Infinite.exists_notMem_finset hinf
      (S.biUnion fun i ↦ (s (w i)).support.biUnion fun j ↦ (t (u j)).support)
    refine ⟨i, hi, fun i' hi' j ↦ or_iff_not_imp_left.2 fun hj ↦ by_contra fun hj' ↦ hiS ?_⟩
    simp only [Finset.mem_biUnion, Finsupp.mem_support_iff, ← hsw]
    exact ⟨i', hi', j, hj, hj'⟩
  have hj (n : ℕ) : ∃ j, s (w (i n)) j ≠ 0 := by
    by_contra! h
    exact hi n (by rw [← hs (w (i n)), Finsupp.ext (g := 0) h, map_zero])
  choose j hj using hj
  have hne {m n : ℕ} (h : s (w (i m)) (j n) ≠ 0) : m = n :=
    by_contra fun hmn ↦ (hr hmn (j n)).elim h (hj n)
  -- The sum of the coordinates `i n` is the pairing with an element whose coordinates `j n` are all
  -- nonzero.
  let f := Finsupp.linearCombination R ((Set.range i).indicator (1 : N → R)) ∘ₗ t
  have hf (n : ℕ) : s (p.toPerfPair.symm f) (j n) ≠ 0 := by
    rw [← hu, apply_symm_toPerfPair_self, comp_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_eq_single (i n) (fun k hk hkn ↦ ?_) (by simp)]
    · simpa [← hsw] using hj n
    · refine smul_eq_zero_of_right _ (Set.indicator_of_notMem ?_ _)
      rintro ⟨m, rfl⟩
      exact hkn (congrArg i (hne (by rwa [hsw])))
  have hinj : Function.Injective j := fun m n h ↦ hne (by rw [← h]; exact hj m)
  exact Set.infinite_range_of_injective hinj <| (Finset.finite_toSet _).subset <|
    Set.range_subset_iff.2 fun n ↦ Finsupp.mem_support_iff.2 (hf n)

/-- The left module of a perfect pairing between two projective modules is finitely generated. -/
theorem IsPerfPair.finite_left_of_projective (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair]
    [Projective R M] [Projective R N] : Module.Finite R M :=
  finite_right_of_projective p.flip

variable {K : Type*} [Field K] [Module K M] [Module K N]

/-- The left space of a perfect pairing over a field is finite-dimensional. -/
theorem IsPerfPair.finiteDimensional_left {B : M →ₗ[K] N →ₗ[K] K} (h : B.IsPerfPair) :
    Module.Finite K M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup K
  exact finite_left_of_projective B

/-- The right space of a perfect pairing over a field is finite-dimensional. -/
theorem IsPerfPair.finiteDimensional_right {B : M →ₗ[K] N →ₗ[K] K} (h : B.IsPerfPair) :
    Module.Finite K N :=
  h.flip.finiteDimensional_left

/-- A linear map between perfectly paired vector spaces is bijective iff it is injective. -/
theorem bijective_iff_injective_of_isPerfPair (f : M →ₗ[K] N)
    {B : N →ₗ[K] M →ₗ[K] K} (h : B.IsPerfPair) :
    Function.Bijective f ↔ Function.Injective f := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup K
  have := h.finiteDimensional_left
  have := h.finiteDimensional_right
  have hd := (Module.finrank_of_isPerfPair B).symm
  rw [Function.Bijective, ← injective_iff_surjective_of_finrank_eq_finrank hd, and_self]

end LinearMap
