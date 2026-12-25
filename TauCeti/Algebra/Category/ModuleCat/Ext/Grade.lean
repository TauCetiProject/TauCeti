/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.RingTheory.Depth.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The grade of a module over a ring

For a left module `M` over a ring `A`, not necessarily commutative, the *grade* of `M` is
`j_A(M) = inf {n | Extⁿ_A(M, A) ≠ 0}`, valued in `ℕ∞`, and equal to `⊤` when every `Extⁿ_A(M, A)`
vanishes, in particular for the zero module (`ModuleCat.grade`). The regular module is
`Shrink.{v} A`, so that `M` may live in any universe `v` in which `A` is small.

Grades are the basic numerical invariant of finitely generated modules over Auslander regular
rings such as Iwasawa algebras of torsion-free compact `p`-adic analytic groups: the canonical
(Gelfand–Kirillov) dimension of a nonzero finitely generated module is the global dimension minus
its grade, and the Cohen–Macaulay condition asks that `Extⁿ_A(M, A)` be nonzero in exactly one
degree.

Over a commutative ring the grade of `M` is Mathlib's Ext-depth `ModuleCat.depth M A`
(`ModuleCat.grade_eq_depth`), and the grade of `A ⧸ I` is `Ideal.depth I A`
(`ModuleCat.grade_quotient_eq_depth`), the classical grade of the ideal `I`. The results below
hold for every ring.

## Main definitions

* `ModuleCat.grade`: the least degree of a nonzero `Ext` into the regular module.

## Main results

* `ModuleCat.grade_eq_iff`: `j_A(M) = n` exactly when `Extⁿ_A(M, A) ≠ 0` and `Extⁱ_A(M, A) = 0`
  for `i < n`.
* `ModuleCat.grade_eq_of_iso`: the grade is invariant under isomorphism.
* `ModuleCat.grade_eq_zero_iff_nontrivial_linearMap`: `j_A(M) = 0` exactly when `M` has a nonzero
  linear form; hence a nonzero projective module has grade zero
  (`ModuleCat.grade_eq_zero_of_projective`).
* `ModuleCat.grade_min_fst_trd_le_snd`, `ModuleCat.grade_min_snd_trd_sub_one_le_fst` and
  `ModuleCat.grade_min_snd_fst_add_one_le_trd`: the inequalities between the grades of the three
  terms of a short exact sequence `0 → L → M → N → 0`, namely
  `min(j(L), j(N)) ≤ j(M)`, `min(j(M), j(N) - 1) ≤ j(L)` and `min(j(M), j(L) + 1) ≤ j(N)`.
* `ModuleCat.grade_quotient_span_singleton_eq_one`: for a regular non-unit `x` of `A`, the
  module `A ⧸ A x` has grade one. For instance, `k = O ⧸ ϖ O` has grade one over a discrete
  valuation ring `O`, and `O⟦T⟧ ⧸ (T)` has grade one over `O⟦T⟧`.

## References

* T. Levasseur, *Some properties of non-commutative regular graded rings*, Glasgow Math. J. 34
  (1992), 277–300, §2 (the grade `j(M)`).
* O. Venjakob, *On the structure theory of the Iwasawa algebra of a p-adic Lie group*, J. Eur.
  Math. Soc. 4 (2002), 271–311, Definition 3.3.
* T. Gee and J. Newton, *Patching and the completed homology of locally symmetric spaces*,
  J. Inst. Math. Jussieu 21 (2022), Appendix A, Definition A.2.
* W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Section 1.2 (the commutative grade).
-/

public section

open CategoryTheory Abelian

universe v u

namespace ModuleCat

variable {A : Type u} [Ring A] [Small.{v} A]

/-- The grade `j_A(M)` of a left module `M` over a ring `A`: the least `n` such that
`Extⁿ_A(M, A)` is nonzero, and `⊤` if there is no such `n`. The regular module is taken to be
`Shrink.{v} A`, so that it lives in the universe of `M`. -/
noncomputable def grade (M : ModuleCat.{v} A) : ℕ∞ :=
  sSup {n : ℕ∞ | ∀ i : ℕ, i < n → Subsingleton (Ext M (of A (Shrink.{v} A)) i)}

/-- Over a commutative ring the grade of `M` is the Ext-depth of the regular module with respect
to `M`. -/
theorem grade_eq_depth {R : Type u} [CommRing R] [Small.{v} R] (M : ModuleCat.{v} R) :
    M.grade = M.depth (of R (Shrink.{v} R)) :=
  (rfl)

/-- Over a commutative ring the grade of `R ⧸ I` is the depth `Ideal.depth I R` of the regular
module along `I`, the classical grade of `I`. -/
theorem grade_quotient_eq_depth {R : Type u} [CommRing R] [Small.{v} R] (I : Ideal R) :
    (of R (Shrink.{v} (R ⧸ I))).grade = I.depth (of R (Shrink.{v} R)) :=
  (rfl)

variable {M N : ModuleCat.{v} A}

/-- A lower bound for the grade is the vanishing of `Ext` into the regular module below it. -/
theorem le_grade_iff {n : ℕ∞} :
    n ≤ M.grade ↔ ∀ i : ℕ, i < n → Subsingleton (Ext M (of A (Shrink.{v} A)) i) := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ le_sSup h⟩
  have hlt : (i : ℕ∞) < M.grade := lt_of_lt_of_le hi h
  by_cases htop : M.grade = ⊤
  · rw [grade, sSup_eq_top] at htop
    obtain ⟨m, hm, him⟩ := htop _ (ENat.natCast_lt_top i)
    exact hm i him
  · have : Nonempty {n : ℕ∞ | ∀ i : ℕ, i < n → Subsingleton (Ext M (of A (Shrink.{v} A)) i)} :=
      ⟨⟨0, by simp⟩⟩
    exact ENat.sSup_mem_of_nonempty_of_lt_top (lt_top_iff_ne_top.2 htop) i hlt

/-- `Ext` into the regular module vanishes below the grade. -/
theorem subsingleton_ext_of_lt_grade {i : ℕ} (h : (i : ℕ∞) < M.grade) :
    Subsingleton (Ext M (of A (Shrink.{v} A)) i) :=
  le_grade_iff.1 le_rfl i h

/-- The grade is at most every degree in which `Ext` into the regular module is nonzero. -/
theorem grade_le_of_nontrivial {i : ℕ} (h : Nontrivial (Ext M (of A (Shrink.{v} A)) i)) :
    M.grade ≤ i :=
  le_of_not_gt fun hi ↦ not_subsingleton_iff_nontrivial.2 h (subsingleton_ext_of_lt_grade hi)

/-- The criterion `le_grade_iff` with any module isomorphic to the regular module as
coefficients. -/
theorem le_grade_iff_of_iso {P : ModuleCat.{v} A} (e : of A (Shrink.{v} A) ≅ P) {n : ℕ∞} :
    n ≤ M.grade ↔ ∀ i : ℕ, i < n → Subsingleton (Ext M P i) :=
  le_grade_iff.trans <| forall₂_congr fun i _ ↦
    ((extFunctorObj M i).mapIso e).addCommGroupIsoToAddEquiv.subsingleton_congr

/-- The grade is `⊤` exactly when `Ext` into the regular module vanishes in every degree. -/
theorem grade_eq_top_iff :
    M.grade = ⊤ ↔ ∀ i : ℕ, Subsingleton (Ext M (of A (Shrink.{v} A)) i) := by
  rw [← top_le_iff, le_grade_iff]
  exact forall_congr' fun i ↦ ⟨fun h ↦ h (ENat.natCast_lt_top i), fun h _ ↦ h⟩

/-- The grade is finite exactly when `Ext` into the regular module is nonzero in some degree. -/
theorem grade_lt_top_iff :
    M.grade < ⊤ ↔ ∃ i : ℕ, Nontrivial (Ext M (of A (Shrink.{v} A)) i) := by
  simp [lt_top_iff_ne_top, grade_eq_top_iff, not_subsingleton_iff_nontrivial]

/-- The grade of `M` is `n` exactly when `Extⁿ_A(M, A)` is the first nonzero `Ext` into the
regular module. -/
theorem grade_eq_iff (n : ℕ) :
    M.grade = n ↔ Nontrivial (Ext M (of A (Shrink.{v} A)) n) ∧
      ∀ i < n, Subsingleton (Ext M (of A (Shrink.{v} A)) i) := by
  refine ⟨fun h ↦ ⟨?_, fun i hi ↦ subsingleton_ext_of_lt_grade (by rw [h]; exact_mod_cast hi)⟩,
    fun ⟨hn, hlt⟩ ↦ le_antisymm (grade_le_of_nontrivial hn) ?_⟩
  · by_contra hn
    have : ((n + 1 : ℕ) : ℕ∞) ≤ M.grade := le_grade_iff.2 fun i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.1 (by exact_mod_cast hi) with hi | rfl
      · exact subsingleton_ext_of_lt_grade (by rw [h]; exact_mod_cast hi)
      · exact not_nontrivial_iff_subsingleton.1 hn
    rw [h] at this
    exact absurd (by exact_mod_cast this : n + 1 ≤ n) (Nat.not_succ_le_self n)
  · exact le_grade_iff.2 fun i hi ↦ hlt i (by exact_mod_cast hi)

/-- `Ext` into the regular module is nonzero in the degree of a finite grade. -/
theorem nontrivial_ext_of_grade_eq {n : ℕ} (h : M.grade = n) :
    Nontrivial (Ext M (of A (Shrink.{v} A)) n) :=
  ((grade_eq_iff n).1 h).1

/-- The zero module has grade `⊤`. -/
@[simp]
theorem grade_eq_top_of_subsingleton (M : ModuleCat.{v} A) [Subsingleton M] : M.grade = ⊤ :=
  grade_eq_top_iff.2 fun i ↦ AddCommGrpCat.subsingleton_of_isZero <|
    (extFunctor i).map_isZero (ModuleCat.isZero_of_subsingleton M).op |>.obj _

/-- Isomorphic modules have the same grade. -/
theorem grade_eq_of_iso (e : M ≅ N) : M.grade = N.grade := by
  refine le_antisymm (le_grade_iff.2 fun i hi ↦ ?_) (le_grade_iff.2 fun i hi ↦ ?_)
  · exact (((extFunctor i).mapIso e.op).app _).addCommGroupIsoToAddEquiv.subsingleton_congr.2
      (subsingleton_ext_of_lt_grade hi)
  · exact (((extFunctor i).mapIso e.op).app _).addCommGroupIsoToAddEquiv.subsingleton_congr.1
      (subsingleton_ext_of_lt_grade hi)

/-- Linearly equivalent modules have the same grade. -/
theorem grade_eq_of_linearEquiv {M N : Type v} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (e : M ≃ₗ[A] N) : (of A M).grade = (of A N).grade :=
  grade_eq_of_iso e.toModuleIso

/-- A module has grade zero exactly when it has a nonzero linear form. -/
theorem grade_eq_zero_iff_nontrivial_linearMap : M.grade = 0 ↔ Nontrivial (M →ₗ[A] A) := by
  have e : Ext M (of A (Shrink.{v} A)) 0 ≃ (M →ₗ[A] A) :=
    Ext.addEquiv₀.toEquiv.trans <| ModuleCat.homAddEquiv.toEquiv.trans <|
      (LinearEquiv.refl A M).arrowCongrAddEquiv (Shrink.linearEquiv A A) |>.toEquiv
  rw [← Nat.cast_zero, grade_eq_iff]
  simp [e.nontrivial_congr]

/-- A nonzero projective module has grade zero. -/
theorem grade_eq_zero_of_projective [Projective M] [Nontrivial M] : M.grade = 0 := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero A hm
  exact grade_eq_zero_iff_nontrivial_linearMap.2 ⟨f, 0, fun h ↦ hf (by simp [h])⟩

/-- The regular module of a nontrivial ring has grade zero. -/
@[simp]
theorem grade_shrink_eq_zero [Nontrivial A] : (of A (Shrink.{v} A)).grade = 0 :=
  grade_eq_zero_of_projective

section ShortExact

variable (S : ShortComplex (ModuleCat.{v} A)) (hS : S.ShortExact)
include hS

/-- The middle term of a short exact sequence has grade at least the minimum of the grades of
the outer terms. -/
theorem grade_min_fst_trd_le_snd : S.X₁.grade ⊓ S.X₃.grade ≤ S.X₂.grade := by
  refine le_grade_iff.2 fun i hi ↦ ?_
  rw [lt_inf_iff] at hi
  have zero₁ := AddCommGrpCat.isZero_of_iff_subsingleton.2 (subsingleton_ext_of_lt_grade hi.1)
  have zero₃ := AddCommGrpCat.isZero_of_iff_subsingleton.2 (subsingleton_ext_of_lt_grade hi.2)
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.contravariant_sequence_exact₂' hS _ i) (zero₃.eq_zero_of_src _) (zero₁.eq_zero_of_tgt _)

/-- The submodule of a short exact sequence has grade at least the minimum of the grade of the
middle term and the grade of the quotient minus one. -/
theorem grade_min_snd_trd_sub_one_le_fst : S.X₂.grade ⊓ (S.X₃.grade - 1) ≤ S.X₁.grade := by
  refine le_grade_iff.2 fun i hi ↦ ?_
  rw [lt_inf_iff] at hi
  have hi₃ : ((i + 1 : ℕ) : ℕ∞) < S.X₃.grade := by simpa using lt_tsub_iff_right.1 hi.2
  have zero₂ := AddCommGrpCat.isZero_of_iff_subsingleton.2 (subsingleton_ext_of_lt_grade hi.1)
  have zero₃ := AddCommGrpCat.isZero_of_iff_subsingleton.2 (subsingleton_ext_of_lt_grade hi₃)
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.contravariant_sequence_exact₁' hS _ i (i + 1) (add_comm _ _))
    (zero₂.eq_zero_of_src _) (zero₃.eq_zero_of_tgt _)

/-- The quotient of a short exact sequence has grade at least the minimum of the grade of the
middle term and the grade of the submodule plus one. -/
theorem grade_min_snd_fst_add_one_le_trd : S.X₂.grade ⊓ (S.X₁.grade + 1) ≤ S.X₃.grade := by
  refine le_grade_iff.2 fun i hi ↦ ?_
  rw [lt_inf_iff] at hi
  have zero₂ := AddCommGrpCat.isZero_of_iff_subsingleton.2 (subsingleton_ext_of_lt_grade hi.1)
  match i, hi with
  | 0, _ =>
    rw [AddCommGrpCat.isZero_iff_subsingleton] at zero₂
    have := hS.epi_g
    exact (Ext.precomp_mk₀_injective_of_epi _ S.g).subsingleton
  | i + 1, hi =>
    have hi₁ : (i : ℕ∞) < S.X₁.grade := by simpa using hi.2
    have zero₁ := AddCommGrpCat.isZero_of_iff_subsingleton.2 (subsingleton_ext_of_lt_grade hi₁)
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      (Ext.contravariant_sequence_exact₃' hS _ i (i + 1) (by omega))
      (zero₁.eq_zero_of_src _) (zero₂.eq_zero_of_tgt _)

end ShortExact

section Regular

/-- For a regular element `x` of `A` that is not a unit, the module `A ⧸ A x` has grade one.
For instance `O ⧸ ϖ O` has grade one over a discrete valuation ring `O` with uniformizer `ϖ`. -/
theorem grade_quotient_span_singleton_eq_one {x : A} (hx : IsRegular x) (hu : ¬IsUnit x) :
    (of A (Shrink.{v} (A ⧸ Submodule.span A {x}))).grade = 1 := by
  let e := Shrink.linearEquiv.{v} A A
  -- The presentation `0 → A → A → A ⧸ A x → 0` by right multiplication by `x`, in universe `v`.
  have hexact : Function.Exact (LinearMap.toSpanSingleton A A x) (Submodule.span A {x}).mkQ := by
    rw [LinearMap.span_singleton_eq_range]
    exact LinearMap.exact_map_mkQ_range _
  let S := shortComplexOfConj e e (Shrink.linearEquiv.{v} A (A ⧸ Submodule.span A {x}))
    (LinearMap.toSpanSingleton A A x) (Submodule.span A {x}).mkQ hexact.linearMap_comp_eq_zero
  have hS : S.ShortExact := shortComplexOfConj_shortExact _ _ _ _ _ hexact
    (fun _ _ h ↦ hx.right h) (Submodule.mkQ_surjective _)
  have : Projective S.X₂ := inferInstanceAs (Projective (of A (Shrink.{v} A)))
  rw [← Nat.cast_one, grade_eq_iff]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · -- If `Ext¹(A ⧸ A x, A)` vanished, the identity of `A` would factor through right
    -- multiplication by `x` as `g ∘ (· * x) = id`; then `z = g 1` satisfies `x * z = g x = 1`,
    -- and `x` would be a unit since it is left regular.
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS (of A (Shrink.{v} A))
      (Ext.mk₀ (𝟙 _)) (add_zero 1) (Subsingleton.elim _ _)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀] at hy
    have hg := congrArg (fun f ↦ e (f.hom (e.symm 1))) ((Ext.mk₀_bijective _ _).1 hy)
    simp only [S, hom_comp, hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.toSpanSingleton_apply, one_smul, hom_id,
      LinearMap.id_coe, id_eq] at hg
    have hxz : x * e (g.hom (e.symm 1)) = 1 := by
      rw [← smul_eq_mul, ← map_smul e, ← g.hom.map_smul, ← map_smul e.symm, smul_eq_mul, mul_one,
        hg]
    have hzx : e (g.hom (e.symm 1)) * x = 1 := hx.left (show x * (_ * x) = x * 1 by
      rw [← mul_assoc, hxz, one_mul, mul_one])
    exact hu ⟨⟨x, _, hxz, hzx⟩, rfl⟩
  · -- A linear form `φ` on `A ⧸ A x` has `x * φ 1 = φ x = 0`, so `φ 1 = 0` as `x` is left regular.
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    have : Subsingleton (A ⧸ Submodule.span A {x} →ₗ[A] A) := by
      refine ⟨fun φ ψ ↦ ?_⟩
      suffices h : ∀ φ : A ⧸ Submodule.span A {x} →ₗ[A] A, φ = 0 by rw [h φ, h ψ]
      intro φ
      have h₁ : x * φ (Submodule.Quotient.mk 1) = x * 0 := by
        rw [mul_zero, ← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul,
          mul_one, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self x),
          map_zero]
      ext
      simp [hx.left h₁]
    exact (Ext.addEquiv₀.toEquiv.trans <| ModuleCat.homAddEquiv.toEquiv.trans <|
      ((Shrink.linearEquiv A (A ⧸ Submodule.span A {x})).arrowCongrAddEquiv e).toEquiv).subsingleton

end Regular

end ModuleCat
