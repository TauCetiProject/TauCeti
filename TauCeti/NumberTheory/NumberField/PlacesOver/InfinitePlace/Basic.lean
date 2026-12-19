/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.Ramification
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.Normed.Algebra.RealField
import TauCeti.Analysis.Normed.Field.WithAbs
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real

/-!
# Absolute values of a field extension lying over an infinite place

Let `F / K` be a field extension and `v` an infinite place of `K`. Unlike at finite places, where
an absolute value `w : AbsoluteValue F ℝ` lying over a finite place of `K` is in general a
fractional power `FinitePlace.mk 𝔓 ^ (e * f)⁻¹`, an absolute value of `F` lying over `v` is
already the underlying absolute value of a unique infinite place of `F` lying over `v`
(`NumberField.isInfinitePlace_of_liesOver`, `NumberField.existsUnique_infinitePlace_of_liesOver`).
No algebraicity or number-field hypothesis on `F / K` is required: in fact, an absolute value on
`F` lying over an absolute value on `K` is an infinite place of `F` if and only if the base
absolute value is an infinite place of `K` (`NumberField.isInfinitePlace_iff_of_liesOver`).

The proof embeds `ℝ` isometrically into `v.Completion` via
`NumberField.InfinitePlace.Completion.ofReal`, composes with the isometric completion map
`v.Completion →+* w.Completion` (`AbsoluteValue.Completion.norm_map`), and applies the isometric
real Gelfand–Mazur embedding `RingHom.exists_comp_eq_ofRealHom_and_norm_eq` to obtain a complex
embedding of `w.Completion`, whose restriction to `F` realizes `w`.

When `F / K` is algebraic, every infinite place of `K` has an absolute value of `F` lying over it
(`NumberField.nonempty_setOf_liesOver_infinitePlace`); when `F / K` is a finite field extension,
only finitely many do (`NumberField.finite_setOf_liesOver_infinitePlace`), and accordingly only
finitely many infinite places of `F` lie over `v` (`NumberField.InfinitePlace.finite_placesOver`).

The local degree over `K` of an infinite place of `F` is `1` at an unramified place and `2` at a
ramified place (`NumberField.InfinitePlace.localDegree`). It is the degree of the extension of
completions (`NumberField.InfinitePlace.finrank_completion_eq_localDegree`).

## Main definitions

* `NumberField.InfinitePlace.localDegree`: the local degree of an infinite place of `F` over `K`,
  the infinite counterpart of `NumberField.FinitePlace.localDegree`.

## Main results

* `NumberField.isInfinitePlace_of_liesOver`: an absolute value on `F` lying over an infinite place
  of `K` is an infinite place of `F`.
* `NumberField.isInfinitePlace_iff_of_liesOver`: for `w` on `F` lying over `v` on `K`, `w` is an
  infinite place of `F` if and only if `v` is an infinite place of `K`.
* `NumberField.existsUnique_infinitePlace_of_liesOver` and
  `NumberField.liesOver_infinitePlace_iff`: `w` lies over `v : InfinitePlace K` if and only if it
  is `w'.1` for a (unique) `w' : InfinitePlace F` lying over `v`.
* `NumberField.exists_injective_infinitePlace_eq_of_liesOver`: absolute values over distinct
  infinite places of `K` come from distinct infinite places of `F`.
* `NumberField.nonempty_setOf_liesOver_infinitePlace` and
  `NumberField.finite_setOf_liesOver_infinitePlace`: nonemptiness (for algebraic extensions) and
  finiteness (for finite field extensions) of `{w : AbsoluteValue F ℝ | w.LiesOver v.1}`.
* `NumberField.InfinitePlace.finite_placesOver`: in a finite field extension, finitely many
  infinite places lie over `v`.
* `NumberField.InfinitePlace.finrank_completion_eq_localDegree`: the local degree is the degree of
  the extension of completions.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  §1.3.
-/

public section

open AbsoluteValue

namespace NumberField

/-- An absolute value lying over an infinite place is archimedean. -/
theorem not_isNonarchimedean_of_liesOver_infinitePlace {K F : Type*} [Field K] [Semiring F]
    [Algebra K F] [FaithfulSMul K F] (v : InfinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.val] : ¬ IsNonarchimedean w :=
  fun hw ↦ v.not_isNonarchimedean (isNonarchimedean_under_of_liesOver v.val hw)

section Field

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- **Absolute values over an infinite place.** For any field extension `F / K`, an absolute value
on `F` lying over an infinite place of `K` is an infinite place of `F`. -/
theorem isInfinitePlace_of_liesOver (v : InfinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.val] : IsInfinitePlace w := by
  let ι : ℝ →+* w.Completion :=
    (AbsoluteValue.Completion.map v.val w).comp (InfinitePlace.Completion.ofReal v)
  have hι (r : ℝ) : ‖ι r‖ = |r| := by
    simp [ι, AbsoluteValue.Completion.norm_map, InfinitePlace.Completion.norm_ofReal]
  obtain ⟨φ, -, hφ⟩ := ι.exists_comp_eq_ofRealHom_and_norm_eq hι
  refine ⟨φ.comp (algebraMap F w.Completion), AbsoluteValue.ext fun y ↦ ?_⟩
  rw [place_apply, RingHom.comp_apply, hφ, AbsoluteValue.Completion.algebraMap_def,
    WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply,
    AbsoluteValue.Completion.norm_coe, WithAbs.ofAbs_toAbs]

/-- For any field extension `F / K` and absolute values `w` on `F` lying over `v` on `K`, `w` is
an infinite place of `F` if and only if `v` is an infinite place of `K`. -/
theorem isInfinitePlace_iff_of_liesOver (v : AbsoluteValue K ℝ) (w : AbsoluteValue F ℝ)
    [w.LiesOver v] : IsInfinitePlace w ↔ IsInfinitePlace v := by
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.comp (algebraMap K F), AbsoluteValue.ext fun x ↦ ?_⟩
    rw [place_apply, RingHom.comp_apply, ← place_apply,
      ← LiesOver.apply_algebraMap (w := place φ) v]
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp hv
    exact isInfinitePlace_of_liesOver v' w

/-- **Unique infinite place representing a restricted absolute value.** An absolute value `w` on
`F` lying over an infinite place `v` of `K` is the underlying absolute value of a unique infinite
place of `F` lying over `v`. -/
theorem existsUnique_infinitePlace_of_liesOver (v : InfinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.val] :
    ∃! w' : InfinitePlace F, w'.LiesOver v ∧ w'.val = w := by
  obtain ⟨w', rfl⟩ := (isInfinitePlace_iff w).mp (isInfinitePlace_of_liesOver v w)
  exact ⟨w', ⟨inferInstance, rfl⟩, fun u ⟨_, hu⟩ ↦ Subtype.ext hu⟩

/-- An absolute value `w` on `F` lies over an infinite place `v` of `K` if and only if `w` is the
underlying absolute value of an infinite place of `F` lying over `v`. -/
theorem liesOver_infinitePlace_iff {v : InfinitePlace K} {w : AbsoluteValue F ℝ} :
    w.LiesOver v.val ↔ ∃ w' : InfinitePlace F, w'.LiesOver v ∧ w'.val = w := by
  refine ⟨fun _ ↦ (existsUnique_infinitePlace_of_liesOver v w).exists, ?_⟩
  rintro ⟨w', hw', rfl⟩
  exact hw'

/-- Absolute values over distinct infinite places of the base are distinct infinite places of the
extension. This permits comparing products of archimedean local factors without counting an
extension place twice. -/
theorem exists_injective_infinitePlace_eq_of_liesOver
    (S : Set (InfinitePlace K)) (w : S → AbsoluteValue F ℝ)
    (hw : ∀ v, (w v).LiesOver v.val.val) :
    ∃ W : S → InfinitePlace F, Function.Injective W ∧
      ∀ v, (W v).LiesOver v.val ∧ (W v).val = w v := by
  have hclass (v : S) := by
    let := hw v
    exact (existsUnique_infinitePlace_of_liesOver v.val (w v)).exists
  choose W hW heq using hclass
  refine ⟨W, fun v u h ↦ Subtype.ext ?_, fun v ↦ ⟨hW v, heq v⟩⟩
  let := hW v
  let := hW u
  rw [← InfinitePlace.LiesOver.comap_eq (W v) v.val,
    ← InfinitePlace.LiesOver.comap_eq (W u) u.val, h]

variable (F) in
/-- Every infinite place of the base has an absolute value of an algebraic field extension lying
over it. -/
theorem nonempty_setOf_liesOver_infinitePlace [Algebra.IsAlgebraic K F] (v : InfinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.val}.Nonempty := by
  obtain ⟨w', rfl⟩ := InfinitePlace.comap_surjective (K := F) v
  exact ⟨w'.val, InfinitePlace.liesOver_comap w'⟩

variable (F) in
/-- A finite field extension has only finitely many absolute values lying over a given infinite
place of the base field. -/
theorem finite_setOf_liesOver_infinitePlace [Module.Finite K F] (v : InfinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.val}.Finite := by
  let : Algebra K ℂ := v.embedding.toAlgebra
  have : Fintype (F →ₐ[K] ℂ) := minpoly.AlgHom.fintype K F ℂ
  refine (Set.finite_range fun φ : F →ₐ[K] ℂ ↦ (InfinitePlace.mk φ.toRingHom).val).subset
    fun w (hw : w.LiesOver v.val) ↦ ?_
  obtain ⟨u, ⟨_, rfl⟩, -⟩ := existsUnique_infinitePlace_of_liesOver v w
  rcases InfinitePlace.LiesOver.embedding_comp_eq_or_conjugate_embedding_comp_eq u v with h | h
  · exact ⟨{ toRingHom := u.embedding, commutes' := fun x ↦ RingHom.congr_fun h x },
      congrArg Subtype.val (InfinitePlace.mk_embedding u)⟩
  · exact ⟨{ toRingHom := ComplexEmbedding.conjugate u.embedding,
                commutes' := fun x ↦ RingHom.congr_fun h x },
      congrArg Subtype.val ((InfinitePlace.mk_conjugate_eq u.embedding).trans
        (InfinitePlace.mk_embedding u))⟩

/-- In a finite field extension `F / K`, only finitely many infinite places of `F` lie over a
given infinite place `v` of `K`. -/
theorem InfinitePlace.finite_placesOver [Module.Finite K F] (v : InfinitePlace K) :
    (v.placesOver F).Finite :=
  (finite_setOf_liesOver_infinitePlace F v).preimage Subtype.val_injective.injOn

/-- The infinite places of a finite field extension `F / K` above an infinite place `v` of `K`
form a finite type. -/
instance [Module.Finite K F] (v : InfinitePlace K) : Finite (v.placesOver F) :=
  (InfinitePlace.finite_placesOver v).to_subtype

namespace InfinitePlace

open scoped Classical in
variable (K) in
/-- The local degree of an infinite place over `K`: `1` at a place unramified over `K`, and `2` at
a ramified place. -/
noncomputable def localDegree (w : InfinitePlace F) : ℕ :=
  if w.IsUnramified K then 1 else 2

/-- The local degree at a place unramified over `K` is `1`. -/
@[simp]
theorem localDegree_of_isUnramified {w : InfinitePlace F} (h : w.IsUnramified K) :
    w.localDegree K = 1 :=
  ite_eq_left h

/-- The local degree at a place ramified over `K` is `2`. -/
theorem localDegree_of_isRamified {w : InfinitePlace F} (h : w.IsRamified K) :
    w.localDegree K = 2 :=
  ite_eq_right h

/-- Every local degree is positive. -/
theorem localDegree_pos (w : InfinitePlace F) : 0 < w.localDegree K := by
  rcases w.isUnramified_or_isRamified (k := K) with h | h
  · rw [localDegree_of_isUnramified h]; exact Nat.one_pos
  · rw [localDegree_of_isRamified h]; exact Nat.two_pos

/-- The local degree is the degree of the extension of completions. -/
theorem finrank_completion_eq_localDegree (v : InfinitePlace K) (w : InfinitePlace F)
    [w.LiesOver v] [Algebra v.Completion w.Completion]
    [IsScalarTower K v.Completion w.Completion] [ContinuousSMul v.Completion w.Completion] :
    Module.finrank v.Completion w.Completion = w.localDegree K := by
  rcases w.isUnramified_or_isRamified (k := K) with h | h
  · rw [IsUnramified.finrank_eq_one v h, localDegree_of_isUnramified h]
  · rw [IsRamified.finrank_eq_two v h, localDegree_of_isRamified h]

end InfinitePlace

end Field

end NumberField
