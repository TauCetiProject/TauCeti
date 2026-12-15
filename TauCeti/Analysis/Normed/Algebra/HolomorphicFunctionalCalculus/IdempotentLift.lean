/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.Complex.Germ.Idempotent
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Jacobson.Spectrum

/-!
# Lifting idempotents modulo the Jacobson radical of a Banach algebra

Let `A` be a complex Banach algebra. If `x ∈ A` is idempotent up to a quasinilpotent error, that
is, `x - x ^ 2` has spectrum contained in `{0}`, then the spectrum of `x` lies in `{0, 1}`. The
holomorphic calculus applied to the germ equal to `1` near `1` and to `0` near `0` gives the Riesz
idempotent `p` of the part `{1}` of this spectrum. Since `(1 - e)(1 - z) + e z` is an invertible
germ, where `e` is that germ and `z` the coordinate, `p - x` is a multiple of `x - x ^ 2` and `p`
is a multiple of `x`, by elements commuting with `x`. Hence `p` is an idempotent congruent to `x`
modulo any given left ideal containing `x - x ^ 2`
(`TauCeti.exists_isIdempotentElem_sub_mem_of_spectrum_subset_singleton_zero`).

Every element of the Jacobson radical is quasinilpotent, so idempotents lift along any ring
homomorphism `f : A →+* S` whose kernel lies in the Jacobson radical of `A`, for instance the
quotient map `A →+* A ⧸ Ring.jacobson A`. As over a nil ideal, the lift can be made orthogonal
to a given idempotent, and finite families of orthogonal idempotents, or complete families of
orthogonal idempotents, lift to families of the same kind. These are the Banach-algebra
counterparts of Mathlib's lifting theorems along nil ideals,
`exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent` and
`OrthogonalIdempotents.lift_of_isNilpotent_ker`, whose orthogonalisation `e' ↦ (1 - e₂) e'` and
induction on the size of the family we follow; the polynomial lift used there is replaced by the
holomorphic calculus. Completeness of a lifted family is automatic, because an idempotent in the
Jacobson radical vanishes.

## Main results

* `TauCeti.exists_isIdempotentElem_sub_mem_of_spectrum_subset_singleton_zero`: an element `x`
  with `x - x ^ 2` quasinilpotent is congruent to an idempotent modulo a given left ideal
  containing `x - x ^ 2`.
* `TauCeti.exists_isIdempotentElem_mul_eq_zero_of_ker_le_jacobson` and
  `TauCeti.exists_isIdempotentElem_eq_of_ker_le_jacobson`: idempotents lift along a ring
  homomorphism whose kernel lies in the Jacobson radical, orthogonally to a given idempotent.
* `OrthogonalIdempotents.lift_of_ker_le_jacobson` and
  `CompleteOrthogonalIdempotents.lift_of_ker_le_jacobson`: finite (complete) families of
  orthogonal idempotents lift along such homomorphisms.

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, §2.4.
-/

public section

open Set TopologicalSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

namespace TauCeti

open holomorphicGerms

/-- On a set `s ⊆ {0, 1}`, the germ `e` equal to `1` near `1` and to `0` near `0` is an idempotent
with `e - z` a multiple of `z - z ^ 2` and `e` a multiple of `z`, where `z` is the coordinate:
indeed `(e - z) t = (2e - 1)(z - z ^ 2)` and `e t = e z` for the unit `t = (1 - e)(1 - z) + e z`. -/
private theorem exists_isIdempotentElem_germ {s : Set ℂ} (hs : ∀ μ ∈ s, μ = 0 ∨ μ = 1) :
    ∃ e c d : holomorphicGerms s, IsIdempotentElem e ∧
      e - ofFun id analyticOnNhd_id =
        c * (ofFun id analyticOnNhd_id - ofFun id analyticOnNhd_id ^ 2) ∧
      e = d * ofFun id analyticOnNhd_id := by
  -- The part of `s` at `1` is clopen.
  let K : Clopens s :=
    ⟨{y | (y : ℂ) = 1}, isClosed_eq continuous_subtypeVal continuous_const, by
      convert (isOpen_compl_singleton (x := (0 : ℂ))).preimage continuous_subtypeVal using 1
      ext y
      rcases hs y y.property with h | h <;> simp [h]⟩
  -- Membership in `K` is, by definition, the equation `y = 1`.
  have hK (y : s) : y ∈ K ↔ (y : ℂ) = 1 := Iff.rfl
  set e := indicator K
  set z : holomorphicGerms s := ofFun id analyticOnNhd_id
  have he : e * e = e := isIdempotentElem_indicator K
  have ht : IsUnit ((1 - e) * (1 - z) + e * z) := by
    rw [holomorphicGerms.isUnit_iff]
    intro μ hμ
    simp only [map_add, map_mul, map_sub, map_one, z, eval_ofFun, id]
    by_cases hμK : (⟨μ, hμ⟩ : s) ∈ K
    · have hev : eval μ hμ e = 1 := eval_indicator_of_mem hμK
      have hμ1 : μ = 1 := (hK ⟨μ, hμ⟩).1 hμK
      rw [hev, hμ1]
      norm_num
    · have hev : eval μ hμ e = 0 := eval_indicator_of_notMem hμK
      have hμ0 : μ = 0 := (hs μ hμ).resolve_right (mt (hK ⟨μ, hμ⟩).2 hμK)
      rw [hev, hμ0]
      norm_num
  obtain ⟨t', ht'⟩ := ht.exists_right_inv
  exact ⟨e, (2 * e - 1) * t', e * t', he,
    by linear_combination (z - e) * ht' + (t' * (2 * z - 1)) * he,
    by linear_combination (-e) * ht' + (t' * (2 * z - 1)) * he⟩

/-- **Idempotents lift through a quasinilpotent defect.** If `x - x ^ 2` is quasinilpotent in a
complex Banach algebra, then for a given left ideal `I` containing `x - x ^ 2`, `x` is congruent to
an idempotent `p` modulo `I`, and `p = u * x` for some `u` commuting with `x`. -/
theorem exists_isIdempotentElem_sub_mem_of_spectrum_subset_singleton_zero {I : Ideal A} {x : A}
    (hx : spectrum ℂ (x - x ^ 2) ⊆ {0}) (hxI : x - x ^ 2 ∈ I) :
    ∃ p : A, IsIdempotentElem p ∧ p - x ∈ I ∧ ∃ u : A, Commute u x ∧ p = u * x := by
  -- The spectrum of `x` lies in `{0, 1}`, by polynomial spectral mapping for `X - X ^ 2`.
  have hσ (μ : ℂ) (hμ : μ ∈ spectrum ℂ x) : μ = 0 ∨ μ = 1 := by
    have h := spectrum.subset_polynomial_aeval x (.X - .X ^ 2) ⟨μ, hμ, rfl⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow, map_sub,
      Polynomial.aeval_X, map_pow] at h
    replace h := hx h
    have h' : μ * (1 - μ) = 0 := by linear_combination (mem_singleton_iff.1 h)
    exact (mul_eq_zero.1 h').imp id fun h ↦ (sub_eq_zero.1 h).symm
  -- Push the germ identities forward along the holomorphic calculus at `x`.
  obtain ⟨e, c, d, he, hsub, hmul⟩ := exists_isIdempotentElem_germ hσ
  have hz := holomorphicCalculus_id x
  refine ⟨holomorphicCalculus x e, he.map _, ?_, holomorphicCalculus x d, ?_, ?_⟩
  · have h := congrArg (holomorphicCalculus x) hsub
    rw [map_sub, hz, map_mul, map_sub, map_pow, hz] at h
    exact h ▸ I.mul_mem_left _ hxI
  · simpa only [hz] using (Commute.all d (ofFun id analyticOnNhd_id)).map (holomorphicCalculus x)
  · have h := congrArg (holomorphicCalculus x) hmul
    rwa [map_mul, hz] at h

variable {S : Type*} [Ring S] {f : A →+* S}

/-- Elements idempotent modulo a kernel inside the Jacobson radical lift to idempotents in the
same coset that are left multiples of them. -/
private theorem exists_isIdempotentElem_eq_mul_of_ker_le_jacobson
    (h : RingHom.ker f ≤ Ring.jacobson A) {x : A} (hx : IsIdempotentElem (f x)) :
    ∃ p : A, IsIdempotentElem p ∧ f p = f x ∧ ∃ u : A, p = u * x := by
  have hker : x - x ^ 2 ∈ RingHom.ker f := by
    simp [RingHom.mem_ker, pow_two, hx.eq]
  have hσ : spectrum ℂ (x - x ^ 2) ⊆ {0} :=
    Ring.spectrum_subset_singleton_zero_of_mem_jacobson (h hker)
  obtain ⟨p, hp, hpx, u, -, rfl⟩ :=
    exists_isIdempotentElem_sub_mem_of_spectrum_subset_singleton_zero hσ hker
  exact ⟨u * x, hp, sub_eq_zero.1 (by simpa using hpx), u, rfl⟩

/-- **Orthogonal idempotents lift modulo the Jacobson radical.** Let `f : A →+* S` be a ring
homomorphism from a complex Banach algebra whose kernel lies in the Jacobson radical. An
idempotent `e₁` in the range of `f`, orthogonal to the image of an idempotent `e₂`, lifts to an
idempotent of `A` orthogonal to `e₂`. -/
theorem exists_isIdempotentElem_mul_eq_zero_of_ker_le_jacobson
    (h : RingHom.ker f ≤ Ring.jacobson A) (e₁ : S) (he : e₁ ∈ f.range)
    (he₁ : IsIdempotentElem e₁) (e₂ : A) (he₂ : IsIdempotentElem e₂) (he₁e₂ : e₁ * f e₂ = 0)
    (he₂e₁ : f e₂ * e₁ = 0) :
    ∃ e' : A, IsIdempotentElem e' ∧ f e' = e₁ ∧ e' * e₂ = 0 ∧ e₂ * e' = 0 := by
  obtain ⟨a, rfl⟩ := he
  -- Replace `a` by `b = a - a e₂`, which has the same image and annihilates `e₂` on the right.
  set b := a - a * e₂
  -- `f b = f a - f a * f e₂ = f a`, since `f a * f e₂ = 0`.
  have hb : f b = f a := by rw [map_sub, map_mul, he₁e₂, sub_zero]
  -- `b e₂ = a e₂ - a e₂ e₂ = 0`, since `e₂` is idempotent.
  have hb₂ : b * e₂ = 0 := by rw [sub_mul, mul_assoc, he₂.eq, sub_self]
  obtain ⟨p, hp, hpb, u, rfl⟩ :=
    exists_isIdempotentElem_eq_mul_of_ker_le_jacobson h (x := b) (hb ▸ he₁)
  have hp₂ : u * b * e₂ = 0 := by rw [mul_assoc, hb₂, mul_zero]
  refine ⟨(1 - e₂) * (u * b), ?_, ?_, ?_, ?_⟩
  -- `(1 - e₂) p (1 - e₂) p = (1 - e₂) (p - p e₂) p = (1 - e₂) p p = (1 - e₂) p`, as `p e₂ = 0`.
  · rw [IsIdempotentElem, mul_assoc, ← mul_assoc (u * b), mul_sub, mul_one, hp₂, sub_zero, hp.eq]
  -- `f ((1 - e₂) p) = f a - f e₂ * f a = f a`, as `f p = f b = f a` and `f e₂ * f a = 0`.
  · rw [map_mul, map_sub, map_one, hpb, hb, sub_mul, one_mul, he₂e₁, sub_zero]
  -- `(1 - e₂) p e₂ = 0`, as `p e₂ = 0`.
  · rw [mul_assoc, hp₂, mul_zero]
  -- `e₂ (1 - e₂) p = (e₂ - e₂ e₂) p = 0`, since `e₂` is idempotent.
  · rw [← mul_assoc, mul_sub, mul_one, he₂.eq, sub_self, zero_mul]

/-- **Idempotents lift modulo the Jacobson radical.** An idempotent in the range of a ring
homomorphism from a complex Banach algebra whose kernel lies in the Jacobson radical is the image
of an idempotent. -/
theorem exists_isIdempotentElem_eq_of_ker_le_jacobson (h : RingHom.ker f ≤ Ring.jacobson A)
    (e : S) (he : e ∈ f.range) (he' : IsIdempotentElem e) :
    ∃ e' : A, IsIdempotentElem e' ∧ f e' = e := by
  simpa using exists_isIdempotentElem_mul_eq_zero_of_ker_le_jacobson h e he he' 0 .zero
    (by simp) (by simp)

end TauCeti

open TauCeti

variable {S : Type*} [Ring S] {f : A →+* S}

private theorem OrthogonalIdempotents.lift_of_ker_le_jacobson_aux {n : ℕ} {e : Fin n → S}
    (he : OrthogonalIdempotents e) (h : RingHom.ker f ≤ Ring.jacobson A)
    (he' : ∀ i, e i ∈ f.range) :
    ∃ e' : Fin n → A, OrthogonalIdempotents e' ∧ f ∘ e' = e := by
  induction n with
  | zero => exact ⟨0, ⟨finZeroElim, finZeroElim⟩, funext finZeroElim⟩
  | succ n IH =>
    obtain ⟨e', h₁, h₂⟩ := IH (he.embedding (Fin.succEmb n)) fun i ↦ he' _
    have h₂' (i) : f (e' i) = e i.succ := congr($h₂ i)
    obtain ⟨e₀, h₃, h₄, h₅, h₆⟩ :=
      exists_isIdempotentElem_mul_eq_zero_of_ker_le_jacobson h _ (he' 0) (he.idem 0) _
        h₁.isIdempotentElem_sum (by simp [Finset.mul_sum, h₂', he.mul_eq, eq_comm])
        (by simp [Finset.sum_mul, h₂', he.mul_eq])
    refine ⟨_, (h₁.option _ h₃ h₅ h₆).embedding (finSuccEquiv n).toEmbedding, funext fun i ↦ ?_⟩
    obtain ⟨_ | i, rfl⟩ := (finSuccEquiv n).symm.surjective i <;> simp [*]

/-- **Orthogonal idempotents lift modulo the Jacobson radical.** A finite family of orthogonal
idempotents in the range of a ring homomorphism from a complex Banach algebra whose kernel lies
in the Jacobson radical is the image of a family of orthogonal idempotents. -/
theorem OrthogonalIdempotents.lift_of_ker_le_jacobson {I : Type*} [Finite I] {e : I → S}
    (he : OrthogonalIdempotents e) (h : RingHom.ker f ≤ Ring.jacobson A)
    (he' : ∀ i, e i ∈ f.range) :
    ∃ e' : I → A, OrthogonalIdempotents e' ∧ f ∘ e' = e := by
  cases nonempty_fintype I
  obtain ⟨e', h₁, h₂⟩ :=
    (he.embedding (Fintype.equivFin I).symm.toEmbedding).lift_of_ker_le_jacobson_aux h
      fun _ ↦ he' _
  exact ⟨_, h₁.embedding (Fintype.equivFin I).toEmbedding,
    by ext x; simpa using congr($h₂ (Fintype.equivFin I x))⟩

/-- **Complete orthogonal idempotents lift modulo the Jacobson radical.** A finite complete family
of orthogonal idempotents in the range of a ring homomorphism from a complex Banach algebra whose
kernel lies in the Jacobson radical is the image of a complete family of orthogonal idempotents. -/
theorem CompleteOrthogonalIdempotents.lift_of_ker_le_jacobson {I : Type*} [Fintype I]
    {e : I → S} (he : CompleteOrthogonalIdempotents e) (h : RingHom.ker f ≤ Ring.jacobson A)
    (he' : ∀ i, e i ∈ f.range) :
    ∃ e' : I → A, CompleteOrthogonalIdempotents e' ∧ f ∘ e' = e := by
  obtain ⟨e', h₁, h₂⟩ := he.toOrthogonalIdempotents.lift_of_ker_le_jacobson h he'
  -- `1 - ∑ e'` is an idempotent in the kernel, hence in the radical, hence zero.
  have h₂' (i : I) : f (e' i) = e i := congr_fun h₂ i
  have hker : 1 - ∑ i, e' i ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_one, map_sum]
    simp only [h₂', he.complete, sub_self]
  exact ⟨e', ⟨h₁, (sub_eq_zero.1 (h₁.isIdempotentElem_sum.one_sub.eq_zero_of_mem_jacobson
    (h hker))).symm⟩, h₂⟩
