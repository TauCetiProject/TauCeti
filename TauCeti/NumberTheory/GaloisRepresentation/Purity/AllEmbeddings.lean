/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Purity
public import TauCeti.NumberTheory.WeilNumber.AllEmbeddings
public import TauCeti.NumberTheory.WeilNumber.Embedding

import Mathlib.RingTheory.Algebraic.Cardinality
import TauCeti.FieldTheory.IsAlgClosed.Embedding

/-!
# Purity at every complex embedding and at a chosen one

Let `ρ` be a finite-dimensional representation over a field `E` of characteristic zero, with
inertia subgroups `I v`, Frobenius elements `F v` and residue sizes `q v > 1` at the places `v`
outside a set `T`. Purity of weight `w ∈ ℤ` outside `T` asks that every Frobenius eigenvalue be a
Weil `q v`-number of weight `w`: algebraic over `ℚ`, with every complex conjugate of absolute value
`q v ^ (w / 2)`. For a field embedding `ι : E → ℂ`, `ι`-purity of weight `w` asks only that the
complex roots of `ι (det (X - ρ (F v)))` have absolute value `q v ^ (w / 2)`.

Purity implies `ι`-purity for every `ι`, and this file proves the converse: when `#E ≤ 𝔠`, a
representation that is `ι`-pure of weight `w` for every embedding `ι : E → ℂ` is pure of weight
`w`. For `E` algebraically closed with `#E = 𝔠`, such as `AlgebraicClosure ℚ_[ℓ]`, it is enough to
test the field isomorphisms `ι : E ≃ ℂ`; this is how Deligne passes from his `ι`-weights to
weights. The converse includes the algebraicity of the Frobenius eigenvalues, which is not
assumed. For a coefficient field algebraic over `ℚ` the cardinality condition holds automatically;
for a number field `E` the test then runs over its finitely many embeddings `σ : E → ℂ`, each
applied to the Frobenius polynomials.

When the Frobenius polynomials are rational, for instance when they are integral, a single
embedding suffices: the complex roots of a rational polynomial already contain all the conjugates
of each of its roots. Without rationality a single embedding does not suffice, even at weight `0`.
The file closes with the line over `ℂ` on which Frobenius acts by a root `α` of the irreducible
quartic `X⁴ - X³ - X² - X + 1` with `|α| = 1`: it is `ι`-pure of weight `0` for the identity of
`ℂ`, it is pure of no weight because another conjugate of `α` is a real number greater than `1`,
and so some field automorphism `ι` of `ℂ` makes it fail to be `ι`-pure of weight `0`.

## Main results

* `Representation.isPureOutside_iff_forall_isIotaPureOutside`: for `#E ≤ 𝔠`, purity of weight `w`
  outside `T` is `ι`-purity of weight `w` outside `T` for every `ι : E →+* ℂ`.
* `Representation.isPureOutside_iff_forall_isIotaPureOutside_of_isAlgebraic`: the same for a
  coefficient field algebraic over `ℚ`.
* `Representation.isPureOutside_iff_forall_ringEquiv_isIotaPureOutside`: for `E` algebraically
  closed with `#E = 𝔠`, it is enough to test the isomorphisms `ι : E ≃+* ℂ`.
* `Representation.isPureOutside_iff_isIotaPureOutside_of_forall_mem_lifts`: when the Frobenius
  polynomials outside `T` are rational, purity is `ι`-purity for any single `ι`.
* `Representation.HasIntegralCharpolyOutside.isPureOutside_iff_isIotaPureOutside`: in particular
  this holds for a representation with integral characteristic polynomials outside `T`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, (1.2.6) and
  Remarque (1.2.11).
-/

public section

open Cardinal Polynomial TauCeti

namespace Representation

variable {E G V κ : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] {ρ : Representation E G V} {I : κ → Subgroup G} {F : κ → G}
  {q : κ → ℕ} {T : Set κ} {w : ℤ}

/-- If `ρ` is `ι.comp (algebraMap E Ω)`-pure of weight `r` outside `T`, then `ι` sends every
characteristic root in `Ω` of a Frobenius element outside `T` to a complex number of absolute value
`q v ^ (r / 2)`. -/
private theorem IsIotaPureOutside.norm_apply_eq_of_mem_aroots {Ω : Type*} [Field Ω]
    [Algebra E Ω] {ι : Ω →+* ℂ} {r : ℝ}
    (h : ρ.IsIotaPureOutside (ι.comp (algebraMap E Ω)) I F q T r) {v : κ} (hv : v ∉ T) {α : Ω}
    (hα : α ∈ (ρ (F v)).charpoly.aroots Ω) : ‖ι α‖ = (q v : ℝ) ^ (r / 2) := by
  refine h.norm_eq v hv (ι α) ((mem_roots_map (ρ (F v)).charpoly_monic.ne_zero).mpr ?_)
  rw [← hom_eval₂, ← aeval_def, (mem_aroots.mp hα).2, map_zero]

variable [Algebra ℚ E]

/-- Let `E` be a field of characteristic zero with `#E ≤ 𝔠`, such as a finite extension of
`ℚ_[ℓ]` or `AlgebraicClosure ℚ_[ℓ]`, and suppose that the residue sizes outside `T` exceed `1`.
A representation over `E` is pure of weight `w` outside `T` if and only if it is `ι`-pure of
weight `w` outside `T` for every field embedding `ι : E →+* ℂ`. -/
theorem isPureOutside_iff_forall_isIotaPureOutside (hE : #E ≤ 𝔠) (hq : ∀ v ∉ T, 1 < q v) :
    ρ.IsPureOutside I F q T w ↔ ∀ ι : E →+* ℂ, ρ.IsIotaPureOutside ι I F q T w := by
  refine ⟨fun h ι ↦ h.isIotaPureOutside ι, fun h ↦ ⟨?_, fun v hv α hα ↦ ?_⟩⟩
  · -- Some embedding `E →+* ℂ` exists, extending the one of `ℚ`.
    obtain ⟨ι, -, -⟩ := IsAlgClosed.exists_ringHom_extend_of_cardinal_le
      (by rw [mk_complex]; exact aleph0_lt_continuum) (algebraMap ℚ E).injective
      (algebraMap ℚ ℂ).injective (by simpa using hE)
    exact (h ι).isUnramifiedOutside
  · have hΩ : #(AlgebraicClosure E) ≤ 𝔠 :=
      (Algebra.IsAlgebraic.cardinalMk_le_max E _).trans (max_le hE aleph0_le_continuum)
    refine (isWeilNumber_iff_forall_norm_apply_eq_of_cardinalMk_le hΩ).mpr
      ⟨by exact_mod_cast hq v hv, fun ι ↦ ?_⟩
    exact_mod_cast (h _).norm_apply_eq_of_mem_aroots hv hα

/-- Let `E` be a field algebraic over `ℚ`, such as a number field, and suppose that the residue
sizes outside `T` exceed `1`. A representation over `E` is pure of weight `w` outside `T` if and
only if, for every field embedding `σ : E →+* ℂ`, it is `σ`-pure of weight `w` outside `T`: the
complex roots of the images under `σ` of its Frobenius polynomials have absolute value
`q v ^ (w / 2)`. -/
theorem isPureOutside_iff_forall_isIotaPureOutside_of_isAlgebraic [Algebra.IsAlgebraic ℚ E]
    (hq : ∀ v ∉ T, 1 < q v) :
    ρ.IsPureOutside I F q T w ↔ ∀ σ : E →+* ℂ, ρ.IsIotaPureOutside σ I F q T w := by
  refine isPureOutside_iff_forall_isIotaPureOutside ?_ hq
  have := Algebra.IsAlgebraic.lift_cardinalMk_le_max ℚ E
  simp only [Cardinal.mkRat, lift_aleph0, max_self, lift_le_aleph0] at this
  exact this.trans aleph0_le_continuum

/-- Let `E` be an algebraically closed field of characteristic zero with `#E = 𝔠`, such as
`AlgebraicClosure ℚ_[ℓ]`, and suppose that the residue sizes outside `T` exceed `1`. A
representation over `E` is pure of weight `w` outside `T` if and only if it is `ι`-pure of weight
`w` outside `T` for every field isomorphism `ι : E ≃+* ℂ`. -/
theorem isPureOutside_iff_forall_ringEquiv_isIotaPureOutside [IsAlgClosed E] (hE : #E = 𝔠)
    (hq : ∀ v ∉ T, 1 < q v) :
    ρ.IsPureOutside I F q T w ↔ ∀ ι : E ≃+* ℂ, ρ.IsIotaPureOutside (ι : E →+* ℂ) I F q T w := by
  refine ⟨fun h ι ↦ h.isIotaPureOutside ι, fun h ↦
    (isPureOutside_iff_forall_mem_aroots E).mpr ⟨?_, fun v hv α hα ↦ ?_⟩⟩
  · -- Some isomorphism `E ≃+* ℂ` exists, extending the embeddings of `ℚ`.
    obtain ⟨ι, -⟩ := IsAlgClosed.exists_ringEquiv_extend
      (by rw [hE]; exact aleph0_lt_continuum) (by simp [hE])
      (algebraMap ℚ E) (algebraMap ℚ ℂ) (algebraMap ℚ E).injective (algebraMap ℚ ℂ).injective
    exact (h ι).isUnramifiedOutside
  · refine (isWeilNumber_iff_forall_norm_ringEquiv_eq hE).mpr
      ⟨by exact_mod_cast hq v hv, fun ι ↦ ?_⟩
    have h' : ρ.IsIotaPureOutside ((ι : E →+* ℂ).comp (algebraMap E E)) I F q T w := by
      simpa using h ι
    exact_mod_cast h'.norm_apply_eq_of_mem_aroots hv hα

/-- Suppose that the residue sizes outside `T` exceed `1` and that the characteristic polynomials
of the Frobenius elements outside `T` are rational. Then a representation is pure of weight `w`
outside `T` if and only if it is `ι`-pure of weight `w` outside `T` for one, or equivalently every,
field embedding `ι : E →+* ℂ`. -/
theorem isPureOutside_iff_isIotaPureOutside_of_forall_mem_lifts (hq : ∀ v ∉ T, 1 < q v)
    (hP : ∀ v ∉ T, (ρ (F v)).charpoly ∈ lifts (algebraMap ℚ E)) (ι : E →+* ℂ) :
    ρ.IsPureOutside I F q T w ↔ ρ.IsIotaPureOutside ι I F q T w := by
  rw [isPureOutside_iff, isIotaPureOutside_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun v hv ↦ ?_
  obtain ⟨P, hP⟩ := (mem_lifts _).mp (hP v hv)
  have hι : ι.comp (algebraMap ℚ E) = algebraMap ℚ ℂ := Subsingleton.elim _ _
  rw [← hP, aroots_map, Polynomial.map_map, hι, ← aroots_def]
  exact forall_isWeilNumber_mem_aroots_iff_of_rat (K := AlgebraicClosure E) (q := (q v : ℝ))
    (by exact_mod_cast hq v hv) P

/-- Suppose that the residue sizes outside `T` exceed `1`. A representation with integral
characteristic polynomials outside `T` is pure of weight `w` outside `T` if and only if it is
`ι`-pure of weight `w` outside `T` for one, or equivalently every, field embedding
`ι : E →+* ℂ`. -/
theorem HasIntegralCharpolyOutside.isPureOutside_iff_isIotaPureOutside
    (h : ρ.HasIntegralCharpolyOutside I F T) (hq : ∀ v ∉ T, 1 < q v) (ι : E →+* ℂ) :
    ρ.IsPureOutside I F q T w ↔ ρ.IsIotaPureOutside ι I F q T w := by
  refine isPureOutside_iff_isIotaPureOutside_of_forall_mem_lifts hq (fun v hv ↦ ?_) ι
  obtain ⟨P, hP⟩ := (mem_lifts _).mp (h.charpoly_mem_lifts v hv)
  refine (mem_lifts _).mpr ⟨P.map (Int.castRingHom ℚ), ?_⟩
  rw [Polynomial.map_map, ← hP, Subsingleton.elim ((algebraMap ℚ E).comp _) (algebraMap ℤ E)]

/-! ### A line pure at one embedding and impure at another

Let `u ∈ ℂˣ` be a root of the irreducible quartic `X⁴ - X³ - X² - X + 1` with `|u| = 1`; such
roots exist (see `TauCeti.NumberTheory.WeilNumber.Embedding`). On the line over `ℂ` on which
Frobenius acts by `u`, with trivial inertia and residue size `2` at a single place, the identity
embedding of `ℂ` sees weight `0`, but `u` is not a Weil number, so the line is pure of no weight.
By `Representation.isPureOutside_iff_forall_ringEquiv_isIotaPureOutside`, some automorphism `ι` of
`ℂ` sees a weight different from `0`. -/

example (u : ℂˣ) (hu : (u : ℂ) ^ 4 - (u : ℂ) ^ 3 - (u : ℂ) ^ 2 - (u : ℂ) + 1 = 0)
    (hu₁ : ‖(u : ℂ)‖ = 1) :
    (ofLinearCharacter (MonoidHom.id ℂˣ)).IsIotaPureOutside (RingHom.id ℂ) (fun _ : Unit ↦ ⊥)
        (fun _ ↦ u) (fun _ ↦ 2) ∅ 0 ∧
      (∀ w : ℤ, ¬(ofLinearCharacter (MonoidHom.id ℂˣ)).IsPureOutside (fun _ : Unit ↦ ⊥)
        (fun _ ↦ u) (fun _ ↦ 2) ∅ w) ∧
      ∃ ι : ℂ ≃+* ℂ, ¬(ofLinearCharacter (MonoidHom.id ℂˣ)).IsIotaPureOutside (ι : ℂ →+* ℂ)
        (fun _ : Unit ↦ ⊥) (fun _ ↦ u) (fun _ ↦ 2) ∅ 0 := by
  have hpure (w : ℤ) : ¬(ofLinearCharacter (MonoidHom.id ℂˣ)).IsPureOutside (fun _ : Unit ↦ ⊥)
      (fun _ ↦ u) (fun _ ↦ 2) ∅ w := by
    rw [isPureOutside_ofLinearCharacter_iff]
    rintro ⟨-, h⟩
    exact not_isWeilNumber_of_aeval_X_pow_four_sub_X_pow_three_sub_X_sq_sub_X_add_one_eq_zero
      (by simpa using hu) (h () (Set.notMem_empty _))
  refine ⟨(isIotaPureOutside_ofLinearCharacter_iff _).mpr ⟨by simp, fun _ _ ↦ by simpa⟩,
    hpure, ?_⟩
  by_contra! h
  exact hpure 0 ((isPureOutside_iff_forall_ringEquiv_isIotaPureOutside Cardinal.mk_complex
    (fun _ _ ↦ one_lt_two)).mpr (by simpa using h))

end Representation
