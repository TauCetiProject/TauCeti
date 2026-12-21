/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Galois.Orbit
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Trace.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Finsum
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.NumberTheory.ModularForms.QExpansion.Sum
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Trace forms of newforms and the separation of Galois orbits

Let `f` be a newform of level `N ≥ 1` and weight `k`. Its coefficient field
`K_f = ℚ(aₙ(f) : n ≥ 1)` is a number field (`TauCeti.numberField_CoefficientField`), and every
embedding `φ : K_f → ℂ` is realized by a unique newform `f^φ` of the same level and weight with
`aₙ(f^φ) = φ(aₙ(f))` for `n ≥ 1`, its Galois conjugate (`HeckeRing.GL2.Newform.galoisConjugate`,
in `Newforms/Embedding/Realization.lean`).
The **trace form** of `f` is the cusp form `∑_φ f^φ`, the sum over the `[K_f : ℚ]` embeddings
(`HeckeRing.GL2.Newform.traceForm_eq_sum`), whose conjugates `f^φ` are distinct
(`HeckeRing.GL2.Newform.galoisConjugate_injective`). Its `n`-th coefficient is
`∑_φ φ(aₙ(f)) = Tr_{K_f/ℚ}(aₙ(f))`. As `aₙ(f)` is an algebraic integer, this is a rational
integer, fixed by every automorphism of `ℂ`; the first coefficient is `[K_f : ℚ]`. The newforms
`f^φ` make up the Galois orbit of `f`, each once, so the trace form is the sum `∑_{g ∈ O} g` of the
members of the Galois orbit `O` of `f` (Diamond–Shurman §6.5;
`HeckeRing.GL2.Newform.traceForm_eq_finsum_orbit`). So it depends only on the orbit: conjugate
newforms have the same trace form (`HeckeRing.GL2.Newform.traceForm_galoisConjugate`), the trace
form `orbitTraceForm O` of an orbit is that of each of its members, and the sum of the members of
a union of distinct orbits is the sum of their trace forms. Its first coefficient counts the
newforms in those orbits.

Since the newforms are linearly independent, a sum of newforms determines the multiset of its
summands (`HeckeRing.GL2.Newform.injective_multiset_sum_toCuspForm`), so the trace form of `f`
determines the conjugates of `f`: newforms with the same trace form are Galois conjugate. By the
Sturm bound (`CuspForm.eq_of_sturm_bound_SL2Z`), for `N ≠ 0` a cusp form of weight `k` on `Γ₁(N)`
is determined by its coefficients `a₁, …, a_B`, where
`B = TauCeti.sturmBound N k = max 0 ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`. Hence newforms whose trace
forms agree in `a₁, …, a_B` are Galois conjugate: distinct Galois orbits have distinct trace
vectors `(a₁, …, a_B)` (`HeckeRing.GL2.Newform.eq_of_forall_qExpansion_coeff_orbitTraceForm_eq`).
In fact these vectors are linearly independent over `ℂ`. The coefficient of each newform in a
linear combination of orbit trace forms is the scalar attached to its orbit. This proves linear
independence of the forms, which the injective map to the first `B` coefficients preserves.
The separation result also holds for any two finite sets of newforms, such as unions of orbits
(`HeckeRing.GL2.Newform.eq_of_forall_qExpansion_coeff_sum_eq`). As integers, these coefficients
make up the trace vector of `f` (`HeckeRing.GL2.Newform.traceVector`), ordered lexicographically:
it is the same for Galois conjugates and separates the Galois orbits
(`HeckeRing.GL2.Newform.traceVector_eq_traceVector_iff`), and its first entry is the degree
`[K_f : ℚ]`.

## Main definitions

* `HeckeRing.GL2.Newform.traceForm f`: the trace form `∑_φ f^φ` of `f`
  (`HeckeRing.GL2.Newform.traceForm_eq_sum`).
* `HeckeRing.GL2.Newform.traceCoeff f n`: the coefficient `aₙ` of the trace form of `f`, as an
  integer.
* `HeckeRing.GL2.Newform.traceVector f`: the trace vector `(a₁, …, a_B)` of `f`, the integers
  `HeckeRing.GL2.Newform.traceCoeff f n` for `1 ≤ n ≤ B`, compared lexicographically.
* `HeckeRing.GL2.Newform.orbitTraceForm O`: the trace form `∑_{g ∈ O} g` of a Galois orbit `O`.

## Main results

* `HeckeRing.GL2.Newform.qExpansion_coeff_traceForm`: the coefficient `aₙ` of the trace form of
  `f` is `Tr_{K_f/ℚ}(aₙ(f))` for `n ≥ 1`.
* `HeckeRing.GL2.Newform.exists_intCast_eq_qExpansion_coeff_traceForm`: these coefficients are
  integers.
* `HeckeRing.GL2.Newform.qExpansion_coeff_one_traceForm`: the first coefficient is `[K_f : ℚ]`.
* `HeckeRing.GL2.Newform.traceForm_galoisConjugate`: conjugate newforms have the same trace form.
* `HeckeRing.GL2.Newform.exists_galoisConjugate_eq_of_traceForm_eq`: newforms with the same trace
  form are Galois conjugate.
* `HeckeRing.GL2.Newform.exists_galoisConjugate_eq_of_forall_qExpansion_coeff_traceForm_eq`:
  **orbit separation**: if the trace forms of `f` and `g` agree in `a₁, …, a_B`, then `g` is a
  Galois conjugate of `f`.
* `HeckeRing.GL2.Newform.traceForm_eq_finsum_orbit`: the trace form of `f` is the sum over the
  Galois orbit of `f`.
* `HeckeRing.GL2.Newform.traceForm_smul`, `HeckeRing.GL2.Newform.traceForm_eq_traceForm_iff`:
  conjugate newforms have the same trace form, and only they do.
* `HeckeRing.GL2.Newform.traceVector_eq_traceVector_iff`: two newforms have the same trace
  vector exactly when they are Galois conjugate.
* `HeckeRing.GL2.Newform.orbitTraceForm_mk`: **independence of the representative**, the trace
  form of the orbit of `f` is the trace form of `f`.
* `HeckeRing.GL2.Newform.linearIndependent_orbitTraceForm`: the orbit trace forms are linearly
  independent over `ℂ`.
* `HeckeRing.GL2.Newform.linearIndependent_qExpansion_coeff_orbitTraceForm`: the coefficient
  vectors `(a₁, …, a_B)` of the orbit trace forms are linearly independent over `ℂ`.
* `HeckeRing.GL2.Newform.finsum_mem_biUnion_orbit`: **additivity**, the sum of the members of a
  union of distinct orbits is the sum of their trace forms.
* `HeckeRing.GL2.Newform.qExpansion_coeff_one_orbitTraceForm`: the first coefficient is the
  size of the orbit. For a finite sum,
  `HeckeRing.GL2.Newform.qExpansion_coeff_one_sum_orbitTraceForm`
  adds these sizes.
* `HeckeRing.GL2.Newform.eq_of_forall_qExpansion_coeff_orbitTraceForm_eq`: distinct Galois orbits
  have distinct trace vectors `(a₁, …, a_B)`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §§5.8, 6.5.
* J. Sturm, *On the congruence of modular forms*, in *Number theory (New York, 1984–1985)*,
  Lecture Notes in Math. 1240, Springer, 1987, 275–280.
* A. J. Best, J. Bober, A. R. Booker, E. Costa, J. E. Cremona, M. Derickx, M. Lee,
  D. Lowry-Duda, D. Roe, A. V. Sutherland, J. Voight, *Computing classical modular forms*, in
  *Arithmetic Geometry, Number Theory, and Computation*, Simons Symp., Springer, 2021, 131–213,
  §4.5 (the trace form) and §8.6 (trace forms and the Sturm bound).
-/

public section

noncomputable section

open Matrix.SpecialLinearGroup UpperHalfPlane TauCeti Module CongruenceSubgroup

open scoped MatrixGroups

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Trace forms -/

/-- The **trace form** of a newform `f`: the sum `∑_φ f^φ` of its conjugates by the embeddings `φ`
of its coefficient field into `ℂ`. Its coefficients are the traces `Tr_{K_f/ℚ}(aₙ(f))`
(`qExpansion_coeff_traceForm`). -/
def traceForm (f : Newform N k) : CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  ∑ φ : CoefficientField f →ₐ[ℚ] ℂ, (f.galoisConjugate φ).toCuspForm

/-- The trace form of `f` is the sum `∑_φ f^φ` of the conjugates of `f` by the embeddings `φ` of
its coefficient field into `ℂ`. -/
theorem traceForm_eq_sum (f : Newform N k) :
    f.traceForm = ∑ φ : CoefficientField f →ₐ[ℚ] ℂ, (f.galoisConjugate φ).toCuspForm :=
  (rfl)

/-- The trace form lies in the new subspace. -/
theorem traceForm_mem_cuspFormsNew (f : Newform N k) : f.traceForm ∈ cuspFormsNew N k :=
  f.traceForm_eq_sum ▸ Submodule.sum_mem _ fun φ _ ↦ (f.galoisConjugate φ).isNew

/-- **The coefficients of the trace form are traces**: for `n ≥ 1` the coefficient `aₙ` of the
trace form of `f` is `Tr_{K_f/ℚ}(aₙ(f))`. -/
theorem qExpansion_coeff_traceForm (f : Newform N k) (n : ℕ+) :
    (qExpansion 1 f.traceForm).coeff n = algebraMap ℚ ℂ (Algebra.trace ℚ (CoefficientField f)
      ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩) := by
  rw [trace_eq_sum_embeddings ℂ, traceForm_eq_sum,
    CuspForm.qExpansion_coeff_sum one_pos (one_mem_strictPeriods_Gamma1_map N)]
  exact Finset.sum_congr rfl fun φ _ ↦ f.qExpansion_coeff_galoisConjugate φ n

/-- **The trace form has integer coefficients.** -/
theorem exists_intCast_eq_qExpansion_coeff_traceForm (f : Newform N k) (n : ℕ) :
    ∃ m : ℤ, (m : ℂ) = (qExpansion 1 f.traceForm).coeff n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨0, by
      simpa using (CuspFormClass.qExpansion_coeff_zero f.traceForm one_pos
        (one_mem_strictPeriods_Gamma1_map N)).symm⟩
  lift n to ℕ+ using hn
  have hint : IsIntegral ℤ (⟨_, coeff_mem_CoefficientField f n⟩ : CoefficientField f) :=
    isIntegral_algebraMap_iff.mp (f.isIntegral_qExpansion_coeff n)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (R := ℤ) (L := ℚ) hint)
  refine ⟨m, ?_⟩
  rw [qExpansion_coeff_traceForm, ← hm]
  simp

/-- The coefficients of the trace form are fixed by every ring endomorphism of `ℂ`, in particular
by every automorphism. -/
@[simp]
theorem map_qExpansion_coeff_traceForm (f : Newform N k) (σ : ℂ →+* ℂ) (n : ℕ) :
    σ ((qExpansion 1 f.traceForm).coeff n) = (qExpansion 1 f.traceForm).coeff n := by
  obtain ⟨m, hm⟩ := f.exists_intCast_eq_qExpansion_coeff_traceForm n
  rw [← hm, map_intCast]

/-- **The first coefficient of the trace form is the degree `[K_f : ℚ]`**: the trace form is a sum
of newforms indexed by the `[K_f : ℚ]` embeddings of `K_f` (`AlgHom.card`). -/
@[simp]
theorem qExpansion_coeff_one_traceForm (f : Newform N k) :
    (qExpansion 1 f.traceForm).coeff 1 = finrank ℚ (CoefficientField f) := by
  rw [traceForm_eq_sum, qExpansion_coeff_one_sum_toCuspForm, Finset.card_univ, AlgHom.card]

/-- A newform with rational coefficients is its own trace form: its coefficient field has the one
embedding `(CoefficientField f).val` into `ℂ`. -/
theorem traceForm_eq_toCuspForm_of_finrank_eq_one (f : Newform N k)
    (h : finrank ℚ (CoefficientField f) = 1) : f.traceForm = f.toCuspForm := by
  have : Subsingleton (CoefficientField f →ₐ[ℚ] ℂ) := Fintype.card_le_one_iff_subsingleton.mp
    ((AlgHom.card ℚ (CoefficientField f) ℂ).trans h).le
  rw [traceForm_eq_sum, Fintype.sum_subsingleton _ (CoefficientField f).val,
    galoisConjugate_val]

/-- **Conjugate newforms have the same trace form**: `φ` identifies `K_f` with the coefficient
field `φ(K_f)` of `f^φ` (`CoefficientField_galoisConjugate`), so the embeddings `ψ` of the latter
are those of `K_f` composed with `φ⁻¹`, and the conjugate of `f^φ` by `ψ` is the conjugate of `f`
by `ψ ∘ φ`. -/
@[simp]
theorem traceForm_galoisConjugate (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ) :
    (f.galoisConjugate φ).traceForm = f.traceForm := by
  -- `φ`, as an isomorphism of `K_f` onto the coefficient field `φ(K_f)` of `f^φ`
  let e : CoefficientField f ≃ₐ[ℚ] CoefficientField (f.galoisConjugate φ) :=
    φ.equivFieldRange.trans
      (IntermediateField.equivOfEq (f.CoefficientField_galoisConjugate φ).symm)
  have he (n : ℕ+) : e ⟨_, coeff_mem_CoefficientField f n⟩ =
      ⟨_, coeff_mem_CoefficientField (f.galoisConjugate φ) n⟩ :=
    Subtype.ext (f.qExpansion_coeff_galoisConjugate φ n).symm
  rw [traceForm_eq_sum, traceForm_eq_sum]
  refine Fintype.sum_equiv (e.symm.arrowCongr AlgEquiv.refl) _ _ fun ψ ↦
    congrArg (fun g : Newform N k ↦ g.toCuspForm) (galoisConjugate_eq_iff.mpr fun n ↦ ?_)
  simp [he]

/-! ### Separation -/

/-- **Newforms with the same trace form are Galois conjugate.** -/
theorem exists_galoisConjugate_eq_of_traceForm_eq {f g : Newform N k}
    (h : f.traceForm = g.traceForm) : ∃ φ, f.galoisConjugate φ = g := by
  have hm : Finset.univ.val.map f.galoisConjugate = Finset.univ.val.map g.galoisConjugate :=
    injective_multiset_sum_toCuspForm (by simpa [traceForm_eq_sum, Multiset.map_map] using h)
  have hg : g ∈ Finset.univ.val.map g.galoisConjugate :=
    Multiset.mem_map.mpr ⟨_, Finset.mem_univ_val _, g.galoisConjugate_val⟩
  obtain ⟨φ, -, hφ⟩ := Multiset.mem_map.mp (hm ▸ hg)
  exact ⟨φ, hφ⟩

/-- **Orbit separation.** If the trace forms of two newforms `f` and `g` of level `N` and weight
`k` agree in the coefficients `a₁, …, a_B` up to the Sturm bound `B = sturmBound N k`, then `g`
is a Galois conjugate of `f`. So distinct Galois orbits have distinct trace vectors
`(a₁, …, a_B)`. -/
theorem exists_galoisConjugate_eq_of_forall_qExpansion_coeff_traceForm_eq {f g : Newform N k}
    (h : ∀ n, 0 < n → n ≤ sturmBound N k →
      (qExpansion 1 f.traceForm).coeff n = (qExpansion 1 g.traceForm).coeff n) :
    ∃ φ, f.galoisConjugate φ = g :=
  exists_galoisConjugate_eq_of_traceForm_eq
    (CuspForm.eq_of_sturm_bound_SL2Z (by rwa [strictWidthInfty_Gamma1, ← sturmBound_def]))

/-! ### Galois orbits -/

/-- **The trace form is the sum over the Galois orbit** (Diamond–Shurman §6.5): the conjugates
`f^φ` are the members of the Galois orbit of `f`, each once (`orbit_eq_range_galoisConjugate`,
`galoisConjugate_injective`). -/
theorem traceForm_eq_finsum_orbit (f : Newform N k) :
    f.traceForm = ∑ᶠ g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f, g.toCuspForm := by
  rw [orbit_eq_range_galoisConjugate, finsum_mem_range f.galoisConjugate_injective,
    finsum_eq_sum_of_fintype, traceForm_eq_sum]

/-- **Galois invariance**: conjugate newforms have the same trace form. -/
@[simp]
theorem traceForm_smul (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k) : (σ • f).traceForm = f.traceForm := by
  rw [traceForm_eq_finsum_orbit, traceForm_eq_finsum_orbit, MulAction.orbit_smul]

/-- **Trace forms detect Galois orbits**: two newforms have the same trace form exactly when they
are Galois conjugate. -/
theorem traceForm_eq_traceForm_iff {f g : Newform N k} :
    f.traceForm = g.traceForm ↔ g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ by rw [← hσ, traceForm_smul]⟩
  obtain ⟨φ, rfl⟩ := exists_galoisConjugate_eq_of_traceForm_eq h
  rw [orbit_eq_range_galoisConjugate]
  exact Set.mem_range_self φ

/-! ### The integer coefficients of the trace form -/

/-- The coefficient `aₙ` of the trace form of `f`, an integer
(`exists_intCast_eq_qExpansion_coeff_traceForm`). -/
def traceCoeff (f : Newform N k) (n : ℕ) : ℤ :=
  (f.exists_intCast_eq_qExpansion_coeff_traceForm n).choose

/-- The integer `traceCoeff f n` is the coefficient `aₙ` of the trace form of `f`. -/
@[simp]
theorem intCast_traceCoeff (f : Newform N k) (n : ℕ) :
    (f.traceCoeff n : ℂ) = (qExpansion 1 f.traceForm).coeff n :=
  (f.exists_intCast_eq_qExpansion_coeff_traceForm n).choose_spec

/-- The first coefficient of the trace form is the degree `[K_f : ℚ]`. -/
@[simp]
theorem traceCoeff_one (f : Newform N k) : f.traceCoeff 1 = finrank ℚ (CoefficientField f) :=
  Int.cast_injective (α := ℂ) (by simp)

/-- The coefficients of the trace form are the same for Galois conjugate newforms. -/
@[simp]
theorem traceCoeff_smul (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k) (n : ℕ) :
    (σ • f).traceCoeff n = f.traceCoeff n :=
  Int.cast_injective (α := ℂ) (by simp)

/-! ### Trace vectors -/

/-- The **trace vector** `(a₁, …, a_B)` of `f`: the coefficients of its trace form up to the
Sturm bound `B = sturmBound N k`, as integers, compared lexicographically. -/
def traceVector (f : Newform N k) : Lex (Fin (sturmBound N k) → ℤ) :=
  toLex fun i ↦ f.traceCoeff ((i : ℕ) + 1)

/-- The entries of the trace vector are the coefficients `a₁, …, a_B` of the trace form. -/
@[simp]
theorem traceVector_apply (f : Newform N k) (i : Fin (sturmBound N k)) :
    f.traceVector i = f.traceCoeff ((i : ℕ) + 1) :=
  (rfl)

/-- The trace vector is the same for Galois conjugate newforms. -/
@[simp]
theorem traceVector_smul (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k) :
    (σ • f).traceVector = f.traceVector :=
  congrArg toLex (funext fun _ ↦ traceCoeff_smul σ f _)

/-- **A smaller first trace coefficient gives a smaller trace vector**: the first entry of the
trace vector is `a₁`, and the lexicographic order compares the first entries first. The Sturm
bound is positive (`ModularForm.sturmBound_pos`), so the first entry exists. -/
theorem traceVector_lt_traceVector_of_traceCoeff_one_lt {f g : Newform N k}
    (h : g.traceCoeff 1 < f.traceCoeff 1) : g.traceVector < f.traceVector := by
  refine lt_of_not_ge fun hfg ↦ h.not_ge ?_
  -- compare the entries `a₁` at the first index `0`, before which there are no entries
  simpa using Pi.apply_le_of_toLex (x := ofLex f.traceVector) (y := ofLex g.traceVector)
    (i := ⟨0, ModularForm.sturmBound_pos f.ne_zero⟩) hfg fun _ hj ↦ (Nat.not_lt_zero _ hj).elim

/-- **The trace vector separates the Galois orbits**: two newforms of level `N` and weight `k`
have the same trace vector exactly when they are Galois conjugate. By the Sturm bound, newforms
whose trace forms agree in `a₁, …, a_B` are Galois conjugate
(`exists_galoisConjugate_eq_of_forall_qExpansion_coeff_traceForm_eq`). -/
theorem traceVector_eq_traceVector_iff {f g : Newform N k} :
    g.traceVector = f.traceVector ↔ g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ by rw [← hσ, traceVector_smul]⟩
  obtain ⟨φ, rfl⟩ := exists_galoisConjugate_eq_of_forall_qExpansion_coeff_traceForm_eq
    (f := f) (g := g) fun n hn hnB ↦ by
      have hi := congrFun (congrArg ofLex h) ⟨n - 1, by omega⟩
      simp only [Pi.ofLex_apply, traceVector_apply, Nat.sub_add_cancel (Nat.succ_le_of_lt hn)]
        at hi
      rw [← intCast_traceCoeff, ← intCast_traceCoeff, hi]
  rw [orbit_eq_range_galoisConjugate]
  exact Set.mem_range_self φ

/-! ### Trace forms of Galois orbits -/

/-- The **trace form of a Galois orbit** `O` of newforms of level `N` and weight `k`: the sum
`∑_{g ∈ O} g` of its members. It is the trace form of each member (`orbitTraceForm_mk`). -/
def orbitTraceForm (O : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k)) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  ∑ᶠ g ∈ O.orbit, g.toCuspForm

/-- The trace form of a Galois orbit is the sum of its members. -/
theorem orbitTraceForm_eq_finsum (O : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k)) :
    orbitTraceForm O = ∑ᶠ g ∈ O.orbit, g.toCuspForm :=
  (rfl)

/-- **Independence of the representative**: the trace form of the Galois orbit of `f` is the trace
form of `f`, for each member `f` of the orbit. -/
@[simp]
theorem orbitTraceForm_mk (f : Newform N k) : orbitTraceForm ⟦f⟧ = f.traceForm :=
  (orbitTraceForm_eq_finsum _).trans (traceForm_eq_finsum_orbit f).symm

/-- The trace forms `orbitTraceForm O` of the Galois orbits of newforms of level `N` and
weight `k` are linearly independent cusp forms over `ℂ`. -/
theorem linearIndependent_orbitTraceForm :
    LinearIndependent ℂ (orbitTraceForm (N := N) (k := k)) := by
  classical
  let := Fintype.ofFinite (Newform N k)
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc O
  obtain ⟨f, rfl⟩ := O.exists_rep
  refine Fintype.linearIndependent_iff.mp linearIndependent_toCuspForm
    (fun g : Newform N k ↦ c ⟦g⟧) ?_ f
  -- Group the weighted sum of newforms by Galois orbit.
  rw [← Finset.sum_fiberwise _ (fun g ↦ (⟦g⟧ : MulAction.orbitRel.Quotient
    (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))), ← hc]
  refine Finset.sum_congr rfl fun O _ ↦ ?_
  rw [orbitTraceForm_eq_finsum, finsum_mem_eq_toFinset_sum, Finset.smul_sum]
  apply Finset.sum_congr
  · ext g
    simp [MulAction.orbitRel.Quotient.mem_orbit]
  · intro g hg
    rw [← MulAction.orbitRel.Quotient.mem_orbit.mp (Set.mem_toFinset.mp hg)]

/-- **Distinct Galois orbits have distinct trace forms.** -/
theorem orbitTraceForm_injective : Function.Injective (orbitTraceForm (N := N) (k := k)) :=
  linearIndependent_orbitTraceForm.injective

/-- **Additivity over unions of orbits**: the sum of the members of a union of distinct Galois
orbits is the sum of the trace forms of the orbits, which are disjoint
(`MulAction.finsum_mem_biUnion_orbit`). -/
theorem finsum_mem_biUnion_orbit
    (S : Finset (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))) :
    ∑ᶠ g ∈ ⋃ O ∈ S, O.orbit, g.toCuspForm = ∑ O ∈ S, orbitTraceForm O :=
  MulAction.finsum_mem_biUnion_orbit S (fun g ↦ g.toCuspForm) fun _ _ ↦ Set.toFinite _

/-- The complex coefficient vectors `(a₁, …, a_B)` of the orbit trace forms are linearly
independent over `ℂ`, where `B` is the Sturm bound. -/
theorem linearIndependent_qExpansion_coeff_orbitTraceForm :
    LinearIndependent ℂ (fun (O : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))
      (i : Fin (sturmBound N k)) ↦ (qExpansion 1 (orbitTraceForm O)).coeff (i.val + 1)) := by
  convert linearIndependent_orbitTraceForm.map'
    (CuspForm.sturmCoeffsₗ (𝒢 := (Gamma1 N).map (mapGL ℝ)) k)
    (LinearMap.ker_eq_bot.mpr CuspForm.sturmCoeffsₗ_injective) using 1
  ext O i
  simp [strictWidthInfty_Gamma1]

/-- **Orbit separation**: distinct Galois orbits of newforms of level `N` and weight `k` have
distinct trace vectors `(a₁, …, a_B)`, up to the Sturm bound `B = sturmBound N k`. -/
theorem eq_of_forall_qExpansion_coeff_orbitTraceForm_eq
    {O₁ O₂ : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k)}
    (h : ∀ n, 0 < n → n ≤ sturmBound N k →
      (qExpansion 1 (orbitTraceForm O₁)).coeff n = (qExpansion 1 (orbitTraceForm O₂)).coeff n) :
    O₁ = O₂ :=
  linearIndependent_qExpansion_coeff_orbitTraceForm.injective
    (funext fun i ↦ h (i.val + 1) (Nat.succ_pos _) i.isLt)

/-! ### First coefficients of orbit trace forms -/

/-- The first coefficient of an orbit trace form is the size of the orbit. -/
@[simp]
theorem qExpansion_coeff_one_orbitTraceForm
    (O : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k)) :
    (qExpansion 1 (orbitTraceForm O)).coeff 1 = Nat.card O.orbit := by
  obtain ⟨f, rfl⟩ := O.exists_rep
  rw [orbitTraceForm_mk, qExpansion_coeff_one_traceForm, MulAction.orbitRel.Quotient.orbit_mk,
    natCard_orbit]

/-- The first coefficient of a finite sum of orbit trace forms counts the newforms
in those orbits, each orbit contributing its degree. -/
theorem qExpansion_coeff_one_sum_orbitTraceForm
    (S : Finset (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))) :
    (qExpansion 1 ⇑(∑ O ∈ S, orbitTraceForm O)).coeff 1 = ↑(∑ O ∈ S, Nat.card O.orbit) := by
  rw [CuspForm.qExpansion_coeff_sum one_pos (one_mem_strictPeriods_Gamma1_map N), Nat.cast_sum]
  exact Finset.sum_congr rfl fun O _ ↦ qExpansion_coeff_one_orbitTraceForm O

/-! ### Checks -/

/-- The empty union of orbits has trace form `0`. -/
example : ∑ᶠ g ∈ ⋃ O ∈ (∅ : Finset (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))),
    O.orbit, g.toCuspForm = 0 := by
  simp

/-- The union of two distinct rational orbits has first trace coefficient `2 = 1 + 1`, not `1`. -/
example [DecidableEq (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))] {f g : Newform N k}
    (hf : finrank ℚ (CoefficientField f) = 1) (hg : finrank ℚ (CoefficientField g) = 1)
    (hfg : (⟦f⟧ : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k)) ≠ ⟦g⟧) :
    (qExpansion 1 ⇑(∑ᶠ h ∈ ⋃ O ∈ ({⟦f⟧, ⟦g⟧} : Finset (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) _)),
      O.orbit, h.toCuspForm)).coeff 1 = 2 := by
  rw [finsum_mem_biUnion_orbit, qExpansion_coeff_one_sum_orbitTraceForm, Finset.sum_pair hfg,
    MulAction.orbitRel.Quotient.orbit_mk, MulAction.orbitRel.Quotient.orbit_mk,
    natCard_orbit, natCard_orbit, hf, hg]
  norm_num

/-- A one-dimensional new subspace, as at level `11` and weight `2` (the orbit `11.2.a.a`), is a
single rational orbit: its newform has first trace coefficient `1`, and its orbit is the only one.
-/
example [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))]
    (h : finrank ℂ (cuspFormsNew N k) = 1) (f : Newform N k) :
    (qExpansion 1 f.traceForm).coeff 1 = 1 ∧
      ({⟦f⟧} : Finset (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) _)) = Finset.univ := by
  have hf : finrank ℚ (CoefficientField f) = 1 := by
    refine le_antisymm ?_ Module.finrank_pos
    rw [← natCard_orbit, ← h, ← sum_natCard_orbit_eq_finrank_cuspFormsNew]
    exact Finset.single_le_sum (f := fun ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) ↦
      Nat.card ω.orbit) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟦f⟧)
  refine ⟨by rw [qExpansion_coeff_one_traceForm, hf, Nat.cast_one],
    eq_univ_of_sum_natCard_orbit_eq ?_⟩
  rw [Finset.sum_singleton, h]
  exact (natCard_orbit f).trans hf

/-- Trace forms agreeing in `a₁, …, a_B` are equal, by the Sturm bound. -/
example {f g : Newform N k} (h : ∀ n, 0 < n → n ≤ sturmBound N k →
    (qExpansion 1 f.traceForm).coeff n = (qExpansion 1 g.traceForm).coeff n) :
    f.traceForm = g.traceForm :=
  CuspForm.eq_of_sturm_bound_SL2Z (by rwa [strictWidthInfty_Gamma1, ← sturmBound_def])

/-- The sum of two distinct newforms has first coefficient `2`. -/
example [DecidableEq (Newform N k)] {f g : Newform N k} (hfg : f ≠ g) :
    (qExpansion 1 ⇑(∑ h ∈ {f, g}, h.toCuspForm)).coeff 1 = 2 := by
  rw [qExpansion_coeff_one_sum_toCuspForm, Finset.card_pair hfg, Nat.cast_ofNat]

open Polynomial in
/-- A quadratic orbit with `a₂ = √2` has first two trace coefficients `(2, 0)`, while its member
`f` has `(1, √2)`: the trace form is not the form of one representative. -/
example (f : Newform N k) (h : finrank ℚ (CoefficientField f) = 2)
    (h₂ : (qExpansion 1 f.toCuspForm).coeff 2 = (√2 : ℝ)) :
    (qExpansion 1 f.traceForm).coeff 1 = 2 ∧ (qExpansion 1 f.traceForm).coeff 2 = 0 := by
  refine ⟨by rw [qExpansion_coeff_one_traceForm, h, Nat.cast_ofNat], ?_⟩
  have hirr : Irreducible (X ^ 2 - C 2 : ℚ[X]) := irreducible_X_pow_sub_C_of_prime Nat.prime_two
    fun b hb ↦ irrational_sqrt_two ⟨|b|, by
      rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, ← Rat.cast_pow, hb, Rat.cast_ofNat]⟩
  have hmin : minpoly ℚ ((√2 : ℝ) : ℂ) = X ^ 2 - C 2 := (minpoly.eq_of_irreducible_of_monic hirr
    (by simp [← Complex.ofReal_pow]) (monic_X_pow_sub_C 2 two_ne_zero)).symm
  refine (qExpansion_coeff_traceForm f 2).trans ?_
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, IntermediateField.minpoly_eq]
  simp [h₂, hmin, nextCoeff_of_natDegree_pos]

end HeckeRing.GL2.Newform
