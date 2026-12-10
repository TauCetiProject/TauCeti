/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Trace.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.Realization
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Trace forms of newforms and the separation of Galois orbits

Let `f` be a newform of level `N ≥ 1` and weight `k`. Its coefficient field
`K_f = ℚ(aₙ(f) : n ≥ 1)` is a number field (`TauCeti.numberField_CoefficientField`), and every
embedding `φ : K_f → ℂ` is realized by a unique newform `f^φ` of the same level and weight with
`aₙ(f^φ) = φ(aₙ(f))` for `n ≥ 1` (`HeckeRing.GL2.Newform.existsUnique_qExpansion_coeff_eq_map`).
The **trace form** of `f` is the cusp form `∑_φ f^φ`, the sum over the `[K_f : ℚ]` embeddings.
Its `n`-th coefficient is `∑_φ φ(aₙ(f)) = Tr_{K_f/ℚ}(aₙ(f))`. As `aₙ(f)` is an algebraic integer,
this is a rational integer, fixed by every automorphism of `ℂ`; the first coefficient is
`[K_f : ℚ]`. The newforms `f^φ` make up the Galois orbit of `f`, each once, so the trace form is
the sum of the members of that orbit (Diamond–Shurman §6.5); the arguments here do not need this.

Distinct finite sets of newforms have distinct sums, since the newforms are linearly independent
(`HeckeRing.GL2.Newform.linearIndependent_toCuspForm`). More precisely, a sum of newforms
determines the multiset of its summands, so the trace form of `f` determines the conjugates of
`f`: newforms with the same trace form are Galois conjugate. By the Sturm bound
(`CuspForm.eq_of_sturm_bound_SL2Z`), a cusp form of weight `k` on `Γ₁(N)` is determined by its
coefficients `a₁, …, a_B`, where `B = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`. Hence newforms whose trace
forms agree in `a₁, …, a_B` are Galois conjugate: distinct Galois orbits have distinct trace
vectors `(a₁, …, a_B)`. The same holds for any two finite sets of newforms, such as unions of
Galois orbits.

## Main definitions

* `HeckeRing.GL2.Newform.galoisConjugate f φ`: the conjugate `f^φ` of a newform `f` by an
  embedding `φ` of its coefficient field into `ℂ`.
* `HeckeRing.GL2.Newform.traceForm f`: the trace form `∑_φ f^φ` of `f`.

## Main results

* `HeckeRing.GL2.Newform.qExpansion_coeff_traceForm`: the coefficient `aₙ` of the trace form of
  `f` is `Tr_{K_f/ℚ}(aₙ(f))` for `n ≥ 1`.
* `HeckeRing.GL2.Newform.exists_intCast_eq_qExpansion_coeff_traceForm`: these coefficients are
  integers.
* `HeckeRing.GL2.Newform.qExpansion_coeff_one_traceForm`: the first coefficient is `[K_f : ℚ]`.
* `HeckeRing.GL2.Newform.injective_sum_toCuspForm`: a finite set of newforms is determined by the
  sum of its members.
* `HeckeRing.GL2.Newform.eq_of_forall_qExpansion_coeff_sum_eq`: finite sets of newforms, such as
  unions of Galois orbits, are separated by the coefficients `a₁, …, a_B` of their sums.
* `HeckeRing.GL2.Newform.exists_galoisConjugate_eq_of_forall_qExpansion_coeff_traceForm_eq`:
  **orbit separation**: if the trace forms of `f` and `g` agree in `a₁, …, a_B`, then `g` is a
  Galois conjugate of `f`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §§5.8, 6.5.
* J. Sturm, *On the congruence of modular forms*, in *Number theory (New York, 1984–1985)*,
  Lecture Notes in Math. 1240, Springer, 1987, 275–280.
* J. Best, J. Bober, A. R. Booker, E. Costa, J. E. Cremona, M. Derickx, M. Lee, D. Lowry-Duda,
  D. Roe, A. V. Sutherland, J. Voight, *Computing classical modular forms*.
-/

public section

noncomputable section

open Matrix.SpecialLinearGroup UpperHalfPlane TauCeti Module CongruenceSubgroup

open scoped MatrixGroups

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Conjugates by embeddings of the coefficient field -/

/-- The **Galois conjugate** `f^φ` of a newform `f` by an embedding `φ` of its coefficient field
into `ℂ`: the unique newform of the same level and weight whose Fourier coefficients `aₙ`,
`n ≥ 1`, are the images under `φ` of those of `f` (`existsUnique_qExpansion_coeff_eq_map`). -/
def galoisConjugate (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ) : Newform N k :=
  (f.existsUnique_qExpansion_coeff_eq_map φ).exists.choose

/-- The coefficient `aₙ(f^φ)`, `n ≥ 1`, is `φ(aₙ(f))`. -/
theorem qExpansion_coeff_galoisConjugate (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ)
    (n : ℕ+) : (qExpansion 1 (f.galoisConjugate φ).toCuspForm).coeff n =
      φ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩ :=
  (f.existsUnique_qExpansion_coeff_eq_map φ).exists.choose_spec.1 n

/-- The nebentypus of `f^φ` is that of `f` transported by `φ`. -/
theorem coe_χ_galoisConjugate_apply (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ)
    (u : (ZMod N)ˣ) :
    ((f.galoisConjugate φ).χ u : ℂ) = φ ⟨(f.χ u : ℂ), char_mem_CoefficientField f u⟩ :=
  (f.existsUnique_qExpansion_coeff_eq_map φ).exists.choose_spec.2 u

/-- `f^φ` is the only newform whose coefficients `aₙ`, `n ≥ 1`, are the images under `φ` of those
of `f`. -/
theorem galoisConjugate_eq_iff {f g : Newform N k} {φ : CoefficientField f →ₐ[ℚ] ℂ} :
    f.galoisConjugate φ = g ↔ ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
      φ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩ := by
  refine ⟨by rintro rfl; exact f.qExpansion_coeff_galoisConjugate φ, fun h ↦ ?_⟩
  exact injective_qExpansion_coeff_pnat
    (funext fun n ↦ (f.qExpansion_coeff_galoisConjugate φ n).trans (h n).symm)

/-- The conjugate of `f` by the inclusion of its coefficient field is `f`. -/
@[simp]
theorem galoisConjugate_val (f : Newform N k) :
    f.galoisConjugate (CoefficientField f).val = f :=
  galoisConjugate_eq_iff.mpr fun _ ↦ rfl

/-! ### Trace forms -/

/-- The **trace form** of a newform `f`: the sum `∑_φ f^φ` of its conjugates by the embeddings `φ`
of its coefficient field into `ℂ`. Its coefficients are the traces `Tr_{K_f/ℚ}(aₙ(f))`
(`qExpansion_coeff_traceForm`). -/
def traceForm (f : Newform N k) : CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  ∑ φ : CoefficientField f →ₐ[ℚ] ℂ, (f.galoisConjugate φ).toCuspForm

/-- The trace form of `f` as the sum of the conjugates `f^φ`. -/
theorem traceForm_def (f : Newform N k) :
    f.traceForm = ∑ φ : CoefficientField f →ₐ[ℚ] ℂ, (f.galoisConjugate φ).toCuspForm := by
  rw [traceForm]

/-- The trace form lies in the new subspace. -/
theorem traceForm_mem_cuspFormsNew (f : Newform N k) : f.traceForm ∈ cuspFormsNew N k :=
  Submodule.sum_mem _ fun φ _ ↦ (f.galoisConjugate φ).isNew

omit [NeZero N] in
-- the coefficients of a finite sum of cusp forms on `Γ₁(N)`
private theorem qExpansion_coeff_sum {ι : Type*} (s : Finset ι)
    (F : ι → CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ⇑(∑ i ∈ s, F i)).coeff n = ∑ i ∈ s, (qExpansion 1 ⇑(F i)).coeff n := by
  have := map_sum (CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map N) k n) F s
  simp only [CuspForm.qExpansionCoeffₗ_apply] at this
  exact this

/-- **The coefficients of the trace form are traces**: for `n ≥ 1` the coefficient `aₙ` of the
trace form of `f` is `Tr_{K_f/ℚ}(aₙ(f))`. -/
theorem qExpansion_coeff_traceForm (f : Newform N k) (n : ℕ+) :
    (qExpansion 1 f.traceForm).coeff n = algebraMap ℚ ℂ (Algebra.trace ℚ (CoefficientField f)
      ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩) := by
  rw [trace_eq_sum_embeddings ℂ, traceForm, qExpansion_coeff_sum]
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
theorem map_qExpansion_coeff_traceForm (f : Newform N k) (σ : ℂ →+* ℂ) (n : ℕ) :
    σ ((qExpansion 1 f.traceForm).coeff n) = (qExpansion 1 f.traceForm).coeff n := by
  obtain ⟨m, hm⟩ := f.exists_intCast_eq_qExpansion_coeff_traceForm n
  rw [← hm, map_intCast]

/-- **The first coefficient of the trace form is the degree `[K_f : ℚ]`.** -/
theorem qExpansion_coeff_one_traceForm (f : Newform N k) :
    (qExpansion 1 f.traceForm).coeff 1 = finrank ℚ (CoefficientField f) := by
  rw [traceForm, qExpansion_coeff_sum, Finset.sum_congr rfl fun φ _ ↦ (f.galoisConjugate φ).isNorm,
    Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul, mul_one]

/-- A newform with rational coefficients is its own trace form. -/
theorem traceForm_eq_toCuspForm_of_finrank_eq_one (f : Newform N k)
    (h : finrank ℚ (CoefficientField f) = 1) : f.traceForm = f.toCuspForm := by
  have hφ (φ : CoefficientField f →ₐ[ℚ] ℂ) : φ = (CoefficientField f).val :=
    Fintype.card_le_one_iff.mp ((AlgHom.card ℚ (CoefficientField f) ℂ).trans h).le φ _
  rw [traceForm, Finset.sum_eq_single_of_mem _ (Finset.mem_univ (CoefficientField f).val)
    fun φ _ hne ↦ (hne (hφ φ)).elim, galoisConjugate_val]

/-! ### Separation -/

/-- **A sum of newforms determines its summands.** The newforms of level `N` and weight `k` are
linearly independent, so a multiset of them is determined by the sum of its members. -/
theorem injective_multiset_sum_toCuspForm :
    Function.Injective fun s : Multiset (Newform N k) ↦ (s.map fun g ↦ g.toCuspForm).sum := by
  classical
  let := Fintype.ofFinite (Newform N k)
  have hsum (s : Multiset (Newform N k)) :
      (s.map fun g ↦ g.toCuspForm).sum = ∑ g, (s.count g : ℂ) • g.toCuspForm := by
    rw [Finset.sum_multiset_map_count, Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ by
      rw [Multiset.count_eq_zero.mpr (by simpa using hg), zero_nsmul]]
    exact Finset.sum_congr rfl fun g _ ↦ (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  intro s t hst
  have h := Fintype.linearIndependent_iffₛ.mp linearIndependent_toCuspForm _ _
    ((hsum s).symm.trans (hst.trans (hsum t)))
  exact Multiset.ext.mpr fun g ↦ Nat.cast_injective (h g)

/-- **A finite set of newforms is determined by the sum of its members.** -/
theorem injective_sum_toCuspForm :
    Function.Injective fun s : Finset (Newform N k) ↦ ∑ g ∈ s, g.toCuspForm :=
  fun _ _ h ↦ Finset.val_injective (injective_multiset_sum_toCuspForm h)

/-- The first coefficient of a sum of distinct newforms is their number. -/
theorem qExpansion_coeff_one_sum_toCuspForm (s : Finset (Newform N k)) :
    (qExpansion 1 ⇑(∑ g ∈ s, g.toCuspForm)).coeff 1 = s.card := by
  rw [qExpansion_coeff_sum, Finset.sum_congr rfl fun g _ ↦ g.isNorm, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- **Newforms with the same trace form are Galois conjugate.** -/
theorem exists_galoisConjugate_eq_of_traceForm_eq {f g : Newform N k}
    (h : f.traceForm = g.traceForm) : ∃ φ, f.galoisConjugate φ = g := by
  have hm : Finset.univ.val.map f.galoisConjugate = Finset.univ.val.map g.galoisConjugate :=
    injective_multiset_sum_toCuspForm (by simpa [traceForm, Multiset.map_map] using h)
  have hg : g ∈ Finset.univ.val.map g.galoisConjugate :=
    Multiset.mem_map.mpr ⟨_, Finset.mem_univ_val _, g.galoisConjugate_val⟩
  obtain ⟨φ, -, hφ⟩ := Multiset.mem_map.mp (hm ▸ hg)
  exact ⟨φ, hφ⟩

/-- **Sums of newforms are separated by their first coefficients.** Two finite sets of newforms of
level `N` and weight `k`, such as two unions of Galois orbits, whose sums agree in the
coefficients `a₁, …, a_B`, `B = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`, are equal. -/
theorem eq_of_forall_qExpansion_coeff_sum_eq {s t : Finset (Newform N k)}
    (h : ∀ n, 0 < n → n ≤ (k * (Gamma1 N).index).toNat / 12 →
      (qExpansion 1 ⇑(∑ g ∈ s, g.toCuspForm)).coeff n =
        (qExpansion 1 ⇑(∑ g ∈ t, g.toCuspForm)).coeff n) : s = t :=
  injective_sum_toCuspForm (CuspForm.eq_of_sturm_bound_SL2Z (by rwa [strictWidthInfty_Gamma1]))

/-- **Orbit separation.** If the trace forms of two newforms `f` and `g` of level `N` and weight
`k` agree in the coefficients `a₁, …, a_B`, `B = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`, then `g` is a
Galois conjugate of `f`. So distinct Galois orbits have distinct trace vectors `(a₁, …, a_B)`. -/
theorem exists_galoisConjugate_eq_of_forall_qExpansion_coeff_traceForm_eq {f g : Newform N k}
    (h : ∀ n, 0 < n → n ≤ (k * (Gamma1 N).index).toNat / 12 →
      (qExpansion 1 f.traceForm).coeff n = (qExpansion 1 g.traceForm).coeff n) :
    ∃ φ, f.galoisConjugate φ = g :=
  exists_galoisConjugate_eq_of_traceForm_eq
    (CuspForm.eq_of_sturm_bound_SL2Z (by rwa [strictWidthInfty_Gamma1]))

/-! ### Checks -/

/-- The empty union of orbits has trace form `0`. -/
example : ∑ g ∈ (∅ : Finset (Newform N k)), g.toCuspForm = 0 :=
  Finset.sum_empty

/-- The union of two distinct rational orbits has first coefficient `2 = 1 + 1`, not `1`. -/
example [DecidableEq (Newform N k)] {f g : Newform N k} (hfg : f ≠ g) :
    (qExpansion 1 ⇑(∑ h ∈ {f, g}, h.toCuspForm)).coeff 1 = 2 := by
  rw [qExpansion_coeff_one_sum_toCuspForm, Finset.card_pair hfg, Nat.cast_ofNat]

/-- A quadratic orbit has first trace coefficient `2`. -/
example (f : Newform N k) (h : finrank ℚ (CoefficientField f) = 2) :
    (qExpansion 1 f.traceForm).coeff 1 = 2 := by
  rw [qExpansion_coeff_one_traceForm, h, Nat.cast_ofNat]

end HeckeRing.GL2.Newform
