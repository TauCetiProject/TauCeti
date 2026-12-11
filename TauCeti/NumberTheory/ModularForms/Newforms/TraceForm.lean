/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Galois.Orbit
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
public import TauCeti.NumberTheory.ModularForms.SturmBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Trace.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Finsum
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.NumberTheory.ModularForms.QExpansion.Sum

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
a union of distinct orbits is the sum of their trace forms.

Since the newforms are linearly independent, a sum of newforms determines the multiset of its
summands (`HeckeRing.GL2.Newform.injective_multiset_sum_toCuspForm`), so the trace form of `f`
determines the conjugates of `f`: newforms with the same trace form are Galois conjugate. By the
Sturm bound (`CuspForm.eq_of_sturm_bound_SL2Z`), a cusp form of weight `k` on `Γ₁(N)` is
determined by its coefficients `a₁, …, a_B`, where `B = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`
(`TauCeti.sturmBound N k`). Hence
newforms whose trace forms agree in `a₁, …, a_B` are Galois conjugate: distinct Galois orbits
have distinct trace vectors `(a₁, …, a_B)`
(`HeckeRing.GL2.Newform.eq_of_forall_qExpansion_coeff_orbitTraceForm_eq`). The same holds for any
two finite sets of newforms, such as unions of Galois orbits
(`HeckeRing.GL2.Newform.eq_of_forall_qExpansion_coeff_sum_eq`).

## Main definitions

* `HeckeRing.GL2.Newform.traceForm f`: the trace form `∑_φ f^φ` of `f`
  (`HeckeRing.GL2.Newform.traceForm_eq_sum`).
* `HeckeRing.GL2.Newform.traceCoeff f n`: the coefficient `aₙ` of the trace form of `f`, as an
  integer.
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
* `HeckeRing.GL2.Newform.orbitTraceForm_mk`: **independence of the representative**, the trace
  form of the orbit of `f` is the trace form of `f`.
* `HeckeRing.GL2.Newform.finsum_mem_biUnion_orbit`: **additivity**, the sum of the members of a
  union of distinct orbits is the sum of their trace forms.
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
`k` agree in the coefficients `a₁, …, a_B` up to the Sturm bound
`B = sturmBound N k = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`, then `g` is a Galois conjugate of `f`. So
distinct Galois orbits have distinct trace vectors `(a₁, …, a_B)`. -/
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

/-- **Distinct Galois orbits have distinct trace forms.** -/
theorem orbitTraceForm_injective : Function.Injective (orbitTraceForm (N := N) (k := k)) := by
  intro O₁ O₂ h
  obtain ⟨f, rfl⟩ := O₁.exists_rep
  obtain ⟨g, rfl⟩ := O₂.exists_rep
  rw [orbitTraceForm_mk, orbitTraceForm_mk, traceForm_eq_traceForm_iff] at h
  exact (Quotient.sound h).symm

/-- **Additivity over unions of orbits**: the sum of the members of a union of distinct Galois
orbits is the sum of the trace forms of the orbits, which are disjoint
(`MulAction.finsum_mem_biUnion_orbit`). -/
theorem finsum_mem_biUnion_orbit
    (S : Finset (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))) :
    ∑ᶠ g ∈ ⋃ O ∈ S, O.orbit, g.toCuspForm = ∑ O ∈ S, orbitTraceForm O :=
  MulAction.finsum_mem_biUnion_orbit S (fun g ↦ g.toCuspForm) fun _ _ ↦ Set.toFinite _

/-- **Orbit separation**: distinct Galois orbits of newforms of level `N` and weight `k` have
distinct trace vectors `(a₁, …, a_B)`, `B = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`. -/
theorem eq_of_forall_qExpansion_coeff_orbitTraceForm_eq
    {O₁ O₂ : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k)}
    (h : ∀ n, 0 < n → n ≤ (k * (Gamma1 N).index).toNat / 12 →
      (qExpansion 1 (orbitTraceForm O₁)).coeff n = (qExpansion 1 (orbitTraceForm O₂)).coeff n) :
    O₁ = O₂ :=
  orbitTraceForm_injective (CuspForm.eq_of_sturm_bound_SL2Z (by rwa [strictWidthInfty_Gamma1]))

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
  rw [finsum_mem_biUnion_orbit, CuspForm.qExpansion_coeff_sum one_pos
    (one_mem_strictPeriods_Gamma1_map N), Finset.sum_pair hfg, orbitTraceForm_mk,
    orbitTraceForm_mk, qExpansion_coeff_one_traceForm, qExpansion_coeff_one_traceForm, hf, hg]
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
example {f g : Newform N k} (h : ∀ n, 0 < n → n ≤ (k * (Gamma1 N).index).toNat / 12 →
    (qExpansion 1 f.traceForm).coeff n = (qExpansion 1 g.traceForm).coeff n) :
    f.traceForm = g.traceForm :=
  CuspForm.eq_of_sturm_bound_SL2Z (by rwa [strictWidthInfty_Gamma1])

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
