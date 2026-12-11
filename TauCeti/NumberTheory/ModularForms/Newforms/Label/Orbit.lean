/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import TauCeti.Data.Nat.LetterCode
public import TauCeti.NumberTheory.ModularForms.Newforms.Label
public import TauCeti.NumberTheory.ModularForms.Newforms.TraceForm

import TauCeti.GroupTheory.GroupAction.Orbit.Finsum

/-!
# The labels `N.k.a.x` of newforms

A newform `f` of level `N`, weight `k` and nebentypus `χ` is labelled `N.k.a.x`, in the form of
the LMFDB's labels. The prefix `N.k.a` (`HeckeRing.GL2.Newform.labelPrefix`) records the level, the
weight and the Galois orbit `[χ]` of the nebentypus, labelled with the trivial orbit first and the
others in the lexicographic order of their character-trace vectors
(`DirichletCharacter.galoisOrbitIndex`). The last component `x` labels the Galois orbit of `f`
among the newforms with the same prefix. These orbits are listed in the lexicographic order of
their trace vectors `(a₁, …, a_B)`, the coefficients of their trace forms up to the Sturm bound
`B = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋` (`TauCeti.sturmBound`), and `x` is the position of the orbit of
`f`, counted from `0` and written in base `26` with the digits `a, …, z` (`Nat.letterCode`).

The trace vector of `f` is the same for all members of its Galois orbit
(`HeckeRing.GL2.Newform.traceForm_smul`), and by the Sturm bound it separates the orbits
(`HeckeRing.GL2.Newform.exists_galoisConjugate_eq_of_forall_qExpansion_coeff_traceForm_eq`). Its
first entry is the degree `[K_f : ℚ]` (`HeckeRing.GL2.Newform.qExpansion_coeff_one_traceForm`), so
the orbits are listed by degree first. As distinct orbits already differ in an entry `aₙ` with
`n ≤ B`, longer vectors of traces would list them in the same order. Hence the label labels the
Galois orbits: two newforms of level `N` and weight `k` have the same label exactly when they are
Galois conjugate (`HeckeRing.GL2.Newform.label_eq_label_iff`).

The Galois conjugates of `f` have the label prefix of `f`
(`HeckeRing.GL2.Newform.labelPrefix_smul`), so the newforms with a given prefix are a union of
Galois orbits. The newforms are linearly independent, so the span of those with a given prefix
has their number as its dimension, and the degrees of their orbits sum to it
(`TauCeti.NewformLabelPrefix.sum_natCard_orbit_eq_finrank_newformSpan`). Classically this span is
the newspace `S_k^new(N, [χ])`; it is not identified with it here.

## Main definitions

* `TauCeti.sturmBound N k`: the Sturm bound `B = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`.
* `HeckeRing.GL2.Newform.traceVector f`: the trace vector `(a₁, …, a_B)` of `f`, as integers,
  compared lexicographically.
* `TauCeti.NewformLabelPrefix.newforms N k p`: the newforms of level `N` and weight `k` with label
  prefix `p`, permuted by the automorphisms of `ℂ`. Their span is
  `TauCeti.NewformLabelPrefix.newformSpan N k p`, and their trace vectors are
  `TauCeti.NewformLabelPrefix.traceVectors N k p`.
* `HeckeRing.GL2.Newform.orbitIndex f`: the position of the Galois orbit of `f` among the orbits
  of the newforms with its label prefix, counted from `0`.
* `TauCeti.NewformLabel`, `HeckeRing.GL2.Newform.label f`: the label `N.k.a.x` of `f`, written
  out by `TauCeti.NewformLabel.toString`.

## Main results

* `HeckeRing.GL2.Newform.traceVector_eq_traceVector_iff`: the trace vector separates the Galois
  orbits.
* `TauCeti.NewformLabelPrefix.sum_natCard_orbit_eq_finrank_newformSpan`: the degrees `[K_g : ℚ]`
  of the Galois orbits of the newforms with label prefix `p` sum to the dimension of their span,
  so orbits whose degrees reach it are all of them
  (`TauCeti.NewformLabelPrefix.eq_univ_of_sum_natCard_orbit_eq_finrank_newformSpan`).
* `HeckeRing.GL2.Newform.orbitIndex_lt_orbitIndex_iff`: for newforms with one label prefix, the
  index lists the orbits in the order of their trace vectors, so by degree first
  (`HeckeRing.GL2.Newform.orbitIndex_lt_orbitIndex_of_finrank_lt`).
* `HeckeRing.GL2.Newform.exists_orbitIndex_eq`: the indices of the orbits with a label prefix are
  `0, 1, …, n - 1`, where `n` is the number of orbits.
* `HeckeRing.GL2.Newform.label_eq_label_iff`: two newforms have the same label exactly when they
  are Galois conjugate.
* `HeckeRing.GL2.Newform.label_eq_of_forall_mem_orbit`: a newform of trivial nebentypus whose
  Galois orbit contains every newform with its label prefix has label `N.k.a.a`, such as
  `11.2.a.a`.

## References

* The LMFDB Collaboration, *Labels for classical modular forms*,
  <https://www.lmfdb.org/knowledge/show/cmf.label>.
* A. J. Best, J. Bober, A. R. Booker, E. Costa, J. E. Cremona, M. Derickx, M. Lee,
  D. Lowry-Duda, D. Roe, A. V. Sutherland, J. Voight, *Computing classical modular forms*, in
  *Arithmetic Geometry, Number Theory, and Computation*, Simons Symp., Springer, 2021, 131–213.
-/

public section

noncomputable section

open scoped Finset

namespace TauCeti

/-- The **label `N.k.a.x`** of a Galois orbit of classical newforms: the label prefix `N.k.a` and
the index `x` of the orbit among the orbits of the newforms with this prefix, written in base `26`
with the digits `a, …, z`. -/
@[ext]
structure NewformLabel extends NewformLabelPrefix where
  /-- The index of the Galois orbit among the orbits of the newforms with the prefix, counted
  from `0`. -/
  orbit : ℕ

/-- The label written out as `N.k.a.x`, with the indices of the character orbit and of the
newform orbit in letter code (`Nat.letterCode`). -/
def NewformLabel.toString (l : NewformLabel) : String :=
  s!"{l.level}.{l.weight}.{l.charOrbit.letterCode}.{l.orbit.letterCode}"

instance : ToString NewformLabel :=
  ⟨NewformLabel.toString⟩

/-- The label as a string: the level, the weight, and the letter codes of the character orbit and
of the newform orbit, separated by dots. -/
theorem NewformLabel.toString_eq (l : NewformLabel) :
    ToString.toString l =
      s!"{l.level}.{l.weight}.{l.charOrbit.letterCode}.{l.orbit.letterCode}" :=
  (rfl)

/-- The **Sturm bound** `B = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋` in level `N` and weight `k`: cusp forms
for `Γ₁(N)` of weight `k` whose `q`-expansions agree in `a₁, …, a_B` are equal
(`CuspForm.eq_of_sturm_bound_SL2Z`). -/
def sturmBound (N : ℕ) (k : ℤ) : ℕ :=
  (k * (CongruenceSubgroup.Gamma1 N).index).toNat / 12

/-- The Sturm bound as `⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`. -/
theorem sturmBound_def (N : ℕ) (k : ℤ) :
    sturmBound N k = (k * (CongruenceSubgroup.Gamma1 N).index).toNat / 12 :=
  (rfl)

end TauCeti

namespace HeckeRing.GL2.Newform

open TauCeti Module CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup

variable {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Trace vectors -/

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

/-- **The Sturm bound is positive when there is a newform**: below it the cusp forms vanish
(`CuspForm.eq_zero_of_mul_index_lt_twelve`), while a newform has `a₁ = 1`. -/
theorem sturmBound_pos (f : Newform N k) : 0 < sturmBound N k := by
  by_contra hB
  rw [sturmBound_def] at hB
  have h0 := CuspForm.eq_zero_of_mul_index_lt_twelve (by omega) f.toCuspForm
  simpa [h0, qExpansion_zero] using f.qExpansion_coeff_one

/-- The **trace vector** `(a₁, …, a_B)` of `f`: the coefficients of its trace form up to the
Sturm bound `B` (`sturmBound`), as integers, compared lexicographically. -/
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
trace vector is `a₁`, and the lexicographic order compares the first entries first. -/
theorem traceVector_lt_traceVector_of_traceCoeff_one_lt {f g : Newform N k}
    (h : g.traceCoeff 1 < f.traceCoeff 1) : g.traceVector < f.traceVector :=
  -- `<` on `Lex (Fin B → ℤ)` is `Pi.Lex (· < ·) (· < ·)`: the vectors agree at the entries before
  -- an index, here the first one `0`, and compare at that index (`traceVector_apply`)
  ⟨⟨0, f.sturmBound_pos⟩, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, by simpa using h⟩

/-- **The trace vector separates the Galois orbits**: two newforms of level `N` and weight `k`
have the same trace vector exactly when they are Galois conjugate. By the Sturm bound, newforms
whose trace forms agree in `a₁, …, a_B` are Galois conjugate
(`exists_galoisConjugate_eq_of_forall_qExpansion_coeff_traceForm_eq`). -/
theorem traceVector_eq_traceVector_iff {f g : Newform N k} :
    g.traceVector = f.traceVector ↔ g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ by rw [← hσ, traceVector_smul]⟩
  obtain ⟨φ, rfl⟩ := exists_galoisConjugate_eq_of_forall_qExpansion_coeff_traceForm_eq
    (f := f) (g := g) fun n hn hnB ↦ by
      have hi := congrFun (congrArg ofLex h) ⟨n - 1, by rw [sturmBound_def]; omega⟩
      simp only [Pi.ofLex_apply, traceVector_apply, Nat.sub_add_cancel (show 1 ≤ n from hn)] at hi
      rw [← intCast_traceCoeff, ← intCast_traceCoeff, hi]
  rw [orbit_eq_range_galoisConjugate]
  exact Set.mem_range_self φ

/-- **Galois conjugates have the same label prefix**: `σ • f` has the label prefix of `f`, since
its nebentypus `σ ∘ χ` is Galois conjugate to the nebentypus `χ` of `f`. -/
@[simp]
theorem labelPrefix_smul (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k) :
    (σ • f).labelPrefix = f.labelPrefix := by
  have h : (σ • f).dirichletLift = f.dirichletLift.ringHomComp (σ : ℂ →+* ℂ) :=
    MulChar.ext fun u ↦ by simp [dirichletLift_def]
  exact labelPrefix_eq_labelPrefix_iff.mpr
    ⟨rfl, h ▸ f.dirichletLift.ringHomComp_mem_galoisOrbit (σ : ℂ →+* ℂ).injective⟩

end HeckeRing.GL2.Newform

/-! ### The newforms with a label prefix -/

namespace TauCeti.NewformLabelPrefix

open HeckeRing.GL2 Module CongruenceSubgroup Matrix.SpecialLinearGroup

variable {N : ℕ} [NeZero N] {k : ℤ}

variable (N k) in
/-- The newforms of level `N` and weight `k` with label prefix `p`. The automorphisms of `ℂ`
permute them (`HeckeRing.GL2.Newform.labelPrefix_smul`). -/
def newforms (p : NewformLabelPrefix) : SubMulAction (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) where
  carrier := {g | g.labelPrefix = p}
  smul_mem' σ g hg := (Newform.labelPrefix_smul σ g).trans hg

/-- A newform is one of the newforms with label prefix `p` exactly when its prefix is `p`. -/
@[simp]
theorem mem_newforms {p : NewformLabelPrefix} {g : Newform N k} :
    g ∈ p.newforms N k ↔ g.labelPrefix = p :=
  Iff.rfl

variable (N k) in
/-- **The span of the newforms with label prefix `p`**, among the cusp forms of level `N` and
weight `k`. Classically it is the newspace `S_k^new(N, [χ])` of the Galois orbit `[χ]` named by
`p`; it is not identified with it here. -/
def newformSpan (p : NewformLabelPrefix) : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Submodule.span ℂ ((fun g : Newform N k ↦ g.toCuspForm) '' p.newforms N k)

/-- A newform with label prefix `p` lies in the span of the newforms with this prefix. -/
theorem toCuspForm_mem_newformSpan {p : NewformLabelPrefix} {g : Newform N k}
    (hg : g.labelPrefix = p) : g.toCuspForm ∈ p.newformSpan N k :=
  Submodule.subset_span ⟨g, mem_newforms.mpr hg, rfl⟩

/-- **The span of the newforms with a label prefix has their number as its dimension**, since
newforms are linearly independent (`HeckeRing.GL2.Newform.linearIndependent_toCuspForm`). -/
theorem finrank_newformSpan (p : NewformLabelPrefix) :
    finrank ℂ (p.newformSpan N k) = Nat.card (p.newforms N k) := by
  have : Fintype (p.newforms N k) := Fintype.ofFinite _
  rw [newformSpan, Set.image_eq_range, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (Newform.linearIndependent_toCuspForm.comp _ Subtype.val_injective)

/-- The Galois orbit of a newform among the newforms with its label prefix is its whole Galois
orbit, with `[K_g : ℚ]` elements (`HeckeRing.GL2.Newform.natCard_orbit`). -/
theorem natCard_orbit_newforms {p : NewformLabelPrefix} (g : p.newforms N k) :
    Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) g) = finrank ℚ (CoefficientField (g : Newform N k)) := by
  rw [← Newform.natCard_orbit, ← SubMulAction.val_image_orbit,
    Nat.card_image_of_injective Subtype.val_injective]

/-- **The degrees of the Galois orbits of the newforms with label prefix `p` sum to the dimension
of their span**: the orbits have `[K_g : ℚ]` elements (`natCard_orbit_newforms`) and partition
these newforms, whose number is the dimension of their span (`finrank_newformSpan`). -/
theorem sum_natCard_orbit_eq_finrank_newformSpan (p : NewformLabelPrefix)
    [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k))] :
    ∑ ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k),
      Nat.card ω.orbit = finrank ℂ (p.newformSpan N k) := by
  rw [finrank_newformSpan, MulAction.sum_natCard_orbit]

/-- **Orbits whose degrees fill the span are all of the orbits**, since every orbit is nonempty
(`MulAction.eq_univ_of_sum_natCard_orbit_eq`). -/
theorem eq_univ_of_sum_natCard_orbit_eq_finrank_newformSpan {p : NewformLabelPrefix}
    [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k))]
    {S : Finset (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k))}
    (h : ∑ ω ∈ S, Nat.card ω.orbit = finrank ℂ (p.newformSpan N k)) : S = Finset.univ :=
  MulAction.eq_univ_of_sum_natCard_orbit_eq (h.trans (finrank_newformSpan p))

variable (N k) in
/-- The trace vectors of the newforms with label prefix `p`, one for each of their Galois orbits
(`HeckeRing.GL2.Newform.traceVector_eq_traceVector_iff`). -/
def traceVectors (p : NewformLabelPrefix) : Finset (Lex (Fin (sturmBound N k) → ℤ)) :=
  ((p.newforms N k : Set (Newform N k)).toFinite.image Newform.traceVector).toFinset

/-- The trace vectors with label prefix `p` are those of the newforms with this prefix. -/
@[simp]
theorem mem_traceVectors {p : NewformLabelPrefix} {v : Lex (Fin (sturmBound N k) → ℤ)} :
    v ∈ p.traceVectors N k ↔ ∃ g : Newform N k, g.labelPrefix = p ∧ g.traceVector = v := by
  simp [traceVectors]

end TauCeti.NewformLabelPrefix

namespace HeckeRing.GL2.Newform

open TauCeti Module

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **Newforms spanning a line are alone with their prefix**: if the newforms with the label
prefix of `f` span a line, then a newform `g` with this prefix is `f`. -/
theorem eq_of_finrank_newformSpan_eq_one {f g : Newform N k}
    (h : finrank ℂ (f.labelPrefix.newformSpan N k) = 1) (hg : g.labelPrefix = f.labelPrefix) :
    g = f := by
  rw [NewformLabelPrefix.finrank_newformSpan, Nat.card_eq_one_iff_unique] at h
  exact congrArg Subtype.val (h.1.elim ⟨g, hg⟩ ⟨f, rfl⟩)

/-! ### The index of the orbit -/

/-- **The index of the Galois orbit** of `f` among the orbits of the newforms with its label
prefix: the position of the trace vector of `f`, counted from `0`, when the trace vectors with this
prefix are listed in increasing order (`Finset.orderIsoOfFin`). It is the position of the orbit of
`f` when these orbits are listed in increasing order of their trace vectors, and it is written in
base `26` with the digits `a, …, z`. -/
def orbitIndex (f : Newform N k) : ℕ :=
  ((f.labelPrefix.traceVectors N k).orderIsoOfFin rfl).symm
    ⟨f.traceVector, NewformLabelPrefix.mem_traceVectors.mpr ⟨f, rfl, rfl⟩⟩

/-- The index of `f` is the position of its trace vector among the trace vectors with any label
prefix `p` equal to that of `f`. -/
private theorem orbitIndex_eq_of_labelPrefix_eq {f : Newform N k} {p : NewformLabelPrefix}
    (hp : f.labelPrefix = p) :
    f.orbitIndex = ((p.traceVectors N k).orderIsoOfFin rfl).symm
      ⟨f.traceVector, NewformLabelPrefix.mem_traceVectors.mpr ⟨f, hp, rfl⟩⟩ := by
  subst hp
  rfl

/-- **For newforms with one label prefix, the index lists the Galois orbits in the order of their
trace vectors.** -/
theorem orbitIndex_lt_orbitIndex_iff {f g : Newform N k} (h : g.labelPrefix = f.labelPrefix) :
    g.orbitIndex < f.orbitIndex ↔ g.traceVector < f.traceVector := by
  rw [orbitIndex_eq_of_labelPrefix_eq h, orbitIndex_eq_of_labelPrefix_eq (f := f) rfl,
    Fin.val_fin_lt, OrderIso.lt_iff_lt]
  exact Subtype.mk_lt_mk

/-- For newforms with one label prefix, the index is monotone in the trace vector. -/
theorem orbitIndex_le_orbitIndex_iff {f g : Newform N k} (h : g.labelPrefix = f.labelPrefix) :
    g.orbitIndex ≤ f.orbitIndex ↔ g.traceVector ≤ f.traceVector :=
  not_lt.symm.trans ((orbitIndex_lt_orbitIndex_iff h.symm).not.trans not_lt)

/-- **For newforms with one label prefix, the index labels the Galois orbits**: two of them have
the same index exactly when they are Galois conjugate. -/
theorem orbitIndex_eq_orbitIndex_iff {f g : Newform N k} (h : g.labelPrefix = f.labelPrefix) :
    g.orbitIndex = f.orbitIndex ↔ g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f := by
  rw [← traceVector_eq_traceVector_iff, le_antisymm_iff, le_antisymm_iff,
    orbitIndex_le_orbitIndex_iff h, orbitIndex_le_orbitIndex_iff h.symm]

/-- The index of a newform is that of its Galois conjugates. -/
@[simp]
theorem orbitIndex_smul (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k) : (σ • f).orbitIndex = f.orbitIndex :=
  (orbitIndex_eq_orbitIndex_iff (labelPrefix_smul σ f)).mpr (MulAction.mem_orbit f σ)

/-- **Orbits of smaller degree come first**: for newforms with one label prefix, an orbit of
smaller degree `[K_f : ℚ]` has a smaller index, since the trace vectors start with the degree. -/
theorem orbitIndex_lt_orbitIndex_of_finrank_lt {f g : Newform N k}
    (h : g.labelPrefix = f.labelPrefix)
    (hfg : finrank ℚ (CoefficientField g) < finrank ℚ (CoefficientField f)) :
    g.orbitIndex < f.orbitIndex :=
  (orbitIndex_lt_orbitIndex_iff h).mpr
    (traceVector_lt_traceVector_of_traceCoeff_one_lt (by simpa using hfg))

/-- The index of `f` is less than the number of trace vectors with its label prefix, that is, the
number of Galois orbits of the newforms with this prefix. -/
theorem orbitIndex_lt_card (f : Newform N k) :
    f.orbitIndex < #(f.labelPrefix.traceVectors N k) :=
  Fin.is_lt _

/-- **The indices of the orbits with a label prefix are `0, 1, …, n - 1`**, where `n` is the
number of trace vectors with this prefix, one for each Galois orbit. -/
theorem exists_orbitIndex_eq {p : NewformLabelPrefix} {n : ℕ} (hn : n < #(p.traceVectors N k)) :
    ∃ g : Newform N k, g.labelPrefix = p ∧ g.orbitIndex = n := by
  obtain ⟨g, hg, hv⟩ :=
    NewformLabelPrefix.mem_traceVectors.mp ((p.traceVectors N k).orderIsoOfFin rfl ⟨n, hn⟩).property
  -- the trace vector of `g`, as an element of the trace vectors with prefix `p`, is the `n`-th one
  have hv' : (⟨g.traceVector, NewformLabelPrefix.mem_traceVectors.mpr ⟨g, hg, rfl⟩⟩ :
      p.traceVectors N k) = (p.traceVectors N k).orderIsoOfFin rfl ⟨n, hn⟩ :=
    Subtype.ext hv
  exact ⟨g, hg, by rw [orbitIndex_eq_of_labelPrefix_eq hg, hv', OrderIso.symm_apply_apply]⟩

/-! ### Labels -/

/-- **The label `N.k.a.x`** of a newform `f`: its label prefix `N.k.a` (`labelPrefix`) and the
index `x` of its Galois orbit among the newforms with this prefix (`orbitIndex`). -/
def label (f : Newform N k) : NewformLabel :=
  { f.labelPrefix with orbit := f.orbitIndex }

/-- The label of `f` extends its label prefix. -/
@[simp]
theorem label_toNewformLabelPrefix (f : Newform N k) :
    f.label.toNewformLabelPrefix = f.labelPrefix :=
  (rfl)

/-- The last component of the label of `f` is the index of its Galois orbit. -/
@[simp]
theorem label_orbit (f : Newform N k) : f.label.orbit = f.orbitIndex :=
  (rfl)

/-- The label of a newform is that of its Galois conjugates. -/
@[simp]
theorem label_smul (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k) : (σ • f).label = f.label := by
  rw [label, label, labelPrefix_smul, orbitIndex_smul]

/-- **The label labels the Galois orbits**: two newforms of level `N` and weight `k` have the same
label exactly when they are Galois conjugate. -/
theorem label_eq_label_iff {f g : Newform N k} :
    g.label = f.label ↔ g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ by rw [← hσ, label_smul]⟩
  have hp : g.labelPrefix = f.labelPrefix := congrArg NewformLabel.toNewformLabelPrefix h
  exact (orbitIndex_eq_orbitIndex_iff hp).mp (congrArg NewformLabel.orbit h)

/-- **The first orbit for trivial nebentypus**: a newform `f` of trivial nebentypus whose Galois
orbit contains every newform with its label prefix has the label `N.k.a.a`. -/
theorem label_eq_of_forall_mem_orbit {f : Newform N k} (hχ : f.χ = 1)
    (h : ∀ g : Newform N k, g.labelPrefix = f.labelPrefix → g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f) :
    f.label = ⟨⟨N, k, 0⟩, 0⟩ := by
  refine NewformLabel.ext f.labelPrefix_level f.labelPrefix_weight
    (labelPrefix_charOrbit_eq_zero_iff.mpr hχ) (?_ : f.orbitIndex = 0)
  -- the trace vectors with the prefix of `f` are all that of `f`, so there is at most one
  have hcard : #(f.labelPrefix.traceVectors N k) ≤ 1 := Finset.card_le_one.mpr fun v hv w hw ↦ by
    obtain ⟨g, hg, rfl⟩ := NewformLabelPrefix.mem_traceVectors.mp hv
    obtain ⟨g', hg', rfl⟩ := NewformLabelPrefix.mem_traceVectors.mp hw
    rw [traceVector_eq_traceVector_iff.mpr (h g hg), traceVector_eq_traceVector_iff.mpr (h g' hg')]
  exact Nat.lt_one_iff.mp (f.orbitIndex_lt_card.trans_le hcard)

/-! ### Checks -/

/-- A newform of level `11`, weight `2` and trivial nebentypus whose label prefix has a
one-dimensional span of newforms, as the rational newform of level `11` has, is the only newform
with its prefix. Its Galois orbit consists of newforms with this prefix, so its first trace
coefficient is `[K_f : ℚ] = 1`, and its label is `11.2.a.a`. -/
example {f : Newform 11 2} (hχ : f.χ = 1) (h : finrank ℂ (f.labelPrefix.newformSpan 11 2) = 1) :
    f.traceCoeff 1 = 1 ∧ toString f.label = "11.2.a.a" := by
  have hf (g : Newform 11 2) (hg : g.labelPrefix = f.labelPrefix) : g = f :=
    eq_of_finrank_newformSpan_eq_one h hg
  refine ⟨?_, ?_⟩
  · have horbit : Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f) = 1 := by
      refine Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun a b ↦ Subtype.ext ?_⟩, ⟨⟨f, MulAction.mem_orbit_self f⟩⟩⟩
      obtain ⟨σ, hσ⟩ := a.property
      obtain ⟨τ, hτ⟩ := b.property
      rw [← hσ, ← hτ]
      exact (hf _ (labelPrefix_smul σ f)).trans (hf _ (labelPrefix_smul τ f)).symm
    rw [traceCoeff_one, ← natCard_orbit, horbit, Nat.cast_one]
  rw [label_eq_of_forall_mem_orbit hχ fun g hg ↦ by rw [hf g hg]; exact MulAction.mem_orbit_self f,
    NewformLabel.toString_eq]
  simp [toString, Nat.letterCode_of_lt, Nat.repr_of_ge, Nat.repr_of_lt, Int.repr_eq_ite,
    Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_two.mpr rfl]

/-- Position `26` is written `ba`, as in the label `N.k.a.ba` of the twenty-seventh orbit. -/
example : toString (⟨⟨11, 2, 0⟩, 26⟩ : NewformLabel) = "11.2.a.ba" := by
  rw [NewformLabel.toString_eq]
  simp [toString, Nat.letterCode_of_lt, Nat.letterCode_of_le, Nat.repr_of_ge, Nat.repr_of_lt,
    Int.repr_eq_ite, Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_two.mpr rfl]

end HeckeRing.GL2.Newform
