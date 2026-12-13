/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.LetterCode
public import TauCeti.NumberTheory.ModularForms.Newforms.Label.Newspace
public import TauCeti.NumberTheory.ModularForms.Newforms.TraceForm
import Std.Data.String.ToInt
import Std.Data.String.ToNat

/-!
# The labels `N.k.a.x` of newforms

A newform `f` of level `N`, weight `k` and nebentypus `χ` is labelled `N.k.a.x`, in the form of
the LMFDB's labels. The prefix `N.k.a` (`HeckeRing.GL2.Newform.labelPrefix`) records the level, the
weight and the Galois orbit `[χ]` of the nebentypus, labelled with the trivial orbit first and the
others in the lexicographic order of their character-trace vectors
(`DirichletCharacter.galoisOrbitIndex`). The last component `x` labels the Galois orbit of `f`
among the newforms with the same prefix (`TauCeti.NewformLabelPrefix.newforms`). These orbits are
listed in the lexicographic order of their trace vectors `(a₁, …, a_B)`
(`HeckeRing.GL2.Newform.traceVector`), the coefficients of their trace forms up to the Sturm bound
`B = TauCeti.sturmBound N k = max 0 ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`, and `x` is the position of the
orbit of `f`, counted from `0` and written in base `26` with the digits `a, …, z`
(`Nat.letterCode`).

The trace vector of `f` is the same for all members of its Galois orbit
(`HeckeRing.GL2.Newform.traceVector_smul`), and it separates the orbits
(`HeckeRing.GL2.Newform.traceVector_eq_traceVector_iff`). Its first entry is the degree
`[K_f : ℚ]` (`HeckeRing.GL2.Newform.traceCoeff_one`), so the orbits are listed by degree first. As
distinct orbits already differ in an entry `aₙ` with `n ≤ B`, longer vectors of traces would list
them in the same order. Hence the label labels the Galois orbits: two newforms of level `N` and
weight `k` have the same label exactly when they are Galois conjugate
(`HeckeRing.GL2.Newform.label_eq_label_iff`).

## Main definitions

* `TauCeti.NewformLabelPrefix.traceVectors N k p`: the trace vectors of the newforms with label
  prefix `p`, one for each of their Galois orbits.
* `HeckeRing.GL2.Newform.orbitIndex f`: the position of the Galois orbit of `f` among the orbits
  of the newforms with its label prefix, counted from `0`.
* `TauCeti.NewformLabelPrefix.orbitIndexEquiv N k p`: the numbering of the Galois orbits of the
  newforms with label prefix `p` by their indices.
* `TauCeti.NewformLabel`, `HeckeRing.GL2.Newform.label f`: the label `N.k.a.x` of `f`, written
  out by `TauCeti.NewformLabel.toString`.

## Main results

* `HeckeRing.GL2.Newform.orbitIndex_lt_orbitIndex_iff`: for newforms with one label prefix, the
  index lists the orbits in the order of their trace vectors, so by degree first
  (`HeckeRing.GL2.Newform.orbitIndex_lt_orbitIndex_of_finrank_lt`).
* `HeckeRing.GL2.Newform.orbitIndex_lt_card`, `HeckeRing.GL2.Newform.exists_orbitIndex_eq`: the
  indices of the orbits with a label prefix are below the number `n` of orbits, and every number
  below `n` is one, so they are exactly `0, 1, …, n - 1`.
* `TauCeti.NewformLabelPrefix.orbitIndexEquiv_mk`: the numbering sends the orbit of a newform to
  its index.
* `HeckeRing.GL2.Newform.orbitIndex_eq_zero_of_forall_mem_orbit`: a newform whose Galois orbit
  contains every newform with its label prefix has index `0`.
* `HeckeRing.GL2.Newform.label_eq_label_iff`: two newforms have the same label exactly when they
  are Galois conjugate.
* `TauCeti.NewformLabel.toString_injective`: distinct labels are written as distinct strings.
* `HeckeRing.GL2.Newform.label_eq_mk_zero_zero_of_chi_eq_one_of_forall_mem_orbit`: a newform of
  trivial nebentypus whose Galois orbit contains every newform with its label prefix has label
  `N.k.a.a`, such as `11.2.a.a`.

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

/-- **Distinct labels are written as distinct strings**: none of the four fields of `N.k.a.x`,
written in decimal or in letters, contains a dot, so splitting the string at its dots recovers
them (`List.splitOn_intercalate`). -/
theorem NewformLabel.toString_injective : Function.Injective NewformLabel.toString := by
  have hn (n : ℕ) : '.' ∉ n.repr.toList := by
    rw [Nat.toList_repr]
    exact fun h ↦ absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h) (by decide)
  have hz (z : ℤ) : '.' ∉ z.repr.toList := by
    rw [Int.repr_eq_ite]
    split
    · exact hn _
    · rw [String.toList_append, List.mem_append, not_or]
      exact ⟨by decide, hn _⟩
  -- the letters `Char.ofNat ('a'.toNat + r)` of the letter codes are not dots
  have hc : ∀ r < 26, '.' ≠ Char.ofNat ('a'.toNat + r) := by decide
  have hl (n : ℕ) : '.' ∉ n.letterCode.toList := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n 26 with h | h
      · rw [Nat.letterCode_of_lt h, String.toList_singleton, List.mem_singleton]
        exact hc n h
      · rw [Nat.letterCode_of_le h, String.toList_append, String.toList_singleton,
          List.mem_append, List.mem_singleton, not_or]
        exact ⟨ih _ (by omega), hc _ (Nat.mod_lt _ (by norm_num))⟩
  -- the characters of `l.toString`, split at the dots, are those of the four fields
  have hsplit (l : NewformLabel) : l.toString.toList.splitOn '.' = [l.level.repr.toList,
      l.weight.repr.toList, l.charOrbit.letterCode.toList, l.orbit.letterCode.toList] := by
    refine Eq.trans (congrArg (List.splitOn '.') ?_) (List.splitOn_intercalate '.'
      (by simp only [List.forall_mem_cons]; exact ⟨hn _, hz _, hl _, hl _, by simp⟩)
      (List.cons_ne_nil _ _))
    simp [NewformLabel.toString, ToString.toString]
  intro l l' h
  have hl' := hsplit l
  rw [h, hsplit l'] at hl'
  simp only [List.cons.injEq, String.toList_inj, Nat.repr_inj, Int.repr_inj,
    Nat.letterCode_injective.eq_iff, and_true] at hl'
  exact (NewformLabel.ext hl'.1 hl'.2.1 hl'.2.2.1 hl'.2.2.2).symm

end TauCeti

namespace TauCeti.NewformLabelPrefix

open HeckeRing.GL2

variable {N : ℕ} [NeZero N] {k : ℤ}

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
number of Galois orbits of the newforms with this prefix. With `exists_orbitIndex_eq`, the indices
with this prefix are exactly the numbers below it. -/
theorem orbitIndex_lt_card (f : Newform N k) :
    f.orbitIndex < #(f.labelPrefix.traceVectors N k) :=
  Fin.is_lt _

/-- **Every number below the number of orbits with a label prefix is an index**: for `n` less than
the number of trace vectors with prefix `p`, one for each Galois orbit, some newform with prefix
`p` has index `n`. With `orbitIndex_lt_card`, the indices with prefix `p` are exactly
`0, 1, …, n - 1`, where `n` is the number of orbits. -/
theorem exists_orbitIndex_eq {p : NewformLabelPrefix} {n : ℕ} (hn : n < #(p.traceVectors N k)) :
    ∃ g : Newform N k, g.labelPrefix = p ∧ g.orbitIndex = n := by
  obtain ⟨g, hg, hv⟩ :=
    NewformLabelPrefix.mem_traceVectors.mp ((p.traceVectors N k).orderIsoOfFin rfl ⟨n, hn⟩).property
  -- the trace vector of `g`, as an element of the trace vectors with prefix `p`, is the `n`-th one
  have hv' : (⟨g.traceVector, NewformLabelPrefix.mem_traceVectors.mpr ⟨g, hg, rfl⟩⟩ :
      p.traceVectors N k) = (p.traceVectors N k).orderIsoOfFin rfl ⟨n, hn⟩ :=
    Subtype.ext hv
  exact ⟨g, hg, by rw [orbitIndex_eq_of_labelPrefix_eq hg, hv', OrderIso.symm_apply_apply]⟩

/-- **A newform whose Galois orbit holds every newform with its label prefix has index `0`**,
whatever its nebentypus: all the newforms with this prefix have its trace vector
(`traceVector_eq_traceVector_iff`), so there is only one orbit. -/
theorem orbitIndex_eq_zero_of_forall_mem_orbit {f : Newform N k}
    (h : ∀ g : Newform N k, g.labelPrefix = f.labelPrefix → g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f) :
    f.orbitIndex = 0 := by
  -- the trace vectors with the prefix of `f` are all that of `f`, so there is at most one
  have hcard : #(f.labelPrefix.traceVectors N k) ≤ 1 := Finset.card_le_one.mpr fun v hv w hw ↦ by
    obtain ⟨g, hg, rfl⟩ := NewformLabelPrefix.mem_traceVectors.mp hv
    obtain ⟨g', hg', rfl⟩ := NewformLabelPrefix.mem_traceVectors.mp hw
    rw [traceVector_eq_traceVector_iff.mpr (h g hg), traceVector_eq_traceVector_iff.mpr (h g' hg')]
  exact Nat.lt_one_iff.mp (f.orbitIndex_lt_card.trans_le hcard)

end HeckeRing.GL2.Newform

namespace TauCeti.NewformLabelPrefix

open HeckeRing.GL2

variable {N : ℕ} [NeZero N] {k : ℤ}

variable (N k) in
/-- **The numbering of the Galois orbits with a label prefix**: the Galois orbits of the newforms
with label prefix `p` correspond to `0, 1, …, n - 1`, where `n` is the number of trace vectors with
this prefix. The orbit of `g` goes to the position of its trace vector, the index of `g`
(`orbitIndexEquiv_mk`). -/
def orbitIndexEquiv (p : NewformLabelPrefix) :
    MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k) ≃ Fin #(p.traceVectors N k) :=
  -- the trace vector of an orbit, which determines the orbit and is any trace vector with `p`
  .trans (.ofBijective (Quotient.lift (s := MulAction.orbitRel (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k))
      (fun g ↦ ⟨(g : Newform N k).traceVector,
        mem_traceVectors.mpr ⟨g, mem_newforms.mp g.property, rfl⟩⟩)
      fun _ g ⟨σ, hσ⟩ ↦ by
        subst hσ
        simp only [SubMulAction.val_smul, Newform.traceVector_smul])
    ⟨by
      rintro ⟨g⟩ ⟨g'⟩ h
      have h' : (g : Newform N k).traceVector = (g' : Newform N k).traceVector :=
        congrArg Subtype.val h
      obtain ⟨σ, hσ⟩ := Newform.traceVector_eq_traceVector_iff.mp h'
      exact Quotient.sound ⟨σ, Subtype.ext hσ⟩,
    fun v ↦ by
      obtain ⟨g, hg, hv⟩ := mem_traceVectors.mp v.property
      exact ⟨⟦⟨g, mem_newforms.mpr hg⟩⟧, Subtype.ext hv⟩⟩)
    ((p.traceVectors N k).orderIsoOfFin rfl).symm.toEquiv

/-- The numbering sends the Galois orbit of a newform with label prefix `p` to its index. -/
@[simp]
theorem orbitIndexEquiv_mk {p : NewformLabelPrefix} (g : p.newforms N k) :
    (p.orbitIndexEquiv N k ⟦g⟧ : ℕ) = (g : Newform N k).orbitIndex := by
  rw [Newform.orbitIndex_eq_of_labelPrefix_eq (mem_newforms.mp g.property)]
  rfl

end TauCeti.NewformLabelPrefix

namespace HeckeRing.GL2.Newform

open TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}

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
  have hp := congrArg NewformLabel.toNewformLabelPrefix h
  have ho := congrArg NewformLabel.orbit h
  rw [label_toNewformLabelPrefix, label_toNewformLabelPrefix] at hp
  rw [label_orbit, label_orbit] at ho
  exact (orbitIndex_eq_orbitIndex_iff hp).mp ho

/-- **The first orbit for trivial nebentypus**: a newform `f` of trivial nebentypus whose Galois
orbit contains every newform with its label prefix has the label `N.k.a.a`. The orbit index is
`0` for any nebentypus (`orbitIndex_eq_zero_of_forall_mem_orbit`); trivial nebentypus gives the
character letter `a` (`labelPrefix_eq_mk_zero_iff`). -/
theorem label_eq_mk_zero_zero_of_chi_eq_one_of_forall_mem_orbit {f : Newform N k} (hχ : f.χ = 1)
    (h : ∀ g : Newform N k, g.labelPrefix = f.labelPrefix → g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f) :
    f.label = ⟨⟨N, k, 0⟩, 0⟩ := by
  rw [label, orbitIndex_eq_zero_of_forall_mem_orbit h, labelPrefix_eq_mk_zero_iff.mpr hχ]

/-! ### Checks -/

/-- Position `26` is written `ba`, as in the label `N.k.a.ba` of the twenty-seventh orbit. -/
example : toString (⟨⟨11, 2, 0⟩, 26⟩ : NewformLabel) = "11.2.a.ba" := by
  rw [NewformLabel.toString_eq, Nat.letterCode_of_lt (n := 0) (by decide),
    Nat.letterCode_of_le (n := 26) le_rfl, Nat.letterCode_of_lt (n := 26 / 26) (by decide)]
  -- `decide` cannot unfold `Nat.repr`, so the decimal digits come from core's lemmas
  simp only [Nat.toString_eq_repr, Int.toString_eq_repr, Int.repr_eq_ite, Int.reduceLE,
    ite_true, Int.reduceToNat, Nat.repr_eq_repr_append_repr (n := 11) (by decide),
    Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 2) (by decide),
    Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_two.mpr rfl]
  decide

end HeckeRing.GL2.Newform
