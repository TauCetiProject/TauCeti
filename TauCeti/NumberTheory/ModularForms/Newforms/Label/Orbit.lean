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
public import TauCeti.NumberTheory.ModularForms.SturmBound

import TauCeti.GroupTheory.GroupAction.Orbit.Finsum
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis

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
Galois orbits. The prefix `N.k.a` names the newspace `S_k^new(N, [χ])`, the sum of the new
subspaces `S_k(N, ψ)ⁿᵉʷ` over the characters `ψ` in the Galois orbit `[χ]`
(`TauCeti.NewformLabelPrefix.newspace`). The newforms of nebentypus `ψ` span `S_k(N, ψ)ⁿᵉʷ`, so
the newforms with the prefix span the newspace
(`TauCeti.NewformLabelPrefix.newformSpan_eq_newspace`). They are linearly independent, so its
dimension is their number, and the degrees of their orbits sum to it
(`TauCeti.NewformLabelPrefix.sum_natCard_orbit_eq_finrank_newspace`).

## Main definitions

* `HeckeRing.GL2.Newform.traceVector f`: the trace vector `(a₁, …, a_B)` of `f`, the integers
  `HeckeRing.GL2.Newform.traceCoeff f n` for `1 ≤ n ≤ B`, compared lexicographically.
* `TauCeti.NewformLabelPrefix.newforms N k p`: the newforms of level `N` and weight `k` with label
  prefix `p`, permuted by the automorphisms of `ℂ`. Their span is
  `TauCeti.NewformLabelPrefix.newformSpan N k p`, the least subspace containing them
  (`TauCeti.NewformLabelPrefix.newformSpan_le_iff`), and their trace vectors are
  `TauCeti.NewformLabelPrefix.traceVectors N k p`.
* `TauCeti.NewformLabelPrefix.newspace N k p`: the newspace `S_k^new(N, [χ])` named by `p`, the
  sum of `S_k(Γ₁(N))ⁿᵉʷ ⊓ S_k(N, χ)` over the characters `χ` of its Galois orbit.
* `HeckeRing.GL2.Newform.orbitIndex f`: the position of the Galois orbit of `f` among the orbits
  of the newforms with its label prefix, counted from `0`.
* `TauCeti.NewformLabel`, `HeckeRing.GL2.Newform.label f`: the label `N.k.a.x` of `f`, written
  out by `TauCeti.NewformLabel.toString`.

## Main results

* `HeckeRing.GL2.Newform.traceVector_eq_traceVector_iff`: the trace vector separates the Galois
  orbits.
* `TauCeti.NewformLabelPrefix.newformSpan_eq_newspace`: the newforms with label prefix `p` span
  the newspace named by `p`.
* `TauCeti.NewformLabelPrefix.sum_natCard_orbit_eq_finrank_newspace`: the degrees `[K_g : ℚ]` of
  the Galois orbits of the newforms with label prefix `p` sum to the dimension of the newspace, so
  orbits whose degrees reach it are all of them
  (`TauCeti.NewformLabelPrefix.eq_univ_of_sum_natCard_orbit_eq_finrank_newspace`).
* `HeckeRing.GL2.Newform.orbitIndex_lt_orbitIndex_iff`: for newforms with one label prefix, the
  index lists the orbits in the order of their trace vectors, so by degree first
  (`HeckeRing.GL2.Newform.orbitIndex_lt_orbitIndex_of_finrank_lt`).
* `HeckeRing.GL2.Newform.exists_orbitIndex_eq`: the indices of the orbits with a label prefix are
  `0, 1, …, n - 1`, where `n` is the number of orbits.
* `HeckeRing.GL2.Newform.orbitIndex_eq_zero_of_forall_mem_orbit`: a newform whose Galois orbit
  contains every newform with its label prefix has index `0`.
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

end TauCeti

namespace HeckeRing.GL2.Newform

open TauCeti Module CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup

variable {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Trace vectors -/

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
  ⟨⟨0, sturmBound_pos f.ne_zero⟩, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, by simpa using h⟩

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
      simp only [Pi.ofLex_apply, traceVector_apply, Nat.sub_add_cancel (show 1 ≤ n from hn)] at hi
      rw [← intCast_traceCoeff, ← intCast_traceCoeff, hi]
  rw [orbit_eq_range_galoisConjugate]
  exact Set.mem_range_self φ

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
weight `k`. It is the newspace `S_k^new(N, [χ])` of the Galois orbit `[χ]` named by `p`
(`newformSpan_eq_newspace`). -/
def newformSpan (p : NewformLabelPrefix) : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Submodule.span ℂ ((fun g : Newform N k ↦ g.toCuspForm) '' p.newforms N k)

/-- A newform with label prefix `p` lies in the span of the newforms with this prefix. -/
theorem toCuspForm_mem_newformSpan {p : NewformLabelPrefix} {g : Newform N k}
    (hg : g.labelPrefix = p) : g.toCuspForm ∈ p.newformSpan N k :=
  Submodule.subset_span ⟨g, mem_newforms.mpr hg, rfl⟩

/-- **The span of the newforms with label prefix `p` is the least subspace containing them**: it
lies in a subspace `S` exactly when every newform with prefix `p` does. -/
theorem newformSpan_le_iff {p : NewformLabelPrefix}
    {S : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)} :
    p.newformSpan N k ≤ S ↔ ∀ g : Newform N k, g.labelPrefix = p → g.toCuspForm ∈ S := by
  rw [newformSpan, Submodule.span_le, Set.image_subset_iff]
  exact Iff.rfl

/-- **The span of the newforms with a label prefix has their number as its dimension**, since
newforms are linearly independent (`HeckeRing.GL2.Newform.linearIndependent_toCuspForm`). -/
theorem finrank_newformSpan (p : NewformLabelPrefix) :
    finrank ℂ (p.newformSpan N k) = Nat.card (p.newforms N k) := by
  have : Fintype (p.newforms N k) := Fintype.ofFinite _
  rw [newformSpan, Set.image_eq_range, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (Newform.linearIndependent_toCuspForm.comp _ Subtype.val_injective)

variable (N k) in
/-- **The newspace `S_k^new(N, [χ])` named by the label prefix `p`**: the sum of the new subspaces
`S_k(N, χ)ⁿᵉʷ = S_k(Γ₁(N))ⁿᵉʷ ⊓ S_k(N, χ)` over the characters `χ` modulo `N` whose prefix
`N.k.a`, with `a` the index of the Galois orbit of `χ`, is `p`. It is `⊥` unless `p` has level `N`
and weight `k`. -/
def newspace (p : NewformLabelPrefix) : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  ⨆ (χ : (ZMod N)ˣ →* ℂˣ)
    (_ : (⟨N, k, DirichletCharacter.galoisOrbitIndex (MulChar.ofUnitHom χ)⟩ :
      NewformLabelPrefix) = p),
    cuspFormsNew N k ⊓ cuspFormCharSpace k χ

/-- **The newforms with label prefix `p` span the newspace named by `p`**: the newforms of
nebentypus `χ` span `S_k(N, χ)ⁿᵉʷ`
(`HeckeRing.GL2.Newform.span_image_toCuspForm_eq_cuspFormsNew_inf_cuspFormCharSpace`), and a
newform has prefix `p` exactly when its nebentypus is one of the characters of `p`. -/
theorem newformSpan_eq_newspace (p : NewformLabelPrefix) : p.newformSpan N k = p.newspace N k := by
  -- a newform has prefix `p` exactly when its nebentypus has prefix `p`
  have hp : (p.newforms N k : Set (Newform N k)) = ⋃ (χ : (ZMod N)ˣ →* ℂˣ)
      (_ : (⟨N, k, DirichletCharacter.galoisOrbitIndex (MulChar.ofUnitHom χ)⟩ :
        NewformLabelPrefix) = p), {g | g.χ = χ} := by
    ext g
    simp only [SetLike.mem_coe, mem_newforms, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    have hg : (⟨N, k, DirichletCharacter.galoisOrbitIndex (MulChar.ofUnitHom g.χ)⟩ :
        NewformLabelPrefix) = g.labelPrefix :=
      NewformLabelPrefix.ext g.labelPrefix_level.symm g.labelPrefix_weight.symm
        (by rw [Newform.labelPrefix_charOrbit, Newform.dirichletLift_def])
    refine ⟨fun h ↦ ⟨g.χ, hg.trans h, rfl⟩, fun ⟨χ, h, hχ⟩ ↦ ?_⟩
    subst hχ
    exact hg.symm.trans h
  rw [newformSpan, newspace, hp, Set.image_iUnion₂, Submodule.span_iUnion₂]
  simp_rw [Newform.span_image_toCuspForm_eq_cuspFormsNew_inf_cuspFormCharSpace]

/-- **The dimension of the newspace named by `p` is the number of newforms with prefix `p`**
(`newformSpan_eq_newspace`, `finrank_newformSpan`). -/
theorem finrank_newspace (p : NewformLabelPrefix) :
    finrank ℂ (p.newspace N k) = Nat.card (p.newforms N k) := by
  rw [← newformSpan_eq_newspace, finrank_newformSpan]

/-- The Galois orbit of a newform among the newforms with its label prefix is its whole Galois
orbit, with `[K_g : ℚ]` elements (`HeckeRing.GL2.Newform.natCard_orbit`). -/
theorem natCard_orbit_newforms {p : NewformLabelPrefix} (g : p.newforms N k) :
    Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) g) = finrank ℚ (CoefficientField (g : Newform N k)) := by
  rw [← Newform.natCard_orbit, ← SubMulAction.val_image_orbit,
    Nat.card_image_of_injective Subtype.val_injective]

/-- **The degrees of the Galois orbits of the newforms with label prefix `p` sum to the dimension
of the newspace named by `p`**: the orbits have `[K_g : ℚ]` elements (`natCard_orbit_newforms`)
and partition these newforms, whose number is the dimension of the newspace
(`finrank_newspace`). -/
theorem sum_natCard_orbit_eq_finrank_newspace (p : NewformLabelPrefix)
    [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k))] :
    ∑ ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k),
      Nat.card ω.orbit = finrank ℂ (p.newspace N k) := by
  rw [finrank_newspace, MulAction.sum_natCard_orbit]

/-- **Orbits whose degrees fill the newspace are all of the orbits**, since every orbit is
nonempty (`MulAction.eq_univ_of_sum_natCard_orbit_eq`). -/
theorem eq_univ_of_sum_natCard_orbit_eq_finrank_newspace {p : NewformLabelPrefix}
    [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k))]
    {S : Finset (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k))}
    (h : ∑ ω ∈ S, Nat.card ω.orbit = finrank ℂ (p.newspace N k)) : S = Finset.univ :=
  MulAction.eq_univ_of_sum_natCard_orbit_eq (h.trans (finrank_newspace p))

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

/-- **A newform with a one-dimensional newspace is alone with its prefix**: if the newspace named
by the label prefix of `f` is a line, then a newform `g` with this prefix is `f`. -/
theorem eq_of_finrank_newspace_eq_one {f g : Newform N k}
    (h : finrank ℂ (f.labelPrefix.newspace N k) = 1) (hg : g.labelPrefix = f.labelPrefix) :
    g = f := by
  rw [NewformLabelPrefix.finrank_newspace, Nat.card_eq_one_iff_unique] at h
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
orbit contains every newform with its label prefix has the label `N.k.a.a`. The orbit index is
`0` for any nebentypus (`orbitIndex_eq_zero_of_forall_mem_orbit`); trivial nebentypus gives the
character letter `a`. -/
theorem label_eq_of_forall_mem_orbit {f : Newform N k} (hχ : f.χ = 1)
    (h : ∀ g : Newform N k, g.labelPrefix = f.labelPrefix → g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f) :
    f.label = ⟨⟨N, k, 0⟩, 0⟩ :=
  NewformLabel.ext f.labelPrefix_level f.labelPrefix_weight
    (labelPrefix_charOrbit_eq_zero_iff.mpr hχ) (orbitIndex_eq_zero_of_forall_mem_orbit h)

/-! ### Checks -/

/-- A newform of level `11`, weight `2` and trivial nebentypus whose label prefix names a
one-dimensional newspace, as the rational newform of level `11` has, is the only newform with its
prefix. Its Galois orbit consists of newforms with this prefix, so its first trace
coefficient is `[K_f : ℚ] = 1`, and its label is `11.2.a.a`. -/
example {f : Newform 11 2} (hχ : f.χ = 1) (h : finrank ℂ (f.labelPrefix.newspace 11 2) = 1) :
    f.traceCoeff 1 = 1 ∧ toString f.label = "11.2.a.a" := by
  have hf (g : Newform 11 2) (hg : g.labelPrefix = f.labelPrefix) : g = f :=
    eq_of_finrank_newspace_eq_one h hg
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
