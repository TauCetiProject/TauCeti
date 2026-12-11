/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.LetterCode
public import TauCeti.NumberTheory.ModularForms.Newforms.Label
public import TauCeti.NumberTheory.ModularForms.Newforms.TraceForm

import TauCeti.GroupTheory.GroupAction.Orbit.Finsum

/-!
# The labels `N.k.a.x` of newforms

The LMFDB labels a newform `f` of level `N`, weight `k` and nebentypus `χ` by `N.k.a.x`. The
prefix `N.k.a` (`HeckeRing.GL2.Newform.labelPrefix`) names the newspace `S_k^new(N, [χ])` of the
newforms of level `N` and weight `k` whose nebentypus lies in the Galois orbit `[χ]`. The last
component `x` labels the Galois orbit of `f` inside its newspace. The orbits of a newspace are
listed in the lexicographic order of their trace vectors `(a₁, …, a_B)`, the coefficients of
their trace forms up to the Sturm bound `B = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`, and `x` is the position
of the orbit of `f`, counted from `0` and written in base `26` with the digits `a, …, z`
(`Nat.letterCode`).

The trace vector of `f` is the same for all members of its Galois orbit
(`HeckeRing.GL2.Newform.traceForm_smul`), and by the Sturm bound it separates the orbits
(`HeckeRing.GL2.Newform.exists_galoisConjugate_eq_of_forall_qExpansion_coeff_traceForm_eq`). Its
first entry is the degree `[K_f : ℚ]` (`HeckeRing.GL2.Newform.qExpansion_coeff_one_traceForm`), so
the orbits are listed by dimension first. As distinct orbits already differ in an entry `aₙ` with
`n ≤ B`, longer vectors of traces would list them in the same order. Hence the label labels the
Galois orbits: two newforms of level `N` and weight `k` have the same label exactly when they are
Galois conjugate (`HeckeRing.GL2.Newform.label_eq_label_iff`).

The Galois conjugates of `f` have the label prefix of `f`
(`HeckeRing.GL2.Newform.labelPrefix_smul`), so the newforms of a newspace are a union of Galois
orbits. The newforms are linearly independent, so the dimension of the newspace is their number,
and the degrees of its orbits sum to it
(`HeckeRing.GL2.Newform.sum_natCard_orbit_eq_finrank_newspace`).

## Main definitions

* `HeckeRing.GL2.Newform.traceVector f`: the trace vector `(a₁, …, a_B)` of `f`, as integers,
  compared lexicographically.
* `HeckeRing.GL2.Newform.newformsOfLabelPrefix N k p`: the newforms with label prefix `p`, permuted
  by the automorphisms of `ℂ`.
* `HeckeRing.GL2.Newform.newspace N k p`: the newspace `S_k^new(N, [χ])` named by `p`, the span of
  these newforms.
* `HeckeRing.GL2.Newform.orbitIndex f`: the position of the Galois orbit of `f` among the orbits
  of its newspace, counted from `0`.
* `TauCeti.NewformLabel`, `HeckeRing.GL2.Newform.label f`: the label `N.k.a.x` of `f`, written
  out by `TauCeti.NewformLabel.toString`.

## Main results

* `HeckeRing.GL2.Newform.traceVector_eq_traceVector_iff`: the trace vector separates the Galois
  orbits.
* `HeckeRing.GL2.Newform.sum_natCard_orbit_eq_finrank_newspace`: **completeness in a newspace**,
  the degrees `[K_g : ℚ]` of the Galois orbits of a newspace sum to its dimension, so orbits
  whose degrees reach it are all of them
  (`HeckeRing.GL2.Newform.eq_univ_of_sum_natCard_orbit_eq_finrank_newspace`).
* `HeckeRing.GL2.Newform.orbitIndex_lt_orbitIndex_iff`: in a newspace, the index lists the orbits
  in the order of their trace vectors, so by dimension first
  (`HeckeRing.GL2.Newform.orbitIndex_lt_orbitIndex_of_finrank_lt`).
* `HeckeRing.GL2.Newform.exists_orbitIndex_eq`: the indices of the orbits of a newspace are
  `0, 1, …, n - 1`, where `n` is the number of orbits.
* `HeckeRing.GL2.Newform.label_eq_label_iff`: two newforms have the same label exactly when they
  are Galois conjugate.
* `HeckeRing.GL2.Newform.label_eq_of_forall_mem_orbit`: a newform of trivial nebentypus whose
  Galois orbit fills its newspace has label `N.k.a.a`, such as `11.2.a.a`.

## References

* The LMFDB Collaboration, *Labels for classical modular forms*,
  <https://www.lmfdb.org/knowledge/show/cmf.label>.
* A. J. Best, J. Bober, A. R. Booker, E. Costa, J. E. Cremona, M. Derickx, M. Lee,
  D. Lowry-Duda, D. Roe, A. V. Sutherland, J. Voight, *Computing classical modular forms*, in
  *Arithmetic Geometry, Number Theory, and Computation*, Simons Symp., Springer, 2021, 131–213.
-/

public section

noncomputable section

namespace TauCeti

/-- The **label `N.k.a.x`** of a Galois orbit of classical newforms: the prefix `N.k.a` of its
newspace and the index `x` of the orbit inside the newspace, which the LMFDB writes in base `26`
with the digits `a, …, z`. -/
@[ext]
structure NewformLabel extends NewformLabelPrefix where
  /-- The index of the Galois orbit inside its newspace `S_k^new(N, [χ])`, counted from `0`. -/
  orbit : ℕ

/-- The label written out as `N.k.a.x`, with the indices of the character orbit and of the
newform orbit in letter code (`Nat.letterCode`). -/
def NewformLabel.toString (l : NewformLabel) : String :=
  s!"{l.level}.{l.weight}.{l.charOrbit.letterCode}.{l.orbit.letterCode}"

instance : ToString NewformLabel :=
  ⟨NewformLabel.toString⟩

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

/-- The **trace vector** `(a₁, …, a_B)` of `f`: the coefficients of its trace form up to the
Sturm bound `B = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋`, as integers, compared lexicographically. -/
def traceVector (f : Newform N k) : Lex (Fin ((k * (Gamma1 N).index).toNat / 12) → ℤ) :=
  toLex fun i ↦ f.traceCoeff ((i : ℕ) + 1)

/-- The entries of the trace vector are the coefficients `a₁, …, a_B` of the trace form. -/
theorem ofLex_traceVector_apply (f : Newform N k) (i : Fin ((k * (Gamma1 N).index).toNat / 12)) :
    ofLex f.traceVector i = f.traceCoeff ((i : ℕ) + 1) :=
  (rfl)

/-- The trace vector is the same for Galois conjugate newforms. -/
@[simp]
theorem traceVector_smul (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k) :
    (σ • f).traceVector = f.traceVector :=
  congrArg toLex (funext fun _ ↦ traceCoeff_smul σ f _)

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
      rw [ofLex_traceVector_apply, ofLex_traceVector_apply, Fin.val_mk,
        Nat.sub_add_cancel (show 1 ≤ n from hn)] at hi
      rw [← intCast_traceCoeff, ← intCast_traceCoeff, hi]
  rw [orbit_eq_range_galoisConjugate]
  exact Set.mem_range_self φ

/-! ### The newforms of a newspace -/

/-- **Galois conjugates lie in one newspace**: `σ • f` has the label prefix of `f`, since its
nebentypus `σ ∘ χ` is Galois conjugate to the nebentypus `χ` of `f`. -/
@[simp]
theorem labelPrefix_smul (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k) :
    (σ • f).labelPrefix = f.labelPrefix := by
  have h : (σ • f).dirichletLift = f.dirichletLift.ringHomComp (σ : ℂ →+* ℂ) :=
    MulChar.ext fun u ↦ by simp [dirichletLift_def]
  exact labelPrefix_eq_labelPrefix_iff.mpr
    ⟨rfl, h ▸ f.dirichletLift.ringHomComp_mem_galoisOrbit (σ : ℂ →+* ℂ).injective⟩

variable (N k) in
/-- The newforms of level `N` and weight `k` with label prefix `p`: those of the newspace
`S_k^new(N, [χ])` named by `p`. The automorphisms of `ℂ` permute them (`labelPrefix_smul`). -/
def newformsOfLabelPrefix (p : NewformLabelPrefix) : SubMulAction (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) where
  carrier := {g | g.labelPrefix = p}
  smul_mem' σ g hg := (labelPrefix_smul σ g).trans hg

/-- A newform has label prefix `p` exactly when it is one of the newforms of `p`. -/
@[simp]
theorem mem_newformsOfLabelPrefix {p : NewformLabelPrefix} {g : Newform N k} :
    g ∈ newformsOfLabelPrefix N k p ↔ g.labelPrefix = p :=
  Iff.rfl

variable (N k) in
/-- **The newspace `S_k^new(N, [χ])` named by the label prefix `p`**: the span of the newforms with
label prefix `p`, the newforms of level `N` and weight `k` whose nebentypus lies in the Galois
orbit `[χ]` named by `p`. -/
def newspace (p : NewformLabelPrefix) : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Submodule.span ℂ ((fun g : Newform N k ↦ g.toCuspForm) '' newformsOfLabelPrefix N k p)

/-- **The dimension of a newspace is the number of its newforms**, which are linearly independent
(`linearIndependent_toCuspForm`). -/
theorem finrank_newspace (p : NewformLabelPrefix) :
    finrank ℂ (newspace N k p) = Nat.card (newformsOfLabelPrefix N k p) := by
  have : Fintype (newformsOfLabelPrefix N k p) := Fintype.ofFinite _
  rw [newspace, Set.image_eq_range, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (linearIndependent_toCuspForm.comp _ Subtype.val_injective)

/-- The Galois orbit of a newform among the newforms of its newspace is its whole Galois orbit,
with `[K_g : ℚ]` elements (`natCard_orbit`). -/
theorem natCard_orbit_newformsOfLabelPrefix {p : NewformLabelPrefix}
    (g : newformsOfLabelPrefix N k p) :
    Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) g) = finrank ℚ (CoefficientField (g : Newform N k)) := by
  rw [← natCard_orbit, ← SubMulAction.val_image_orbit,
    Nat.card_image_of_injective Subtype.val_injective]

/-- **Completeness in a newspace** (Diamond–Shurman §6.5): the sizes of the Galois orbits of the
newforms with label prefix `p`, which are their degrees `[K_g : ℚ]`
(`natCard_orbit_newformsOfLabelPrefix`), sum to the dimension of the newspace named by `p`. -/
theorem sum_natCard_orbit_eq_finrank_newspace (p : NewformLabelPrefix)
    [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (newformsOfLabelPrefix N k p))] :
    ∑ ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (newformsOfLabelPrefix N k p),
      Nat.card ω.orbit = finrank ℂ (newspace N k p) := by
  rw [finrank_newspace, MulAction.sum_natCard_orbit]

/-- **Orbits whose degrees fill a newspace are all of its orbits**, since every orbit is
nonempty (`MulAction.eq_univ_of_sum_natCard_orbit_eq`). -/
theorem eq_univ_of_sum_natCard_orbit_eq_finrank_newspace {p : NewformLabelPrefix}
    [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (newformsOfLabelPrefix N k p))]
    {S : Finset (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (newformsOfLabelPrefix N k p))}
    (h : ∑ ω ∈ S, Nat.card ω.orbit = finrank ℂ (newspace N k p)) : S = Finset.univ :=
  MulAction.eq_univ_of_sum_natCard_orbit_eq (h.trans (finrank_newspace p))

/-- **A one-dimensional newspace has one newform**: a newform `g` of the newspace of `f` is `f`. -/
theorem eq_of_finrank_newspace_eq_one {f g : Newform N k}
    (h : finrank ℂ (newspace N k f.labelPrefix) = 1) (hg : g.labelPrefix = f.labelPrefix) :
    g = f := by
  rw [finrank_newspace, Nat.card_eq_one_iff_unique] at h
  exact congrArg Subtype.val (h.1.elim ⟨g, hg⟩ ⟨f, rfl⟩)

/-! ### The index of the orbit in its newspace -/


/-- The trace vectors of the newspace of `f`: those of the newforms with the label prefix of `f`,
one for each Galois orbit of the newspace (`traceVector_eq_traceVector_iff`). -/
def newspaceTraceVectors (f : Newform N k) :
    Finset (Lex (Fin ((k * (Gamma1 N).index).toNat / 12) → ℤ)) :=
  ((Set.toFinite {g : Newform N k | g.labelPrefix = f.labelPrefix}).image traceVector).toFinset

/-- The trace vectors of the newspace of `f` are those of the newforms with the label prefix
of `f`. -/
theorem mem_newspaceTraceVectors {f : Newform N k}
    {v : Lex (Fin ((k * (Gamma1 N).index).toNat / 12) → ℤ)} :
    v ∈ f.newspaceTraceVectors ↔
      ∃ g : Newform N k, g.labelPrefix = f.labelPrefix ∧ g.traceVector = v := by
  simp [newspaceTraceVectors]

/-- Newforms with the same label prefix have the same newspace. -/
theorem newspaceTraceVectors_congr {f g : Newform N k} (h : g.labelPrefix = f.labelPrefix) :
    g.newspaceTraceVectors = f.newspaceTraceVectors := by
  ext v
  simp only [mem_newspaceTraceVectors, h]

open scoped Classical in
/-- **The index of the Galois orbit** of `f` in its newspace: the number of trace vectors of the
newspace below that of `f`. It is the position of the orbit of `f`, counted from `0`, when the
orbits of the newspace are listed in increasing order of their trace vectors. The LMFDB writes it
in base `26` with the digits `a, …, z`. -/
def orbitIndex (f : Newform N k) : ℕ :=
  (f.newspaceTraceVectors.filter (· < f.traceVector)).card

open scoped Classical in
/-- The index of `f` counts the trace vectors of its newspace below that of `f`. -/
theorem orbitIndex_def (f : Newform N k) :
    f.orbitIndex = (f.newspaceTraceVectors.filter (· < f.traceVector)).card :=
  (rfl)

open scoped Classical in
/-- In a finite set of vectors, the numbers of vectors below two vectors compare as the vectors
do, if the first vector is in the set. -/
private theorem card_filter_lt_lt_card_filter_lt_iff {n : ℕ} {s : Finset (Lex (Fin n → ℤ))}
    {x y : Lex (Fin n → ℤ)} (hx : x ∈ s) :
    (s.filter (· < x)).card < (s.filter (· < y)).card ↔ x < y := by
  refine ⟨fun h ↦ not_le.mp fun hyx ↦ h.not_ge (Finset.card_le_card fun z hz ↦ ?_),
    fun hxy ↦ Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ ?_).mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, fun h ↦ (Finset.mem_filter.mp h).2.false⟩)⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans_le hyx⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩

/-- **In a newspace, the index lists the Galois orbits in the order of their trace vectors.** -/
theorem orbitIndex_lt_orbitIndex_iff {f g : Newform N k} (h : g.labelPrefix = f.labelPrefix) :
    g.orbitIndex < f.orbitIndex ↔ g.traceVector < f.traceVector := by
  rw [orbitIndex_def, orbitIndex_def, newspaceTraceVectors_congr h]
  exact card_filter_lt_lt_card_filter_lt_iff (mem_newspaceTraceVectors.mpr ⟨g, h, rfl⟩)

/-- In a newspace, the index is monotone in the trace vector. -/
theorem orbitIndex_le_orbitIndex_iff {f g : Newform N k} (h : g.labelPrefix = f.labelPrefix) :
    g.orbitIndex ≤ f.orbitIndex ↔ g.traceVector ≤ f.traceVector :=
  not_lt.symm.trans ((orbitIndex_lt_orbitIndex_iff h.symm).not.trans not_lt)

/-- **In a newspace, the index labels the Galois orbits**: two newforms of one newspace have the
same index exactly when they are Galois conjugate. -/
theorem orbitIndex_eq_orbitIndex_iff {f g : Newform N k} (h : g.labelPrefix = f.labelPrefix) :
    g.orbitIndex = f.orbitIndex ↔ g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f := by
  rw [← traceVector_eq_traceVector_iff, le_antisymm_iff, le_antisymm_iff,
    orbitIndex_le_orbitIndex_iff h, orbitIndex_le_orbitIndex_iff h.symm]

/-- The index of a newform is that of its Galois conjugates. -/
@[simp]
theorem orbitIndex_smul (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k) : (σ • f).orbitIndex = f.orbitIndex :=
  (orbitIndex_eq_orbitIndex_iff (labelPrefix_smul σ f)).mpr (MulAction.mem_orbit f σ)

/-- **The trace vectors are not empty**: if there is a newform of level `N` and weight `k`, the
Sturm bound `B = ⌊k [SL(2, ℤ) : Γ₁(N)] / 12⌋` is positive, since below it the cusp forms vanish
(`CuspForm.eq_zero_of_mul_index_lt_twelve`) while a newform has `a₁ = 1`. -/
theorem sturm_bound_pos (f : Newform N k) : 0 < (k * (Gamma1 N).index).toNat / 12 := by
  by_contra hB
  have h0 := CuspForm.eq_zero_of_mul_index_lt_twelve (by omega) f.toCuspForm
  simpa [h0, qExpansion_zero] using f.qExpansion_coeff_one

/-- **Orbits of smaller dimension come first**: in a newspace, an orbit of smaller degree
`[K_f : ℚ]` has a smaller index, since the trace vectors start with the degree. -/
theorem orbitIndex_lt_orbitIndex_of_finrank_lt {f g : Newform N k}
    (h : g.labelPrefix = f.labelPrefix)
    (hfg : finrank ℚ (CoefficientField g) < finrank ℚ (CoefficientField f)) :
    g.orbitIndex < f.orbitIndex :=
  (orbitIndex_lt_orbitIndex_iff h).mpr
    ⟨⟨0, f.sturm_bound_pos⟩, fun j hj ↦ (Nat.not_lt_zero _ hj).elim,
      (by simpa using hfg : g.traceCoeff 1 < f.traceCoeff 1)⟩

/-- The index of `f` is less than the number of trace vectors of its newspace, that is, the
number of Galois orbits of the newspace. -/
theorem orbitIndex_lt_card (f : Newform N k) : f.orbitIndex < f.newspaceTraceVectors.card := by
  classical
  rw [orbitIndex_def]
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr
    ⟨f.traceVector, mem_newspaceTraceVectors.mpr ⟨f, rfl, rfl⟩, lt_irrefl _⟩)

/-- **The indices of the orbits of a newspace are `0, 1, …, n - 1`**, where `n` is the number of
trace vectors of the newspace, one for each Galois orbit. -/
theorem exists_orbitIndex_eq (f : Newform N k) {n : ℕ} (hn : n < f.newspaceTraceVectors.card) :
    ∃ g : Newform N k, g.labelPrefix = f.labelPrefix ∧ g.orbitIndex = n := by
  classical
  set s := f.newspaceTraceVectors
  -- counting the smaller vectors maps the `#s` vectors injectively into `{0, …, #s - 1}`
  have hinj : Set.InjOn (fun v ↦ (s.filter (· < v)).card) s := fun v hv w hw hvw ↦
    le_antisymm
      (not_lt.mp fun hwv ↦ ((card_filter_lt_lt_card_filter_lt_iff hw).mpr hwv).ne hvw.symm)
      (not_lt.mp fun hvw' ↦ ((card_filter_lt_lt_card_filter_lt_iff hv).mpr hvw').ne hvw)
  have himage : s.image (fun v ↦ (s.filter (· < v)).card) = Finset.range s.card :=
    Finset.eq_of_subset_of_card_le
      (fun m hm ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (Finset.card_lt_card
          (Finset.filter_ssubset.mpr ⟨v, hv, lt_irrefl v⟩)))
      ((Finset.card_range _).trans_le (Finset.card_image_of_injOn hinj).ge)
  have hn' : n ∈ s.image (fun v ↦ (s.filter (· < v)).card) := by
    rw [himage]
    exact Finset.mem_range.mpr hn
  obtain ⟨v, hv, hvn⟩ := Finset.mem_image.mp hn'
  obtain ⟨g, hg, rfl⟩ := mem_newspaceTraceVectors.mp hv
  refine ⟨g, hg, ?_⟩
  rw [orbitIndex_def, newspaceTraceVectors_congr hg]
  exact hvn

/-! ### Labels -/

/-- **The label `N.k.a.x`** of a newform `f`: the prefix `N.k.a` of its newspace (`labelPrefix`)
and the index `x` of its Galois orbit in the newspace (`orbitIndex`). -/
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

/-- **The label labels the Galois orbits**: two newforms of level `N` and weight `k` have the same
label exactly when they are Galois conjugate. -/
theorem label_eq_label_iff {f g : Newform N k} :
    g.label = f.label ↔ g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · have hp : g.labelPrefix = f.labelPrefix := congrArg NewformLabel.toNewformLabelPrefix h
    exact (orbitIndex_eq_orbitIndex_iff hp).mp (congrArg NewformLabel.orbit h)
  · subst hσ
    rw [label, label, labelPrefix_smul, orbitIndex_smul]

/-- **The first orbit of a newspace of trivial nebentypus**: a newform `f` of trivial nebentypus
whose Galois orbit fills its newspace has the label `N.k.a.a`. -/
theorem label_eq_of_forall_mem_orbit {f : Newform N k} (hχ : f.χ = 1)
    (h : ∀ g : Newform N k, g.labelPrefix = f.labelPrefix → g ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f) :
    f.label = ⟨⟨N, k, 0⟩, 0⟩ := by
  classical
  refine NewformLabel.ext f.labelPrefix_level f.labelPrefix_weight
    (labelPrefix_charOrbit_eq_zero_iff.mpr hχ) (?_ : f.orbitIndex = 0)
  -- no trace vector of the newspace is below that of `f`
  rw [orbitIndex_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv
  obtain ⟨g, hg, rfl⟩ := mem_newspaceTraceVectors.mp hv
  rw [traceVector_eq_traceVector_iff.mpr (h g hg)]
  exact lt_irrefl _

/-! ### Checks -/

/-- A newform of level `11`, weight `2` and trivial nebentypus with a one-dimensional newspace,
as the rational newform of level `11` has, is alone in it. Its Galois orbit lies in the newspace,
so its first trace coefficient is `[K_f : ℚ] = 1`, and its label is `11.2.a.a`. -/
example {f : Newform 11 2} (hχ : f.χ = 1) (h : finrank ℂ (newspace 11 2 f.labelPrefix) = 1) :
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
  rw [label_eq_of_forall_mem_orbit hχ fun g hg ↦ by rw [hf g hg]; exact MulAction.mem_orbit_self f]
  simp [toString, NewformLabel.toString, Nat.letterCode_of_lt, Nat.repr_of_ge, Nat.repr_of_lt,
    Int.repr_eq_ite, Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_two.mpr rfl]

/-- Position `26` is written `ba`, as in the label `N.k.a.ba` of the twenty-seventh orbit. -/
example : toString (⟨⟨11, 2, 0⟩, 26⟩ : NewformLabel) = "11.2.a.ba" := by
  simp [toString, NewformLabel.toString, Nat.letterCode_of_lt, Nat.letterCode_of_le,
    Nat.repr_of_ge, Nat.repr_of_lt, Int.repr_eq_ite, Nat.digitChar_eq_one.mpr rfl,
    Nat.digitChar_eq_two.mpr rfl]

end HeckeRing.GL2.Newform
