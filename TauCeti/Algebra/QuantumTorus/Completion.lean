/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Grading
public import TauCeti.Algebra.PositiveDegrees.Map
public import TauCeti.Algebra.PositiveDegrees.Grading
public import TauCeti.RingTheory.FilteredAlgebra.AlgHom
public import TauCeti.Algebra.Lie.Graded.Subalgebra
public import TauCeti.Algebra.Lie.Filtered.BCH

import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.Algebra.Lie.RestrictScalars

/-!
# Positive subalgebras, completions, and conjugation actions on based quantum tori

Given positive degree data `(L, P, δ)` (`TauCeti.PositiveDegrees L`), the positive subalgebra of
`TauCeti.QuantumTorus R L u Λ` is the `R`-span of the monomials `z^p` with `p ∈ P`
(`TauCeti.QuantumTorus.positiveSubalgebra`). It carries the degree filtration
`TauCeti.QuantumTorus.positiveFiltration` by two-sided ideals, and both lattice maps along
`TauCeti.PositiveDegreeMap` and coefficient ring homomorphisms extend continuously to the filtered
completions (`TauCeti.QuantumTorus.mapCompletionLattice` and
`TauCeti.QuantumTorus.mapCompletionRingHom`).

The strictly positive elements form a graded `R`-Lie algebra under the associative commutator
(`TauCeti.QuantumTorus.strictlyPositiveLieSubalgebra`), acting by filtration-raising derivations on
the positive subalgebra. Over a commutative `ℚ`-algebra, this action integrates via
`TauCeti.AlgFiltration.completedBCHAction` to an action of the completed BCH group on the
completed positive subalgebra by `R`-algebra automorphisms
(`TauCeti.QuantumTorus.completedConjugationAction`), acting at each finite order by conjugation
by exponentials and intertwining coefficient maps.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(iii), for the positive subalgebra, its completion, and the conjugation action.
-/

public section

namespace TauCeti.QuantumTorus

open scoped Pointwise

section Support

/-- The basis support of a product in `QuantumTorus` is contained in the sum of the factor
supports. -/
theorem support_basis_repr_mul_subset {R L : Type*} [CommSemiring R] [AddCommGroup L]
    [DecidableEq L] {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L}
    (f g : QuantumTorus R L u Λ) :
    ((basis u Λ).repr (f * g)).support ⊆
      ((basis u Λ).repr f).support + ((basis u Λ).repr g).support := by
  intro c hc
  have h1 : Multiplicative.ofAdd c ∈
      ((TwistedMonoidAlgebra.basis R (Multiplicative L) (factorSet u Λ)).repr (f * g)).support := by
    simpa only [Finsupp.mem_support_iff, ← basis_repr_apply] using hc
  have h2 := TwistedMonoidAlgebra.support_repr_mul_subset f g h1
  rw [Finset.mem_mul] at h2
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  rw [Finset.mem_add]
  refine ⟨a.toAdd, ?_, b.toAdd, ?_, ?_⟩
  · simpa only [Finsupp.mem_support_iff, basis_repr_apply, ofAdd_toAdd] using ha
  · simpa only [Finsupp.mem_support_iff, basis_repr_apply, ofAdd_toAdd] using hb
  · exact congrArg Multiplicative.toAdd hab

end Support

section PositiveSubalgebra

variable {R L : Type*} [CommSemiring R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L)

/-- The positive subalgebra of `QuantumTorus R L u Λ`, spanned by normalized monomials whose
exponents belong to `d.monoid`. -/
noncomputable def positiveSubalgebra : Subalgebra R (QuantumTorus R L u Λ) where
  carrier := {x | ∀ a ∈ ((basis u Λ).repr x).support, a ∈ d.monoid}
  mul_mem' {x y} hx hy c hc := by
    classical
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset x y hc)
    exact d.monoid.add_mem (hx a ha) (hy b hb)
  one_mem' a ha := by
    rw [basis_repr_one] at ha
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha)]
    exact d.monoid.zero_mem
  add_mem' {x y} hx hy a ha := by
    classical
    rw [map_add] at ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h
    · exact hx a h
    · exact hy a h
  zero_mem' a ha := by simp at ha
  algebraMap_mem' r a ha := by
    rw [basis_repr_algebraMap] at ha
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha)]
    exact d.monoid.zero_mem

variable {d u Λ}

/-- Membership in the positive subalgebra is support containment in `d.monoid`. -/
@[simp]
theorem mem_positiveSubalgebra_iff (x : QuantumTorus R L u Λ) :
    x ∈ positiveSubalgebra d u Λ ↔ ∀ a ∈ ((basis u Λ).repr x).support, a ∈ d.monoid :=
  Iff.rfl

/-- A normalized monomial with exponent in `d.monoid` belongs to `positiveSubalgebra d u Λ`. -/
theorem monomial_mem_positiveSubalgebra {a : L} (ha : a ∈ d.monoid) :
    monomial u Λ a ∈ positiveSubalgebra d u Λ := by
  intro b hb
  rw [basis_repr_monomial] at hb
  rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]

/-- The positive subalgebra is the `R`-span of the monomials with exponents in `d.monoid`. -/
theorem positiveSubalgebra_eq_span :
    (positiveSubalgebra d u Λ).toSubmodule =
      Submodule.span R (monomial u Λ '' (d.monoid : Set L)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [Subalgebra.mem_toSubmodule, mem_positiveSubalgebra_iff] at hx
    have hlin := (basis u Λ).linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    rw [← hlin]
    refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨a, hx a ha, (basis_apply a).symm⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact monomial_mem_positiveSubalgebra ha

/-- A normalized monomial viewed as an element of the positive subalgebra. -/
noncomputable def positiveMonomial (d : PositiveDegrees L) (u : Rˣ)
    (Λ : LinearMap.BilinForm ℤ L) (a : L) (ha : a ∈ d.monoid) :
    positiveSubalgebra d u Λ :=
  ⟨monomial u Λ a, monomial_mem_positiveSubalgebra ha⟩

@[simp]
theorem coe_positiveMonomial {a : L} (ha : a ∈ d.monoid) :
    (positiveMonomial d u Λ a ha : QuantumTorus R L u Λ) = monomial u Λ a :=
  (rfl)

private theorem sum_attach_positiveMonomial (x : positiveSubalgebra d u Λ) :
    ∑ a ∈ ((basis u Λ).repr x.val).support.attach,
      ((basis u Λ).repr x.val) a.val • positiveMonomial d u Λ a.val (x.property a.val a.property) =
        x := by
  apply Subtype.ext
  change (positiveSubalgebra d u Λ).val
      (∑ a ∈ ((basis u Λ).repr x.val).support.attach,
        ((basis u Λ).repr x.val) a.val •
          positiveMonomial d u Λ a.val (x.property a.val a.property)) = x.val
  rw [map_sum (positiveSubalgebra d u Λ).val]
  simp only [map_smul, Subalgebra.coe_val, coe_positiveMonomial, ← basis_apply]
  rw [Finset.sum_attach (f := fun a ↦ ((basis u Λ).repr x.val) a • (basis u Λ) a)]
  have hlin := (basis u Λ).linearCombination_repr x.val
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
  exact hlin

@[simp]
theorem positiveMonomial_zero :
    positiveMonomial d u Λ 0 d.monoid.zero_mem = 1 :=
  Subtype.ext monomial_zero

@[simp]
theorem positiveMonomial_mul {a b : L} (ha : a ∈ d.monoid) (hb : b ∈ d.monoid) :
    positiveMonomial d u Λ a ha * positiveMonomial d u Λ b hb =
      ((u ^ (Λ a b) : Rˣ) : R) • positiveMonomial d u Λ (a + b) (d.monoid.add_mem ha hb) :=
  Subtype.ext (monomial_mul_monomial a b)

@[simp]
theorem positiveMonomial_pow (hΛ : Λ.IsAlt) {a : L} (ha : a ∈ d.monoid) (n : ℕ) :
    positiveMonomial d u Λ a ha ^ n =
      positiveMonomial d u Λ (n • a) (d.monoid.nsmul_mem ha n) :=
  Subtype.ext (monomial_pow hΛ a n)

/-- Two algebra homomorphisms out of the positive subalgebra agree when they agree on all
positive monomials. -/
theorem positiveSubalgebra_algHom_ext {B : Type*} [Semiring B] [Algebra R B]
    {f g : positiveSubalgebra d u Λ →ₐ[R] B}
    (h : ∀ a (ha : a ∈ d.monoid),
      f (positiveMonomial d u Λ a ha) = g (positiveMonomial d u Λ a ha)) :
    f = g := by
  ext ⟨x, hx⟩
  rw [← sum_attach_positiveMonomial ⟨x, hx⟩, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [map_smul, h a.val (hx a.val a.property)]

/-- Two ring homomorphisms out of the positive subalgebra agree when they agree on scalars and
all positive monomials. -/
theorem positiveSubalgebra_ringHom_ext {B : Type*} [Semiring B]
    {f g : positiveSubalgebra d u Λ →+* B}
    (hr : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hm : ∀ a (ha : a ∈ d.monoid),
      f (positiveMonomial d u Λ a ha) = g (positiveMonomial d u Λ a ha)) :
    f = g := by
  ext ⟨x, hx⟩
  rw [← sum_attach_positiveMonomial ⟨x, hx⟩, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Algebra.smul_def, map_mul, hr, hm]

end PositiveSubalgebra

section Filtration

variable {R L : Type*} [CommRing R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L)

private def positiveFiltrationIdeal (k : ℕ) : Ideal (positiveSubalgebra d u Λ) where
  carrier := {x | ∀ a ∈ ((basis u Λ).repr x.val).support, (k : ℤ) ≤ d.degree a}
  zero_mem' a ha := by simp at ha
  add_mem' {x y} hx hy a ha := by
    classical
    rw [Subalgebra.coe_add, map_add] at ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h
    · exact hx a h
    · exact hy a h
  smul_mem' c {x} hx a ha := by
    classical
    rw [smul_eq_mul, Subalgebra.coe_mul] at ha
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset c.val x.val ha)
    have hpc : 0 ≤ d.degree p := d.degree_nonneg (c.property p hp)
    have hqx : (k : ℤ) ≤ d.degree q := hx q hq
    rw [map_add]
    omega

/-- The degree filtration on `positiveSubalgebra d u Λ`, where filtration order `k` requires every
supported exponent to have `δ(a) ≥ k`. -/
noncomputable def positiveFiltration : AlgFiltration (positiveSubalgebra d u Λ) where
  ideal := positiveFiltrationIdeal d u Λ
  isTwoSided k := ⟨fun {x} y hx a ha ↦ by
    classical
    rw [Subalgebra.coe_mul] at ha
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset x.val y.val ha)
    have hpx : (k : ℤ) ≤ d.degree p := hx p hp
    have hqy : 0 ≤ d.degree q := d.degree_nonneg (y.property q hq)
    rw [map_add]
    omega⟩
  antitone k l hkl x hx a ha := (Int.ofNat_le.mpr hkl).trans (hx a ha)
  ideal_zero := by
    refine top_unique fun x _ a ha ↦ ?_
    exact d.degree_nonneg (x.property a ha)
  mul_mem {a b x y} hx hy c hc := by
    classical
    rw [Subalgebra.coe_mul] at hc
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset x.val y.val hc)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hx p hp) (hy q hq)

variable {d u Λ}

/-- Membership in the order-`k` ideal of `positiveFiltration d u Λ`. -/
@[simp]
theorem mem_positiveFiltration_ideal_iff (k : ℕ) (x : positiveSubalgebra d u Λ) :
    x ∈ (positiveFiltration d u Λ).ideal k ↔
      ∀ a ∈ ((basis u Λ).repr x.val).support, (k : ℤ) ≤ d.degree a :=
  Iff.rfl

/-- A nonzero monomial belongs to the order-`k` ideal iff its degree is at least `k`. -/
theorem positiveMonomial_mem_positiveFiltration_ideal_iff (k : ℕ) {a : L} (ha : a ∈ d.monoid) :
    positiveMonomial d u Λ a ha ∈ (positiveFiltration d u Λ).ideal k ↔
      (k : ℤ) ≤ d.degree a ∨ (1 : R) = 0 := by
  rw [mem_positiveFiltration_ideal_iff, coe_positiveMonomial, basis_repr_monomial]
  by_cases h1 : (1 : R) = 0
  · simp [h1]
  · simp [Finsupp.support_single, h1]

/-- Any scalar multiple of a positive monomial of degree at least `k` lies in the order-`k`
ideal. -/
theorem smul_positiveMonomial_mem_positiveFiltration_ideal {k : ℕ} (r : R) {a : L}
    (ha : a ∈ d.monoid) (hdeg : (k : ℤ) ≤ d.degree a) :
    r • positiveMonomial d u Λ a ha ∈ (positiveFiltration d u Λ).ideal k := by
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _
    ((positiveMonomial_mem_positiveFiltration_ideal_iff k ha).mpr (Or.inl hdeg))

/-- The degree filtration on the positive subalgebra is separated. -/
theorem positiveFiltration_separated (x : positiveSubalgebra d u Λ)
    (hx : ∀ k : ℕ, x ∈ (positiveFiltration d u Λ).ideal k) : x = 0 := by
  apply Subtype.ext
  apply (basis u Λ).repr.injective
  ext a
  by_contra ha
  have hmem : a ∈ ((basis u Λ).repr x.val).support := by simpa using ha
  have hpos : 0 ≤ d.degree a := d.degree_nonneg (x.property a hmem)
  have hlt := hx ((d.degree a).toNat + 1) a hmem
  omega

end Filtration

section PositiveAndCompletionMaps

variable {R S T L L' L'' : Type*} [CommRing R] [CommRing S] [CommRing T]
  [AddCommGroup L] [AddCommGroup L'] [AddCommGroup L'']
  {d : PositiveDegrees L} {e : PositiveDegrees L'} {f : PositiveDegrees L''}

section Lattice

variable (u : Rˣ) {Λ : LinearMap.BilinForm ℤ L} {Λ' : LinearMap.BilinForm ℤ L'}
  {Λ'' : LinearMap.BilinForm ℤ L''}

/-- A positive degree map preserving the form preserves membership in the positive subalgebra. -/
theorem mapLattice_mem_positiveSubalgebra (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) {x : QuantumTorus R L u Λ}
    (hx : x ∈ positiveSubalgebra d u Λ) :
    mapLattice u T.toAddMonoidHom hΛ x ∈ positiveSubalgebra e u Λ' := by
  rw [← Subalgebra.mem_toSubmodule, positiveSubalgebra_eq_span] at hx ⊢
  refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  obtain ⟨a, ha, rfl⟩ := h
  rw [mapLattice_monomial]
  exact Submodule.subset_span ⟨T a, T.map_mem ha, rfl⟩

/-- Restrict a form-preserving positive degree map to an algebra homomorphism of positive
subalgebras. -/
noncomputable def mapPositiveLattice (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) :
    positiveSubalgebra d u Λ →ₐ[R] positiveSubalgebra e u Λ' where
  toRingHom := ((mapLattice u T.toAddMonoidHom hΛ).toRingHom.comp
    (positiveSubalgebra d u Λ).val.toRingHom).codRestrict _
      (fun x ↦ mapLattice_mem_positiveSubalgebra u T hΛ x.property)
  commutes' r := Subtype.ext ((mapLattice u T.toAddMonoidHom hΛ).commutes r)

@[simp]
theorem coe_mapPositiveLattice (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) (x : positiveSubalgebra d u Λ) :
    (mapPositiveLattice u T hΛ x : QuantumTorus R L' u Λ') =
      mapLattice u T.toAddMonoidHom hΛ x.val :=
  (rfl)

@[simp]
theorem mapPositiveLattice_positiveMonomial (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) (a : L) (ha : a ∈ d.monoid) :
    mapPositiveLattice u T hΛ (positiveMonomial d u Λ a ha) =
      positiveMonomial e u Λ' (T a) (T.map_mem ha) :=
  Subtype.ext (mapLattice_monomial u T.toAddMonoidHom hΛ a)

@[simp]
theorem mapPositiveLattice_id :
    mapPositiveLattice u (PositiveDegreeMap.id d) (Λ := Λ) (Λ' := Λ) (fun _ _ ↦ by simp) =
      AlgHom.id R (positiveSubalgebra d u Λ) := by
  apply positiveSubalgebra_algHom_ext
  intro a ha
  simp

theorem mapPositiveLattice_comp (U : PositiveDegreeMap e f) (T : PositiveDegreeMap d e)
    (hΛ' : ∀ a b, Λ'' (U a) (U b) = Λ' a b) (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) :
    (mapPositiveLattice u U hΛ').comp (mapPositiveLattice u T hΛ) =
      mapPositiveLattice u (U.comp T) (Λ := Λ) (Λ' := Λ'')
        (fun a b ↦ by
          simpa [PositiveDegreeMap.comp_apply] using (hΛ' (T a) (T b)).trans (hΛ a b)) := by
  apply positiveSubalgebra_algHom_ext
  intro a ha
  simp

/-- The cutoff modulus of a `PositiveDegreeMap` controls the degree filtration under
`mapPositiveLattice`. -/
theorem positiveFiltration_le_comap_mapPositiveLattice (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) (k : ℕ) :
    (positiveFiltration d u Λ).ideal (T.modulus k + 1) ≤
      ((positiveFiltration e u Λ').ideal (k + 1)).comap (mapPositiveLattice u T hΛ).toRingHom := by
  intro ⟨x, hx⟩ hxmem
  change (mapPositiveLattice u T hΛ) ⟨x, hx⟩ ∈ (positiveFiltration e u Λ').ideal (k + 1)
  rw [← sum_attach_positiveMonomial ⟨x, hx⟩, map_sum]
  refine Ideal.sum_mem _ fun a _ ↦ ?_
  rw [map_smul, mapPositiveLattice_positiveMonomial]
  have hdeg : (k + 1 : ℕ) ≤ e.degree (T a.val) := by
    have ha1 := hxmem a.val a.property
    have hgt := T.degree_gt k (hx a.val a.property) (by omega)
    omega
  exact smul_positiveMonomial_mem_positiveFiltration_ideal _ (T.map_mem (hx a.val a.property))
    (by exact_mod_cast hdeg)

/-- Extend a form-preserving positive degree map to the completed positive subalgebras. -/
noncomputable def mapCompletionLattice (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) :
    (positiveFiltration d u Λ).completion →ₐ[R] (positiveFiltration e u Λ').completion :=
  (positiveFiltration d u Λ).mapCompletionₐ (positiveFiltration e u Λ')
    (mapPositiveLattice u T hΛ) T.modulus T.monotone_modulus
    (positiveFiltration_le_comap_mapPositiveLattice u T hΛ)

@[simp]
theorem mapCompletionLattice_toCompletion (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) (x : positiveSubalgebra d u Λ) :
    mapCompletionLattice u T hΛ ((positiveFiltration d u Λ).toCompletion x) =
      (positiveFiltration e u Λ').toCompletion (mapPositiveLattice u T hΛ x) :=
  AlgFiltration.mapCompletionₐ_toCompletion ..

theorem projection_mapCompletionLattice (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) (k : ℕ)
    (x : (positiveFiltration d u Λ).completion) :
    (positiveFiltration e u Λ').projection k (mapCompletionLattice u T hΛ x) =
      Ideal.quotientMap (I := (positiveFiltration d u Λ).ideal (T.modulus k + 1))
        ((positiveFiltration e u Λ').ideal (k + 1)) (mapPositiveLattice u T hΛ).toRingHom
        (positiveFiltration_le_comap_mapPositiveLattice u T hΛ k)
        ((positiveFiltration d u Λ).projection (T.modulus k) x) :=
  AlgFiltration.projection_mapCompletionₐ ..

@[simp]
theorem mapCompletionLattice_id :
    mapCompletionLattice u (PositiveDegreeMap.id d) (Λ := Λ) (Λ' := Λ) (fun _ _ ↦ by simp) =
      AlgHom.id R (positiveFiltration d u Λ).completion := by
  apply AlgHom.toRingHom_injective
  refine RingHom.ext fun x ↦ (positiveFiltration d u Λ).completion_ext fun k ↦ ?_
  simp only [RingHom.coe_coe, projection_mapCompletionLattice, AlgHom.coe_id, id_eq]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    ((positiveFiltration d u Λ).projection ((PositiveDegreeMap.id d).modulus k) x)
  have hl : k ≤ (PositiveDegreeMap.id d).modulus k := (PositiveDegreeMap.id_modulus (d := d) k).ge
  have hk : (positiveFiltration d u Λ).projection k x =
      Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) a := by
    rw [← (positiveFiltration d u Λ).factor_projection hl x, ← ha, Ideal.Quotient.factor_mk]
  rw [← ha, hk, Ideal.quotientMap_mk]
  simp

theorem mapCompletionLattice_comp (U : PositiveDegreeMap e f) (T : PositiveDegreeMap d e)
    (hΛ' : ∀ a b, Λ'' (U a) (U b) = Λ' a b) (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) :
    (mapCompletionLattice u U hΛ').comp (mapCompletionLattice u T hΛ) =
      mapCompletionLattice u (U.comp T) (Λ := Λ) (Λ' := Λ'')
        (fun a b ↦ by
          simpa [PositiveDegreeMap.comp_apply] using (hΛ' (T a) (T b)).trans (hΛ a b)) := by
  apply AlgHom.toRingHom_injective
  refine RingHom.ext fun x ↦ (positiveFiltration f u Λ'').completion_ext fun k ↦ ?_
  simp only [RingHom.coe_coe, AlgHom.comp_apply, projection_mapCompletionLattice]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    ((positiveFiltration d u Λ).projection (T.modulus (U.modulus k)) x)
  have hl : (U.comp T).modulus k ≤ T.modulus (U.modulus k) :=
    (PositiveDegreeMap.comp_modulus U T k).le
  have hcomp : (positiveFiltration d u Λ).projection ((U.comp T).modulus k) x =
      Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal ((U.comp T).modulus k + 1)) a := by
    rw [← (positiveFiltration d u Λ).factor_projection hl x, ← ha, Ideal.Quotient.factor_mk]
  rw [← ha, hcomp, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  congr 1
  exact AlgHom.congr_fun (mapPositiveLattice_comp u U T hΛ' hΛ) a

end Lattice

section Coefficient

variable {u : Rˣ} {u' : Sˣ} {u'' : Tˣ} (Λ : LinearMap.BilinForm ℤ L)

/-- A coefficient ring homomorphism preserves membership in the positive subalgebra. -/
theorem mapRingHom_mem_positiveSubalgebra (φ : R →+* S) (hφ : φ (u : R) = u')
    {x : QuantumTorus R L u Λ} (hx : x ∈ positiveSubalgebra d u Λ) :
    mapRingHom Λ φ hφ x ∈ positiveSubalgebra d u' Λ := by
  intro a ha
  apply hx a
  by_contra hna
  have h0 : (basis u Λ).repr x a = 0 := by simpa using hna
  have h1 : (basis u' Λ).repr (mapRingHom Λ φ hφ x) a = 0 := by
    rw [basis_repr_mapRingHom, h0, map_zero]
  exact (Finsupp.mem_support_iff.mp ha) h1

/-- Restrict a coefficient ring homomorphism to the positive subalgebras. -/
noncomputable def mapPositiveRingHom (φ : R →+* S) (hφ : φ (u : R) = u') :
    positiveSubalgebra d u Λ →+* positiveSubalgebra d u' Λ :=
  ((mapRingHom Λ φ hφ).comp (positiveSubalgebra d u Λ).val.toRingHom).codRestrict _
    (fun x ↦ mapRingHom_mem_positiveSubalgebra Λ φ hφ x.property)

@[simp]
theorem coe_mapPositiveRingHom (φ : R →+* S) (hφ : φ (u : R) = u')
    (x : positiveSubalgebra d u Λ) :
    (mapPositiveRingHom Λ φ hφ x : QuantumTorus S L u' Λ) = mapRingHom Λ φ hφ x.val :=
  (rfl)

@[simp]
theorem mapPositiveRingHom_algebraMap (φ : R →+* S) (hφ : φ (u : R) = u') (r : R) :
    mapPositiveRingHom Λ φ hφ (algebraMap R (positiveSubalgebra d u Λ) r) =
      algebraMap S (positiveSubalgebra d u' Λ) (φ r) :=
  Subtype.ext (mapRingHom_algebraMap Λ φ hφ r)

@[simp]
theorem mapPositiveRingHom_positiveMonomial (φ : R →+* S) (hφ : φ (u : R) = u')
    (a : L) (ha : a ∈ d.monoid) :
    mapPositiveRingHom Λ φ hφ (positiveMonomial d u Λ a ha) =
      positiveMonomial d u' Λ a ha :=
  Subtype.ext (mapRingHom_monomial Λ φ hφ a)

/-- Coefficient maps are `φ`-semilinear on the positive subalgebra. -/
theorem mapPositiveRingHom_smul (φ : R →+* S) (hφ : φ (u : R) = u') (r : R)
    (x : positiveSubalgebra d u Λ) :
    mapPositiveRingHom Λ φ hφ (r • x) = φ r • mapPositiveRingHom Λ φ hφ x := by
  rw [Algebra.smul_def, map_mul, mapPositiveRingHom_algebraMap, Algebra.smul_def]

@[simp]
theorem mapPositiveRingHom_id :
    mapPositiveRingHom (d := d) Λ (RingHom.id R) (rfl : RingHom.id R (u : R) = u) =
      RingHom.id (positiveSubalgebra d u Λ) := by
  apply positiveSubalgebra_ringHom_ext <;> simp

theorem mapPositiveRingHom_comp (ψ : S →+* T) (hψ : ψ (u' : S) = u'')
    (φ : R →+* S) (hφ : φ (u : R) = u') :
    (mapPositiveRingHom (d := d) Λ ψ hψ).comp (mapPositiveRingHom (d := d) Λ φ hφ) =
      mapPositiveRingHom (d := d) Λ (ψ.comp φ) (by simp [hφ, hψ]) := by
  apply positiveSubalgebra_ringHom_ext <;> simp

/-- Coefficient maps preserve the degree filtration on the positive subalgebra at every order. -/
theorem positiveFiltration_le_comap_mapPositiveRingHom (φ : R →+* S) (hφ : φ (u : R) = u')
    (k : ℕ) :
    (positiveFiltration d u Λ).ideal k ≤
      ((positiveFiltration d u' Λ).ideal k).comap (mapPositiveRingHom Λ φ hφ) := by
  intro x hx a ha
  apply hx a
  by_contra hna
  have h0 : (basis u Λ).repr x.val a = 0 := by simpa using hna
  have h1 : (basis u' Λ).repr (mapPositiveRingHom Λ φ hφ x).val a = 0 := by
    rw [coe_mapPositiveRingHom, basis_repr_mapRingHom, h0, map_zero]
  exact (Finsupp.mem_support_iff.mp ha) h1

/-- Extend a coefficient ring homomorphism continuously to the completed positive subalgebras. -/
noncomputable def mapCompletionRingHom (φ : R →+* S) (hφ : φ (u : R) = u') :
    (positiveFiltration d u Λ).completion →+* (positiveFiltration d u' Λ).completion :=
  (positiveFiltration d u Λ).mapCompletion (positiveFiltration d u' Λ)
    (mapPositiveRingHom Λ φ hφ) id monotone_id
    (fun k ↦ positiveFiltration_le_comap_mapPositiveRingHom Λ φ hφ (k + 1))

@[simp]
theorem mapCompletionRingHom_toCompletion (φ : R →+* S) (hφ : φ (u : R) = u')
    (x : positiveSubalgebra d u Λ) :
    mapCompletionRingHom Λ φ hφ ((positiveFiltration d u Λ).toCompletion x) =
      (positiveFiltration d u' Λ).toCompletion (mapPositiveRingHom Λ φ hφ x) :=
  AlgFiltration.mapCompletion_toCompletion ..

theorem projection_mapCompletionRingHom (φ : R →+* S) (hφ : φ (u : R) = u') (k : ℕ)
    (x : (positiveFiltration d u Λ).completion) :
    (positiveFiltration d u' Λ).projection k (mapCompletionRingHom (d := d) Λ φ hφ x) =
      Ideal.quotientMap (I := (positiveFiltration d u Λ).ideal (k + 1))
        ((positiveFiltration d u' Λ).ideal (k + 1)) (mapPositiveRingHom (d := d) Λ φ hφ)
        (positiveFiltration_le_comap_mapPositiveRingHom (d := d) Λ φ hφ (k + 1))
        ((positiveFiltration d u Λ).projection k x) :=
  AlgFiltration.projection_mapCompletion ..

@[simp]
theorem mapCompletionRingHom_id :
    mapCompletionRingHom (d := d) Λ (RingHom.id R) (rfl : RingHom.id R (u : R) = u) =
      RingHom.id (positiveFiltration d u Λ).completion := by
  refine RingHom.ext fun x ↦ (positiveFiltration d u Λ).completion_ext fun k ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((positiveFiltration d u Λ).projection k x)
  simp only [projection_mapCompletionRingHom, RingHom.id_apply, ← ha, Ideal.quotientMap_mk,
    mapPositiveRingHom_id]

theorem mapCompletionRingHom_comp (ψ : S →+* T) (hψ : ψ (u' : S) = u'')
    (φ : R →+* S) (hφ : φ (u : R) = u') :
    (mapCompletionRingHom (d := d) Λ ψ hψ).comp (mapCompletionRingHom (d := d) Λ φ hφ) =
      mapCompletionRingHom (d := d) Λ (ψ.comp φ) (by simp [hφ, hψ]) := by
  refine RingHom.ext fun x ↦ (positiveFiltration d u'' Λ).completion_ext fun k ↦ ?_
  simp only [RingHom.comp_apply, projection_mapCompletionRingHom]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((positiveFiltration d u Λ).projection k x)
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  congr 1
  exact RingHom.congr_fun (mapPositiveRingHom_comp Λ ψ hψ φ hφ) a

/-- Completed coefficient maps and completed lattice maps commute. -/
theorem mapCompletionRingHom_mapCompletionLattice {Λ' : LinearMap.BilinForm ℤ L'}
    (φ : R →+* S) (hφ : φ (u : R) = u') (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) :
    (mapCompletionRingHom (d := e) Λ' φ hφ).comp (mapCompletionLattice u T hΛ).toRingHom =
      (mapCompletionLattice u' T hΛ).toRingHom.comp (mapCompletionRingHom (d := d) Λ φ hφ) := by
  refine RingHom.ext fun x ↦ (positiveFiltration e u' Λ').completion_ext fun k ↦ ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    projection_mapCompletionRingHom, projection_mapCompletionLattice]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    ((positiveFiltration d u Λ).projection (T.modulus k) x)
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk]
  congr 1
  apply Subtype.ext
  exact mapRingHom_mapLattice_apply φ hφ T.toAddMonoidHom hΛ a.val

end Coefficient

end PositiveAndCompletionMaps

section StrictlyPositiveLie

variable {R L : Type*} [CommRing R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L)

/-- The `R`-submodule of strictly positive elements in `positiveSubalgebra d u Λ`, consisting of
linear combinations of monomials `z^p` with `p ∈ P \ {0}`. Equipped with the commutator bracket,
it forms a graded `R`-Lie algebra. -/
noncomputable def strictlyPositiveLieSubalgebra : Submodule R (positiveSubalgebra d u Λ) where
  carrier := {x | ∀ a ∈ ((basis u Λ).repr x.val).support, a ≠ 0}
  add_mem' {x y} hx hy a ha := by
    classical
    rw [Subalgebra.coe_add, map_add] at ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h
    · exact hx a h
    · exact hy a h
  zero_mem' a ha := by simp at ha
  smul_mem' r {x} hx a ha := by
    classical
    rw [SetLike.val_smul, map_smul] at ha
    exact hx a (Finsupp.support_smul ha)

theorem mul_sub_mul_mem_strictlyPositive {x y : positiveSubalgebra d u Λ}
    (hx : x ∈ strictlyPositiveLieSubalgebra d u Λ)
    (hy : y ∈ strictlyPositiveLieSubalgebra d u Λ) :
    x * y - y * x ∈ strictlyPositiveLieSubalgebra d u Λ := by
  classical
  intro a ha
  rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul, map_sub] at ha
  rcases Finset.mem_union.mp (Finsupp.support_sub ha) with h | h
  · obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset x.val y.val h)
    exact d.add_ne_zero (x.property p hp) (y.property q hq) (hx p hp)
  · obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset y.val x.val h)
    exact d.add_ne_zero (y.property p hp) (x.property q hq) (hy p hp)

noncomputable instance instLieRingStrictlyPositive :
    LieRing (strictlyPositiveLieSubalgebra d u Λ) where
  bracket x y := ⟨x.val * y.val - y.val * x.val,
    mul_sub_mul_mem_strictlyPositive d u Λ x.property y.property⟩
  add_lie x y z := by
    apply Subtype.ext
    change (x.val + y.val) * z.val - z.val * (x.val + y.val) =
      (x.val * z.val - z.val * x.val) + (y.val * z.val - z.val * y.val)
    simp only [add_mul, mul_add]
    abel
  lie_add x y z := by
    apply Subtype.ext
    change x.val * (y.val + z.val) - (y.val + z.val) * x.val =
      (x.val * y.val - y.val * x.val) + (x.val * z.val - z.val * x.val)
    simp only [mul_add, add_mul]
    abel
  lie_self x := by
    apply Subtype.ext
    exact sub_self (x.val * x.val)
  leibniz_lie x y z := by
    apply Subtype.ext
    change x.val * (y.val * z.val - z.val * y.val) - (y.val * z.val - z.val * y.val) * x.val =
      (x.val * y.val - y.val * x.val) * z.val - z.val * (x.val * y.val - y.val * x.val) +
        (y.val * (x.val * z.val - z.val * x.val) - (x.val * z.val - z.val * x.val) * y.val)
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

theorem val_lie_strictlyPositive (x y : strictlyPositiveLieSubalgebra d u Λ) :
    ((⁅x, y⁆ : strictlyPositiveLieSubalgebra d u Λ).val) = x.val * y.val - y.val * x.val :=
  (rfl)

noncomputable instance instLieAlgebraStrictlyPositive :
    LieAlgebra R (strictlyPositiveLieSubalgebra d u Λ) where
  lie_smul r x y := by
    apply Subtype.ext
    change x.val * (r • y.val) - (r • y.val) * x.val = r • (x.val * y.val - y.val * x.val)
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

variable {d u Λ}

@[simp]
theorem mem_strictlyPositiveLieSubalgebra_iff (x : positiveSubalgebra d u Λ) :
    x ∈ strictlyPositiveLieSubalgebra d u Λ ↔ ∀ a ∈ ((basis u Λ).repr x.val).support, a ≠ 0 :=
  Iff.rfl

/-- A nonzero-degree positive monomial as an element of `strictlyPositiveLieSubalgebra`. -/
noncomputable def positiveLieMonomial (d : PositiveDegrees L) (u : Rˣ)
    (Λ : LinearMap.BilinForm ℤ L) (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
    strictlyPositiveLieSubalgebra d u Λ :=
  ⟨positiveMonomial d u Λ n hn, fun a ha ↦ by
    rw [coe_positiveMonomial, basis_repr_monomial] at ha
    rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset ha)]⟩

@[simp]
theorem val_positiveLieMonomial {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
    ((positiveLieMonomial d u Λ n hn hn0 : strictlyPositiveLieSubalgebra d u Λ) :
      positiveSubalgebra d u Λ) = positiveMonomial d u Λ n hn :=
  (rfl)

theorem val_val_positiveLieMonomial {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
    (((positiveLieMonomial d u Λ n hn hn0 : strictlyPositiveLieSubalgebra d u Λ) :
      positiveSubalgebra d u Λ) : QuantumTorus R L u Λ) = monomial u Λ n :=
  (rfl)

/-- The Lie bracket of two positive Lie monomials is given by the commutator formula. -/
theorem positiveLieMonomial_lie (hΛ : Λ.IsAlt) {n n' : L}
    (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (hn' : n' ∈ d.monoid) (hn0' : n' ≠ 0) :
    ⁅positiveLieMonomial d u Λ n hn hn0, positiveLieMonomial d u Λ n' hn' hn0'⁆ =
      (((u ^ Λ n n' : Rˣ) : R) - ((u ^ (-Λ n n') : Rˣ) : R)) •
        positiveLieMonomial d u Λ (n + n') (d.monoid.add_mem hn hn')
          (d.add_ne_zero hn hn' hn0) := by
  apply Subtype.ext
  apply Subtype.ext
  change monomial u Λ n * monomial u Λ n' - monomial u Λ n' * monomial u Λ n = _
  exact monomial_mul_sub_mul_monomial hΛ n n'

variable (d u Λ)

/-- The `L`-grading on `strictlyPositiveLieSubalgebra d u Λ`, induced from `QuantumTorus.grade`. -/
noncomputable def strictlyPositiveGrading (n : L) :
    Submodule R (strictlyPositiveLieSubalgebra d u Λ) :=
  (grade R L u Λ n).comap
    ((positiveSubalgebra d u Λ).val.toLinearMap.comp
      (strictlyPositiveLieSubalgebra d u Λ).subtype)

variable {d u Λ}

@[simp]
theorem mem_strictlyPositiveGrading_iff (n : L) (x : strictlyPositiveLieSubalgebra d u Λ) :
    x ∈ strictlyPositiveGrading d u Λ n ↔ (x.val.val : QuantumTorus R L u Λ) ∈ grade R L u Λ n :=
  Iff.rfl

theorem positiveLieMonomial_mem_strictlyPositiveGrading {n : L} (hn : n ∈ d.monoid)
    (hn0 : n ≠ 0) :
    positiveLieMonomial d u Λ n hn hn0 ∈ strictlyPositiveGrading d u Λ n :=
  monomial_mem_grade n

theorem strictlyPositiveGrading_eq_span_singleton {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
    strictlyPositiveGrading d u Λ n = R ∙ positiveLieMonomial d u Λ n hn hn0 := by
  ext x
  rw [mem_strictlyPositiveGrading_iff, grade_eq_span_singleton, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hr
  · rintro ⟨r, rfl⟩
    exact ⟨r, rfl⟩

/-- The strictly positive Lie algebra grading is positive with respect to `d`. -/
instance instIsPositiveGradingStrictlyPositive :
    IsPositiveGrading d (strictlyPositiveGrading d u Λ) where
  eq_bot n hn := by
    rw [eq_bot_iff]
    intro x hx
    rw [mem_strictlyPositiveGrading_iff, mem_grade_iff] at hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply Subtype.ext
    apply (basis u Λ).repr.injective
    ext a
    by_contra ha
    have hmem : a ∈ ((basis u Λ).repr x.val.val).support := by simpa using ha
    obtain rfl : a = n := hx a hmem
    rcases hn with hnd | rfl
    · exact hnd (x.val.property a hmem)
    · exact (x.property 0 hmem) rfl

section DecompositionAndBracket

variable [DecidableEq L]

noncomputable instance instDecompositionStrictlyPositive :
    DirectSum.Decomposition (strictlyPositiveGrading d u Λ) :=
  TauCeti.DirectSum.Decomposition.restrict (grade R L u Λ) (strictlyPositiveGrading d u Λ)
    ((positiveSubalgebra d u Λ).val.toLinearMap.comp
      (strictlyPositiveLieSubalgebra d u Λ).subtype)
    (Subtype.val_injective.comp Subtype.val_injective)
    (fun n x ↦ mem_strictlyPositiveGrading_iff n x)
    fun n x ↦ by
      refine ⟨⟨⟨DirectSum.decompose (grade R L u Λ) x.val.val n, fun a ha ↦ ?_⟩, fun a ha ↦ ?_⟩,
        rfl⟩
      · have ha' : a = n ∧ a ∈ ((basis u Λ).repr x.val.val).support := by
          simpa [basis_repr_decompose_grade] using ha
        exact x.val.property a ha'.2
      · have ha' : a = n ∧ a ∈ ((basis u Λ).repr x.val.val).support := by
          simpa [basis_repr_decompose_grade] using ha
        exact x.property a ha'.2

instance instGradedBracketStrictlyPositive :
    SetLike.GradedBracket (strictlyPositiveGrading d u Λ) (strictlyPositiveGrading d u Λ) where
  bracket_mem {i j x y} hx hy := by
    let _ := LieRing.ofAssociativeRing (A := QuantumTorus R L u Λ)
    rw [mem_strictlyPositiveGrading_iff] at hx hy ⊢
    change ⁅x.val.val, y.val.val⁆ ∈ grade R L u Λ (i +ᵥ j)
    exact SetLike.GradedBracket.bracket_mem hx hy

noncomputable instance instGradedLieAlgebraStrictlyPositive :
    GradedLieAlgebra (strictlyPositiveGrading d u Λ) where
  toDecomposition := instDecompositionStrictlyPositive
  toGradedBracket := instGradedBracketStrictlyPositive

end DecompositionAndBracket

section Action

/-- The commutator action of the strictly positive Lie algebra on the positive subalgebra. -/
noncomputable scoped instance instLieRingModuleStrictlyPositive :
    LieRingModule (strictlyPositiveLieSubalgebra d u Λ) (positiveSubalgebra d u Λ) where
  bracket x a := x.val * a - a * x.val
  add_lie x y a := by
    change (x.val + y.val) * a - a * (x.val + y.val) =
      (x.val * a - a * x.val) + (y.val * a - a * y.val)
    simp only [add_mul, mul_add]
    abel
  lie_add x a b := by
    change x.val * (a + b) - (a + b) * x.val = (x.val * a - a * x.val) + (x.val * b - b * x.val)
    simp only [mul_add, add_mul]
    abel
  leibniz_lie x y a := by
    change x.val * (y.val * a - a * y.val) - (y.val * a - a * y.val) * x.val =
      (x.val * y.val - y.val * x.val) * a - a * (x.val * y.val - y.val * x.val) +
        (y.val * (x.val * a - a * x.val) - (x.val * a - a * x.val) * y.val)
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

theorem strictlyPositive_lie_eq (x : strictlyPositiveLieSubalgebra d u Λ)
    (a : positiveSubalgebra d u Λ) :
    ⁅x, a⁆ = x.val * a - a * x.val :=
  (rfl)

/-- `R`-linearity of the commutator action on the positive subalgebra. -/
scoped instance instLieModuleStrictlyPositive :
    LieModule R (strictlyPositiveLieSubalgebra d u Λ) (positiveSubalgebra d u Λ) where
  smul_lie r x a := by
    simp only [strictlyPositive_lie_eq, Submodule.coe_smul_of_tower, smul_mul_assoc,
      mul_smul_comm, smul_sub]
  lie_smul r x a := by
    simp only [strictlyPositive_lie_eq, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- The commutator action on the positive subalgebra is a derivation action. -/
noncomputable scoped instance instIsDerivationActionStrictlyPositive :
    IsDerivationAction (strictlyPositiveLieSubalgebra d u Λ) (positiveSubalgebra d u Λ) where
  lie_mul x a b := by
    simp only [strictlyPositive_lie_eq, mul_sub, sub_mul, mul_assoc]
    abel

private theorem lie_piece_mem_filtration {n k : ℕ} {p : L} (hp : (n : ℤ) < d.degree p)
    {x : strictlyPositiveLieSubalgebra d u Λ} (hx : x ∈ strictlyPositiveGrading d u Λ p)
    {a : positiveSubalgebra d u Λ} (ha : a ∈ (positiveFiltration d u Λ).ideal k) :
    ⁅x, a⁆ ∈ (positiveFiltration d u Λ).ideal (n + k + 1) := by
  rw [mem_strictlyPositiveGrading_iff] at hx
  rw [mem_positiveFiltration_ideal_iff] at ha ⊢
  intro c hc
  classical
  rw [strictlyPositive_lie_eq, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul,
    map_sub] at hc
  have hx' : ∀ r ∈ ((basis u Λ).repr x.val.val).support, r = p := (mem_grade_iff p _).mp hx
  have ha' : ∀ q ∈ ((basis u Λ).repr a.val).support, q ∈ d.monoid ∧ (k : ℤ) ≤ d.degree q :=
    fun q hq ↦ ⟨a.property q hq, ha q hq⟩
  rcases Finset.mem_union.mp (Finsupp.support_sub hc) with h | h
  · obtain ⟨r, hr, q, hq, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset _ _ h)
    obtain rfl := hx' r hr
    rw [map_add]
    have hqd := (ha' q hq).2
    omega
  · obtain ⟨q, hq, r, hr, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset _ _ h)
    obtain rfl := hx' r hr
    rw [map_add]
    have hqd := (ha' q hq).2
    omega

/-- The commutator action raises the degree filtration according to `d`. -/
noncomputable scoped instance instIsFiltrationRaisingStrictlyPositive :
    IsFiltrationRaising d (strictlyPositiveGrading d u Λ)
      ((positiveFiltration d u Λ).toSubmodule R) where
  lie_mem {n k x a} hx ha := by
    rw [d.degreeSubmodule_def] at hx
    simp only [AlgFiltration.toSubmodule_apply, Submodule.restrictScalars_mem] at ha ⊢
    refine Submodule.iSup_induction _ (motive := fun x ↦
      ⁅x, a⁆ ∈ (positiveFiltration d u Λ).ideal (n + k + 1)) hx ?_ ?_ ?_
    · rintro p x hx'
      exact lie_piece_mem_filtration p.property hx' ha
    · simp
    · intro x y hx' hy'
      rw [add_lie]
      exact Ideal.add_mem _ hx' hy'

end Action

end StrictlyPositiveLie

section ConjugationAction

variable {R S L : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup L]

section RatInstances

variable (d : PositiveDegrees L) (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L)

/-- The rational Lie algebra structure on `strictlyPositiveLieSubalgebra d u Λ` obtained by
restricting scalars along `algebraMap ℚ R`. -/
noncomputable scoped instance instRatLieAlgebraStrictlyPositive :
    LieAlgebra ℚ (strictlyPositiveLieSubalgebra d u Λ) where
  lie_smul := by
    let restricted := LieAlgebra.restrictScalars ℚ R (strictlyPositiveLieSubalgebra d u Λ)
    have hModule : restricted.toModule =
        (inferInstance : Module ℚ (strictlyPositiveLieSubalgebra d u Λ)) :=
      Subsingleton.elim _ _
    simpa +instances only [hModule] using restricted.lie_smul

/-- The rational Lie module structure on `positiveSubalgebra d u Λ` obtained by restricting
scalars along `algebraMap ℚ R`. -/
noncomputable scoped instance instRatLieModuleStrictlyPositive :
    LieModule ℚ (strictlyPositiveLieSubalgebra d u Λ) (positiveSubalgebra d u Λ) :=
  LieModule.restrictScalars ℚ R (strictlyPositiveLieSubalgebra d u Λ) (positiveSubalgebra d u Λ)

end RatInstances

section Def

variable (d : PositiveDegrees L) (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) [DecidableEq L]

/-- The completed BCH group of `strictlyPositiveLieSubalgebra d u Λ` acts on the completed
positive subalgebra by `R`-algebra automorphisms. -/
noncomputable def completedConjugationAction :
    d.completedBCHGroup (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ) →*
      ((positiveFiltration d u Λ).completion ≃ₐ[R] (positiveFiltration d u Λ).completion) :=
  (positiveFiltration d u Λ).completedBCHAction d (strictlyPositiveGrading d u Λ)

@[simp]
theorem projection_completedConjugationAction
    (g : d.completedBCHGroup (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ))
    (a : (positiveFiltration d u Λ).completion) (k : ℕ) :
    (positiveFiltration d u Λ).projection k (completedConjugationAction d u Λ g a) =
      (positiveFiltration d u Λ).truncatedBCHAction d (strictlyPositiveGrading d u Λ) k
        (CompletedGroup.projection k g) ((positiveFiltration d u Λ).projection k a) :=
  (positiveFiltration d u Λ).projection_completedBCHAction d (strictlyPositiveGrading d u Λ) g a k

/-- On finite-order quotients, the completed conjugation action of `expToCompletion x` is
conjugation by the nilpotent exponential of `x`. -/
theorem projection_completedConjugationAction_expToCompletion
    (x : strictlyPositiveLieSubalgebra d u Λ)
    (a : (positiveFiltration d u Λ).completion) (k : ℕ) :
    (positiveFiltration d u Λ).projection k
        (completedConjugationAction d u Λ
          (d.expToCompletion (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ) x)
          a) =
      IsNilpotent.exp (Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) x.val) *
        (positiveFiltration d u Λ).projection k a *
        IsNilpotent.exp
          (-(Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) x.val)) := by
  let Q := positiveSubalgebra d u Λ ⧸ (positiveFiltration d u Λ).ideal (k + 1)
  let qx : Q := Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) x.val
  let _ : LieRing Q := LieRing.ofAssociativeRing
  let _ : LieAlgebra R Q := LieAlgebra.ofAssociativeAlgebra
  rw [projection_completedConjugationAction, PositiveDegrees.projection_expToCompletion,
    AlgFiltration.truncatedBCHAction_apply]
  dsimp only
  rw [BCHGroup.log_exp, LieIdeal.mkQ_apply, PositiveDegrees.truncatedRestrictScalarsEquiv_mk,
    AlgFiltration.truncatedExpLieAction_mk, AlgFiltration.quotientExpLieAction_apply]
  have hact : (positiveFiltration d u Λ).quotientLieAction d
      (strictlyPositiveGrading d u Λ) k x = LieAlgebra.ad R Q qx := by
    apply LinearMap.ext
    intro z
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [AlgFiltration.quotientLieAction_mk, LieAlgebra.ad_apply, Ring.lie_def,
      strictlyPositive_lie_eq]
    exact ((Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1))).map_sub _ _).trans
      (by simp only [map_mul]; rfl)
  have hnil_x : IsNilpotent qx := by
    refine ⟨k + 1, ?_⟩
    change (Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) x.val) ^ (k + 1) = 0
    rw [← Ideal.Quotient.mkₐ_eq_mk R, ← map_pow, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    have hx1 : x.val ∈ (positiveFiltration d u Λ).ideal 1 := fun c hc ↦
      d.degree_pos (x.val.property c hc) (x.property c hc)
    exact (positiveFiltration d u Λ).ideal_one_pow_le (k + 1) (Ideal.pow_mem_pow hx1 (k + 1))
  have had : IsNilpotent (LieAlgebra.ad R Q qx) := LieAlgebra.ad_nilpotent_of_nilpotent hnil_x
  rw [hact, ← expAd_apply _ had, expAd_apply_eq_exp_mul_exp_neg (K := R) hnil_x]

end Def

section Naturality

variable (d : PositiveDegrees L) (Λ : LinearMap.BilinForm ℤ L)
  [CommRing S] [Algebra ℚ S] {u : Rˣ} {u' : Sˣ}

/-- A coefficient ring homomorphism restricts to a `ℚ`-linear graded Lie homomorphism on the
strictly positive Lie algebras. -/
noncomputable def mapStrictlyPositiveLieHom (φ : R →+* S) (hφ : φ (u : R) = u') :
    GradedLieHom (PositiveDegreeMap.id d)
      (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ)
      (fun n ↦ (strictlyPositiveGrading d u' Λ n).restrictScalars ℚ) where
  toLieHom :=
    { toFun := fun x ↦ ⟨mapPositiveRingHom (d := d) Λ φ hφ x.val, fun a ha ↦ by
        apply x.property a
        by_contra hna
        have h0 : (basis u Λ).repr x.val.val a = 0 := by simpa using hna
        have h1 : (basis u' Λ).repr (mapPositiveRingHom (d := d) Λ φ hφ x.val).val a = 0 := by
          rw [coe_mapPositiveRingHom, basis_repr_mapRingHom, h0, map_zero]
        exact (Finsupp.mem_support_iff.mp ha) h1⟩
      map_add' x y := Subtype.ext ((mapPositiveRingHom (d := d) Λ φ hφ).map_add x.val y.val)
      map_smul' q x := by
        apply Subtype.ext
        change mapPositiveRingHom (d := d) Λ φ hφ (q • x.val) =
          q • mapPositiveRingHom (d := d) Λ φ hφ x.val
        rw [← algebraMap_smul R q x.val, mapPositiveRingHom_smul, RingHom.map_rat_algebraMap,
          algebraMap_smul]
      map_lie' {x y} := by
        apply Subtype.ext
        change mapPositiveRingHom (d := d) Λ φ hφ (x.val * y.val - y.val * x.val) =
          mapPositiveRingHom (d := d) Λ φ hφ x.val * mapPositiveRingHom (d := d) Λ φ hφ y.val -
            mapPositiveRingHom (d := d) Λ φ hφ y.val * mapPositiveRingHom (d := d) Λ φ hφ x.val
        simp only [map_sub, map_mul] }
  map_mem {n x} hx := by
    rw [Submodule.restrictScalars_mem, mem_strictlyPositiveGrading_iff] at hx ⊢
    rw [PositiveDegreeMap.id_apply]
    exact mapRingHom_mem_grade Λ φ hφ hx

@[simp]
theorem val_mapStrictlyPositiveLieHom (φ : R →+* S) (hφ : φ (u : R) = u')
    (x : strictlyPositiveLieSubalgebra d u Λ) :
    (mapStrictlyPositiveLieHom d Λ φ hφ x).val = mapPositiveRingHom (d := d) Λ φ hφ x.val :=
  (rfl)

private theorem quotientMap_quotientExpLieAction [DecidableEq L]
    (φ : R →+* S) (hφ : φ (u : R) = u') (k : ℕ)
    (x : strictlyPositiveLieSubalgebra d u Λ) (b : positiveSubalgebra d u Λ) :
    Ideal.quotientMap (I := (positiveFiltration d u Λ).ideal (k + 1))
        ((positiveFiltration d u' Λ).ideal (k + 1))
        (mapPositiveRingHom (d := d) Λ φ hφ)
        (positiveFiltration_le_comap_mapPositiveRingHom (d := d) Λ φ hφ (k + 1))
        ((positiveFiltration d u Λ).quotientExpLieAction d (strictlyPositiveGrading d u Λ) k x
          (Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) b)) =
      (positiveFiltration d u' Λ).quotientExpLieAction d (strictlyPositiveGrading d u' Λ) k
        (mapStrictlyPositiveLieHom d Λ φ hφ x)
        (Ideal.quotientMap (I := (positiveFiltration d u Λ).ideal (k + 1))
          ((positiveFiltration d u' Λ).ideal (k + 1))
          (mapPositiveRingHom (d := d) Λ φ hφ)
          (positiveFiltration_le_comap_mapPositiveRingHom (d := d) Λ φ hφ (k + 1))
          (Ideal.Quotient.mk ((positiveFiltration d u Λ).ideal (k + 1)) b)) := by
  simp only [AlgFiltration.quotientExpLieAction_apply]
  let qmap := Ideal.quotientMap (I := (positiveFiltration d u Λ).ideal (k + 1))
    ((positiveFiltration d u' Λ).ideal (k + 1))
    (mapPositiveRingHom (d := d) Λ φ hφ)
    (positiveFiltration_le_comap_mapPositiveRingHom (d := d) Λ φ hφ (k + 1))
  refine Module.End.map_exp _
    ((positiveFiltration d u Λ).isNilpotent_quotientLieAction d
      (strictlyPositiveGrading d u Λ) k x)
    ((positiveFiltration d u' Λ).isNilpotent_quotientLieAction d
      (strictlyPositiveGrading d u' Λ) k (mapStrictlyPositiveLieHom d Λ φ hφ x))
    qmap.toAddMonoidHom (fun z ↦ ?_) _
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  change qmap ((positiveFiltration d u Λ).quotientLieAction d
      (strictlyPositiveGrading d u Λ) k x (Ideal.Quotient.mk _ c)) =
    (positiveFiltration d u' Λ).quotientLieAction d (strictlyPositiveGrading d u' Λ) k
      (mapStrictlyPositiveLieHom d Λ φ hφ x) (qmap (Ideal.Quotient.mk _ c))
  rw [AlgFiltration.quotientLieAction_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    AlgFiltration.quotientLieAction_mk, strictlyPositive_lie_eq, strictlyPositive_lie_eq,
    val_mapStrictlyPositiveLieHom]
  congr 1
  simp only [map_sub, map_mul]

end Naturality

end ConjugationAction

section NaturalityCompleted

open scoped TauCeti.QuantumTorus

/-- Coefficient ring maps between rings in the same universe intertwine the completed conjugation
actions. -/
theorem mapCompletionRingHom_completedConjugationAction {R S : Type u_1} {L : Type u_2}
    [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] [AddCommGroup L]
    (d : PositiveDegrees L) (Λ : LinearMap.BilinForm ℤ L) {u : Rˣ} {u' : Sˣ}
    [DecidableEq L] (φ : R →+* S) (hφ : φ (u : R) = u')
    (g : d.completedBCHGroup (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ))
    (a : (positiveFiltration d u Λ).completion) :
    mapCompletionRingHom (d := d) Λ φ hφ (completedConjugationAction d u Λ g a) =
      completedConjugationAction d u' Λ
        ((mapStrictlyPositiveLieHom d Λ φ hφ).completedMap g)
        (mapCompletionRingHom (d := d) Λ φ hφ a) := by
  apply (positiveFiltration d u' Λ).completion_ext
  intro k
  rw [projection_mapCompletionRingHom, projection_completedConjugationAction,
    projection_completedConjugationAction, GradedLieHom.projection_completedMap]
  set gk : BCHGroup (d.truncatedLie (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ)
      ((PositiveDegreeMap.id d).modulus k)) :=
    CompletedGroup.projection ((PositiveDegreeMap.id d).modulus k) g
  obtain ⟨x, hx⟩ := (d.degreeIdeal (fun n ↦ (strictlyPositiveGrading d u Λ n).restrictScalars ℚ)
    ((PositiveDegreeMap.id d).modulus k)).surjective_mkQ (BCHGroup.log gk)
  have hgk : gk = BCHGroup.exp (Submodule.Quotient.mk x) := by
    rw [← BCHGroup.exp_log gk, ← hx, LieIdeal.mkQ_apply]
  have hgk' : CompletedGroup.projection ((PositiveDegreeMap.id d).modulus k) g = gk := rfl
  have hgk_k : CompletedGroup.projection k g = BCHGroup.exp (Submodule.Quotient.mk x) := by
    have hle : k ≤ (PositiveDegreeMap.id d).modulus k :=
      (PositiveDegreeMap.id_modulus (d := d) k).ge
    rw [← BCHGroup.truncationMap_projection d _ hle g, hgk', hgk, BCHGroup.truncationMap_exp]
    exact congrArg BCHGroup.exp (PositiveDegrees.truncationMap_mk _ _ hle x)
  have hmap : BCHGroup.map
        (((mapStrictlyPositiveLieHom d Λ φ hφ).truncatedMap k le_rfl).restrictScalars ℚ) gk =
      BCHGroup.exp (Submodule.Quotient.mk (mapStrictlyPositiveLieHom d Λ φ hφ x)) := by
    rw [hgk, BCHGroup.map_exp]
    congr 1
    exact (LieHom.restrictScalars_apply _ _).trans
      ((mapStrictlyPositiveLieHom d Λ φ hφ).truncatedMap_mk k le_rfl x)
  rw [hgk_k, hmap, AlgFiltration.truncatedBCHAction_apply, AlgFiltration.truncatedBCHAction_apply]
  dsimp only
  rw [BCHGroup.log_exp, BCHGroup.log_exp, PositiveDegrees.truncatedRestrictScalarsEquiv_mk,
    PositiveDegrees.truncatedRestrictScalarsEquiv_mk,
    AlgFiltration.truncatedExpLieAction_mk, AlgFiltration.truncatedExpLieAction_mk]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((positiveFiltration d u Λ).projection k a)
  rw [← hb, projection_mapCompletionRingHom, ← hb]
  exact quotientMap_quotientExpLieAction d Λ φ hφ k x b

end NaturalityCompleted

end TauCeti.QuantumTorus
