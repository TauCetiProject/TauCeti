/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Grading
public import TauCeti.Algebra.PositiveDegrees.Map
public import TauCeti.Algebra.PositiveDegrees.Grading
public import TauCeti.RingTheory.FilteredAlgebra.Basic
public import TauCeti.Algebra.Lie.Derivation.Action
public import TauCeti.Algebra.Lie.Filtered.Action
public import TauCeti.Algebra.Lie.Graded.PositiveDegreeHom

import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Lie.RestrictScalars

/-!
# Positive subalgebras of based quantum tori and their strictly positive Lie algebras

For a submonoid `P` of exponents, `TauCeti.QuantumTorus.positiveSubalgebra` is the `R`-span of the
monomials `z^p`, `p ∈ P`, in `TauCeti.QuantumTorus R L u Λ`; form-preserving lattice maps sending
`P` into `P'` and coefficient ring maps restrict to it. For positive degree data `(L, P, δ)`, it
carries the degree filtration `TauCeti.QuantumTorus.positiveFiltration` by two-sided ideals. Its
order-one part `TauCeti.QuantumTorus.strictlyPositiveSubmodule` is an `L`-graded `R`-Lie algebra
under the commutator, acting by filtration-raising derivations; coefficient maps restrict to graded
Lie homomorphisms (`TauCeti.QuantumTorus.mapStrictlyPositiveLieHom`).

`TauCeti.QuantumTorus.positiveGrading` grades the positive algebra by the ambient lattice.
Use `open scoped TauCeti.QuantumTorus` for the commutator actions of the strictly positive
Lie algebra and their graded bracket instances on the positive algebra and the full torus.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(iii), for the positive subalgebra and its degree filtration.

## Attribution

Adapted from `Mei/Algebra/QuantumMonoidAlgebra/Lie.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

namespace TauCeti.QuantumTorus

open scoped Pointwise

section PositiveSubalgebra

variable {R L : Type*} [CommSemiring R] [AddCommGroup L]
  (P : AddSubmonoid L) (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L)

/-- The positive subalgebra of `QuantumTorus R L u Λ`, spanned by normalized monomials whose
exponents belong to the submonoid `P`. -/
noncomputable def positiveSubalgebra : Subalgebra R (QuantumTorus R L u Λ) where
  carrier := {x | ∀ a ∈ ((basis u Λ).repr x).support, a ∈ P}
  mul_mem' {x y} hx hy c hc := by
    classical
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset x y hc)
    exact P.add_mem (hx a ha) (hy b hb)
  one_mem' a ha := by
    rw [basis_repr_one] at ha
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha)]
    exact P.zero_mem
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
    exact P.zero_mem

variable {P u Λ}

/-- Membership in the positive subalgebra is support containment in `P`. -/
@[simp]
theorem mem_positiveSubalgebra_iff (x : QuantumTorus R L u Λ) :
    x ∈ positiveSubalgebra P u Λ ↔ ∀ a ∈ ((basis u Λ).repr x).support, a ∈ P :=
  Iff.rfl

/-- The positive subalgebra is the `R`-span of the monomials with exponents in `P`. -/
theorem positiveSubalgebra_toSubmodule_eq_span :
    (positiveSubalgebra P u Λ).toSubmodule = Submodule.span R (monomial u Λ '' (P : Set L)) := by
  have hb : (monomial u Λ : L → QuantumTorus R L u Λ) = basis u Λ :=
    funext fun a ↦ (basis_apply a).symm
  ext x
  rw [hb, Module.Basis.mem_span_image, Subalgebra.mem_toSubmodule, mem_positiveSubalgebra_iff]
  rfl

/-- A normalized monomial with exponent in `P` belongs to `positiveSubalgebra P u Λ`. -/
theorem monomial_mem_positiveSubalgebra {a : L} (ha : a ∈ P) :
    monomial u Λ a ∈ positiveSubalgebra P u Λ := by
  rw [← Subalgebra.mem_toSubmodule, positiveSubalgebra_toSubmodule_eq_span]
  exact Submodule.subset_span ⟨a, ha, rfl⟩

/-- A normalized monomial viewed as an element of the positive subalgebra. -/
noncomputable def positiveMonomial (P : AddSubmonoid L) (u : Rˣ)
    (Λ : LinearMap.BilinForm ℤ L) (a : L) (ha : a ∈ P) :
    positiveSubalgebra P u Λ :=
  ⟨monomial u Λ a, monomial_mem_positiveSubalgebra ha⟩

/-- A positive monomial is the corresponding monomial of the quantum torus. -/
@[simp]
theorem coe_positiveMonomial {a : L} (ha : a ∈ P) :
    (positiveMonomial P u Λ a ha : QuantumTorus R L u Λ) = monomial u Λ a :=
  (rfl)

private theorem sum_attach_positiveMonomial (x : positiveSubalgebra P u Λ) :
    ∑ a ∈ ((basis u Λ).repr x.val).support.attach,
      ((basis u Λ).repr x.val) a.val • positiveMonomial P u Λ a.val (x.property a.val a.property) =
        x := by
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, coe_positiveMonomial,
    ← basis_apply]
  rw [Finset.sum_attach (f := fun a ↦ ((basis u Λ).repr x.val) a • (basis u Λ) a)]
  have hlin := (basis u Λ).linearCombination_repr x.val
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
  exact hlin

/-- The positive monomial `z^0` is the unit. -/
@[simp]
theorem positiveMonomial_zero :
    positiveMonomial P u Λ 0 P.zero_mem = 1 :=
  Subtype.ext monomial_zero

/-- Positive monomials multiply as in the quantum torus:
`z^a * z^b = u ^ Λ(a, b) • z^(a + b)`. -/
@[simp]
theorem positiveMonomial_mul_positiveMonomial {a b : L} (ha : a ∈ P) (hb : b ∈ P) :
    positiveMonomial P u Λ a ha * positiveMonomial P u Λ b hb =
      ((u ^ (Λ a b) : Rˣ) : R) • positiveMonomial P u Λ (a + b) (P.add_mem ha hb) :=
  Subtype.ext (monomial_mul_monomial a b)

/-- For an alternating form, `Λ(a, a) = 0`, so the twist factor `u ^ Λ(a, a)` is `1` and powers
of a positive monomial are positive monomials: `(z^a) ^ n = z^(n • a)`. -/
@[simp]
theorem positiveMonomial_pow (hΛ : Λ.IsAlt) {a : L} (ha : a ∈ P) (n : ℕ) :
    positiveMonomial P u Λ a ha ^ n =
      positiveMonomial P u Λ (n • a) (P.nsmul_mem ha n) :=
  Subtype.ext (monomial_pow hΛ a n)

/-- Two algebra homomorphisms out of the positive subalgebra agree when they agree on all
positive monomials. -/
theorem positiveSubalgebra_algHom_ext {B : Type*} [Semiring B] [Algebra R B]
    {f g : positiveSubalgebra P u Λ →ₐ[R] B}
    (h : ∀ a (ha : a ∈ P), f (positiveMonomial P u Λ a ha) = g (positiveMonomial P u Λ a ha)) :
    f = g := by
  ext ⟨x, hx⟩
  rw [← sum_attach_positiveMonomial ⟨x, hx⟩, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [map_smul, h a.val (hx a.val a.property)]

/-- Two ring homomorphisms out of the positive subalgebra agree when they agree on scalars and
all positive monomials. -/
theorem positiveSubalgebra_ringHom_ext {B : Type*} [Semiring B]
    {f g : positiveSubalgebra P u Λ →+* B}
    (hr : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hm : ∀ a (ha : a ∈ P), f (positiveMonomial P u Λ a ha) = g (positiveMonomial P u Λ a ha)) :
    f = g := by
  ext ⟨x, hx⟩
  rw [← sum_attach_positiveMonomial ⟨x, hx⟩, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Algebra.smul_def, map_mul, hr, hm]

end PositiveSubalgebra

section Filtration

variable {R L : Type*} [CommSemiring R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L)

-- Degree lower bounds add along the support of a product.
private theorem le_degree_of_mem_support_mul {x y : positiveSubalgebra d.monoid u Λ} {a b : ℤ}
    (hx : ∀ c ∈ ((basis u Λ).repr x.val).support, a ≤ d.degree c)
    (hy : ∀ c ∈ ((basis u Λ).repr y.val).support, b ≤ d.degree c) {c : L}
    (hc : c ∈ ((basis u Λ).repr (x * y).val).support) : a + b ≤ d.degree c := by
  classical
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset x.val y.val hc)
  rw [map_add]
  exact add_le_add (hx p hp) (hy q hq)

private def positiveFiltrationIdeal (k : ℕ) : Ideal (positiveSubalgebra d.monoid u Λ) where
  carrier := {x | ∀ a ∈ ((basis u Λ).repr x.val).support, (k : ℤ) ≤ d.degree a}
  zero_mem' a ha := by simp at ha
  add_mem' {x y} hx hy a ha := by
    classical
    rw [Subalgebra.coe_add, map_add] at ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h
    · exact hx a h
    · exact hy a h
  smul_mem' c {x} hx a ha := by
    simpa using le_degree_of_mem_support_mul d u Λ (fun p hp ↦ d.degree_nonneg (c.property p hp))
      hx ha

/-- The degree filtration on `positiveSubalgebra d.monoid u Λ`, where filtration order `k`
requires every supported exponent to have `δ(a) ≥ k`. -/
noncomputable def positiveFiltration : AlgFiltration (positiveSubalgebra d.monoid u Λ) where
  ideal := positiveFiltrationIdeal d u Λ
  isTwoSided k := ⟨fun {x} y hx a ha ↦ by
    simpa using le_degree_of_mem_support_mul d u Λ hx
      (fun q hq ↦ d.degree_nonneg (y.property q hq)) ha⟩
  antitone k l hkl x hx a ha := (Int.ofNat_le.mpr hkl).trans (hx a ha)
  ideal_zero := by
    refine top_unique fun x _ a ha ↦ ?_
    exact d.degree_nonneg (x.property a ha)
  mul_mem {a b x y} hx hy c hc := by
    simpa using le_degree_of_mem_support_mul d u Λ hx hy hc

variable {d u Λ}

/-- Membership in the order-`k` ideal of `positiveFiltration d u Λ`. -/
@[simp]
theorem mem_positiveFiltration_ideal_iff (k : ℕ) (x : positiveSubalgebra d.monoid u Λ) :
    x ∈ (positiveFiltration d u Λ).ideal k ↔
      ∀ a ∈ ((basis u Λ).repr x.val).support, (k : ℤ) ≤ d.degree a :=
  Iff.rfl

/-- A nonzero monomial belongs to the order-`k` ideal iff its degree is at least `k`. -/
theorem positiveMonomial_mem_positiveFiltration_ideal_iff (k : ℕ) {a : L} (ha : a ∈ d.monoid) :
    positiveMonomial d.monoid u Λ a ha ∈ (positiveFiltration d u Λ).ideal k ↔
      (k : ℤ) ≤ d.degree a ∨ (1 : R) = 0 := by
  rw [mem_positiveFiltration_ideal_iff, coe_positiveMonomial, basis_repr_monomial]
  by_cases h1 : (1 : R) = 0
  · simp [h1]
  · simp [Finsupp.support_single, h1]

/-- Any scalar multiple of a positive monomial of degree at least `k` lies in the order-`k`
ideal. -/
theorem smul_positiveMonomial_mem_positiveFiltration_ideal {k : ℕ} (r : R) {a : L}
    (ha : a ∈ d.monoid) (hdeg : (k : ℤ) ≤ d.degree a) :
    r • positiveMonomial d.monoid u Λ a ha ∈ (positiveFiltration d u Λ).ideal k := by
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _
    ((positiveMonomial_mem_positiveFiltration_ideal_iff k ha).mpr (Or.inl hdeg))

/-- A positive monomial with nonzero exponent lies in the order-one ideal. -/
theorem positiveMonomial_mem_positiveFiltration_ideal_one {n : L} (hn : n ∈ d.monoid)
    (hn0 : n ≠ 0) : positiveMonomial d.monoid u Λ n hn ∈ (positiveFiltration d u Λ).ideal 1 :=
  (positiveMonomial_mem_positiveFiltration_ideal_iff 1 hn).mpr
    (Or.inl (by exact_mod_cast d.degree_pos hn hn0))

end Filtration

section PositiveMaps

variable {R S T L L' L'' : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [AddCommGroup L] [AddCommGroup L'] [AddCommGroup L'']

section Lattice

variable (u : Rˣ) {Λ : LinearMap.BilinForm ℤ L} {Λ' : LinearMap.BilinForm ℤ L'}
  {Λ'' : LinearMap.BilinForm ℤ L''} {P : AddSubmonoid L} {P' : AddSubmonoid L'}
  {P'' : AddSubmonoid L''}

/-- A form-preserving lattice map sending `P` into `P'` preserves membership in the positive
subalgebra. -/
theorem mapLattice_mem_positiveSubalgebra {f : L →+ L'} (hP : Set.MapsTo f P P')
    (hΛ : ∀ a b, Λ' (f a) (f b) = Λ a b) {x : QuantumTorus R L u Λ}
    (hx : x ∈ positiveSubalgebra P u Λ) :
    mapLattice u f hΛ x ∈ positiveSubalgebra P' u Λ' := by
  rw [← Subalgebra.mem_toSubmodule, positiveSubalgebra_toSubmodule_eq_span] at hx ⊢
  refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  obtain ⟨a, ha, rfl⟩ := h
  rw [mapLattice_monomial]
  exact Submodule.subset_span ⟨f a, hP ha, rfl⟩

/-- Restrict a form-preserving lattice map sending `P` into `P'` to an algebra homomorphism of
positive subalgebras. -/
noncomputable def mapPositiveLattice (f : L →+ L') (hP : Set.MapsTo f P P')
    (hΛ : ∀ a b, Λ' (f a) (f b) = Λ a b) :
    positiveSubalgebra P u Λ →ₐ[R] positiveSubalgebra P' u Λ' :=
  ((mapLattice u f hΛ).comp (positiveSubalgebra P u Λ).val).codRestrict _
    (fun x ↦ mapLattice_mem_positiveSubalgebra u hP hΛ x.property)

/-- The restricted lattice map acts as `mapLattice` on the underlying elements. -/
@[simp]
theorem coe_mapPositiveLattice (f : L →+ L') (hP : Set.MapsTo f P P')
    (hΛ : ∀ a b, Λ' (f a) (f b) = Λ a b) (x : positiveSubalgebra P u Λ) :
    (mapPositiveLattice u f hP hΛ x : QuantumTorus R L' u Λ') = mapLattice u f hΛ x.val :=
  (rfl)

/-- The restricted lattice map sends the positive monomial `z^a` to `z^(f a)`. -/
@[simp]
theorem mapPositiveLattice_positiveMonomial (f : L →+ L') (hP : Set.MapsTo f P P')
    (hΛ : ∀ a b, Λ' (f a) (f b) = Λ a b) (a : L) (ha : a ∈ P) :
    mapPositiveLattice u f hP hΛ (positiveMonomial P u Λ a ha) =
      positiveMonomial P' u Λ' (f a) (hP ha) :=
  Subtype.ext (mapLattice_monomial u f hΛ a)

/-- The restricted lattice map of the identity is the identity. -/
@[simp]
theorem mapPositiveLattice_id :
    mapPositiveLattice u (AddMonoidHom.id L) (Set.mapsTo_id (P : Set L)) (Λ := Λ) (Λ' := Λ)
        (fun _ _ ↦ rfl) =
      AlgHom.id R (positiveSubalgebra P u Λ) := by
  apply positiveSubalgebra_algHom_ext
  intro a ha
  simp

/-- Restricted lattice maps compose functorially on the positive subalgebras. -/
theorem mapPositiveLattice_comp (g : L' →+ L'') (hP' : Set.MapsTo g P' P'')
    (hΛ' : ∀ a b, Λ'' (g a) (g b) = Λ' a b) (f : L →+ L') (hP : Set.MapsTo f P P')
    (hΛ : ∀ a b, Λ' (f a) (f b) = Λ a b) :
    (mapPositiveLattice u g hP' hΛ').comp (mapPositiveLattice u f hP hΛ) =
      mapPositiveLattice u (g.comp f) (hP'.comp hP) (Λ := Λ) (Λ' := Λ'')
        (fun a b ↦ (hΛ' (f a) (f b)).trans (hΛ a b)) := by
  apply positiveSubalgebra_algHom_ext
  intro a ha
  simp

variable {d : PositiveDegrees L} {e : PositiveDegrees L'}

/-- The cutoff modulus of a `PositiveDegreeMap` controls the degree filtration under
`mapPositiveLattice`. -/
theorem positiveFiltration_ideal_le_comap_mapPositiveLattice (T : PositiveDegreeMap d e)
    (hΛ : ∀ a b, Λ' (T a) (T b) = Λ a b) (k : ℕ) :
    (positiveFiltration d u Λ).ideal (T.modulus k + 1) ≤
      ((positiveFiltration e u Λ').ideal (k + 1)).comap
        (mapPositiveLattice u T.toAddMonoidHom T.mapsTo hΛ) := by
  intro x hx
  rw [Ideal.mem_comap, mem_positiveFiltration_ideal_iff]
  intro b hb
  classical
  rw [RingHom.coe_coe, coe_mapPositiveLattice, basis_repr_mapLattice] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
  have hgt := T.degree_gt k (x.property a ha) (by have := hx a ha; omega)
  omega

end Lattice

section Coefficient

variable {u : Rˣ} {u' : Sˣ} {u'' : Tˣ} (Λ : LinearMap.BilinForm ℤ L) {P : AddSubmonoid L}

/-- A coefficient ring homomorphism preserves membership in the positive subalgebra. -/
theorem mapRingHom_mem_positiveSubalgebra (φ : R →+* S) (hφ : φ (u : R) = u')
    {x : QuantumTorus R L u Λ} (hx : x ∈ positiveSubalgebra P u Λ) :
    mapRingHom Λ φ hφ x ∈ positiveSubalgebra P u' Λ :=
  fun a ha ↦ hx a (support_basis_repr_mapRingHom_subset Λ φ hφ x ha)

/-- Restrict a coefficient ring homomorphism to the positive subalgebras. -/
noncomputable def mapPositiveRingHom (φ : R →+* S) (hφ : φ (u : R) = u') :
    positiveSubalgebra P u Λ →+* positiveSubalgebra P u' Λ :=
  ((mapRingHom Λ φ hφ).comp (positiveSubalgebra P u Λ).val.toRingHom).codRestrict _
    (fun x ↦ mapRingHom_mem_positiveSubalgebra Λ φ hφ x.property)

/-- The restricted coefficient map acts as `mapRingHom` on the underlying elements. -/
@[simp]
theorem coe_mapPositiveRingHom (φ : R →+* S) (hφ : φ (u : R) = u')
    (x : positiveSubalgebra P u Λ) :
    (mapPositiveRingHom Λ φ hφ x : QuantumTorus S L u' Λ) = mapRingHom Λ φ hφ x.val :=
  (rfl)

/-- The restricted coefficient map applies `φ` to scalars. -/
@[simp]
theorem mapPositiveRingHom_algebraMap (φ : R →+* S) (hφ : φ (u : R) = u') (r : R) :
    mapPositiveRingHom Λ φ hφ (algebraMap R (positiveSubalgebra P u Λ) r) =
      algebraMap S (positiveSubalgebra P u' Λ) (φ r) :=
  Subtype.ext (mapRingHom_algebraMap Λ φ hφ r)

/-- The restricted coefficient map preserves positive monomials. -/
@[simp]
theorem mapPositiveRingHom_positiveMonomial (φ : R →+* S) (hφ : φ (u : R) = u')
    (a : L) (ha : a ∈ P) :
    mapPositiveRingHom Λ φ hφ (positiveMonomial P u Λ a ha) = positiveMonomial P u' Λ a ha :=
  Subtype.ext (mapRingHom_monomial Λ φ hφ a)

/-- Coefficient maps are `φ`-semilinear on the positive subalgebra. -/
theorem mapPositiveRingHom_smul (φ : R →+* S) (hφ : φ (u : R) = u') (r : R)
    (x : positiveSubalgebra P u Λ) :
    mapPositiveRingHom Λ φ hφ (r • x) = φ r • mapPositiveRingHom Λ φ hφ x := by
  rw [Algebra.smul_def, map_mul, mapPositiveRingHom_algebraMap, Algebra.smul_def]

/-- The restricted coefficient map of the identity is the identity. -/
@[simp]
theorem mapPositiveRingHom_id :
    mapPositiveRingHom (P := P) Λ (RingHom.id R) (rfl : RingHom.id R (u : R) = u) =
      RingHom.id (positiveSubalgebra P u Λ) := by
  apply positiveSubalgebra_ringHom_ext <;> simp

/-- Restricted coefficient maps compose functorially on the positive subalgebras. -/
theorem mapPositiveRingHom_comp (ψ : S →+* T) (hψ : ψ (u' : S) = u'')
    (φ : R →+* S) (hφ : φ (u : R) = u') :
    (mapPositiveRingHom (P := P) Λ ψ hψ).comp (mapPositiveRingHom (P := P) Λ φ hφ) =
      mapPositiveRingHom (P := P) Λ (ψ.comp φ) (by simp [hφ, hψ]) := by
  apply positiveSubalgebra_ringHom_ext <;> simp

/-- Coefficient maps preserve the degree filtration on the positive subalgebra at every order. -/
theorem positiveFiltration_ideal_le_comap_mapPositiveRingHom {d : PositiveDegrees L}
    (φ : R →+* S) (hφ : φ (u : R) = u') (k : ℕ) :
    (positiveFiltration d u Λ).ideal k ≤
      ((positiveFiltration d u' Λ).ideal k).comap (mapPositiveRingHom Λ φ hφ) :=
  fun x hx a ha ↦ hx a (support_basis_repr_mapRingHom_subset Λ φ hφ x.val ha)

end Coefficient

end PositiveMaps

section StrictlyPositiveLie

variable {R L : Type*} [CommRing R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L)

/-- The `R`-submodule of strictly positive elements in `positiveSubalgebra d.monoid u Λ`: the
order-one part of the degree filtration, consisting of linear combinations of monomials `z^p` with
`p ∈ P \ {0}`. Equipped with the commutator bracket, it forms a graded `R`-Lie algebra. -/
noncomputable def strictlyPositiveSubmodule : Submodule R (positiveSubalgebra d.monoid u Λ) :=
  (positiveFiltration d u Λ).toSubmodule R 1

variable {d u Λ}

/-- Strictly positive elements are those whose supported exponents are all nonzero. -/
@[simp]
theorem mem_strictlyPositiveSubmodule_iff (x : positiveSubalgebra d.monoid u Λ) :
    x ∈ strictlyPositiveSubmodule d u Λ ↔ ∀ a ∈ ((basis u Λ).repr x.val).support, a ≠ 0 := by
  refine (mem_positiveFiltration_ideal_iff 1 x).trans <|
    forall₂_congr fun a ha ↦ ⟨fun h h0 ↦ ?_, fun h ↦ ?_⟩
  · rw [h0, map_zero] at h
    omega
  · have := d.degree_pos (x.property a ha) h
    omega

/-- Strictly positive elements have filtration order at least one. -/
theorem val_mem_positiveFiltration_ideal_one (x : strictlyPositiveSubmodule d u Λ) :
    x.val ∈ (positiveFiltration d u Λ).ideal 1 :=
  x.property

variable (d u Λ)

/-- Strictly positive elements are closed under the associative commutator. -/
theorem mul_sub_mul_mem_strictlyPositiveSubmodule {x y : positiveSubalgebra d.monoid u Λ}
    (hx : x ∈ strictlyPositiveSubmodule d u Λ) :
    x * y - y * x ∈ strictlyPositiveSubmodule d u Λ :=
  sub_mem (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hx)

/-- The commutator bracket `⁅x, y⁆ = x * y - y * x` makes `strictlyPositiveSubmodule d u Λ` a Lie
ring. -/
noncomputable instance instLieRingStrictlyPositive :
    LieRing (strictlyPositiveSubmodule d u Λ) where
  bracket x y := ⟨x.val * y.val - y.val * x.val,
    mul_sub_mul_mem_strictlyPositiveSubmodule d u Λ x.property⟩
  add_lie x y z := Subtype.ext <| by simp only [Submodule.coe_add, add_mul, mul_add]; abel
  lie_add x y z := Subtype.ext <| by simp only [Submodule.coe_add, add_mul, mul_add]; abel
  lie_self x := Subtype.ext (sub_self (x.val * x.val))
  leibniz_lie x y z := Subtype.ext <| by
    simp only [Submodule.coe_add, mul_sub, sub_mul, mul_assoc]; abel

/-- The bracket on `strictlyPositiveSubmodule d u Λ` is the associative commutator. -/
theorem val_lie_strictlyPositiveSubmodule (x y : strictlyPositiveSubmodule d u Λ) :
    ((⁅x, y⁆ : strictlyPositiveSubmodule d u Λ).val) = x.val * y.val - y.val * x.val :=
  (rfl)

/-- The commutator bracket on `strictlyPositiveSubmodule d u Λ` is `R`-bilinear, making it an
`R`-Lie algebra. -/
noncomputable instance instLieAlgebraStrictlyPositive :
    LieAlgebra R (strictlyPositiveSubmodule d u Λ) where
  lie_smul r x y := by
    apply Subtype.ext
    rw [val_lie_strictlyPositiveSubmodule, Submodule.coe_smul, Submodule.coe_smul,
      val_lie_strictlyPositiveSubmodule, mul_smul_comm, smul_mul_assoc, smul_sub]

variable {d u Λ}

private theorem ne_zero_of_mem_support (x : strictlyPositiveSubmodule d u Λ) {a : L}
    (ha : a ∈ ((basis u Λ).repr x.val.val).support) : a ≠ 0 :=
  (mem_strictlyPositiveSubmodule_iff x.val).mp x.property a ha

/-- A nonzero-degree positive monomial as an element of `strictlyPositiveSubmodule`. -/
noncomputable def positiveLieMonomial (d : PositiveDegrees L) (u : Rˣ)
    (Λ : LinearMap.BilinForm ℤ L) (n : L) (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
    strictlyPositiveSubmodule d u Λ :=
  ⟨positiveMonomial d.monoid u Λ n hn, positiveMonomial_mem_positiveFiltration_ideal_one hn hn0⟩

/-- A positive Lie monomial is the corresponding positive monomial. -/
@[simp]
theorem val_positiveLieMonomial {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
    ((positiveLieMonomial d u Λ n hn hn0 : strictlyPositiveSubmodule d u Λ) :
      positiveSubalgebra d.monoid u Λ) = positiveMonomial d.monoid u Λ n hn :=
  (rfl)

/-- The Lie bracket of two positive Lie monomials is given by the commutator formula. -/
theorem lie_positiveLieMonomial_positiveLieMonomial (hΛ : Λ.IsAlt) {n n' : L}
    (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (hn' : n' ∈ d.monoid) (hn0' : n' ≠ 0) :
    ⁅positiveLieMonomial d u Λ n hn hn0, positiveLieMonomial d u Λ n' hn' hn0'⁆ =
      (((u ^ Λ n n' : Rˣ) : R) - ((u ^ (-Λ n n') : Rˣ) : R)) •
        positiveLieMonomial d u Λ (n + n') (d.monoid.add_mem hn hn')
          (d.add_ne_zero hn hn' hn0) := by
  apply Subtype.ext
  rw [val_lie_strictlyPositiveSubmodule, Submodule.coe_smul, val_positiveLieMonomial,
    val_positiveLieMonomial, val_positiveLieMonomial]
  apply Subtype.ext
  simpa only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_smul, coe_positiveMonomial]
    using monomial_mul_sub_mul_monomial hΛ n n'

variable (d u Λ)

/-- The `L`-grading on `strictlyPositiveSubmodule d u Λ`, induced from `QuantumTorus.grade`. -/
noncomputable def strictlyPositiveGrading (n : L) :
    Submodule R (strictlyPositiveSubmodule d u Λ) :=
  (grade R L u Λ n).comap
    ((positiveSubalgebra d.monoid u Λ).val.toLinearMap.comp
      (strictlyPositiveSubmodule d u Λ).subtype)

variable {d u Λ}

/-- Membership in a graded piece is homogeneity of the underlying quantum-torus element. -/
@[simp]
theorem mem_strictlyPositiveGrading_iff (n : L) (x : strictlyPositiveSubmodule d u Λ) :
    x ∈ strictlyPositiveGrading d u Λ n ↔ (x.val.val : QuantumTorus R L u Λ) ∈ grade R L u Λ n :=
  Iff.rfl

/-- The positive Lie monomial `z^n` is homogeneous of degree `n`. -/
theorem positiveLieMonomial_mem_strictlyPositiveGrading {n : L} (hn : n ∈ d.monoid)
    (hn0 : n ≠ 0) :
    positiveLieMonomial d u Λ n hn hn0 ∈ strictlyPositiveGrading d u Λ n :=
  monomial_mem_grade n

/-- At an allowed nonzero degree `n`, the graded piece of `strictlyPositiveSubmodule d u Λ` is the
`R`-span of the positive Lie monomial `z^n`. -/
theorem strictlyPositiveGrading_eq_span_singleton {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
    strictlyPositiveGrading d u Λ n = R ∙ positiveLieMonomial d u Λ n hn hn0 := by
  ext x
  rw [mem_strictlyPositiveGrading_iff, grade_eq_span_singleton, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, Subtype.ext (Subtype.ext hr)⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr ▸ rfl⟩⟩

/-- Homogeneous strictly positive elements commute when their degrees pair to zero under an
alternating form. -/
theorem lie_eq_zero_of_mem_strictlyPositiveGrading (hΛ : Λ.IsAlt) {n n' : L}
    {x y : strictlyPositiveSubmodule d u Λ} (hx : x ∈ strictlyPositiveGrading d u Λ n)
    (hy : y ∈ strictlyPositiveGrading d u Λ n') (hnn' : Λ n n' = 0) :
    ⁅x, y⁆ = 0 := by
  rw [mem_strictlyPositiveGrading_iff, grade_eq_span_singleton, Submodule.mem_span_singleton]
    at hx hy
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  apply Subtype.ext
  apply Subtype.ext
  rw [val_lie_strictlyPositiveSubmodule, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul,
    ← hr, ← hs, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm s r, ← smul_sub,
    monomial_mul_sub_mul_monomial hΛ, hnn', neg_zero, sub_self, zero_smul, smul_zero]
  rfl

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
    · exact ne_zero_of_mem_support x hmem rfl

section DecompositionAndBracket

variable [DecidableEq L]

/-- The decomposition of `strictlyPositiveSubmodule d u Λ` into its graded pieces, restricted from
the decomposition of the quantum torus by `QuantumTorus.grade`. -/
noncomputable instance instDecompositionStrictlyPositive :
    DirectSum.Decomposition (strictlyPositiveGrading d u Λ) :=
  TauCeti.DirectSum.Decomposition.restrict (grade R L u Λ) (strictlyPositiveGrading d u Λ)
    ((positiveSubalgebra d.monoid u Λ).val.toLinearMap.comp
      (strictlyPositiveSubmodule d u Λ).subtype)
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

/-- The commutator bracket respects the grading of `strictlyPositiveSubmodule d u Λ`. -/
instance instGradedBracketStrictlyPositive :
    SetLike.GradedBracket (strictlyPositiveGrading d u Λ) (strictlyPositiveGrading d u Λ) where
  bracket_mem {i j x y} hx hy := by
    rw [mem_strictlyPositiveGrading_iff] at hx hy ⊢
    rw [val_lie_strictlyPositiveSubmodule, Subalgebra.coe_sub, Subalgebra.coe_mul,
      Subalgebra.coe_mul]
    exact sub_mem (SetLike.GradedMul.mul_mem hx hy)
      (by simpa only [vadd_eq_add, add_comm j i] using SetLike.GradedMul.mul_mem hy hx)

/-- `strictlyPositiveSubmodule d u Λ` is an `L`-graded Lie algebra under the commutator bracket. -/
noncomputable instance instGradedLieAlgebraStrictlyPositive :
    GradedLieAlgebra (strictlyPositiveGrading d u Λ) where
  toDecomposition := instDecompositionStrictlyPositive
  toGradedBracket := instGradedBracketStrictlyPositive

end DecompositionAndBracket

section Action

/-- The commutator action `⁅x, a⁆ = x * a - a * x` of the strictly positive Lie algebra on the
positive subalgebra. -/
noncomputable scoped instance instLieRingModuleStrictlyPositive :
    LieRingModule (strictlyPositiveSubmodule d u Λ) (positiveSubalgebra d.monoid u Λ) where
  bracket x a := x.val * a - a * x.val
  add_lie x y a := by simp only [Submodule.coe_add, add_mul, mul_add]; abel
  lie_add x a b := by simp only [add_mul, mul_add]; abel
  leibniz_lie x y a := by
    simp only [val_lie_strictlyPositiveSubmodule, mul_sub, sub_mul, mul_assoc]; abel

/-- The action of `strictlyPositiveSubmodule d u Λ` on the positive subalgebra is the associative
commutator. -/
theorem strictlyPositiveSubmodule_lie_eq (x : strictlyPositiveSubmodule d u Λ)
    (a : positiveSubalgebra d.monoid u Λ) :
    ⁅x, a⁆ = x.val * a - a * x.val :=
  (rfl)

/-- `R`-linearity of the commutator action on the positive subalgebra. -/
scoped instance instLieModuleStrictlyPositive :
    LieModule R (strictlyPositiveSubmodule d u Λ) (positiveSubalgebra d.monoid u Λ) where
  smul_lie r x a := by
    simp only [strictlyPositiveSubmodule_lie_eq, Submodule.coe_smul_of_tower, smul_mul_assoc,
      mul_smul_comm, smul_sub]
  lie_smul r x a := by
    simp only [strictlyPositiveSubmodule_lie_eq, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- The commutator action on the positive subalgebra is a derivation action. -/
noncomputable scoped instance instIsDerivationActionStrictlyPositive :
    IsDerivationAction (strictlyPositiveSubmodule d u Λ) (positiveSubalgebra d.monoid u Λ) where
  lie_mul x a b := by
    simp only [strictlyPositiveSubmodule_lie_eq, mul_sub, sub_mul, mul_assoc]
    abel

private theorem lie_piece_mem_filtration {n k : ℕ} {p : L} (hp : (n : ℤ) < d.degree p)
    {x : strictlyPositiveSubmodule d u Λ} (hx : x ∈ strictlyPositiveGrading d u Λ p)
    {a : positiveSubalgebra d.monoid u Λ} (ha : a ∈ (positiveFiltration d u Λ).ideal k) :
    ⁅x, a⁆ ∈ (positiveFiltration d u Λ).ideal (n + k + 1) := by
  rw [mem_strictlyPositiveGrading_iff] at hx
  rw [mem_positiveFiltration_ideal_iff] at ha ⊢
  intro c hc
  classical
  rw [strictlyPositiveSubmodule_lie_eq, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul,
    map_sub] at hc
  have hx' : ∀ r ∈ ((basis u Λ).repr x.val.val).support, r = p := (mem_grade_iff p _).mp hx
  rcases Finset.mem_union.mp (Finsupp.support_sub hc) with h | h
  · obtain ⟨r, hr, q, hq, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset _ _ h)
    obtain rfl := hx' r hr
    rw [map_add]
    have hqd := ha q hq
    omega
  · obtain ⟨q, hq, r, hr, rfl⟩ := Finset.mem_add.mp (support_basis_repr_mul_subset _ _ h)
    obtain rfl := hx' r hr
    rw [map_add]
    have hqd := ha q hq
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

section RationalStructure

variable {R S L : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup L]

section RatInstances

variable (d : PositiveDegrees L) (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L)

/-- The rational Lie algebra structure on `strictlyPositiveSubmodule d u Λ` obtained by
restricting scalars along `algebraMap ℚ R`. -/
noncomputable scoped instance instRatLieAlgebraStrictlyPositive :
    LieAlgebra ℚ (strictlyPositiveSubmodule d u Λ) where
  lie_smul := by
    let restricted := LieAlgebra.restrictScalars ℚ R (strictlyPositiveSubmodule d u Λ)
    have hModule : restricted.toModule =
        (inferInstance : Module ℚ (strictlyPositiveSubmodule d u Λ)) :=
      Subsingleton.elim _ _
    simpa +instances only [hModule] using restricted.lie_smul

/-- The rational Lie module structure on `positiveSubalgebra d.monoid u Λ` obtained by restricting
scalars along `algebraMap ℚ R`. -/
noncomputable scoped instance instRatLieModuleStrictlyPositive :
    LieModule ℚ (strictlyPositiveSubmodule d u Λ) (positiveSubalgebra d.monoid u Λ) :=
  LieModule.restrictScalars ℚ R (strictlyPositiveSubmodule d u Λ) (positiveSubalgebra d.monoid u Λ)

end RatInstances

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
    { toFun := fun x ↦ ⟨mapPositiveRingHom Λ φ hφ x.val,
        positiveFiltration_ideal_le_comap_mapPositiveRingHom Λ φ hφ 1 x.property⟩
      map_add' x y := Subtype.ext ((mapPositiveRingHom Λ φ hφ).map_add x.val y.val)
      map_smul' q x := by
        apply Subtype.ext
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
        rw [← algebraMap_smul R q x.val, mapPositiveRingHom_smul, RingHom.map_rat_algebraMap,
          algebraMap_smul]
      map_lie' {x y} := by
        apply Subtype.ext
        simp only [val_lie_strictlyPositiveSubmodule, map_sub, map_mul] }
  map_mem {n x} hx := by
    rw [Submodule.restrictScalars_mem, mem_strictlyPositiveGrading_iff] at hx ⊢
    rw [PositiveDegreeMap.id_apply]
    exact mapRingHom_mem_grade Λ φ hφ hx

/-- The restricted graded Lie homomorphism acts as `mapPositiveRingHom`. -/
@[simp]
theorem val_mapStrictlyPositiveLieHom (φ : R →+* S) (hφ : φ (u : R) = u')
    (x : strictlyPositiveSubmodule d u Λ) :
    (mapStrictlyPositiveLieHom d Λ φ hφ x).val = mapPositiveRingHom Λ φ hφ x.val :=
  (rfl)

end Naturality

end RationalStructure

noncomputable section

open scoped TauCeti.QuantumTorus

section PositiveGrading

variable {R L : Type*} [CommSemiring R] [AddCommGroup L]
  (P : AddSubmonoid L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

/-- The `L`-grading on `positiveSubalgebra P u β`, induced from `QuantumTorus.grade`. -/
def positiveGrading (p : L) : Submodule R (positiveSubalgebra P u β) :=
  (grade R L u β p).comap (positiveSubalgebra P u β).val.toLinearMap

variable {P u β}

/-- Membership in a graded piece of the positive subalgebra is homogeneity in the ambient torus. -/
@[simp]
theorem mem_positiveGrading_iff (p : L) (a : positiveSubalgebra P u β) :
    a ∈ positiveGrading P u β p ↔ (a.val : QuantumTorus R L u β) ∈ grade R L u β p :=
  Iff.rfl

/-- The positive subalgebra inherits graded multiplication from the quantum torus. -/
instance : SetLike.GradedMonoid (positiveGrading P u β) where
  one_mem := by
    rw [mem_positiveGrading_iff, Subalgebra.coe_one]
    exact SetLike.one_mem_graded (grade R L u β)
  mul_mem _ _ _ _ ha hb := by
    rw [mem_positiveGrading_iff, Subalgebra.coe_mul]
    exact SetLike.mul_mem_graded ((mem_positiveGrading_iff _ _).mp ha)
      ((mem_positiveGrading_iff _ _).mp hb)

/-- Every positive monomial lies in the homogeneous piece of its exponent. -/
theorem positiveMonomial_mem_positiveGrading {p : L} (hp : p ∈ P) :
    positiveMonomial P u β p hp ∈ positiveGrading P u β p := by
  rw [mem_positiveGrading_iff, coe_positiveMonomial]
  exact monomial_mem_grade p

/-- The decomposition of `positiveSubalgebra P u β` into its exponent pieces. -/
instance instDecompositionPositiveGrading [DecidableEq L] :
    DirectSum.Decomposition (positiveGrading P u β) :=
  TauCeti.DirectSum.Decomposition.restrict (grade R L u β) (positiveGrading P u β)
    (positiveSubalgebra P u β).val.toLinearMap Subtype.val_injective
    (fun p a ↦ mem_positiveGrading_iff p a)
    fun p a ↦ by
      refine ⟨⟨DirectSum.decompose (grade R L u β) a.val p,
        (mem_positiveSubalgebra_iff _).mpr fun q hq ↦ ?_⟩, rfl⟩
      have hq' : q = p ∧ q ∈ ((basis u β).repr a.val).support := by
        simpa [basis_repr_decompose_grade] using hq
      exact (mem_positiveSubalgebra_iff a.val).mp a.property q hq'.2

/-- The homogeneous pieces and multiplication give a graded algebra. -/
instance [DecidableEq L] : GradedAlgebra (positiveGrading P u β) := {}

end PositiveGrading

section QuantumTorusAction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L : Type*} [CommRing R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

/-- The strictly positive part embeds in the full quantum torus as a Lie algebra. -/
noncomputable def strictlyPositiveInclusion :
    strictlyPositiveSubmodule d u β →ₗ⁅R⁆ QuantumTorus R L u β where
  toLinearMap := (positiveSubalgebra d.monoid u β).val.toLinearMap ∘ₗ
    (strictlyPositiveSubmodule d u β).subtype
  map_lie' {x y} := by
    -- The composite linear map is bundled in a Lie hom. Expose its two subtype projections
    -- so the bracket lemma for the strictly positive submodule matches the left side.
    change (⁅x, y⁆ : strictlyPositiveSubmodule d u β).val.val = ⁅x.val.val, y.val.val⁆
    rw [val_lie_strictlyPositiveSubmodule, Subalgebra.coe_sub, Subalgebra.coe_mul,
      Subalgebra.coe_mul, Ring.lie_def]

@[simp] theorem strictlyPositiveInclusion_apply (x : strictlyPositiveSubmodule d u β) :
    strictlyPositiveInclusion d u β x = x.val.val := (rfl)

/-- The commutator action of the strictly positive part includes negative torus exponents. -/
noncomputable scoped instance instLieRingModuleQuantumTorus :
    LieRingModule (strictlyPositiveSubmodule d u β) (QuantumTorus R L u β) :=
  LieRingModule.compLieHom _ (strictlyPositiveInclusion d u β)

/-- The commutator action on the full quantum torus evaluates as `x * a - a * x`. -/
theorem strictlyPositiveSubmodule_lie_quantumTorus_eq (x : strictlyPositiveSubmodule d u β)
    (a : QuantumTorus R L u β) : ⁅x, a⁆ = x.val.val * a - a * x.val.val := by
  rw [LieRingModule.compLieHom_apply, Ring.lie_def, strictlyPositiveInclusion_apply]

/-- `R`-linearity of the commutator action on the full quantum torus. -/
scoped instance instLieModuleQuantumTorus :
    LieModule R (strictlyPositiveSubmodule d u β) (QuantumTorus R L u β) :=
  LieModule.compLieHom _ (strictlyPositiveInclusion d u β)

/-- The commutator action on the full quantum torus is a derivation action. -/
scoped instance instIsDerivationActionQuantumTorus :
    IsDerivationAction (strictlyPositiveSubmodule d u β) (QuantumTorus R L u β) where
  lie_mul x := IsDerivationAction.lie_mul (strictlyPositiveInclusion d u β x)

/-- The commutator action on the full quantum torus adds exponent degrees. -/
scoped instance instGradedBracketQuantumTorus :
    SetLike.GradedBracket (strictlyPositiveGrading d u β) (grade R L u β) where
  bracket_mem {n p x a} hx ha := by
    rw [mem_strictlyPositiveGrading_iff] at hx
    rw [strictlyPositiveSubmodule_lie_quantumTorus_eq]
    exact (grade R L u β (n + p)).sub_mem (SetLike.GradedMul.mul_mem hx ha)
      (by simpa only [vadd_eq_add, add_comm p n] using SetLike.GradedMul.mul_mem ha hx)

/-- The positive subalgebra inclusion intertwines the commutator actions. -/
@[simp] theorem val_lie_positiveSubalgebra (x : strictlyPositiveSubmodule d u β)
    (a : positiveSubalgebra d.monoid u β) :
    (⁅x, a⁆ : positiveSubalgebra d.monoid u β).val = ⁅x, a.val⁆ := by
  rw [strictlyPositiveSubmodule_lie_eq, strictlyPositiveSubmodule_lie_quantumTorus_eq,
    Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul]

/-- The commutator action on the positive subalgebra adds exponent degrees. -/
scoped instance instGradedBracketPositive :
    SetLike.GradedBracket (strictlyPositiveGrading d u β) (positiveGrading d.monoid u β) where
  bracket_mem {n p x a} hx ha := by
    rw [mem_positiveGrading_iff, val_lie_positiveSubalgebra]
    exact SetLike.GradedBracket.bracket_mem
      (ℒ := strictlyPositiveGrading d u β) (ℳ := grade R L u β) hx ha

end QuantumTorusAction

end

end TauCeti.QuantumTorus
