/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Invariant.Defs

import Mathlib.Algebra.Polynomial.Lifts

/-!
# Artin's theorem for actions with finite orbits

Let a group `G`, of any cardinality, act on a field `L` by ring automorphisms, and let `K` be the
field of invariants (`Algebra.IsInvariant K L G`). An element `x` of `L` is integral over `K`
exactly when its orbit is finite. Its minimal polynomial is then the product of `X - y` over the
orbit, so it is separable, its roots are the orbit, and its degree is the index of the stabilizer.
Hence `L / K` is Galois as soon as every orbit is finite.

The group need not be finite, act faithfully or carry a topology. The two cases of interest are
the fixed subfield `FixedPoints.subfield G L` of an action, and the fixed field of a subgroup of
`Gal(L/K)`, in `TauCeti.FieldTheory.Galois.FiniteIndex`. For a finite group acting on a commutative
ring, integrality is Mathlib's `Algebra.IsInvariant.isIntegral`.

## Main results

* `IsIntegral.finite_orbit`: an element integral over a base fixed by `G` has a finite orbit.
* `Algebra.IsInvariant.isIntegral_iff_finite_orbit`: over the invariants, the converse holds too.
* `Algebra.IsInvariant.map_minpoly_eq_prod_orbit`: the minimal polynomial of `x` is the product of
  `X - y` over the orbit of `x`.
* `Algebra.IsInvariant.orbit_eq_rootSet_minpoly`: the orbit is the root set of the minimal
  polynomial.
* `Algebra.IsInvariant.natDegree_minpoly_eq_index_stabilizer`: the degree of `x` is the index of its
  stabilizer.
* `Algebra.IsInvariant.isSeparable_of_isIntegral`: integral elements are separable.
* `Algebra.IsInvariant.isGalois_of_isAlgebraic` and `Algebra.IsInvariant.isGalois_of_finite_orbit`:
  the extension is Galois if it is algebraic, or if all orbits are finite.
* `FixedPoints.isGalois_subfield`: **Artin's theorem** for the fixed subfield of an action with
  finite orbits.

## References

* [S. Lang, *Algebra*][serge_lang_algebra], Chapter VI, §1, Theorem 1.8 (Artin's theorem), whose
  proof bounds degrees by orbit polynomials.
* The minimal-polynomial argument follows the shape of
  `TauCeti.FiniteField.map_minpoly_eq_prod_orbit` in
  `TauCeti/FieldTheory/Finite/Minpoly/Orbit.lean`, which treats the Frobenius orbit over a finite
  base field.
-/

public section

open Polynomial MulAction

section Integral

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private theorem orbit_subset_rootSet_of_monic [IsDomain B] {G : Type*} [Monoid G]
    [MulSemiringAction G B] [SMulCommClass G A B] {p : A[X]} (hp : p.Monic) {x : B}
    (hx : aeval x p = 0) : orbit G x ⊆ p.rootSet B := by
  rintro _ ⟨g, rfl⟩
  refine mem_rootSet'.mpr ⟨(hp.map _).ne_zero, ?_⟩
  simpa [hx] using aeval_algHom_apply (MulSemiringAction.toAlgHom A B g) x p

/-- **An integral element has a finite orbit** under every monoid acting by endomorphisms of the
algebra: its orbit consists of roots of one monic polynomial. -/
theorem IsIntegral.finite_orbit [IsDomain B] (G : Type*) [Monoid G] [MulSemiringAction G B]
    [SMulCommClass G A B] {x : B} (hx : IsIntegral A x) : (orbit G x).Finite := by
  obtain ⟨p, hp, hpx⟩ := hx
  exact (p.rootSet B).toFinite.subset (orbit_subset_rootSet_of_monic hp hpx)

namespace Algebra.IsInvariant

variable (A) {G : Type*} [Group G] [MulSemiringAction G B] [Algebra.IsInvariant A B G] {x : B}

-- The product of `X - y` over a finite orbit is invariant, so it has a monic lift.
private theorem exists_monic_map_eq_prod_orbit (hx : (orbit G x).Finite) :
    ∃ q : A[X], q.map (algebraMap A B) = ∏ y ∈ hx.toFinset, (X - C y) ∧ q.Monic := by
  classical
  set s := hx.toFinset
  have hs : ∀ y, y ∈ s ↔ y ∈ orbit G x := fun y ↦ Set.Finite.mem_toFinset hx
  have hinv (g : G) : (∏ y ∈ s, (X - C y)).map (MulSemiringAction.toRingHom G B g) =
      ∏ y ∈ s, (X - C y) := by
    rw [Polynomial.map_prod]
    simp_rw [Polynomial.map_sub, map_X, map_C, MulSemiringAction.toRingHom_apply]
    refine Finset.prod_nbij' (g • ·) (g⁻¹ • ·) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      (fun y _ ↦ inv_smul_smul g y) (fun y _ ↦ smul_inv_smul g y) fun y _ ↦ rfl
    · exact (hs _).mpr (mem_orbit_of_mem_orbit g ((hs y).mp hy))
    · exact (hs _).mpr (mem_orbit_of_mem_orbit g⁻¹ ((hs y).mp hy))
  have hlifts : ∏ y ∈ s, (X - C y) ∈ lifts (algebraMap A B) :=
    (lifts_iff_coeff_lifts _).mpr fun n ↦ isInvariant (G := G) _ fun g ↦ by
      simpa [coeff_map] using congrArg (fun p : B[X] ↦ p.coeff n) (hinv g)
  obtain ⟨q, hq, -, hmonic⟩ := lifts_and_natDegree_eq_and_monic hlifts
    (monic_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C y)
  exact ⟨q, hq, hmonic⟩

/-- **An element with a finite orbit is integral over the invariants**: it is a root of the product
of `X - y` over its orbit, whose coefficients are invariant. -/
theorem isIntegral_of_finite_orbit (hx : (orbit G x).Finite) : IsIntegral A x := by
  obtain ⟨q, hq, hmonic⟩ := exists_monic_map_eq_prod_orbit A hx
  refine ⟨q, hmonic, ?_⟩
  rw [← eval_map, hq, eval_prod]
  exact Finset.prod_eq_zero (hx.mem_toFinset.mpr (mem_orbit_self x)) (by simp)

variable (G) in
/-- **An element of a domain is integral over the invariants exactly when its orbit is finite.** -/
theorem isIntegral_iff_finite_orbit [IsDomain B] [SMulCommClass G A B] :
    IsIntegral A x ↔ (orbit G x).Finite :=
  ⟨fun hx ↦ hx.finite_orbit G, isIntegral_of_finite_orbit A⟩

end Algebra.IsInvariant

end Integral

namespace Algebra.IsInvariant

variable (K : Type*) {L : Type*} (G : Type*) [Field K] [Field L] [Algebra K L] [Group G]
  [MulSemiringAction G L] [SMulCommClass G K L] [Algebra.IsInvariant K L G]

variable {G} in
/-- **Artin's minimal polynomial for a finite orbit**: over the field of invariants of a group, the
minimal polynomial of an element with finite orbit is, read in `L[X]`, the product of `X - y` over
that orbit. -/
theorem map_minpoly_eq_prod_orbit {x : L} (hx : (orbit G x).Finite) :
    (minpoly K x).map (algebraMap K L) = ∏ y ∈ hx.toFinset, (X - C y) := by
  obtain ⟨q, hq, _⟩ := exists_monic_map_eq_prod_orbit K hx
  have hint : IsIntegral K x := isIntegral_of_finite_orbit K hx
  have hmonic : ((minpoly K x).map (algebraMap K L)).Monic := (minpoly.monic hint).map _
  -- the minimal polynomial divides the lift of the orbit product
  have hqx : aeval x q = 0 := by
    rw [aeval_def, ← eval_map, hq, eval_prod]
    exact Finset.prod_eq_zero (hx.mem_toFinset.mpr (mem_orbit_self x)) (by simp)
  have h₁ : (minpoly K x).map (algebraMap K L) ∣ ∏ y ∈ hx.toFinset, (X - C y) :=
    hq ▸ Polynomial.map_dvd _ (minpoly.dvd _ x hqx)
  -- and each element of the orbit is a simple factor of the minimal polynomial
  have h₂ : ∏ y ∈ hx.toFinset, (X - C y) ∣ (minpoly K x).map (algebraMap K L) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.prod_X_sub_C_dvd_iff_le_roots hmonic.ne_zero,
      Finset.val_le_iff_val_subset]
    intro y hy
    rw [mem_roots hmonic.ne_zero, IsRoot.def, eval_map, ← aeval_def]
    exact (mem_rootSet.mp (orbit_subset_rootSet_of_monic (minpoly.monic hint) (minpoly.aeval K x)
      (hx.mem_toFinset.mp hy))).2
  exact eq_of_monic_of_associated hmonic (monic_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C y)
    (associated_of_dvd_dvd h₁ h₂)

/-- **The orbit of an integral element is the root set of its minimal polynomial** over the field of
invariants. -/
theorem orbit_eq_rootSet_minpoly {x : L} (hx : IsIntegral K x) :
    orbit G x = (minpoly K x).rootSet L := by
  have hfin := hx.finite_orbit G
  ext y
  rw [mem_rootSet, aeval_def, ← eval_map, map_minpoly_eq_prod_orbit K hfin, eval_prod,
    Finset.prod_eq_zero_iff]
  simp [minpoly.ne_zero hx, sub_eq_zero]

/-- **The degree over the field of invariants is the index of the stabilizer.** When the orbit is
infinite both sides are `0`: the element is then not integral over the invariants. -/
theorem natDegree_minpoly_eq_index_stabilizer (x : L) :
    (minpoly K x).natDegree = (stabilizer G x).index := by
  rw [index_stabilizer]
  by_cases hx : (orbit G x).Finite
  · rw [← natDegree_map (algebraMap K L), map_minpoly_eq_prod_orbit K hx,
      natDegree_prod _ _ fun y _ ↦ X_sub_C_ne_zero y, Set.ncard_eq_toFinset_card _ hx]
    simp
  · rw [minpoly.eq_zero (mt (IsIntegral.finite_orbit G) hx), natDegree_zero, Set.Infinite.ncard hx]

include G in
/-- **Elements integral over the field of invariants are separable over it**, whatever the
characteristic: the minimal polynomial is a product of distinct linear factors. -/
theorem isSeparable_of_isIntegral {x : L} (hx : IsIntegral K x) : IsSeparable K x := by
  rw [IsSeparable, ← separable_map (algebraMap K L),
    map_minpoly_eq_prod_orbit K (hx.finite_orbit G)]
  exact separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h

include G in
/-- **Infinite Artin's theorem**: a field algebraic over the invariants of a group action is Galois
over them. The minimal polynomial of an element splits as the separable product of `X - y` over its
finite orbit. -/
theorem isGalois_of_isAlgebraic [Algebra.IsAlgebraic K L] : IsGalois K L where
  to_normal :=
    { isAlgebraic := Algebra.IsAlgebraic.isAlgebraic
      splits' x := by
        rw [map_minpoly_eq_prod_orbit K ((Algebra.IsIntegral.isIntegral (R := K) x).finite_orbit G)]
        exact Splits.prod fun y _ ↦ Splits.X_sub_C y }
  to_isSeparable := ⟨fun x ↦ isSeparable_of_isIntegral K G (Algebra.IsIntegral.isIntegral x)⟩

variable {G} in
/-- **Artin's theorem for finite orbits**: if every orbit of a group acting on a field is finite,
the field is Galois over the invariants. -/
theorem isGalois_of_finite_orbit (h : ∀ x : L, (orbit G x).Finite) : IsGalois K L :=
  have : Algebra.IsIntegral K L := ⟨fun x ↦ isIntegral_of_finite_orbit K (h x)⟩
  isGalois_of_isAlgebraic K G

end Algebra.IsInvariant

namespace FixedPoints

/-- The fixed subfield of an action is its field of invariants. -/
instance isInvariant_subfield (G L : Type*) [Group G] [Field L] [MulSemiringAction G L] :
    Algebra.IsInvariant (FixedPoints.subfield G L) L G where
  isInvariant x hx := ⟨⟨x, hx⟩, rfl⟩

/-- **Artin's theorem**: a field is Galois over the fixed subfield of a group action with finite
orbits. The group need not be finite and the action need not be faithful. -/
theorem isGalois_subfield {G L : Type*} [Group G] [Field L] [MulSemiringAction G L]
    (h : ∀ x : L, (orbit G x).Finite) : IsGalois (FixedPoints.subfield G L) L :=
  Algebra.IsInvariant.isGalois_of_finite_orbit _ h

end FixedPoints
