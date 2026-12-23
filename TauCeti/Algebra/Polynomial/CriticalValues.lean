/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Critical values of polynomials

The critical values of a polynomial `p` with coefficients in `R`, computed in an `R`-algebra
`S` that is a domain, are the values `p(x)` at the roots `x ∈ S` of the derivative `p′`. Over
an algebraically closed field of characteristic zero they are the finite branch values of the
map `x ↦ p(x)` of the projective line; the point at infinity, over which a polynomial of degree
at least two is always ramified, is not part of this set.

Following Mathlib's `Polynomial.rootSet`, the roots of the zero polynomial form the empty set,
so a polynomial with vanishing derivative has no critical values.

The chain rule `(p ∘ q)′ = (p′ ∘ q) · q′` gives the bookkeeping for composites used in Belyi's
construction: the critical values of `p ∘ q` lie in the image under `p` of the critical values
of `q` together with the critical values of `p`, with equality whenever the derivatives of `p`
and `q` do not vanish after mapping into `S` and every critical point of `p` lies in the range
of `q` (in particular, over any algebraically closed field).

## Main declarations

* `Polynomial.criticalValues`: the critical values of `p` in `S`.
* `Polynomial.mem_criticalValues_self_iff`: membership in the critical values of a polynomial
  over a domain, computed in the domain itself, via roots of `p′`.
* `Polynomial.criticalValues_mapsTo`: functoriality of critical values along an algebra
  homomorphism into a faithful domain.
* `Polynomial.criticalValues_comp_subset`: the critical values of a composite.
* `Polynomial.criticalValues_comp_of_subset_range`: equality for composites when the derivatives
  remain nonzero and all critical points of `p` lie in the range of `q`.
* `Polynomial.criticalValues_comp`: equality over an algebraically closed field when the
  derivatives of `p` and `q` remain nonzero.
* `Polynomial.algebraMap_mem_criticalValues_of_isAlgClosed`: a critical value lying in the
  base ring, attained in some faithful domain algebra, is attained in every faithful algebraically
  closed field algebra.

## References

* Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in
  Mathematics 106, Springer, 2009, Exercise 1.12 and its hint.
* Bernhard Köck, *Belyi's theorem revisited*, Beiträge zur Algebra und Geometrie 45 (2004),
  253–265, §3.
-/

public section

open scoped Polynomial

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]

variable (S) in
/-- The critical values of `p` in `S`: the values of `p` at the roots of its derivative in `S`.
When `S` is an algebraically closed field of characteristic zero, these are the finite branch
values of `p` regarded as a self-map of the projective line. -/
noncomputable def criticalValues (p : R[X]) : Set S :=
  (fun x ↦ aeval x p) '' (derivative p).rootSet S

variable (S) in
/-- The critical values of `p` are the image of the roots of `p′` under `x ↦ p(x)`. -/
theorem criticalValues_def (p : R[X]) :
    p.criticalValues S = (fun x ↦ aeval x p) '' (derivative p).rootSet S :=
  (rfl)

@[simp]
theorem mem_criticalValues {p : R[X]} {y : S} :
    y ∈ p.criticalValues S ↔ ∃ x ∈ (derivative p).rootSet S, aeval x p = y :=
  Iff.rfl

/-- For a polynomial over a domain with nonzero derivative, its critical values in the domain
itself are the values `p(x)` at the roots `x` of `p′`. -/
theorem mem_criticalValues_self_iff {p : S[X]} (hp : derivative p ≠ 0) {y : S} :
    y ∈ p.criticalValues S ↔ ∃ x, (derivative p).IsRoot x ∧ p.eval x = y := by
  simp [mem_rootSet_of_ne hp]

theorem aeval_mem_criticalValues {p : R[X]} {x : S} (hx : x ∈ (derivative p).rootSet S) :
    aeval x p ∈ p.criticalValues S :=
  Set.mem_image_of_mem _ hx

theorem criticalValues_finite (p : R[X]) : (p.criticalValues S).Finite :=
  ((derivative p).rootSet_finite S).image _

/-- A polynomial of degree at most one has no critical values. -/
theorem criticalValues_eq_empty_of_natDegree_le_one {p : R[X]} (hp : p.natDegree ≤ 1) :
    p.criticalValues S = ∅ := by
  rw [criticalValues_def, eq_C_of_natDegree_le_zero
    ((natDegree_derivative_le p).trans (Nat.sub_le_of_le_add hp)), rootSet_C, Set.image_empty]

@[simp]
theorem criticalValues_C (a : R) : (C a).criticalValues S = ∅ :=
  criticalValues_eq_empty_of_natDegree_le_one (by rw [natDegree_C]; exact zero_le_one)

@[simp]
theorem criticalValues_zero : (0 : R[X]).criticalValues S = ∅ := by
  rw [← C_0, criticalValues_C]

@[simp]
theorem criticalValues_one : (1 : R[X]).criticalValues S = ∅ := by
  rw [← C_1, criticalValues_C]

@[simp]
theorem criticalValues_X : (X : R[X]).criticalValues S = ∅ :=
  criticalValues_eq_empty_of_natDegree_le_one natDegree_X_le

variable (S) in
/-- Critical values are unchanged by first extending the coefficients along a scalar tower. -/
@[simp]
theorem criticalValues_map {T : Type*} [CommRing T] [Algebra R T] [Algebra T S]
    [IsScalarTower R T S] (p : R[X]) :
    (p.map (algebraMap R T)).criticalValues S = p.criticalValues S := by
  simp [criticalValues_def, derivative_map, aeval_map_algebraMap]

/-- An `R`-algebra homomorphism carries critical values to critical values whenever the derivative
does not vanish in the target without already vanishing in the source. -/
theorem criticalValues_mapsTo' {S' : Type*} [CommRing S'] [IsDomain S'] [Algebra R S'] {p : R[X]}
    (hp : (derivative p).map (algebraMap R S') = 0 → (derivative p).map (algebraMap R S) = 0)
    (f : S →ₐ[R] S') : (p.criticalValues S).MapsTo f (p.criticalValues S') := by
  rintro _ ⟨x, hx, rfl⟩
  rw [← aeval_algHom_apply]
  exact aeval_mem_criticalValues (rootSet_maps_to' hp f hx)

/-- An `R`-algebra homomorphism into a faithful `R`-algebra domain carries critical values to
critical values. -/
theorem criticalValues_mapsTo {S' : Type*} [CommRing S'] [IsDomain S'] [Algebra R S']
    [FaithfulSMul R S'] {p : R[X]} (f : S →ₐ[R] S') :
    (p.criticalValues S).MapsTo f (p.criticalValues S') :=
  criticalValues_mapsTo' (fun h ↦ by
    rw [(Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective R S')).mp h,
      Polynomial.map_zero]) f

/-- The critical values of `p ∘ q` lie in the image under `p` of the critical values of `q`,
together with the critical values of `p`. -/
theorem criticalValues_comp_subset (p q : R[X]) :
    (p.comp q).criticalValues S ⊆ (fun y ↦ aeval y p) '' q.criticalValues S ∪
      p.criticalValues S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [derivative_comp, mem_rootSet', Polynomial.map_mul, map_mul, aeval_comp] at hx
  obtain ⟨hne, hx⟩ := hx
  rcases mul_eq_zero.mp hx with h | h
  · refine Or.inl ⟨aeval x q, aeval_mem_criticalValues ?_, (aeval_comp x).symm⟩
    exact mem_rootSet'.mpr ⟨left_ne_zero_of_mul hne, h⟩
  · simp only [aeval_comp]
    refine Or.inr (aeval_mem_criticalValues (mem_rootSet'.mpr ⟨fun h' ↦ ?_, h⟩))
    exact right_ne_zero_of_mul hne (by rw [map_comp, h', zero_comp])

/-- If the derivatives of `p` and `q` remain nonzero after mapping into `S` and every critical
point of `p` in `S` lies in the range of `x ↦ q(x)`, then the critical values of `p ∘ q` in `S`
are the image under `p` of the critical values of `q`, together with the critical values of `p`. -/
theorem criticalValues_comp_of_subset_range {p q : R[X]}
    (hp : (derivative p).map (algebraMap R S) ≠ 0)
    (hq : (derivative q).map (algebraMap R S) ≠ 0)
    (hrange : (derivative p).rootSet S ⊆ Set.range fun x : S ↦ aeval x q) :
    (p.comp q).criticalValues S = (fun y ↦ aeval y p) '' q.criticalValues S ∪
      p.criticalValues S := by
  refine (criticalValues_comp_subset p q).antisymm ?_
  have hpq : (derivative (p.comp q)).map (algebraMap R S) ≠ 0 := by
    rw [derivative_comp, Polynomial.map_mul, map_comp]
    refine mul_ne_zero hq fun h ↦ ?_
    rcases comp_eq_zero_iff.mp h with h | ⟨-, h⟩
    · exact hp h
    · exact hq (by rw [← derivative_map, h, derivative_C])
  -- A root `x` of either factor of `(p′ ∘ q) · q′` is a root of `(p ∘ q)′`.
  have key (x : S) (hx : aeval x (derivative q) * aeval (aeval x q) (derivative p) = 0) :
      aeval (aeval x q) p ∈ (p.comp q).criticalValues S := by
    rw [← aeval_comp]
    refine aeval_mem_criticalValues (mem_rootSet'.mpr ⟨hpq, ?_⟩)
    rwa [derivative_comp, map_mul, aeval_comp]
  rintro _ (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact key x (by rw [aeval_eq_zero_of_mem_rootSet hx, zero_mul])
  · obtain ⟨x, rfl⟩ := hrange hy
    exact key x (by rw [aeval_eq_zero_of_mem_rootSet hy, mul_zero])

/-- Over an algebraically closed field `L`, the critical values of a composite `p ∘ q` whose
factors have nonzero derivatives in `L[X]` are the image under `p` of the critical values of `q`,
together with the critical values of `p`. -/
theorem criticalValues_comp {L : Type*} [Field L] [IsAlgClosed L] [Algebra R L] {p q : R[X]}
    (hp : (derivative p).map (algebraMap R L) ≠ 0)
    (hq : (derivative q).map (algebraMap R L) ≠ 0) :
    (p.comp q).criticalValues L = (fun y ↦ aeval y p) '' q.criticalValues L ∪
      p.criticalValues L := by
  refine criticalValues_comp_of_subset_range hp hq fun y _ ↦ ?_
  have hqdeg : (q.map (algebraMap R L)).natDegree ≠ 0 := fun h ↦
    hq (by rw [← derivative_map, derivative_of_natDegree_zero h])
  obtain ⟨x, hx⟩ := IsAlgClosed.eval_surjective hqdeg y
  exact ⟨x, by simpa [eval_map_algebraMap] using hx⟩

/-- A critical value of `p ∈ R[X]` that lies in `R` and is attained at a critical point in some
faithful `R`-algebra domain `S` is also a critical value of `p` in every algebraically closed
field `Ω` that is a faithful `R`-algebra. -/
theorem algebraMap_mem_criticalValues_of_isAlgClosed {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [Algebra R Ω] [FaithfulSMul R S] [FaithfulSMul R Ω] {p : R[X]} {c : R}
    (h : algebraMap R S c ∈ p.criticalValues S) : algebraMap R Ω c ∈ p.criticalValues Ω := by
  obtain ⟨x, hx, hxc⟩ := mem_criticalValues.mp h
  have : IsDomain R := IsDomain.of_faithfulSMul R S
  have hx_alg : IsAlgebraic R x :=
    ⟨derivative p, ne_zero_of_mem_rootSet hx, aeval_eq_zero_of_mem_rootSet hx⟩
  let A := Algebra.adjoin R ({x} : Set S)
  have : Algebra.IsAlgebraic R A :=
    (Subalgebra.isAlgebraic_iff A).mp (Algebra.isAlgebraic_adjoin_singleton_iff.mpr hx_alg)
  have hmem : algebraMap R A c ∈ p.criticalValues A := by
    refine ⟨⟨x, Algebra.subset_adjoin rfl⟩, ?_, ?_⟩
    · refine (mem_rootSet_of_ne (ne_zero_of_mem_rootSet hx)).mpr ?_
      exact Subtype.ext (by simp [aeval_eq_zero_of_mem_rootSet hx])
    · exact Subtype.ext (by simp [hxc])
  simpa using criticalValues_mapsTo (IsAlgClosed.lift (R := R) (S := A) (M := Ω)) hmem

end Polynomial
