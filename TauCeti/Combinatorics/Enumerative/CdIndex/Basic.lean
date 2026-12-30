/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.AbIndex
public import TauCeti.Combinatorics.Enumerative.CdIndex.Substitution
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.EulerianPoset
import TauCeti.Combinatorics.Enumerative.CdIndex.Existence

/-!
# The cd-index of an Eulerian poset

Let `P` be a finite bounded Eulerian poset, graded so that its least element has grade `0`
(`GradeMinOrder ℕ P`). Its ab-index `Ψ_P(a, b)` can be written in exactly one way as a
noncommutative polynomial in `c = a + b` and `d = ab + ba`. That polynomial is the **cd-index**
`Φ_P(c, d)` of `P`: it is characterized by `Φ_P(a + b, ab + ba) = Ψ_P(a, b)`. It encodes the flag
h-vector of `P` without the redundancy forced by the Eulerian condition.

We define `TauCeti.cdIndex P R` with coefficients in any commutative ring `R`. The cd-index has
integer coefficients, in the sense that the coefficients over `R` are the images of those over `ℤ`.
If `P` has rank `n`, then `Φ_P` is homogeneous of weight `n - 1`, where `c` has weight `1` and `d`
has weight `2`.

As for the ab-index, `TauCeti.cdIndex` is defined for every graded poset with a greatest element. If
the ab-index is not a polynomial in `a + b` and `ab + ba`, as for the three-element chain, the value
is `0`.

## Main definitions

* `TauCeti.cdIndex P R`: the cd-index of `P`, with coefficients in `R`.

## Main results

* `TauCeti.IsEulerian.cdSubst_cdIndex`: `Φ_P(a + b, ab + ba) = Ψ_P(a, b)`.
* `TauCeti.IsEulerian.cdIndex_eq_iff`: this equation characterizes the cd-index.
* `TauCeti.cdIndex_mem_wordSpan`: the cd-index is homogeneous of weight `n - 1`.
* `TauCeti.IsEulerian.basisFreeMonoid_repr_cdIndex`: the coefficients of the cd-index are integers.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Section 3.17.
* M. M. Bayer and A. Klapper, *A new index for polytopes*, Discrete Comput. Geom. 6 (1991), 33–47.
* The characterization, the integrality and the homogeneity are adapted from
  `existsUnique_cdSubst_eq_posetABIndex` and `exists_eq_sum_cdWordsOfWeight` in the file
  `EnumerativeCombinatorics/Poset/Eulerian/CDIndex.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant).
-/

public section

namespace TauCeti

open FreeAlgebra
open TauCeti.GradedAlgebra (wordSpan)

section Defs

variable (P R : Type*) [PartialOrder P] [GradeOrder ℕ P] [OrderTop P] [CommRing R]

/-- The **cd-index** of a graded poset `P` with a greatest element, with coefficients in `R`: the
noncommutative polynomial `Φ` in the letters `c = ι 0` and `d = ι 1` whose image under the
substitution `c ↦ a + b`, `d ↦ ab + ba` is the ab-index of `P`. There is at most one. It exists
when `P` is a finite bounded Eulerian poset with `grade ℕ ⊥ = 0`
(`TauCeti.IsEulerian.cdSubst_cdIndex`). If there is none, the value is `0`. -/
noncomputable def cdIndex : FreeAlgebra R (Fin 2) :=
  Function.extend (cdSubst R) id 0 (abIndex P R)

/-- The cd-index is the preimage of the ab-index under the substitution `c ↦ a + b`, `d ↦ ab + ba`,
extended by `0` to the polynomials that have no preimage. -/
theorem cdIndex_def : cdIndex P R = Function.extend (cdSubst R) id 0 (abIndex P R) := by
  rw [cdIndex]

variable {P R}

/-- A polynomial whose image under `c ↦ a + b`, `d ↦ ab + ba` is the ab-index is the cd-index. -/
theorem cdIndex_eq_of_cdSubst_eq {Φ : FreeAlgebra R (Fin 2)} (h : cdSubst R Φ = abIndex P R) :
    cdIndex P R = Φ := by
  rw [cdIndex, ← h, (cdSubst_injective R).extend_apply, id]

/-- If the ab-index is not a polynomial in `a + b` and `ab + ba`, then the cd-index is `0` by
convention. -/
theorem cdIndex_eq_zero_of_abIndex_notMem_range (h : abIndex P R ∉ (cdSubst R).range) :
    cdIndex P R = 0 := by
  rw [AlgHom.mem_range] at h
  rw [cdIndex, Function.extend_apply' _ _ _ h, Pi.zero_apply]

variable (P R) in
/-- The cd-index of a poset of rank `n` is homogeneous of weight `n - 1`, where `c` has weight `1`
and `d` has weight `2`. -/
theorem cdIndex_mem_wordSpan :
    cdIndex P R ∈ wordSpan R (ι R) ![1, 2] (grade ℕ (⊤ : P) - 1) := by
  by_cases h : abIndex P R ∈ (cdSubst R).range
  · obtain ⟨Φ, hΦ⟩ := (AlgHom.mem_range _).1 h
    rw [cdIndex_eq_of_cdSubst_eq hΦ, ← cdSubst_mem_wordSpan_iff, hΦ]
    exact abIndex_mem_wordSpan P R
  · rw [cdIndex_eq_zero_of_abIndex_notMem_range h]
    exact Submodule.zero_mem _

/-- An order isomorphism that preserves the grade preserves the cd-index. -/
theorem _root_.OrderIso.cdIndex_eq {Q : Type*} [PartialOrder Q] [GradeOrder ℕ Q] [OrderTop Q]
    (e : P ≃o Q) (he : ∀ x, grade ℕ (e x) = grade ℕ x) (R : Type*) [CommRing R] :
    cdIndex P R = cdIndex Q R := by
  rw [cdIndex, cdIndex, e.abIndex_eq he]

end Defs

namespace IsEulerian

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [BoundedOrder P]
  [GradeMinOrder ℕ P]

/-- **The defining property of the cd-index** of a finite bounded Eulerian poset whose least element
has grade `0`: substituting `a + b` for `c` and `ab + ba` for `d` gives the ab-index. -/
@[simp]
theorem cdSubst_cdIndex (hP : IsEulerian P) (R : Type*) [CommRing R] :
    cdSubst R (cdIndex P R) = abIndex P R := by
  obtain ⟨Φ, hΦ⟩ := hP.exists_cdSubst_eq_abIndex R
  rw [cdIndex_eq_of_cdSubst_eq hΦ, hΦ]

/-- **Uniqueness of the cd-index**: for a finite bounded Eulerian poset whose least element has
grade `0`, `Φ` is the cd-index exactly when its image under `c ↦ a + b`, `d ↦ ab + ba` is the
ab-index. -/
theorem cdIndex_eq_iff (hP : IsEulerian P) {R : Type*} [CommRing R] {Φ : FreeAlgebra R (Fin 2)} :
    cdIndex P R = Φ ↔ cdSubst R Φ = abIndex P R :=
  ⟨fun h => h ▸ hP.cdSubst_cdIndex R, cdIndex_eq_of_cdSubst_eq⟩

/-- Evaluating the cd-index at `a + b` and `ab + ba`, for two elements `a` and `b` of an algebra, is
evaluating the ab-index at `a` and `b`. -/
theorem lift_cdIndex (hP : IsEulerian P) {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    (a b : A) : lift R ![a + b, a * b + b * a] (cdIndex P R) = lift R ![a, b] (abIndex P R) := by
  rw [← lift_cdSubst, hP.cdSubst_cdIndex]

/-- Extending the scalars of the cd-index with coefficients in `R` gives the cd-index with
coefficients in the larger ring. -/
@[simp]
theorem lift_ι_cdIndex (hP : IsEulerian P) (R : Type*) {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] : lift R (ι S) (cdIndex P R) = cdIndex P S := by
  refine (cdIndex_eq_of_cdSubst_eq ?_).symm
  rw [← lift_ι_cdSubst, hP.cdSubst_cdIndex, lift_ι_abIndex]

/-- **The cd-index has integer coefficients**: its coefficients in a commutative ring `R` are the
images of its coefficients in `ℤ`. -/
theorem basisFreeMonoid_repr_cdIndex (hP : IsEulerian P) (R : Type*) [CommRing R]
    (w : FreeMonoid (Fin 2)) :
    (basisFreeMonoid R (Fin 2)).repr (cdIndex P R) w =
      ((basisFreeMonoid ℤ (Fin 2)).repr (cdIndex P ℤ) w : ℤ) := by
  rw [← hP.lift_ι_cdIndex ℤ, basisFreeMonoid_repr_lift_ι, eq_intCast]

end IsEulerian

end TauCeti
