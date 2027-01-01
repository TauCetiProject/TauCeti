/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Grading
public import TauCeti.RingTheory.Spectrum.Homogeneous.DegreeZero
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Homogeneous spectra of polynomial and Laurent polynomial rings

The polynomial ring `k[t]` and the Laurent polynomial ring `k[t, t⁻¹]`, realised as the monoid
algebras of `ℕ` and `ℤ`, with `t` homogeneous, illustrate the homogeneous spectrum.

* Over a field, `k[t, t⁻¹]` with `t` of degree `1` has the zero ideal as its only point, although
  its prime spectrum is infinite. If `2 ≠ 0` in `k`, it is commutative but not graded-commutative:
  the Koszul sign rule would give `t ^ 2 = -t ^ 2`.
* Over a semifield, the homogeneous spectrum of `k[t]` with `t` of degree `2` is the Sierpiński
  space, with generic point `(0)` and closed point `(t)`.
* Over any commutative ring `A`, the homogeneous spectrum of the `2`-periodic ring `A[β, β⁻¹]`, with
  `β` of degree `2`, is the prime spectrum of `A`. For `A = ℤ` this is the coefficient ring of
  complex `K`-theory.
-/

public section

open AddMonoidAlgebra SetLike

namespace TauCeti

namespace HomogeneousSpectrum

section Laurent

variable {k : Type*} [Field k]

/-- The only point of the homogeneous spectrum of `k[t, t⁻¹]`, with `t` of degree `1`, is the zero
ideal. -/
theorem asHomogeneousIdeal_laurent_eq_bot (p : HomogeneousSpectrum (grade k : ℤ → _)) :
    p.asHomogeneousIdeal = ⊥ := by
  refine HomogeneousIdeal.ext' fun i x hx ↦ ⟨fun hxp ↦ ?_, fun h ↦ ?_⟩
  · rw [← single_coeff_eq_of_mem_grade hx] at hxp ⊢
    obtain h | h := eq_or_ne (x.coeff i) 0
    · simp [h]
    · exact absurd hxp (p.notMem_of_isUnit (isUnit_single (AddGroup.isAddUnit i) h.isUnit))
  · rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h
    exact h ▸ zero_mem _

noncomputable instance : Unique (HomogeneousSpectrum (grade k : ℤ → _)) where
  default := Classical.arbitrary _
  uniq p := HomogeneousSpectrum.ext <| by simp only [asHomogeneousIdeal_laurent_eq_bot]

/-- If `2 ≠ 0` in a commutative ring `A`, the ring `A[t, t⁻¹]`, with `t` of degree `1`, is not
graded-commutative. -/
theorem not_isEpsilonCommutative_laurent {A : Type*} [CommRing A] (h2 : (2 : A) ≠ 0) :
    ¬ IsEpsilonCommutative (grade A : ℤ → Submodule A A[ℤ])
      fun m n ↦ (-1 : (grade A (0 : ℤ))ˣ) ^ (m * n) := by
  intro h
  have := IsEpsilonCommutative.mul_self_eq_neg (grade A : ℤ → Submodule A A[ℤ])
    (ε := fun m n ↦ (-1 : (grade A (0 : ℤ))ˣ) ^ (m * n)) (m := 1) (by simp)
    (single_mem_grade (1 : ℤ) (1 : A))
  rw [single_mul_single] at this
  have h1 : (1 : A) = -1 := by simpa using congrArg (fun x : A[ℤ] ↦ x.coeff 2) this
  exact h2 (by linear_combination h1)

end Laurent

section Polynomial

variable (k : Type*) [Semiring k]

/-- The grading of `k[t]` with `t` of degree `2`. -/
private noncomputable abbrev evenGrading : ℤ → Submodule k k[ℕ] :=
  gradeBy k ((AddMonoidHom.mulLeft (2 : ℤ)).comp (Nat.castAddMonoidHom ℤ))

variable {k : Type*} [Semifield k]

private theorem single_zero_notMem {p : HomogeneousSpectrum (evenGrading k)} {c : k} (hc : c ≠ 0) :
    (single 0 c : k[ℕ]) ∉ p.asHomogeneousIdeal :=
  p.notMem_of_isUnit (isUnit_single isAddUnit_zero hc.isUnit)

private theorem toIdeal_eq_bot {p : HomogeneousSpectrum (evenGrading k)}
    (h : (single 1 1 : k[ℕ]) ∉ p.asHomogeneousIdeal) : p.asHomogeneousIdeal.toIdeal = ⊥ := by
  rw [HomogeneousIdeal.toIdeal_eq_bot]
  refine HomogeneousIdeal.ext' fun i x hx ↦ ⟨fun hxp ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, c, rfl⟩ :=
      exists_eq_single_of_mem_gradeBy (fun m n h ↦ by simpa using h) hx
    obtain rfl | hc := eq_or_ne c 0
    · simp
    have ht : IsHomogeneousElem (evenGrading k) (single 1 1) := ⟨_, single_mem_gradeBy _ _ _⟩
    have hx' : (single n c : k[ℕ]) = single 0 c * single 1 1 ^ n := by
      simp [single_pow, single_mul_single]
    rw [hx', p.mul_mem_iff ⟨_, single_mem_gradeBy _ _ _⟩
      ((homogeneousSubmonoid (evenGrading k)).pow_mem ht n)] at hxp
    exact absurd (p.mem_of_pow_mem ht (hxp.resolve_left (single_zero_notMem hc))) h
  · rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h
    exact h ▸ zero_mem _

private theorem toIdeal_eq_span {p : HomogeneousSpectrum (evenGrading k)}
    (h : (single 1 1 : k[ℕ]) ∈ p.asHomogeneousIdeal) :
    p.asHomogeneousIdeal.toIdeal = Ideal.span {single 1 1} := by
  refine le_antisymm (p.asHomogeneousIdeal.isHomogeneous.le_iff_forall_homogeneous.2 ?_)
    ((Ideal.span_singleton_le_iff_mem _).2 h)
  rintro x ⟨i, hxi⟩ hx
  obtain ⟨n, c, rfl⟩ :=
      exists_eq_single_of_mem_gradeBy (fun m n h ↦ by simpa using h) hxi
  obtain rfl | hn := eq_or_ne n 0
  · obtain rfl | hc := eq_or_ne c 0
    · simp
    · exact absurd hx (single_zero_notMem hc)
  · refine Ideal.mem_span_singleton'.2 ⟨single (n - 1) c, ?_⟩
    rw [single_mul_single, mul_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)]

/-- The homogeneous spectrum of `k[t]`, with `t` of degree `2`, consists of the two points `(0)` and
`(t)`. -/
theorem exists_forall_eq_or_eq_polynomial :
    ∃ p q : HomogeneousSpectrum
        (gradeBy k ((AddMonoidHom.mulLeft (2 : ℤ)).comp (Nat.castAddMonoidHom ℤ))),
      p.asHomogeneousIdeal.toIdeal = ⊥ ∧ q.asHomogeneousIdeal.toIdeal = Ideal.span {single 1 1} ∧
        p ≠ q ∧ ∀ r, r = p ∨ r = q := by
  have ht : IsHomogeneousElem (evenGrading k) (single 1 1) := ⟨_, single_mem_gradeBy _ _ _⟩
  -- A point containing `t` exists because `(t)` is proper, and one not containing `t` because `t`
  -- is not nilpotent.
  obtain ⟨q, hq, -⟩ := exists_le_disjoint
    (⟨_, Ideal.isHomogeneous_span_singleton (evenGrading k) ht⟩ :
      HomogeneousIdeal (evenGrading k)) ⊥ <| by
      rw [Submonoid.coe_bot, Set.disjoint_singleton_right]
      intro h
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h
      have := congrArg (fun x : k[ℕ] ↦ x.coeff 0) ha
      simp [AddMonoidAlgebra.one_def] at this
  obtain ⟨p, -, hp⟩ := exists_le_disjoint (⊥ : HomogeneousIdeal (evenGrading k))
    (Submonoid.powers (single 1 1)) <| by
      rw [Set.disjoint_right]
      rintro _ ⟨n, rfl⟩ h
      simp [single_pow] at h
  have hqt : (single 1 1 : k[ℕ]) ∈ q.asHomogeneousIdeal :=
    hq (Ideal.mem_span_singleton_self _)
  have hpt : (single 1 1 : k[ℕ]) ∉ p.asHomogeneousIdeal :=
    Set.disjoint_right.1 hp (Submonoid.mem_powers _)
  refine ⟨p, q, toIdeal_eq_bot hpt, toIdeal_eq_span hqt, fun h ↦ hpt (h ▸ hqt), fun r ↦ ?_⟩
  by_cases hr : (single 1 1 : k[ℕ]) ∈ r.asHomogeneousIdeal
  · exact .inr <| HomogeneousSpectrum.ext <| HomogeneousIdeal.toIdeal_injective <|
      (toIdeal_eq_span hr).trans (toIdeal_eq_span hqt).symm
  · exact .inl <| HomogeneousSpectrum.ext <| HomogeneousIdeal.toIdeal_injective <|
      (toIdeal_eq_bot hr).trans (toIdeal_eq_bot hpt).symm

/-- For a semifield `k` and `t` of degree two, the basic open `D(t)` identifies the homogeneous
spectrum of `k[t]` with Sierpiński space. The generic point `(0)` maps to `True` and the closed
point `(t)` to `False`. -/
theorem isHomeomorph_mem_basicOpen_polynomial (k : Type*) [Semifield k] :
    IsHomeomorph fun r : HomogeneousSpectrum
        (gradeBy k ((AddMonoidHom.mulLeft (2 : ℤ)).comp (Nat.castAddMonoidHom ℤ))) ↦
      r ∈ basicOpen _ (single 1 1 : k[ℕ]) := by
  classical
  obtain ⟨p, q, hp, hq, _, hall⟩ := exists_forall_eq_or_eq_polynomial (k := k)
  have hpt : p ∈ basicOpen _ (single 1 1 : k[ℕ]) := by
    rw [mem_basicOpen, ← HomogeneousIdeal.mem_iff, hp, Ideal.mem_bot]
    simp
  have hqt : q ∉ basicOpen _ (single 1 1 : k[ℕ]) := by
    rw [mem_basicOpen, not_not, ← HomogeneousIdeal.mem_iff, hq]
    exact Ideal.mem_span_singleton_self _
  have hpq : p ⤳ q := by
    rw [specializes_iff_le, ← asHomogeneousIdeal_le_asHomogeneousIdeal,
      ← toIdeal_le_toIdeal_iff, hp]
    exact bot_le
  refine isHomeomorph_iff_exists_inverse.2 ⟨continuous_Prop.2
    (basicOpen (evenGrading k) (single 1 1)).isOpen,
    ({True} : Set Prop).piecewise (fun _ ↦ p) (fun _ ↦ q), ?_, ?_,
    isOpen_singleton_true.continuous_piecewise_of_specializes
      continuous_const continuous_const (fun _ ↦ hpq)⟩
  · intro r
    rcases hall r with rfl | rfl
    · exact Set.piecewise_eq_of_mem _ _ _ (Set.mem_singleton_iff.2 (eq_true hpt))
    · exact Set.piecewise_eq_of_notMem _ _ _ fun h ↦ hqt (of_eq_true (Set.mem_singleton_iff.1 h))
  · intro b
    by_cases hb : b
    · rw [Set.piecewise_eq_of_mem _ _ _ (Set.mem_singleton_iff.2 (eq_true hb))]
      exact propext ⟨fun _ ↦ hb, fun _ ↦ hpt⟩
    · rw [Set.piecewise_eq_of_notMem _ _ _ (fun h ↦ hb (of_eq_true (Set.mem_singleton_iff.1 h)))]
      exact propext ⟨fun h ↦ (hqt h).elim, fun h ↦ (hb h).elim⟩

end Polynomial

section Periodic

variable (A : Type*) [CommRing A]

/-- For the `2`-periodic ring `A[β, β⁻¹]`, with `β` of degree `2`, sending a point of the
homogeneous spectrum to its intersection with `A` is a homeomorphism to the prime spectrum of
`A`. -/
theorem isHomeomorph_comap_comapZero_laurent :
    IsHomeomorph fun p : HomogeneousSpectrum (gradeBy A (AddMonoidHom.mulLeft (2 : ℤ))) ↦
      PrimeSpectrum.comap (algebraMap A (gradeBy A (AddMonoidHom.mulLeft (2 : ℤ)) 0))
        (comapZero p) := by
  have hcoe (a : A) :
      (algebraMap A (gradeBy A (AddMonoidHom.mulLeft (2 : ℤ)) 0) a : A[ℤ]) = single 0 a :=
    (GradeZero.coe_algebraMap _ a).trans (by simp)
  obtain ⟨β, hβ⟩ : IsUnit (single 1 1 : A[ℤ]) := isUnit_single (AddGroup.isAddUnit 1) isUnit_one
  refine (PrimeSpectrum.isHomeomorph_comap_of_bijective ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩).comp
    (isHomeomorph_comapZero_of_unit two_ne_zero β (by simp [hβ]))
  · have h : (single 0 a : A[ℤ]) = single 0 b := by rw [← hcoe, hab, hcoe]
    simpa using congrArg (fun x : A[ℤ] ↦ x.coeff 0) h
  · refine ⟨(x : A[ℤ]).coeff 0, Subtype.ext ?_⟩
    rw [hcoe]
    refine single_coeff_eq_of_mem_gradeBy (f := AddMonoidHom.mulLeft (2 : ℤ))
      (mul_right_injective₀ two_ne_zero) ?_
    rw [map_zero]
    exact x.property

end Periodic

end HomogeneousSpectrum

end TauCeti
