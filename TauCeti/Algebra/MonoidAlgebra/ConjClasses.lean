/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.CyclicQuotient
import TauCeti.Algebra.Group.Conj

/-!
# The cyclic quotient of a group ring in conjugacy-class coordinates

For a group `G` and a ring `R`, the product `(a g) (b h) = ab gh` and its rotation `ba hg` have
conjugate group elements and coefficients congruent modulo `[R, R]`. So a class in
`R[G] / [R[G], R[G]]` is the same thing as a finitely supported function on the conjugacy classes
of `G` with values in `R / [R, R]`: add up the coefficients over each conjugacy class. Over a
commutative ring the values lie in `R` itself, and `[R[G], R[G]]` is spanned by the differences
`h g h⁻¹ - g`.

These are the coordinates in which the Hattori–Stallings trace over a group ring becomes a
function on conjugacy classes. The group may be infinite; for a finite group and commutative `R`
the coordinate at a class `C` is the functional `TauCeti.classCoeff R C`.

## Main definitions

* `TauCeti.MonoidAlgebra.cyclicQuotientEquivConjClasses`: the isomorphism
  `R[G] / [R[G], R[G]] ≃ₗ[k] (ConjClasses G →₀ R / [R, R])` for an arbitrary ring `R`.
* `TauCeti.MonoidAlgebra.cyclicQuotientEquivConjClassesOfComm`: the isomorphism
  `R[G] / [R[G], R[G]] ≃ₗ[k] (ConjClasses G →₀ R)` for a commutative ring `R`.

## Main results

* `MonoidAlgebra.mem_commutatorSubmodule_iff`: over a commutative ring, `x` is a sum of
  commutators exactly when its coefficients sum to zero over every conjugacy class.
* `MonoidAlgebra.commutatorSubmodule_eq_span`: over a commutative ring, `[R[G], R[G]]` is the span
  of the differences `h g h⁻¹ - g`.
* `TauCeti.MonoidAlgebra.cyclicQuotientEquivConjClasses_mapRingHom` and
  `TauCeti.MonoidAlgebra.cyclicQuotientEquivConjClasses_mapDomainRingHom`: naturality in the
  coefficient ring and in the group.
* `Finsupp.sum_out_conj_eq_mapDomain_mk`: the sum of a finitely supported function over a conjugacy
  class, as a sum over the cosets of a centralizer.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter IX, Section 2.
* P. Webb, *A Course in Finite Group Representation Theory*, Lemma 9.3.5.
-/

public section

noncomputable section

open MonoidAlgebra

/-- The sum of `f` over the conjugacy class of `g` is the sum of its values at the conjugates of `g`
by representatives of the cosets of the centralizer of `g`. -/
theorem Finsupp.sum_out_conj_eq_mapDomain_mk {G M : Type*} [Group G] [AddCommMonoid M] {g : G}
    {H : Subgroup G} [Fintype (G ⧸ H)] (hH : H = Subgroup.centralizer {g}) (f : G →₀ M) :
    ∑ q : G ⧸ H, f (q.out * g * q.out⁻¹) =
      Finsupp.mapDomain ConjClasses.mk f (ConjClasses.mk g) := by
  classical
  have hbij := ConjClasses.bijOn_out_conj hH
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [Finset.sum_add_distrib, Finsupp.mapDomain_add, h₁, h₂]
  | single x a =>
    rw [Finsupp.mapDomain_single]
    by_cases hx : ConjClasses.mk x = ConjClasses.mk g
    · obtain ⟨q, -, rfl⟩ := hbij.surjOn (ConjClasses.mem_carrier_iff_mk_eq.2 hx)
      rw [hx, Finsupp.single_eq_same, Finset.sum_eq_single q
        (fun q' _ hq ↦ Finsupp.single_eq_of_ne fun h ↦
          hq (hbij.injOn (Set.mem_univ _) (Set.mem_univ _) h)) (by simp)]
      exact Finsupp.single_eq_same
    · rw [Finsupp.single_eq_of_ne (Ne.symm hx)]
      refine Finset.sum_eq_zero fun q _ ↦ Finsupp.single_eq_of_ne ?_
      rintro rfl
      exact hx (ConjClasses.mem_carrier_iff_mk_eq.1 (hbij.mapsTo (Set.mem_univ q)))

namespace TauCeti

/-- A submodule contains all commutators of a monoid algebra once it contains the commutators of
the elements `single g a`. -/
private theorem commutatorSubmodule_le_of_single {k R G : Type*} [Semiring k] [Ring R] [Module k R]
    [Monoid G] {S : Submodule k R[G]}
    (h : ∀ (g h : G) (a b : R), single g a * single h b - single h b * single g a ∈ S) :
    commutatorSubmodule k R[G] ≤ S := by
  refine commutatorSubmodule_le_iff.2 fun x y ↦ ?_
  induction x using induction_linear with
  | zero => simp
  | add x x' hx hx' => simpa [add_mul, mul_add, add_sub_add_comm] using add_mem hx hx'
  | single g a =>
    induction y using induction_linear with
    | zero => simp
    | add y y' hy hy' => simpa [add_mul, mul_add, add_sub_add_comm] using add_mem hy hy'
    | single g' b => exact h g g' a b

section Conjugates

variable (k : Type*) {R G : Type*} [Semiring k] [Ring R] [Module k R] [Group G]

/-- Conjugate elements are congruent modulo commutators (Webb, Lemma 9.3.5). -/
theorem single_conj_sub_single_mem_commutatorSubmodule (g x : G) (r : R) :
    single (x * g * x⁻¹) r - single g r ∈ commutatorSubmodule k R[G] := by
  simpa [single_mul_single, mul_assoc] using
    mul_sub_mul_mem_commutatorSubmodule k _ (single (x * g) r) (single x⁻¹ (1 : R))

/-- Conjugate elements of `G` are congruent modulo the commutators of `R[G]`. -/
theorem single_sub_single_mem_commutatorSubmodule_of_isConj {g h : G} (hgh : IsConj g h)
    (r : R) : single h r - single g r ∈ commutatorSubmodule k R[G] := by
  obtain ⟨x, rfl⟩ := isConj_iff.1 hgh
  exact single_conj_sub_single_mem_commutatorSubmodule k g x r

end Conjugates

namespace MonoidAlgebra

section Ring

variable (k R G : Type*) [Ring k] [Ring R] [Module k R] [Group G]

/-- Add up the coefficients of an element of `R[G]` over each conjugacy class, modulo `[R, R]`. -/
private def toConjClasses : R[G] →ₗ[k] ConjClasses G →₀ cyclicQuotient k R :=
  Finsupp.mapRange.linearMap (commutatorSubmodule k R).mkQ ∘ₗ
    Finsupp.lmapDomain R k ConjClasses.mk ∘ₗ (coeffLinearEquiv k).toLinearMap

variable {R G} in
private theorem toConjClasses_single (g : G) (r : R) :
    toConjClasses k R G (single g r) =
      Finsupp.single (ConjClasses.mk g) (Submodule.Quotient.mk r) := by
  simp [toConjClasses, Finsupp.mapDomain_single]

private theorem commutatorSubmodule_le_ker_toConjClasses :
    commutatorSubmodule k R[G] ≤ LinearMap.ker (toConjClasses k R G) := by
  refine commutatorSubmodule_le_of_single fun g h a b ↦ ?_
  have hc : ConjClasses.mk (g * h) = ConjClasses.mk (h * g) :=
    ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g⁻¹, by simp⟩)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, single_mul_single, single_mul_single,
    toConjClasses_single, toConjClasses_single, hc,
    (Submodule.Quotient.eq _).2 (mul_sub_mul_mem_commutatorSubmodule k R a b)]

/-- The class of `r g` for `r` in `R / [R, R]`. -/
private def cyclicSingle (g : G) : cyclicQuotient k R →ₗ[k] cyclicQuotient k R[G] :=
  (commutatorSubmodule k R).mapQ (commutatorSubmodule k R[G]) (lsingle g) <|
    commutatorSubmodule_le_iff.2 fun x y ↦ by
      simpa [single_mul_single] using
        mul_sub_mul_mem_commutatorSubmodule k R[G] (single g x) (single 1 y)

/-- **Conjugacy-class coordinates on the cyclic quotient of a group ring.** For an arbitrary ring
`R`, adding up coefficients over conjugacy classes identifies `R[G] / [R[G], R[G]]` with the
finitely supported functions on the conjugacy classes of `G` valued in `R / [R, R]`. -/
def cyclicQuotientEquivConjClasses :
    cyclicQuotient k R[G] ≃ₗ[k] ConjClasses G →₀ cyclicQuotient k R :=
  LinearEquiv.ofLinearMap
    ((commutatorSubmodule k R[G]).liftQ (toConjClasses k R G)
      (commutatorSubmodule_le_ker_toConjClasses k R G))
    (Finsupp.lsum ℕ fun c ↦ cyclicSingle k R G c.out)
    (by
      ext c r : 4
      simp [cyclicSingle, toConjClasses_single])
    (by
      ext g r : 3
      simpa [cyclicSingle, toConjClasses_single, Submodule.Quotient.eq] using
        single_sub_single_mem_commutatorSubmodule_of_isConj k
          (ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mk_out (ConjClasses.mk g)).symm) r)

variable {R G}

@[simp]
theorem cyclicQuotientEquivConjClasses_mk (x : R[G]) :
    cyclicQuotientEquivConjClasses k R G (Submodule.Quotient.mk x) =
      (Finsupp.mapDomain ConjClasses.mk x.coeff).mapRange (commutatorSubmodule k R).mkQ
        (map_zero _) := by rfl

@[simp]
theorem cyclicQuotientEquivConjClasses_symm_single (g : G) (r : R) :
    (cyclicQuotientEquivConjClasses k R G).symm
        (Finsupp.single (ConjClasses.mk g) (Submodule.Quotient.mk r)) =
      Submodule.Quotient.mk (single g r) := by
  rw [LinearEquiv.symm_apply_eq, cyclicQuotientEquivConjClasses_mk, coeff_single,
    Finsupp.mapDomain_single, Finsupp.mapRange_single, Submodule.mkQ_apply]

/-- Conjugacy-class coordinates are natural in the coefficient ring. -/
@[simp]
theorem cyclicQuotientEquivConjClasses_mapRingHom {S : Type*} [Ring S] (φ : R →+* S)
    (c : cyclicQuotient ℤ R[G]) :
    cyclicQuotientEquivConjClasses ℤ S G (cyclicQuotientRingHomMap (mapRingHom G φ) c) =
      (cyclicQuotientEquivConjClasses ℤ R G c).mapRange (cyclicQuotientRingHomMap φ)
        (map_zero _) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, hx, hy,
      Finsupp.mapRange_add (map_add _)]
  | single g r => simp [Finsupp.mapDomain_single]

/-- Conjugacy-class coordinates are natural in the group: pushing forward along `p : H →* G` adds
up the coordinates of the classes of `H` with the same image in `G`. -/
@[simp]
theorem cyclicQuotientEquivConjClasses_mapDomainRingHom {H : Type*} [Group H] (p : H →* G)
    (c : cyclicQuotient ℤ R[H]) :
    cyclicQuotientEquivConjClasses ℤ R G (cyclicQuotientRingHomMap (mapDomainRingHom R p) c) =
      Finsupp.mapDomain (ConjClasses.map p) (cyclicQuotientEquivConjClasses ℤ R H c) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, hx, hy, Finsupp.mapDomain_add]
  | single g r => simp [Finsupp.mapDomain_single]

/-- The coordinate at the class of `1` is the identity-coefficient functional `cyclicCoeffOne`. -/
theorem cyclicQuotientEquivConjClasses_apply_one (c : cyclicQuotient ℤ R[G]) :
    cyclicQuotientEquivConjClasses ℤ R G c 1 = cyclicCoeffOne R G c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [Submodule.Quotient.mk_add, map_add, map_add, add_apply, hx, hy]
  | single g r =>
    by_cases hg : g = 1
    · simp [hg, Finsupp.mapDomain_single, ConjClasses.one_eq_mk_one]
    · have h1 : (1 : ConjClasses G) ≠ ConjClasses.mk g := by
        rwa [ConjClasses.one_eq_mk_one, Ne, ConjClasses.mk_one_eq_mk_iff]
      simp [Finsupp.mapDomain_single, Finsupp.single_eq_of_ne h1,
        Finsupp.single_eq_of_ne (Ne.symm hg)]

end Ring

section CommRing

variable (k R G : Type*) [Ring k] [CommRing R] [Module k R] [Group G]

/-- **Conjugacy-class coordinates over a commutative ring**: adding up coefficients over conjugacy
classes identifies `R[G] / [R[G], R[G]]` with the finitely supported `R`-valued functions on the
conjugacy classes of `G`. -/
def cyclicQuotientEquivConjClassesOfComm : cyclicQuotient k R[G] ≃ₗ[k] ConjClasses G →₀ R :=
  (cyclicQuotientEquivConjClasses k R G).trans
    (Finsupp.mapRange.linearEquiv (cyclicQuotientEquivOfComm k R))

variable {R G}

@[simp]
theorem cyclicQuotientEquivConjClassesOfComm_mk (x : R[G]) :
    cyclicQuotientEquivConjClassesOfComm k R G (Submodule.Quotient.mk x) =
      Finsupp.mapDomain ConjClasses.mk x.coeff := by
  ext c
  simp [cyclicQuotientEquivConjClassesOfComm]

@[simp]
theorem cyclicQuotientEquivConjClassesOfComm_symm_single (g : G) (r : R) :
    (cyclicQuotientEquivConjClassesOfComm k R G).symm (Finsupp.single (ConjClasses.mk g) r) =
      Submodule.Quotient.mk (single g r) := by
  rw [LinearEquiv.symm_apply_eq, cyclicQuotientEquivConjClassesOfComm_mk, coeff_single,
    Finsupp.mapDomain_single]

/-- Over a commutative ring, `cyclicQuotientEquivConjClassesOfComm` is the coordinate system
`cyclicQuotientEquivConjClasses` with `R / [R, R]` identified with `R`. -/
theorem cyclicQuotientEquivConjClassesOfComm_apply (c : cyclicQuotient k R[G])
    (C : ConjClasses G) :
    cyclicQuotientEquivConjClassesOfComm k R G c C =
      cyclicQuotientEquivOfComm k R (cyclicQuotientEquivConjClasses k R G c C) := by rfl

/-- Over commutative rings, conjugacy-class coordinates are natural in the coefficient ring. -/
@[simp]
theorem cyclicQuotientEquivConjClassesOfComm_mapRingHom {S : Type*} [CommRing S] (φ : R →+* S)
    (c : cyclicQuotient ℤ R[G]) :
    cyclicQuotientEquivConjClassesOfComm ℤ S G (cyclicQuotientRingHomMap (mapRingHom G φ) c) =
      (cyclicQuotientEquivConjClassesOfComm ℤ R G c).mapRange φ (map_zero φ) := by
  ext C
  simp [cyclicQuotientEquivConjClassesOfComm_apply]

/-- Over a commutative ring, conjugacy-class coordinates are natural in the group. -/
@[simp]
theorem cyclicQuotientEquivConjClassesOfComm_mapDomainRingHom {H : Type*} [Group H] (p : H →* G)
    (c : cyclicQuotient ℤ R[H]) :
    cyclicQuotientEquivConjClassesOfComm ℤ R G
        (cyclicQuotientRingHomMap (mapDomainRingHom R p) c) =
      Finsupp.mapDomain (ConjClasses.map p) (cyclicQuotientEquivConjClassesOfComm ℤ R H c) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  simp [← Finsupp.mapDomain_comp, Function.comp_def]

/-- Over a commutative ring, the coordinate at the class of `1` is the identity-coefficient
functional `cyclicCoeffOne`. -/
theorem cyclicQuotientEquivConjClassesOfComm_apply_one (c : cyclicQuotient ℤ R[G]) :
    cyclicQuotientEquivConjClassesOfComm ℤ R G c 1 =
      cyclicQuotientEquivOfComm ℤ R (cyclicCoeffOne R G c) := by
  rw [cyclicQuotientEquivConjClassesOfComm_apply, cyclicQuotientEquivConjClasses_apply_one]

/-- The sum of the conjugacy-class coordinates is the augmentation. -/
theorem sum_cyclicQuotientEquivConjClassesOfComm (c : cyclicQuotient ℤ R[G]) :
    (cyclicQuotientEquivConjClassesOfComm ℤ R G c).sum (fun _ r ↦ r) =
      cyclicQuotientEquivOfComm ℤ R (cyclicQuotientRingHomMap (augmentation R G) c) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [cyclicQuotientEquivConjClassesOfComm_mk, cyclicQuotientRingHomMap_mk,
    cyclicQuotientEquivOfComm_mk, augmentation_eq_sum_coeff,
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum]

end CommRing

end MonoidAlgebra

end TauCeti

namespace MonoidAlgebra

variable {R G : Type*} [CommRing R] [Group G]

/-- **Commutators in a group ring.** Over a commutative ring, an element of `R[G]` is a sum of
commutators exactly when its coefficients sum to zero over every conjugacy class. -/
theorem mem_commutatorSubmodule_iff {k : Type*} [Ring k] [Module k R] {x : R[G]} :
    x ∈ TauCeti.commutatorSubmodule k R[G] ↔ Finsupp.mapDomain ConjClasses.mk x.coeff = 0 := by
  rw [← TauCeti.MonoidAlgebra.cyclicQuotientEquivConjClassesOfComm_mk k,
    LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]

variable (R G) in
/-- Over a commutative ring, `[R[G], R[G]]` is spanned by the differences `h g h⁻¹ - g` of
conjugate group elements. -/
theorem commutatorSubmodule_eq_span :
    TauCeti.commutatorSubmodule R R[G] =
      Submodule.span R (Set.range fun p : G × G ↦
        (single (p.1 * p.2 * p.1⁻¹) 1 - single p.2 1 : R[G])) := by
  refine le_antisymm (TauCeti.commutatorSubmodule_le_of_single fun g h a b ↦ ?_)
    (Submodule.span_le.2 ?_)
  · have hmem : single (g * (h * g) * g⁻¹) (1 : R) - single (h * g) 1 ∈
        Submodule.span R (Set.range fun p : G × G ↦
          (single (p.1 * p.2 * p.1⁻¹) 1 - single p.2 1 : R[G])) :=
      Submodule.subset_span ⟨(g, h * g), rfl⟩
    simpa [single_mul_single, smul_sub, mul_assoc, mul_comm b a] using
      Submodule.smul_mem _ (a * b) hmem
  · rintro _ ⟨⟨h, g⟩, rfl⟩
    exact TauCeti.single_conj_sub_single_mem_commutatorSubmodule R g h 1

end MonoidAlgebra

end
