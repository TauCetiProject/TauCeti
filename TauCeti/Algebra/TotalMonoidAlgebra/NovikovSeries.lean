/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TotalMonoidAlgebra.Convolution
public import TauCeti.Algebra.TotalMonoidAlgebra.MapDomain
public import TauCeti.RingTheory.NovikovSeries.BaseChange
public import TauCeti.RingTheory.NovikovSeries.Functoriality
public import TauCeti.RingTheory.NovikovSeries.Grading
import TauCeti.RingTheory.NovikovSeries.LeadingTerm

/-!
# Total additive monoid algebras as Novikov series

Let `P` be an additive monoid with finite decompositions (`Finset.HasAntidiagonal P`), and
`ℓ : P →+ ℝ` an additive map whose sublevel sets `{p | ℓ p ≤ c}` are finite. Then every function
`P → S` has only finitely many nonzero coefficients below each bound, so it is a Novikov series
for the period map `ℓ` (`TauCeti.NovikovSeries S P ℓ`). Both rings multiply by the same
convolution over the decompositions `p = a + b`, so the identity of coefficient functions is an
algebra isomorphism `TotalAddMonoidAlgebra.toNovikovSeries` from Mathlib's total additive monoid
algebra `S⟦P⟧` onto the Novikov series. It restricts to the identity on the finitely supported
functions `S[P]`.

More generally, if `φ : P →+ H` is injective and `N : H →+ ℝ` is a period map whose restriction
`N ∘ φ` has finite sublevel sets, extension by zero along `φ` identifies `S⟦P⟧` with the Novikov
series in `NovikovSeries S H N` supported in the image of `φ`
(`TotalAddMonoidAlgebra.toSupportedNovikovSeries`). For instance `P` may be a submonoid of an
abelian group `H` whose period map has finite sublevel sets on `P` but not on `H`.

Through the first isomorphism, `S⟦P⟧` is a domain as soon as `S` is a nontrivial ring and `S[P]`
has no zero divisors (`TotalAddMonoidAlgebra.isDomain_of_finite_setOf_le`), by the corresponding
result `TauCeti.NovikovSeries.instIsDomain` for Novikov series, which compares leading terms. This
applies to every submonoid `P` of a `ℚ`-vector space admitting such an `ℓ` (such a `P` has unique
sums), over a domain `S` that is a ring.

Every monoid with such an `ℓ` has finite decompositions (`Finset.antidiagonalOfFiniteSublevels`); by
subsingletonness of `Finset.HasAntidiagonal`, the results here apply to whichever structure is
given.

## Main definitions

* `TotalAddMonoidAlgebra.toNovikovSeries`: the `R`-algebra isomorphism
  `S⟦P⟧ ≃ₐ[R] NovikovSeries S P ℓ` keeping every coefficient.
* `TotalAddMonoidAlgebra.toSupportedNovikovSeries`: extension by zero along an injective
  `φ : P →+ H`, an `R`-algebra isomorphism from `S⟦P⟧` onto the Novikov series in
  `NovikovSeries S H N` supported in the image of `φ`.

## Main results

* `TotalAddMonoidAlgebra.toNovikovSeries_ofAddMonoidAlgebraRingHom`: on finitely supported functions
  the isomorphism is the inclusion `TauCeti.NovikovSeries.ofAddMonoidAlgebra`.
* `TotalAddMonoidAlgebra.coeff_toNovikovSeries_smul`: the Novikov module action agrees with
  convolution on coefficient families.
* `TotalAddMonoidAlgebra.toNovikovSeries_mapDomain`: finite fibre sums agree with Novikov
  pushforward for the pulled-back period.
* `TotalAddMonoidAlgebra.isDomain_of_finite_setOf_le`: `S⟦P⟧` is a domain when `S` is a
  nontrivial ring and `S[P]` has no zero divisors.
-/

public section

open Finset TauCeti

namespace TotalAddMonoidAlgebra

variable {R S P : Type*} [AddMonoid P] [HasAntidiagonal P] [DecidableEq P] {ℓ : P →+ ℝ}

section Algebra

variable [CommSemiring R] [Semiring S] [Algebra R S]

variable (R) in
/-- For an additive map `ℓ : P →+ ℝ` with finite sublevel sets, the identity of coefficient
functions is an `R`-algebra isomorphism from the total additive monoid algebra `S⟦P⟧` onto the
Novikov series `NovikovSeries S P ℓ` for the period map `ℓ`: both products are the convolution over
the decompositions `p = a + b`. -/
noncomputable def toNovikovSeries (hℓ : ∀ c : ℝ, {p | ℓ p ≤ c}.Finite) :
    S⟦P⟧ ≃ₐ[R] NovikovSeries S P ℓ where
  toFun x := ⟨x.coeff, fun C ↦ (hℓ C).subset fun _ hp ↦ hp.2.le⟩
  invFun a := ofCoeff a.coeff
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    ext p
    rw [NovikovSeries.coeff_mul_eq_sum (s := antidiagonal p) (fun q hq ↦ mem_antidiagonal.1 hq)
      fun u v huv _ _ ↦ mem_antidiagonal.2 huv]
    exact coeff_mul x y p
  map_add' _ _ := rfl
  map_smul' r x := by
    ext p
    simp [NovikovSeries.coeff_smul, coeff_smul]

variable (hℓ : ∀ c : ℝ, {p | ℓ p ≤ c}.Finite)

@[simp]
theorem coeff_toNovikovSeries (x : S⟦P⟧) (p : P) :
    (toNovikovSeries R hℓ x).coeff p = x.coeff p :=
  (rfl)

@[simp]
theorem coeff_toNovikovSeries_symm (a : NovikovSeries S P ℓ) (p : P) :
    ((toNovikovSeries R hℓ).symm a).coeff p = a.coeff p :=
  (rfl)

/-- The Novikov module action agrees with convolution on the coefficient family.
For scalar coefficients, use `NovikovSeries.smul_eq_convolution` followed by
`NovikovSeries.convolution_smulAddHom_eq_mul` to read the left side as a product. -/
theorem coeff_toNovikovSeries_smul {N : Type*} [AddCommMonoid N] [Module S N]
    (x : S⟦P⟧) (v : NovikovSeries N P ℓ) :
    letI := NovikovSeries.module S N ℓ
    (toNovikovSeries R hℓ x • v).coeff = convolution x v.coeff := by
  funext p
  rw [NovikovSeries.coeff_smul_eq_sum (s := antidiagonal p)
    (fun a ha ↦ mem_antidiagonal.mp ha) fun _ _ h _ _ ↦ mem_antidiagonal.mpr h]
  simp [convolution_apply]

@[simp]
theorem toNovikovSeries_single (p : P) (s : S) :
    toNovikovSeries R hℓ (single p s) = NovikovSeries.single p s := by
  ext q
  simp [NovikovSeries.coeff_single, coeff_single]

/-- On finitely supported functions, `toNovikovSeries` is the inclusion of the monoid algebra
`S[P]` into the Novikov series. -/
@[simp]
theorem toNovikovSeries_ofAddMonoidAlgebraRingHom (x : AddMonoidAlgebra S P) :
    toNovikovSeries R hℓ (ofAddMonoidAlgebraRingHom x) = NovikovSeries.ofAddMonoidAlgebra x := by
  ext p
  simp

/-- For a period with finite sublevel sets, pushing forward formal series agrees with
Novikov pushforward from the pulled-back period. Finite fibres ensure that the pulled-back
period again has finite sublevel sets. -/
theorem toNovikovSeries_mapDomain {Q : Type*} [AddMonoid Q] [HasAntidiagonal Q] [DecidableEq Q]
    {L : Q →+ ℝ} (hL : ∀ c : ℝ, {q | L q ≤ c}.Finite)
    (f : P →+ Q) (hf : ∀ q, (f ⁻¹' {q}).Finite) (x : S⟦P⟧) :
    toNovikovSeries R hL (mapDomain f hf x) =
      NovikovSeries.mapAlgHom (AlgHom.id R S) f
        (N := L.comp f) (N' := L) ⟨1, one_pos, fun p ↦ by simp⟩
        (toNovikovSeries R (ℓ := L.comp f)
          (fun c ↦ (hL c).preimage' fun q _ ↦ hf q) x) := by
  ext q
  rw [coeff_toNovikovSeries, coeff_mapDomain, NovikovSeries.mapAlgHom_apply,
    NovikovSeries.coeff_map_eq_sum _ _ _ _ (hf q).toFinset]
  · simp
  · simp
  · simp

end Algebra

/-! ### Extension by zero -/

section Supported

variable {H : Type*} [AddMonoid H] {N : H →+ ℝ} [CommSemiring R] [Semiring S] [Algebra R S]
  {φ : P →+ H}

variable (R φ) in
/-- **Extension by zero.** Let `φ : P →+ H` be injective and `N : H →+ ℝ` a period map whose
restriction `N ∘ φ` has finite sublevel sets. Then extending coefficient functions by zero
outside the image of `φ` is an `R`-algebra isomorphism from `S⟦P⟧` onto the Novikov series in
`NovikovSeries S H N` supported in the image of `φ`. It is `toNovikovSeries` followed by the
pushforward `TauCeti.NovikovSeries.mapAlgHom` along `φ`. -/
noncomputable def toSupportedNovikovSeries (hφ : Function.Injective φ)
    (hℓ : ∀ c : ℝ, {p | N (φ p) ≤ c}.Finite) :
    S⟦P⟧ ≃ₐ[R] NovikovSeries.supportedSubalgebra R S N (AddMonoidHom.mrange φ) :=
  AlgEquiv.ofBijective
    (((NovikovSeries.mapAlgHom (AlgHom.id R S) φ ⟨1, one_pos, fun _ ↦ (one_mul _).symm⟩).comp
      (toNovikovSeries R (ℓ := N.comp φ) hℓ).toAlgHom).codRestrict _ fun x ↦
        (NovikovSeries.mem_supportedSubalgebra R S N).2 fun h hh ↦ by
          rw [AlgHom.comp_apply, NovikovSeries.mapAlgHom_apply] at hh
          obtain ⟨p, -, rfl⟩ := NovikovSeries.support_map_subset _ _ _ _ hh
          exact ⟨p, rfl⟩)
    ⟨(AlgHom.injective_codRestrict _ _ _).2 fun x y hxy ↦
      (toNovikovSeries R (ℓ := N.comp φ) hℓ).injective <|
        NovikovSeries.map_injective ((AlgHom.id R S : S →+* S) : S →+ S) φ _
          (fun _ _ h ↦ by simpa using h) hφ <| by
          simpa only [AlgHom.comp_apply, NovikovSeries.mapAlgHom_apply, AlgEquiv.toAlgHom_apply]
            using hxy,
      fun a ↦ ⟨ofCoeff fun p ↦ (a : NovikovSeries S H N).coeff (φ p), Subtype.ext <| by
        rw [AlgHom.coe_codRestrict, AlgHom.comp_apply, NovikovSeries.mapAlgHom_apply]
        refine NovikovSeries.map_eq_of_support_subset _ φ _ hφ ?_ fun p ↦ by simp
        rw [← AddMonoidHom.coe_mrange]
        exact (NovikovSeries.mem_supportedSubalgebra R S N).1 a.property⟩⟩

variable (hφ : Function.Injective φ) (hℓ : ∀ c : ℝ, {p | N (φ p) ≤ c}.Finite)

/-- Extension by zero is the pushforward along `φ` of the Novikov series `toNovikovSeries x` for
the period map `N ∘ φ`. -/
theorem coe_toSupportedNovikovSeries (x : S⟦P⟧) :
    (toSupportedNovikovSeries R φ hφ hℓ x : NovikovSeries S H N) =
      NovikovSeries.mapAlgHom (AlgHom.id R S) φ ⟨1, one_pos, fun _ ↦ (one_mul _).symm⟩
        (toNovikovSeries R (ℓ := N.comp φ) hℓ x) :=
  (rfl)

/-- Extension by zero keeps the coefficient at each exponent `φ p`. -/
@[simp]
theorem coeff_toSupportedNovikovSeries (x : S⟦P⟧) (p : P) :
    (toSupportedNovikovSeries R φ hφ hℓ x : NovikovSeries S H N).coeff (φ p) = x.coeff p := by
  rw [coe_toSupportedNovikovSeries, NovikovSeries.mapAlgHom_apply,
    NovikovSeries.coeff_map_of_injective _ _ _ hφ]
  simp

/-- Extension by zero sends the monomial `s q^p` to the monomial `s q^(φ p)`. -/
@[simp]
theorem toSupportedNovikovSeries_single (p : P) (s : S) :
    (toSupportedNovikovSeries R φ hφ hℓ (single p s) : NovikovSeries S H N) =
      NovikovSeries.single (φ p) s := by
  rw [coe_toSupportedNovikovSeries, toNovikovSeries_single, NovikovSeries.mapAlgHom_apply,
    NovikovSeries.map_single]
  simp

/-- Extension by zero has zero coefficients outside the image of `φ`. -/
theorem coeff_toSupportedNovikovSeries_of_notMem_range (x : S⟦P⟧) {h : H}
    (hh : h ∉ Set.range φ) :
    (toSupportedNovikovSeries R φ hφ hℓ x : NovikovSeries S H N).coeff h = 0 := by
  rw [coe_toSupportedNovikovSeries, NovikovSeries.mapAlgHom_apply,
    NovikovSeries.coeff_map_eq_zero_of_notMem_range _ _ _ _ hh]

/-- The inverse of extension by zero restricts a supported Novikov series along `φ`. -/
@[simp]
theorem coeff_toSupportedNovikovSeries_symm
    (a : NovikovSeries.supportedSubalgebra R S N (AddMonoidHom.mrange φ)) (p : P) :
    ((toSupportedNovikovSeries R φ hφ hℓ).symm a).coeff p =
      (a : NovikovSeries S H N).coeff (φ p) := by
  rw [← coeff_toSupportedNovikovSeries (R := R) hφ hℓ, AlgEquiv.apply_symm_apply]

end Supported

/-- Let `ℓ : P →+ ℝ` have finite sublevel sets. If `S` is nontrivial and the monoid algebra `S[P]`
has no zero divisors, the total additive monoid algebra `S⟦P⟧` is a domain. Both hypotheses on
`S` are needed, since `S[P]` is a subring of `S⟦P⟧`. -/
theorem isDomain_of_finite_setOf_le [Ring S] [Nontrivial S] [NoZeroDivisors (AddMonoidAlgebra S P)]
    (hℓ : ∀ c : ℝ, {p | ℓ p ≤ c}.Finite) : IsDomain S⟦P⟧ :=
  (toNovikovSeries ℕ hℓ).toMulEquiv.isDomain (NovikovSeries S P ℓ)

end TotalAddMonoidAlgebra
