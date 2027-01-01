/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Descent
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# Cocharacters from an exponent monoid

For a monoid `X` and a bialgebra map `π : H →ₐc[R] R[X]`, each monoid morphism
`ψ : X →* Multiplicative ℤ` defines a map from `H` to the Laurent polynomial
bialgebra. It takes a monomial with exponent `x` in the image of `π` to a Laurent
monomial of exponent `(ψ x).toAdd` with the same coefficient.

For a commutative group `X` and a morphism `D(X) → G = Spec H` with coordinate
map `π`, this construction gives the composite cocharacter `𝔾ₘ → D(X) → G`.
On points it sends a unit `u` to the image of the point with character
`χ ↦ u ^ ⟨χ, ψ⟩`.

## Main declarations

* `TauCeti.DiagonalizableGroup.pointsMulEquiv_pointsHom_toMultiplicativeBialgEquiv_symm`: the point
  of `D(Multiplicative ℤ)` attached to a unit `u` has the character `n ↦ u ^ n`. By
  `TauCeti.DiagonalizableGroup.pointsMulEquiv_symm_pointsMulEquiv_pointsHom`, the points attached to
  `u` over two base rings correspond to each other.
* `BialgHom.cocharacter`: composition of `π` with the monoid algebra map induced by `ψ`.
  For a commutative group `X` the point formula is `BialgHom.pointsHom_cocharacter`.
* `BialgHom.cocharacter_id_single`: evaluation on a monoid algebra monomial.
* `BialgHom.cocharacter_id_comp`: factorization of the map through `π`.
* `BialgHom.cocharacter_one`: the trivial exponent map gives the trivial cocharacter.
* `BialgHom.cocharacter_injective`: the construction is injective in `ψ` when `π` is surjective
  and `R` is nontrivial.
* `BialgHom.cocharacter_comp`: naturality under precomposition by a bialgebra map.
* `BialgHom.cocharacter_comp_of_comp_eq`: compatibility with a morphism of exponent monoids.
* `BialgHom.eq_of_forall_cocharacter_id_apply_eq`: cocharacters that separate the characters
  distinguish functions on the diagonalizable group.
* `BialgHom.exists_cocharacter_eq_iff`: over a ring with connected spectrum, vanishing on the kernel
  of a surjective `π` characterizes the cocharacters induced by this construction.
* `BialgHom.cocharacter_monoidAlgebraBaseChange`: the cocharacter of a fixed `ψ` commutes with base
  change.
* `BialgHom.ker_le_ker_cocharacter`: the kernel contains the kernel of `π`.
* `BialgHom.pointsHom_cocharacter_mul`, `BialgHom.cocharacter_pow` and `BialgHom.cocharacter_inv`:
  products on points, powers and inverses of exponent maps.
* `BialgHom.cocharacterWeightSpace_cocharacter`: the weight spaces of a representation for the
  cocharacter of `ψ` are the sums of its `X`-weight spaces over the elements with a given
  pairing with `ψ`. In particular a vector of weight `χ` for `X` has weight `⟨χ, ψ⟩` for the
  cocharacter (`BialgHom.weightSpace_le_cocharacterWeightSpace_cocharacter`).
* `BialgHom.iSup_cocharacterWeightSpace_cocharacter`: the sum of the weight spaces for the
  cocharacter of `ψ` over a set of weights, in terms of the `X`-weight spaces.
* `BialgHom.weightFiltration_cocharacter`: the steps of the weight filtration for the cocharacter of
  `ψ` are the sums of the `X`-weight spaces over the elements whose pairing with `ψ` is bounded
  below.
* `BialgHom.pairing_le_pairing_of_forall_weightFiltration_le`: an inclusion between the weight
  filtrations of two cocharacters compares their pairings with the weights of the representation.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open WithConv

-- Not `@[simp]`: `DiagonalizableGroup.pointsMulEquiv_apply` simplifies the left-hand side.
/-- The isomorphism from `𝔾ₘ` to the diagonalizable group with character group `ℤ` sends a unit `u`
to the point with character `n ↦ u ^ n`. -/
theorem TauCeti.DiagonalizableGroup.pointsMulEquiv_pointsHom_toMultiplicativeBialgEquiv_symm
    {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (u : Aˣ) :
    pointsMulEquiv (R := R) (Cocharacter.pointsHom A
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm.toBialgHom u) =
        zpowersHom Aˣ u := by
  refine MonoidHom.ext_mint (Units.ext ?_)
  simp [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply]

/-- The value at a unit `u` of a cocharacter with coordinate map `l`, in terms of the isomorphism
from `𝔾ₘ` to the diagonalizable group with character group `ℤ`: it is the image of the point with
character `n ↦ u ^ n`. -/
theorem BialgHom.mapDomain_toMultiplicativeBialgEquiv_comp_pointsMulEquiv_symm
    {R A H : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Semiring H] [Bialgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) (u : Aˣ) :
    BialgHom.mapDomain ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
      ((TauCeti.DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Aˣ u)) =
        TauCeti.Cocharacter.pointsHom A l u := by
  rw [← TauCeti.DiagonalizableGroup.pointsMulEquiv_pointsHom_toMultiplicativeBialgEquiv_symm
    (R := R), MulEquiv.symm_apply_apply]
  ext h
  simp [TauCeti.Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply]

/-- **Change of the base ring**: for an algebra `A` over `R` and over `S`, the points over `R` and
over `S` of the diagonalizable group with character group `ℤ` which are attached to a unit `u` of
`A` have the same character. -/
theorem TauCeti.DiagonalizableGroup.pointsMulEquiv_symm_pointsMulEquiv_pointsHom
    {R S A : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring A] [Algebra R A] [Algebra S A]
    (u : Aˣ) :
    (pointsMulEquiv (R := S)).symm (pointsMulEquiv (R := R) (Cocharacter.pointsHom A
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm.toBialgHom u)) =
        Cocharacter.pointsHom A
          (AddMonoidAlgebra.toMultiplicativeBialgEquiv S S ℤ).symm.toBialgHom u := by
  rw [MulEquiv.symm_apply_eq, pointsMulEquiv_pointsHom_toMultiplicativeBialgEquiv_symm,
    pointsMulEquiv_pointsHom_toMultiplicativeBialgEquiv_symm]

namespace BialgHom

open TauCeti

universe u v w x

section

variable {R : Type u} {H : Type v} {X : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Monoid X] (π : H →ₐc[R] MonoidAlgebra R X)

/-- The bialgebra map to Laurent polynomials induced by an exponent map `ψ` after `π`. -/
noncomputable def cocharacter (ψ : X →* Multiplicative ℤ) : H →ₐc[R] LaurentPolynomial R :=
  (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm.toBialgHom.comp
    ((MonoidAlgebra.mapDomainBialgHom R ψ).comp π)

/-- In the monoid algebra of `Multiplicative ℤ`, the cocharacter is `π` followed by the
monoid algebra map induced by `ψ`. -/
@[simp]
theorem toMultiplicativeBialgEquiv_comp_cocharacter (ψ : X →* Multiplicative ℤ) :
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp (π.cocharacter ψ) =
      (MonoidAlgebra.mapDomainBialgHom R ψ).comp π := by
  ext h
  simp [cocharacter]

/-- The map induced by `ψ` sends a monoid algebra monomial to the Laurent monomial
with the same coefficient and the exponent specified by the cocharacter. -/
@[simp]
theorem cocharacter_id_single (ψ : X →* Multiplicative ℤ) (χ : X) (r : R) :
    (BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ (MonoidAlgebra.single χ r) =
      AddMonoidAlgebra.single (ψ χ).toAdd r := by
  simp only [cocharacter, BialgHom.comp_apply, BialgHom.id_apply,
    MonoidAlgebra.mapDomainBialgHom_single, BialgEquiv.toBialgHom_eq_ofClass,
    BialgHom.coe_ofClass, AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single]

/-- The cocharacter factors through `π` and the map induced by `ψ`. -/
@[simp]
theorem cocharacter_id_comp (ψ : X →* Multiplicative ℤ) :
    ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ).comp π = π.cocharacter ψ := by
  ext h : 1
  simp only [cocharacter, BialgHom.comp_apply, BialgHom.id_apply]

/-- Precomposing the cocharacter with a bialgebra map amounts to precomposing `π`. -/
theorem cocharacter_comp {H' : Type*} [Semiring H'] [Bialgebra R H'] (f : H' →ₐc[R] H)
    (ψ : X →* Multiplicative ℤ) :
    (π.cocharacter ψ).comp f = (π.comp f).cocharacter ψ := by
  rw [← cocharacter_id_comp, ← cocharacter_id_comp (π.comp f), BialgHom.comp_assoc]

/-- A commuting square of bialgebra maps over the monoid map `f : Y → X` carries the map
with exponents `ψ` to the one with exponents `ψ ∘ f`. For commutative groups of exponents,
this is compatibility of cocharacters with a morphism restricting to `D(X) → D(Y)`. -/
theorem cocharacter_comp_of_comp_eq {H' Y : Type*} [Semiring H'] [Bialgebra R H'] [Monoid Y]
    {σ : H' →ₐc[R] H} {π' : H' →ₐc[R] MonoidAlgebra R Y} {f : Y →* X}
    (h : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π') (ψ : X →* Multiplicative ℤ) :
    (π.cocharacter ψ).comp σ = π'.cocharacter (ψ.comp f) := by
  simp only [cocharacter, BialgHom.comp_assoc, h, MonoidAlgebra.mapDomainBialgHom_comp]

/-- The cocharacter factors through `π`, so it kills the kernel of `π`. -/
theorem ker_le_ker_cocharacter (ψ : X →* Multiplicative ℤ) :
    RingHom.ker π.toAlgHom.toRingHom ≤ RingHom.ker (π.cocharacter ψ).toAlgHom.toRingHom := by
  intro h hh
  rw [RingHom.mem_ker] at hh ⊢
  simp_all [cocharacter]

/-- Raising the exponent map to the `n`-th power acts on Laurent monomials by multiplying
their exponents by `n`. -/
theorem cocharacter_pow (ψ : X →* Multiplicative ℤ) (n : ℤ) :
    π.cocharacter (ψ ^ n) = (π.cocharacter ψ).powCocharacter n := by
  suffices h : (BialgHom.id R (MonoidAlgebra R X)).cocharacter (ψ ^ n) =
      ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ).powCocharacter n by
    ext x : 1
    rw [← cocharacter_id_comp π (ψ ^ n), ← cocharacter_id_comp π ψ, h,
      BialgHom.comp_apply, powCocharacter_apply, powCocharacter_apply, BialgHom.comp_apply]
  apply BialgHom.coe_linearMap_injective
  apply (MonoidAlgebra.basis X R).ext
  intro χ
  simp only [MonoidAlgebra.basis_apply, BialgHom.coe_toLinearMap, powCocharacter_apply,
    cocharacter_id_single, AddMonoidAlgebra.mapDomain_single, pow_apply, toAdd_zpow, smul_eq_mul]
  rw [mul_comm]

/-- The trivial exponent map induces the trivial cocharacter. -/
@[simp]
theorem cocharacter_one : π.cocharacter 1 = trivialCocharacter R H := by
  simpa only [zpow_zero, powCocharacter_zero] using
    π.cocharacter_pow (1 : X →* Multiplicative ℤ) 0

/-- Inverting the exponent map gives the opposite cocharacter. -/
@[simp]
theorem cocharacter_inv (ψ : X →* Multiplicative ℤ) :
    π.cocharacter ψ⁻¹ = (π.cocharacter ψ).oppositeCocharacter := by
  rw [← zpow_neg_one, cocharacter_pow, powCocharacter_neg_one]

/-- When `π` is surjective over a nontrivial semiring, the cocharacter determines `ψ`. -/
theorem cocharacter_injective [Nontrivial R] {π : H →ₐc[R] MonoidAlgebra R X}
    (hπ : Function.Surjective π) : Function.Injective π.cocharacter := by
  intro ψ ψ' h
  apply TauCeti.MonoidAlgebra.mapDomainBialgHom_injective R
  apply BialgHom.coe_fn_injective
  apply hπ.injective_comp_right
  dsimp only
  rw [← BialgHom.coe_comp, ← BialgHom.coe_comp,
    ← toMultiplicativeBialgEquiv_comp_cocharacter,
    ← toMultiplicativeBialgEquiv_comp_cocharacter, h]

end

section

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [Semiring H] [Bialgebra R H]
  [Monoid X]

/-- Over a ring with connected spectrum a map to the Laurent polynomials is induced by
an exponent map through a surjective `π` if and only if it kills the kernel of `π`.
When `X` is a commutative group and `π` cuts out `D(X) ⊆ G`, this characterizes
the cocharacters of `G` factoring through the closed diagonalizable subgroup. -/
theorem exists_cocharacter_eq_iff [PreconnectedSpace (PrimeSpectrum R)]
    {π : H →ₐc[R] MonoidAlgebra R X} (hπ : Function.Surjective π)
    {l : H →ₐc[R] LaurentPolynomial R} :
    (∃ ψ, π.cocharacter ψ = l) ↔ ∀ x, π x = 0 → l x = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x hx
    exact π.ker_le_ker_cocharacter ψ hx
  obtain _ | _ := subsingleton_or_nontrivial R
  · have := Module.subsingleton R (LaurentPolynomial R)
    exact ⟨1, BialgHom.ext fun x ↦ Subsingleton.elim _ _⟩
  have : ConnectedSpace (PrimeSpectrum R) := ⟨inferInstance⟩
  -- In the group algebra of `Multiplicative ℤ`, the cocharacter `l` descends to a homomorphism of
  -- the character groups.
  let : Ring H := Algebra.semiringToRing R
  let E := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  obtain ⟨ψ, hψ, -⟩ := existsUnique_monoidHom_mapDomainBialgHom_comp_eq_of_surjective
    (E.toBialgHom.comp l) π hπ fun a b hab ↦ congrArg E <| by
      rw [← sub_eq_zero, ← map_sub]
      exact h _ (by rw [map_sub, hab, sub_self])
  rw [← toMultiplicativeBialgEquiv_comp_cocharacter] at hψ
  exact ⟨ψ, BialgHom.ext fun x ↦ E.injective (DFunLike.congr_fun hψ x)⟩

end

section

variable {R : Type u} {H : Type v} {X : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommMonoid X] (π : H →ₐc[R] MonoidAlgebra R X)

/-- The cocharacter of `ψ` through `π` commutes with extension of scalars from `R` to `S`. -/
theorem cocharacter_monoidAlgebraBaseChange (S : Type*) [CommSemiring S] [Algebra R S]
    (ψ : X →* Multiplicative ℤ) :
    (π.monoidAlgebraBaseChange S).cocharacter ψ = (π.cocharacter ψ).baseChangeCocharacter S := by
  -- Extension of scalars and the cocharacter of `ψ` commute on group algebras, where it suffices to
  -- compare them on characters.
  have key : (((BialgHom.id S (MonoidAlgebra S X)).cocharacter ψ).toAlgHom.restrictScalars R).comp
        (MonoidAlgebra.mapAlgHom X (Algebra.ofId R S)) =
      (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S)).comp
        ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ).toAlgHom := by
    ext χ : 2
    simp
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  rw [← cocharacter_id_comp, ← cocharacter_id_comp π]
  simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, BialgHom.coe_toAlgHom,
    BialgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
    BialgHom.monoidAlgebraBaseChange_tmul, BialgHom.baseChangeCocharacter_tmul, one_smul] using
      DFunLike.congr_fun key (π h)

end

section

variable {R : Type u} {H : Type v} {X : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommGroup X] (π : H →ₐc[R] MonoidAlgebra R X)

/-- **The cocharacters of a diagonalizable group separate the functions on it.** Suppose that `1` is
the only character of `D(X)` on which all cocharacters are trivial, as for a torus. Then two
functions on `D(X)` are equal if they have the same pullback to `𝔾ₘ` along every cocharacter. -/
theorem eq_of_forall_cocharacter_id_apply_eq
    (hX : ∀ x : X, (∀ ψ : X →* Multiplicative ℤ, DiagonalizableGroup.pairing x ψ = 0) → x = 1)
    {a b : MonoidAlgebra R X}
    (h : ∀ ψ : X →* Multiplicative ℤ, (BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ a =
      (BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ b) : a = b := by
  classical
  -- Some cocharacter `ψ` takes distinct values at the finitely many characters in `a` and `b`.
  let s := a.coeff.support ∪ b.coeff.support
  obtain ⟨ψ, hψ⟩ := DiagonalizableGroup.exists_forall_pairing_ne_zero
    (s.offDiag.image fun p ↦ p.1 / p.2).finite_toSet fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      by_contra! h
      exact (Finset.mem_offDiag.mp hp).2.2 (div_eq_one.mp (hX _ h))
  have hs : Set.InjOn ψ (s : Set X) := fun x hx y hy hxy ↦ by
    by_contra hne
    refine hψ (x / y) (Finset.mem_coe.mpr <| Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩) ?_
    rw [DiagonalizableGroup.pairing_div_left, DiagonalizableGroup.pairing_def,
      DiagonalizableGroup.pairing_def, hxy, sub_self]
  have hc (x : MonoidAlgebra R X) : (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom
      ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ x) = MonoidAlgebra.mapDomain ψ x := by
    rw [← BialgHom.comp_apply, toMultiplicativeBialgEquiv_comp_cocharacter, BialgHom.comp_id,
      MonoidAlgebra.coe_mapDomainBialgHom]
  have hψ' : MonoidAlgebra.mapDomain ψ a = MonoidAlgebra.mapDomain ψ b := by
    rw [← hc, h, hc]
  exact MonoidAlgebra.coeff_injective <| Finsupp.mapDomain_injOn _ hs
    (Finset.coe_subset.mpr Finset.subset_union_left)
    (Finset.coe_subset.mpr Finset.subset_union_right) <| by
      rw [← MonoidAlgebra.coeff_mapDomain, hψ', MonoidAlgebra.coeff_mapDomain]

/-! ### Points -/

section Points

variable {A : Type x} [CommSemiring A] [Algebra R A]

/-- The cocharacter of `ψ` sends a unit `u` to the image in `G` of the point
`DiagonalizableGroup.cocharPoints ψ` of `D(X)` at `u`, whose character is `χ ↦ u ^ ⟨χ, ψ⟩`. -/
theorem pointsHom_cocharacter (ψ : X →* Multiplicative ℤ) (u : Aˣ) :
    Cocharacter.pointsHom A (π.cocharacter ψ) u =
      BialgHom.mapDomain π
        (DiagonalizableGroup.cocharPoints ψ
          ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Aˣ u))) := by
  -- The Laurent point `T ↦ u` of `𝔾ₘ` is the group-algebra point with character `zpowersHom u`.
  have hG : BialgHom.mapDomain (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm.toBialgHom
      (toConv (laurentEval (R := R) u)) =
        (DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Aˣ u) := by
    rw [MulEquiv.eq_symm_apply, ← Cocharacter.pointsHom_apply,
      DiagonalizableGroup.pointsMulEquiv_pointsHom_toMultiplicativeBialgEquiv_symm]
  -- The cocharacter `ψ` of `D(X)` acts on points by precomposition with `R[ψ]`.
  have hP : DiagonalizableGroup.cocharPoints ψ
      ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Aˣ u)) =
        BialgHom.mapDomain (MonoidAlgebra.mapDomainBialgHom R ψ)
          ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Aˣ u)) := by
    apply (DiagonalizableGroup.pointsMulEquiv (R := R) (A := A)).injective
    refine MonoidHom.ext fun χ ↦ ?_
    rw [DiagonalizableGroup.pointsMulEquiv_cocharPoints, ← DiagonalizableGroup.pointsMap,
      DiagonalizableGroup.pointsMulEquiv_pointsMap]
    simp
  rw [Cocharacter.pointsHom_apply, cocharacter, BialgHom.mapDomain_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, MonoidHom.comp_apply, hG, hP]

end Points

end

variable {R : Type u} {H : Type v} {X : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Monoid X] (π : H →ₐc[R] MonoidAlgebra R X)

section Points

variable {A : Type x} [CommSemiring A] [Algebra R A]

/-- Multiplication of exponent maps gives the convolution product of the induced points. -/
theorem pointsHom_cocharacter_mul (ψ ψ' : X →* Multiplicative ℤ) (u : Aˣ) :
    Cocharacter.pointsHom A (π.cocharacter (ψ * ψ')) u =
      Cocharacter.pointsHom A (π.cocharacter ψ) u *
        Cocharacter.pointsHom A (π.cocharacter ψ') u := by
  simp only [← cocharacter_id_comp π, Cocharacter.pointsHom_comp, ← map_mul]
  congr 1
  apply WithConv.ofConv_injective
  apply MonoidAlgebra.algHom_ext
  · intro χ
    rw [MonoidAlgebra.convMul_algHom_single_one]
    simp only [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply, ofConv_toConv,
      AlgHom.comp_apply, BialgHom.coe_toAlgHom, cocharacter_id_single,
      LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul, laurentEval_T,
      _root_.mul_apply, toAdd_mul, zpow_add, Units.val_mul]
  · ext

/-- The trivial exponent map sends every unit to the identity point. -/
theorem pointsHom_cocharacter_one (u : Aˣ) :
    Cocharacter.pointsHom A (π.cocharacter (1 : X →* Multiplicative ℤ)) u = 1 := by
  rw [cocharacter_one, Cocharacter.pointsHom_trivialCocharacter, _root_.one_apply]

end Points

/-- The weight-`n` space of a representation for the cocharacter of `ψ` is the sum of the
`X`-weight spaces of the elements `χ` with `⟨χ, ψ⟩ = n`. -/
theorem cocharacterWeightSpace_cocharacter (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R H V] (ψ : X →* Multiplicative ℤ) (n : ℤ) :
    (π.cocharacter ψ).cocharacterWeightSpace V n =
      ⨆ (χ) (_ : DiagonalizableGroup.pairing χ ψ = n),
        DiagonalizableGroup.weightSpace V π.toCoalgHom χ := by
  rw [cocharacterWeightSpace_def, toMultiplicativeBialgEquiv_comp_cocharacter,
    BialgHom.comp_toCoalgHom, DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp]
  refine iSup_congr fun χ ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  rw [Set.mem_preimage, Set.mem_singleton_iff, DiagonalizableGroup.pairing_def]
  exact ⟨fun h ↦ by rw [h, toAdd_ofAdd], fun h ↦ by rw [← h, ofAdd_toAdd]⟩

/-- A vector of weight `χ` for `X` has weight `⟨χ, ψ⟩` for the cocharacter of `ψ`. -/
theorem weightSpace_le_cocharacterWeightSpace_cocharacter (V : Type*) [AddCommMonoid V]
    [Module R V] [Comodule R H V] (ψ : X →* Multiplicative ℤ) (χ : X) :
    DiagonalizableGroup.weightSpace V π.toCoalgHom χ ≤
      (π.cocharacter ψ).cocharacterWeightSpace V (DiagonalizableGroup.pairing χ ψ) := by
  rw [cocharacterWeightSpace_cocharacter]
  exact le_iSup₂ (f := fun χ' (_ : DiagonalizableGroup.pairing χ' ψ =
    DiagonalizableGroup.pairing χ ψ) ↦ DiagonalizableGroup.weightSpace V π.toCoalgHom χ') χ rfl

/-- **An inclusion of weight filtrations compares the pairings with the occurring weights.** If the
weight filtration of `V` for the cocharacter of `ψ` is contained in that for the cocharacter of
`ψ'`, then `⟨χ, ψ⟩ ≤ ⟨χ, ψ'⟩` for every weight `χ` of `V`. -/
theorem pairing_le_pairing_of_forall_weightFiltration_le {V : Type*} [AddCommMonoid V]
    [Module R V] [Comodule R H V] {ψ ψ' : X →* Multiplicative ℤ}
    (h : ∀ a, (π.cocharacter ψ).weightFiltration V a ≤ (π.cocharacter ψ').weightFiltration V a)
    {χ : X} (hχ : DiagonalizableGroup.weightSpace V π.toCoalgHom χ ≠ ⊥) :
    DiagonalizableGroup.pairing χ ψ ≤ DiagonalizableGroup.pairing χ ψ' := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  exact (π.cocharacter ψ').le_of_mem_cocharacterWeightSpace_of_mem_weightFiltration_of_ne_zero
    (π.weightSpace_le_cocharacterWeightSpace_cocharacter V ψ' χ hv)
    (h _ ((π.cocharacter ψ).cocharacterWeightSpace_le_weightFiltration V le_rfl
      (π.weightSpace_le_cocharacterWeightSpace_cocharacter V ψ χ hv))) hv0

/-- The sum of the weight spaces of a representation for the cocharacter of `ψ`, over the weights
satisfying `p`, is the sum of the `X`-weight spaces of the characters `χ` for which `⟨χ, ψ⟩`
satisfies `p`. -/
theorem iSup_cocharacterWeightSpace_cocharacter (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R H V] (ψ : X →* Multiplicative ℤ) (p : ℤ → Prop) :
    ⨆ (n) (_ : p n), (π.cocharacter ψ).cocharacterWeightSpace V n =
      ⨆ (χ) (_ : p (DiagonalizableGroup.pairing χ ψ)),
        DiagonalizableGroup.weightSpace V π.toCoalgHom χ := by
  simp only [cocharacterWeightSpace_cocharacter]
  exact le_antisymm
    (iSup₂_le fun n hn ↦ iSup₂_le fun χ hχ ↦ le_iSup₂_of_le χ (hχ ▸ hn) le_rfl)
    (iSup₂_le fun χ hχ ↦ le_iSup₂_of_le _ hχ (le_iSup₂_of_le χ rfl le_rfl))

/-- The step at `a` of the weight filtration of a representation for the cocharacter of `ψ` is the
sum of the `X`-weight spaces of the characters `χ` with `a ≤ ⟨χ, ψ⟩`. -/
theorem weightFiltration_cocharacter (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R H V] (ψ : X →* Multiplicative ℤ) (a : ℤ) :
    (π.cocharacter ψ).weightFiltration V a =
      ⨆ (χ) (_ : a ≤ DiagonalizableGroup.pairing χ ψ),
        DiagonalizableGroup.weightSpace V π.toCoalgHom χ := by
  rw [weightFiltration_def, iSup_cocharacterWeightSpace_cocharacter π V ψ (a ≤ ·)]

end BialgHom
