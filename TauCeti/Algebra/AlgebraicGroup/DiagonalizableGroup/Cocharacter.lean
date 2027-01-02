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
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Descent
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product

/-!
# Cocharacters through a diagonalizable subgroup

Let `π : H →ₐc[R] R[X]` present a group morphism `D(X) → G = Spec H` from the diagonalizable
group of a commutative group `X`, for instance a chosen split maximal torus. A cocharacter
`ψ : X →* Multiplicative ℤ` of `D(X)` gives the cocharacter `λ = π.cocharacter ψ` of `G`, the
composite `𝔾ₘ → D(X) → G`. On points it sends a unit `u` to the image in `G` of the point of
`D(X)` whose character is `χ ↦ u ^ ⟨χ, ψ⟩`.

## Main declarations

* `TauCeti.DiagonalizableGroup.pointsMulEquiv_pointsHom_toMultiplicativeBialgEquiv_symm`: the point
  of `D(Multiplicative ℤ)` attached to a unit `u` has the character `n ↦ u ^ n`. By
  `TauCeti.DiagonalizableGroup.pointsMulEquiv_symm_pointsMulEquiv_pointsHom`, the points attached to
  `u` over two base rings correspond to each other.
* `BialgHom.cocharacter`: the cocharacter `𝔾ₘ → D(X) → G` of a cocharacter of `D(X)`, with
  point formula `BialgHom.pointsHom_cocharacter`.
* `BialgHom.cocharacter_eq_iff`: the cocharacters of `G` that come from `ψ`, in terms of group
  algebras.
* `BialgHom.cocharacter_id_single`: evaluation of a cocharacter on a group-algebra monomial.
* `BialgHom.cocharacter_id_comp`: composition with a diagonalizable-group cocharacter.
* `BialgHom.cocharacter_injective`: distinct cocharacters of a closed subgroup `D(X)` give distinct
  cocharacters of `G`.
* `BialgHom.eq_of_pointsHom_cocharacter_eq`: they are determined by their value at one unit of
  infinite order.
* `BialgHom.exists_cocharacter_eq_iff`: the cocharacters of `G` which factor through a closed
  subgroup `D(X)` are those of the form `π.cocharacter ψ`, over a base with connected spectrum.
* `BialgHom.eq_of_forall_cocharacter_id_apply_eq`: the cocharacters of `D(X)` together separate the
  functions on it, if they separate the elements of `X`.
* `BialgHom.cocharacter_comp`: composition of a cocharacter through `D(X)` with a homomorphism of
  groups.
* `BialgHom.cocharacter_comp_of_comp_eq`: the same for a homomorphism of groups that restricts to a
  homomorphism `D(X) → D(Y)`.
* `BialgHom.exists_cocharacter_eq_of_commute`: two commuting cocharacters of `G` are cocharacters of
  one group `D(X)` over `G`.
* `BialgHom.cocharacter_monoidAlgebraBaseChange`: the cocharacter of a fixed `ψ` commutes with base
  change.
* `BialgHom.ker_le_ker_cocharacter`: the cocharacter kills the functions vanishing on `D(X)`.
* `BialgHom.pointsHom_cocharacter_mul`, `BialgHom.cocharacter_pow` and `BialgHom.cocharacter_inv`:
  products, powers and inverses of cocharacters of `D(X)`.
* `BialgHom.genericPoint_cocharacter_mul`: the generic point of a product of two cocharacters of
  `D(X)`.
* `BialgHom.cocharacterWeightSpace_cocharacter`: the weight spaces of a representation for the
  cocharacter of `ψ` are the sums of its `D(X)`-weight spaces over the characters with a given
  pairing with `ψ`. In particular a vector of weight `χ` for `D(X)` has weight `⟨χ, ψ⟩` for the
  cocharacter (`BialgHom.weightSpace_le_cocharacterWeightSpace_cocharacter`).
* `BialgHom.exists_forall_exists_cocharacterWeightSpace_le`: if any two weights of a finitely
  generated representation are separated by some cocharacter of `D(X)`, then for some `ψ` each
  weight space for the cocharacter of `ψ` lies in one `D(X)`-weight space.
* `BialgHom.iSup_cocharacterWeightSpace_cocharacter`: the sum of the weight spaces for the
  cocharacter of `ψ` over a set of weights, in terms of the `D(X)`-weight spaces.
* `BialgHom.weightFiltration_cocharacter`: the steps of the weight filtration for the cocharacter of
  `ψ` are the sums of the `D(X)`-weight spaces over the characters whose pairing with `ψ` is bounded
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

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommGroup X] (π : H →ₐc[R] MonoidAlgebra R X)

/-- The cocharacter `𝔾ₘ → D(X) → G` given by a cocharacter `ψ` of the diagonalizable group
`D(X)`, where `π` presents the group morphism `D(X) → G`. -/
noncomputable def cocharacter (ψ : X →* Multiplicative ℤ) : H →ₐc[R] LaurentPolynomial R :=
  (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm.toBialgHom.comp
    ((MonoidAlgebra.mapDomainBialgHom R ψ).comp π)

/-- In the group-algebra presentation of `𝔾ₘ`, the cocharacter of `ψ` is `π` followed by the map
of group algebras induced by `ψ`. -/
@[simp]
theorem toMultiplicativeBialgEquiv_comp_cocharacter (ψ : X →* Multiplicative ℤ) :
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp (π.cocharacter ψ) =
      (MonoidAlgebra.mapDomainBialgHom R ψ).comp π := by
  ext h
  simp [cocharacter]

variable {π} in
/-- A cocharacter `l` of `G` is the cocharacter of `ψ` through `D(X)` exactly when `π` followed by
the map of group algebras induced by `ψ` is `l`, in the group-algebra presentation of `𝔾ₘ`. -/
theorem cocharacter_eq_iff {ψ : X →* Multiplicative ℤ} {l : H →ₐc[R] LaurentPolynomial R} :
    π.cocharacter ψ = l ↔ (MonoidAlgebra.mapDomainBialgHom R ψ).comp π =
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l := by
  rw [← π.toMultiplicativeBialgEquiv_comp_cocharacter]
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ BialgHom.ext fun x ↦ ?_⟩
  exact (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).injective (DFunLike.congr_fun h x)

/-- A diagonalizable-group cocharacter sends a group-algebra monomial to the Laurent monomial
with the same coefficient and the exponent specified by the cocharacter. -/
@[simp]
theorem cocharacter_id_single (ψ : X →* Multiplicative ℤ) (χ : X) (r : R) :
    (BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ (MonoidAlgebra.single χ r) =
      AddMonoidAlgebra.single (ψ χ).toAdd r := by
  simp only [cocharacter, BialgHom.comp_apply, BialgHom.id_apply,
    MonoidAlgebra.mapDomainBialgHom_single, BialgEquiv.toBialgHom_eq_ofClass,
    BialgHom.coe_ofClass, AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single]

/-- Composing a diagonalizable-group cocharacter with `π` gives the cocharacter through `π`. -/
@[simp]
theorem cocharacter_id_comp (ψ : X →* Multiplicative ℤ) :
    ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ).comp π = π.cocharacter ψ := by
  ext h : 1
  simp only [cocharacter, BialgHom.comp_apply, BialgHom.id_apply]

/-- Composition with a homomorphism `G → G'`, presented by `f`: the cocharacter `𝔾ₘ → D(X) → G`
followed by `G → G'` is the cocharacter of `G'` through `D(X) → G → G'`. -/
theorem cocharacter_comp {H' : Type*} [CommRing H'] [Bialgebra R H'] (f : H' →ₐc[R] H)
    (ψ : X →* Multiplicative ℤ) :
    (π.cocharacter ψ).comp f = (π.comp f).cocharacter ψ := by
  rw [← cocharacter_id_comp, ← cocharacter_id_comp (π.comp f), BialgHom.comp_assoc]

/-- If `G → G'` restricts to the homomorphism `D(X) → D(Y)` with character map `f : Y → X`, then it
carries the cocharacter of `D(X)` for `ψ` to the cocharacter of `D(Y)` for `ψ ∘ f`. -/
theorem cocharacter_comp_of_comp_eq {H' Y : Type*} [CommRing H'] [Bialgebra R H'] [CommGroup Y]
    {σ : H' →ₐc[R] H} {π' : H' →ₐc[R] MonoidAlgebra R Y} {f : Y →* X}
    (h : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π') (ψ : X →* Multiplicative ℤ) :
    (π.cocharacter ψ).comp σ = π'.cocharacter (ψ.comp f) := by
  simp only [cocharacter, BialgHom.comp_assoc, h, MonoidAlgebra.mapDomainBialgHom_comp]

/-- **The cocharacter of a homomorphism `ψ` of characters commutes with base change** along any ring
map `R → S`: the cocharacter of `ψ` through the base change `D(X) → G_S` of `D(X) → G` is the base
change of the cocharacter of `ψ` through `D(X) → G`. -/
theorem cocharacter_monoidAlgebraBaseChange (S : Type*) [CommRing S] [Algebra R S]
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

/-- The cocharacter of `ψ` factors through `D(X)`, so it kills every function vanishing on
`D(X)`. -/
theorem ker_le_ker_cocharacter (ψ : X →* Multiplicative ℤ) :
    RingHom.ker π.toAlgHom.toRingHom ≤ RingHom.ker (π.cocharacter ψ).toAlgHom.toRingHom := by
  intro h hh
  rw [RingHom.mem_ker] at hh ⊢
  simp_all [cocharacter]

/-! ### Points -/

section Points

variable {A : Type x} [CommRing A] [Algebra R A]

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

/-- The product of two cocharacters of `D(X)` acts on points as the product of their actions. -/
theorem pointsHom_cocharacter_mul (ψ ψ' : X →* Multiplicative ℤ) (u : Aˣ) :
    Cocharacter.pointsHom A (π.cocharacter (ψ * ψ')) u =
      Cocharacter.pointsHom A (π.cocharacter ψ) u *
        Cocharacter.pointsHom A (π.cocharacter ψ') u := by
  rw [pointsHom_cocharacter, pointsHom_cocharacter, pointsHom_cocharacter, ← map_mul]
  congr 1
  apply (DiagonalizableGroup.pointsMulEquiv (R := R) (A := A)).injective
  refine MonoidHom.ext fun χ ↦ ?_
  simp only [map_mul, _root_.mul_apply, DiagonalizableGroup.pointsMulEquiv_cocharPoints,
    toAdd_mul, zpow_add]

variable (A) in
/-- The generic point of a product of two cocharacters of `D(X)` is the product of their generic
points. -/
theorem genericPoint_cocharacter_mul (ψ ψ' : X →* Multiplicative ℤ) :
    Cocharacter.genericPoint A (π.cocharacter (ψ * ψ')) =
      Cocharacter.genericPoint A (π.cocharacter ψ) *
        Cocharacter.genericPoint A (π.cocharacter ψ') := by
  simp only [Cocharacter.genericPoint_eq_pointsHom, pointsHom_cocharacter_mul]

/-- The trivial cocharacter of `D(X)` sends every unit to the identity point. -/
@[simp]
theorem pointsHom_cocharacter_one (u : Aˣ) :
    Cocharacter.pointsHom A (π.cocharacter (1 : X →* Multiplicative ℤ)) u = 1 := by
  rw [pointsHom_cocharacter, ← map_one (BialgHom.mapDomain π)]
  congr 1
  apply (DiagonalizableGroup.pointsMulEquiv (R := R) (A := A)).injective
  refine MonoidHom.ext fun χ ↦ ?_
  rw [DiagonalizableGroup.pointsMulEquiv_cocharPoints, map_one DiagonalizableGroup.pointsMulEquiv]
  simp

end Points

/-- The `n`-th power of a cocharacter of `D(X)` gives the `n`-th power `t ↦ λ(tⁿ)` of its
cocharacter. -/
theorem cocharacter_pow (ψ : X →* Multiplicative ℤ) (n : ℤ) :
    π.cocharacter (ψ ^ n) = (π.cocharacter ψ).powCocharacter n := by
  ext h : 1
  rw [BialgHom.powCocharacter_apply]
  simp only [cocharacter, BialgHom.comp_apply]
  induction π h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, AddMonoidAlgebra.mapDomain_add]
  | single χ a =>
    simp only [MonoidAlgebra.mapDomainBialgHom_single, BialgEquiv.toBialgHom_eq_ofClass,
      BialgHom.coe_ofClass, AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single,
      pow_apply, AddMonoidAlgebra.mapDomain_single,
      toAdd_zpow, smul_eq_mul]
    rw [mul_comm]

/-- The inverse of a cocharacter of `D(X)` gives the opposite cocharacter `t ↦ λ(t⁻¹)`. -/
@[simp]
theorem cocharacter_inv (ψ : X →* Multiplicative ℤ) :
    π.cocharacter ψ⁻¹ = (π.cocharacter ψ).oppositeCocharacter := by
  rw [← zpow_neg_one, cocharacter_pow, powCocharacter_neg_one]

/-- The weight-`n` space of a representation for the cocharacter of `ψ` is the sum of the
`D(X)`-weight spaces of the characters `χ` with `⟨χ, ψ⟩ = n`. -/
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

/-- Distinct cocharacters of a closed diagonalizable subgroup `D(X)` of `G` give distinct
cocharacters of `G`. -/
theorem cocharacter_injective [Nontrivial R] {π : H →ₐc[R] MonoidAlgebra R X}
    (hπ : Function.Surjective π) : Function.Injective π.cocharacter := by
  intro ψ ψ' h
  ext χ
  obtain ⟨x, hx⟩ := hπ (MonoidAlgebra.single χ 1)
  have hsingle (ψ : X →* Multiplicative ℤ) :
      π.cocharacter ψ x = AddMonoidAlgebra.single (ψ χ).toAdd 1 := by
    rw [← cocharacter_id_comp, comp_apply, hx, cocharacter_id_single]
  exact Multiplicative.toAdd.injective (AddMonoidAlgebra.single_left_injective one_ne_zero
    ((hsingle ψ).symm.trans ((DFunLike.congr_fun h x).trans (hsingle ψ'))))

/-- **A cocharacter of a closed diagonalizable subgroup `D(X)` is determined by its value at one
unit of infinite order**, in an arbitrary `R`-algebra `A`. For cocharacters of `G` that need not
factor through a common `D(X)` this is `BialgHom.eq_of_pointsHom_eq`, where `A` is a domain that
contains `R`. -/
theorem eq_of_pointsHom_cocharacter_eq {A : Type*} [CommRing A] [Algebra R A]
    {π : H →ₐc[R] MonoidAlgebra R X} (hπ : Function.Surjective π) {ψ ψ' : X →* Multiplicative ℤ}
    {u : Aˣ} (hu : ¬IsOfFinOrder u) (h : Cocharacter.pointsHom A (π.cocharacter ψ) u =
      Cocharacter.pointsHom A (π.cocharacter ψ') u) : ψ = ψ' := by
  rw [pointsHom_cocharacter, pointsHom_cocharacter] at h
  refine MonoidHom.ext fun χ ↦ ?_
  -- Compare the values of the two points of `D(X)` at the character `χ`.
  have h1 := DFunLike.congr_fun (congrArg (DiagonalizableGroup.pointsMulEquiv (R := R))
    (mapDomain_injective_of_surjective π hπ h)) χ
  rw [DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom,
    DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom] at h1
  simpa only [DiagonalizableGroup.pairing_def, Multiplicative.toAdd.injective.eq_iff] using
    injective_zpow_iff_not_isOfFinOrder.mpr hu h1

/-- **The cocharacters of `G` which factor through a closed diagonalizable subgroup** `D(X)`: over a
base with connected spectrum, a cocharacter `l` of `G` comes from a cocharacter of `D(X)` exactly
when it kills the functions vanishing on `D(X)`. -/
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
  let E := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  obtain ⟨ψ, hψ, -⟩ := existsUnique_monoidHom_mapDomainBialgHom_comp_eq_of_surjective
    (E.toBialgHom.comp l) π hπ fun a b hab ↦ congrArg E <| by
      rw [← sub_eq_zero, ← map_sub]
      exact h _ (by rw [map_sub, hab, sub_self])
  rw [← toMultiplicativeBialgEquiv_comp_cocharacter] at hψ
  exact ⟨ψ, BialgHom.ext fun x ↦ E.injective (DFunLike.congr_fun hψ x)⟩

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
  obtain ⟨ψ, hs⟩ := DiagonalizableGroup.exists_injOn_of_finite
    (a.coeff.support ∪ b.coeff.support).finite_toSet fun _ _ _ _ ↦
      DiagonalizableGroup.exists_pairing_ne_of_ne hX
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

/-- A vector of weight `χ` for `D(X)` has weight `⟨χ, ψ⟩` for the cocharacter of `ψ`. -/
theorem weightSpace_le_cocharacterWeightSpace_cocharacter (V : Type*) [AddCommMonoid V]
    [Module R V] [Comodule R H V] (ψ : X →* Multiplicative ℤ) (χ : X) :
    DiagonalizableGroup.weightSpace V π.toCoalgHom χ ≤
      (π.cocharacter ψ).cocharacterWeightSpace V (DiagonalizableGroup.pairing χ ψ) := by
  rw [cocharacterWeightSpace_cocharacter]
  exact le_iSup₂ (f := fun χ' (_ : DiagonalizableGroup.pairing χ' ψ =
    DiagonalizableGroup.pairing χ ψ) ↦ DiagonalizableGroup.weightSpace V π.toCoalgHom χ') χ rfl

/-- **A regular cocharacter of `D(X)` sees each weight space.** Let `V` be a finitely generated
representation of `G`, and suppose that for any two distinct weights of `D(X)` in `V` some
cocharacter of `D(X)` takes distinct values at them, as for a torus. Then there is a cocharacter `ψ`
of `D(X)` such that each weight space of `V` for `ψ` consists of vectors of one weight for
`D(X)`. -/
theorem exists_forall_exists_cocharacterWeightSpace_le
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V] [Module.Finite R V]
    (h : ∀ x y, DiagonalizableGroup.weightSpace V π.toCoalgHom x ≠ ⊥ →
      DiagonalizableGroup.weightSpace V π.toCoalgHom y ≠ ⊥ → x ≠ y →
        ∃ ψ : X →* Multiplicative ℤ,
          DiagonalizableGroup.pairing x ψ ≠ DiagonalizableGroup.pairing y ψ) :
    ∃ ψ : X →* Multiplicative ℤ, ∀ n, ∃ χ, (π.cocharacter ψ).cocharacterWeightSpace V n ≤
      DiagonalizableGroup.weightSpace V π.toCoalgHom χ := by
  obtain ⟨ψ, hψ⟩ := DiagonalizableGroup.exists_injOn_of_finite
    (DiagonalizableGroup.finite_setOf_weightSpace_ne_bot V π.toCoalgHom)
    fun x hx y hy ↦ h x y hx hy
  refine ⟨ψ, fun n ↦ ?_⟩
  by_cases h : ∃ χ, DiagonalizableGroup.pairing χ ψ = n ∧
      DiagonalizableGroup.weightSpace V π.toCoalgHom χ ≠ ⊥
  · obtain ⟨χ, rfl, hχ⟩ := h
    refine ⟨χ, ?_⟩
    rw [cocharacterWeightSpace_cocharacter]
    refine iSup₂_le fun χ' hχ' ↦ ?_
    by_cases h' : DiagonalizableGroup.weightSpace V π.toCoalgHom χ' = ⊥
    · exact h' ▸ bot_le
    · rw [DiagonalizableGroup.pairing_def, DiagonalizableGroup.pairing_def] at hχ'
      rw [hψ h' hχ (Multiplicative.toAdd.injective hχ')]
  · push Not at h
    refine ⟨1, ?_⟩
    rw [cocharacterWeightSpace_cocharacter]
    exact iSup₂_le fun χ hχ ↦ (h χ hχ).le.trans bot_le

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
satisfying `p`, is the sum of the `D(X)`-weight spaces of the characters `χ` for which `⟨χ, ψ⟩`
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
sum of the `D(X)`-weight spaces of the characters `χ` with `a ≤ ⟨χ, ψ⟩`. -/
theorem weightFiltration_cocharacter (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R H V] (ψ : X →* Multiplicative ℤ) (a : ℤ) :
    (π.cocharacter ψ).weightFiltration V a =
      ⨆ (χ) (_ : a ≤ DiagonalizableGroup.pairing χ ψ),
        DiagonalizableGroup.weightSpace V π.toCoalgHom χ := by
  rw [weightFiltration_def, iSup_cocharacterWeightSpace_cocharacter π V ψ (a ≤ ·)]

open TauCeti.Bialgebra.TensorProduct TauCeti.AffineGroup.Product in
/-- **Two commuting cocharacters factor through one diagonalizable group.** If the cocharacters `l`
and `m` of `G` commute, then there is a homomorphism `D(X) → G` such that both come from
cocharacters of `D(X)`. One can take the torus `𝔾ₘ × 𝔾ₘ` for `D(X)`. -/
theorem exists_cocharacter_eq_of_commute (l m : H →ₐc[R] LaurentPolynomial R)
    (h : Commute
      (mapDomain l (toConv (includeLeft (R := R) (H₁ := LaurentPolynomial R)
        (H₂ := LaurentPolynomial R)).toAlgHom))
      (mapDomain m (toConv (includeRight (R := R) (H₁ := LaurentPolynomial R)
        (H₂ := LaurentPolynomial R)).toAlgHom))) :
    ∃ (X : Type x) (_ : CommGroup X) (π : H →ₐc[R] MonoidAlgebra R X)
      (ψ ψ' : X →* Multiplicative ℤ), π.cocharacter ψ = l ∧ π.cocharacter ψ' = m := by
  let Z := Multiplicative ℤ
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  obtain ⟨φ, ⟨hφl, hφm⟩, -⟩ := existsUnique_projectLeft_comp_eq_and_projectRight_comp_eq
    (f := e.toBialgHom.comp l) (g := e.toBialgHom.comp m) (by
      simpa only [mapDomain_comp, MonoidHom.comp_apply] using commute_mapDomain_of_commute h _ _)
  let π := (MonoidAlgebra.prodTensorBialgEquiv (G := Z) (H := Z) R).symm.toBialgHom.comp φ
  -- The character group `ℤ × ℤ` is lifted to the universe of `X`.
  let i : Z × Z ≃* ULift.{x} (Z × Z) := MulEquiv.ulift.symm
  have key (f : Z × Z →* Z) (n : H →ₐc[R] LaurentPolynomial R)
      (hn : (MonoidAlgebra.mapDomainBialgHom R f).comp π = e.toBialgHom.comp n) :
      ((MonoidAlgebra.mapDomainBialgHom R i.toMonoidHom).comp π).cocharacter
        (f.comp i.symm.toMonoidHom) = n := by
    have hi : ((MonoidAlgebra.mapDomainBialgHom R i.toMonoidHom).comp π).cocharacter
        (f.comp i.symm.toMonoidHom) = π.cocharacter f := by
      simpa [MonoidHom.comp_assoc] using
        cocharacter_comp_of_comp_eq (σ := BialgHom.id R H) (BialgHom.comp_id _)
          (π := (MonoidAlgebra.mapDomainBialgHom R i.toMonoidHom).comp π)
          (f.comp i.symm.toMonoidHom)
    exact hi.trans (cocharacter_eq_iff.mpr hn)
  refine ⟨_, _, _, _, _, key (MonoidHom.fst Z Z) l ?_, key (MonoidHom.snd Z Z) m ?_⟩
  · rw [← BialgHom.comp_assoc, MonoidAlgebra.mapDomainBialgHom_fst_comp_prodTensorBialgEquiv_symm,
      hφl]
  · rw [← BialgHom.comp_assoc, MonoidAlgebra.mapDomainBialgHom_snd_comp_prodTensorBialgEquiv_symm,
      hφm]

end BialgHom
