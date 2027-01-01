/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv

/-!
# Differentiated actions of cocharacters

For a cocharacter `l : H →ₐc[R] R[T;T⁻¹]` of a bialgebra `H` over a characteristic-zero domain `R`,
the unit tangent vector `(MultiplicativeGroup.tangentLinearEquiv).symm 1` of `𝔾ₘ` separates integer
characters `m ↦ (m : R)`. Consequently, on every torsion-free `H`-comodule `V`, the `m`-weight
space `l.cocharacterWeightSpace V m` equals the `(m : R)`-eigenspace of the unit tangent
differential of `l`.

This requires neither an antipode on `H` nor finiteness on `V`.

The differential of a cocharacter `ψ` of a diagonalizable group `D(X)` takes the value `⟨x, ψ⟩` on a
character `x`, over every commutative ring.

The differential of every cocharacter is determined by the image of the unit tangent vector of `𝔾ₘ`.

## Main declarations

* `BialgHom.cocharacterWeightSpace_eq_eigenspace`: over a characteristic-zero domain, cocharacter
  weight spaces on torsion-free comodules coincide with eigenspaces of the unit tangent
  differential.
* `TauCeti.MultiplicativeGroup.derivationComp_eq_smul`: the differential of a cocharacter takes a
  tangent vector of `𝔾ₘ` to a multiple of the image of the unit tangent vector.
* `BialgHom.algEquivSelf_derivationComp_cocharacter`: the differential of a cocharacter of `D(X)` is
  its pairing with characters.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2 and I.7.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 22.
-/

public section

open TauCeti
open scoped LaurentPolynomial

/-- The differential of a cocharacter sends a tangent vector of `𝔾ₘ` to its parameter times the
image of the unit tangent vector. -/
theorem TauCeti.MultiplicativeGroup.derivationComp_eq_smul {R H B : Type*} [CommSemiring R]
    [CommSemiring H] [Bialgebra R H] [Ring B] [Algebra R B] (φ : H →ₐc[R] R[T;T⁻¹])
    (d : Derivation R R[T;T⁻¹] (Bialgebra.CounitAlgebra R R[T;T⁻¹] B)) :
    derivationComp (B := B) φ d =
      tangentLinearEquiv d • derivationComp (B := B) φ (tangentLinearEquiv.symm 1) := by
  have h : d = tangentLinearEquiv d • tangentLinearEquiv.symm (1 : B) := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  rw [algEquivSelf_derivation_smul_apply, algEquivSelf_derivationComp_apply,
    algEquivSelf_derivationComp_apply, ← algEquivSelf_derivation_smul_apply, ← h]

namespace BialgHom

/-- Over a characteristic-zero domain `R`, the `m`-weight space of `l : H →ₐc[R] R[T;T⁻¹]` on any
torsion-free `H`-comodule `V` equals the `(m : R)`-eigenspace of its unit tangent differential. -/
theorem cocharacterWeightSpace_eq_eigenspace {R H : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing H] [Bialgebra R H] (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommGroup V]
    [Module R V] [Module.IsTorsionFree R V] [Comodule R H V] (m : ℤ) :
    l.cocharacterWeightSpace V m =
      Module.End.eigenspace (Comodule.differential (R := R) (H := H) (M := V)
        (derivationComp (B := R) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1))) (m : R) := by
  let eMult := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  let d₀ := derivationComp (B := R) eMult.symm.toBialgHom
    ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1)
  have hd₀ (x : Multiplicative ℤ) : Bialgebra.CounitAlgebra.algEquivSelf R
      (MonoidAlgebra R (Multiplicative ℤ)) R (d₀ (MonoidAlgebra.single x 1)) = (x.toAdd : R) := by
    rw [algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
      BialgEquiv.coe_toBialgHom, AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single,
      ← LaurentPolynomial.T, MultiplicativeGroup.tangentLinearEquiv_symm_apply_T, zsmul_one]
  have hinj : Function.Injective fun x : Multiplicative ℤ ↦ Bialgebra.CounitAlgebra.algEquivSelf R
      (MonoidAlgebra R (Multiplicative ℤ)) R (d₀ (MonoidAlgebra.single x 1)) := fun x y hxy ↦
    Multiplicative.toAdd.injective (Int.cast_inj.mp ((hd₀ x).symm.trans (hxy.trans (hd₀ y))))
  rw [cocharacterWeightSpace_def,
    DiagonalizableGroup.weightSpace_eq_eigenspace_differential_of_injective V
      (eMult.toBialgHom.comp l) d₀ hinj (Multiplicative.ofAdd m), derivationComp_comp,
    LinearMap.comp_apply, derivationComp_derivationComp_eq_self_of_comp_eq_id _ _
      (BialgHom.ext eMult.symm_apply_apply), hd₀, toAdd_ofAdd]

/-- **The differential of a cocharacter is the pairing with characters.** Let `ψ` be a cocharacter
of `D(X)` and `π` the coordinate morphism of a homomorphism `D(X) → G`. If the function `h` on `G`
restricts to the character `x` of `D(X)`, then the derivative of `h` along the tangent vector `b`
of `𝔾ₘ` under `𝔾ₘ → D(X) → G` is `⟨x, ψ⟩ b`. -/
theorem algEquivSelf_derivationComp_cocharacter {R H X B : Type*} [CommRing R]
    [CommRing H] [Bialgebra R H] [CommGroup X] [Ring B] [Algebra R B]
    (π : H →ₐc[R] MonoidAlgebra R X) (ψ : X →* Multiplicative ℤ) (b : B) {h : H} {x : X}
    (hh : π h = MonoidAlgebra.single x 1) :
    Bialgebra.CounitAlgebra.algEquivSelf R H B
        (derivationComp (B := B) (π.cocharacter ψ)
          (MultiplicativeGroup.tangentLinearEquiv.symm b) h) =
      DiagonalizableGroup.pairing x ψ • b := by
  have hc : π.cocharacter ψ h = LaurentPolynomial.T (DiagonalizableGroup.pairing x ψ) := by
    rw [← cocharacter_id_comp, comp_apply, hh, cocharacter_id_single,
      DiagonalizableGroup.pairing_def, LaurentPolynomial.T]
  rw [algEquivSelf_derivationComp_apply, coe_toAlgHom, hc,
    MultiplicativeGroup.tangentLinearEquiv_symm_apply_T]

end BialgHom
