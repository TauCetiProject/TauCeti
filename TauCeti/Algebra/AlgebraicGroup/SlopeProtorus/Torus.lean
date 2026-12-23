/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.Module.Torsion.Free.Quotient

/-!
# Homomorphisms from the slope protorus to a split torus

Let `T = D(M)` be the diagonalizable group with character group `M`, for instance a split torus
with character lattice `M`. Over a base with connected spectrum, a homomorphism `D → T` from the
slope protorus is the same as an additive map `ν : M → ℚ`: its coordinate map
`R[M] →ₐc[R] R[ℚ]` sends `[m]` to `[ν m]`. When `M` is finitely generated these are the rational
cocharacters of `T`, the elements of `X_*(T) ⊗ ℚ` with `X_*(T) = Hom(M, ℤ)`.

## Main definitions

* `TauCeti.SlopeProtorus.toDiagonalizable R ν`: the coordinate map of the homomorphism `D → D(M)`
  attached to `ν : M →+ ℚ`.
* `TauCeti.SlopeProtorus.toDiagonalizableAddEquiv R M`: additive maps `M → ℚ` are the
  homomorphisms `D → D(M)`.
* `TauCeti.SlopeProtorus.rationalCocharacterAddEquiv R M`: **`Hom(D, T) = X_*(T) ⊗ ℚ`** for a
  finitely generated character group.

## Main results

* `TauCeti.SlopeProtorus.toDiagonalizable_comp`: functoriality in the torus.
* `TauCeti.SlopeProtorus.toDiagonalizable_comp_character`: the composite of `ν` with the character
  `m` of `D(M)` is the character of `D` of slope `ν m`.
* `TauCeti.SlopeProtorus.rationalCocharacterAddEquiv_tmul`: `f ⊗ q` corresponds to the composite
  of the character `D → 𝔾ₘ` of slope `q` with the cocharacter `f`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, §1.1.1.
* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open Multiplicative WithConv
open scoped TensorProduct

namespace TauCeti.SlopeProtorus

section CommSemiring

variable (R : Type*) [CommSemiring R] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- The coordinate map `R[M] → R[ℚ]` of the homomorphism `D → D(M)` from the slope protorus
attached to an additive map `ν : M → ℚ` on characters. -/
noncomputable def toDiagonalizable (ν : M →+ ℚ) :
    MonoidAlgebra R (Multiplicative M) →ₐc[R] CoordinateRing R :=
  MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative ν)

/-- The coordinate map attached to `ν` is the map of group algebras induced by `ν`. -/
theorem toDiagonalizable_def (ν : M →+ ℚ) : toDiagonalizable R ν =
    MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative ν) :=
  (rfl)

/-- The coordinate map attached to `ν` sends the character `[m]` to `[ν m]`. -/
@[simp]
theorem toDiagonalizable_single (ν : M →+ ℚ) (m : Multiplicative M) (a : R) :
    toDiagonalizable R ν (MonoidAlgebra.single m a) =
      MonoidAlgebra.single (ofAdd (ν m.toAdd)) a :=
  MonoidAlgebra.mapDomainBialgHom_single _ m a

/-- Functoriality in the torus: the composite of the homomorphism attached to `ν : N → ℚ` with the
homomorphism `D(N) → D(M)` induced by `f : M → N` is the one attached to `ν ∘ f`. -/
theorem toDiagonalizable_comp (ν : N →+ ℚ) (f : M →+ N) :
    toDiagonalizable R (ν.comp f) = (toDiagonalizable R ν).comp
      (MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative f)) :=
  MonoidAlgebra.mapDomainBialgHom_comp (AddMonoidHom.toMultiplicative ν)
    (AddMonoidHom.toMultiplicative f)

/-- The multiple by `r` of the homomorphism attached to `ν` is the one attached to `m ↦ ν m * r`. -/
@[simp]
theorem scale_comp_toDiagonalizable (r : ℚ) (ν : M →+ ℚ) :
    (scale R r).comp (toDiagonalizable R ν) =
      toDiagonalizable R ((AddMonoidHom.mulRight r).comp ν) := by
  refine MonoidAlgebra.bialgHom_ext (fun m ↦ ?_) (Subsingleton.elim _ _)
  simp

/-- **The pairing with characters.** The composite of the homomorphism `D → D(M)` attached to `ν`
with the character `m` of `D(M)` is the character of `D` of slope `ν m`. -/
theorem toDiagonalizable_comp_character {M : Type*} [AddCommGroup M] (ν : M →+ ℚ) (m : M) :
    (toDiagonalizable R ν).comp
      ((MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative (zmultiplesHom M m))).comp
        (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom) =
      character R (ν m) := by
  refine AddMonoidAlgebra.bialgHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
  rw [character_single, BialgHom.comp_apply, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
    AddMonoidAlgebra.toMultiplicativeBialgEquiv_single, MonoidAlgebra.mapDomainBialgHom_single]
  simp

/-- Homomorphisms attached to additive maps multiply by adding the maps. -/
theorem toConv_toDiagonalizable_add (ν ν' : M →+ ℚ) :
    toConv (toDiagonalizable R (ν + ν')) =
      toConv (toDiagonalizable R ν) * toConv (toDiagonalizable R ν') :=
  ofConv_injective <| MonoidAlgebra.mapDomainBialgHom_mul (AddMonoidHom.toMultiplicative ν)
    (AddMonoidHom.toMultiplicative ν')

/-- Different additive maps give different homomorphisms. -/
theorem toDiagonalizable_injective [Nontrivial R] :
    Function.Injective (toDiagonalizable R : (M →+ ℚ) → _) :=
  (MonoidAlgebra.mapDomainBialgHom_injective R).comp AddMonoidHom.toMultiplicative.injective

end CommSemiring

section Connected

variable (R M : Type*) [CommRing R] [ConnectedSpace (PrimeSpectrum R)]

/-- Over a base with connected spectrum, every homomorphism `D → D(M)` is attached to an additive
map `M → ℚ`. -/
theorem toDiagonalizable_surjective [AddCommMonoid M] :
    Function.Surjective (toDiagonalizable R : (M →+ ℚ) → _) :=
  (MonoidAlgebra.mapDomainBialgHom_surjective R).comp AddMonoidHom.toMultiplicative.surjective

/-- **Homomorphisms from the slope protorus to `D(M)` are additive maps `M → ℚ`**, over a base with
connected spectrum. -/
noncomputable def toDiagonalizableAddEquiv [AddCommMonoid M] :
    (M →+ ℚ) ≃+
      Additive (WithConv (MonoidAlgebra R (Multiplicative M) →ₐc[R] CoordinateRing R)) :=
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  { (Equiv.ofBijective (toDiagonalizable R)
      ⟨toDiagonalizable_injective R, toDiagonalizable_surjective R M⟩).trans
      ((WithConv.equiv _).symm.trans Additive.ofMul) with
    map_add' := fun ν ν' ↦ congrArg Additive.ofMul (toConv_toDiagonalizable_add R ν ν') }

variable {M}

/-- The additive map `ν` corresponds to the homomorphism attached to it. -/
@[simp]
theorem toDiagonalizableAddEquiv_apply [AddCommMonoid M] (ν : M →+ ℚ) :
    toDiagonalizableAddEquiv R M ν = Additive.ofMul (toConv (toDiagonalizable R ν)) :=
  (rfl)

variable (M) [AddCommGroup M] [Module.Finite ℤ M]

/-- **`Hom(D, T) = X_*(T) ⊗ ℚ`.** Over a base with connected spectrum, the homomorphisms from the
slope protorus to the diagonalizable group `T = D(M)` with finitely generated character group `M`
are the rational cocharacters of `T`. This applies to split tori, where `M` is free. -/
noncomputable def rationalCocharacterAddEquiv :
    Module.Dual ℤ M ⊗[ℤ] ℚ ≃+
      Additive (WithConv (MonoidAlgebra R (Multiplicative M) →ₐc[R] CoordinateRing R)) :=
  ((LinearEquiv.ofBijective (dualTensorHom ℤ M ℚ)
    dualTensorHom_bijective_of_isTorsionFree).toAddEquiv.trans
      (addMonoidHomLequivInt ℤ).symm.toAddEquiv).trans (toDiagonalizableAddEquiv R M)

variable {M}

/-- The rational cocharacter `x` corresponds to the homomorphism `D → T` attached to the additive
map `M → ℚ` given by pairing with `x`. -/
theorem rationalCocharacterAddEquiv_apply (x : Module.Dual ℤ M ⊗[ℤ] ℚ) :
    rationalCocharacterAddEquiv R M x =
      Additive.ofMul (toConv (toDiagonalizable R (dualTensorHom ℤ M ℚ x).toAddMonoidHom)) :=
  (rfl)

/-- The rational cocharacter `f ⊗ q` is the composite of the character `D → 𝔾ₘ` of slope `q` with
the cocharacter `𝔾ₘ → T` attached to `f`. -/
theorem rationalCocharacterAddEquiv_tmul (f : Module.Dual ℤ M) (q : ℚ) :
    rationalCocharacterAddEquiv R M (f ⊗ₜ q) =
      Additive.ofMul (toConv ((character R q).comp
        ((BialgHom.id R (MonoidAlgebra R (Multiplicative M))).cocharacter
          (AddMonoidHom.toMultiplicative f.toAddMonoidHom)))) := by
  rw [rationalCocharacterAddEquiv_apply]
  refine congrArg _ (congrArg _
    (MonoidAlgebra.bialgHom_ext (fun m ↦ ?_) (Subsingleton.elim _ _)))
  rw [toDiagonalizable_single, BialgHom.comp_apply, BialgHom.cocharacter_id_single,
    character_single]
  simp

end Connected

end TauCeti.SlopeProtorus
