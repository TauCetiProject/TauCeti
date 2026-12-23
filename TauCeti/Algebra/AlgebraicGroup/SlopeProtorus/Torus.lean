/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
import TauCeti.Algebra.Module.Torsion.Free.Quotient

/-!
# Homomorphisms from the slope protorus to a split torus

Let `T = D(M)` be the diagonalizable group with character group `M`, for instance a split torus
with character lattice `M`. Over a base with connected spectrum, a homomorphism `D → T` from the
slope protorus is the same as an additive map `ν : M → ℚ`: its coordinate map
`R[M] →ₐc[R] R[ℚ]` is `TauCeti.SlopeProtorus.toDiagonalizable R ν`, which sends `[m]` to `[ν m]`.
When `M` is finitely generated these are the rational
cocharacters of `T`, the elements of `X_*(T) ⊗ ℚ` with `X_*(T) = Hom(M, ℤ)`.

## Main definitions

* `TauCeti.SlopeProtorus.toDiagonalizableAddEquiv R M`: additive maps `M → ℚ` are the
  homomorphisms `D → D(M)`.
* `TauCeti.SlopeProtorus.rationalCocharacterAddEquiv R M`: **`Hom(D, T) = X_*(T) ⊗ ℚ`** for a
  finitely generated character group.

## Main results

* `TauCeti.SlopeProtorus.toDiagonalizable_comp_mapDomainBialgHom_zmultiplesHom`: the composite of
  `ν` with the character `m` of `D(M)` is the character of `D` of slope `ν m`.
* `TauCeti.SlopeProtorus.rationalCocharacterAddEquiv_rTensor_dualMap`: functoriality of
  `X_*(T) ⊗ ℚ = Hom(D, T)` in the torus.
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

variable (R : Type*) [CommSemiring R] {M : Type*} [AddCommMonoid M]

/-- The multiple by `r` of the homomorphism attached to `ν` is the one attached to `m ↦ ν m * r`. -/
@[simp]
theorem scale_comp_toDiagonalizable (r : ℚ) (ν : M →+ ℚ) :
    (scale R r).comp (toDiagonalizable R ν) =
      toDiagonalizable R ((AddMonoidHom.mulRight r).comp ν) := by
  rw [scale_def, toDiagonalizable_comp, toDiagonalizable_def R ν]

/-- **The pairing with characters.** The composite of the homomorphism `D → D(M)` attached to `ν`
with the character `m` of `D(M)` is the character of `D` of slope `ν m`. -/
theorem toDiagonalizable_comp_mapDomainBialgHom_zmultiplesHom {M : Type*} [AddCommGroup M]
    (ν : M →+ ℚ) (m : M) :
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
      toConv (toDiagonalizable R ν) * toConv (toDiagonalizable R ν') := by
  rw [toDiagonalizable_def, AddMonoidHom.toMultiplicative_add,
    MonoidAlgebra.mapDomainBialgHom_mul, toConv_ofConv, toDiagonalizable_def, toDiagonalizable_def]

/-- Different additive maps give different homomorphisms. -/
theorem toDiagonalizable_injective [Nontrivial R] :
    Function.Injective (toDiagonalizable R : (M →+ ℚ) → _) := fun ν ν' h ↦ by
  rw [toDiagonalizable_def, toDiagonalizable_def] at h
  exact AddMonoidHom.toMultiplicative.injective (MonoidAlgebra.mapDomainBialgHom_injective R h)

end CommSemiring

section Connected

variable (R M : Type*) [CommRing R] [ConnectedSpace (PrimeSpectrum R)]

/-- **Homomorphisms from the slope protorus to `D(M)` are additive maps `M → ℚ`**, over a base with
connected spectrum. -/
noncomputable def toDiagonalizableAddEquiv [AddCommMonoid M] :
    (M →+ ℚ) ≃+
      Additive (WithConv (MonoidAlgebra R (Multiplicative M) →ₐc[R] CoordinateRing R)) :=
  let e := TauCeti.MonoidAlgebra.mapDomainBialgHomMulEquiv R (Multiplicative M) (Multiplicative ℚ)
  .mk' (AddMonoidHom.toMultiplicative.trans (e.toEquiv.trans Additive.ofMul)) fun ν ν' ↦ by
    simp only [Equiv.trans_apply, AddMonoidHom.toMultiplicative_add, MulEquiv.toEquiv_eq_coe,
      MulEquiv.coe_toEquiv, map_mul, ofMul_mul]

variable {M}

/-- The additive map `ν` corresponds to the homomorphism attached to it. -/
@[simp]
theorem toDiagonalizableAddEquiv_apply [AddCommMonoid M] (ν : M →+ ℚ) :
    toDiagonalizableAddEquiv R M ν = Additive.ofMul (toConv (toDiagonalizable R ν)) := by
  rw [toDiagonalizable_def, ← TauCeti.MonoidAlgebra.mapDomainBialgHomMulEquiv_apply]
  -- By construction the equivalence is this composite.
  rfl

/-- The additive map corresponding to the homomorphism attached to `ν` is `ν`. -/
@[simp]
theorem toDiagonalizableAddEquiv_symm_toDiagonalizable [AddCommMonoid M] (ν : M →+ ℚ) :
    (toDiagonalizableAddEquiv R M).symm (.ofMul (toConv (toDiagonalizable R ν))) = ν := by
  rw [AddEquiv.symm_apply_eq, toDiagonalizableAddEquiv_apply]

/-- A homomorphism `D → D(M)` is the one attached to the additive map corresponding to it. -/
@[simp]
theorem toDiagonalizable_toDiagonalizableAddEquiv_symm [AddCommMonoid M]
    (F : Additive (WithConv (MonoidAlgebra R (Multiplicative M) →ₐc[R] CoordinateRing R))) :
    toDiagonalizable R ((toDiagonalizableAddEquiv R M).symm F) = F.toMul.ofConv := by
  rw [← ofConv_toConv (toDiagonalizable R _), ← toMul_ofMul (toConv (toDiagonalizable R _)),
    ← toDiagonalizableAddEquiv_apply, AddEquiv.apply_symm_apply]

variable (M) in
/-- Over a base with connected spectrum, every homomorphism `D → D(M)` is attached to an additive
map `M → ℚ`. -/
theorem toDiagonalizable_surjective [AddCommMonoid M] :
    Function.Surjective (toDiagonalizable R : (M →+ ℚ) → _) := fun F ↦
  ⟨_, toDiagonalizable_toDiagonalizableAddEquiv_symm R (.ofMul (toConv F))⟩

variable (M) [AddCommGroup M] [Module.Finite ℤ M]

/-- **`Hom(D, T) = X_*(T) ⊗ ℚ`.** Over a base with connected spectrum, the homomorphisms from the
slope protorus to the diagonalizable group `T = D(M)` with finitely generated character group `M`
are the rational cocharacters of `T`. This applies to split tori, where `M` is free. -/
noncomputable def rationalCocharacterAddEquiv :
    Module.Dual ℤ M ⊗[ℤ] ℚ ≃+
      Additive (WithConv (MonoidAlgebra R (Multiplicative M) →ₐc[R] CoordinateRing R)) :=
  ((dualTensorHomEquivOfIsTorsionFree ℤ M ℚ).toAddEquiv.trans
    (addMonoidHomLequivInt ℤ).symm.toAddEquiv).trans (toDiagonalizableAddEquiv R M)

variable {M}

/-- The rational cocharacter `x` corresponds to the homomorphism `D → T` attached to the additive
map `M → ℚ` given by pairing with `x`. -/
@[simp]
theorem rationalCocharacterAddEquiv_apply (x : Module.Dual ℤ M ⊗[ℤ] ℚ) :
    rationalCocharacterAddEquiv R M x =
      Additive.ofMul (toConv (toDiagonalizable R (dualTensorHom ℤ M ℚ x).toAddMonoidHom)) := by
  simp [rationalCocharacterAddEquiv]

/-- Pairing with the rational cocharacter corresponding to a homomorphism `F : D → T` is the
additive map `M → ℚ` corresponding to `F`. -/
@[simp]
theorem toAddMonoidHom_dualTensorHom_rationalCocharacterAddEquiv_symm
    (F : Additive (WithConv (MonoidAlgebra R (Multiplicative M) →ₐc[R] CoordinateRing R))) :
    (dualTensorHom ℤ M ℚ ((rationalCocharacterAddEquiv R M).symm F)).toAddMonoidHom =
      (toDiagonalizableAddEquiv R M).symm F := by
  rw [AddEquiv.eq_symm_apply, toDiagonalizableAddEquiv_apply, ← rationalCocharacterAddEquiv_apply,
    AddEquiv.apply_symm_apply]

/-- **Functoriality in the torus**: a map of character groups `f : M → N` induces a homomorphism
`D(N) → D(M)`, and composing with it corresponds to the induced map
`Hom(N, ℤ) ⊗ ℚ → Hom(M, ℤ) ⊗ ℚ` of rational cocharacters. -/
theorem rationalCocharacterAddEquiv_rTensor_dualMap {N : Type*} [AddCommGroup N]
    [Module.Finite ℤ N] (f : M →ₗ[ℤ] N) (x : Module.Dual ℤ N ⊗[ℤ] ℚ) :
    rationalCocharacterAddEquiv R M (f.dualMap.rTensor ℚ x) =
      Additive.ofMul (toConv ((rationalCocharacterAddEquiv R N x).toMul.ofConv.comp
        (MonoidAlgebra.mapDomainBialgHom R
          (AddMonoidHom.toMultiplicative f.toAddMonoidHom)))) := by
  have h : dualTensorHom ℤ M ℚ (f.dualMap.rTensor ℚ x) = dualTensorHom ℤ N ℚ x ∘ₗ f :=
    LinearMap.congr_fun (dualTensorHom_comp_rTensor_dualMap f) x
  have hadd : (dualTensorHom ℤ N ℚ x ∘ₗ f).toAddMonoidHom =
      (dualTensorHom ℤ N ℚ x).toAddMonoidHom.comp f.toAddMonoidHom :=
    AddMonoidHom.ext fun _ ↦ rfl
  rw [rationalCocharacterAddEquiv_apply, rationalCocharacterAddEquiv_apply, h, hadd,
    toDiagonalizable_comp, toMul_ofMul, ofConv_toConv]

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
