/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TauCeti.Algebra.Bialgebra.Quotient
public import TauCeti.Algebra.Coalgebra.Quotient
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# The annihilator of a coideal in the convolution dual

Let `C` be a coalgebra over a commutative ring `R`. The linear dual of `C` is an algebra for
convolution, and the functionals vanishing on a coideal `I` form a subalgebra
`Submodule.dualAnnihilatorSubalgebra I`. The larger the coideal, the smaller the subalgebra. If
`f : C → D` is a surjective coalgebra homomorphism with kernel `I`, transposing `f` identifies the
convolution dual of `D` with this subalgebra
(`CoalgHom.dualEquivDualAnnihilatorSubalgebraOfSurjective`).

The main case is the projection `H → H ⧸ I` from a bialgebra to its quotient by a two-sided ideal
which is a coideal (`Ideal.dualQuotEquivDualAnnihilatorSubalgebra`), for example by a Hopf ideal.
When `H ⧸ I` is finite and projective, its dual is itself a bialgebra
(`TauCeti.ConvolutionDual.instBialgebra`), although the full linear dual of `H` need not be one.
For `I ≤ J`, the inclusion of the annihilator of `J` in the annihilator of `I` is the transpose of
the bialgebra homomorphism `H ⧸ I → H ⧸ J`
(`Ideal.dualQuotEquivDualAnnihilatorSubalgebra_convPrecomp_factorBialgHom`).

## Main definitions

* `Submodule.dualAnnihilatorSubalgebra`: the functionals vanishing on a coideal, as a subalgebra of
  the convolution dual.
* `CoalgHom.dualEquivDualAnnihilatorSubalgebraOfSurjective`: the identification with the dual of the
  target of a surjective coalgebra homomorphism whose kernel is the coideal.
* `Ideal.dualQuotEquivDualAnnihilatorSubalgebra`: the identification with the dual of a quotient
  bialgebra.

## References

* M. E. Sweedler, *Hopf Algebras*, W. A. Benjamin, 1969, Chapter 1.
-/

public section

open TauCeti WithConv

universe u v w

namespace Submodule

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- **The annihilator of a coideal** `I` in the convolution dual: the subalgebra of the functionals
vanishing on `I` (`Submodule.mem_dualAnnihilatorSubalgebra`). -/
noncomputable def dualAnnihilatorSubalgebra (I : Submodule R C) [I.IsCoideal] :
    Subalgebra R (ConvolutionDual R C) :=
  (Coalgebra.Quotient.mkQCoalgHom I).convPrecomp.range

variable {I J : Submodule R C} [I.IsCoideal] [J.IsCoideal]

/-- The members of `I.dualAnnihilatorSubalgebra` are the functionals vanishing on `I`. -/
@[simp]
theorem mem_dualAnnihilatorSubalgebra {φ : ConvolutionDual R C} :
    φ ∈ I.dualAnnihilatorSubalgebra ↔ ∀ x ∈ I, φ.ofConv x = 0 := by
  rw [dualAnnihilatorSubalgebra,
    CoalgHom.mem_range_convPrecomp_iff_of_surjective (Quotient.mk_surjective I),
    mem_dualAnnihilator]
  simp

/-- The submodule underlying `I.dualAnnihilatorSubalgebra` is the dual annihilator of `I`. -/
theorem toSubmodule_dualAnnihilatorSubalgebra :
    Subalgebra.toSubmodule I.dualAnnihilatorSubalgebra =
      I.dualAnnihilator.comap (WithConv.linearEquiv R (Module.Dual R C)).toLinearMap := by
  ext φ
  simp

/-- The annihilator is antitone in the coideal. -/
theorem dualAnnihilatorSubalgebra_anti (hIJ : I ≤ J) :
    J.dualAnnihilatorSubalgebra ≤ I.dualAnnihilatorSubalgebra := by
  rw [← Subalgebra.toSubmodule.le_iff_le, toSubmodule_dualAnnihilatorSubalgebra,
    toSubmodule_dualAnnihilatorSubalgebra]
  exact comap_mono (dualAnnihilator_anti hIJ)

/-- Every functional vanishes on the zero coideal. -/
@[simp]
theorem dualAnnihilatorSubalgebra_bot :
    (⊥ : Submodule R C).dualAnnihilatorSubalgebra = ⊤ := by
  ext φ
  simp

end Submodule

namespace CoalgHom

variable {R : Type u} {C : Type v} {D : Type w} [CommRing R]
variable [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [AddCommGroup D] [Module R D] [Coalgebra R D]
variable {I : Submodule R C} [I.IsCoideal]

/-- **The annihilator of a coideal is the dual of the quotient**: transposition of a surjective
coalgebra homomorphism `f : C → D` with kernel `I` is an isomorphism from the convolution dual of
`D` onto the functionals on `C` vanishing on `I`. -/
noncomputable def dualEquivDualAnnihilatorSubalgebraOfSurjective (f : C →ₗc[R] D)
    (hf : Function.Surjective f) (hI : LinearMap.ker (f : C →ₗ[R] D) = I) :
    ConvolutionDual R D ≃ₐ[R] I.dualAnnihilatorSubalgebra :=
  (AlgEquiv.ofInjective f.convPrecomp (convPrecomp_injective hf)).trans
    (Subalgebra.equivOfEq _ _ (by
      ext φ
      rw [mem_range_convPrecomp_iff_of_surjective hf, hI, Submodule.mem_dualAnnihilator,
        Submodule.mem_dualAnnihilatorSubalgebra]))

/-- `dualEquivDualAnnihilatorSubalgebraOfSurjective` is composition with `f`. -/
@[simp]
theorem dualEquivDualAnnihilatorSubalgebraOfSurjective_apply_ofConv (f : C →ₗc[R] D)
    (hf : Function.Surjective f) (hI : LinearMap.ker (f : C →ₗ[R] D) = I)
    (φ : ConvolutionDual R D) (x : C) :
    (dualEquivDualAnnihilatorSubalgebraOfSurjective f hf hI φ : ConvolutionDual R C).ofConv x =
      φ.ofConv (f x) := by
  rw [dualEquivDualAnnihilatorSubalgebraOfSurjective, AlgEquiv.trans_apply,
    Subalgebra.equivOfEq_apply, AlgEquiv.ofInjective_apply]
  simp

/-- The inverse of `dualEquivDualAnnihilatorSubalgebraOfSurjective` descends a functional along
`f`. -/
@[simp]
theorem dualEquivDualAnnihilatorSubalgebraOfSurjective_symm_apply_ofConv (f : C →ₗc[R] D)
    (hf : Function.Surjective f) (hI : LinearMap.ker (f : C →ₗ[R] D) = I)
    (φ : I.dualAnnihilatorSubalgebra) (x : C) :
    ((dualEquivDualAnnihilatorSubalgebraOfSurjective f hf hI).symm φ).ofConv (f x) =
      (φ : ConvolutionDual R C).ofConv x := by
  rw [← dualEquivDualAnnihilatorSubalgebraOfSurjective_apply_ofConv f hf hI,
    AlgEquiv.apply_symm_apply]

/-- The annihilator of the kernel `I` of a surjective coalgebra homomorphism `f : C → D` onto a
finite free module has the rank of `D`. -/
theorem finrank_dualAnnihilatorSubalgebra_of_surjective [Module.Free R D] [Module.Finite R D]
    (f : C →ₗc[R] D) (hf : Function.Surjective f) (hI : LinearMap.ker (f : C →ₗ[R] D) = I) :
    Module.finrank R I.dualAnnihilatorSubalgebra = Module.finrank R D := by
  nontriviality R
  rw [← (dualEquivDualAnnihilatorSubalgebraOfSurjective f hf hI).toLinearEquiv.finrank_eq,
    (WithConv.linearEquiv R _).finrank_eq, Module.finrank_linearMap_self]

end CoalgHom

namespace Ideal

variable (R : Type u) {H : Type v} [CommRing R] [Ring H] [Bialgebra R H]
variable (I : Ideal H) [I.IsTwoSided] [(I.restrictScalars R).IsCoideal]

/-- **The dual of a quotient bialgebra**: transposition of `H → H ⧸ I` is an isomorphism from the
convolution dual of `H ⧸ I` onto the functionals on `H` vanishing on `I`. -/
noncomputable def dualQuotEquivDualAnnihilatorSubalgebra :
    ConvolutionDual R (H ⧸ I) ≃ₐ[R] (I.restrictScalars R).dualAnnihilatorSubalgebra :=
  CoalgHom.dualEquivDualAnnihilatorSubalgebraOfSurjective
    (Bialgebra.Quotient.mkBialgHom (R := R) I).toCoalgHom
    (Bialgebra.Quotient.mkBialgHom_surjective (R := R) I)
    (Bialgebra.Quotient.ker_mkBialgHom_toLinearMap I)

/-- `dualQuotEquivDualAnnihilatorSubalgebra` is composition with the projection `H → H ⧸ I`. -/
@[simp]
theorem dualQuotEquivDualAnnihilatorSubalgebra_apply_ofConv (φ : ConvolutionDual R (H ⧸ I))
    (x : H) :
    (I.dualQuotEquivDualAnnihilatorSubalgebra R φ : ConvolutionDual R H).ofConv x =
      φ.ofConv (Ideal.Quotient.mk I x) := by
  simp [dualQuotEquivDualAnnihilatorSubalgebra]

/-- The inverse of `dualQuotEquivDualAnnihilatorSubalgebra` descends a functional to the
quotient. -/
@[simp]
theorem dualQuotEquivDualAnnihilatorSubalgebra_symm_apply_ofConv_mk
    (φ : (I.restrictScalars R).dualAnnihilatorSubalgebra) (x : H) :
    ((I.dualQuotEquivDualAnnihilatorSubalgebra R).symm φ).ofConv (Ideal.Quotient.mk I x) =
      (φ : ConvolutionDual R H).ofConv x := by
  rw [← dualQuotEquivDualAnnihilatorSubalgebra_apply_ofConv, AlgEquiv.apply_symm_apply]

/-- The annihilator of a two-sided coideal with finite free quotient has the rank of the
quotient. -/
theorem finrank_dualAnnihilatorSubalgebra [Module.Free R (H ⧸ I)] [Module.Finite R (H ⧸ I)] :
    Module.finrank R (I.restrictScalars R).dualAnnihilatorSubalgebra =
      Module.finrank R (H ⧸ I) :=
  CoalgHom.finrank_dualAnnihilatorSubalgebra_of_surjective
    (Bialgebra.Quotient.mkBialgHom (R := R) I).toCoalgHom
    (Bialgebra.Quotient.mkBialgHom_surjective (R := R) I)
    (Bialgebra.Quotient.ker_mkBialgHom_toLinearMap I)

variable {I}

/-- For two-sided coideals `I ≤ J`, the inclusion of the annihilator of `J` into the annihilator of
`I` is the transpose of the bialgebra homomorphism `H ⧸ I → H ⧸ J`. -/
theorem dualQuotEquivDualAnnihilatorSubalgebra_convPrecomp_factorBialgHom {J : Ideal H}
    [J.IsTwoSided] [(J.restrictScalars R).IsCoideal] (hIJ : I ≤ J) (φ : ConvolutionDual R (H ⧸ J)) :
    I.dualQuotEquivDualAnnihilatorSubalgebra R
        ((Bialgebra.Quotient.factorBialgHom R hIJ).toCoalgHom.convPrecomp φ) =
      Subalgebra.inclusion
        (Submodule.dualAnnihilatorSubalgebra_anti (Submodule.restrictScalars_mono R hIJ))
        (J.dualQuotEquivDualAnnihilatorSubalgebra R φ) := by
  refine Subtype.ext (WithConv.ext (LinearMap.ext fun x ↦ ?_))
  simp

end Ideal
