/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
import TauCeti.Algebra.Bialgebra.Quotient

/-!
# The subalgebra of the dual attached to a Hopf ideal

Let `H` be a Hopf algebra over a commutative ring `R`. The linear dual of `H` is an algebra for
convolution. The functionals vanishing on a Hopf ideal `I` form a subalgebra
`TauCeti.HopfIdeal.dualSubalgebra I`, and transposing the projection `H → H ⧸ I` identifies it with
the convolution dual of the quotient Hopf algebra `H ⧸ I`
(`TauCeti.HopfIdeal.dualSubalgebraEquiv`). The larger the ideal, the smaller the subalgebra.

When `H ⧸ I` is finite and projective, its dual is itself a Hopf algebra
(`TauCeti.ConvolutionDual.instHopfAlgebra`), although the full linear dual of `H` need not be one.
For `I ≤ J` with both quotients finite and projective, the inclusion of `dualSubalgebra J` in
`dualSubalgebra I` is the transpose of the bialgebra homomorphism `H ⧸ I → H ⧸ J`
(`TauCeti.HopfIdeal.dualSubalgebraEquiv_map_factorBialgHom`), hence compatible with the
comultiplications.

## Main definitions

* `TauCeti.HopfIdeal.factorBialgHom`: the bialgebra homomorphism `H ⧸ I → H ⧸ J` for `I ≤ J`.
* `TauCeti.HopfIdeal.dualSubalgebra`: the functionals vanishing on a Hopf ideal.
* `TauCeti.HopfIdeal.dualSubalgebraEquiv`: the identification with the dual of the quotient.

## References

* M. E. Sweedler, *Hopf Algebras*, W. A. Benjamin, 1969, Chapter 1.
-/

public section

open WithConv

namespace TauCeti

namespace HopfIdeal

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [HopfAlgebra R H]

private theorem toIdeal_le_ker_mkBialgHom {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    I.toIdeal ≤ RingHom.ker
      (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal).toAlgHom.toRingHom := fun x hx ↦ by
  rw [Bialgebra.Quotient.mkBialgHom_toAlgHom, RingHom.mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hx)

/-- For Hopf ideals `I ≤ J`, the projection `H ⧸ I → H ⧸ J` as a bialgebra homomorphism. -/
noncomputable def factorBialgHom {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    (H ⧸ I.toIdeal) →ₐc[R] (H ⧸ J.toIdeal) :=
  Bialgebra.Quotient.liftBialgHom I.toIdeal (Bialgebra.Quotient.mkBialgHom J.toIdeal)
    (toIdeal_le_ker_mkBialgHom hIJ)

/-- The projection `H ⧸ I → H ⧸ J` sends the class of `x` to the class of `x`. -/
@[simp]
theorem factorBialgHom_mk {I J : HopfIdeal R H} (hIJ : I ≤ J) (x : H) :
    factorBialgHom hIJ (Ideal.Quotient.mk I.toIdeal x) = Ideal.Quotient.mk J.toIdeal x := by
  rw [factorBialgHom, Bialgebra.Quotient.liftBialgHom_mk, Bialgebra.Quotient.mkBialgHom_apply]

/-- The projection `H ⧸ I → H ⧸ J` is surjective. -/
theorem factorBialgHom_surjective {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    Function.Surjective (factorBialgHom hIJ) := fun y ↦ by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨_, factorBialgHom_mk hIJ x⟩

/-- Transposition of the projection `H → H ⧸ I`, as a homomorphism of convolution algebras. -/
private noncomputable def transposeMk (I : HopfIdeal R H) :
    ConvolutionDual R (H ⧸ I.toIdeal) →ₐ[R] ConvolutionDual R H :=
  (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal).toCoalgHom.convPrecomp

private theorem transposeMk_apply (I : HopfIdeal R H) (φ : ConvolutionDual R (H ⧸ I.toIdeal))
    (x : H) : (transposeMk I φ).ofConv x = φ.ofConv (Ideal.Quotient.mk I.toIdeal x) := by
  simp [transposeMk]

private theorem transposeMk_injective (I : HopfIdeal R H) :
    Function.Injective (transposeMk I) :=
  CoalgHom.convPrecomp_injective (Bialgebra.Quotient.mkBialgHom_surjective (R := R) I.toIdeal)

/-- **The subalgebra of the convolution dual attached to a Hopf ideal** `I`: the functionals
vanishing on `I` (`TauCeti.HopfIdeal.mem_dualSubalgebra`). -/
noncomputable def dualSubalgebra (I : HopfIdeal R H) : Subalgebra R (ConvolutionDual R H) :=
  (transposeMk I).range

/-- The members of `dualSubalgebra I` are the functionals vanishing on `I`. -/
@[simp]
theorem mem_dualSubalgebra {I : HopfIdeal R H} {φ : ConvolutionDual R H} :
    φ ∈ I.dualSubalgebra ↔ ∀ x ∈ I, φ.ofConv x = 0 := by
  rw [dualSubalgebra, AlgHom.mem_range]
  constructor
  · rintro ⟨ψ, rfl⟩ x hx
    rw [transposeMk_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_toIdeal.mpr hx), map_zero]
  · intro h
    refine ⟨toConv ((I.toIdeal.restrictScalars R).liftQ φ.ofConv h), ?_⟩
    ext x
    rw [transposeMk_apply]
    exact (I.toIdeal.restrictScalars R).liftQ_apply φ.ofConv x

/-- The subalgebra attached to a Hopf ideal is antitone in the ideal. -/
theorem dualSubalgebra_antitone :
    Antitone (dualSubalgebra : HopfIdeal R H → Subalgebra R (ConvolutionDual R H)) :=
  fun _ _ hIJ _ hφ ↦ mem_dualSubalgebra.mpr fun x hx ↦ mem_dualSubalgebra.mp hφ x (hIJ hx)

/-- Every functional vanishes on the zero Hopf ideal. -/
@[simp]
theorem dualSubalgebra_bot : (⊥ : HopfIdeal R H).dualSubalgebra = ⊤ := by
  ext φ
  simp

/-- **The subalgebra attached to a Hopf ideal is the dual of the quotient**: transposition of
`H → H ⧸ I` is an isomorphism from the convolution dual of `H ⧸ I` onto the functionals on `H`
vanishing on `I`. -/
noncomputable def dualSubalgebraEquiv (I : HopfIdeal R H) :
    ConvolutionDual R (H ⧸ I.toIdeal) ≃ₐ[R] I.dualSubalgebra :=
  AlgEquiv.ofInjective (transposeMk I) (transposeMk_injective I)

/-- `dualSubalgebraEquiv` is composition with the projection `H → H ⧸ I`. -/
@[simp]
theorem dualSubalgebraEquiv_apply_ofConv (I : HopfIdeal R H)
    (φ : ConvolutionDual R (H ⧸ I.toIdeal)) (x : H) :
    (I.dualSubalgebraEquiv φ : ConvolutionDual R H).ofConv x =
      φ.ofConv (Ideal.Quotient.mk I.toIdeal x) :=
  transposeMk_apply I φ x

/-- The inverse of `dualSubalgebraEquiv` descends a functional to the quotient. -/
@[simp]
theorem dualSubalgebraEquiv_symm_apply_ofConv_mk (I : HopfIdeal R H) (φ : I.dualSubalgebra)
    (x : H) :
    (I.dualSubalgebraEquiv.symm φ).ofConv (Ideal.Quotient.mk I.toIdeal x) =
      (φ : ConvolutionDual R H).ofConv x := by
  rw [← dualSubalgebraEquiv_apply_ofConv, AlgEquiv.apply_symm_apply]

/-- For Hopf ideals `I ≤ J` with finite projective quotients, the inclusion of the subalgebra
attached to `J` into the one attached to `I` is the transpose of the bialgebra homomorphism
`H ⧸ I → H ⧸ J`, so it respects the Hopf algebra structures of the finite duals. -/
theorem dualSubalgebraEquiv_map_factorBialgHom {I J : HopfIdeal R H} (hIJ : I ≤ J)
    [Module.Finite R (H ⧸ I.toIdeal)] [Module.Projective R (H ⧸ I.toIdeal)]
    [Module.Finite R (H ⧸ J.toIdeal)] [Module.Projective R (H ⧸ J.toIdeal)]
    (φ : ConvolutionDual R (H ⧸ J.toIdeal)) :
    I.dualSubalgebraEquiv (ConvolutionDual.map R (factorBialgHom hIJ) φ) =
      Subalgebra.inclusion (dualSubalgebra_antitone hIJ) (J.dualSubalgebraEquiv φ) := by
  refine Subtype.ext (WithConv.ext (LinearMap.ext fun x ↦ ?_))
  simp

end HopfIdeal

end TauCeti
