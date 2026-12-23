/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Quotient
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality

/-!
# The annihilator of a coideal in the convolution dual

Let `H` be a bialgebra over a commutative ring `R`. The linear dual of `H` is an algebra for
convolution. The functionals vanishing on a two-sided ideal `I` which is a coideal form a
subalgebra `Ideal.dualAnnihilator R I`, and transposing the projection `H → H ⧸ I` identifies it
with the convolution dual of the quotient bialgebra `H ⧸ I` (`Ideal.dualAnnihilatorEquiv`). The
larger the ideal, the smaller the subalgebra. For a Hopf ideal `I : TauCeti.HopfIdeal R H`, use
`I.toIdeal.dualAnnihilator R`.

When `H ⧸ I` is finite and projective, its dual is itself a bialgebra
(`TauCeti.ConvolutionDual.instBialgebra`), although the full linear dual of `H` need not be one.
For `I ≤ J` with both quotients finite and projective, the inclusion of the annihilator of `J` in
the annihilator of `I` is the transpose of the bialgebra homomorphism `H ⧸ I → H ⧸ J`
(`Ideal.dualAnnihilatorEquiv_map_factorBialgHom`), hence compatible with the comultiplications.

## Main definitions

* `Ideal.dualAnnihilator`: the functionals vanishing on a two-sided coideal, as a subalgebra of the
  convolution dual.
* `Ideal.dualAnnihilatorEquiv`: the identification with the dual of the quotient.

## References

* M. E. Sweedler, *Hopf Algebras*, W. A. Benjamin, 1969, Chapter 1.
-/

public section

open TauCeti WithConv

namespace Ideal

universe u v

variable (R : Type u) {H : Type v} [CommRing R] [Ring H] [Bialgebra R H]
variable (I : Ideal H) [I.IsTwoSided] [(I.restrictScalars R).IsCoideal]

/-- Transposition of the projection `H → H ⧸ I`, as a homomorphism of convolution algebras. -/
private noncomputable def transposeMk : ConvolutionDual R (H ⧸ I) →ₐ[R] ConvolutionDual R H :=
  (Bialgebra.Quotient.mkBialgHom (R := R) I).toCoalgHom.convPrecomp

private theorem transposeMk_apply (φ : ConvolutionDual R (H ⧸ I)) (x : H) :
    (transposeMk R I φ).ofConv x = φ.ofConv (Ideal.Quotient.mk I x) := by
  simp [transposeMk]

private theorem transposeMk_injective : Function.Injective (transposeMk R I) :=
  CoalgHom.convPrecomp_injective (Bialgebra.Quotient.mkBialgHom_surjective (R := R) I)

/-- **The annihilator of a two-sided coideal** `I` in the convolution dual: the subalgebra of the
functionals vanishing on `I` (`Ideal.mem_dualAnnihilator`). -/
noncomputable def dualAnnihilator : Subalgebra R (ConvolutionDual R H) :=
  (transposeMk R I).range

variable {R I}

/-- The members of `I.dualAnnihilator R` are the functionals vanishing on `I`. -/
@[simp]
theorem mem_dualAnnihilator {φ : ConvolutionDual R H} :
    φ ∈ I.dualAnnihilator R ↔ ∀ x ∈ I, φ.ofConv x = 0 := by
  rw [dualAnnihilator, AlgHom.mem_range]
  constructor
  · rintro ⟨ψ, rfl⟩ x hx
    rw [transposeMk_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · intro h
    -- Descend `φ` to `H ⧸ I` as an `R`-linear map.
    refine ⟨toConv ((I.restrictScalars R).liftQ φ.ofConv (fun x hx ↦
      LinearMap.mem_ker.mpr (h x ((Submodule.restrictScalars_mem R I x).mp hx))) ∘ₗ
        (Submodule.Quotient.restrictScalarsEquiv R I).symm.toLinearMap), ?_⟩
    ext x
    rw [transposeMk_apply, ofConv_toConv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← Ideal.Quotient.mk_eq_mk, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
      Submodule.liftQ_apply]

/-- The annihilator is antitone in the ideal. -/
theorem dualAnnihilator_anti {J : Ideal H} [J.IsTwoSided] [(J.restrictScalars R).IsCoideal]
    (hIJ : I ≤ J) : J.dualAnnihilator R ≤ I.dualAnnihilator R :=
  fun _ hφ ↦ mem_dualAnnihilator.mpr fun x hx ↦ mem_dualAnnihilator.mp hφ x (hIJ hx)

/-- Every functional vanishes on the zero ideal. -/
@[simp]
theorem dualAnnihilator_bot : (⊥ : Ideal H).dualAnnihilator R = ⊤ := by
  ext φ
  simp

variable (R I)

/-- **The annihilator of a two-sided coideal is the dual of the quotient**: transposition of
`H → H ⧸ I` is an isomorphism from the convolution dual of `H ⧸ I` onto the functionals on `H`
vanishing on `I`. -/
noncomputable def dualAnnihilatorEquiv : ConvolutionDual R (H ⧸ I) ≃ₐ[R] I.dualAnnihilator R :=
  (AlgEquiv.ofInjective (transposeMk R I) (transposeMk_injective R I)).trans
    (Subalgebra.equivOfEq _ _ (by rw [dualAnnihilator]))

/-- `dualAnnihilatorEquiv` is composition with the projection `H → H ⧸ I`. -/
@[simp]
theorem dualAnnihilatorEquiv_apply_ofConv (φ : ConvolutionDual R (H ⧸ I)) (x : H) :
    (I.dualAnnihilatorEquiv R φ : ConvolutionDual R H).ofConv x =
      φ.ofConv (Ideal.Quotient.mk I x) := by
  rw [dualAnnihilatorEquiv, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    AlgEquiv.ofInjective_apply, transposeMk_apply]

/-- The inverse of `dualAnnihilatorEquiv` descends a functional to the quotient. -/
@[simp]
theorem dualAnnihilatorEquiv_symm_apply_ofConv_mk (φ : I.dualAnnihilator R) (x : H) :
    ((I.dualAnnihilatorEquiv R).symm φ).ofConv (Ideal.Quotient.mk I x) =
      (φ : ConvolutionDual R H).ofConv x := by
  rw [← dualAnnihilatorEquiv_apply_ofConv, AlgEquiv.apply_symm_apply]

variable {I}

/-- For two-sided coideals `I ≤ J` with finite projective quotients, the inclusion of the
annihilator of `J` into the annihilator of `I` is the transpose of the bialgebra homomorphism
`H ⧸ I → H ⧸ J`, so it respects the bialgebra structures of the finite duals. -/
theorem dualAnnihilatorEquiv_map_factorBialgHom {J : Ideal H} [J.IsTwoSided]
    [(J.restrictScalars R).IsCoideal] (hIJ : I ≤ J)
    [Module.Finite R (H ⧸ I)] [Module.Projective R (H ⧸ I)]
    [Module.Finite R (H ⧸ J)] [Module.Projective R (H ⧸ J)] (φ : ConvolutionDual R (H ⧸ J)) :
    I.dualAnnihilatorEquiv R
        (ConvolutionDual.map R (Bialgebra.Quotient.factorBialgHom R hIJ) φ) =
      Subalgebra.inclusion (dualAnnihilator_anti hIJ) (J.dualAnnihilatorEquiv R φ) := by
  refine Subtype.ext (WithConv.ext (LinearMap.ext fun x ↦ ?_))
  simp

end Ideal
