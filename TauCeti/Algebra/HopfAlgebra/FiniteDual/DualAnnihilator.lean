/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Algebra.Bialgebra.Quotient
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

/-!
# The annihilator of a coideal in the convolution dual

Let `C` be a coalgebra over a commutative ring `R`. The linear dual of `C` is an algebra for
convolution, and the functionals vanishing on a coideal `I` form a subalgebra
`Submodule.dualAnnihilatorSubalgebra I`. The larger the coideal, the smaller the subalgebra. If
`f : C → D` is a surjective coalgebra homomorphism with kernel `I`, transposing `f` identifies the
convolution dual of `D` with this subalgebra
(`Submodule.dualAnnihilatorSubalgebraEquivOfSurjective`).

The main case is the projection `H → H ⧸ I` from a bialgebra to its quotient by a two-sided ideal
which is a coideal (`Ideal.dualQuotientEquivDualAnnihilator`), for example by a Hopf ideal. When
`H ⧸ I` is finite and projective, its dual is itself a bialgebra
(`TauCeti.ConvolutionDual.instBialgebra`), although the full linear dual of `H` need not be one.
For `I ≤ J`, the inclusion of the annihilator of `J` in the annihilator of `I` is the transpose of
the bialgebra homomorphism `H ⧸ I → H ⧸ J`
(`Ideal.dualQuotientEquivDualAnnihilator_convPrecomp_factorBialgHom`).

## Main definitions

* `Submodule.dualAnnihilatorSubalgebra`: the functionals vanishing on a coideal, as a subalgebra of
  the convolution dual.
* `Submodule.dualAnnihilatorSubalgebraEquivOfSurjective`: the identification with the dual of the
  target of a surjective coalgebra homomorphism whose kernel is the coideal.
* `Ideal.dualQuotientEquivDualAnnihilator`: the identification with the dual of a quotient
  bialgebra.

## References

* M. E. Sweedler, *Hopf Algebras*, W. A. Benjamin, 1969, Chapter 1.
-/

public section

open TauCeti WithConv

universe u v w

namespace Submodule

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- The zero submodule is a coideal. -/
instance isCoideal_bot : (⊥ : Submodule R C).IsCoideal where
  counit_eq_zero x hx := by rw [(mem_bot R).mp hx, map_zero]
  map_mkQ_comul_eq_zero x hx := by rw [(mem_bot R).mp hx, map_zero, map_zero]

/-- **The annihilator of a coideal** `I` in the convolution dual: the subalgebra of the functionals
vanishing on `I` (`Submodule.mem_dualAnnihilatorSubalgebra`). -/
noncomputable def dualAnnihilatorSubalgebra (I : Submodule R C) [I.IsCoideal] :
    Subalgebra R (ConvolutionDual R C) :=
  (Coalgebra.Quotient.mkQCoalgHom I).convPrecomp.range

section Surjective

variable {D : Type w} [AddCommGroup D] [Module R D] [Coalgebra R D]

/-- The range of the transpose of a surjective coalgebra homomorphism consists of the functionals
vanishing on its kernel. -/
private theorem mem_range_convPrecomp_iff {f : C →ₗc[R] D} (hf : Function.Surjective f)
    {φ : ConvolutionDual R C} :
    φ ∈ (f.convPrecomp (A := R)).range ↔
      φ.ofConv ∈ (LinearMap.ker (f : C →ₗ[R] D)).dualAnnihilator := by
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective (f : C →ₗ[R] D) hf,
    AlgHom.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ.ofConv, by ext; simp⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨toConv ψ, ?_⟩
    ext x
    simp [← hψ]

variable {I J : Submodule R C} [I.IsCoideal] [J.IsCoideal]

/-- The members of `I.dualAnnihilatorSubalgebra` are the functionals vanishing on `I`. -/
@[simp]
theorem mem_dualAnnihilatorSubalgebra {φ : ConvolutionDual R C} :
    φ ∈ I.dualAnnihilatorSubalgebra ↔ ∀ x ∈ I, φ.ofConv x = 0 := by
  rw [dualAnnihilatorSubalgebra, mem_range_convPrecomp_iff (Quotient.mk_surjective I),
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

/-- **The annihilator of a coideal is the dual of the quotient**: transposition of a surjective
coalgebra homomorphism `f : C → D` with kernel `I` is an isomorphism from the convolution dual of
`D` onto the functionals on `C` vanishing on `I`. -/
noncomputable def dualAnnihilatorSubalgebraEquivOfSurjective (f : C →ₗc[R] D)
    (hf : Function.Surjective f) (hI : LinearMap.ker (f : C →ₗ[R] D) = I) :
    ConvolutionDual R D ≃ₐ[R] I.dualAnnihilatorSubalgebra :=
  (AlgEquiv.ofInjective f.convPrecomp (CoalgHom.convPrecomp_injective hf)).trans
    (Subalgebra.equivOfEq _ _ (by
      ext φ
      rw [mem_range_convPrecomp_iff hf, hI, mem_dualAnnihilator, mem_dualAnnihilatorSubalgebra]))

/-- `dualAnnihilatorSubalgebraEquivOfSurjective` is composition with `f`. -/
@[simp]
theorem dualAnnihilatorSubalgebraEquivOfSurjective_apply_ofConv (f : C →ₗc[R] D)
    (hf : Function.Surjective f) (hI : LinearMap.ker (f : C →ₗ[R] D) = I)
    (φ : ConvolutionDual R D) (x : C) :
    (dualAnnihilatorSubalgebraEquivOfSurjective f hf hI φ : ConvolutionDual R C).ofConv x =
      φ.ofConv (f x) := by
  rw [dualAnnihilatorSubalgebraEquivOfSurjective, AlgEquiv.trans_apply,
    Subalgebra.equivOfEq_apply, AlgEquiv.ofInjective_apply]
  simp

/-- The inverse of `dualAnnihilatorSubalgebraEquivOfSurjective` descends a functional along `f`. -/
@[simp]
theorem dualAnnihilatorSubalgebraEquivOfSurjective_symm_apply_ofConv (f : C →ₗc[R] D)
    (hf : Function.Surjective f) (hI : LinearMap.ker (f : C →ₗ[R] D) = I)
    (φ : I.dualAnnihilatorSubalgebra) (x : C) :
    ((dualAnnihilatorSubalgebraEquivOfSurjective f hf hI).symm φ).ofConv (f x) =
      (φ : ConvolutionDual R C).ofConv x := by
  rw [← dualAnnihilatorSubalgebraEquivOfSurjective_apply_ofConv f hf hI,
    AlgEquiv.apply_symm_apply]

/-- For coideals `I ≤ J`, the kernels of surjective coalgebra homomorphisms `f : C → D` and
`q ∘ f : C → E`, the inclusion of the annihilator of `J` into the annihilator of `I` is the
transpose of `q : D → E`. -/
theorem dualAnnihilatorSubalgebraEquivOfSurjective_convPrecomp {E : Type*} [AddCommGroup E]
    [Module R E] [Coalgebra R E] (hIJ : I ≤ J) (f : C →ₗc[R] D) (hf : Function.Surjective f)
    (hI : LinearMap.ker (f : C →ₗ[R] D) = I) (q : D →ₗc[R] E)
    (hq : Function.Surjective (q.comp f))
    (hJ : LinearMap.ker (q.comp f : C →ₗ[R] E) = J) (φ : ConvolutionDual R E) :
    dualAnnihilatorSubalgebraEquivOfSurjective f hf hI (q.convPrecomp φ) =
      Subalgebra.inclusion (dualAnnihilatorSubalgebra_anti hIJ)
        (dualAnnihilatorSubalgebraEquivOfSurjective (q.comp f) hq hJ φ) := by
  refine Subtype.ext (WithConv.ext (LinearMap.ext fun x ↦ ?_))
  simp

end Surjective

end Submodule

namespace Ideal

variable (R : Type u) {H : Type v} [CommRing R] [Ring H] [Bialgebra R H]
variable (I : Ideal H) [I.IsTwoSided] [(I.restrictScalars R).IsCoideal]

/-- **The dual of a quotient bialgebra**: transposition of `H → H ⧸ I` is an isomorphism from the
convolution dual of `H ⧸ I` onto the functionals on `H` vanishing on `I`. -/
noncomputable def dualQuotientEquivDualAnnihilator :
    ConvolutionDual R (H ⧸ I) ≃ₐ[R] (I.restrictScalars R).dualAnnihilatorSubalgebra :=
  Submodule.dualAnnihilatorSubalgebraEquivOfSurjective
    (Bialgebra.Quotient.mkBialgHom (R := R) I).toCoalgHom
    (Bialgebra.Quotient.mkBialgHom_surjective (R := R) I)
    (by ext x; simp [Ideal.Quotient.eq_zero_iff_mem])

/-- `dualQuotientEquivDualAnnihilator` is composition with the projection `H → H ⧸ I`. -/
@[simp]
theorem dualQuotientEquivDualAnnihilator_apply_ofConv (φ : ConvolutionDual R (H ⧸ I)) (x : H) :
    (I.dualQuotientEquivDualAnnihilator R φ : ConvolutionDual R H).ofConv x =
      φ.ofConv (Ideal.Quotient.mk I x) := by
  simp [dualQuotientEquivDualAnnihilator]

/-- The inverse of `dualQuotientEquivDualAnnihilator` descends a functional to the quotient. -/
@[simp]
theorem dualQuotientEquivDualAnnihilator_symm_apply_ofConv_mk
    (φ : (I.restrictScalars R).dualAnnihilatorSubalgebra) (x : H) :
    ((I.dualQuotientEquivDualAnnihilator R).symm φ).ofConv (Ideal.Quotient.mk I x) =
      (φ : ConvolutionDual R H).ofConv x := by
  rw [← dualQuotientEquivDualAnnihilator_apply_ofConv, AlgEquiv.apply_symm_apply]

variable {I}

/-- For two-sided coideals `I ≤ J`, the inclusion of the annihilator of `J` into the annihilator of
`I` is the transpose of the bialgebra homomorphism `H ⧸ I → H ⧸ J`. -/
theorem dualQuotientEquivDualAnnihilator_convPrecomp_factorBialgHom {J : Ideal H} [J.IsTwoSided]
    [(J.restrictScalars R).IsCoideal] (hIJ : I ≤ J) (φ : ConvolutionDual R (H ⧸ J)) :
    I.dualQuotientEquivDualAnnihilator R
        ((Bialgebra.Quotient.factorBialgHom R hIJ).toCoalgHom.convPrecomp φ) =
      Subalgebra.inclusion
        (Submodule.dualAnnihilatorSubalgebra_anti (Submodule.restrictScalars_mono R hIJ))
        (J.dualQuotientEquivDualAnnihilator R φ) := by
  refine Subtype.ext (WithConv.ext (LinearMap.ext fun x ↦ ?_))
  simp

end Ideal
