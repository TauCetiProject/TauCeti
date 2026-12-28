/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Functor
public import TauCeti.Algebra.Homology.DG.Twisted.Coefficients

/-!
# Shifted maps of twisted complexes between restricted coefficients

Let `f₁ : A₁ → B₁` and `f₀ : A₀ → B₀` be morphisms of DG algebras, and let `m₁`, `n₁`, `m₀` and `n₀`
be twisting cocycles over `A₁`, `B₁`, `A₀` and `B₀`. Suppose that the twisted complex of `n₁` with
coefficients `M` is identified with that of `m₁` with coefficients in the restriction of scalars
`f₁^* M`, by the identity of the underlying families, and the same for `m₀`, `n₀` and a module `N`.
When `n₁` and `n₀` are the images of `m₁` and `m₀`, such identifications are given by
`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfMapEq`. For a map
`U : f₁^* M ⊗ ⟨Q⟩ ⟶ (K ⊗ ⟨P⟩)⟦s⟧` and a morphism `ψ : K ⟶ f₀^* N` of coefficients, this file
computes the composite

`M ⊗ ⟨Q⟩ ⟶ f₁^* M ⊗ ⟨Q⟩ ⟶ (K ⊗ ⟨P⟩)⟦s⟧ ⟶ (f₀^* N ⊗ ⟨P⟩)⟦s⟧ ⟶ (N ⊗ ⟨P⟩)⟦s⟧`

on the underlying families: if `U` acts by a matrix with entries in `A₁`, the composite acts by the
image of the matrix under `f₁`. When `f₁` is the identity, this agrees with the formula for the
matrix itself.

The Umkehr maps of DG Morse complexes twisted by local systems of rank one have this shape, with
`f₁` and `f₀` the twists of the loop chains by the holonomies.

## Main results

* `TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_restrictScalars_comp_shift_f_apply`: the
  composite on the underlying families.
* `TauCeti.DGAlgHom.eq_of_eq_id_of_apply_eq_smul_sum`: for the identity of `A₁`, the value given
  by this formula is the one given by the untwisted matrix.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uB uA' uB' uM uP

variable {R : Type uR} {A₁ : Type uA} {B₁ : Type uB} {A₀ : Type uA'} {B₀ : Type uB'}
  [CommRing R] [Ring A₁] [Ring B₁] [Ring A₀] [Ring B₀]
  [Algebra R A₁] [Algebra R B₁] [Algebra R A₀] [Algebra R B₀]
  {𝒜₁ : ℤ → Submodule R A₁} {ℬ₁ : ℤ → Submodule R B₁}
  {𝒜₀ : ℤ → Submodule R A₀} {ℬ₀ : ℤ → Submodule R B₀}
  [GradedAlgebra 𝒜₁] [GradedAlgebra ℬ₁] [GradedAlgebra 𝒜₀] [GradedAlgebra ℬ₀]
  {dA₁ : A₁ →ₗ[R] A₁} {dB₁ : B₁ →ₗ[R] B₁} {dA₀ : A₀ →ₗ[R] A₀} {dB₀ : B₀ →ₗ[R] B₀}
  {hA₁ : IsDGAlgebra 𝒜₁ dA₁} {hB₁ : IsDGAlgebra ℬ₁ dB₁}
  {hA₀ : IsDGAlgebra 𝒜₀ dA₀} {hB₀ : IsDGAlgebra ℬ₀ dB₀}
  {P Q : Type uP} {S : Type*} [Fintype P] [Fintype Q] {indP : P → ℤ} {indQ : Q → ℤ}
  {m₁ : TwistingCocycle 𝒜₁ dA₁ Q indQ} {n₁ : TwistingCocycle ℬ₁ dB₁ Q indQ}
  {m₀ : TwistingCocycle 𝒜₀ dA₀ P indP} {n₀ : TwistingCocycle ℬ₀ dB₀ P indP}

namespace TwistingCocycle

/-- **A shifted map between restricted coefficients, read in the original coefficients, on the
underlying families.** Suppose that `J₁` and `J₀` are the identity of the underlying families, that
`U` sends a family `v` of degree `k` to the family whose value at `x` is
`ε • e (Σ_z v (σ z) · ν z x)` for a sign `ε`, and that a linear map `q : N → M` undoes `ψ ∘ e` on
the underlying elements. Then the composite of `J₁`, `U`, `ψ` and `J₀` sends a family `u` of degree
`k` to a family whose value at `x` has the image `ε • Σ_z u (σ z) · f₁ (ν z x)` under `q`. -/
theorem twistedCochainComplexXEquiv_restrictScalars_comp_shift_f_apply [Fintype S]
    (f₁ : DGAlgHom hA₁ hB₁) (f₀ : DGAlgHom hA₀ hB₀)
    {M : DGRightModuleCat.{uR, uB, uM} hB₁} {K : DGRightModuleCat.{uR, uA', uM} hA₀}
    {N : DGRightModuleCat.{uR, uB', uM} hB₀} {s : ℤ}
    (J₁ : n₁.twistedCochainComplex M.differential M.isDGRightModule ⟶
      m₁.twistedCochainComplex ((DGRightModuleCat.restrictScalars f₁).obj M).differential
        ((DGRightModuleCat.restrictScalars f₁).obj M).isDGRightModule)
    (J₀ : m₀.twistedCochainComplex ((DGRightModuleCat.restrictScalars f₀).obj N).differential
        ((DGRightModuleCat.restrictScalars f₀).obj N).isDGRightModule ⟶
      n₀.twistedCochainComplex N.differential N.isDGRightModule)
    (U : m₁.twistedCochainComplex ((DGRightModuleCat.restrictScalars f₁).obj M).differential
        ((DGRightModuleCat.restrictScalars f₁).obj M).isDGRightModule ⟶
      (m₀.twistedCochainComplex K.differential K.isDGRightModule)⟦s⟧)
    (ψ : K ⟶ (DGRightModuleCat.restrictScalars f₀).obj N)
    (σ : S → Q) (ν : S → P → A₁) (e : (DGRightModuleCat.restrictScalars f₁).obj M →ₗ[R] K)
    (q : N →ₗ[R] M) (k : ℤ) (ε : ℤˣ)
    (hJ₁ : ∀ v : (n₁.twistedCochainComplex M.differential M.isDGRightModule).X k,
      (twistedCochainComplexXEquiv m₁.mem_graded m₁.twisting
        ((DGRightModuleCat.restrictScalars f₁).obj M).isDGRightModule k ((J₁.f k).hom v) :
          Q → (DGRightModuleCat.restrictScalars f₁).obj M) =
      fun y ↦ (DGRightModuleCat.restrictScalarsEquiv f₁ M).symm
        ((twistedCochainComplexXEquiv n₁.mem_graded n₁.twisting M.isDGRightModule k v).val y))
    (hJ₀ : ∀ v : (m₀.twistedCochainComplex
        ((DGRightModuleCat.restrictScalars f₀).obj N).differential
        ((DGRightModuleCat.restrictScalars f₀).obj N).isDGRightModule).X (k + s),
      (twistedCochainComplexXEquiv n₀.mem_graded n₀.twisting N.isDGRightModule (k + s)
        ((J₀.f (k + s)).hom v) : P → N) =
      fun x ↦ DGRightModuleCat.restrictScalarsEquiv f₀ N
        ((twistedCochainComplexXEquiv m₀.mem_graded m₀.twisting
          ((DGRightModuleCat.restrictScalars f₀).obj N).isDGRightModule (k + s) v).val x))
    (hU : ∀ v : (m₁.twistedCochainComplex
        ((DGRightModuleCat.restrictScalars f₁).obj M).differential
        ((DGRightModuleCat.restrictScalars f₁).obj M).isDGRightModule).X k,
      (twistedCochainComplexXEquiv m₀.mem_graded m₀.twisting K.isDGRightModule (k + s)
        ((U.f k).hom v) : P → K) =
      ε • fun x ↦ e (∑ z, MulOpposite.op (ν z x) •
        (twistedCochainComplexXEquiv m₁.mem_graded m₁.twisting
          ((DGRightModuleCat.restrictScalars f₁).obj M).isDGRightModule k v :
            Q → (DGRightModuleCat.restrictScalars f₁).obj M) (σ z)))
    (hq : ∀ y, q (DGRightModuleCat.restrictScalarsEquiv f₀ N (ψ (e y))) =
      DGRightModuleCat.restrictScalarsEquiv f₁ M y)
    (u : (n₁.twistedCochainComplex M.differential M.isDGRightModule).X k) (x : P) :
    q ((twistedCochainComplexXEquiv n₀.mem_graded n₀.twisting N.isDGRightModule (k + s)
      (((J₁ ≫ U ≫ (m₀.twistedCochainComplexMap K.isDGRightModule _ ψ ≫ J₀)⟦s⟧').f k).hom
        u)).val x) =
      ε • ∑ z, MulOpposite.op (f₁ (ν z x)) •
        (twistedCochainComplexXEquiv n₁.mem_graded n₁.twisting M.isDGRightModule k u :
          Q → M) (σ z) := by
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    CochainComplex.shiftFunctor_map_f']
  rw [hJ₀, twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply]
  beta_reduce
  rw [Function.comp_apply, hU]
  simp only [Pi.smul_apply, Units.smul_def, map_zsmul, hq, map_sum,
    DGRightModuleCat.restrictScalarsEquiv_smul, MulOpposite.unop_op, hJ₁,
    LinearEquiv.apply_symm_apply]

end TwistingCocycle

namespace DGAlgHom

/-- **The formula for the identity.** If `f` is the identity of `A₁`, an element `v` whose image
under `e` is `ε • Σ_z u z · f (ν z)`, as computed by
`TwistingCocycle.twistedCochainComplexXEquiv_restrictScalars_comp_shift_f_apply`, is the element
`ε • e⁻¹ (Σ_z u' z · ν z)` given by the untwisted matrix, when the families `u` and `u'` agree. -/
theorem eq_of_eq_id_of_apply_eq_smul_sum {T : Type*} [Fintype T] (f : DGAlgHom hA₁ hA₁)
    (hf : f = DGAlgHom.id hA₁) {M : DGRightModuleCat.{uR, uA, uM} hA₁} {V : Type*}
    [AddCommGroup V] [Module R V] (e : V ≃ₗ[R] M) (ε : ℤˣ) (ν : T → A₁) {u u' : T → M} {v w : V}
    (hv : e v = ε • ∑ z, MulOpposite.op (f (ν z)) • u z)
    (hw : w = ε • e.symm (∑ z, MulOpposite.op (ν z) • u' z)) (hu : ∀ z, u z = u' z) : v = w :=
  e.injective <| by
    rw [hv, hw, map_zsmul_unit, e.apply_symm_apply, hf]
    simp only [DGAlgHom.id_apply, hu]

end DGAlgHom

end TauCeti
