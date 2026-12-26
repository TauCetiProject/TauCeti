/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Character

/-!
# Weight spaces of duals

Let `π : C → R[X]` be a bialgebra morphism out of a Hopf algebra, so that corestriction along `π`
restricts a representation of the group with coordinate Hopf algebra `C` to the diagonalizable
group `D(X)`. This file shows that the dual representation has the inverse weights: when `X` is a
group, the `x`-weight space of the dual of a finite projective comodule `V` is the dual of the
`x⁻¹`-weight space of `V`. For a torus, whose characters are written additively, the weights of
the dual are the negatives of the weights of `V`, with the same multiplicities.

The first section is linear algebra of the weight decomposition and involves no dual comodule.
For a comodule `V` over a coalgebra and a coalgebra morphism `π` to `R[X]`, a functional `φ` on
`V` vanishes on the weight spaces of all weights other than `x` exactly when `π` maps each matrix
coefficient `c(φ, v)` to `φ v • x`, and restriction identifies the module of these functionals
with the dual of the `x`-weight space. The weight spaces of the dual comodule, and those of the
contravariant dual (`TauCeti.DiagonalizableGroup.weightSpaceContravariantDualEquiv`), are modules
of functionals of this kind.

For comodules over `R[X]` itself, that is, for representations of `D(X)`, the weights of the dual
are described by `TauCeti.Comodule.mem_weightSpace_dual_iff`. Restriction of representations
along a group homomorphism commutes with duals (`TauCeti.Comodule.corestrict_dual`), which
carries that description over to the weight spaces defined by `π`.

## Main results

* `TauCeti.DiagonalizableGroup.forall_map_matrixCoefficient_eq_smul_single_iff`: a functional
  vanishes on all weight spaces other than the `x`-weight space if and only if `π` maps its
  matrix coefficients to multiples of `x`.
* `TauCeti.DiagonalizableGroup.bijective_domRestrict_dualMap_subtype_weightSpace`: restriction to
  the `x`-weight space is bijective on the functionals that vanish on the other weight spaces.
* `TauCeti.DiagonalizableGroup.eq_bot_iff_weightSpace_eq_bot`: on a projective module, there is
  a nonzero such functional if and only if the `x`-weight space is nonzero.
* `TauCeti.DiagonalizableGroup.eq_top_of_weightSpace_eq_top`: if every vector has weight `x`, then
  every functional is such a functional.
* `TauCeti.DiagonalizableGroup.apply_eq_zero_of_mem_weightSpace_dual`: on a finite projective
  comodule over a Hopf algebra, a functional of weight `x` for the dual coaction vanishes on every
  vector of weight `y` with `x * y ≠ 1`. Here `X` is only a commutative monoid.
* `TauCeti.DiagonalizableGroup.mem_weightSpace_dual_iff`: when `X` is a group, a functional has
  weight `x` in the dual if and only if it vanishes on the weight spaces of all weights other
  than `x⁻¹`.
* `Module.Basis.dualBasis_mem_diagonalizableGroupWeightSpace`: the dual of a basis of weight
  vectors consists of weight vectors, with the inverse weights.
* `TauCeti.DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff_dual`: when `X`
  is a group, the projection of the dual onto its `x`-weight space is the transpose of the
  projection of `V` onto its `x⁻¹`-weight space.
* `TauCeti.DiagonalizableGroup.weightSpaceDualEquiv`: restriction of functionals identifies the
  `x`-weight space of the dual with the dual of the `x⁻¹`-weight space.
* `TauCeti.DiagonalizableGroup.weightSpace_dual_eq_bot_iff`: the weights of the dual are the
  inverses of the weights.
* `TauCeti.DiagonalizableGroup.finrank_weightSpace_dual`: over a field, the multiplicity of `x`
  in the dual is the multiplicity of `x⁻¹`.
* `TauCeti.DiagonalizableGroup.formalCharacter_dual`: over a field, the formal character of the
  dual is the formal character with every weight inverted.
* `TauCeti.DiagonalizableGroup.weightSpace_dual_inv_eq_top`: the dual of a comodule on which
  `D(X)` acts through the character `x` is acted on through `x⁻¹`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §2.11.
-/

public section

open scoped TensorProduct
open WithConv

namespace TauCeti.DiagonalizableGroup

/-! ### Functionals vanishing off one weight space -/

section Functional

variable {R : Type*} [CommSemiring R] {X : Type*}
variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]
variable (π : C →ₗc[R] MonoidAlgebra R X)

/-- A functional `φ` vanishes on every vector whose weight is different from `x` if and only if
`π` maps each matrix coefficient `c(φ, v)` to `φ v • x`. -/
theorem forall_map_matrixCoefficient_eq_smul_single_iff {x : X} {φ : Module.Dual R V} :
    (∀ v, π (Comodule.matrixCoefficient (R := R) (C := C) φ v) =
        φ v • MonoidAlgebra.single x 1) ↔
      ∀ y, y ≠ x → ∀ v ∈ weightSpace V π y, φ v = 0 := by
  classical
  refine ⟨fun h y hy v hv ↦ ?_, fun h v ↦ ?_⟩
  · have hv' := (map_matrixCoefficient_of_mem_weightSpace π hv φ).symm.trans (h v)
    rw [MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one] at hv'
    by_contra h₀
    exact hy ((MonoidAlgebra.single_left_inj h₀).mp hv')
  · have hv : v ∈ ⨆ y, weightSpace V π y := by
      rw [(isInternal_weightSpace V π).submodule_iSup_eq_top]
      trivial
    refine Submodule.iSup_induction (weightSpace V π)
      (motive := fun v ↦ π (Comodule.matrixCoefficient (R := R) (C := C) φ v) =
        φ v • MonoidAlgebra.single x 1) hv
      (fun y v hv ↦ ?_) (by simp [Comodule.matrixCoefficient_def]) (fun v w hv hw ↦ ?_)
    · rw [map_matrixCoefficient_of_mem_weightSpace π hv]
      rcases eq_or_ne y x with rfl | hy
      · rfl
      · rw [h y hy v hv, zero_smul, zero_smul]
    · rw [Comodule.matrixCoefficient_add, map_add, map_add, add_smul, hv, hw]

/-- A functional `φ` whose matrix coefficients `π` maps to multiples of `x` factors through the
projection onto the `x`-weight space. -/
theorem apply_weightProj_of_forall_map_matrixCoefficient_eq {x : X} {φ : Module.Dual R V}
    (h : ∀ v, π (Comodule.matrixCoefficient (R := R) (C := C) φ v) =
      φ v • MonoidAlgebra.single x 1) (v : V) :
    letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π
    φ (Comodule.weightProj R X V x v) = φ v := by
  rw [← coactComponent_monoidCoeff_comp, ← LinearMap.apply_matrixCoefficient,
    LinearMap.comp_apply, CoalgHom.coe_toLinearMap, h v]
  simp

/-- **Restriction to a weight space.** Let `N` be the module of the functionals that vanish on
every vector whose weight is different from `x`. Restricting the functionals in `N` to the
`x`-weight space is a bijection from `N` onto the dual of the `x`-weight space. -/
theorem bijective_domRestrict_dualMap_subtype_weightSpace {x : X}
    {N : Submodule R (Module.Dual R V)}
    (hN : ∀ φ, φ ∈ N ↔ ∀ y, y ≠ x → ∀ v ∈ weightSpace V π y, φ v = 0) :
    Function.Bijective ((weightSpace V π x).subtype.dualMap.domRestrict N) := by
  let _ : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π
  have hmem (v : V) : Comodule.weightProj R X V x v ∈ weightSpace V π x :=
    weightSpace_eq_comoduleWeightSpace V π x ▸ Comodule.weightProj_mem_weightSpace x v
  have hcomodule (y : X) : weightSpace V π y = Comodule.weightSpace R X V y :=
    weightSpace_eq_comoduleWeightSpace V π y
  have hproj (φ : N) (v : V) : (φ : Module.Dual R V) (Comodule.weightProj R X V x v) =
      (φ : Module.Dual R V) v :=
    apply_weightProj_of_forall_map_matrixCoefficient_eq π
      ((forall_map_matrixCoefficient_eq_smul_single_iff π).mpr ((hN φ).mp φ.property)) v
  refine ⟨fun φ ψ hφψ ↦ Subtype.ext (LinearMap.ext fun v ↦ ?_), fun χ ↦ ?_⟩
  · rw [← hproj φ v, ← hproj ψ v]
    exact LinearMap.congr_fun hφψ ⟨Comodule.weightProj R X V x v, hmem v⟩
  · refine ⟨⟨χ ∘ₗ (Comodule.weightProj R X V x).codRestrict (weightSpace V π x) hmem,
      (hN _).mpr fun y hy v hv ↦ ?_⟩, LinearMap.ext fun v ↦ ?_⟩
    · rw [LinearMap.comp_apply, ← map_zero χ]
      exact congrArg χ (Subtype.ext
        (Comodule.weightProj_of_mem_of_ne hy.symm (hcomodule y ▸ hv)))
    · exact congrArg χ (Subtype.ext
        (Comodule.weightProj_of_mem (hcomodule x ▸ v.property)))

/-- Let `N` be the module of the functionals that vanish on every vector whose weight is different
from `x`. On a projective module, `N` is zero if and only if the `x`-weight space is zero. -/
theorem eq_bot_iff_weightSpace_eq_bot [Module.Projective R V] {x : X}
    {N : Submodule R (Module.Dual R V)}
    (hN : ∀ φ, φ ∈ N ↔ ∀ y, y ≠ x → ∀ v ∈ weightSpace V π y, φ v = 0) :
    N = ⊥ ↔ weightSpace V π x = ⊥ := by
  have hbij := bijective_domRestrict_dualMap_subtype_weightSpace π hN
  refine ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun v hv ↦
    (Module.forall_dual_apply_eq_zero_iff R v).mp fun f ↦ ?_,
    fun h ↦ (Submodule.eq_bot_iff _).mpr fun φ hφ ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := hbij.2 ((weightSpace V π x).subtype.dualMap f)
    have hφ₀ : (φ : Module.Dual R V) = 0 := (Submodule.mem_bot R).mp (h ▸ φ.property)
    have hv' := LinearMap.congr_fun hφ ⟨v, hv⟩
    rw [LinearMap.domRestrict_apply, LinearMap.dualMap_apply, hφ₀] at hv'
    exact hv'.symm
  · refine congrArg Subtype.val (hbij.1 (a₁ := ⟨φ, hφ⟩) (a₂ := 0) (LinearMap.ext fun v ↦ ?_))
    have hv : (v : V) = 0 := (Submodule.mem_bot R).mp (h ▸ v.property)
    rw [LinearMap.domRestrict_apply, LinearMap.dualMap_apply, map_zero, Submodule.subtype_apply,
      hv, map_zero, LinearMap.zero_apply]

/-- Let `N` be the module of the functionals that vanish on every vector whose weight is different
from `x`. If every vector has weight `x`, then `N` contains every functional. -/
theorem eq_top_of_weightSpace_eq_top {x : X} {N : Submodule R (Module.Dual R V)}
    (hN : ∀ φ, φ ∈ N ↔ ∀ y, y ≠ x → ∀ v ∈ weightSpace V π y, φ v = 0)
    (h : weightSpace V π x = ⊤) : N = ⊤ := by
  refine eq_top_iff.mpr fun φ _ ↦ (hN φ).mpr fun y hy v hv ↦ ?_
  rw [weightSpace_eq_bot_of_eq_top h hy, Submodule.mem_bot] at hv
  rw [hv, map_zero]

end Functional

/-! ### The dual comodule -/

attribute [local instance] Comodule.dual

section Monoid

variable {R : Type*} [CommSemiring R] {X : Type*} [CommMonoid X]
variable {C : Type*} [Semiring C] [HopfAlgebra R C]
variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V] [Module.Finite R V]
  [Module.Projective R V]

/-- **Weights negate in the dual.** For a bialgebra morphism `π : C → R[X]` out of a Hopf
algebra, a functional `φ` of weight `x` for the dual coaction on a finite projective comodule `V`
vanishes on every vector `v` of weight `y` with `x * y ≠ 1`. -/
theorem apply_eq_zero_of_mem_weightSpace_dual (π : C →ₐc[R] MonoidAlgebra R X) {x y : X}
    {φ : Module.Dual R V} {v : V}
    (hφ : φ ∈ weightSpace (Module.Dual R V) π.toCoalgHom x)
    (hv : v ∈ weightSpace V π.toCoalgHom y) (hxy : x * y ≠ 1) :
    φ v = 0 := by
  have h := TauCeti.Comodule.baseChangeEvaluation_dual_endOfPoint_invariant (R := R) (H := C)
    (M := V) (A := MonoidAlgebra R X) (toConv (π : C →ₐ[R] MonoidAlgebra R X))
    (1 ⊗ₜ[R] φ) (1 ⊗ₜ[R] v)
  rw [ofConv_toConv, ← AlgHom.id_comp (π : C →ₐ[R] MonoidAlgebra R X)] at h
  rw [endOfPoint_tmul_of_mem_weightSpace _ π (AlgHom.id R (MonoidAlgebra R X)) 1 hφ,
    endOfPoint_tmul_of_mem_weightSpace _ π (AlgHom.id R (MonoidAlgebra R X)) 1 hv] at h
  simp only [TauCeti.Module.Dual.baseChangeEvaluation_tmul, AlgHom.coe_id, id_eq, one_mul,
    MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
    MonoidAlgebra.single_mul_single, mul_one] at h
  by_contra h₀
  exact hxy ((MonoidAlgebra.single_left_inj h₀).mp h)

end Monoid

section Group

variable {R : Type*} [CommSemiring R] {X : Type*} [Group X]
variable {C : Type*} [Semiring C] [HopfAlgebra R C]
variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V] [Module.Finite R V]
  [Module.Projective R V]
variable (π : C →ₐc[R] MonoidAlgebra R X)

/-- **The dual has the inverse weights.** A functional has weight `x` in the dual of `V` if and
only if it vanishes on every vector of `V` whose weight is different from `x⁻¹`. -/
theorem mem_weightSpace_dual_iff {x : X} {φ : Module.Dual R V} :
    φ ∈ weightSpace (Module.Dual R V) π.toCoalgHom x ↔
      ∀ y, y ≠ x⁻¹ → ∀ v ∈ weightSpace V π.toCoalgHom y, φ v = 0 := by
  let _ : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π.toCoalgHom
  -- Corestriction along `π` commutes with duals, so this is the statement for the comodule over
  -- `R[X]` obtained by corestricting `V`.
  simp_rw [weightSpace_eq_comoduleWeightSpace]
  rw [Comodule.corestrict_dual]
  exact Comodule.mem_weightSpace_dual_iff

/-- **The dual of a basis of weight vectors is a basis of weight vectors**, with the inverse
weights. -/
theorem _root_.Module.Basis.dualBasis_mem_diagonalizableGroupWeightSpace {ι : Type*} [Finite ι]
    [DecidableEq ι] (b : Module.Basis ι R V) {wt : ι → X}
    (hb : ∀ i, b i ∈ weightSpace V π.toCoalgHom (wt i)) (i : ι) :
    b.dualBasis i ∈ weightSpace (Module.Dual R V) π.toCoalgHom (wt i)⁻¹ := by
  let _ : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π.toCoalgHom
  simp_rw [weightSpace_eq_comoduleWeightSpace] at hb ⊢
  rw [Comodule.corestrict_dual]
  exact b.dualBasis_mem_comoduleWeightSpace wt hb i

variable (V) in
/-- **Weight projections of the dual are transposes.** For a finite projective comodule `V` over a
Hopf algebra, the projection of the dual of `V` onto its `x`-weight space is the transpose of the
projection of `V` onto its `x⁻¹`-weight space. Both projections are written as convolution by the
pullback along `π` of a coefficient functional.

The equality of maps is the `simp` lemma here, because `TauCeti.Comodule.convolutionAction_apply`
already rewrites a convolution evaluated at a functional. -/
@[simp]
theorem convolutionAction_convPrecomp_monoidCoeff_dual (x : X) :
    Comodule.convolutionAction (M := Module.Dual R V)
        (π.toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff R X x))) =
      (Comodule.convolutionAction (M := V)
        (π.toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff R X x⁻¹)))).dualMap := by
  let _ : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π.toCoalgHom
  rw [convolutionAction_convPrecomp_monoidCoeff, convolutionAction_convPrecomp_monoidCoeff,
    Comodule.corestrict_dual, Comodule.weightProj_dual]

/-- **The dual has the inverse weight spaces.** Restricting functionals to the `x⁻¹`-weight space
of `V` identifies the `x`-weight space of the dual of `V` with the dual of the `x⁻¹`-weight space
of `V`. -/
noncomputable def weightSpaceDualEquiv (x : X) :
    weightSpace (Module.Dual R V) π.toCoalgHom x ≃ₗ[R]
      Module.Dual R (weightSpace V π.toCoalgHom x⁻¹) :=
  LinearEquiv.ofBijective
    ((weightSpace V π.toCoalgHom x⁻¹).subtype.dualMap.domRestrict
      (weightSpace (Module.Dual R V) π.toCoalgHom x))
    (bijective_domRestrict_dualMap_subtype_weightSpace π.toCoalgHom
      fun _ ↦ mem_weightSpace_dual_iff π)

/-- Under `TauCeti.DiagonalizableGroup.weightSpaceDualEquiv`, a functional of weight `x` in the
dual corresponds to its restriction to the `x⁻¹`-weight space. -/
@[simp]
theorem weightSpaceDualEquiv_apply (x : X)
    (φ : weightSpace (Module.Dual R V) π.toCoalgHom x) (v : weightSpace V π.toCoalgHom x⁻¹) :
    weightSpaceDualEquiv π x φ v = (φ : Module.Dual R V) (v : V) :=
  (rfl)

/-- The inverse of `TauCeti.DiagonalizableGroup.weightSpaceDualEquiv` extends a functional on the
`x⁻¹`-weight space of `V` to `V` by composing it with the projection onto the `x⁻¹`-weight
space. -/
@[simp]
theorem coe_weightSpaceDualEquiv_symm_apply (x : X)
    (χ : Module.Dual R (weightSpace V π.toCoalgHom x⁻¹)) (v : V) :
    letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π.toCoalgHom
    ((weightSpaceDualEquiv π x).symm χ : Module.Dual R V) v =
      χ ⟨Comodule.weightProj R X V x⁻¹ v,
        (weightSpace_eq_comoduleWeightSpace V π.toCoalgHom x⁻¹).ge
          (Comodule.weightProj_mem_weightSpace x⁻¹ v)⟩ := by
  rw [← apply_weightProj_of_forall_map_matrixCoefficient_eq π.toCoalgHom
    ((forall_map_matrixCoefficient_eq_smul_single_iff π.toCoalgHom).mpr
      ((mem_weightSpace_dual_iff π).mp ((weightSpaceDualEquiv π x).symm χ).property)) v]
  exact LinearMap.congr_fun ((weightSpaceDualEquiv π x).apply_symm_apply χ) ⟨_, _⟩

/-- **The weights of the dual are the inverses of the weights.** The `x`-weight space of the dual
of `V` is zero if and only if the `x⁻¹`-weight space of `V` is zero. -/
theorem weightSpace_dual_eq_bot_iff {x : X} :
    weightSpace (Module.Dual R V) π.toCoalgHom x = ⊥ ↔ weightSpace V π.toCoalgHom x⁻¹ = ⊥ :=
  eq_bot_iff_weightSpace_eq_bot π.toCoalgHom fun _ ↦ mem_weightSpace_dual_iff π

/-- **The dual of a character is the inverse character.** If every vector of `V` has weight `x`,
then every functional in the dual of `V` has weight `x⁻¹`. -/
theorem weightSpace_dual_inv_eq_top {x : X} (h : weightSpace V π.toCoalgHom x = ⊤) :
    weightSpace (Module.Dual R V) π.toCoalgHom x⁻¹ = ⊤ :=
  eq_top_of_weightSpace_eq_top π.toCoalgHom
    (fun _ ↦ (mem_weightSpace_dual_iff π).trans (by rw [inv_inv])) h

end Group

section Field

variable {k : Type*} [Field k] {X : Type*} [Group X]
variable {C : Type*} [Semiring C] [HopfAlgebra k C]
variable {V : Type*} [AddCommGroup V] [Module k V] [Comodule k C V] [FiniteDimensional k V]

/-- **Duality inverts weight multiplicities.** Over a field, the `x`-weight space of the dual of a
finite-dimensional comodule `V` has the dimension of the `x⁻¹`-weight space of `V`. -/
theorem finrank_weightSpace_dual (π : C →ₐc[k] MonoidAlgebra k X) (x : X) :
    Module.finrank k (weightSpace (Module.Dual k V) π.toCoalgHom x) =
      Module.finrank k (weightSpace V π.toCoalgHom x⁻¹) :=
  (weightSpaceDualEquiv π x).finrank_eq.trans Subspace.dual_finrank_eq

/-- **Duality inverts the formal character.** Over a field, let `V` be a finite-dimensional
comodule over a Hopf algebra `C` and `π : C → k[X]` a bialgebra morphism. The formal character of
the dual of `V`, restricted along `π`, is the formal character of `V`, restricted along `π`, with
every weight replaced by its inverse. -/
theorem formalCharacter_dual (π : C →ₐc[k] MonoidAlgebra k X) :
    letI : Comodule k (MonoidAlgebra k X) V := Comodule.Corestrict π.toCoalgHom
    letI : Comodule k (MonoidAlgebra k X) (Module.Dual k V) :=
      Comodule.Corestrict (M := Module.Dual k V) π.toCoalgHom
    Comodule.formalCharacter k X (Module.Dual k V) =
      MonoidAlgebra.mapDomain (fun x : X ↦ x⁻¹) (Comodule.formalCharacter k X V) := by
  let _ : Comodule k (MonoidAlgebra k X) V := Comodule.Corestrict π.toCoalgHom
  rw [Comodule.corestrict_dual]
  exact Comodule.formalCharacter_dual

end Field

end TauCeti.DiagonalizableGroup
