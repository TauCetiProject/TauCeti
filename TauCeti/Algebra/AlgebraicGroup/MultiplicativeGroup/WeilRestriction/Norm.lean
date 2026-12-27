/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Cocharacter.Basic
public import TauCeti.Algebra.AlgebraicGroup.NormTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic

/-!
# The relative norm between Weil restrictions of the multiplicative group

Let `C/B/A` be a tower of commutative rings, with `B` and `C` finite projective over `A` and `C`
finite free over `B`. The norm of `C` over `B` is a homomorphism of groups over `A`

`N_{C/B} : Res_{C/A} 𝔾ₘ → Res_{B/A} 𝔾ₘ`.

It is the Weil restriction along `B/A` of the norm morphism `Res_{C/B} 𝔾ₘ → 𝔾ₘ` over `B`. On points
over an `A`-algebra `T` it is the algebra norm `(C ⊗[A] T)ˣ → (B ⊗[A] T)ˣ`, and on rational points
it is the norm `Cˣ → Bˣ`.

Over a field `L` that splits `C`, the character `χ_ρ` of `Res_{B/A} 𝔾ₘ` attached to `ρ : B →ₐ[A] L`
pulls back to the product of the characters `χ_τ` over the extensions `τ : C →ₐ[A] L` of `ρ`.
Dually, `N_{C/B}` sends the cocharacter `λ_τ` of `Res_{C/A} 𝔾ₘ` to `λ_{τ|B}`.

Groups are given by their coordinate algebras, so `N_{C/B}` is a bialgebra map from the coordinate
algebra of `Res_{B/A} 𝔾ₘ` to that of `Res_{C/A} 𝔾ₘ`.

## Main definitions

* `TauCeti.Algebra.WeilRestriction.multiplicativeGroupNorm A B C`: the homomorphism `N_{C/B}`.

## Main results

* `TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints_mapDomain_multiplicativeGroupNorm`: on
  points, `N_{C/B}` is the algebra norm of `C ⊗[A] T` over `B ⊗[A] T`.
* `TauCeti.Algebra.WeilRestriction.unitsPointsHom_multiplicativeGroupNorm_comp`: on rational points,
  `N_{C/B}` is the norm `Cˣ → Bˣ`.
* `TauCeti.Algebra.WeilRestriction.multiplicativeGroupNorm_comp_multiplicativeGroupNorm`:
  transitivity in a tower `D/C/B/A`.
* `TauCeti.Algebra.WeilRestriction.map_multiplicativeGroupNorm_multiplicativeGroupCharacter` and
  `TauCeti.Algebra.WeilRestriction.multiplicativeGroupCocharacter_comp_map_multiplicativeGroupNorm`:
  the effect of `N_{C/B}` on characters and on cocharacters.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i and Chapter 12.
-/

public section

open WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
  [Algebra A C] [IsScalarTower A B C] [Module.Finite A B] [Module.Projective A B]
  [Module.Finite B C] [Module.Free B C] [Module.Finite A C] [Module.Projective A C]

/-- **The relative norm `N_{C/B} : Res_{C/A} 𝔾ₘ → Res_{B/A} 𝔾ₘ`** of a tower `C/B/A`, as a
homomorphism of groups over `A`. It is the Weil restriction along `B/A` of the norm morphism
`Res_{C/B} 𝔾ₘ → 𝔾ₘ`. -/
noncomputable def multiplicativeGroupNorm :
    WeilRestriction A B B[T;T⁻¹] →ₐc[A] WeilRestriction A C C[T;T⁻¹] :=
  (compBialgEquiv A B C C[T;T⁻¹]).toBialgHom.comp (mapBialgHom A B (NormTorus.normBialgHom B C))

/-- The relative norm is the identification `Res_{C/A} 𝔾ₘ = Res_{B/A} Res_{C/B} 𝔾ₘ` followed by the
Weil restriction of the norm morphism `Res_{C/B} 𝔾ₘ → 𝔾ₘ`. -/
theorem multiplicativeGroupNorm_eq_comp :
    multiplicativeGroupNorm A B C = (compBialgEquiv A B C C[T;T⁻¹]).toBialgHom.comp
      (mapBialgHom A B (NormTorus.normBialgHom B C)) :=
  (rfl)

variable {A B C}

/-! ### Points -/

section Points

variable {T : Type*} [CommRing T] [Algebra A T]

/-- On points, `N_{C/B}` is the norm morphism of `C` over `B` on points in `B ⊗[A] T`, through
`C ⊗[A] T ≃ C ⊗[B] (B ⊗[A] T)`. -/
private theorem multiplicativeGroupPoints_mapDomain_multiplicativeGroupNorm_eq_norm
    (x : WithConv (WeilRestriction A C C[T;T⁻¹] →ₐ[A] T)) :
    multiplicativeGroupPoints A B T (BialgHom.mapDomain (multiplicativeGroupNorm A B C) x) =
      NormTorus.norm B C (B ⊗[A] T)
        (Units.map (Algebra.TensorProduct.cancelBaseChange A B C C T).symm.toMulEquiv.toMonoidHom
          (multiplicativeGroupPoints A C T x)) := by
  rw [multiplicativeGroupNorm, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    multiplicativeGroupPoints_eq_pointsMulEquiv, pointsMulEquiv_mapDomain_mapBialgHom,
    NormTorus.pointsMulEquiv_mapDomain_normBialgHom]
  congr 1
  rw [multiplicativeGroupPoints_eq_pointsMulEquiv, multiplicativeGroupPoints_eq_pointsMulEquiv,
    ← pointsMulEquiv_mapDomain_compBialgEquiv (B := B) x]
  ext
  simp

attribute [local instance] baseChangeTensorAlgebra in
/-- **The relative norm on points.** On points over an `A`-algebra `T`, the homomorphism `N_{C/B}`
is the algebra norm of `C ⊗[A] T` over `B ⊗[A] T`. -/
theorem multiplicativeGroupPoints_mapDomain_multiplicativeGroupNorm
    (x : WithConv (WeilRestriction A C C[T;T⁻¹] →ₐ[A] T)) :
    multiplicativeGroupPoints A B T (BialgHom.mapDomain (multiplicativeGroupNorm A B C) x) =
      Algebra.normUnits (B ⊗[A] T) (multiplicativeGroupPoints A C T x) := by
  rw [multiplicativeGroupPoints_mapDomain_multiplicativeGroupNorm_eq_norm,
    NormTorus.norm_unitsMap_cancelBaseChange_symm]

/-- **The relative norm on rational points.** Let `f : Res_{B/A} 𝔾ₘ → G` be a homomorphism over `A`.
On rational points, `f ∘ N_{C/B}` is the norm `Cˣ → Bˣ` followed by `f`. -/
@[simp]
theorem unitsPointsHom_multiplicativeGroupNorm_comp {H : Type*} [Semiring H] [Bialgebra A H]
    (f : H →ₐc[A] WeilRestriction A B B[T;T⁻¹]) (c : Cˣ) :
    unitsPointsHom ((multiplicativeGroupNorm A B C).comp f) c =
      unitsPointsHom f (Algebra.normUnits B c) := by
  rw [unitsPointsHom_apply, unitsPointsHom_apply, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  congr 1
  apply (multiplicativeGroupPoints A B A).injective
  rw [multiplicativeGroupPoints_mapDomain_multiplicativeGroupNorm_eq_norm,
    MultiplicativeGroup.pointsMulEquiv_symm_apply, MultiplicativeGroup.pointsMulEquiv_symm_apply,
    multiplicativeGroupPoints_basePointsMulEquiv_symm,
    multiplicativeGroupPoints_basePointsMulEquiv_symm]
  refine Eq.trans (congrArg _ (Units.ext ?_)) (NormTorus.norm_unitsMap_includeLeft (B ⊗[A] A) c)
  simp [Algebra.TensorProduct.one_def]

end Points

/-! ### Towers -/

/-- The relative norm of the trivial extension `B/B` is the identity. -/
@[simp]
theorem multiplicativeGroupNorm_self :
    multiplicativeGroupNorm A B B = BialgHom.id A (WeilRestriction A B B[T;T⁻¹]) := by
  have key {R : Type _} [CommRing R] [Algebra A R]
      (x : WithConv (WeilRestriction A B B[T;T⁻¹] →ₐ[A] R)) :
      BialgHom.mapDomain (multiplicativeGroupNorm A B B) x = x := by
    apply (multiplicativeGroupPoints A B R).injective
    have h (z : B ⊗[A] R) : Algebra.TensorProduct.lid B (B ⊗[A] R)
        ((Algebra.TensorProduct.cancelBaseChange A B B B R).symm z) = z := by
      -- both algebra equivalences are built on the linear equivalences of the same name
      change TensorProduct.lid B (B ⊗[A] R)
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B B B R).symm z) = z
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_self_eq_lid,
        LinearEquiv.apply_symm_apply]
    rw [multiplicativeGroupPoints_mapDomain_multiplicativeGroupNorm_eq_norm, NormTorus.norm_self]
    exact Units.ext (h _)
  exact BialgHom.ext fun z ↦ by simpa using congr($(key (toConv (AlgHom.id A _))).ofConv z)

attribute [local instance] baseChangeTensorAlgebra in
/-- **Transitivity of the relative norm.** In a tower `D/C/B/A`, the norm `N_{D/B}` is `N_{C/B}`
after `N_{D/C}`. -/
@[simp]
theorem multiplicativeGroupNorm_comp_multiplicativeGroupNorm (D : Type*) [CommRing D] [Algebra A D]
    [Algebra B D] [Algebra C D] [IsScalarTower A B D] [IsScalarTower A C D] [IsScalarTower B C D]
    [Module.Finite C D] [Module.Free C D] [Module.Finite B D] [Module.Free B D]
    [Module.Finite A D] [Module.Projective A D] :
    (multiplicativeGroupNorm A C D).comp (multiplicativeGroupNorm A B C) =
      multiplicativeGroupNorm A B D := by
  have key {R : Type _} [CommRing R] [Algebra A R]
      (x : WithConv (WeilRestriction A D D[T;T⁻¹] →ₐ[A] R)) :
      BialgHom.mapDomain ((multiplicativeGroupNorm A C D).comp (multiplicativeGroupNorm A B C)) x =
        BialgHom.mapDomain (multiplicativeGroupNorm A B D) x := by
    have : IsScalarTower (B ⊗[A] R) (C ⊗[A] R) (D ⊗[A] R) :=
      isScalarTower_baseChangeTensorAlgebra_tensorProduct
    have : Module.Free (B ⊗[A] R) (C ⊗[A] R) := free_baseChangeTensorAlgebra
    have : Module.Free (C ⊗[A] R) (D ⊗[A] R) := free_baseChangeTensorAlgebra
    apply (multiplicativeGroupPoints A B R).injective
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      multiplicativeGroupPoints_mapDomain_multiplicativeGroupNorm,
      multiplicativeGroupPoints_mapDomain_multiplicativeGroupNorm,
      multiplicativeGroupPoints_mapDomain_multiplicativeGroupNorm,
      ← Algebra.normUnits_comp_normUnits (R := B ⊗[A] R) (A := C ⊗[A] R) (B := D ⊗[A] R),
      MonoidHom.comp_apply]
  exact BialgHom.ext fun z ↦ by simpa using congr($(key (toConv (AlgHom.id A _))).ofConv z)

/-! ### Characters and cocharacters over a splitting field -/

section Split

variable {L : Type*} [Field L] [Algebra A L] [Algebra.IsFiniteSplit L (L ⊗[A] C)]

/-- **The relative norm and the characters `χ_ρ`, on points.** Let `L` be a field that splits `C`
and `x` a point of `Res_{C/A} 𝔾ₘ` over an `L`-algebra. For `ρ : B →ₐ[A] L`, the value of `χ_ρ` at
`N_{C/B}(x)` is the product of the values of `χ_τ` at `x`, over the extensions `τ : C →ₐ[A] L`
of `ρ`. -/
theorem characterValue_multiplicativeGroupCharacter_mapDomain_multiplicativeGroupNorm
    [Fintype (C →ₐ[A] L)] [DecidableEq (B →ₐ[A] L)] {T : Type*} [CommRing T] [Algebra A T]
    [Algebra L T] [IsScalarTower A L T] (ρ : B →ₐ[A] L)
    (x : WithConv (WeilRestriction A C C[T;T⁻¹] →ₐ[A] T)) :
    (multiplicativeGroupCharacter ρ).characterValue T (AlgHom.baseChangePointsMulEquiv (K := L)
        (BialgHom.mapDomain (multiplicativeGroupNorm A B C) x)) =
      ∏ τ : C →ₐ[A] L with τ.domRestrict B = ρ, (multiplicativeGroupCharacter τ).characterValue T
        (AlgHom.baseChangePointsMulEquiv (K := L) x) := by
  -- through `ρ`, both `L` and `T` are `B`-algebras; the extensions of `ρ` are the `B`-linear maps
  let := ρ.toRingHom.toAlgebra
  let := ((algebraMap L T).comp ρ.toRingHom).toAlgebra
  have : IsScalarTower A B L := .of_algebraMap_eq' ρ.comp_algebraMap.symm
  have : IsScalarTower B L T := .of_algebraMap_eq' rfl
  have : IsScalarTower A B T := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply B L T, ← IsScalarTower.algebraMap_apply A B L,
      ← IsScalarTower.algebraMap_apply A L T]
  have : Algebra.IsFiniteSplit L (L ⊗[B] C) :=
    .of_surjective (Algebra.TensorProduct.mapOfCompatibleSMul B A L L C)
      (Algebra.TensorProduct.mapOfCompatibleSMul_surjective B A L L C)
  have := Algebra.IsFiniteSplit.finite_algHom B L C
  have := Fintype.ofFinite (C →ₐ[B] L)
  let φ : B ⊗[A] T →ₐ[B] T :=
    Algebra.TensorProduct.lift (Algebra.ofId B T) (AlgHom.id A T) fun _ _ ↦ .all _ _
  have hφ : Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom A L T).comp ρ)
      (AlgHom.id A T) = φ.restrictScalars A := by
    ext b
    · simp [φ, IsScalarTower.algebraMap_apply B L T, RingHom.algebraMap_toAlgebra ρ.toRingHom]
    · simp [φ]
  have hσ (σ : C →ₐ[B] L) (z : C ⊗[A] T) :
      Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom B L T).comp σ) (AlgHom.id B T)
          (Algebra.TensorProduct.lTensor (S := C) C φ
            ((Algebra.TensorProduct.cancelBaseChange A B C C T).symm z)) =
        Algebra.TensorProduct.productMap
          ((IsScalarTower.toAlgHom A L T).comp (σ.restrictScalars A)) (AlgHom.id A T) z := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c t => simp [φ]
  ext
  rw [val_characterValue_multiplicativeGroupCharacter,
    multiplicativeGroupPoints_mapDomain_multiplicativeGroupNorm_eq_norm, Units.coe_prod, hφ,
    AlgHom.restrictScalars_apply]
  -- the norm is natural along `φ`, and over `T` it is the product over the `B`-algebra maps
  refine (congrArg Units.val (NormTorus.norm_unitsMap_lTensor (k' := C) φ _)).symm.trans ?_
  rw [NormTorus.coe_norm_eq_prod_algHom L]
  refine Finset.prod_bij' (fun σ _ ↦ σ.restrictScalars A)
    (fun τ hτ ↦ AlgHom.mk' τ.toRingHom fun b c ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congr($(congr($((Finset.mem_filter.mp hτ).2) b)) * τ c))
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, AlgHom.ext σ.commutes⟩)
    (by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun σ _ ↦ ?_
  rw [val_characterValue_multiplicativeGroupCharacter]
  exact hσ σ _

/-- **The relative norm and the characters `χ_ρ`.** Over a field `L` that splits `C`, the character
`χ_ρ` of `Res_{B/A} 𝔾ₘ` attached to `ρ : B →ₐ[A] L` pulls back along `N_{C/B}` to the product of the
characters `χ_τ` of `Res_{C/A} 𝔾ₘ` over the extensions `τ : C →ₐ[A] L` of `ρ`. -/
theorem map_multiplicativeGroupNorm_multiplicativeGroupCharacter [Fintype (C →ₐ[A] L)]
    [DecidableEq (B →ₐ[A] L)] (ρ : B →ₐ[A] L) :
    Bialgebra.TensorProduct.map (BialgHom.id L L) (multiplicativeGroupNorm A B C)
        (multiplicativeGroupCharacter ρ).val =
      ∏ τ : C →ₐ[A] L with τ.domRestrict B = ρ, (multiplicativeGroupCharacter τ).val := by
  have h := characterValue_multiplicativeGroupCharacter_mapDomain_multiplicativeGroupNorm
    (T := L ⊗[A] WeilRestriction A C C[T;T⁻¹]) (B := B) ρ
    (AlgHom.baseChangePointsMulEquiv.symm (toConv (AlgHom.id L _)))
  rw [BialgHom.baseChangePointsMulEquiv_mapDomain] at h
  simpa [← Bialgebra.TensorProduct.map_toAlgHom] using
    congr(($h : L ⊗[A] WeilRestriction A C C[T;T⁻¹]))

/-- **The relative norm and the cocharacters `λ_τ`.** Over a field `L` that splits `B` and `C`, the
homomorphism `N_{C/B}` sends the cocharacter `λ_τ` of `Res_{C/A} 𝔾ₘ` attached to `τ : C →ₐ[A] L` to
the cocharacter of `Res_{B/A} 𝔾ₘ` attached to the restriction of `τ` to `B`. -/
@[simp]
theorem multiplicativeGroupCocharacter_comp_map_multiplicativeGroupNorm
    [Algebra.IsFiniteSplit L (L ⊗[A] B)] (τ : C →ₐ[A] L) :
    (multiplicativeGroupCocharacter τ).comp
        (Bialgebra.TensorProduct.map (BialgHom.id L L) (multiplicativeGroupNorm A B C)) =
      multiplicativeGroupCocharacter (τ.domRestrict B) := by
  classical
  have := Algebra.IsFiniteSplit.finite_algHom A L C
  have := Fintype.ofFinite (C →ₐ[A] L)
  refine BialgHom.coe_toAlgHom_injective (algHom_ext_multiplicativeGroupCharacter fun ρ ↦ ?_)
  rw [BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom, BialgHom.comp_apply,
    map_multiplicativeGroupNorm_multiplicativeGroupCharacter, map_prod]
  simp only [multiplicativeGroupCocharacter_apply_multiplicativeGroupCharacter,
    apply_ite LaurentPolynomial.T, LaurentPolynomial.T_zero]
  simp [Finset.prod_ite_eq]

end Split

end TauCeti.Algebra.WeilRestriction
