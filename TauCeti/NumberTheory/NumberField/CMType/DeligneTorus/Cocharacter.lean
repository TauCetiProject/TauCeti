/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.CharacterLattice
public import TauCeti.NumberTheory.NumberField.CMType.DeligneTorus.Basic
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.RingTheory.Etale.Reduced

/-!
# The cocharacter of a CM type

Let `Φ` be a CM type on a finite reduced `ℚ`-algebra `E`, such as a finite product of CM fields. The
homomorphism `h_Φ` from the Deligne torus to `Res_{E/ℚ} 𝔾ₘ` gives the cocharacter
`μ_Φ(z) = h_Φ(z, 1)` of `Res_{E/ℚ} 𝔾ₘ` over `ℂ`.

The characters of `Res_{E/ℚ} 𝔾ₘ` over `ℂ` are the free abelian group on the characters `χ_φ`, for
the embeddings `φ : E → ℂ`. The cocharacter `μ_Φ` pairs with `χ_φ` to one if `φ ∈ Φ` and to zero
if not. An automorphism `σ` of `ℂ` carries `χ_φ` to `χ_{σ ∘ φ}`, so it fixes `μ_Φ` exactly when it
preserves `Φ`.

## Main declarations

* `TauCeti.CMType.cocharacter`: the cocharacter `μ_Φ`.
* `TauCeti.CMType.cocharacter_multiplicativeGroupCharacter`: its values on the characters `χ_φ`.
* `TauCeti.CMType.characterValue_pointsHom_scalarConjCocharacter_cocharacter`: the values of the
  characters `χ_φ` on the points of the transport of `μ_Φ` by an automorphism of `ℂ`.
* `TauCeti.CMType.cocharacter_injective`: `Φ` is determined by `μ_Φ`.
* `TauCeti.CMType.scalarConjCocharacter_cocharacter_eq_cocharacter_iff`: an automorphism `σ` of `ℂ`
  carries `μ_Φ` to `μ_Ψ` if and only if `σΦ = Ψ`; for `Ψ = Φ` it fixes `μ_Φ` if and only if it
  preserves `Φ`.
* `TauCeti.CMType.cocharacter_smul_ringAut`: `μ_{σΦ}` is the transport of `μ_Φ` by `σ`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §12, Example 12.4(b).
-/

public section

open CategoryTheory TensorProduct WithConv
open scoped LaurentPolynomial
open TauCeti.Algebra.WeilRestriction TauCeti.CommHopfAlgCat

namespace TauCeti.CMType

variable {E : Type} [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E] [IsReduced E] (Φ : CMType E)

/-- **The cocharacter `μ_Φ(z) = h_Φ(z, 1)` of a CM type**, a cocharacter of `Res_{E/ℚ} 𝔾ₘ`
over `ℂ`. -/
noncomputable def cocharacter :
    ℂ ⊗[ℚ] Algebra.WeilRestriction ℚ E E[T;T⁻¹] →ₐc[ℂ] ℂ[T;T⁻¹] :=
  ((baseChangeTowerIso (E := ℝ) ℚ ℂ (.of ℚ (Algebra.WeilRestriction ℚ E E[T;T⁻¹]))).inv ≫
    DeligneTorus.cocharacter Φ.deligneHom).hom

/-- The cocharacter `μ_Φ` is that of the Deligne homomorphism `h_Φ`, transported along the
comparison of the two ways to extend `Res_{E/ℚ} 𝔾ₘ` to `ℂ`. -/
theorem ofHom_cocharacter :
    CommHopfAlgCat.ofHom Φ.cocharacter =
      (baseChangeTowerIso (E := ℝ) ℚ ℂ (.of ℚ (Algebra.WeilRestriction ℚ E E[T;T⁻¹]))).inv ≫
        DeligneTorus.cocharacter Φ.deligneHom :=
  (rfl)

/-- On the coordinate algebra over `ℚ`, the cocharacter `μ_Φ` is that of `h_Φ`. -/
theorem cocharacter_one_tmul (x : Algebra.WeilRestriction ℚ E E[T;T⁻¹]) :
    Φ.cocharacter (1 ⊗ₜ x) = (DeligneTorus.cocharacter Φ.deligneHom).hom (1 ⊗ₜ (1 ⊗ₜ x)) := by
  rw [cocharacter, CommHopfAlgCat.comp_apply, baseChangeTowerIso_inv_apply]

/-- The restriction of `μ_Φ` to the coordinate algebra over `ℚ` is the point `h_Φ(T, 1)` over the
Laurent polynomials. -/
private theorem toConv_liftEquiv_symm_cocharacter :
    toConv ((AlgHom.liftEquiv ℚ ℂ (Algebra.WeilRestriction ℚ E E[T;T⁻¹]) ℂ[T;T⁻¹]).symm
        Φ.cocharacter.toAlgHom) =
      AlgHom.baseChangePointsMulEquiv.symm
        (BialgHom.mapDomain Φ.deligneHom.hom
          (DeligneTorus.mu ℂ[T;T⁻¹] (LaurentPolynomial.genericUnit ℂ))) := by
  refine WithConv.ofConv_injective <| AlgHom.ext fun x ↦ ?_
  have hx := DeligneTorus.laurentEval_cocharacter_one_tmul Φ.deligneHom
    (LaurentPolynomial.genericUnit ℂ) (1 ⊗ₜ x)
  rw [LaurentPolynomial.laurentEval_genericUnit_apply, ← cocharacter_one_tmul] at hx
  rw [ofConv_toConv, AlgHom.liftEquiv_symm_apply, BialgHom.coe_toAlgHom, hx,
    AlgHom.baseChangePointsMulEquiv_symm_apply]
  exact (BialgHom.mapDomain_apply_apply _ _ _).symm

/-- **The values of the cocharacter of a CM type.** The cocharacter `μ_Φ` pairs with the character
`χ_φ` of `Res_{E/ℚ} 𝔾ₘ` attached to an embedding `φ : E → ℂ` to one if `φ ∈ Φ` and to zero
otherwise. -/
@[simp]
theorem cocharacter_multiplicativeGroupCharacter (φ : E →+* ℂ) [Decidable (φ ∈ Φ)] :
    Φ.cocharacter (multiplicativeGroupCharacter (K := ℚ) φ.toRatAlgHom).val =
      if φ ∈ Φ then .T 1 else 1 := by
  have h := apply_multiplicativeGroupCharacter φ.toRatAlgHom
    ((AlgHom.liftEquiv ℚ ℂ (Algebra.WeilRestriction ℚ E E[T;T⁻¹]) ℂ[T;T⁻¹]).symm
      Φ.cocharacter.toAlgHom)
  have hμ := Φ.liftEquiv_delignePoints_mu φ (LaurentPolynomial.genericUnit ℂ)
  rw [Φ.toConv_liftEquiv_symm_cocharacter, multiplicativeGroupPoints_mapDomain_deligneHom,
    Equiv.apply_symm_apply, BialgHom.coe_toAlgHom] at h
  rw [LaurentPolynomial.genericUnit_val] at hμ
  refine h.trans <| Eq.trans ?_ hμ
  rw [Units.coe_map, MonoidHom.coe_ofClass]
  generalize (Φ.delignePoints ℂ[T;T⁻¹] _ : ℂ[T;T⁻¹] ⊗[ℚ] E) = y
  induction y with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul b w => simp [mul_comm]

/-- An embedding `φ` lies in `Φ` if and only if `μ_Φ` pairs with `χ_φ` to one. -/
theorem cocharacter_multiplicativeGroupCharacter_eq_T_one_iff {φ : E →+* ℂ} :
    Φ.cocharacter (multiplicativeGroupCharacter (K := ℚ) φ.toRatAlgHom).val = .T 1 ↔ φ ∈ Φ := by
  classical
  have hT : (1 : ℂ[T;T⁻¹]) ≠ .T 1 := by
    simpa [sub_eq_zero] using LaurentPolynomial.T_sub_T_ne_zero (R := ℂ) zero_ne_one
  simp [hT]

/-- **A CM type is determined by its cocharacter.** -/
theorem cocharacter_injective : Function.Injective (cocharacter : CMType E → _) :=
  fun Φ Ψ h ↦ CMType.ext fun φ ↦ by
    rw [← cocharacter_multiplicativeGroupCharacter_eq_T_one_iff, h,
      cocharacter_multiplicativeGroupCharacter_eq_T_one_iff]

/-- The value of the transport of `μ_Φ` by an automorphism `σ` of `ℂ` on the character
`χ_{σ ∘ φ}` is the value of `μ_Φ` on `χ_φ`. -/
theorem scalarConjCocharacter_cocharacter_multiplicativeGroupCharacter (σ : ℂ ≃ₐ[ℚ] ℂ)
    (φ : E →+* ℂ) :
    Φ.cocharacter.scalarConjCocharacter σ
        (multiplicativeGroupCharacter (K := ℚ) ((σ : ℂ →+* ℂ).comp φ).toRatAlgHom).val =
      Φ.cocharacter (multiplicativeGroupCharacter (K := ℚ) φ.toRatAlgHom).val := by
  have hσ : ((σ : ℂ →+* ℂ).comp φ).toRatAlgHom = σ • φ.toRatAlgHom := AlgHom.ext fun _ ↦ by simp
  rw [hσ, ← smul_multiplicativeGroupCharacter, ScalarAut.val_smul,
    BialgHom.scalarConjCocharacter_smul_of_isGroupLikeElem _ _ (GroupLike.isGroupLikeElem_val _)]

/-- **The values of the transports of `μ_Φ` on points.** For an automorphism `σ` of `ℂ` and a unit
`u` of a `ℂ`-algebra, the character `χ_φ` takes the value `u` at the point `(σ μ_Φ)(u)` of
`Res_{E/ℚ} 𝔾ₘ` if `σ⁻¹ ∘ φ ∈ Φ`, and the value `1` otherwise. -/
theorem characterValue_pointsHom_scalarConjCocharacter_cocharacter (σ : ℂ ≃ₐ[ℚ] ℂ) (φ : E →+* ℂ)
    [Decidable ((σ.symm : ℂ →+* ℂ).comp φ ∈ Φ)] {A : Type*} [CommRing A] [Algebra ℂ A] (u : Aˣ) :
    (multiplicativeGroupCharacter (K := ℚ) φ.toRatAlgHom).characterValue A
        (Cocharacter.pointsHom A (Φ.cocharacter.scalarConjCocharacter σ) u) =
      if (σ.symm : ℂ →+* ℂ).comp φ ∈ Φ then u else 1 := by
  have h := Φ.scalarConjCocharacter_cocharacter_multiplicativeGroupCharacter σ
    ((σ.symm : ℂ →+* ℂ).comp φ)
  rw [cocharacter_multiplicativeGroupCharacter, ← RingHom.comp_assoc,
    show (σ : ℂ →+* ℂ).comp (σ.symm : ℂ →+* ℂ) = .id ℂ from RingEquiv.comp_symm σ.toRingEquiv,
    RingHom.id_comp] at h
  ext
  rw [GroupLike.val_characterValue, Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply, h]
  split_ifs <;> simp

variable {Φ} in
/-- **An automorphism `σ` of `ℂ` carries `μ_Φ` to `μ_Ψ` if and only if `σΦ = Ψ`.** In particular
`σ` fixes `μ_Φ` if and only if it preserves `Φ`. -/
theorem scalarConjCocharacter_cocharacter_eq_cocharacter_iff {Ψ : CMType E} {σ : ℂ ≃ₐ[ℚ] ℂ} :
    Φ.cocharacter.scalarConjCocharacter σ = Ψ.cocharacter ↔
      ∀ φ : E →+* ℂ, (σ : ℂ →+* ℂ).comp φ ∈ Ψ ↔ φ ∈ Φ := by
  classical
  have := algebraEtale_of_isReduced ℚ E
  have key := Φ.scalarConjCocharacter_cocharacter_multiplicativeGroupCharacter σ
  constructor
  · intro h φ
    rw [← cocharacter_multiplicativeGroupCharacter_eq_T_one_iff, ← h, key,
      cocharacter_multiplicativeGroupCharacter_eq_T_one_iff]
  · intro h
    refine BialgHom.coe_toAlgHom_injective <| algHom_ext_multiplicativeGroupCharacter fun τ ↦ ?_
    obtain ⟨φ, rfl⟩ : ∃ φ : E →+* ℂ, ((σ : ℂ →+* ℂ).comp φ).toRatAlgHom = τ :=
      ⟨(σ.symm : ℂ →+* ℂ).comp τ, by ext; simp⟩
    rw [BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom, key]
    simp only [cocharacter_multiplicativeGroupCharacter, h]

/-- **Galois transport of the cocharacter.** The cocharacter of `σΦ` is the transport of `μ_Φ` by
the automorphism `σ` of `ℂ`. -/
theorem cocharacter_smul_ringAut [StarCompCommute E] (σ : RingAut ℂ) (Φ : CMType E) :
    (σ • Φ).cocharacter = Φ.cocharacter.scalarConjCocharacter (RingEquiv.toRatAlgEquiv σ) := by
  have hσ : ((RingEquiv.toRatAlgEquiv σ : ℂ ≃ₐ[ℚ] ℂ) : ℂ →+* ℂ) = (σ : ℂ →+* ℂ) := by ext; simp
  refine (scalarConjCocharacter_cocharacter_eq_cocharacter_iff.2 fun φ ↦ ?_).symm
  rw [hσ, comp_mem_smul_iff]

end TauCeti.CMType
