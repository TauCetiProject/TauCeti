/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Scalar
public import TauCeti.Analysis.CStarAlgebra.Multiplier.ZeroAtInfty.Diagonal
public import TauCeti.Topology.ContinuousMap.Mul

/-!
# The function-algebra coproduct of a locally compact group

For a locally compact Hausdorff group `G`, pullback along multiplication defines the
coproduct on `C₀(G, ℂ)`. Its target is the multiplier algebra of `C₀(G × G, ℂ)`,
the product-coordinate realization of the minimal tensor square. Pullbacks along multiplication
on either pair of adjacent coordinates give the tensor legs. The comparison
`MinTensorProduct.zeroAtInftyProdCoeffEquiv_assoc` identifies the tensor associator with
reindexing the triple product. The multiplier extensions of the legs
give the coassociativity equation. Evaluation at the identity and pullback along inversion
give the counit and antipode diagrams. In particular, the inverse restrictions of the
coproduct are constant multipliers, which may not vanish at infinity.

The strict extension and its continuity are given by
`NonUnitalStarAlgHom.extendToMultiplierStrict` and
`NonUnitalStarAlgHom.continuous_extendToMultiplierStrict` in
`TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Extension`. The multiplier formulation is the
classical case of Kustermans and Vaes, *Locally compact
quantum groups*, Ann. Sci. École Norm. Sup. (4) 33 (2000), Definition 2.1.
-/

public noncomputable section

open scoped BoundedContinuousFunction MultiplierAlgebra TensorProduct ZeroAtInfty
open ZeroAtInftyContinuousMap

namespace TauCeti.ClassicalQuantumGroup

variable (G : Type*) [TopologicalSpace G]

section Multiplication

variable [Mul G] [ContinuousMul G]

private def mulLeftMap : C(G × G × G, G × G) :=
  ⟨fun p => (p.1 * p.2.1, p.2.2), by fun_prop⟩

private def mulRightMap : C(G × G × G, G × G) :=
  (ContinuousMap.id G).prodMap (mulMap G)

/-- The coproduct, valued in multipliers of the minimal tensor square in product coordinates. -/
def comul : C₀(G, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(G × G, ℂ)) :=
  (mulMap G).compMultiplier

/-- The leg `Δ ⊗ id` in product coordinates on the right-associated triple product. -/
def comulLeft : C₀(G × G, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(G × G × G, ℂ)) :=
  (mulLeftMap G).compMultiplier

/-- The leg `id ⊗ Δ` in product coordinates on the right-associated triple product. -/
def comulRight : C₀(G × G, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(G × G × G, ℂ)) :=
  (mulRightMap G).compMultiplier

@[simp]
theorem comul_apply_fst_apply (f : C₀(G, ℂ)) (g : C₀(G × G, ℂ)) (x y : G) :
    (comul G f).fst g (x, y) = f (x * y) * g (x, y) := by
  rw [comul, ContinuousMap.compMultiplier_apply_fst_apply, mulMap_apply]

@[simp]
theorem comul_apply_snd_apply (f : C₀(G, ℂ)) (g : C₀(G × G, ℂ)) (x y : G) :
    (comul G f).snd g (x, y) = g (x, y) * f (x * y) := by
  rw [comul, ContinuousMap.compMultiplier_apply_snd_apply, mulMap_apply]

section LocallyCompact

variable [LocallyCompactSpace G] [RegularSpace G]

theorem isMultiplierNondegenerate_comul : (comul G).IsMultiplierNondegenerate :=
  (mulMap G).isMultiplierNondegenerate_compMultiplier

theorem isMultiplierNondegenerate_comulLeft : (comulLeft G).IsMultiplierNondegenerate :=
  (mulLeftMap G).isMultiplierNondegenerate_compMultiplier

theorem isMultiplierNondegenerate_comulRight : (comulRight G).IsMultiplierNondegenerate :=
  (mulRightMap G).isMultiplierNondegenerate_compMultiplier

@[simp]
theorem multiplierStarAlgEquiv_comul_apply (f : C₀(G, ℂ)) (x y : G) :
    multiplierStarAlgEquiv (G × G) (comul G f) (x, y) = f (x * y) := by
  simp [comul]

@[simp]
theorem multiplierStarAlgEquiv_extendToMultiplier_comul_apply
    (m : 𝓜(ℂ, C₀(G, ℂ))) (x y : G) :
    multiplierStarAlgEquiv (G × G)
      ((comul G).extendToMultiplier (isMultiplierNondegenerate_comul G) m) (x, y) =
    multiplierStarAlgEquiv G m (x * y) := by
  simp [comul]

@[simp]
theorem multiplierStarAlgEquiv_comulLeft_apply (f : C₀(G × G, ℂ)) (x y z : G) :
    multiplierStarAlgEquiv (G × G × G) (comulLeft G f) (x, y, z) = f (x * y, z) := by
  simp [comulLeft, mulLeftMap]

@[simp]
theorem multiplierStarAlgEquiv_comulRight_apply (f : C₀(G × G, ℂ)) (x y z : G) :
    multiplierStarAlgEquiv (G × G × G) (comulRight G f) (x, y, z) = f (x, y * z) := by
  simp [comulRight, mulRightMap]

@[simp]
theorem multiplierStarAlgEquiv_extendToMultiplier_comulLeft_apply
    (m : 𝓜(ℂ, C₀(G × G, ℂ))) (x y z : G) :
    multiplierStarAlgEquiv (G × G × G)
      ((comulLeft G).extendToMultiplier (isMultiplierNondegenerate_comulLeft G) m) (x, y, z) =
    multiplierStarAlgEquiv (G × G) m (x * y, z) := by
  simp [comulLeft, mulLeftMap]

@[simp]
theorem multiplierStarAlgEquiv_extendToMultiplier_comulRight_apply
    (m : 𝓜(ℂ, C₀(G × G, ℂ))) (x y z : G) :
    multiplierStarAlgEquiv (G × G × G)
      ((comulRight G).extendToMultiplier (isMultiplierNondegenerate_comulRight G) m) (x, y, z) =
    multiplierStarAlgEquiv (G × G) m (x, y * z) := by
  simp [comulRight, mulRightMap]

end LocallyCompact

/-- On a compact space with continuous multiplication, the multiplier coproduct is the
inclusion of the ordinary continuous-function coproduct under the compact-space identifications. -/
theorem comul_liftZeroAtInftyStarAlgEquiv [CompactSpace G] (f : C(G, ℂ)) :
    comul G (ContinuousMap.liftZeroAtInftyStarAlgEquiv ℂ G ℂ f) =
      (ContinuousMap.liftZeroAtInftyStarAlgEquiv ℂ (G × G) ℂ
        (f.comp (mulMap G)) :
        𝓜(ℂ, C₀(G × G, ℂ))) := by
  rw [comul, ContinuousMap.compMultiplier_apply, ← BoundedContinuousFunction.toMultiplier_toBCF]
  congr 1
  ext ⟨x, y⟩
  simp

end Multiplication

section Coassociativity

variable [Semigroup G] [ContinuousMul G] [LocallyCompactSpace G] [RegularSpace G]

/-- Coassociativity of the classical coproduct through the two strict multiplier extensions. -/
theorem comul_coassoc :
    ((comulLeft G).extendToMultiplier
      (isMultiplierNondegenerate_comulLeft G)).toNonUnitalStarAlgHom.comp (comul G) =
    ((comulRight G).extendToMultiplier
      (isMultiplierNondegenerate_comulRight G)).toNonUnitalStarAlgHom.comp (comul G) := by
  ext f : 1
  apply (multiplierStarAlgEquiv (G × G × G)).injective
  ext ⟨x, y, z⟩
  simp [mul_assoc]

end Coassociativity

section Unit

/-- Scalars as constant multipliers of `C₀(G, ℂ)`. -/
def unit : ℂ →⋆ₐ[ℂ] 𝓜(ℂ, C₀(G, ℂ)) := StarAlgHom.ofId ℂ _

@[simp]
theorem multiplierStarAlgEquiv_unit_apply [LocallyCompactSpace G] [RegularSpace G]
    (a : ℂ) (x : G) :
    multiplierStarAlgEquiv G (unit G a) x = a := by
  rw [unit, StarAlgHom.ofId_apply, AlgHomClass.commutes, algebraMap_apply]
  simp

end Unit

section Counit

variable [One G]

/-- The counit is evaluation at the identity. -/
def counit : C₀(G, ℂ) →⋆ₙₐ[ℂ] ℂ := evalNonUnitalStarAlgHom ℂ ℂ (1 : G)

@[simp]
theorem counit_apply (f : C₀(G, ℂ)) : counit G f = f 1 :=
  evalNonUnitalStarAlgHom_apply ℂ ℂ 1 f

/-- The slice `ε ⊗ id` in product coordinates. -/
def counitLeft : C₀(G × G, ℂ) →⋆ₙₐ[ℂ] C₀(G, ℂ) :=
  compNonUnitalStarAlgHom ℂ ℂ (CocompactMap.prodMkRight (1 : G))

/-- The slice `id ⊗ ε` in product coordinates. -/
def counitRight : C₀(G × G, ℂ) →⋆ₙₐ[ℂ] C₀(G, ℂ) :=
  compNonUnitalStarAlgHom ℂ ℂ (CocompactMap.prodMkLeft (1 : G))

@[simp]
theorem counitLeft_apply (f : C₀(G × G, ℂ)) (x : G) :
    counitLeft G f x = f (1, x) := by
  simp [counitLeft]

@[simp]
theorem counitRight_apply (f : C₀(G × G, ℂ)) (x : G) :
    counitRight G f x = f (x, 1) := by
  simp [counitRight]

section MultiplierSlices

variable [LocallyCompactSpace G] [RegularSpace G]

theorem isMultiplierNondegenerate_counitLeft :
    (DoubleCentralizer.coeHom.comp (counitLeft G)).IsMultiplierNondegenerate :=
  (CocompactMap.prodMkRight (Y := G) (1 : G)).isMultiplierNondegenerate_compNonUnitalStarAlgHom

theorem isMultiplierNondegenerate_counitRight :
    (DoubleCentralizer.coeHom.comp (counitRight G)).IsMultiplierNondegenerate :=
  (CocompactMap.prodMkLeft (X := G) (1 : G)).isMultiplierNondegenerate_compNonUnitalStarAlgHom

/-- The left counit slice on multipliers, given by evaluation on the left unit section. -/
def counitLeftMultiplier : 𝓜(ℂ, C₀(G × G, ℂ)) →⋆ₐ[ℂ] 𝓜(ℂ, C₀(G, ℂ)) :=
  let p := (CocompactMap.prodMkRight (1 : G)).toContinuousMap
  p.compMultiplier.extendToMultiplier p.isMultiplierNondegenerate_compMultiplier

/-- The right counit slice on multipliers, given by evaluation on the right unit section. -/
def counitRightMultiplier : 𝓜(ℂ, C₀(G × G, ℂ)) →⋆ₐ[ℂ] 𝓜(ℂ, C₀(G, ℂ)) :=
  let p := (CocompactMap.prodMkLeft (1 : G)).toContinuousMap
  p.compMultiplier.extendToMultiplier p.isMultiplierNondegenerate_compMultiplier

@[simp]
theorem multiplierStarAlgEquiv_counitLeftMultiplier_apply
    (m : 𝓜(ℂ, C₀(G × G, ℂ))) (x : G) :
    multiplierStarAlgEquiv G (counitLeftMultiplier G m) x =
      multiplierStarAlgEquiv (G × G) m (1, x) := by
  simp [counitLeftMultiplier]

@[simp]
theorem multiplierStarAlgEquiv_counitRightMultiplier_apply
    (m : 𝓜(ℂ, C₀(G × G, ℂ))) (x : G) :
    multiplierStarAlgEquiv G (counitRightMultiplier G m) x =
      multiplierStarAlgEquiv (G × G) m (x, 1) := by
  simp [counitRightMultiplier]

@[simp]
theorem counitLeftMultiplier_coe (f : C₀(G × G, ℂ)) :
    counitLeftMultiplier G (f : 𝓜(ℂ, C₀(G × G, ℂ))) =
      (counitLeft G f : 𝓜(ℂ, C₀(G, ℂ))) :=
  (CocompactMap.prodMkRight (1 : G)).extendToMultiplier_compMultiplier_coe f

@[simp]
theorem counitRightMultiplier_coe (f : C₀(G × G, ℂ)) :
    counitRightMultiplier G (f : 𝓜(ℂ, C₀(G × G, ℂ))) =
      (counitRight G f : 𝓜(ℂ, C₀(G, ℂ))) :=
  (CocompactMap.prodMkLeft (1 : G)).extendToMultiplier_compMultiplier_coe f

end MultiplierSlices

variable [LocallyCompactSpace G] [T2Space G]

open CStarTensorProduct MinTensorProduct in
/-- The left counit slice is the tensor of the counit with the identity, followed by the
left tensor unitor. -/
theorem counitLeft_comp_zeroAtInftyProdCoeffEquiv :
    (counitLeft G).comp (zeroAtInftyProdCoeffEquiv G G ℂ).toNonUnitalStarAlgHom =
      (lidStarAlgEquiv C₀(G, ℂ)).toNonUnitalStarAlgHom.comp
        (map (counit G) (.id ℂ C₀(G, ℂ))) := by
  apply CStarTensorProduct.starAlgHom_ext (N := minCStarTensorNorm C₀(G, ℂ) C₀(G, ℂ))
  intro f g
  ext x
  simp [lidStarAlgEquiv_apply]

open CStarTensorProduct MinTensorProduct in
/-- The right counit slice is the tensor of the identity with the counit, followed by the
right tensor unitor. -/
theorem counitRight_comp_zeroAtInftyProdCoeffEquiv :
    (counitRight G).comp (zeroAtInftyProdCoeffEquiv G G ℂ).toNonUnitalStarAlgHom =
      (ridStarAlgEquiv C₀(G, ℂ)).toNonUnitalStarAlgHom.comp
        (map (.id ℂ C₀(G, ℂ)) (counit G)) := by
  apply CStarTensorProduct.starAlgHom_ext (N := minCStarTensorNorm C₀(G, ℂ) C₀(G, ℂ))
  intro f g
  ext x
  simp [ridStarAlgEquiv_apply, mul_comm]

end Counit

section CounitLaws

variable [LocallyCompactSpace G] [RegularSpace G]

/-- Pullback along multiplication is isometric, since every point is the product of itself
and the identity. -/
theorem isometry_comul [MulOneClass G] [ContinuousMul G] : Isometry (comul G) :=
  (mulMap G).isometry_compMultiplier_of_denseRange
    (Function.Surjective.denseRange fun x => ⟨(x, 1), by simp⟩)

variable [MulOneClass G] [ContinuousMul G]

/-- The left unit slice of the extended coproduct is the identity on multipliers. -/
@[simp]
theorem counitLeftMultiplier_extendToMultiplier_comul (m : 𝓜(ℂ, C₀(G, ℂ))) :
    counitLeftMultiplier G ((comul G).extendToMultiplier (isMultiplierNondegenerate_comul G) m) =
      m := by
  apply (multiplierStarAlgEquiv G).injective
  ext x
  simp

/-- The right unit slice of the extended coproduct is the identity on multipliers. -/
@[simp]
theorem counitRightMultiplier_extendToMultiplier_comul (m : 𝓜(ℂ, C₀(G, ℂ))) :
    counitRightMultiplier G ((comul G).extendToMultiplier (isMultiplierNondegenerate_comul G) m) =
      m := by
  apply (multiplierStarAlgEquiv G).injective
  ext x
  simp

/-- The left counit law. -/
@[simp]
theorem counitLeftMultiplier_comp_comul :
    (counitLeftMultiplier G).toNonUnitalStarAlgHom.comp (comul G) = DoubleCentralizer.coeHom := by
  ext f : 1
  simpa only [NonUnitalStarAlgHom.comp_apply, StarAlgHom.coe_toNonUnitalStarAlgHom,
    DoubleCentralizer.coeHom_apply, NonUnitalStarAlgHom.extendToMultiplier_coe] using
    counitLeftMultiplier_extendToMultiplier_comul G (f : 𝓜(ℂ, C₀(G, ℂ)))

/-- The right counit law. -/
@[simp]
theorem counitRightMultiplier_comp_comul :
    (counitRightMultiplier G).toNonUnitalStarAlgHom.comp (comul G) = DoubleCentralizer.coeHom := by
  ext f : 1
  simpa only [NonUnitalStarAlgHom.comp_apply, StarAlgHom.coe_toNonUnitalStarAlgHom,
    DoubleCentralizer.coeHom_apply, NonUnitalStarAlgHom.extendToMultiplier_coe] using
    counitRightMultiplier_extendToMultiplier_comul G (f : 𝓜(ℂ, C₀(G, ℂ)))

end CounitLaws

section Inversion

variable [InvolutiveInv G] [ContinuousInv G]

/-- Pullback along inversion is the involutive star-algebra automorphism of `C₀(G, ℂ)`. -/
def antipode : C₀(G, ℂ) ≃⋆ₐ[ℂ] C₀(G, ℂ) :=
  congrLeftStarAlgEquiv ℂ ℂ (Homeomorph.inv G)

@[simp]
theorem antipode_apply (f : C₀(G, ℂ)) (x : G) : antipode G f x = f x⁻¹ := by
  simp [antipode]

private theorem antipode_toNonUnitalStarAlgHom :
    (antipode G).toNonUnitalStarAlgHom =
      compNonUnitalStarAlgHom ℂ ℂ (Homeomorph.inv G).toCocompactMap := by
  ext f : 1
  ext x
  simp

/-- Inversion on the function algebra is involutive. -/
theorem antipode_involutive : Function.Involutive (antipode G) := by
  intro f
  ext x
  simp

/-- Applying the antipode twice gives the original function. -/
@[simp]
theorem antipode_apply_apply (f : C₀(G, ℂ)) : antipode G (antipode G f) = f :=
  antipode_involutive G f

/-- The antipode is its own inverse. -/
@[simp]
theorem antipode_symm : (antipode G).symm = antipode G := by
  ext f : 1
  apply (antipode G).injective
  simp

/-- The antipode extended to the multiplier algebra. -/
def antipodeMultiplier : 𝓜(ℂ, C₀(G, ℂ)) ≃⋆ₐ[ℂ] 𝓜(ℂ, C₀(G, ℂ)) :=
  DoubleCentralizer.congr (antipode G)

@[simp]
theorem antipodeMultiplier_coe (f : C₀(G, ℂ)) :
    antipodeMultiplier G (f : 𝓜(ℂ, C₀(G, ℂ))) =
      (antipode G f : 𝓜(ℂ, C₀(G, ℂ))) :=
  DoubleCentralizer.congr_coe _ _

/-- The multiplier antipode is its own inverse. -/
@[simp]
theorem antipodeMultiplier_symm : (antipodeMultiplier G).symm = antipodeMultiplier G := by
  simp [antipodeMultiplier, DoubleCentralizer.congr_symm]

/-- The multiplier antipode is involutive. -/
theorem antipodeMultiplier_involutive : Function.Involutive (antipodeMultiplier G) := by
  intro m
  simpa only [antipodeMultiplier_symm] using (antipodeMultiplier G).symm_apply_apply m

/-- Applying the multiplier antipode twice gives the original multiplier. -/
@[simp]
theorem antipodeMultiplier_apply_apply (m : 𝓜(ℂ, C₀(G, ℂ))) :
    antipodeMultiplier G (antipodeMultiplier G m) = m :=
  antipodeMultiplier_involutive G m

section MultiplierInversion

variable [LocallyCompactSpace G] [RegularSpace G]

@[simp]
theorem multiplierStarAlgEquiv_antipodeMultiplier_apply (m : 𝓜(ℂ, C₀(G, ℂ))) (x : G) :
    multiplierStarAlgEquiv G (antipodeMultiplier G m) x = multiplierStarAlgEquiv G m x⁻¹ := by
  let p := (Homeomorph.inv G).toCocompactMap
  have hp : p.toContinuousMap.compMultiplier =
      DoubleCentralizer.coeHom.comp (antipode G).toNonUnitalStarAlgHom := by
    rw [antipode_toNonUnitalStarAlgHom]
    exact p.compMultiplier_toContinuousMap
  have he := NonUnitalStarAlgHom.eq_extendToMultiplier_of_apply_coe
    p.toContinuousMap.isMultiplierNondegenerate_compMultiplier (antipodeMultiplier G) fun f => by
      rw [hp]
      simp
  rw [congrFun he m]
  simp [p]

/-- Pullback on multipliers along `x ↦ (x, x⁻¹)`. -/
def rightInverseRestriction : 𝓜(ℂ, C₀(G × G, ℂ)) →⋆ₐ[ℂ] 𝓜(ℂ, C₀(G, ℂ)) :=
  let p := (ContinuousMap.id G).prodMk (Homeomorph.inv G).toContinuousMap
  p.compMultiplier.extendToMultiplier p.isMultiplierNondegenerate_compMultiplier

/-- Pullback on multipliers along `x ↦ (x⁻¹, x)`. -/
def leftInverseRestriction : 𝓜(ℂ, C₀(G × G, ℂ)) →⋆ₐ[ℂ] 𝓜(ℂ, C₀(G, ℂ)) :=
  let p := (Homeomorph.inv G).toContinuousMap.prodMk (ContinuousMap.id G)
  p.compMultiplier.extendToMultiplier p.isMultiplierNondegenerate_compMultiplier

@[simp]
theorem multiplierStarAlgEquiv_rightInverseRestriction_apply
    (m : 𝓜(ℂ, C₀(G × G, ℂ))) (x : G) :
    multiplierStarAlgEquiv G (rightInverseRestriction G m) x =
      multiplierStarAlgEquiv (G × G) m (x, x⁻¹) := by
  simp [rightInverseRestriction]

@[simp]
theorem multiplierStarAlgEquiv_leftInverseRestriction_apply
    (m : 𝓜(ℂ, C₀(G × G, ℂ))) (x : G) :
    multiplierStarAlgEquiv G (leftInverseRestriction G m) x =
      multiplierStarAlgEquiv (G × G) m (x⁻¹, x) := by
  simp [leftInverseRestriction]

end MultiplierInversion

variable [LocallyCompactSpace G] [T2Space G]

omit [InvolutiveInv G] [ContinuousInv G] in
open CStarTensorProduct MinTensorProduct in
private theorem extendToMultiplier_compMultiplier_prodMk_eq_diagonalMultiplier_comp
    (e₁ e₂ : G ≃ₜ G) :
    let p := e₁.symm.toContinuousMap.prodMk e₂.symm.toContinuousMap
    p.compMultiplier.extendToMultiplier p.isMultiplierNondegenerate_compMultiplier =
      (diagonalMultiplier G).comp (DoubleCentralizer.congr
        ((zeroAtInftyProdCoeffEquiv G G ℂ).symm.trans
          ((MinTensorProduct.congr (congrLeftStarAlgEquiv ℂ ℂ e₁)
            (congrLeftStarAlgEquiv ℂ ℂ e₂)).trans
              (zeroAtInftyProdCoeffEquiv G G ℂ)))).toStarAlgHom := by
  let p := e₁.symm.toContinuousMap.prodMk e₂.symm.toContinuousMap
  let coordinates := zeroAtInftyProdCoeffEquiv G G ℂ
  let tensorCongr :=
    MinTensorProduct.congr (congrLeftStarAlgEquiv ℂ ℂ e₁) (congrLeftStarAlgEquiv ℂ ℂ e₂)
  let ψ := (diagonalMultiplier G).comp (DoubleCentralizer.congr
    (coordinates.symm.trans (tensorCongr.trans coordinates))).toStarAlgHom
  let q := (e₁.symm.prodCongr e₂.symm).toCocompactMap.comp (CocompactMap.diagonal G)
  have hp : q.toContinuousMap = p := by
    apply ContinuousMap.ext
    intro x
    simp [q, p]
  have h : (diagonalRestriction ℂ ℂ G).comp (coordinates.toNonUnitalStarAlgHom.comp
        tensorCongr.toNonUnitalStarAlgHom) =
      (compNonUnitalStarAlgHom ℂ ℂ q).comp coordinates.toNonUnitalStarAlgHom := by
    apply CStarTensorProduct.starAlgHom_ext (N := minCStarTensorNorm C₀(G, ℂ) C₀(G, ℂ))
    intro f g
    ext x
    simp [coordinates, tensorCongr, q]
  change p.compMultiplier.extendToMultiplier _ = ψ
  symm
  apply StarAlgHom.ext
  refine congrFun (NonUnitalStarAlgHom.eq_extendToMultiplier_of_apply_coe
    p.isMultiplierNondegenerate_compMultiplier ψ ?_)
  intro f
  obtain ⟨u, rfl⟩ := coordinates.surjective f
  rw [← hp, q.compMultiplier_toContinuousMap]
  change diagonalMultiplier G
      (DoubleCentralizer.congr (coordinates.symm.trans (tensorCongr.trans coordinates))
        (↑(coordinates u))) =
    (compNonUnitalStarAlgHom ℂ ℂ q (coordinates u) : 𝓜(ℂ, C₀(G, ℂ)))
  rw [DoubleCentralizer.congr_coe, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply,
    StarAlgEquiv.trans_apply, diagonalMultiplier_coe]
  exact congrArg (DoubleCentralizer.coe ℂ) (DFunLike.congr_fun h u)

open MinTensorProduct in
/-- The right inverse restriction is the multiplier diagonal after inversion in the second
tensor factor, transported to product coordinates. -/
theorem rightInverseRestriction_eq_diagonalMultiplier_comp :
    rightInverseRestriction G =
      (diagonalMultiplier G).comp (DoubleCentralizer.congr
        ((zeroAtInftyProdCoeffEquiv G G ℂ).symm.trans
          ((MinTensorProduct.congr (.refl ℂ C₀(G, ℂ)) (antipode G)).trans
            (zeroAtInftyProdCoeffEquiv G G ℂ)))).toStarAlgHom := by
  simpa [rightInverseRestriction, antipode] using
    extendToMultiplier_compMultiplier_prodMk_eq_diagonalMultiplier_comp G
      (Homeomorph.refl G) (Homeomorph.inv G)

open MinTensorProduct in
/-- The left inverse restriction is the multiplier diagonal after inversion in the first
tensor factor, transported to product coordinates. -/
theorem leftInverseRestriction_eq_diagonalMultiplier_comp :
    leftInverseRestriction G =
      (diagonalMultiplier G).comp (DoubleCentralizer.congr
        ((zeroAtInftyProdCoeffEquiv G G ℂ).symm.trans
          ((MinTensorProduct.congr (antipode G) (.refl ℂ C₀(G, ℂ))).trans
            (zeroAtInftyProdCoeffEquiv G G ℂ)))).toStarAlgHom := by
  simpa [leftInverseRestriction, antipode] using
    extendToMultiplier_compMultiplier_prodMk_eq_diagonalMultiplier_comp G
      (Homeomorph.inv G) (Homeomorph.refl G)

open CStarTensorProduct MinTensorProduct in
/-- The right inverse restriction multiplies the first factor by the inverted second factor. -/
theorem rightInverseRestriction_zeroAtInftyProdCoeffEquiv_of_tmul (f g : C₀(G, ℂ)) :
    rightInverseRestriction G
      (zeroAtInftyProdCoeffEquiv G G ℂ (of (minCStarTensorNorm _ _) (f ⊗ₜ g))) =
      (f * antipode G g : C₀(G, ℂ)) := by
  rw [rightInverseRestriction_eq_diagonalMultiplier_comp, StarAlgHom.comp_apply]
  change diagonalMultiplier G (DoubleCentralizer.congr _ _) = _
  rw [DoubleCentralizer.congr_coe,
    StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply, StarAlgEquiv.trans_apply,
    MinTensorProduct.congr_apply, MinTensorProduct.map_of_tmul, diagonalMultiplier_coe,
    diagonalRestriction_zeroAtInftyProdCoeffEquiv_of_tmul]
  rfl

open CStarTensorProduct MinTensorProduct in
/-- The left inverse restriction multiplies the inverted first factor by the second factor. -/
theorem leftInverseRestriction_zeroAtInftyProdCoeffEquiv_of_tmul (f g : C₀(G, ℂ)) :
    leftInverseRestriction G
      (zeroAtInftyProdCoeffEquiv G G ℂ (of (minCStarTensorNorm _ _) (f ⊗ₜ g))) =
      (antipode G f * g : C₀(G, ℂ)) := by
  rw [leftInverseRestriction_eq_diagonalMultiplier_comp, StarAlgHom.comp_apply]
  change diagonalMultiplier G (DoubleCentralizer.congr _ _) = _
  rw [DoubleCentralizer.congr_coe,
    StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply, StarAlgEquiv.trans_apply,
    MinTensorProduct.congr_apply, MinTensorProduct.map_of_tmul, diagonalMultiplier_coe,
    diagonalRestriction_zeroAtInftyProdCoeffEquiv_of_tmul]
  rfl

end Inversion

section Group

variable [Group G] [ContinuousMul G] [LocallyCompactSpace G]

section InverseLaws

variable [ContinuousInv G] [RegularSpace G]

/-- The right inverse diagram in the multiplier algebra. -/
@[simp]
theorem rightInverseRestriction_comp_comul :
    (rightInverseRestriction G).toNonUnitalStarAlgHom.comp (comul G) =
      (unit G).toNonUnitalStarAlgHom.comp (counit G) := by
  ext f : 1
  apply (multiplierStarAlgEquiv G).injective
  ext x
  simp

/-- The left inverse diagram in the multiplier algebra. -/
@[simp]
theorem leftInverseRestriction_comp_comul :
    (leftInverseRestriction G).toNonUnitalStarAlgHom.comp (comul G) =
      (unit G).toNonUnitalStarAlgHom.comp (counit G) := by
  ext f : 1
  apply (multiplierStarAlgEquiv G).injective
  ext x
  simp

end InverseLaws

variable [T2Space G]

/-- All coproduct values vanish at infinity exactly when the group is compact. -/
theorem range_comul_subset_range_coe_iff :
    Set.range (comul G) ⊆ Set.range (DoubleCentralizer.coe ℂ) ↔ CompactSpace G := by
  rw [comul, ContinuousMap.range_compMultiplier_subset_range_coe_iff]
  refine ⟨fun h => ?_, fun h => (mulMap G).continuous.isProperMap⟩
  have hc : IsCompact ((mulMap G) ⁻¹' ({1} : Set G)) :=
    h.isCompact_preimage isCompact_singleton
  have hfst : Prod.fst '' ((mulMap G) ⁻¹' ({1} : Set G)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    exact ⟨(x, x⁻¹), by simp, rfl⟩
  exact ⟨hfst ▸ hc.image continuous_fst⟩

end Group

end TauCeti.ClassicalQuantumGroup
