/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Module
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-!
# Right quadratic duals of relative quadratic algebras

The orthogonal relation space is the kernel of restriction to the original relations after
ordered evaluation on the balanced tensor square. All maps are linear over the enveloping
algebra. The pairing exists for arbitrary bimodules; finite projectivity identifies it with
the order-reversing duality equivalence.

## Source

The lemma `restrictDual_eq_zero_iff` follows the unpublished
`DGAInfinity-11.1-remaining-milestones` formalisation by The Tau Ceti contributors,
stage 05 (`05-mixed-double-orthogonality.patch`, Git tree
`7ccad13929f67629b4b46b1d4aab9584addd5a91`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti.RelativeQuadraticAlgebra

open scoped TauCeti.BimoduleRightDual

universe v uS uV

variable (k : Type v) (S : Type uS) (V : Type uV) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

local notation "E" => S ⊗[k] Sᵐᵒᵖ
local notation "D" => BimoduleRightDual S
local notation "T" => BalancedTensorProduct k S V V
local notation "U" => BalancedTensorProduct k S (D V) (D V)

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

/-- The domain and value actions on right-linear forms on the tensor square. -/
local instance : Module E (D T) := TensorProduct.Algebra.module

variable {k S V} (R : Relations k S V)

/-- The relation subbimodule inherits the first factor of the enveloping action. -/
local instance : Module S R := Algebra.TensorProduct.moduleLeft (k := k) (B := Sᵐᵒᵖ) R
/-- The relation subbimodule inherits the second factor of the enveloping action. -/
local instance : Module Sᵐᵒᵖ R := Algebra.TensorProduct.moduleRight (k := k) (A := S) R
/-- Restrict relation scalars along the ground-ring map to the enveloping algebra. -/
local instance : Module k R := Module.compHom R (algebraMap k E)
local instance : IsScalarTower k E R := IsScalarTower.of_compHom k E R
local instance : IsScalarTower k S R :=
  Algebra.TensorProduct.moduleLeftIsScalarTower (k := k) (A := S) (B := Sᵐᵒᵖ) R
local instance : IsScalarTower k Sᵐᵒᵖ R :=
  Algebra.TensorProduct.moduleRightIsScalarTower (k := k) (A := S) (B := Sᵐᵒᵖ) R
local instance : SMulCommClass S Sᵐᵒᵖ R :=
  Algebra.TensorProduct.moduleSMulCommClass (k := k) (A := S) (B := Sᵐᵒᵖ) R
/-- On restricted forms the right action is precomposition on their arguments. -/
local instance : Module Sᵐᵒᵖ (D R) := BimoduleRightDual.rightModule S R
local instance : IsScalarTower k Sᵐᵒᵖ (D R) := BimoduleRightDual.rightIsScalarTower k S R
local instance : SMulCommClass S Sᵐᵒᵖ (D R) := BimoduleRightDual.smulCommClass S R
/-- Dual actions on forms restricted to the relation subbimodule. -/
local instance : Module E (D R) := TensorProduct.Algebra.module

private def relationInclusion : R →ₗ[Sᵐᵒᵖ] T where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' a x := by
    rw [RingHom.id_apply, Algebra.TensorProduct.smul_moduleRight, Submodule.coe_smul,
      TensorProduct.Algebra.smul_def, one_smul]

private theorem coe_smul_relation (s : S) (r : R) : ((s • r : R) : T) = s • (r : T) := by
  rw [Algebra.TensorProduct.smul_moduleLeft, Submodule.coe_smul,
    TensorProduct.Algebra.smul_def, one_smul]

/-- Restriction of right-linear forms to the relations is an enveloping-algebra map. -/
def restrictDual : D T →ₗ[E] D R :=
  Algebra.TensorProduct.linearMapOfFactors (D T) (LinearMap.lcomp k S (relationInclusion R))
    (fun s f ↦ by
      simpa only [TensorProduct.Algebra.smul_def, one_smul, LinearMap.lcomp_apply'] using
        (LinearMap.ext fun r ↦ rfl :
          (s • f).comp (relationInclusion R) = s • f.comp (relationInclusion R)))
    (fun b f ↦ by
      simp only [TensorProduct.Algebra.smul_def, one_smul, LinearMap.lcomp_apply']
      apply LinearMap.ext
      intro r
      simp only [LinearMap.comp_apply]
      rw [← op_unop b, OppositeDual.rightDualModule_smul_apply]
      have h := OppositeDual.rightDualModule_smul_apply S S (↥R) b.unop
        (f.comp (relationInclusion R)) r
      exact (congrArg f (coe_smul_relation R b.unop r).symm).trans h.symm)

/-- The restricted form agrees with the original form at every relation. -/
@[simp]
theorem restrictDual_apply (f : D T) (r : R) : restrictDual R f r = f (r : T) := by
  rw [restrictDual, Algebra.TensorProduct.linearMapOfFactors_apply, LinearMap.lcomp_apply]
  rfl

/-- Restriction is zero exactly when the form vanishes on every relation. -/
theorem restrictDual_eq_zero_iff (f : D T) : restrictDual R f = 0 ↔ ∀ r ∈ R, f r = 0 := by
  constructor
  · intro h r hr
    simpa only [restrictDual_apply, LinearMap.zero_apply] using LinearMap.congr_fun h ⟨r, hr⟩
  · intro h
    exact LinearMap.ext fun r ↦ by
      simpa only [restrictDual_apply, LinearMap.zero_apply] using h r r.property

/-- The orthogonal relations in the reversed dual tensor square. -/
def orthogonal : Relations k S (D V) :=
  LinearMap.ker ((restrictDual R).comp (BimoduleRightDual.tensorBimoduleMap k S V V))

/-- For a finite projective right module this is transport of the restriction kernel
along the order-reversing duality equivalence. -/
theorem orthogonal_eq_comap_ker [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V] :
    orthogonal R = (LinearMap.ker (restrictDual R)).comap
      (BimoduleRightDual.tensorBimoduleEquiv k S V V).toLinearMap := by
  rw [BimoduleRightDual.tensorBimoduleEquiv_toLinearMap]
  rfl

/-- Membership means vanishing on every original relation under ordered evaluation. -/
theorem mem_orthogonal_iff (z : U) : z ∈ orthogonal R ↔
    ∀ r ∈ R, BimoduleRightDual.tensorBimoduleMap k S V V z r = 0 := by
  rw [orthogonal, LinearMap.mem_ker, LinearMap.comp_apply, restrictDual_eq_zero_iff]

/-- A pure dual tensor is restricted in the order `f (g x • y)`. -/
theorem restrictDual_tmul_tmul (f g : D V) (x y : V)
    (hr : BalancedTensorProduct.tmul k S x y ∈ R) :
    restrictDual R (BimoduleRightDual.tensorBimoduleMap k S V V
      (BalancedTensorProduct.tmul k S f g)) ⟨BalancedTensorProduct.tmul k S x y, hr⟩ =
      f (g x • y) := by
  rw [restrictDual_apply, BimoduleRightDual.tensorBimoduleMap_tmul_tmul]

variable (k S V)

/-- With zero original relations, every dual tensor is a relation. -/
@[simp] theorem orthogonal_bot : orthogonal (⊥ : Relations k S V) = ⊤ := by
  apply top_unique
  intro z _
  rw [mem_orthogonal_iff]
  rintro r (rfl : r = 0)
  exact map_zero _

/-- For the full relation space, the surviving orthogonal is precisely the pairing's kernel. -/
theorem orthogonal_top_eq_ker : orthogonal (⊤ : Relations k S V) =
    LinearMap.ker (BimoduleRightDual.tensorBimoduleMap k S V V) := by
  ext z
  rw [mem_orthogonal_iff, LinearMap.mem_ker]
  exact ⟨fun h ↦ LinearMap.ext fun r ↦ h r trivial, fun h r _ ↦ LinearMap.congr_fun h r⟩

/-- The full relation space has zero orthogonal exactly when the ordered pairing is injective. -/
theorem orthogonal_top_eq_bot_iff : orthogonal (⊤ : Relations k S V) = ⊥ ↔
    Function.Injective (BimoduleRightDual.tensorBimoduleMap k S V V) := by
  rw [orthogonal_top_eq_ker, LinearMap.ker_eq_bot]

/-- Finite projectivity on the right makes the ordered comparison an equivalence. -/
@[simp] theorem orthogonal_top [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V] :
    orthogonal (⊤ : Relations k S V) = ⊥ := by
  apply (orthogonal_top_eq_bot_iff k S V).2
  rw [← BimoduleRightDual.tensorBimoduleEquiv_toLinearMap]
  exact (BimoduleRightDual.tensorBimoduleEquiv k S V V).injective

variable {k S V}

/-- The ordinary right quadratic dual, presented by the orthogonal relation subbimodule. -/
abbrev rightQuadraticDual := RelativeQuadraticAlgebra (orthogonal R)

end TauCeti.RelativeQuadraticAlgebra
