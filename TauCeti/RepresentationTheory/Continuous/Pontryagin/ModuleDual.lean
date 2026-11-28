/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Topology.Algebra.Module.PontryaginDual.Duality

/-!
# Contragredient group actions on coefficient-linear Pontryagin duals

Given `ρ : ContRepresentation R G M`—which, following Mathlib's convention, equips each `g : G`
with a continuous `R`-linear action operator `ρ g : M →L[R] M` without assuming joint continuity of
`G × M → M`—this file defines the contragredient `ContRepresentation` `ρ.contragredient E` on
`ModulePontryaginDual R E M` via `(g · φ)(x) = φ(ρ g⁻¹ x)` and functoriality
`f.contragredient E` on continuous intertwining maps.

Joint continuity `(g, φ) ↦ ρ.contragredient E g φ` is proved separately when `G` has continuous
inversion and `ρ` acts jointly continuously on `M`
(`ContRepresentation.continuous_contragredient_action_of_discrete` for discrete `M`;
`ContRepresentation.continuous_contragredient_action_of_compact` for compact `M` and discrete `E`).
We also establish central-character inversion, and `G`-equivariant biduality and full faithfulness
on the corresponding categories of continuous `G`-representations (with operatorwise continuity).

## References

* V. Paškūnas, *The image of Colmez's Montreal functor*, Publ. Math. IHÉS 118 (2013), §2.
-/

public section

universe u v w w'

open scoped ContRepresentation

section Contragredient

open TauCeti TauCeti.ModulePontryaginDual

variable {R : Type u} {G : Type*} {M : Type w} {N : Type w'}
  [CommRing R] [Group G]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]

/-- The contragredient continuous representation of `G` on `ModulePontryaginDual R E M`, given by
`(g · φ)(x) = φ(ρ g⁻¹ x)`. Following Mathlib's `ContRepresentation`, this asserts that each
group element acts by a continuous `R`-linear operator; for joint continuity of the `G`-action, see
`ContRepresentation.continuous_contragredient_action_of_discrete` and
`ContRepresentation.continuous_contragredient_action_of_compact`. -/
def ContRepresentation.contragredient (ρ : ContRepresentation R G M) (E : Type v)
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] :
    ContRepresentation R G (ModulePontryaginDual R E M) where
  toMonoidHom :=
    { toFun := fun g ↦ (ρ g⁻¹).pontryaginDualMap (E := E)
      map_one' := by ext φ x; simp
      map_mul' := fun g h ↦ by ext φ x; simp [mul_inv_rev, map_mul] }

@[simp] theorem ContRepresentation.contragredient_apply (ρ : ContRepresentation R G M)
    (E : Type v) [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] (g : G) (φ : ModulePontryaginDual R E M) (x : M) :
    ρ.contragredient E g φ x = φ (ρ g⁻¹ x) :=
  (ρ g⁻¹).pontryaginDualMap_apply φ x

/-- A continuous intertwining map dualizes to one between the contragredient representations. -/
def ContIntertwiningMap.contragredient {ρ₁ : ContRepresentation R G M}
    {ρ₂ : ContRepresentation R G N} (f : ρ₁ →ⁱL ρ₂) (E : Type v)
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] :
    ρ₂.contragredient E →ⁱL ρ₁.contragredient E where
  toContinuousLinearMap := f.toContinuousLinearMap.pontryaginDualMap (E := E)
  isIntertwining' g := by
    ext ψ x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pontryaginDualMap_apply,
      ContRepresentation.contragredient_apply, ContIntertwiningMap.toContinuousLinearMap_apply]
    rw [f.isIntertwining g⁻¹ x]

@[simp] theorem ContIntertwiningMap.contragredient_apply {ρ₁ : ContRepresentation R G M}
    {ρ₂ : ContRepresentation R G N} (f : ρ₁ →ⁱL ρ₂) (E : Type v)
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] (ψ : ModulePontryaginDual R E N) (x : M) :
    f.contragredient E ψ x = ψ (f x) :=
  f.toContinuousLinearMap.pontryaginDualMap_apply ψ x

@[simp] theorem ContIntertwiningMap.contragredient_id (ρ : ContRepresentation R G M) (E : Type v)
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] :
    (ContIntertwiningMap.id : ρ →ⁱL ρ).contragredient E = ContIntertwiningMap.id := by
  ext φ x; simp [ContIntertwiningMap.toContinuousLinearMap_apply]; rfl

@[simp] theorem ContIntertwiningMap.contragredient_comp {P : Type*}
    [AddCommGroup P] [Module R P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    {ρ₁ : ContRepresentation R G M} {ρ₂ : ContRepresentation R G N}
    {ρ₃ : ContRepresentation R G P} (f : ρ₂ →ⁱL ρ₃) (g : ρ₁ →ⁱL ρ₂) (E : Type v)
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] :
    (f.comp g).contragredient E = (g.contragredient E).comp (f.contragredient E) := by
  ext φ x; simp [ContIntertwiningMap.toContinuousLinearMap_apply]; rfl

/-- Evaluation into the double dual intertwines `ρ` with its double contragredient. -/
theorem ContRepresentation.contragredient_contragredient_eval (ρ : ContRepresentation R G M)
    (E : Type v) [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] (g : G) (x : M) :
    (ρ.contragredient E).contragredient E g (eval R E M x) = eval R E M (ρ g x) :=
  ModulePontryaginDual.ext fun _ ↦ by simp

/-- Scalar action by a unit `u : Rˣ` on `M` dualizes to scalar action by `u⁻¹` on `M^∨`. -/
theorem ContRepresentation.contragredient_eq_inv_smul (ρ : ContRepresentation R G M) (E : Type v)
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] {g : G} {u : Rˣ}
    (hg : ∀ x : M, ρ g x = (u : R) • x) (φ : ModulePontryaginDual R E M) :
    ρ.contragredient E g φ = ((u⁻¹ : Rˣ) : R) • φ := by
  ext x
  have hmul : (u : R) • ρ g⁻¹ x = x := by
    rw [← hg, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hinv : ρ g⁻¹ x = ((u⁻¹ : Rˣ) : R) • x := by
    rw [← one_smul R (ρ g⁻¹ x), ← Units.inv_mul u, mul_smul, hmul]
  rw [ρ.contragredient_apply, hinv, map_smul, ModulePontryaginDual.smul_apply]

section JointContinuity

variable [TopologicalSpace G] [ContinuousInv G]

/-- If `G` has continuous inversion, `M` is discrete, and `G` acts jointly continuously on `M`,
then the contragredient action of `G` on `ModulePontryaginDual R E M` is jointly continuous. -/
theorem ContRepresentation.continuous_contragredient_action_of_discrete
    (ρ : ContRepresentation R G M) (E : Type v) [AddCommGroup E] [Module R E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul R E] [DiscreteTopology M]
    (hρ : Continuous (fun p : G × M ↦ ρ p.1 p.2)) :
    Continuous (fun p : G × ModulePontryaginDual R E M ↦ ρ.contragredient E p.1 p.2) :=
  have heval : Continuous fun p : M × ModulePontryaginDual R E M ↦ p.2 p.1 :=
    continuous_prod_of_discrete_left.mpr fun m ↦ continuous_eval_const m
  continuous_of_continuous_eval fun x ↦
    (heval.comp <|
      (hρ.comp ((continuous_inv.comp continuous_fst).prodMk (continuous_const (y := x)))).prodMk
        continuous_snd).congr fun _ ↦ (ρ.contragredient_apply E _ _ _).symm

/-- If `G` has continuous inversion, `M` is compact, `E` is discrete, and `G` acts jointly
continuously on `M`, then the contragredient action of `G` on `ModulePontryaginDual R E M` is
jointly continuous. -/
theorem ContRepresentation.continuous_contragredient_action_of_compact
    (ρ : ContRepresentation R G M) (E : Type v) [AddCommGroup E] [Module R E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul R E] [CompactSpace M]
    [DiscreteTopology E] (hρ : Continuous (fun p : G × M ↦ ρ p.1 p.2)) :
    Continuous (fun p : G × ModulePontryaginDual R E M ↦ ρ.contragredient E p.1 p.2) :=
  continuous_prod_of_discrete_right.mpr fun φ ↦
    isInducing_toContinuousMap.continuous_iff.mpr <|
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        ((map_continuous φ).comp
          (hρ.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd))).congr
            fun _ ↦ by simp [Function.uncurry]

/-- If `G` has continuous inversion, `M` is compact, `E` is discrete, and `G` acts jointly
continuously on `M`, then every level set `{g : G | ρ.contragredient E g φ = ψ}` is open in
`G`. -/
theorem ContRepresentation.isOpen_setOf_contragredient_eq_of_compact (ρ : ContRepresentation R G M)
    (E : Type v) [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] [CompactSpace M] [DiscreteTopology E]
    (hρ : Continuous (fun p : G × M ↦ ρ p.1 p.2))
    (φ ψ : ModulePontryaginDual R E M) : IsOpen {g : G | ρ.contragredient E g φ = ψ} :=
  (isOpen_discrete {ψ}).preimage
    ((ρ.continuous_contragredient_action_of_compact E hρ).comp
      (continuous_id.prodMk continuous_const))

/-- If `G` has continuous inversion, `M` is compact, `E` is discrete, and `G` acts jointly
continuously on `M`, then every element of `ModulePontryaginDual R E M` has an open stabilizer in
`G`. -/
theorem ContRepresentation.isOpen_stabilizer_contragredient_of_compact
    (ρ : ContRepresentation R G M) (E : Type v) [AddCommGroup E] [Module R E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul R E] [CompactSpace M]
    [DiscreteTopology E] (hρ : Continuous (fun p : G × M ↦ ρ p.1 p.2))
    (φ : ModulePontryaginDual R E M) : IsOpen {g : G | ρ.contragredient E g φ = φ} :=
  ρ.isOpen_setOf_contragredient_eq_of_compact E hρ φ φ

end JointContinuity

end Contragredient

section PrecompContragredient

open TauCeti

/-- The contragredient continuous `B`-linear representation of `G` on
`PrecompModulePontryaginDual R B E M`, given by `(g · ψ)(x) = ψ(ρ g⁻¹ x)`. -/
def ContRepresentation.contragredientPrecomp {B G M : Type*} [CommRing B] [Group G]
    [AddCommGroup M] [Module B M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul B M]
    (ρ : ContRepresentation B G M) (R : Type u) (E : Type v)
    [CommSemiring R] [Algebra R B] [Module R M] [IsScalarTower R B M]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E] :
    ContRepresentation B G (PrecompModulePontryaginDual R B E M) where
  toMonoidHom :=
    { toFun := fun g ↦ (ρ g⁻¹).pontryaginDualPrecompMap (R := R) (E := E)
      map_one' := by ext ψ x; simp
      map_mul' := fun g h ↦ by ext ψ x; simp [mul_inv_rev, map_mul] }

@[simp] theorem ContRepresentation.contragredientPrecomp_apply {B G M : Type*}
    [CommRing B] [Group G] [AddCommGroup M] [Module B M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul B M]
    (ρ : ContRepresentation B G M) (R : Type u) (E : Type v)
    [CommSemiring R] [Algebra R B] [Module R M] [IsScalarTower R B M]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (g : G) (ψ : PrecompModulePontryaginDual R B E M) (x : M) :
    ρ.contragredientPrecomp R E g ψ x = ψ (ρ g⁻¹ x) :=
  (ρ g⁻¹).pontryaginDualPrecompMap_apply (R := R) (E := E) ψ x

end PrecompContragredient

namespace TauCeti.ModulePontryaginDual

section Basic

variable {R : Type u} (E : Type v) {G : Type*} {M : Type w} {N : Type w'}
  [CommRing R] [Group G]
  [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul R E]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]

/-- Full faithfulness of `ContIntertwiningMap.contragredient` follows from bijectivity of
`ContinuousLinearMap.pontryaginDualMap` via `ContIntertwiningMap.toContinuousLinearMap`
injectivity. -/
private theorem contIntertwiningMap_contragredient_bijective_of_pontryaginDualMap_bijective
    {ρ₁ : ContRepresentation R G M} {ρ₂ : ContRepresentation R G N}
    (hbij : Function.Bijective
      (ContinuousLinearMap.pontryaginDualMap (R := R) (E := E) (M := M) (N := N))) :
    Function.Bijective
      (ContIntertwiningMap.contragredient (E := E) (ρ₁ := ρ₁) (ρ₂ := ρ₂)) := by
  refine ⟨fun f₁ f₂ h ↦ ContIntertwiningMap.ext <|
      hbij.1 (congrArg ContIntertwiningMap.toContinuousLinearMap h), fun g ↦ ?_⟩
  obtain ⟨f₀, hf₀⟩ := hbij.2 g.toContinuousLinearMap
  refine ⟨⟨f₀, fun a ↦ hbij.1 <| ContinuousLinearMap.ext fun φ ↦
    ModulePontryaginDual.ext fun x ↦ ?_⟩, ContIntertwiningMap.ext hf₀⟩
  have h1 := DFunLike.congr_fun (DFunLike.congr_fun hf₀ (ρ₂.contragredient E a⁻¹ φ)) x
  have h2 := DFunLike.congr_fun (DFunLike.congr_fun hf₀ φ) (ρ₁ a x)
  have h3 := DFunLike.congr_fun (g.isIntertwining a⁻¹ φ) x
  simp only [ContinuousLinearMap.pontryaginDualMap_apply, ContinuousLinearMap.comp_apply,
    ContRepresentation.contragredient_apply, inv_inv,
    ContIntertwiningMap.toContinuousLinearMap_apply] at h1 h2 h3 ⊢
  exact (h1.trans (h3.trans h2.symm)).symm

/-- Lift a continuous biduality equivalence `N ≃L[R] (N^∨)^∨` whose underlying map is evaluation
to a `G`-equivariant equivalence `ρ.Equiv ((ρ.contragredient E).contragredient E)`. -/
private noncomputable def evalEquivRepOfEvalEquiv
    {P : Type*} [AddCommGroup P] [Module R P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    (ρ : ContRepresentation R G P)
    (e : P ≃L[R] ModulePontryaginDual R E (ModulePontryaginDual R E P))
    (he : ∀ x φ, e x φ = φ x) :
    ρ.Equiv ((ρ.contragredient E).contragredient E) :=
  ContRepresentation.Equiv.mk e fun g ↦ by
    have heval (y : P) : (e : P → ModulePontryaginDual R E _) y = eval R E P y :=
      ext fun φ ↦ (he y φ).trans (eval_apply y φ).symm
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, heval]
    exact (ρ.contragredient_contragredient_eval E g x).symm

end Basic

section CompactBiduality

variable {R : Type u} (E : Type v) {G : Type*}
  [CommRing R] [TopologicalSpace R] [CompactSpace R] [Group G]
  [AddCommGroup E] [Module R E] [TopologicalSpace E] [DiscreteTopology E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul R E] [Module.Injective R E] [Small.{v} R]
  (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1)
include hE

/-- `G`-equivariant biduality for a compact `ContRepresentation` (operatorwise continuous
`G`-action, without assuming joint continuity on `G × N`). -/
noncomputable def evalEquivOfCompactRep
    {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    (hN : IsCompactModule R N) (ρ : ContRepresentation R G N) :
    ρ.Equiv ((ρ.contragredient E).contragredient E) :=
  evalEquivRepOfEvalEquiv E ρ (evalEquivOfCompact (E := E) hE hN) (evalEquivOfCompact_apply hE hN)

@[simp] theorem evalEquivOfCompactRep_apply
    {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    (hN : IsCompactModule R N) (ρ : ContRepresentation R G N) (x : N)
    (φ : ModulePontryaginDual R E N) :
    evalEquivOfCompactRep E hE hN ρ x φ = φ x := evalEquivOfCompact_apply hE hN x φ

/-- Naturality of `evalEquivOfCompactRep` under continuous intertwining maps. -/
theorem evalEquivOfCompactRep_comp {N₁ N₂ : Type*}
    [AddCommGroup N₁] [Module R N₁] [TopologicalSpace N₁] [IsTopologicalAddGroup N₁]
    [AddCommGroup N₂] [Module R N₂] [TopologicalSpace N₂] [IsTopologicalAddGroup N₂]
    (hN₁ : IsCompactModule R N₁) (hN₂ : IsCompactModule R N₂)
    {ρ₁ : ContRepresentation R G N₁} {ρ₂ : ContRepresentation R G N₂} (f : ρ₁ →ⁱL ρ₂) :
    (evalEquivOfCompactRep E hE hN₂ ρ₂).toContIntertwiningMap.comp f =
      ((f.contragredient E).contragredient E).comp
        (evalEquivOfCompactRep E hE hN₁ ρ₁).toContIntertwiningMap :=
  ContIntertwiningMap.ext <| ContinuousLinearMap.ext fun x ↦ ext fun φ ↦ by
    dsimp [evalEquivOfCompactRep, evalEquivRepOfEvalEquiv, ContRepresentation.Equiv.mk]
    simp [ContIntertwiningMap.toContinuousLinearMap_apply]

/-- Full faithfulness of `ContIntertwiningMap.contragredient` on compact `ContRepresentation`s
(operatorwise continuous `G`-actions). -/
theorem contIntertwiningMap_contragredient_bijective_of_compact {N₁ N₂ : Type*}
    [AddCommGroup N₁] [Module R N₁] [TopologicalSpace N₁] [IsTopologicalAddGroup N₁]
    [AddCommGroup N₂] [Module R N₂] [TopologicalSpace N₂] [IsTopologicalAddGroup N₂]
    (hN₁ : IsCompactModule R N₁) (hN₂ : IsCompactModule R N₂)
    (ρ₁ : ContRepresentation R G N₁) (ρ₂ : ContRepresentation R G N₂) :
    Function.Bijective
      (ContIntertwiningMap.contragredient (E := E) (ρ₁ := ρ₁) (ρ₂ := ρ₂)) :=
  contIntertwiningMap_contragredient_bijective_of_pontryaginDualMap_bijective E
    (pontryaginDualMap_bijective_of_compact hE hN₁ hN₂)

end CompactBiduality

section DiscreteBiduality

variable {R : Type u} (E : Type v) {G : Type*}
  [CommRing R] [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R] [Group G]
  [AddCommGroup E] [Module R E] [TopologicalSpace E] [DiscreteTopology E]
  [ContinuousSMul R E] [Module.Injective R E] [Small.{v} R]
  (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1)
include hE

/-- `G`-equivariant biduality for a discrete `ContRepresentation` (operatorwise continuous
`G`-action) with continuous `R`-action. -/
noncomputable def evalEquivOfDiscreteRep
    {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul R M] (ρ : ContRepresentation R G M) :
    ρ.Equiv ((ρ.contragredient E).contragredient E) :=
  evalEquivRepOfEvalEquiv E ρ (evalEquivOfDiscrete (E := E) hE) (evalEquivOfDiscrete_apply hE)

@[simp] theorem evalEquivOfDiscreteRep_apply
    {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul R M] (ρ : ContRepresentation R G M) (x : M) (φ : ModulePontryaginDual R E M) :
    evalEquivOfDiscreteRep E hE ρ x φ = φ x := evalEquivOfDiscrete_apply hE x φ

/-- Naturality of `evalEquivOfDiscreteRep` under continuous intertwining maps. -/
theorem evalEquivOfDiscreteRep_comp {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [ContinuousSMul R M₁]
    [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [ContinuousSMul R M₂]
    {ρ₁ : ContRepresentation R G M₁} {ρ₂ : ContRepresentation R G M₂} (f : ρ₁ →ⁱL ρ₂) :
    (evalEquivOfDiscreteRep E hE ρ₂).toContIntertwiningMap.comp f =
      ((f.contragredient E).contragredient E).comp
        (evalEquivOfDiscreteRep E hE ρ₁).toContIntertwiningMap :=
  ContIntertwiningMap.ext <| ContinuousLinearMap.ext fun x ↦ ext fun φ ↦ by
    dsimp [evalEquivOfDiscreteRep, evalEquivRepOfEvalEquiv, ContRepresentation.Equiv.mk]
    simp [ContIntertwiningMap.toContinuousLinearMap_apply]

/-- Full faithfulness of `ContIntertwiningMap.contragredient` on discrete `ContRepresentation`s
(operatorwise continuous `G`-actions) with continuous `R`-action. -/
theorem contIntertwiningMap_contragredient_bijective_of_discrete {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [ContinuousSMul R M₁]
    [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [ContinuousSMul R M₂]
    (ρ₁ : ContRepresentation R G M₁) (ρ₂ : ContRepresentation R G M₂) :
    Function.Bijective
      (ContIntertwiningMap.contragredient (E := E) (ρ₁ := ρ₁) (ρ₂ := ρ₂)) :=
  contIntertwiningMap_contragredient_bijective_of_pontryaginDualMap_bijective E
    (pontryaginDualMap_bijective_of_discrete hE)

end DiscreteBiduality

end TauCeti.ModulePontryaginDual
