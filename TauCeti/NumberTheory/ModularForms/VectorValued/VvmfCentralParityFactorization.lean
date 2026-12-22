/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Involution
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.RepresentationTheory.Submodule

/-!
# Central parity factorization of vector-valued automorphic functions

This file isolates the algebra forced by a central element of order two.  It is stated for an
arbitrary group action, so the modular-form application takes the group to be a finite-index
subgroup of `SL(2, ℤ)`, the distinguished element to be `-I`, and the acted-on space to be the
upper half-plane.  For `SL(2, ℤ)` it also shows that, on a finite-dimensional normed space,
holomorphy into the central eigenspace and boundedness or vanishing of every weight-`k` slash
transform at `i∞` (the all-cusp conditions) are equivalent for a covariant function and for its
eigenspace-valued factor.

The key point is that the conclusion concerns the span of the actual values.  No hypothesis says
that those values span the ambient representation.
-/

public section

noncomputable section

namespace TauCeti.VvmfCentralParity

open scoped Manifold MatrixGroups ModularForm Topology UpperHalfPlane

variable {G X V : Type*} [Group G] [MulAction G X]
  [AddCommGroup V] [Module ℂ V]

/-- The sign `(-1)^k` of an integral weight. -/
def weightSign (k : ℤ) : ℂ := (-1 : ℂ) ^ k

@[simp]
theorem weightSign_mul_self (k : ℤ) : weightSign k * weightSign k = 1 := by
  rw [weightSign, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + k = 2 * k by omega,
    zpow_mul]
  norm_num

@[simp]
theorem weightSign_add_two_mul (k j : ℤ) : weightSign (k + 2 * j) = weightSign k := by
  change (-1 : ℂ) ^ (k + 2 * j) = (-1 : ℂ) ^ k
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
  norm_num

/-- Odd integral weights have central sign `-1`. -/
theorem weightSign_eq_neg_one_of_odd {k : ℤ} (hk : Odd k) : weightSign k = -1 := by
  obtain ⟨j, rfl⟩ := hk
  simp [weightSign, zpow_add₀, zpow_mul]

/-- The endomorphism supplied by the distinguished central group element. -/
@[expose] def centralEnd (ρ : Representation ℂ G V) (z : G) : Module.End ℂ V := ρ z

/-- A representation sends an element of order two to an involution. -/
theorem centralEnd_involutive (ρ : Representation ℂ G V) {z : G} (hz : z * z = 1) :
    Function.Involutive (centralEnd ρ z) := by
  intro v
  change ((ρ z) * (ρ z)) v = v
  rw [← ρ.map_mul, hz, ρ.map_one]
  simp

/-- The central endomorphism commutes with every operator in the representation. -/
theorem centralEnd_commute (ρ : Representation ℂ G V) {z : G}
    (hz : ∀ g, z * g = g * z) (g : G) :
    centralEnd ρ z * ρ g = ρ g * centralEnd ρ z := by
  rw [centralEnd, ← ρ.map_mul, ← ρ.map_mul, hz]

/-- The central eigenspace of sign `ε`. -/
@[expose] def centralEigenspace (ρ : Representation ℂ G V) (z : G) (ε : ℂ) : Submodule ℂ V :=
  (centralEnd ρ z).eigenspace ε

/-- The native projection `½ (I + ε C)` onto the central `ε`-eigenspace. -/
def centralProjection (ρ : Representation ℂ G V) {z : G} (hz : z * z = 1)
    {ε : ℂ} (hε : ε * ε = 1) : V →ₗ[ℂ] centralEigenspace ρ z ε :=
  Module.End.eigenProjOfInvolutive (centralEnd_involutive ρ hz) hε

/-- The central projection regarded as an endomorphism of the ambient representation. -/
@[expose] def centralProjectionEnd (ρ : Representation ℂ G V) {z : G} (hz : z * z = 1)
    {ε : ℂ} (hε : ε * ε = 1) : Module.End ℂ V :=
  (centralEigenspace ρ z ε).subtype.comp (centralProjection ρ hz hε)

@[simp]
theorem centralProjection_coe_apply (ρ : Representation ℂ G V) {z : G}
    (hz : z * z = 1) {ε : ℂ} (hε : ε * ε = 1) (v : V) :
    (centralProjection ρ hz hε v : V) = (2 : ℂ)⁻¹ • (v + ε • centralEnd ρ z v) := by
  rw [← invOf_eq_inv]
  exact
    Module.End.coe_eigenProjOfInvolutive_apply (centralEnd_involutive ρ hz) hε v

/-- The central projection fixes every vector in its central eigenspace. -/
@[simp]
theorem centralProjection_apply_of_mem (ρ : Representation ℂ G V) {z : G}
    (hz : z * z = 1) {ε : ℂ} (hε : ε * ε = 1)
    (v : centralEigenspace ρ z ε) : centralProjection ρ hz hε v = v :=
  Module.End.eigenProjOfInvolutive_apply_of_mem (centralEnd_involutive ρ hz) hε v

/-- The ambient range of the central projection is exactly the matching central eigenspace. -/
theorem range_centralProjectionEnd (ρ : Representation ℂ G V) {z : G}
    (hz : z * z = 1) {ε : ℂ} (hε : ε * ε = 1) :
    LinearMap.range (centralProjectionEnd ρ hz hε) = centralEigenspace ρ z ε := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact (centralProjection ρ hz hε v).property
  · intro v hv
    refine ⟨v, ?_⟩
    change (centralProjection ρ hz hε v : V) = v
    simpa using congrArg Subtype.val
      (centralProjection_apply_of_mem ρ hz hε ⟨v, hv⟩)

/-- The two central projections add to the identity. -/
theorem centralProjection_add_neg (ρ : Representation ℂ G V) {z : G}
    (hz : z * z = 1) {ε : ℂ} (hε : ε * ε = 1) (v : V) :
    (centralProjection ρ hz hε v : V) +
        centralProjection ρ hz (show -ε * -ε = 1 by simpa using hε) v = v :=
  Module.End.eigenProjOfInvolutive_add_eigenProjOfInvolutive_neg
    (centralEnd_involutive ρ hz) hε (by simpa using hε) v

/-- The central eigenspaces are invariant under the whole representation. -/
theorem centralEigenspace_stable (ρ : Representation ℂ G V) {z : G}
    (hz : ∀ g, z * g = g * z) (ε : ℂ) (g : G) :
    centralEigenspace ρ z ε ≤ Submodule.comap (ρ g) (centralEigenspace ρ z ε) := by
  intro v hv
  rw [centralEigenspace, Module.End.mem_eigenspace_iff] at hv
  change ρ g v ∈ centralEigenspace ρ z ε
  rw [centralEigenspace, Module.End.mem_eigenspace_iff]
  change centralEnd ρ z (ρ g v) = _
  rw [← mul_apply_eq_comp, centralEnd_commute ρ hz g, mul_apply_eq_comp, hv,
    LinearMap.map_smul]

/-- The representation restricted to a central eigenspace. -/
@[expose] def restrictedRepresentation (ρ : Representation ℂ G V) {z : G}
    (hz : ∀ g, z * g = g * z) (ε : ℂ) :
    Representation ℂ G (centralEigenspace ρ z ε) :=
  ρ.subrepresentation (centralEigenspace ρ z ε) (centralEigenspace_stable ρ hz ε)

/-- The exact covariance equation, stated as an adapter for an existing function rather than a
second automorphic-form carrier. -/
def IsCovariant (ρ : Representation ℂ G V) (factor : G → X → ℂ) (F : X → V) : Prop :=
  ∀ g x, F (g • x) = factor g x • ρ g (F x)

/-- The actual slash law at a central element fixing the domain forces every value into the
matching central eigenspace. -/
theorem value_mem_centralEigenspace {ρ : Representation ℂ G V} {z : G} {ε : ℂ}
    (hε : ε * ε = 1) {factor : G → X → ℂ} {F : X → V}
    (hF : IsCovariant ρ factor F) (hzX : ∀ x : X, z • x = x)
    (hzFactor : ∀ x : X, factor z x = ε) (x : X) :
    F x ∈ centralEigenspace ρ z ε := by
  rw [centralEigenspace, Module.End.mem_eigenspace_iff]
  have h := hF z x
  rw [hzX, hzFactor] at h
  have h' := congrArg (ε • ·) h
  change ρ z (F x) = ε • F x
  simpa only [smul_smul, hε, one_smul] using h'.symm

/-- Restrict a function whose values have compatible parity to the central eigenspace. -/
@[expose] def restrictToCentralEigenspace {ρ : Representation ℂ G V} {z : G} {ε : ℂ}
    (F : X → V) (hF : ∀ x, F x ∈ centralEigenspace ρ z ε) :
    X → centralEigenspace ρ z ε := fun x ↦ ⟨F x, hF x⟩

omit [MulAction G X] in
/-- Inclusion after restriction is exactly the original function. -/
@[simp]
theorem coe_restrictToCentralEigenspace {ρ : Representation ℂ G V} {z : G}
    {ε : ℂ} (F : X → V) (hF : ∀ x, F x ∈ centralEigenspace ρ z ε) (x : X) :
    (restrictToCentralEigenspace F hF x : V) = F x := rfl

/-- Inclusion of an eigenspace-valued function into the ambient representation. -/
@[expose] def includeFromCentralEigenspace {ρ : Representation ℂ G V} {z : G} {ε : ℂ}
    (F : X → centralEigenspace ρ z ε) : X → V := fun x ↦ F x

/-- Restriction and inclusion give inverse equivalences between compatible ambient functions and
functions valued in the central eigenspace. -/
def centralFunctionEquiv (ρ : Representation ℂ G V) (z : G) (ε : ℂ) :
    {F : X → V // ∀ x, F x ∈ centralEigenspace ρ z ε} ≃
      (X → centralEigenspace ρ z ε) where
  toFun F := restrictToCentralEigenspace F F.property
  invFun F := ⟨includeFromCentralEigenspace F, fun x ↦ (F x).property⟩
  left_inv _F := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _F := funext fun _ ↦ Subtype.ext rfl

/-- Covariance restricts to the invariant central eigenspace. -/
theorem restrict_isCovariant {ρ : Representation ℂ G V} {z : G}
    (hz : ∀ g, z * g = g * z) {ε : ℂ} {factor : G → X → ℂ} {F : X → V}
    (hF : IsCovariant ρ factor F) (hmem : ∀ x, F x ∈ centralEigenspace ρ z ε) :
    IsCovariant (restrictedRepresentation ρ hz ε) factor
      (restrictToCentralEigenspace F hmem) := by
  intro g x
  apply Subtype.ext
  exact hF g x

/-- Covariance for the restricted representation remains covariance after inclusion. -/
theorem include_isCovariant {ρ : Representation ℂ G V} {z : G}
    (hz : ∀ g, z * g = g * z) {ε : ℂ} {factor : G → X → ℂ}
    {F : X → centralEigenspace ρ z ε}
    (hF : IsCovariant (restrictedRepresentation ρ hz ε) factor F) :
    IsCovariant ρ factor (includeFromCentralEigenspace F) := fun g x ↦
  congrArg Subtype.val (hF g x)

/-! ## The concrete `SL(2, ℤ)` central element -/

/-- The standard integral-weight automorphy factor appearing in Mathlib's native slash law. -/
def sl2AutomorphyFactor (k : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ k

/-- The adapter factor is exactly the factor in Mathlib's native scalar slash equation. -/
theorem scalar_slash_invariant_iff_covariance (k : ℤ) (f : ℍ → ℂ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    (f ∣[k] γ) τ = f τ ↔ f (γ • τ) = sl2AutomorphyFactor k γ τ * f τ := by
  simpa [sl2AutomorphyFactor] using ModularForm.slash_action_eq'_iff k f γ τ

@[simp]
theorem sl2AutomorphyFactor_neg_one (k : ℤ) (τ : ℍ) :
    sl2AutomorphyFactor k (-1 : SL(2, ℤ)) τ = weightSign k := by
  simp [sl2AutomorphyFactor, weightSign]

/-- The concrete `-I` specialization: a weight-`k` vector slash law forces the actual values
into the `(-1)^k` central eigenspace. -/
theorem value_mem_sl2_centralEigenspace (k : ℤ)
    {ρ : Representation ℂ SL(2, ℤ) V} {F : ℍ → V}
    (hF : IsCovariant ρ (sl2AutomorphyFactor k) F) (τ : ℍ) :
    F τ ∈ centralEigenspace ρ (-1 : SL(2, ℤ)) (weightSign k) := by
  exact value_mem_centralEigenspace (weightSign_mul_self k) hF
    (fun x ↦ by simp only [ModularGroup.SL_neg_smul, one_smul])
    (sl2AutomorphyFactor_neg_one k) τ

/-- `-I` is central in `SL(2, ℤ)`. -/
theorem sl2_neg_one_mul_comm (g : SL(2, ℤ)) : (-1 : SL(2, ℤ)) * g = g * -1 := by
  rw [neg_one_mul, mul_neg_one]

/-! ## Holomorphy and the all-cusp conditions

The cusp conditions are stated for the actual weight-`k` slash transforms of `F` by every
`γ ∈ SL(2, ℤ)`, mirroring the condition `∀ γ, IsBoundedAtImInfty (f ∣[k] γ)` for scalar modular
forms; `coord_cuspSlash` identifies each scalar component with Mathlib's slash action.  The
membership of these transforms in the central eigenspace is derived from covariance, and
holomorphy of the eigenspace-valued restriction is obtained by composing with the continuous
central projection. -/

/-- The weight-`k` slash transform of a vector-valued function by `γ ∈ SL(2, ℤ)`, namely
`τ ↦ (cτ + d)⁻ᵏ F (γ • τ)`; its values at `i∞` describe `F` at the cusp `γ • ∞`. -/
@[expose] def cuspSlash {W : Type*} [AddCommGroup W] [Module ℂ W] (k : ℤ) (γ : SL(2, ℤ))
    (F : ℍ → W) : ℍ → W :=
  fun τ ↦ (sl2AutomorphyFactor k γ τ)⁻¹ • F (γ • τ)

/-- Every linear coordinate of a vector slash transform is Mathlib's scalar slash of the
corresponding coordinate. -/
theorem coord_cuspSlash (k : ℤ) (γ : SL(2, ℤ)) (ℓ : V →ₗ[ℂ] ℂ) (F : ℍ → V) (τ : ℍ) :
    ℓ (cuspSlash k γ F τ) = ((fun τ ↦ ℓ (F τ)) ∣[k] γ) τ := by
  rw [ModularForm.SL_slash_apply, cuspSlash, LinearMap.map_smul, smul_eq_mul, mul_comm,
    zpow_neg]
  simp [sl2AutomorphyFactor, UpperHalfPlane.denom]

/-- Slash transforms of a function valued in a central eigenspace stay in that eigenspace. -/
theorem cuspSlash_mem_centralEigenspace {ρ : Representation ℂ G V} {z : G} {ε : ℂ}
    {F : ℍ → V} (hF : ∀ τ, F τ ∈ centralEigenspace ρ z ε) (k : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    cuspSlash k γ F τ ∈ centralEigenspace ρ z ε :=
  Submodule.smul_mem _ _ (hF (γ • τ))

/-- Every slash transform of an actually covariant weight-`k` function lies in the `(-1)^k`
central eigenspace; this is derived from covariance at `-I`, not assumed. -/
theorem cuspSlash_mem_sl2_centralEigenspace (k : ℤ) {ρ : Representation ℂ SL(2, ℤ) V}
    {F : ℍ → V} (hF : IsCovariant ρ (sl2AutomorphyFactor k) F) (γ : SL(2, ℤ)) (τ : ℍ) :
    cuspSlash k γ F τ ∈ centralEigenspace ρ (-1 : SL(2, ℤ)) (weightSign k) :=
  cuspSlash_mem_centralEigenspace (value_mem_sl2_centralEigenspace k hF) k γ τ

/-- Slashing commutes with restriction to the central eigenspace. -/
theorem cuspSlash_restrictToCentralEigenspace {ρ : Representation ℂ G V} {z : G} {ε : ℂ}
    {F : ℍ → V} (hF : ∀ τ, F τ ∈ centralEigenspace ρ z ε) (k : ℤ) (γ : SL(2, ℤ)) :
    cuspSlash k γ (restrictToCentralEigenspace F hF) =
      restrictToCentralEigenspace (cuspSlash k γ F) (cuspSlash_mem_centralEigenspace hF k γ) :=
  rfl

/-- `F` is bounded at every cusp: each weight-`k` slash transform is bounded at `i∞`. -/
def IsBoundedAtAllCusps {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (k : ℤ)
    (F : ℍ → W) : Prop :=
  ∀ γ : SL(2, ℤ), UpperHalfPlane.IsBoundedAtImInfty (cuspSlash k γ F)

/-- `F` vanishes at every cusp: each weight-`k` slash transform tends to zero at `i∞`. -/
def IsZeroAtAllCusps {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (k : ℤ)
    (F : ℍ → W) : Prop :=
  ∀ γ : SL(2, ℤ), UpperHalfPlane.IsZeroAtImInfty (cuspSlash k γ F)

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [MulAction G X] in
/-- The restriction is bounded at `i∞`, for the subspace norm, iff the original function is. -/
theorem isBoundedAtImInfty_restrict_iff {ρ : Representation ℂ G E} {z : G} {ε : ℂ}
    (F : ℍ → E) (hF : ∀ τ, F τ ∈ centralEigenspace ρ z ε) :
    UpperHalfPlane.IsBoundedAtImInfty (restrictToCentralEigenspace F hF) ↔
      UpperHalfPlane.IsBoundedAtImInfty F := by
  simp only [UpperHalfPlane.IsBoundedAtImInfty, Filter.BoundedAtFilter]
  rw [← Asymptotics.isBigO_norm_left, ← Asymptotics.isBigO_norm_left (f' := F)]
  rfl

omit [MulAction G X] in
/-- The restriction tends to zero at `i∞` in the subspace topology iff the original function
does. -/
theorem isZeroAtImInfty_restrict_iff {ρ : Representation ℂ G E} {z : G} {ε : ℂ}
    (F : ℍ → E) (hF : ∀ τ, F τ ∈ centralEigenspace ρ z ε) :
    UpperHalfPlane.IsZeroAtImInfty (restrictToCentralEigenspace F hF) ↔
      UpperHalfPlane.IsZeroAtImInfty F := by
  simp only [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter]
  exact tendsto_subtype_rng

omit [MulAction G X] in
/-- Restriction to the central eigenspace preserves and reflects boundedness at all cusps. -/
theorem isBoundedAtAllCusps_restrict_iff {ρ : Representation ℂ G E} {z : G} {ε : ℂ}
    (k : ℤ) (F : ℍ → E) (hF : ∀ τ, F τ ∈ centralEigenspace ρ z ε) :
    IsBoundedAtAllCusps k (restrictToCentralEigenspace F hF) ↔ IsBoundedAtAllCusps k F :=
  forall_congr' fun γ ↦ by
    rw [cuspSlash_restrictToCentralEigenspace, isBoundedAtImInfty_restrict_iff]

omit [MulAction G X] in
/-- Restriction to the central eigenspace preserves and reflects vanishing at all cusps. -/
theorem isZeroAtAllCusps_restrict_iff {ρ : Representation ℂ G E} {z : G} {ε : ℂ}
    (k : ℤ) (F : ℍ → E) (hF : ∀ τ, F τ ∈ centralEigenspace ρ z ε) :
    IsZeroAtAllCusps k (restrictToCentralEigenspace F hF) ↔ IsZeroAtAllCusps k F :=
  forall_congr' fun γ ↦ by
    rw [cuspSlash_restrictToCentralEigenspace, isZeroAtImInfty_restrict_iff]

omit [MulAction G X] in
/-- On a finite-dimensional space, the restriction to a central eigenspace is holomorphic as a
map into the eigenspace iff the original function is holomorphic into the ambient space.  The
reverse direction composes with the continuous central projection. -/
theorem mdifferentiable_restrict_iff [FiniteDimensional ℂ E] {ρ : Representation ℂ G E}
    {z : G} (hz : z * z = 1) {ε : ℂ} (hε : ε * ε = 1)
    (F : ℍ → E) (hF : ∀ τ, F τ ∈ centralEigenspace ρ z ε) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, centralEigenspace ρ z ε) (restrictToCentralEigenspace F hF) ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) F := by
  constructor
  · intro h
    exact (ContMDiff.mdifferentiable ((centralEigenspace ρ z ε).subtypeL.contMDiff (n := 1))
      one_ne_zero).comp h
  · intro h
    have hproj : restrictToCentralEigenspace F hF =
        LinearMap.toContinuousLinearMap (centralProjection ρ hz hε) ∘ F :=
      funext fun τ ↦ (centralProjection_apply_of_mem ρ hz hε ⟨F τ, hF τ⟩).symm
    rw [hproj]
    exact (ContMDiff.mdifferentiable
      ((LinearMap.toContinuousLinearMap (centralProjection ρ hz hε)).contMDiff (n := 1))
      one_ne_zero).comp h

/-- The concrete weight-`k` consumer: an actually covariant function factors through the
`(-1)^k` central eigenspace as a covariant function for the restricted representation, and its
holomorphy, boundedness at all cusps, and vanishing at all cusps are each equivalent to the same
conditions for the eigenspace-valued factor. -/
theorem sl2_restrict_holomorphic_cusp_iff [FiniteDimensional ℂ E] (k : ℤ)
    {ρ : Representation ℂ SL(2, ℤ) E} {F : ℍ → E}
    (hF : IsCovariant ρ (sl2AutomorphyFactor k) F) :
    IsCovariant (restrictedRepresentation ρ sl2_neg_one_mul_comm (weightSign k))
        (sl2AutomorphyFactor k)
        (restrictToCentralEigenspace F (value_mem_sl2_centralEigenspace k hF)) ∧
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ, centralEigenspace ρ (-1 : SL(2, ℤ)) (weightSign k))
          (restrictToCentralEigenspace F (value_mem_sl2_centralEigenspace k hF)) ↔
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) F) ∧
      (IsBoundedAtAllCusps k
          (restrictToCentralEigenspace F (value_mem_sl2_centralEigenspace k hF)) ↔
        IsBoundedAtAllCusps k F) ∧
      (IsZeroAtAllCusps k
          (restrictToCentralEigenspace F (value_mem_sl2_centralEigenspace k hF)) ↔
        IsZeroAtAllCusps k F) :=
  ⟨restrict_isCovariant sl2_neg_one_mul_comm hF _,
    mdifferentiable_restrict_iff (by rw [neg_one_mul, neg_neg]) (weightSign_mul_self k) F _,
    isBoundedAtAllCusps_restrict_iff k F _, isZeroAtAllCusps_restrict_iff k F _⟩

end Normed

omit [MulAction G X] in
/-- The complementary, wrong-parity projection of a compatible function vanishes pointwise. -/
theorem wrongParityProjection_eq_zero {ρ : Representation ℂ G V} {z : G}
    (hz : z * z = 1) {ε : ℂ} (hε : ε * ε = 1)
    (F : X → V) (hF : ∀ x, F x ∈ centralEigenspace ρ z ε) (x : X) :
    centralProjection ρ hz (show -ε * -ε = 1 by simpa using hε) (F x) = 0 := by
  change Module.End.eigenProjOfInvolutive (centralEnd_involutive ρ hz)
    (show -ε * -ε = 1 by simpa using hε) (F x) = 0
  simpa using Module.End.eigenProjOfInvolutive_apply_of_mem_neg
    (centralEnd_involutive ρ hz) (show -ε * -ε = 1 by simpa using hε)
    (show -ε * ε = -1 by rw [neg_mul, hε]) ⟨F x, hF x⟩

omit [MulAction G X] in
/-- If the central element acts by the opposite scalar, every compatible function is zero. -/
theorem eq_zero_of_wrong_scalar_action {ρ : Representation ℂ G V} {z : G} {ε : ℂ}
    (hε : ε * ε = 1) (F : X → V)
    (hF : ∀ x, F x ∈ centralEigenspace ρ z ε)
    (hwrong : centralEnd ρ z = -ε • LinearMap.id) : F = 0 := by
  funext x
  have hx := Module.End.mem_eigenspace_iff.mp (hF x)
  rw [hwrong] at hx
  change (-ε) • F x = ε • F x at hx
  rw [neg_smul] at hx
  have htwo : (2 : ℂ) • (ε • F x) = 0 := by
    rw [two_smul]
    have h := congrArg (fun y ↦ y + ε • F x) hx
    simpa using h.symm
  have heps : ε • F x = 0 :=
    (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact (smul_eq_zero.mp heps).resolve_left fun hεzero ↦ by simp [hεzero] at hε

omit [MulAction G X] in
/-- The span of the actual values is contained in the compatible central eigenspace. -/
theorem valueSpan_le_centralEigenspace {ρ : Representation ℂ G V} {z : G} {ε : ℂ}
    (F : X → V) (hF : ∀ x, F x ∈ centralEigenspace ρ z ε) :
    Submodule.span ℂ (Set.range F) ≤ centralEigenspace ρ z ε := by
  rw [Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact hF x

/-- The value span of a covariant function is invariant under the representation. -/
theorem valueSpan_stable {ρ : Representation ℂ G V} {factor : G → X → ℂ}
    {F : X → V} (hF : IsCovariant ρ factor F) (g : G) : Submodule.span ℂ (Set.range F) ≤
      Submodule.comap (ρ g) (Submodule.span ℂ (Set.range F)) := by
  intro v hv
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hv
  · rintro _ ⟨x, rfl⟩
    have ht := hF g⁻¹ (g • x)
    have heq : ρ g (F x) = factor g⁻¹ (g • x) • F (g • x) := by
      have ht' := congrArg (ρ g) ht
      have hcancel : ρ g (ρ g⁻¹ (F (g • x))) = F (g • x) := by
        change ((ρ g) * (ρ g⁻¹)) (F (g • x)) = F (g • x)
        rw [← ρ.map_mul, mul_inv_cancel, ρ.map_one]
        simp
      simpa only [inv_smul_smul, LinearMap.map_smul, hcancel] using ht'
    change ρ g (F x) ∈ Submodule.span ℂ (Set.range F)
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g • x, rfl⟩)
  · intro x y _ _ hx hy
    simpa only [map_add] using Submodule.add_mem _ hx hy
  · intro c x _ hx
    simpa only [LinearMap.map_smul] using Submodule.smul_mem _ c hx

/-- Changed-weight sign lemma: covariance whose factor at the central element is the weight
`k + 2j` sign places the values in the same central eigenspace as weight `k`.  No derivative
operator is involved; a consumer must prove the changed-weight covariance separately. -/
theorem value_mem_centralEigenspace_of_weight_add_two_mul {ρ : Representation ℂ G V} {z : G}
    (k j : ℤ) {factor : G → X → ℂ} {D : X → V} (hD : IsCovariant ρ factor D)
    (hzX : ∀ x : X, z • x = x)
    (hzFactor : ∀ x : X, factor z x = weightSign (k + 2 * j)) (x : X) :
    D x ∈ centralEigenspace ρ z (weightSign k) := by
  rw [← weightSign_add_two_mul k j]
  exact value_mem_centralEigenspace (weightSign_mul_self _) hD hzX hzFactor x

end TauCeti.VvmfCentralParity
