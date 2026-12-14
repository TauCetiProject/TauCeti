/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Involution
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.RepresentationTheory.Submodule

/-!
# Central parity factorization of vector-valued automorphic functions

This file isolates the algebra forced by a central element of order two.  It is stated for an
arbitrary group action, so the modular-form application takes the group to be a finite-index
subgroup of `SL(2, ℤ)`, the distinguished element to be `-I`, and the acted-on space to be the
upper half-plane.  The only analytic data used below are predicates on the underlying function;
the factorization therefore preserves holomorphy and any supplied all-cusp growth condition
without introducing a second analytic carrier.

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

omit [MulAction G X] in
/-- Restriction and inclusion preserve any supplied analytic or cusp predicate that is invariant
under the subtype inclusion.  A consumer applies this once to the conjunction of holomorphy and
its all-cusp exponential, bounded, and vanishing conditions. -/
theorem restrict_analytic_cusp_conditions_iff
    {ρ : Representation ℂ G V} {z : G} {ε : ℂ} (F : X → V)
    (hF : ∀ x, F x ∈ centralEigenspace ρ z ε)
    (ambientCondition : (X → V) → Prop)
    (restrictedCondition : (X → centralEigenspace ρ z ε) → Prop)
    (hcondition : ∀ f, restrictedCondition f ↔ ambientCondition (fun x ↦ (f x : V))) :
    restrictedCondition (restrictToCentralEigenspace F hF) ↔
      ambientCondition F := by
  simpa using hcondition (restrictToCentralEigenspace F hF)

/-! ## Native analytic and all-cusp adapters

These are predicates on an existing vector-valued function and its supplied cusp transforms,
not a second modular-form carrier.  Their scalar components are exactly the native manifold
holomorphy, strip exponential bound, and upper-half-plane bounded/zero-at-infinity predicates.
-/

/-- Componentwise holomorphy on the native upper-half-plane manifold. -/
def ComponentwiseHolomorphic {ι W : Type*} (coord : ι → W → ℂ) (F : ℍ → W) : Prop :=
  ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ ↦ coord i (F τ)

/-- Componentwise exponential bounds for every supplied transform at every cusp. -/
def AllCuspExponentialBounds {ι κ W : Type*} (coord : ι → W → ℂ)
    (cuspTransform : κ → ℍ → W) : Prop :=
  ∀ c i a b C, 0 < C → ∃ A B : ℝ, ∀ τ : ℍ,
    a ≤ τ.re → τ.re ≤ b → C ≤ τ.im →
      ‖coord i (cuspTransform c τ)‖ ≤ A * Real.exp (B * τ.im)

/-- Native boundedness at `i∞` for every component of every supplied cusp transform. -/
def AllCuspBounded {ι κ W : Type*} (coord : ι → W → ℂ)
    (cuspTransform : κ → ℍ → W) : Prop :=
  ∀ c i, UpperHalfPlane.IsBoundedAtImInfty fun τ ↦ coord i (cuspTransform c τ)

/-- Native vanishing at `i∞` for every component of every supplied cusp transform. -/
def AllCuspVanishing {ι κ W : Type*} (coord : ι → W → ℂ)
    (cuspTransform : κ → ℍ → W) : Prop :=
  ∀ c i, UpperHalfPlane.IsZeroAtImInfty fun τ ↦ coord i (cuspTransform c τ)

omit [MulAction G X] in
/-- Restriction and inclusion preserve native holomorphy and all three actual all-cusp
conditions, component by component. -/
theorem restrict_native_conditions_iff {ι κ : Type*}
    {ρ : Representation ℂ G V} {z : G} {ε : ℂ}
    (coord : ι → V → ℂ) (F : ℍ → V)
    (hF : ∀ τ, F τ ∈ centralEigenspace ρ z ε)
    (cuspTransform : κ → ℍ → V)
    (hCusp : ∀ c τ, cuspTransform c τ ∈ centralEigenspace ρ z ε) :
    (ComponentwiseHolomorphic (fun i v ↦ coord i v.val)
        (restrictToCentralEigenspace F hF) ∧
      AllCuspExponentialBounds (fun i v ↦ coord i v.val)
        (fun c ↦ restrictToCentralEigenspace (cuspTransform c) (hCusp c)) ∧
      AllCuspBounded (fun i v ↦ coord i v.val)
        (fun c ↦ restrictToCentralEigenspace (cuspTransform c) (hCusp c)) ∧
      AllCuspVanishing (fun i v ↦ coord i v.val)
        (fun c ↦ restrictToCentralEigenspace (cuspTransform c) (hCusp c))) ↔
      (ComponentwiseHolomorphic coord F ∧
        AllCuspExponentialBounds coord cuspTransform ∧
        AllCuspBounded coord cuspTransform ∧
        AllCuspVanishing coord cuspTransform) := by
  simp [ComponentwiseHolomorphic, AllCuspExponentialBounds, AllCuspBounded,
    AllCuspVanishing, restrictToCentralEigenspace]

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

omit [MulAction G X] in
/-- The complementary, wrong-parity projection of an actual form vanishes pointwise. -/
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

/-- Independently supplied covariance at weight `k + 2j` has the same central parity as weight
`k`.  This applies to every derivative for which the changed-weight covariance is proved. -/
theorem derivative_value_mem_same_parity {ρ : Representation ℂ G V} {z : G}
    (k j : ℤ) {factor : G → X → ℂ} {D : X → V} (hD : IsCovariant ρ factor D)
    (hzX : ∀ x : X, z • x = x)
    (hzFactor : ∀ x : X, factor z x = weightSign (k + 2 * j)) (x : X) :
    D x ∈ centralEigenspace ρ z (weightSign k) := by
  rw [← weightSign_add_two_mul k j]
  exact value_mem_centralEigenspace (weightSign_mul_self _) hD hzX hzFactor x

end TauCeti.VvmfCentralParity
