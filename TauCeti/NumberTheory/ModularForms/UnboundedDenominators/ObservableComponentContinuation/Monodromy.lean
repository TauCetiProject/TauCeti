/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.Monodromy.Germ
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.ObservableComponentContinuation.Germs
public import TauCeti.Topology.Covering.AssociatedBundle

/-!
# Observable bundle core and loop endpoint germs on quotient coverings

The observable bundle core of a quotient covering has explicit coordinate transitions. In a
path-connected total space, the pullbacks of based-loop endpoint germs are the dual orbit of
the component germ, and their span is the cyclic germ range. The analytic continuation
interpretation also uses neighborhood holomorphy. Its descent under the quotient covering
is treated in `TauCeti.Analysis.Complex.Fuchsian.CoveringDescent`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), arXiv:2109.09040v4, §7.3, pp. 52–53 (preprint).

At weight zero, Definition 7.3.1 gives equivariance for the left action on the upper half-plane.
The paragraph preceding Theorem 7.3.3 restricts the multiplier to the effective level-two group.
The loop formulas below express this action on functions using the inverse dual action
at the deck element of the lifted endpoint.
-/

public section

open Filter Topology

open Representation TauCeti

namespace Representation

variable {𝕜 G E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [Group G] [SMul G E]

/-- The observable coordinate action acts by continuous linear maps. The coordinate fibre is a
finite product with its product topology. -/
noncomputable def observableQuotientCoordinateContRepresentation
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V) (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) :
    ContRepresentation 𝕜 G (Fin (Module.finrank 𝕜 (ObservableQuotient rho ell F)) → 𝕜) :=
  let coordinates := observableQuotientCoordinateRepresentation rho ell F hF
  ContRepresentation.ofMonoidHom
    { toFun g := ⟨coordinates g, (coordinates g).continuous_on_pi⟩
      map_one' := by ext; simp
      map_mul' g h := by ext; simp }

/-- The continuous coordinate action evaluates by the linear coordinate action. -/
@[simp]
theorem observableQuotientCoordinateContRepresentation_apply
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V) (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) (g : G)
    (v : Fin (Module.finrank 𝕜 (ObservableQuotient rho ell F)) → 𝕜) :
    observableQuotientCoordinateContRepresentation rho ell F hF g v =
      observableQuotientCoordinateRepresentation rho ell F hF g v :=
  (rfl)

end Representation

namespace IsQuotientCoveringMap

open IsLocalHomeomorph IsCoveringMap

section QuotientCovering

variable {E B G : Type*} [TopologicalSpace E] [TopologicalSpace B] [Group G] [MulAction G E]
  {p : E → B} (hp : IsQuotientCoveringMap p G)

section ObservableCore

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The associated bundle core of the observable quotient in coordinates. Its chart transitions
are the coordinate representation of the deck transformations. -/
noncomputable def observableCore
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V)
    (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) :
    VectorBundleCore 𝕜 B
      (Fin (Module.finrank 𝕜
        (ObservableQuotient rho ell F)) → 𝕜) E :=
  let coordinates := observableQuotientCoordinateContRepresentation rho ell F hF
  hp.associatedCore coordinates.toMonoidHom.toHomUnits

/-- The observable quotient bundle is the associated core of its coordinate representation. -/
theorem observableCore_eq_associatedCore
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V) (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) :
    observableCore hp rho ell F hF =
      hp.associatedCore (observableQuotientCoordinateContRepresentation rho ell F hF
        ).toMonoidHom.toHomUnits :=
  (rfl)

/-- The observable quotient chart has the domain of the underlying quotient chart. -/
@[simp]
theorem observableCore_localTriv_baseSet
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V) (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) (e : E) :
    ((observableCore hp rho ell F hF).localTriv e).baseSet =
      (hp.isLocalHomeomorph.localInverseAt e).source := by
  rw [← VectorBundleCore.baseSet_at, observableCore_eq_associatedCore, hp.associatedCore_baseSet]

/-- The transition of the observable quotient bundle applies the coordinate representation
to the deck change. -/
@[simp]
theorem observableCore_coordChange_apply
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V)
    (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (e e' : E) (x : B)
    (v : Fin (Module.finrank 𝕜
      (ObservableQuotient rho ell F)) → 𝕜) :
    (observableCore hp rho ell F hF).coordChange e e' x v =
      observableQuotientCoordinateRepresentation rho ell F hF
        (hp.deckChange e e' x) v := by
  rw [observableCore,
    hp.associatedCore_coordChange,
    MonoidHom.coe_toHomUnits, ContRepresentation.toMonoidHom_apply,
    observableQuotientCoordinateContRepresentation_apply]

/-- Every coordinate transition of the observable quotient equals the coordinate action
of the inverse deck element detected by some based loop. -/
theorem exists_observableCore_coordChange_eq_coordinateRepresentation [PathConnectedSpace E]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V)
    (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (e e' : E) (x : B)
    (τ : p ⁻¹' {x}) :
    ∃ γ : FundamentalGroup B x,
      ∀ v : Fin (Module.finrank 𝕜
        (ObservableQuotient rho ell F)) → 𝕜,
      (observableCore hp rho ell F hF).coordChange e e' x v =
        observableQuotientCoordinateRepresentation rho ell F hF
          ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ v := by
  obtain ⟨γ, hγ⟩ := hp.exists_deckChange_eq_inv_unop_fundamentalGroupToMulOpposite e e' x τ
  exact ⟨γ, fun v ↦ by rw [observableCore_coordChange_apply, hγ]⟩

end ObservableCore

/-- The germ of a loop endpoint pulls back to the component germ of the dual translate. -/
theorem endpointGerm_loop_compTendsto
    {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z)) {y : B}
    (τ : p ⁻¹' {y}) (ell : Module.Dual k V) (γ : FundamentalGroup B y) :
    (endpointGerm hp.isCoveringMap γ.asHom τ (fun z ↦ ell (F z))).compTendsto p
      (hp.continuous.tendsto' _ _ τ.property) =
      componentGermMap (τ : E) F
        (rho.dual ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) := by
  have hdual :
      (fun z ↦ ell (F ((hp.fundamentalGroupToMulOpposite τ γ).unop • z))) =
        fun z ↦ (rho.dual ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) (F z) := by
    funext z
    rw [hF]
    simp [Representation.dual_apply, Module.Dual.transpose_apply]
  rw [hp.endpointGerm_loop τ (fun z ↦ ell (F z)) γ, hdual, localGerm_compTendsto,
    componentGermMap_apply]

/-- Pulling back the endpoint germ of a based loop gives an element of the cyclic germ range. -/
theorem endpointGerm_loop_compTendsto_mem_cyclicGermRange
    {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z)) {y : B}
    (τ : p ⁻¹' {y}) (ell : Module.Dual k V) (γ : FundamentalGroup B y) :
    (endpointGerm hp.isCoveringMap γ.asHom τ (fun z ↦ ell (F z))).compTendsto p
      (hp.continuous.tendsto' _ _ τ.property) ∈ cyclicGermRange rho ell (τ : E) F := by
  rw [endpointGerm_loop_compTendsto hp rho F hF τ ell γ]
  rw [cyclicGermRange_eq_span_dualOrbitGermSet]
  exact Submodule.subset_span ((mem_dualOrbitGermSet_iff rho ell _ F).2 ⟨_, rfl⟩)

/-- In a path-connected total space, the pullbacks of based-loop endpoint germs are exactly
the component germs indexed by the dual orbit. -/
theorem range_endpointGerm_loop_compTendsto [PathConnectedSpace E]
    {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z)) {y : B}
    (τ : p ⁻¹' {y}) (ell : Module.Dual k V) :
    Set.range (fun γ : FundamentalGroup B y ↦
      (endpointGerm hp.isCoveringMap γ.asHom τ (fun z ↦ ell (F z))).compTendsto p
        (hp.continuous.tendsto' _ _ τ.property)) = dualOrbitGermSet rho ell (τ : E) F := by
  simp only [endpointGerm_loop_compTendsto hp rho F hF, dualOrbitGermSet_eq_range]
  exact ((MulEquiv.inv' G).symm.surjective.comp
    (hp.fundamentalGroupToMulOpposite_surjective τ)).range_comp
      (fun g ↦ componentGermMap (τ : E) F (rho.dual g ell))

/-- In a path-connected total space, the cyclic germ range is spanned by the pullbacks of
the endpoint germs of all based loops. This is the algebraic span of the chart germs. -/
theorem cyclicGermRange_eq_span_range_endpointGerm_loop_compTendsto [PathConnectedSpace E]
    {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z)) {y : B}
    (τ : p ⁻¹' {y}) (ell : Module.Dual k V) :
    cyclicGermRange rho ell (τ : E) F =
      Submodule.span k (Set.range (fun γ : FundamentalGroup B y ↦
        (endpointGerm hp.isCoveringMap γ.asHom τ (fun z ↦ ell (F z))).compTendsto p
          (hp.continuous.tendsto' _ _ τ.property))) := by
  rw [range_endpointGerm_loop_compTendsto hp rho F hF τ ell,
    cyclicGermRange_eq_span_dualOrbitGermSet]

end QuotientCovering

end IsQuotientCoveringMap
