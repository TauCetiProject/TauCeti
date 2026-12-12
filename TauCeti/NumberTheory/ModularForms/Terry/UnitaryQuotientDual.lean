/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import TauCeti.RepresentationTheory.Continuous.Conjugate
public import TauCeti.RepresentationTheory.Continuous.InvariantComplement
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Unitary quotients, conjugate duals, and automorphic-function transport

Let `π` be a finite-dimensional complex representation equipped with an invariant positive
Hermitian form, expressed by an `InnerProductSpace ℂ V` structure for which `π.IsUnitary` holds.
For a stable subspace `U`, current Tau Ceti already proves that `Uᗮ` is stable and that the
orthogonal projection is an intertwiner.  This file supplies the remaining functorial interfaces:

* `IsUnitary.quotientEquivOrthogonal` identifies the descended representation on `V ⧸ U`
  equivariantly and isometrically with the restriction to `Uᗮ`;
* `IsUnitary.inner_unitaryQuotientAction_map_map` records invariance of the induced positive
  Hermitian form, while `quotientMap` bundles the quotient projection as an intertwiner;
* `IsUnitary.conjugateEquivContragredient` is the complex-linear identification of the conjugate
  representation with the contragredient on the strong dual.  Its formula is
  `v ↦ ⟪Jv, ·⟫`.  The Riesz map alone is conjugate-linear, so no complex-linear map `V → V*` is
  asserted;
* the final section proves directly for actual functions that a bounded intertwiner preserves
  covariance, holomorphy, exponential growth, boundedness, and vanishing at `i∞`.  Applying these
  statements to the native orthogonal projection and to `quotientMap` gives the stable-subspace
  cusp adapters.

The quotient inner product and quotient/complement isometry are Mathlib's
`Submodule.instQuotientInnerProductSpace` and `Submodule.quotientEquivOrthogonal`.  Orthogonal
stability and the projection intertwiner are Tau Ceti's existing
`ContRepresentation.IsUnitary.apply_mem_orthogonal` and `starProjectionIntertwiner`.
-/

public section

open Asymptotics Filter UpperHalfPlane
open scoped InnerProductSpace Manifold Topology

namespace ContRepresentation

section Quotient

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {π : ContRepresentation ℂ G V} {U : Submodule ℂ V}

local instance : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

namespace IsUnitary

variable (hπ : π.IsUnitary) (hU : ∀ g, ∀ v ∈ U, π g v ∈ U)

/-- The representation carried by the Hermitian orthogonal complement of a stable subspace. -/
noncomputable abbrev orthogonalRepresentation : ContRepresentation ℂ G Uᗮ :=
  π.subrepresentation Uᗮ (hπ.apply_mem_orthogonal hU)

/-- **A unitary stable quotient is its orthogonal complement.**  Mathlib's canonical isometry
`V ⧸ U ≃ Uᗮ` intertwines the descended action with the restricted action on `Uᗮ`. -/
noncomputable def quotientEquivOrthogonal :
    (π.quotient U hU).Equiv (hπ.orthogonalRepresentation hU) :=
  (ContRepresentation.Equiv.mk
    U.quotientEquivOrthogonal.symm.toContinuousLinearEquiv
    fun g => by
      ext ⟨v, hv⟩
      simp [Submodule.quotientEquivOrthogonal_symm_eq_mk]).symm

/-- The quotient/complement equivalence is the native orthogonal projection on representatives. -/
@[simp]
theorem quotientEquivOrthogonal_apply_mk (v : V) :
    hπ.quotientEquivOrthogonal hU (Submodule.Quotient.mk v) =
      Uᗮ.orthogonalProjectionOnto v := by
  simp [quotientEquivOrthogonal, Submodule.orthogonalProjectionOnto_apply_eq_projectionOnto]

/-- The inverse quotient/complement equivalence sends an orthogonal vector to its quotient
class. -/
@[simp]
theorem quotientEquivOrthogonal_symm_apply (v : Uᗮ) :
    (hπ.quotientEquivOrthogonal hU).symm v = Submodule.Quotient.mk (v : V) := by
  exact U.quotientEquivOrthogonal_symm_eq_mk v v.property

/-- The descended action expressed through the quotient's canonical Hermitian model. -/
noncomputable def unitaryQuotientAction (g : G) (x : V ⧸ U) : V ⧸ U :=
  U.quotientEquivOrthogonal.symm
    (hπ.orthogonalRepresentation hU g (U.quotientEquivOrthogonal x))

/-- The Hermitian-model action agrees with the ordinary descended action on representatives. -/
@[simp]
theorem unitaryQuotientAction_mk (g : G) (v : V) :
    hπ.unitaryQuotientAction hU g (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (π g v) := by
  apply U.quotientEquivOrthogonal.injective
  simp only [unitaryQuotientAction, LinearIsometryEquiv.apply_symm_apply]
  apply Subtype.ext
  have hq (w : V) : U.quotientEquivOrthogonal (Submodule.Quotient.mk w) =
      Uᗮ.orthogonalProjectionOnto w := by
    simp [Submodule.coe_quotientEquivOrthogonal,
      Submodule.orthogonalProjectionOnto_apply_eq_projectionOnto]
  rw [hq, hq, ContRepresentation.coe_subrepresentation_apply]
  exact (hπ.starProjection_apply_comm (hπ.apply_mem_orthogonal hU) g v).symm

/-- **The canonical Hermitian form on a unitary stable quotient is invariant.** -/
theorem inner_unitaryQuotientAction_map_map (g : G) (x y : V ⧸ U) :
    ⟪hπ.unitaryQuotientAction hU g x, hπ.unitaryQuotientAction hU g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [Submodule.inner_quotient_eq, Submodule.inner_quotient_eq]
  simp only [unitaryQuotientAction, LinearIsometryEquiv.apply_symm_apply]
  exact (hπ.subrepresentation (hπ.apply_mem_orthogonal hU)).inner_map_map g _ _

end IsUnitary

/-- The canonical map to a stable quotient, bundled as a continuous intertwiner. -/
noncomputable def quotientMap (hU : ∀ g, ∀ v ∈ U, π g v ∈ U) :
    π →ⁱL π.quotient U hU where
  __ := U.mkQL
  isIntertwining' g := by
    ext v
    exact (ContRepresentation.quotient_apply_mk g v).symm

omit [FiniteDimensional ℂ V] in
@[simp]
theorem quotientMap_apply (hU : ∀ g, ∀ v ∈ U, π g v ∈ U) (v : V) :
    quotientMap hU v = Submodule.Quotient.mk v := by
  change U.mkQL v = Submodule.Quotient.mk v
  rfl

end Quotient

/-! ### The conjugate representation and the contragredient -/

section Contragredient

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The continuous contragredient representation on the strong dual: `g` sends `ℓ` to
`ℓ ∘ π(g⁻¹)`. -/
noncomputable def contragredient (π : ContRepresentation ℂ G V) :
    ContRepresentation ℂ G (StrongDual ℂ V) :=
  .ofMonoidHom
    { toFun g := ContinuousLinearMap.flip (ContinuousLinearMap.compL ℂ V V ℂ) (π g⁻¹)
      map_one' := by
        ext ell v
        simp
      map_mul' g h := by
        ext ell v
        simp [mul_inv_rev] }

@[simp]
theorem contragredient_apply_apply (π : ContRepresentation ℂ G V) (g : G)
    (ell : StrongDual ℂ V) (v : V) :
    π.contragredient g ell v = ell (π g⁻¹ v) :=
  by
    change ell (π g⁻¹ v) = ell (π g⁻¹ v)
    rfl

namespace IsUnitary

variable {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary)
  {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ V)

/-- The Riesz identification after coordinatewise conjugation.  Both factors are conjugate-linear,
so their composite is a complex-linear equivalence. -/
noncomputable def conjugateToDualLinearEquiv : V ≃ₗ[ℂ] StrongDual ℂ V := by
  letI : FiniteDimensional ℂ V := Module.Finite.of_basis e.toBasis
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  exact
    { toFun v := InnerProductSpace.toDual ℂ V (e.conjugation v)
      invFun ell := e.conjugation ((InnerProductSpace.toDual ℂ V).symm ell)
      left_inv v := by simp
      right_inv ell := by simp
      map_add' x y := by simp
      map_smul' c x := by simp [map_smulₛₗ] }

@[simp]
theorem conjugateToDualLinearEquiv_apply_apply (v w : V) :
    conjugateToDualLinearEquiv e v w = ⟪e.conjugation v, w⟫_ℂ := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_basis e.toBasis
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  change InnerProductSpace.toDual ℂ V (e.conjugation v) w = _
  rfl

/-- **An invariant Hermitian form identifies the conjugate representation with the
contragredient.**  The map is complex-linear because its source action has first been conjugated;
the underlying formula `v ↦ ⟪Jv, ·⟫` must not be read as a complex-linear map directly from the
original complex space. -/
noncomputable def conjugateEquivContragredient :
    (e.conjugate π).Equiv π.contragredient := by
  letI : FiniteDimensional ℂ V := Module.Finite.of_basis e.toBasis
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  exact .mk (conjugateToDualLinearEquiv e).toContinuousLinearEquiv fun g => by
    ext v w
    change conjugateToDualLinearEquiv e (e.conjugate π g v) w =
      π.contragredient g (conjugateToDualLinearEquiv e v) w
    rw [conjugateToDualLinearEquiv_apply_apply, OrthonormalBasis.conjugate_apply,
      OrthonormalBasis.conjCLM_apply, e.conjugation_conjugation,
      contragredient_apply_apply, conjugateToDualLinearEquiv_apply_apply]
    exact hπ.inner_map_left g (e.conjugation v) w

@[simp]
theorem conjugateEquivContragredient_apply_apply (v w : V) :
    conjugateEquivContragredient (π := π) hπ e v w = ⟪e.conjugation v, w⟫_ℂ := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_basis e.toBasis
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  change InnerProductSpace.toDual ℂ V (e.conjugation v) w = _
  rfl

end IsUnitary

end Contragredient

end ContRepresentation

/-! ### Transport of actual automorphic functions -/

namespace TauCeti

open scoped ContRepresentation

section FunctionTransport

variable {G X V W : Type*} [Group G] [MulAction G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {π : ContRepresentation ℂ G V} {ρ : ContRepresentation ℂ G W}

/-- Covariance of an actual vector-valued function for a representation, with an arbitrary
scalar automorphy factor. -/
def IsCovariant (π : ContRepresentation ℂ G V) (j : G → X → ℂ) (F : X → V) : Prop :=
  ∀ g x, F (g • x) = j g x • π g (F x)

/-- A continuous intertwiner preserves the covariance equation of an actual function. -/
theorem IsCovariant.comp_intertwiner (T : π →ⁱL ρ) {j : G → X → ℂ} {F : X → V}
    (hF : IsCovariant π j F) : IsCovariant ρ j (fun x => T (F x)) := by
  intro g x
  change T (F (g • x)) = j g x • ρ g (T (F x))
  rw [hF, map_smul, T.isIntertwining]

/-- A bounded complex-linear map preserves holomorphy of an actual upper-half-plane-valued
function. -/
theorem mdifferentiable_intertwiner (T : π →ⁱL ρ) {F : ℍ → V}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, W) (fun z => T (F z)) := by
  change MDifferentiable 𝓘(ℂ) 𝓘(ℂ, W) (T.toContinuousLinearMap ∘ F)
  exact T.toContinuousLinearMap.differentiable.comp_mdifferentiable hF

/-- A bounded intertwiner preserves any specified asymptotic comparison, in particular every
specified exponential cusp-growth bound. -/
theorem isBigO_intertwiner (T : π →ⁱL ρ) {α E : Type*} [Norm E] {l : Filter α}
    {F : α → V} {b : α → E} (hF : F =O[l] b) : (fun x => T (F x)) =O[l] b :=
  (T.toContinuousLinearMap.isBigO_comp F l).trans hF

/-- A bounded intertwiner preserves boundedness along an arbitrary filter. -/
theorem boundedAtFilter_intertwiner (T : π →ⁱL ρ) {α : Type*} {l : Filter α} {F : α → V}
    (hF : BoundedAtFilter l F) : BoundedAtFilter l (fun x => T (F x)) :=
  (T.toContinuousLinearMap.isBigO_comp F l).trans hF

/-- A bounded intertwiner preserves vanishing along an arbitrary filter. -/
theorem zeroAtFilter_intertwiner (T : π →ⁱL ρ) {α : Type*} {l : Filter α} {F : α → V}
    (hF : ZeroAtFilter l F) : ZeroAtFilter l (fun x => T (F x)) := by
  rw [ZeroAtFilter] at hF ⊢
  change Tendsto (T.toContinuousLinearMap ∘ F) l (𝓝 0)
  simpa only [map_zero] using T.toContinuousLinearMap.continuous.continuousAt.tendsto.comp hF

/-- Pointwise application of a bounded intertwiner preserves boundedness at `i∞`. -/
theorem isBoundedAtImInfty_intertwiner (T : π →ⁱL ρ) {F : ℍ → V}
    (hF : IsBoundedAtImInfty F) : IsBoundedAtImInfty (fun z => T (F z)) :=
  boundedAtFilter_intertwiner T hF

/-- Pointwise application of a bounded intertwiner preserves vanishing at `i∞`. -/
theorem isZeroAtImInfty_intertwiner (T : π →ⁱL ρ) {F : ℍ → V}
    (hF : IsZeroAtImInfty F) : IsZeroAtImInfty (fun z => T (F z)) :=
  zeroAtFilter_intertwiner T hF

/-- All cusp conditions for an indexed family of actual holomorphic functions pass through a
bounded intertwiner at once.  The comparison functions `b c` may be the specified exponential
bounds at the corresponding cusps. -/
theorem cuspConditions_intertwiner (T : π →ⁱL ρ) {C E : Type*} [Norm E]
    (F : C → ℍ → V) (b : C → ℍ → E)
    (holo : ∀ c, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) (F c))
    (growth : ∀ c, F c =O[atImInfty] b c)
    (bounded : ∀ c, IsBoundedAtImInfty (F c))
    (vanishing : ∀ c, IsZeroAtImInfty (F c)) :
    (∀ c, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, W) (fun z => T (F c z))) ∧
      (∀ c, (fun z => T (F c z)) =O[atImInfty] b c) ∧
      (∀ c, IsBoundedAtImInfty (fun z => T (F c z))) ∧
      ∀ c, IsZeroAtImInfty (fun z => T (F c z)) :=
  ⟨fun c => mdifferentiable_intertwiner T (holo c),
    fun c => isBigO_intertwiner T (growth c),
    fun c => isBoundedAtImInfty_intertwiner T (bounded c),
    fun c => isZeroAtImInfty_intertwiner T (vanishing c)⟩

end FunctionTransport

end TauCeti
