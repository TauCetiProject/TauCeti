/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Compact.Character.Projection
public import TauCeti.RepresentationTheory.Continuous.Representative
public import Mathlib.RingTheory.SimpleModule.Isotypic
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Irreducible

/-!
# Isotypic projections for compact-group representations

Let `sigma` be a finite-dimensional continuous representation of a compact group over an
algebraically closed field. The continuous
class function

`dim(sigma) · conj(character sigma)`

acts by integration on every finite-dimensional continuous representation `rho`. When `sigma` is
irreducible, the character-projection identities show that this action is the
identity on every irreducible subrepresentation of `rho` isomorphic to `sigma` and zero on every
other irreducible subrepresentation of `rho`. Complete reducibility of `rho`
(`Representation.isSemisimpleRepresentation_of_continuous`) then identifies its range with
Mathlib's `isotypicComponent` of type `sigma`.

## Main definitions

* `ContRepresentation.isotypicKernel`: the normalized conjugate-character kernel of `sigma`.
* `ContRepresentation.isotypicProjector`: its integrated action on `rho`, packaged as a
  continuous self-intertwiner of `rho`.

## Main results

* `ContRepresentation.isotypicKernel_mem_representativeSubmodule`: the kernel is a representative
  function.
* `ContRepresentation.finiteDimensional_span_range_isotypicKernel_comp_mulLeft`: its left
  translates span a finite-dimensional space.
* `ContRepresentation.isotypicKernel_eq_of_equiv`,
  `ContRepresentation.isotypicProjector_eq_of_equiv`: kernel and projector depend on `sigma` only
  through its isomorphism type.
* `ContRepresentation.integratedOperator_isotypicKernel_self`,
  `ContRepresentation.integratedOperator_isotypicKernel_eq_zero`: the kernel of an irreducible acts
  as the identity on it, over an algebraically closed field, and as zero on every inequivalent
  irreducible.
* `ContRepresentation.isotypicProjector_apply_subtype_of_equiv`: the projector is the identity on
  an irreducible subrepresentation of `rho` of the selected isomorphism type.
* `ContRepresentation.isotypicProjector_apply_subtype_of_not_equiv`: it vanishes on an irreducible
  subrepresentation of `rho` of every other isomorphism type.
* `ContRepresentation.isotypicProjector_apply_of_mem_isotypicComponent_of_not_equiv`: hence it
  vanishes on the isotypic component of every irreducible of another isomorphism type.
* `ContRepresentation.range_isotypicProjector`: the range of the projector is precisely Mathlib's
  `isotypicComponent`.
* `ContRepresentation.isotypicProjector_apply_mem_isotypicComponent`: every output of the
  projector lies in that isotypic component.
* `ContRepresentation.isotypicProjector_idempotent`: the projector is idempotent.

## Implementation notes

The selected irreducible `sigma` is an arbitrary continuous representation rather than a
subrepresentation of `rho`: the kernel reads only its dimension and its character, and the
vanishing statement concerns irreducibles that need not occur in `rho` at all. Isomorphism type is
the only datum visible in the answer: the range is Mathlib's sum of the simple `k[G]`-submodules of
`rho.toRepresentation.asModule` isomorphic to `sigma.toRepresentation.asModule`.

The carrier of `sigma` is only asked to be a finite-dimensional normed space; no inner product on
it is required, since everything visible in the statements reads `sigma` through its dimension, its
character and its isomorphism type. The same holds for `rho`: the operator and every result about
it -- the identity on a matching block and on the matching isotypic component, the vanishing on a
non-matching block and on a non-matching isotypic component, the range identification and range
membership, the fixed-point characterization and idempotence -- need only a finite-dimensional
normed carrier, with no inner product and no unitarity of `rho`. Of these, all but the two vanishing
results assume `[IsAlgClosed k]`. Complete reducibility of `rho`, which the range identification
uses, comes from continuity alone, not from a unitary structure.

## References

The isotypic component is Mathlib's `isotypicComponent`. The mathematical development follows
Daniel Bump, *Lie Groups*, second edition, Chapter 2, and T. Bröcker and T. tom Dieck,
*Representations of Compact Lie Groups*, Springer GTM 98 (1985), Chapter II.
-/

public section

open _root_.ContRepresentation

open MeasureTheory TauCeti
open scoped MonoidAlgebra

namespace ContRepresentation

section IsotypicProjection

variable {k G V : Type*} [RCLike k] [Group G] [TopologicalSpace G]

/-! ### The kernel, the projector, and the matching blocks -/

section Kernel

variable {W W' : Type*}
  [NormedAddCommGroup W] [NormedSpace k W] [FiniteDimensional k W]
  [NormedAddCommGroup W'] [NormedSpace k W'] [FiniteDimensional k W']

/-- The normalized conjugate-character kernel `dim(sigma) · conj(character sigma)` of a
finite-dimensional continuous representation `sigma`. When `sigma` is irreducible and `k` is
algebraically closed, integrating this kernel on a finite-dimensional continuous representation cuts
out its isotypic component of type `sigma`. -/
noncomputable def isotypicKernel (sigma : ContRepresentation k G W) (hsigma : Continuous sigma) :
    C(G, k) :=
  (Module.finrank k W : k) • star (character sigma hsigma)

/-- The value of the isotypic kernel. -/
@[simp]
theorem isotypicKernel_apply (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (g : G) :
    isotypicKernel sigma hsigma g =
      (Module.finrank k W : k) * star (character sigma hsigma g) := by
  simp only [isotypicKernel, smul_apply, ContinuousMap.star_apply, smul_eq_mul]

/-- The isotypic kernel as a scalar multiple of the conjugate character. -/
theorem isotypicKernel_eq_smul_star_character (sigma : ContRepresentation k G W)
    (hsigma : Continuous sigma) :
    isotypicKernel sigma hsigma = (Module.finrank k W : k) • star (character sigma hsigma) :=
  (rfl)

-- Not `@[simp]`: `isotypicKernel_apply` above already rewrites the left-hand side to
-- `↑(Module.finrank k W) * star (character sigma hsigma (h * g * h⁻¹))`, and the character is then
-- unfolded further, so the attribute would be a `simpNF` violation ("Left-hand side simplifies …
-- using `ContRepresentation.isotypicKernel_apply`"). This is the `rw`-usable class-function form,
-- which is what `isotypicProjector` needs.
/-- The isotypic kernel is constant on conjugacy classes. -/
theorem isotypicKernel_conj (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (g h : G) :
    isotypicKernel sigma hsigma (h * g * h⁻¹) = isotypicKernel sigma hsigma g := by
  simp only [isotypicKernel_apply]
  rw [character_conj]

/-- **The isotypic kernel is a representative function.** Transporting `sigma` to a standard
Euclidean model does not change its character, which therefore lies in `𝓡(G)`, and `𝓡(G)` is
closed under conjugation and scalars. -/
theorem isotypicKernel_mem_representativeSubmodule (sigma : ContRepresentation k G W)
    (hsigma : Continuous sigma) :
    isotypicKernel sigma hsigma ∈ representativeSubmodule k G := by
  let e : W ≃L[k] EuclideanSpace k (Fin (Module.finrank k W)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have hc : character sigma hsigma = character (e.congr sigma) (e.continuous_congr hsigma) := by
    rw [ContinuousLinearEquiv.character_congr]
  rw [isotypicKernel, hc]
  exact Submodule.smul_mem _ _
    (star_mem_representativeSubmodule (character_mem_representativeSubmodule _ _))

/-- The left translates `g ↦ f (h⁻¹ * g)` of the isotypic kernel `f` span a finite-dimensional
subspace of `C(G, k)`: since `f` is a class function they are its right translates, and `f` is a
representative function. -/
theorem finiteDimensional_span_range_isotypicKernel_comp_mulLeft [IsTopologicalGroup G]
    (sigma : ContRepresentation k G W) (hsigma : Continuous sigma) :
    FiniteDimensional k (Submodule.span k (Set.range fun h : G ↦
      (isotypicKernel sigma hsigma).comp (ContinuousMap.mulLeft h⁻¹))) := by
  have := finiteDimensional_span_range_comp_mulRight
    (isotypicKernel_mem_representativeSubmodule sigma hsigma)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span k (Set.range fun g : G ↦
    (isotypicKernel sigma hsigma).comp (ContinuousMap.mulRight g))) (Submodule.span_mono ?_)
  rintro _ ⟨h, rfl⟩
  refine ⟨h⁻¹, ContinuousMap.ext fun g ↦ ?_⟩
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mulRight, ContinuousMap.coe_mulLeft]
  rw [← isotypicKernel_conj sigma hsigma (g * h⁻¹) h⁻¹, inv_inv, mul_assoc,
    inv_mul_cancel_right]

/-- **Equivalent representations have the same normalized character kernel.** The kernel sees
`sigma` only through its isomorphism type. -/
theorem isotypicKernel_eq_of_equiv {sigma : ContRepresentation k G W} (hsigma : Continuous sigma)
    {tau : ContRepresentation k G W'} (htau : Continuous tau)
    (e : sigma.toRepresentation.Equiv tau.toRepresentation) :
    isotypicKernel sigma hsigma = isotypicKernel tau htau := by
  have hdim : Module.finrank k W = Module.finrank k W' := e.toLinearEquiv.finrank_eq
  ext g
  simp only [isotypicKernel_apply, coe_character, hdim]
  rw [Representation.char_iso e]

end Kernel

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V]

section Normed

variable [NormedSpace k V] [NormedSpace ℝ V] [SMulCommClass ℝ k V] [FiniteDimensional k V]
variable {W W' : Type*}
  [NormedAddCommGroup W] [NormedSpace k W] [FiniteDimensional k W]
  [NormedAddCommGroup W'] [NormedSpace k W'] [FiniteDimensional k W']

local instance instCompleteSpaceIsotypicProjectionNormed : CompleteSpace V :=
  FiniteDimensional.completeSpace k V

variable (rho : ContRepresentation k G V) (hrho : Continuous rho)

/-- **The normalized character operator.** This is the action on `rho` of
`dim(sigma) · conj(character sigma)`, packaged as a continuous self-intertwiner. When `sigma` is
irreducible, `rho` is finite-dimensional and `k` is algebraically closed, this operator is the
isotypic projector onto the component of type `sigma`, as `range_isotypicProjector` and
`isotypicProjector_idempotent` show; neither unitarity of `rho` nor an inner product on its carrier
is needed. -/
noncomputable def isotypicProjector (sigma : ContRepresentation k G W)
    (hsigma : Continuous sigma) : ContIntertwiningMap rho rho where
  __ := integratedOperator rho hrho (isotypicKernel sigma hsigma)
  isIntertwining' := integratedOperator_comp rho hrho (isotypicKernel_conj sigma hsigma)

omit [FiniteDimensional k V] in
/-- The continuous linear map underlying the isotypic projector is the integrated action of the
normalized conjugate-character kernel. -/
@[simp]
theorem toContinuousLinearMap_isotypicProjector (sigma : ContRepresentation k G W)
    (hsigma : Continuous sigma) :
    (isotypicProjector rho hrho sigma hsigma).toContinuousLinearMap =
      integratedOperator rho hrho (isotypicKernel sigma hsigma) :=
  (rfl)

omit [FiniteDimensional k V] in
/-- The defining integral formula for the isotypic projector. -/
theorem isotypicProjector_apply (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (v : V) :
    isotypicProjector rho hrho sigma hsigma v =
      ∫ g, isotypicKernel sigma hsigma g • rho g v ∂haarProb G :=
  calc
    _ = (isotypicProjector rho hrho sigma hsigma).toContinuousLinearMap v :=
      (ContIntertwiningMap.toContinuousLinearMap_apply _ v).symm
    _ = integratedOperator rho hrho (isotypicKernel sigma hsigma) v := by
      rw [toContinuousLinearMap_isotypicProjector]
    _ = _ := integratedOperator_apply rho hrho _ v

omit [FiniteDimensional k V] in
/-- **Equivalent representations have the same isotypic projector.** The projector sees `sigma`
only through its isomorphism type. -/
theorem isotypicProjector_eq_of_equiv {sigma : ContRepresentation k G W}
    (hsigma : Continuous sigma) {tau : ContRepresentation k G W'} (htau : Continuous tau)
    (e : sigma.toRepresentation.Equiv tau.toRepresentation) :
    isotypicProjector rho hrho sigma hsigma = isotypicProjector rho hrho tau htau := by
  ext v
  simp only [toContinuousLinearMap_isotypicProjector, isotypicKernel_eq_of_equiv hsigma htau e]

omit [FiniteDimensional k V] in
/-- **The isotypic kernel of an irreducible acts as zero on every inequivalent irreducible**, which
is not assumed to be finite-dimensional. -/
theorem integratedOperator_isotypicKernel_eq_zero
    (hirrRho : Representation.IsIrreducible rho.toRepresentation)
    (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (hirr : Representation.IsIrreducible sigma.toRepresentation)
    (hne : IsEmpty (_root_.ContRepresentation.Equiv rho sigma)) :
    integratedOperator rho hrho (isotypicKernel sigma hsigma) = 0 := by
  have hzero (phi : ContIntertwiningMap rho sigma) : phi.toContinuousLinearMap = 0 := by
    rcases Representation.IsIrreducible.bijective_or_eq_zero phi.toIntertwiningMap with h | h
    · -- A bijective intertwiner makes `V` finite-dimensional, as `W` is.
      have : FiniteDimensional k V := .of_injective phi.toContinuousLinearMap.toLinearMap h.1
      simp [eq_zero_of_isEmpty_equiv hirrRho hirr hne phi]
    · ext v
      simpa using congr($h v)
  rw [isotypicKernel, integratedOperator_smul,
    integratedOperator_star_character_eq_zero sigma hsigma rho hrho hzero, smul_zero]

/-- **The isotypic projector is computed blockwise.** On an invariant subspace `tau` of `rho` the
projector is the integrated action of the same kernel on the restricted representation, read back
through the inclusion; this is naturality of integration applied to the inclusion of `tau`. -/
private theorem isotypicProjector_apply_coe (sigma : ContRepresentation k G W)
    (hsigma : Continuous sigma) {tau : Subrepresentation rho.toRepresentation}
    {T : tau.toSubmodule →L[k] tau.toSubmodule}
    (hT : integratedOperator (subrepresentation rho tau.toSubmodule
        (fun g _ hv ↦ tau.apply_mem_toSubmodule g hv)) (continuous_subrepresentation hrho)
        (isotypicKernel sigma hsigma) = T)
    (v : tau.toSubmodule) :
    isotypicProjector rho hrho sigma hsigma (v : V) = (T v : V) := by
  have hnatural := comp_integratedOperator
    (subrepresentation rho tau.toSubmodule (fun g _ hv ↦ tau.apply_mem_toSubmodule g hv))
    (continuous_subrepresentation hrho) rho hrho (subrepresentationInclusion rho tau)
    (isotypicKernel sigma hsigma)
  have happly := congrArg (fun S : tau.toSubmodule →L[k] V ↦ S v) hnatural
  have hiota : (subrepresentationInclusion rho tau).toContinuousLinearMap v = (v : V) :=
    subrepresentationInclusion_apply rho tau v
  calc
    isotypicProjector rho hrho sigma hsigma (v : V) =
        integratedOperator rho hrho (isotypicKernel sigma hsigma) (v : V) :=
      congrArg (fun S : V →L[k] V ↦ S (v : V))
        (toContinuousLinearMap_isotypicProjector rho hrho sigma hsigma)
    _ = integratedOperator rho hrho (isotypicKernel sigma hsigma)
        ((subrepresentationInclusion rho tau).toContinuousLinearMap v) := by rw [hiota]
    _ = (subrepresentationInclusion rho tau).toContinuousLinearMap
        (integratedOperator (subrepresentation rho tau.toSubmodule
          (fun g _ hv ↦ tau.apply_mem_toSubmodule g hv)) (continuous_subrepresentation hrho)
          (isotypicKernel sigma hsigma) v) := by
      simpa only [ContinuousLinearMap.comp_apply] using happly.symm
    _ = (T v : V) := by
      rw [hT]
      exact subrepresentationInclusion_apply rho tau (T v)

variable [IsAlgClosed k]

/-- **The isotypic kernel of an irreducible acts as the identity on it**, over an algebraically
closed field. -/
theorem integratedOperator_isotypicKernel_self
    (hirrRho : Representation.IsIrreducible rho.toRepresentation) :
    integratedOperator rho hrho (isotypicKernel rho hrho) = ContinuousLinearMap.id k V := by
  rw [isotypicKernel, integratedOperator_smul,
    finrank_smul_integratedOperator_star_character_self rho hrho hirrRho]

/-- **The isotypic projector is the identity on every equivalent irreducible block.** -/
theorem isotypicProjector_apply_subtype_of_equiv
    (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    {tau : Subrepresentation rho.toRepresentation} (htau : IsAtom tau)
    (e : Nonempty (tau.asSubmodule ≃ₗ[k[G]] sigma.toRepresentation.asModule))
    (v : tau.toSubmodule) :
    isotypicProjector rho hrho sigma hsigma (v : V) = (v : V) := by
  let hTauInv : ∀ g, ∀ v ∈ tau.toSubmodule, rho g v ∈ tau.toSubmodule :=
    fun g _ hv ↦ tau.apply_mem_toSubmodule g hv
  let rhoTau := subrepresentation rho tau.toSubmodule hTauInv
  let hTau : Continuous rhoTau := continuous_subrepresentation hrho
  have hTauRep : rhoTau.toRepresentation = tau.toRepresentation :=
    tau.toRepresentation_subrepresentation_toSubmodule
  have hirrTau : Representation.IsIrreducible rhoTau.toRepresentation := by
    rw [hTauRep]
    exact Representation.isIrreducible_toRepresentation_of_isAtom htau
  have phi : rhoTau.toRepresentation.Equiv sigma.toRepresentation := by
    rw [hTauRep]
    exact Representation.equivOfAsModuleLinearEquiv (tau.asModuleEquivAsSubmodule.trans e.some)
  have hkernel : isotypicKernel rhoTau hTau = isotypicKernel sigma hsigma :=
    isotypicKernel_eq_of_equiv hTau hsigma phi
  have hblock : integratedOperator rhoTau hTau (isotypicKernel sigma hsigma) =
      ContinuousLinearMap.id k tau.toSubmodule := by
    rw [← hkernel, integratedOperator_isotypicKernel_self rhoTau hTau hirrTau]
  rw [isotypicProjector_apply_coe rho hrho sigma hsigma hblock, ContinuousLinearMap.id_apply]

/-- The isotypic projector fixes every vector in the selected isotypic component. -/
theorem isotypicProjector_apply_of_mem_isotypicComponent
    (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (hirr : Representation.IsIrreducible sigma.toRepresentation) (v : V)
    (hv : rho.toRepresentation.asModuleEquiv.symm v ∈
      isotypicComponent k[G] rho.toRepresentation.asModule sigma.toRepresentation.asModule) :
    isotypicProjector rho hrho sigma hsigma v = v := by
  classical
  let _ : IsSimpleModule k[G] sigma.toRepresentation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp hirr
  have hfix : ∀ x : rho.toRepresentation.asModule,
      x ∈ isotypicComponent k[G] rho.toRepresentation.asModule sigma.toRepresentation.asModule →
        isotypicProjector rho hrho sigma hsigma (rho.toRepresentation.asModuleEquiv x) =
          rho.toRepresentation.asModuleEquiv x := by
    intro x hx
    rw [isotypicComponent, sSup_eq_iSup'] at hx
    refine Submodule.iSup_induction
      (motive := fun x ↦ isotypicProjector rho hrho sigma hsigma
        (rho.toRepresentation.asModuleEquiv x) = rho.toRepresentation.asModuleEquiv x)
      (fun m : {m : Submodule k[G] rho.toRepresentation.asModule |
        Nonempty (m ≃ₗ[k[G]] sigma.toRepresentation.asModule)} ↦ m.val) hx ?_ ?_ ?_
    · intro m x hx
      let tau : Subrepresentation rho.toRepresentation := Subrepresentation.ofSubmodule' m.val
      have htau : IsAtom tau := Subrepresentation.isSimpleModule_asSubmodule_iff.mp
        (IsSimpleModule.congr m.property.some)
      have happly := isotypicProjector_apply_subtype_of_equiv rho hrho sigma hsigma htau
        m.property (⟨x, hx⟩ : tau.toSubmodule)
      rw [Representation.asModuleEquiv_apply]
      exact happly
    · exact map_zero (isotypicProjector rho hrho sigma hsigma)
    · intro x y hx hy
      simpa only [map_add] using congrArg₂ (fun a b ↦ a + b) hx hy
  have h := hfix (rho.toRepresentation.asModuleEquiv.symm v) hv
  simpa only [LinearEquiv.apply_symm_apply] using h

/-! ### The non-matching blocks, the range and idempotence -/

omit [FiniteDimensional k V] [IsAlgClosed k] in
/-- The `asModule` transport of the isotypic projector acts as the projector itself. -/
private lemma equivLinearMapAsModule_isotypicProjector_apply (sigma : ContRepresentation k G W)
    (hsigma : Continuous sigma) (x : rho.toRepresentation.asModule) :
    Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (isotypicProjector rho hrho sigma hsigma).toIntertwiningMap x =
      isotypicProjector rho hrho sigma hsigma (x : V) :=
  (Representation.IntertwiningMap.equivLinearMapAsModule_apply _ x).trans
    (ContIntertwiningMap.toIntertwiningMap_apply (isotypicProjector rho hrho sigma hsigma) x)

omit [IsAlgClosed k] in
/-- **The isotypic projector vanishes on every inequivalent irreducible block.** -/
theorem isotypicProjector_apply_subtype_of_not_equiv
    (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (hirr : Representation.IsIrreducible sigma.toRepresentation)
    {tau : Subrepresentation rho.toRepresentation} (htau : IsAtom tau)
    (hne : IsEmpty (tau.asSubmodule ≃ₗ[k[G]] sigma.toRepresentation.asModule))
    (v : tau.toSubmodule) :
    isotypicProjector rho hrho sigma hsigma (v : V) = 0 := by
  let hTauInv : ∀ g, ∀ v ∈ tau.toSubmodule, rho g v ∈ tau.toSubmodule :=
    fun g _ hv ↦ tau.apply_mem_toSubmodule g hv
  let rhoTau := subrepresentation rho tau.toSubmodule hTauInv
  let hTau : Continuous rhoTau := continuous_subrepresentation hrho
  have hTauRep : rhoTau.toRepresentation = tau.toRepresentation :=
    tau.toRepresentation_subrepresentation_toSubmodule
  have hirrTau : Representation.IsIrreducible rhoTau.toRepresentation := by
    rw [hTauRep]
    exact Representation.isIrreducible_toRepresentation_of_isAtom htau
  let hempty : IsEmpty (_root_.ContRepresentation.Equiv rhoTau sigma) :=
    ⟨fun phi ↦ by
      have phi' : tau.toRepresentation.Equiv sigma.toRepresentation := by
        have phi' := (ContRepresentation.nonempty_equiv_iff.mp ⟨phi⟩).some
        rw [hTauRep] at phi'
        exact phi'
      exact hne.false (tau.asModuleEquivAsSubmodule.symm.trans
        (Representation.asModuleLinearEquivOfEquiv phi'))⟩
  have hblock : integratedOperator rhoTau hTau (isotypicKernel sigma hsigma) = 0 :=
    integratedOperator_isotypicKernel_eq_zero rhoTau hTau hirrTau sigma hsigma hirr hempty
  rw [isotypicProjector_apply_coe rho hrho sigma hsigma hblock, zero_apply,
    ZeroMemClass.coe_zero]

omit [FiniteDimensional k W'] [IsAlgClosed k] in
/-- The isotypic projector vanishes on the isotypic component of an inequivalent irreducible. -/
theorem isotypicProjector_apply_of_mem_isotypicComponent_of_not_equiv
    (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (hirr : Representation.IsIrreducible sigma.toRepresentation)
    (tau : ContRepresentation k G W') (htau : Representation.IsIrreducible tau.toRepresentation)
    (hne : IsEmpty (tau.toRepresentation.asModule ≃ₗ[k[G]] sigma.toRepresentation.asModule))
    (v : V)
    (hv : rho.toRepresentation.asModuleEquiv.symm v ∈
      isotypicComponent k[G] rho.toRepresentation.asModule tau.toRepresentation.asModule) :
    isotypicProjector rho hrho sigma hsigma v = 0 := by
  let _ : IsSimpleModule k[G] tau.toRepresentation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp htau
  have hle : isotypicComponent k[G] rho.toRepresentation.asModule tau.toRepresentation.asModule ≤
      LinearMap.ker (Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (isotypicProjector rho hrho sigma hsigma).toIntertwiningMap) := by
    refine sSup_le fun m hm x hx ↦ ?_
    let t : Subrepresentation rho.toRepresentation := Subrepresentation.ofSubmodule' m
    have ht : IsAtom t := Subrepresentation.isSimpleModule_asSubmodule_iff.mp
      (IsSimpleModule.congr hm.some)
    have hne' : IsEmpty (t.asSubmodule ≃ₗ[k[G]] sigma.toRepresentation.asModule) :=
      ⟨fun e ↦ hne.false (hm.some.symm.trans e)⟩
    rw [LinearMap.mem_ker, equivLinearMapAsModule_isotypicProjector_apply]
    exact isotypicProjector_apply_subtype_of_not_equiv rho hrho sigma hsigma hirr ht hne'
      (⟨x, hx⟩ : t.toSubmodule)
  have h := LinearMap.mem_ker.mp (hle hv)
  rw [equivLinearMapAsModule_isotypicProjector_apply] at h
  rw [← LinearEquiv.apply_symm_apply rho.toRepresentation.asModuleEquiv v,
    Representation.asModuleEquiv_apply]
  exact h

/-- The character projector sends every simple submodule of `rho` into the isotypic component. -/
private lemma equivLinearMapAsModule_isotypicProjector_mem_isotypicComponent
    (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (hirr : Representation.IsIrreducible sigma.toRepresentation)
    (m : Submodule k[G] rho.toRepresentation.asModule) (hm : IsSimpleModule k[G] m)
    {x : rho.toRepresentation.asModule} (hx : x ∈ m) :
    Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (isotypicProjector rho hrho sigma hsigma).toIntertwiningMap x ∈
      isotypicComponent k[G] rho.toRepresentation.asModule sigma.toRepresentation.asModule := by
  let tau : Subrepresentation rho.toRepresentation := Subrepresentation.ofSubmodule' m
  have htau : IsAtom tau := Subrepresentation.isSimpleModule_asSubmodule_iff.mp hm
  rw [equivLinearMapAsModule_isotypicProjector_apply]
  by_cases he : Nonempty (m ≃ₗ[k[G]] sigma.toRepresentation.asModule)
  · have happly := isotypicProjector_apply_subtype_of_equiv rho hrho sigma hsigma htau
      he (⟨x, hx⟩ : tau.toSubmodule)
    rw [happly]
    have hmC : m ≤ isotypicComponent k[G] rho.toRepresentation.asModule
        sigma.toRepresentation.asModule := le_sSup he
    exact hmC hx
  · let hne : IsEmpty (m ≃ₗ[k[G]] sigma.toRepresentation.asModule) := ⟨fun e ↦ he ⟨e⟩⟩
    have happly := isotypicProjector_apply_subtype_of_not_equiv rho hrho sigma hsigma
      hirr htau hne (⟨x, hx⟩ : tau.toSubmodule)
    rw [happly]
    exact Submodule.zero_mem _

/-- **The character projector cuts out the isotypic component.** Its range is exactly Mathlib's
sum of the simple `k[G]`-submodules isomorphic to the selected irreducible. -/
@[simp]
theorem range_isotypicProjector
    (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (hirr : Representation.IsIrreducible sigma.toRepresentation) :
    (isotypicProjector rho hrho sigma hsigma).toIntertwiningMap.range.asSubmodule =
      isotypicComponent k[G] rho.toRepresentation.asModule sigma.toRepresentation.asModule := by
  classical
  let p : Module.End k[G] rho.toRepresentation.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule _ _
      (isotypicProjector rho hrho sigma hsigma).toIntertwiningMap
  let C := isotypicComponent k[G] rho.toRepresentation.asModule sigma.toRepresentation.asModule
  let _ : IsSimpleModule k[G] sigma.toRepresentation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp hirr
  have hsemisimple : IsSemisimpleModule k[G] rho.toRepresentation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (rho.isSemisimpleRepresentation_of_continuous hrho)
  let _ := hsemisimple
  have hmaps : ∀ m : Submodule k[G] rho.toRepresentation.asModule,
      IsSimpleModule k[G] m → m ≤ C.comap p := fun m hm x hx ↦
    equivLinearMapAsModule_isotypicProjector_mem_isotypicComponent rho hrho sigma hsigma
      hirr m hm hx
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := hx
    have htop : (⊤ : Submodule k[G] rho.toRepresentation.asModule) ≤ C.comap p := by
      rw [← IsSemisimpleModule.sSup_simples_eq_top k[G] rho.toRepresentation.asModule]
      exact sSup_le fun m hm ↦ hmaps m hm
    exact htop Submodule.mem_top
  · rw [isotypicComponent]
    refine sSup_le fun m he ↦ ?_
    intro x hx
    let tau : Subrepresentation rho.toRepresentation := Subrepresentation.ofSubmodule' m
    have htau : IsAtom tau := Subrepresentation.isSimpleModule_asSubmodule_iff.mp
      (IsSimpleModule.congr he.some)
    have happly := isotypicProjector_apply_subtype_of_equiv rho hrho sigma hsigma htau he
      (⟨x, hx⟩ : tau.toSubmodule)
    exact ⟨x, happly⟩

/-- Every output of the character projector lies in the selected isotypic component. -/
theorem isotypicProjector_apply_mem_isotypicComponent
    (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (hirr : Representation.IsIrreducible sigma.toRepresentation) (v : V) :
    rho.toRepresentation.asModuleEquiv.symm (isotypicProjector rho hrho sigma hsigma v) ∈
      isotypicComponent k[G] rho.toRepresentation.asModule sigma.toRepresentation.asModule := by
  rw [← range_isotypicProjector rho hrho sigma hsigma hirr]
  exact (Subrepresentation.mem_asSubmodule_iff
    (σ := (isotypicProjector rho hrho sigma hsigma).toIntertwiningMap.range)).mpr
      ((Representation.IntertwiningMap.mem_range _ _ _ _).mpr ⟨v, rfl⟩)

/-- A vector belongs to the selected isotypic component exactly when the character projector fixes
it. -/
@[simp]
theorem mem_isotypicComponent_iff_isotypicProjector_apply
    (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (hirr : Representation.IsIrreducible sigma.toRepresentation) (v : V) :
    v ∈ isotypicComponent k[G] rho.toRepresentation.asModule sigma.toRepresentation.asModule ↔
      isotypicProjector rho hrho sigma hsigma v = v := by
  constructor
  · exact isotypicProjector_apply_of_mem_isotypicComponent rho hrho sigma hsigma hirr v
  · intro hfix
    rw [← hfix]
    exact isotypicProjector_apply_mem_isotypicComponent rho hrho sigma hsigma hirr v

/-- The character isotypic projector is idempotent. -/
@[simp]
theorem isotypicProjector_idempotent
    (sigma : ContRepresentation k G W) (hsigma : Continuous sigma)
    (hirr : Representation.IsIrreducible sigma.toRepresentation) :
    (isotypicProjector rho hrho sigma hsigma).comp (isotypicProjector rho hrho sigma hsigma) =
      isotypicProjector rho hrho sigma hsigma := by
  ext v
  simp only [ContIntertwiningMap.toContinuousLinearMap_comp, ContinuousLinearMap.comp_apply,
    ContIntertwiningMap.toContinuousLinearMap_apply]
  exact isotypicProjector_apply_of_mem_isotypicComponent rho hrho sigma hsigma hirr _
    (isotypicProjector_apply_mem_isotypicComponent rho hrho sigma hsigma hirr v)

end Normed

end IsotypicProjection

end ContRepresentation
