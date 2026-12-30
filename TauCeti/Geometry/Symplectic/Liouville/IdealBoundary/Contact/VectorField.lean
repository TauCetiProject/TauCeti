/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.VectorField
public import TauCeti.Geometry.Manifold.VectorField.ProjectsAtInfinity
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Liouville.Homogeneous.Profile
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Contact.Basic
import TauCeti.Geometry.Contact.Symplectization.Hamiltonian
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# Functions linear at infinity and contact vector fields

Let `M` be a completion of a Liouville domain, with symplectic form `ω = dα`, Liouville field `Z`,
`ι_Z ω = α`, and ideal contact boundary `∂∞M` (`TauCeti.IdealContactBoundary Z`). A function `F` on
`M` is **linear at infinity**, in the sense of Ganatra, Pardon and Shende, when it is homogeneous of
degree `1`: `Z F = F` outside a compact set (`TauCeti.IsHomogeneousAtInfinity Z 1 F`). This is not
`TauCeti.IsLinearAtInfinity`, which asks for `F = a r + b` with a constant slope `a`. This file
shows that if `F` is also smooth outside a compact set, then its Hamiltonian field `X_F`,
`ι_{X_F} ω = dF`, projects near infinity to a contact vector field on `∂∞M`, and that this is a
bijection from the smooth functions linear at infinity, up to equality outside a compact set, onto
the smooth contact vector fields of `∂∞M`:

* `X_F` projects at infinity to exactly one vector field on `∂∞M`, which is smooth and preserves the
  contact structure
  (`TauCeti.IsHomogeneousAtInfinity.exists_forall_projectsAtInfinity_openMk_iff`), and is the
  contact Hamiltonian field of minus the boundary profile of `F`
  (`TauCeti.IsHomogeneousAtInfinity.projectsAtInfinity_openMk_iff`);
* if `X_F` and `X_G` project to the same vector field, then `F = G` outside a compact set
  (`TauCeti.IsHomogeneousAtInfinity.eventuallyEq_of_projectsAtInfinity_openMk`);
* every smooth contact vector field on `∂∞M` is the projection of `X_F` for a function `F` which is
  smooth on `M` and linear at infinity
  (`TauCeti.IsLiouvilleSection.exists_projectsAtInfinity_openMk`).

The smooth structure and the contact form of `∂∞M` are those of a chosen section `ι : S → M` of the
flow, with `S` boundaryless (`TauCeti.IsLiouvilleSection.chartedSpace`,
`TauCeti.IsLiouvilleSection.idealContactForm`); neither the smooth structure nor the contact
structure depends on it. The three statements are first proved for the section itself, with the
contact form `ι^* α` and the projection `M \ 𝔠 → S` off the skeleton `𝔠`, where the contact vector
field is computed: if `f` is the boundary profile of `F`, so that `F = eᵗ f` on the end in the
coordinates `(t, s) ↦ ψₜ(ι s)`, then `X_F` projects to the contact Hamiltonian field of `-f`
(`TauCeti.IsHomogeneousAtInfinity.projectsAtInfinity_hamiltonianVectorField`). The case of `∂∞M`
follows, since `∂∞M` is itself a section of the flow
(`TauCeti.IsLiouvilleSection.isLiouvilleSection_comp_idealBoundaryDiffeomorph_symm`).

**Signs.** The Hamiltonian field is normalized by `ι_{X_F} ω = dF` and the contact Hamiltonian field
of `f` for a contact form `β` by `β(X_f) = f`, which gives the sign in `-f`. With the opposite
normalization `ι_{X_F} ω = -dF` the field `X_F` projects to the contact Hamiltonian field of `f`.
The correspondence is a bijection for both normalizations.

That a vector field projects at infinity is `TauCeti.ProjectsAtInfinity`.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.3.
-/

public section

open Filter Function Set TopologicalSpace
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {Z : (x : M) → TangentSpace I x} {ι : S → M} {F G : M → ℝ} {f : S → ℝ}

namespace IsLiouvilleSection

section Pointwise

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  (hσ : IsLiouvilleSection J Z ι) (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z))
  (hc : IsCompleteVectorField Z)

include hZ hc in
/-- **The Hamiltonian field of a function of degree one projects to a contact Hamiltonian field.**
Let `F` agree near a point `x` off the skeleton with the homogeneous extension `e^c f ∘ π` of a
function `f` on a boundaryless section, differentiable at `π x`. Then the projection `π` to the
section carries the Hamiltonian vector `X_F(x)`, `ι_{X_F} ω = dF`, to the contact Hamiltonian vector
of `-f` at `π x`, for the contact form `ι^* α`. -/
theorem mfderiv_openProjection_hamiltonianVectorField (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val) (hZα : RoughForm.interior Z ω.val = α.val)
    (x : liouvilleSkeletonCompl Z) (hf : MDifferentiableAt J 𝓘(ℝ) f (hσ.openProjection x))
    (hF : F =ᶠ[𝓝 (x : M)] hσ.homogeneousExtension 1 f) :
    mfderiv I J hσ.openProjection x
        ((Manifold.tangentSpaceOpenEquiv (I := I) x).symm (ω.hamiltonianVectorField F x)) =
      (SmoothForm.mpullback ι hσ.contMDiff α).contactHamiltonianVectorField (-f)
        (hσ.openProjection x) := by
  have := hσ.finiteDimensional
  have : FiniteDimensional ℝ E' :=
    finiteDimensional_of_injective_mfderiv (hσ.injective_mfderiv (hσ.openProjection x))
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  have hβ := hσ.isContactForm_mpullback hω hα hZα
  have hΦ := hσ.isLocalDiffeomorph_flowOf_comp hZ hc
  obtain ⟨x, hx⟩ := x
  have hxZ := notMem_liouvilleSkeleton_of_mem_liouvilleSkeletonCompl hx
  obtain ⟨p, rfl⟩ := (hσ.range_flowOf_comp hZ1).ge hxZ
  have hπ : hσ.openProjection ⟨_, hx⟩ = p.2 := hσ.openProjection_flowOf hx
  have hX := hβ.isSymplectic_mextDerivₗ_symplectization.isNondegenerate
    |>.mfderiv_hamiltonianVectorField_comp hω hΦ.contMDiff
      (hσ.mpullback_flowOf_comp hZ hc hα hZα) (x := p)
      (hΦ.isInvertible_mfderiv (by simp) p).surjective
      (hσ.mdifferentiableAt_homogeneousExtension (d := 1) hZ hc hxZ
        (hσ.openProjection_apply _ ▸ hf))
  have hcomp : hσ.homogeneousExtension 1 f ∘ (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) =
      fun p ↦ Real.exp p.1 * f p.2 := funext fun p ↦ by
    rw [comp_apply, hσ.homogeneousExtension_flowOf hZ1 hc, one_mul]
  rw [hF.hamiltonianVectorField_eq ω, ← hX, hσ.mfderiv_openProjection_mfderiv_flowOf_comp hZ hc hx,
    hcomp, hβ.hamiltonianVectorField_symplectization_exp_mul (hπ ▸ hf),
    ContinuousLinearEquiv.apply_symm_apply, hπ,
    SmoothForm.contactHamiltonianVectorField_neg]

end Pointwise

end IsLiouvilleSection

/-! ### The correspondence on a section of the flow -/

section Section

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  (hσ : IsLiouvilleSection J Z ι) (h : IsLiouvilleCompletion ω α W)
  (hZα : RoughForm.interior Z ω.val = α.val) {V : (s : S) → TangentSpace J s}

namespace IsHomogeneousAtInfinity

section

variable (hF : IsHomogeneousAtInfinity Z 1 F)
include h hZα hF

/-- **The Hamiltonian field of a function linear at infinity projects to a contact Hamiltonian
field**: if `F` is linear at infinity (homogeneous of degree `1`) and differentiable outside a
compact set, with boundary profile `f` on a boundaryless section, then `X_F`, `ι_{X_F} ω = dF`,
projects at infinity to the contact Hamiltonian field of `-f` for the contact form `ι^* α`. -/
theorem projectsAtInfinity_hamiltonianVectorField
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    ProjectsAtInfinity hσ.openProjection (ω.hamiltonianVectorField F)
      ((SmoothForm.mpullback ι hσ.contMDiff α).contactHamiltonianVectorField
        (-liouvilleBoundaryProfile Z ι 1 F)) := by
  obtain ⟨K, hK, hKF⟩ := hasBasis_cocompact.eventually_iff.1
    (hF.eventuallyEq_homogeneousExtension hσ h hZα hFd)
  refine projectsAtInfinity_def.2 ?_
  filter_upwards [hK.compl_mem_cocompact] with x hx hxU
  exact hσ.mfderiv_openProjection_hamiltonianVectorField (h.contMDiff_of_interior_eq hZα)
    (h.isCompleteVectorField hZα) h.isNondegenerate h.mextDeriv_eq hZα
    ⟨x, hxU⟩ (hF.mdifferentiable_liouvilleBoundaryProfile hσ h hZα hFd _)
    (mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx) hKF)

/-- The Hamiltonian field of a function linear at infinity (homogeneous of degree `1`) and
differentiable outside a compact set projects at infinity to exactly one vector field on a
boundaryless section, the contact Hamiltonian field of minus its boundary profile. -/
theorem projectsAtInfinity_hamiltonianVectorField_iff
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    ProjectsAtInfinity hσ.openProjection (ω.hamiltonianVectorField F) V ↔
      V = (SmoothForm.mpullback ι hσ.contMDiff α).contactHamiltonianVectorField
        (-liouvilleBoundaryProfile Z ι 1 F) := by
  have hp := hF.projectsAtInfinity_hamiltonianVectorField hσ h hZα hFd
  exact ⟨fun hV ↦ hV.unique hp (hσ.frequently_openProjection_eq h hZα), fun hV ↦ hV ▸ hp⟩

/-- **The Hamiltonian field of a function linear at infinity induces a contact vector field on a
boundaryless section**: if the function is linear at infinity (homogeneous of degree `1`) and smooth
outside a compact set, its Hamiltonian field projects at infinity to exactly one vector field on
`S`, and this vector field is smooth and preserves the contact structure `ker ι^* α`. -/
theorem exists_forall_projectsAtInfinity_hamiltonianVectorField_iff
    (hFs : ∀ᶠ x in cocompact M, ContMDiffAt I 𝓘(ℝ) (⊤ : ℕ∞) F x) :
    ∃ V : (s : S) → TangentSpace J s, ContMDiff J J.tangent (⊤ : ℕ∞) (T% V) ∧
      PreservesDistribution J (SmoothForm.mpullback ι hσ.contMDiff α).kerDistribution V ∧
      ∀ V', ProjectsAtInfinity hσ.openProjection (ω.hamiltonianVectorField F) V' ↔ V' = V := by
  have hiff := fun V ↦ hF.projectsAtInfinity_hamiltonianVectorField_iff hσ h hZα (V := V)
    (hFs.mono fun x hx ↦ hx.mdifferentiableAt (by simp))
  have := hσ.finiteDimensional
  have hβ := hσ.isContactForm_mpullback h.isNondegenerate h.mextDeriv_eq hZα
  have hf := (hF.contMDiff_liouvilleBoundaryProfile hσ h hZα (m := ⊤) (by simp) hFs).neg
  refine ⟨_, fun s ↦ ?_, ?_, hiff⟩
  · have : FiniteDimensional ℝ E' :=
      finiteDimensional_of_injective_mfderiv (hσ.injective_mfderiv s)
    exact hβ.contMDiff_contactHamiltonianVectorField le_rfl hf s
  · rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
    · exact preservesDistribution_iff.2 fun _ _ _ _ _ s ↦ isEmptyElim s
    have : FiniteDimensional ℝ E' :=
      finiteDimensional_of_injective_mfderiv (hσ.injective_mfderiv s)
    exact (hβ.isContactHamiltonianVectorField_contactHamiltonianVectorField _).preservesDistribution
      (hβ.mdifferentiable_contactHamiltonianVectorField (hf.of_le (by simp)))

/-- **A function linear at infinity is determined outside a compact set by its contact vector
field**: if two functions are linear at infinity (homogeneous of degree `1`) and differentiable
outside a compact set, and their Hamiltonian fields project at infinity to the same vector field on
a boundaryless section, then the functions agree outside a compact set. -/
theorem eventuallyEq_of_projectsAtInfinity
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) (hG : IsHomogeneousAtInfinity Z 1 G)
    (hGd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) G x)
    (hFV : ProjectsAtInfinity hσ.openProjection (ω.hamiltonianVectorField F) V)
    (hGV : ProjectsAtInfinity hσ.openProjection (ω.hamiltonianVectorField G) V) :
    F =ᶠ[cocompact M] G := by
  rw [hF.projectsAtInfinity_hamiltonianVectorField_iff hσ h hZα hFd] at hFV
  rw [hG.projectsAtInfinity_hamiltonianVectorField_iff hσ h hZα hGd] at hGV
  refine (hF.liouvilleBoundaryProfile_eq_iff hσ h hZα hFd hG hGd).1
    (neg_injective (funext fun s ↦ ?_))
  have := hσ.finiteDimensional
  have : FiniteDimensional ℝ E' :=
    finiteDimensional_of_injective_mfderiv (hσ.injective_mfderiv s)
  have hβ := hσ.isContactForm_mpullback h.isNondegenerate h.mextDeriv_eq hZα
  -- The contact form recovers the Hamiltonian from its contact Hamiltonian field.
  rw [← hβ.apply_contactHamiltonianVectorField (-liouvilleBoundaryProfile Z ι 1 F), ← hFV, hGV,
    hβ.apply_contactHamiltonianVectorField]

end

end IsHomogeneousAtInfinity

include h hZα in
/-- **Every contact vector field on a boundaryless section comes from a function linear at
infinity**: a smooth vector field `V` on `S` preserving the contact structure `ker ι^* α` is the
projection at infinity of the Hamiltonian field of a smooth function on the completion which is
linear at infinity (homogeneous of degree `1`). -/
theorem IsLiouvilleSection.exists_projectsAtInfinity_hamiltonianVectorField
    (hV : ContMDiff J J.tangent (⊤ : ℕ∞) (T% V))
    (hVβ : PreservesDistribution J (SmoothForm.mpullback ι hσ.contMDiff α).kerDistribution V) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) F ∧ IsHomogeneousAtInfinity Z 1 F ∧
      ProjectsAtInfinity hσ.openProjection (ω.hamiltonianVectorField F) V := by
  have := hσ.finiteDimensional
  have hβ := hσ.isContactForm_mpullback h.isNondegenerate h.mextDeriv_eq hZα
  obtain ⟨F, hFs, hF, hFV⟩ := hσ.exists_contMDiff_liouvilleBoundaryProfile_eq h hZα (m := ⊤)
    (by simp) 1 ((SmoothForm.mpullback ι hσ.contMDiff α).contMDiff_apply_vectorField hV).neg
  refine ⟨F, hFs, hF, (hF.projectsAtInfinity_hamiltonianVectorField_iff hσ h hZα
    (.of_forall (hFs.mdifferentiable (by simp)))).2 (funext fun s ↦ ?_)⟩
  have : FiniteDimensional ℝ E' :=
    finiteDimensional_of_injective_mfderiv (hσ.injective_mfderiv s)
  have hV' := (hβ.preservesDistribution_kerDistribution_iff_eq
    (hV.mdifferentiable (by simp))).1 hVβ
  rw [hFV, ← Pi.neg_def, neg_neg]
  exact congrFun hV' s

end Section

/-! ### The correspondence on the ideal contact boundary -/

section IdealBoundary

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  (hσ : IsLiouvilleSection J Z ι) (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z))
  (hc : IsCompleteVectorField Z) (h : IsLiouvilleCompletion ω α W)
  (hZα : RoughForm.interior Z ω.val = α.val)

include h hZα

/-- The Hamiltonian field of a function linear at infinity (homogeneous of degree `1`) and
differentiable outside a compact set projects at infinity to exactly one vector field on the ideal
contact boundary, the contact Hamiltonian field of minus its boundary profile. The smooth structure
and the contact form are those of a boundaryless section of the flow, and the boundary profile is
the one on that section, transported to `∂∞M`. -/
theorem IsHomogeneousAtInfinity.projectsAtInfinity_openMk_iff
    (hF : IsHomogeneousAtInfinity Z 1 F)
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    letI := hσ.chartedSpace hZ hc
    haveI := hσ.isManifold_chartedSpace hZ hc
    ∀ V : (q : IdealContactBoundary Z) → TangentSpace J q,
      ProjectsAtInfinity (IdealContactBoundary.openMk (Z := Z)) (ω.hamiltonianVectorField F) V ↔
        V = (hσ.idealContactForm hZ hc α).contactHamiltonianVectorField
          (-(liouvilleBoundaryProfile Z ι 1 F ∘ (hσ.idealBoundaryDiffeomorph hZ hc).symm)) := by
  let := hσ.chartedSpace hZ hc
  have := hσ.isManifold_chartedSpace hZ hc
  have := hσ.boundarylessManifold_chartedSpace hZ hc
  intro V
  simpa only [hσ.openProjection_comp_idealBoundaryDiffeomorph_symm hZ hc,
    hσ.mpullback_comp_idealBoundaryDiffeomorph_symm hZ hc, liouvilleBoundaryProfile_comp] using
    hF.projectsAtInfinity_hamiltonianVectorField_iff
      (hσ.isLiouvilleSection_comp_idealBoundaryDiffeomorph_symm hZ hc) h hZα hFd (V := V)

/-- **The Hamiltonian field of a function linear at infinity induces a contact vector field on the
ideal contact boundary.** If `F` is linear at infinity (homogeneous of degree `1`) and smooth
outside a compact set, then `X_F` projects at infinity to exactly one vector field on `∂∞M`, and
this vector field is smooth and preserves the contact structure of `∂∞M`. The smooth structure and
the contact form are those of a boundaryless section of the flow. -/
theorem IsHomogeneousAtInfinity.exists_forall_projectsAtInfinity_openMk_iff
    (hF : IsHomogeneousAtInfinity Z 1 F)
    (hFs : ∀ᶠ x in cocompact M, ContMDiffAt I 𝓘(ℝ) (⊤ : ℕ∞) F x) :
    letI := hσ.chartedSpace hZ hc
    haveI := hσ.isManifold_chartedSpace hZ hc
    ∃ V : (q : IdealContactBoundary Z) → TangentSpace J q,
      ContMDiff J J.tangent (⊤ : ℕ∞) (T% V) ∧
      PreservesDistribution J (hσ.idealContactForm hZ hc α).kerDistribution V ∧
      ∀ V', ProjectsAtInfinity (IdealContactBoundary.openMk (Z := Z))
        (ω.hamiltonianVectorField F) V' ↔ V' = V := by
  let := hσ.chartedSpace hZ hc
  have := hσ.isManifold_chartedSpace hZ hc
  have := hσ.boundarylessManifold_chartedSpace hZ hc
  simpa only [hσ.openProjection_comp_idealBoundaryDiffeomorph_symm hZ hc,
    hσ.mpullback_comp_idealBoundaryDiffeomorph_symm hZ hc] using
    hF.exists_forall_projectsAtInfinity_hamiltonianVectorField_iff
      (hσ.isLiouvilleSection_comp_idealBoundaryDiffeomorph_symm hZ hc) h hZα hFs

/-- **A function linear at infinity is determined outside a compact set by its contact vector field
on the ideal contact boundary**: if two functions are linear at infinity (homogeneous of degree `1`)
and differentiable outside a compact set, and their Hamiltonian fields project at infinity to the
same vector field on `∂∞M`, then the functions agree outside a compact set. The smooth structure is
that of a boundaryless section of the flow. -/
theorem IsHomogeneousAtInfinity.eventuallyEq_of_projectsAtInfinity_openMk
    (hF : IsHomogeneousAtInfinity Z 1 F)
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) (hG : IsHomogeneousAtInfinity Z 1 G)
    (hGd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) G x) :
    letI := hσ.chartedSpace hZ hc
    ∀ V : (q : IdealContactBoundary Z) → TangentSpace J q,
      ProjectsAtInfinity (IdealContactBoundary.openMk (Z := Z)) (ω.hamiltonianVectorField F) V →
      ProjectsAtInfinity (IdealContactBoundary.openMk (Z := Z)) (ω.hamiltonianVectorField G) V →
      F =ᶠ[cocompact M] G := by
  let := hσ.chartedSpace hZ hc
  have := hσ.isManifold_chartedSpace hZ hc
  have := hσ.boundarylessManifold_chartedSpace hZ hc
  intro V hFV hGV
  rw [← hσ.openProjection_comp_idealBoundaryDiffeomorph_symm hZ hc] at hFV hGV
  exact hF.eventuallyEq_of_projectsAtInfinity _ h hZα hFd hG hGd hFV hGV

/-- **Every contact vector field on the ideal contact boundary comes from a function linear at
infinity**: a smooth vector field `V` on `∂∞M` preserving the contact structure is the projection
at infinity of the Hamiltonian field of a smooth function on the completion which is linear at
infinity (homogeneous of degree `1`). The smooth structure and the contact form are those of a
boundaryless section of the flow. -/
theorem IsLiouvilleSection.exists_projectsAtInfinity_openMk :
    letI := hσ.chartedSpace hZ hc
    haveI := hσ.isManifold_chartedSpace hZ hc
    ∀ V : (q : IdealContactBoundary Z) → TangentSpace J q,
      ContMDiff J J.tangent (⊤ : ℕ∞) (T% V) →
      PreservesDistribution J (hσ.idealContactForm hZ hc α).kerDistribution V →
      ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) F ∧ IsHomogeneousAtInfinity Z 1 F ∧
        ProjectsAtInfinity (IdealContactBoundary.openMk (Z := Z))
          (ω.hamiltonianVectorField F) V := by
  let := hσ.chartedSpace hZ hc
  have := hσ.isManifold_chartedSpace hZ hc
  have := hσ.boundarylessManifold_chartedSpace hZ hc
  intro V hV hVβ
  rw [← hσ.mpullback_comp_idealBoundaryDiffeomorph_symm hZ hc] at hVβ
  simpa only [hσ.openProjection_comp_idealBoundaryDiffeomorph_symm hZ hc] using
    (hσ.isLiouvilleSection_comp_idealBoundaryDiffeomorph_symm hZ
      hc).exists_projectsAtInfinity_hamiltonianVectorField h hZα hV hVβ

end IdealBoundary

end TauCeti
