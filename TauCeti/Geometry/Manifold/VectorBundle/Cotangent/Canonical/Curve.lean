/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical
import TauCeti.Topology.VectorBundle.Hom

/-!
# The canonical line of a complex curve is the tangent dual

On a complex curve the top-degree alternating covectors have degree one. Evaluation
on the one-entry tuple identifies each fibre with the strong complex dual of the tangent
fibre. The identification commutes with the native trivialization readings and induces
a homeomorphism of the two total spaces over the identity of the curve.
-/

public noncomputable section

open Bundle Module
open scoped Manifold

namespace TauCeti.CanonicalBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

local instance : Subsingleton (Fin (finrank ℂ ℂ)) := by rw [finrank_self]; infer_instance

/-- The unique index of a tuple of length `finrank ℂ ℂ = 1`. -/
def curveIndex : Fin (finrank ℂ ℂ) := ⟨0, by rw [finrank_self]; decide⟩

/-- A top-degree complex covector on a curve is a continuous complex-linear functional on its
tangent space. -/
def complexCurveDualEquiv (x : M) :
    CanonicalBundle 𝓘(ℂ) M x ≃L[ℂ] StrongDual ℂ (TangentSpace 𝓘(ℂ) x) := by
  -- The norm is local to the isometric equivalence construction. The tangent fibre is the
  -- model type synonym and retains its existing topology and complex scalar multiplication.
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℂ) x) := inferInstanceAs (NormedAddCommGroup ℂ)
  letI : NormedSpace ℂ (TangentSpace 𝓘(ℂ) x) := inferInstanceAs (NormedSpace ℂ ℂ)
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℂ) (E := TangentSpace 𝓘(ℂ) x)
    (F := ℂ) curveIndex).symm.toContinuousLinearEquiv

/-- The inverse fibre equivalence is `ContinuousAlternatingMap.ofSubsingleton` at
`curveIndex`. -/
theorem complexCurveDualEquiv_symm_apply (x : M) (η : StrongDual ℂ (TangentSpace 𝓘(ℂ) x)) :
    (complexCurveDualEquiv x).symm η =
      ContinuousAlternatingMap.ofSubsingleton ℂ (TangentSpace 𝓘(ℂ) x) ℂ curveIndex η := by
  simp [complexCurveDualEquiv, ContinuousAlternatingMap.ofSubsingletonLIE_apply]

/-- The functional of a canonical covector evaluates it on the constant one-entry tuple. -/
@[simp]
theorem complexCurveDualEquiv_apply (x : M) (ω : CanonicalBundle 𝓘(ℂ) M x)
    (v : TangentSpace 𝓘(ℂ) x) : complexCurveDualEquiv x ω v = ω (fun _ ↦ v) := by
  conv_rhs => rw [← (complexCurveDualEquiv x).symm_apply_apply ω]
  rw [complexCurveDualEquiv_symm_apply, ContinuousAlternatingMap.ofSubsingleton_apply_apply]

/-- The alternating covector of a functional evaluates it on the unique tuple entry. -/
theorem complexCurveDualEquiv_symm_apply_apply_at (x : M)
    (η : StrongDual ℂ (TangentSpace 𝓘(ℂ) x))
    (v : Fin (finrank ℂ ℂ) → TangentSpace 𝓘(ℂ) x) (i : Fin (finrank ℂ ℂ)) :
    ((complexCurveDualEquiv x).symm η) v = η (v i) := by
  rw [complexCurveDualEquiv_symm_apply, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Subsingleton.elim curveIndex i]

/-- The inverse fibre equivalence evaluates the functional on the entry at index zero. -/
@[simp]
theorem complexCurveDualEquiv_symm_apply_apply (x : M)
    (η : StrongDual ℂ (TangentSpace 𝓘(ℂ) x))
    (v : Fin (finrank ℂ ℂ) → TangentSpace 𝓘(ℂ) x) :
    ((complexCurveDualEquiv x).symm η) v = η (v curveIndex) :=
  complexCurveDualEquiv_symm_apply_apply_at x η v _

variable [IsManifold 𝓘(ℂ) 1 M]

private theorem continuous_complexCurveDualEquiv_symm :
    Continuous (fun p : TotalSpace (StrongDual ℂ ℂ)
      (fun x : M ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ) x)) ↦
      TotalSpace.mk' (ℂ [⋀^Fin (finrank ℂ ℂ)]→L[ℂ] ℂ) (E := CanonicalBundle 𝓘(ℂ) M)
        p.proj ((complexCurveDualEquiv p.proj).symm p.snd)) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine (FiberBundle.continuousAt_totalSpace _ _).2
    ⟨(FiberBundle.continuous_proj _ _).continuousAt, ?_⟩
  have hp := ((FiberBundle.continuousAt_totalSpace (StrongDual ℂ ℂ) id (x₀ := p)).1
    continuousAt_id).2
  let L := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℂ) (E := ℂ) (F := ℂ) curveIndex
  refine (L.continuous.continuousAt.comp hp).congr_of_eventuallyEq ?_
  apply Filter.Eventually.of_forall
  intro q
  simp only [id_eq, complexCurveDualEquiv_symm_apply,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply,
    hom_trivializationAt_apply, ContinuousAlternatingMap.inCoordinates_ofSubsingleton,
    L, Function.comp_apply, ContinuousAlternatingMap.ofSubsingletonLIE_apply]

/-- The canonical line and the strong dual of the complex tangent line have homeomorphic total
spaces. The homeomorphism acts by `complexCurveDualEquiv` over the identity of the curve. -/
def complexCurveDualHomeomorph :
    TotalSpace (ℂ [⋀^Fin (finrank ℂ ℂ)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ) M) ≃ₜ
      TotalSpace (StrongDual ℂ ℂ) (fun x : M ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ) x)) :=
  (bundleHomeomorph (fun x : M ↦ (complexCurveDualEquiv x).symm)
    continuous_complexCurveDualEquiv_symm).symm

@[simp]
theorem complexCurveDualHomeomorph_apply
    (p : TotalSpace (ℂ [⋀^Fin (finrank ℂ ℂ)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ) M)) :
    complexCurveDualHomeomorph p = ⟨p.proj, complexCurveDualEquiv p.proj p.snd⟩ := by
  simp only [complexCurveDualHomeomorph, bundleHomeomorph_symm_apply,
    ContinuousLinearEquiv.symm_symm]

@[simp]
theorem complexCurveDualHomeomorph_symm_apply
    (p : TotalSpace (StrongDual ℂ ℂ) (fun x : M ↦ StrongDual ℂ (TangentSpace 𝓘(ℂ) x))) :
    complexCurveDualHomeomorph.symm p = ⟨p.proj, (complexCurveDualEquiv p.proj).symm p.snd⟩ := by
  simp only [complexCurveDualHomeomorph, Homeomorph.symm_symm, bundleHomeomorph_apply]

end TauCeti.CanonicalBundle
