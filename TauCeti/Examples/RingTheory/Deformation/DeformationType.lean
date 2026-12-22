/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.DeformationType

/-!
# Checks for global deformation types and framed deformations of a fixed type

With no frames, the framed deformations of type `𝒮` are the deformations of type `𝒮`. Over the
residue field there is exactly one framed deformation of type `𝒮` when `ρbar` is continuous. The
local lift of a framed lift does not change under simultaneous strict conjugation, while the
unframed restriction changes by conjugation; only its strict class is invariant. With unrestricted
local problems the deformations of type `𝒮` are the deformations with determinant `χ`.
-/

public section

open CategoryTheory Matrix

universe w

namespace TauCeti.Examples

open Deformation ArtinLocalAlg

variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {n : Type*} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k} {A : ArtinLocalAlg Λ k}
  {S : Type*} {H : S → Type*} [∀ v, Monoid (H v)] [∀ v, TopologicalSpace (H v)]
  {ι : ∀ v, H v →ₜ* G}

/-- With no frames, the framed deformations of type `𝒮` are the deformations of type `𝒮`. -/
example (𝒮 : DeformationType Λ ρbar ι) (T : Type w) [IsEmpty T] :
    IsIso (𝒮.problem.forgetFraming T) :=
  inferInstance

/-- Over the residue field there is at most one framed deformation of type `𝒮`. -/
example (𝒮 : DeformationType Λ ρbar ι) (T : Type*)
    (c c' : (𝒮.problem.framedStrictClassSubfunctor T).toFunctor.obj (residue Λ k)) : c = c' :=
  Subsingleton.elim c c'

/-- A continuous residual representation has a framed deformation of type `𝒮` over the residue
field. -/
example (𝒮 : DeformationType Λ ρbar ι) (T : Type*) (h : IsLocallyConstant ρbar) :
    Nonempty ((𝒮.problem.framedStrictClassSubfunctor T).toFunctor.obj (residue Λ k)) :=
  (𝒮.problem.nonempty_framedStrictClassSubfunctor_residue_iff T).mpr h

/-- The local lift of a framed lift is unchanged by simultaneous strict conjugation. -/
example {T : Type*} (v : S) (t : T) (b : A.strictKernel n) (x : FramedLift ρbar T A) :
    (b • x).localLift (ι v) t = x.localLift (ι v) t := by
  simp

/-- The unframed restriction of a lift changes by conjugation under strict conjugation. -/
example (v : S) (b : A.strictKernel n) (ρ : Lift ρbar A) (h : H v) :
    (b • ρ).restrict (ι v) h = b * ρ.restrict (ι v) h * (b : GL n A.obj.left)⁻¹ := by
  simp

/-- The strict class of the unframed restriction does not change under strict conjugation. -/
example (v : S) (b : A.strictKernel n) (ρ : Lift ρbar A) :
    (StrictClass.mk (b • ρ)).restrict (ι v) = (StrictClass.mk ρ).restrict (ι v) :=
  congrArg (StrictClass.restrict (ι v)) (StrictClass.mk_eq_mk_iff.mpr ⟨b⁻¹, inv_smul_smul b ρ⟩)

/-- The local lifts of a framed deformation of type `𝒮` satisfy the local problems. -/
example (𝒮 : DeformationType Λ ρbar ι) {T : Type*} (x : FramedLift ρbar T A)
    (hx : x.toLift ∈ 𝒮.problem.obj A) (v : S) (t : T) :
    x.localLift (ι v) t ∈ (𝒮.localProblem v).obj A := by
  simpa using 𝒮.localLift_mem_localProblem
    ((𝒮.problem.mk_mem_framedStrictClassSubfunctor_obj_iff).mpr hx) v t

/-- With unrestricted local problems, the deformations of type `𝒮` are those with determinant `χ`.
-/
example (𝒮 : DeformationType Λ ρbar ι) (h : ∀ v, 𝒮.localProblem v = ⊤) :
    𝒮.problem.strictClassSubfunctor = fixedDetStrictClassFunctor Λ ρbar 𝒮.det := by
  rw [𝒮.problem_eq_fixedDet h, DeformationProblem.strictClassSubfunctor_fixedDet]

end TauCeti.Examples
