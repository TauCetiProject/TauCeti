/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended.FibreOne
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The fibre at one of the affine deformation to the normal cone

The evaluation map on the extended Rees algebra exhibits the original affine scheme
as the fibre of the deformation over the unit section of the affine line.

Adapted from Paul-Lez/GromovWitten (Apache-2.0), revision
`f27f369076556f42df6f09bb02cdd802fc0bfa2f`,
`GromovWitten/AlgebraicGeometry/Cones/DeformationSpaceGeometry.lean`, lines 248–255.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace Ideal.extendedReesAlgebra

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- Evaluation at one on the extended Rees algebra is the pushout of evaluation at one
on the polynomial ring along the deformation parameter map. -/
theorem isPushout_evalOne :
    IsPushout (CommRingCat.ofHom (aevalTInv I).toRingHom)
      (CommRingCat.ofHom (Polynomial.evalRingHom (1 : R)))
      (CommRingCat.ofHom (evalOne I).toRingHom) (𝟙 (CommRingCat.of R)) := by
  have w : CommRingCat.ofHom (aevalTInv I).toRingHom ≫ CommRingCat.ofHom (evalOne I).toRingHom =
      CommRingCat.ofHom (Polynomial.evalRingHom (1 : R)) ≫ 𝟙 (CommRingCat.of R) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      change evalOne I (aevalTInv I (Polynomial.C r)) = (Polynomial.C r).eval 1
      rw [Polynomial.eval_C, Polynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]
      exact Algebra.algebraMap_self_apply r
    · simp [aevalTInv_X]
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w (fun s ↦ s.inr) ?_ (fun _ ↦ by simp)
    (fun _ _ _ h ↦ by simpa using h)⟩⟩
  intro s
  have hs (p : Polynomial R) : s.inl.hom (aevalTInv I p) = s.inr.hom (p.eval 1) :=
    congrArg (fun f ↦ f.hom p) s.condition
  apply CommRingCat.hom_ext
  ext x
  change s.inr.hom (evalOne I x) = s.inl.hom x
  have h : x - algebraMap R I.extendedReesAlgebra (evalOne I x) ∈ RingHom.ker s.inl.hom := by
    have hker : RingHom.ker (evalOne I : I.extendedReesAlgebra →+* R) ≤ RingHom.ker s.inl.hom := by
      rw [ker_evalOne, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub,
        map_one, sub_eq_zero]
      simpa [aevalTInv_X] using hs Polynomial.X
    exact hker (by simp [RingHom.mem_ker])
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h
  rw [h]
  have hc := hs (Polynomial.C (evalOne I x))
  rw [Polynomial.eval_C, Polynomial.C_eq_algebraMap, AlgHom.commutes] at hc
  exact hc.symm

/-- The fibre over the unit section of the affine parameter line is canonically
the original affine scheme, via evaluation at one. -/
theorem isPullback_evalOne :
    IsPullback (Spec.map (CommRingCat.ofHom (evalOne I).toRingHom))
      (𝟙 (Spec (.of R))) (Spec.map (CommRingCat.ofHom (aevalTInv I).toRingHom))
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : R)))) := by
  simpa using isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_evalOne I)

end Ideal.extendedReesAlgebra
