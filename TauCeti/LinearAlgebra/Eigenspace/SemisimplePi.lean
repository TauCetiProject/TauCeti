/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Semisimplicity of a finite product of endomorphisms
-/

public section

open Polynomial

namespace Module.End

/-- A finite product of semisimple endomorphisms acts semisimply on the product module. -/
theorem IsSemisimple.pi {K ι : Type*} [Field K] [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (f : ∀ i, Module.End K (M i)) (hf : ∀ i, (f i).IsSemisimple) :
    Module.End.IsSemisimple (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i) := by
  let e : (∀ i, M i) ≃ₗ[K] (∀ i, Module.AEval' (f i)) :=
    LinearEquiv.piCongrRight fun i ↦ Module.AEval'.of (f i)
  let ep : Module.AEval' (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i) ≃ₗ[K[X]]
      (∀ i, Module.AEval' (f i)) :=
    LinearEquiv.ofAEval _ e fun x ↦ by
      ext i
      simp [e, Module.AEval'.X_smul_of]
  have (i : ι) : IsSemisimpleModule K[X] (Module.AEval' (f i)) := hf i
  exact (ep.isSemisimpleModule_iff).mpr inferInstance

end Module.End
