/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Precomp
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# Global holomorphic pullback into the Riemann sphere

Global holomorphic functions on the Riemann sphere `OnePoint ℂ` are constant, so `𝒪_{ℙ¹}(⊤)` has a
unique `ℂ`-algebra homomorphism to any `ℂ`-algebra. Consequently global pullback does not
distinguish analytic maps from a nonempty source into the sphere, in contrast with the faithfulness
of pullback into Stein manifolds.

## Main definitions

* `TauCeti.holomorphicStructureSheaf.uniqueAlgHomOnePoint`: uniqueness of `ℂ`-algebra
  homomorphisms out of `𝒪_{ℙ¹}(⊤)`.

## Main results

* `TauCeti.holomorphicStructureSheaf.not_injective_precompTopAlgHom_onePoint`: failure of
  injectivity of global pullback into `OnePoint ℂ`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§1, 6.
-/

public noncomputable section

open Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

/-- There is a unique unital `ℂ`-algebra homomorphism from the global holomorphic functions on the
Riemann sphere `OnePoint ℂ` to any `ℂ`-algebra `A`. -/
@[instance_reducible]
def uniqueAlgHomOnePoint (A : Type*) [Semiring A] [Algebra ℂ A] :
    Unique ((holomorphicStructureSheaf 𝓘(ℂ) (OnePoint ℂ)).obj.obj (op ⊤) →ₐ[ℂ] A) :=
  let : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := IsManifold.of_le (n := ω) (by simp)
  uniqueAlgHomOfCompactSpace 𝓘(ℂ) (OnePoint ℂ) A

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- Global pullback of holomorphic functions into the Riemann sphere `OnePoint ℂ` from any nonempty
charted space `X` is not injective. -/
theorem not_injective_precompTopAlgHom_onePoint [Nonempty X] :
    ¬ Function.Injective
      (fun f : {f : X → OnePoint ℂ // ContMDiff I 𝓘(ℂ) ω f} ↦
        precompTopAlgHom I X f.val f.property) := by
  have : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := IsManifold.of_le (n := ω) (by simp)
  have : Nontrivial (OnePoint ℂ) :=
    ⟨((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
      fun h ↦ zero_ne_one (OnePoint.coe_injective h)⟩
  exact not_injective_precompTopAlgHom_of_compactSpace I X

end TauCeti.holomorphicStructureSheaf
