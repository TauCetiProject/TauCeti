/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Precomp

/-!
# Faithfulness of global holomorphic pullback on Stein manifolds

Holomorphic separability on a finite-dimensional boundaryless Stein manifold supplies global
sections distinguishing any two points. Consequently, global pullback distinguishes analytic maps
into a Stein target, and the action of self-biholomorphisms on the global function algebra is
faithful.

## References

* O. Benoist, *Stein spaces and Stein algebras*, arXiv:2410.05521, Proposition 3.4.
* H. Grauert and R. Remmert, *Theory of Stein Spaces*, Chapter V, §7.
-/

public noncomputable section

open Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℂ E' H')
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- On a finite-dimensional boundaryless Stein manifold `Y`, any two distinct points are separated
by a global section of `holomorphicStructureSheaf J Y`. -/
theorem exists_apply_ne_of_isSteinManifold [FiniteDimensional ℂ E'] [J.Boundaryless]
    [IsManifold J 1 Y] [IsSteinManifold J Y] {y₁ y₂ : Y} (hy : y₁ ≠ y₂) :
    ∃ s : (holomorphicStructureSheaf J Y).obj.obj (op ⊤),
      s ⟨y₁, trivial⟩ ≠ s ⟨y₂, trivial⟩ := by
  obtain ⟨h, hh, hne⟩ := IsSteinManifold.exists_mdifferentiable_apply_ne (I := J) hy
  refine ⟨ofContMDiff (fun y : (⊤ : Opens Y) ↦ h y.val) (hh.contMDiff.comp contMDiff_subtypeVal),
    ?_⟩
  rwa [ofContMDiff_apply (I := J), ofContMDiff_apply (I := J)]

variable {I X J} in
/-- Two `C^ω` maps from an arbitrary charted space `X` into a finite-dimensional boundaryless Stein
manifold `Y` that induce the same `precompTopAlgHom` are equal. -/
theorem eq_of_precompTopAlgHom_eq_of_isSteinManifold [FiniteDimensional ℂ E'] [J.Boundaryless]
    [IsManifold J 1 Y] [IsSteinManifold J Y] {f g : X → Y}
    {hf : ContMDiff I J ω f} {hg : ContMDiff I J ω g}
    (h : precompTopAlgHom I X f hf = precompTopAlgHom I X g hg) : f = g :=
  eq_of_precompTopAlgHom_eq_of_forall_ne_exists_apply_ne
    (fun _ _ hne ↦ exists_apply_ne_of_isSteinManifold J hne) h

variable {J} in
/-- **Faithfulness of global holomorphic pullback into a Stein manifold.** For any charted space
`X` and any finite-dimensional boundaryless Stein manifold `Y`, global pullback `precompTopAlgHom`
is injective on `C^ω` maps `X → Y`. -/
theorem precompTopAlgHom_injective_of_isSteinManifold [FiniteDimensional ℂ E'] [J.Boundaryless]
    [IsManifold J 1 Y] [IsSteinManifold J Y] :
    Function.Injective
      (fun f : {f : X → Y // ContMDiff I J ω f} ↦ precompTopAlgHom I X f.val f.property) :=
  precompTopAlgHom_injective_of_forall_ne_exists_apply_ne I X
    fun _ _ hne ↦ exists_apply_ne_of_isSteinManifold J hne

/-- On a finite-dimensional boundaryless Stein manifold `X`, the group homomorphism
`holomorphicAutToAlgAut I X` from `C^ω` self-diffeomorphisms to `ℂ`-algebra automorphisms of
`𝒪_X(⊤)` is injective. -/
theorem holomorphicAutToAlgAut_injective [FiniteDimensional ℂ E] [I.Boundaryless]
    [IsManifold I 1 X] [IsSteinManifold I X] :
    Function.Injective (holomorphicAutToAlgAut I X) :=
  holomorphicAutToAlgAut_injective_of_forall_ne_exists_apply_ne I X
    fun _ _ hne ↦ exists_apply_ne_of_isSteinManifold I hne

end TauCeti.holomorphicStructureSheaf
