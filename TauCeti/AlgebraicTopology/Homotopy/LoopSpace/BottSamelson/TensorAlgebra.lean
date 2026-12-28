/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import TauCeti.AlgebraicTopology.JamesReducedProduct.Homology.Algebra
public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesMap
import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesTheorem
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.PathSpace.Moore.Comparison.Homotopic

/-!
# The Bott–Samelson theorem

Let `(X, x₀)` be a pointed space, `ΣX` its reduced suspension and `Ω = Ωᴹ(ΣX)` the space of Moore
loops of `ΣX` at its basepoint, a topological monoid. For a commutative ring `k` the homology
`H_*(Ω; k)` is a graded algebra under the Pontryagin product. The meridians `s ↦ [x, s]` are a map
`X → Ω`, so they define a morphism of graded algebras

`T(H_*(X, x₀; k)) ⟶ H_*(Ω; k)`

from the tensor algebra of the reduced homology of `X`
(`TauCeti.ReducedSuspension.tensorAlgebraToLoopHomology`). The **Bott–Samelson theorem**
(`TauCeti.ReducedSuspension.isIso_tensorAlgebraToLoopHomology`) says that it is an isomorphism when
`X` is path-connected, `x₀` is closed with the homotopy extension property and `H_*(X, x₀; k)` is
flat over `k`. In particular this holds over every field, for every connected Hausdorff CW complex
with any basepoint (`TauCeti.ReducedSuspension.isIso_tensorAlgebraToLoopHomology_of_cwComplex`).
Path-connectedness is necessary: for `X = S⁰` the space `Ω` has the homotopy type of `ℤ`, and the
morphism is injective with image `k[t]` in `k[t, t⁻¹]`.

The proof goes through the James reduced product. The James map `J X → Ω` is a continuous
homomorphism, which on letters is the map given by the meridians, up to homotopy. So the morphism
above is the composite of the analogous map `T(H_*(X, x₀; k)) ⟶ H_*(J X; k)` with the map induced by
the James map (`TauCeti.JamesReducedProduct.tensorAlgebraToHomology_comp_map_jamesMap`). The first
is an isomorphism by the computation of the homology of `J X`, and the second by the James theorem.

## Main definitions

* `TauCeti.ReducedSuspension.tensorAlgebraToLoopHomology`: the morphism of graded algebras above.
* `TauCeti.ReducedSuspension.tensorAlgebraLoopHomologyMonIso`: the isomorphism of graded algebras.

## Main results

* `TauCeti.ReducedSuspension.isIso_tensorAlgebraToLoopHomology`,
  `TauCeti.ReducedSuspension.isIso_tensorAlgebraToLoopHomology_of_cwComplex`: the Bott–Samelson
  theorem.
* `TauCeti.ReducedSuspension.tensorAlgebraι_tensorAlgebraToLoopHomology_hom`: on generators the
  morphism is induced by any family of Moore loops which are the meridians up to reparametrization.
* `TauCeti.ReducedSuspension.tensorAlgebraToLoopHomology_naturality`: naturality in pointed maps.

## References

* R. Bott and H. Samelson, *On the Pontryagin product in spaces of paths*, Comment. Math. Helv. 27
  (1953), 320–337.
* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.J.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Topology
open scoped NNReal

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] {x₀ : X} (k : Type u) [CommRing k]

namespace ReducedSuspension

variable (X x₀) in
/-- The morphism of graded algebras `T(H_*(X, x₀; k)) ⟶ H_*(Ωᴹ(ΣX); k)` from the tensor algebra of
the reduced homology of `X`, for the Pontryagin product on the homology of the Moore loop space of
the reduced suspension. It extends the map induced by `X → Ωᴹ(ΣX)`, which sends a point to the
meridian through it. -/
def tensorAlgebraToLoopHomology :
    Mon.mk (tensorAlgebraObj (gradedReducedSingularHomology (ModuleCat.of k k) X x₀)) ⟶
      Mon.mk ((gradedSingularHomology (ModuleCat.of k k)).obj
        (TopCat.of (MooreLoopSpace (ReducedSuspension X x₀) basepoint))) :=
  tensorAlgebraLift (gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀ ≫
    (gradedSingularHomology (ModuleCat.of k k)).map
      (TopCat.ofHom ⟨fun x ↦ (meridian x).toMooreLoop, by fun_prop⟩))

/-- `tensorAlgebraToLoopHomology` is the extension of the map induced by any family `μ` of Moore
loops such that `μ x` is a reparametrization of the meridian through `x`, for instance the Moore
meridians `TauCeti.ReducedSuspension.mooreMeridian`. -/
theorem tensorAlgebraToLoopHomology_eq_tensorAlgebraLift
    (μ : C(X, MooreLoopSpace (ReducedSuspension X x₀) basepoint))
    (hμ : ∀ x, (μ x).toPath = meridian x) :
    tensorAlgebraToLoopHomology X x₀ k =
      tensorAlgebraLift (gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀ ≫
        (gradedSingularHomology (ModuleCat.of k k)).map (TopCat.ofHom μ)) := by
  rw [tensorAlgebraToLoopHomology]
  refine congrArg (fun f ↦ tensorAlgebraLift (_ ≫ f)) (funext fun n ↦ ?_)
  exact ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of k k) n
    (MooreLoopSpace.homotopic_of_toPath_eq fun x ↦ by simp [hμ])

/-- On generators, `tensorAlgebraToLoopHomology` is induced by any family `μ` of Moore loops such
that `μ x` is a reparametrization of the meridian through `x`. -/
@[reassoc]
theorem tensorAlgebraι_tensorAlgebraToLoopHomology_hom
    (μ : C(X, MooreLoopSpace (ReducedSuspension X x₀) basepoint))
    (hμ : ∀ x, (μ x).toPath = meridian x) :
    tensorAlgebraι (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) ≫
        (tensorAlgebraToLoopHomology X x₀ k).hom =
      gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀ ≫
        (gradedSingularHomology (ModuleCat.of k k)).map (TopCat.ofHom μ) := by
  rw [tensorAlgebraToLoopHomology_eq_tensorAlgebraLift k μ hμ, tensorAlgebraι_tensorAlgebraLift_hom]

/-- **Naturality** of `tensorAlgebraToLoopHomology` in pointed maps. -/
@[reassoc]
theorem tensorAlgebraToLoopHomology_naturality {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    tensorAlgebraFunctor.map (gradedReducedSingularHomologyMap (ModuleCat.of k k) f hf) ≫
        tensorAlgebraToLoopHomology Y y₀ k =
      tensorAlgebraToLoopHomology X x₀ k ≫
        Mon.Hom.mk' ((gradedSingularHomology (ModuleCat.of k k)).map
          (TopCat.ofHom (MooreLoopSpace.map (map f hf) (map_basepoint f hf)).toContinuousMap)) := by
  refine tensorAlgebra_hom_ext_generator ?_
  rw [Mon.comp_hom', Mon.comp_hom', tensorAlgebraι_naturality_assoc,
    tensorAlgebraι_tensorAlgebraToLoopHomology_hom k ⟨fun y ↦ (meridian y).toMooreLoop, by fun_prop⟩
      (by simp), gradedReducedSingularHomologyι_naturality_assoc,
    tensorAlgebraι_tensorAlgebraToLoopHomology_hom_assoc k
      ⟨fun x ↦ (meridian x).toMooreLoop, by fun_prop⟩ (by simp), ← Functor.map_comp,
    ← Functor.map_comp, ← TopCat.ofHom_comp, ← TopCat.ofHom_comp]
  -- the meridian through `f x` and the image under `Σf` of the meridian through `x` agree
  refine congrArg (_ ≫ ·) (funext fun n ↦ ?_)
  exact ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of k k) n
    (MooreLoopSpace.homotopic_of_toPath_eq fun x ↦
      Path.ext <| funext fun s ↦ by simp [MooreLoopSpace.toPath_apply])

end ReducedSuspension

namespace JamesReducedProduct

open ReducedSuspension

/-- The map from the tensor algebra to `H_*(J X; k)` that multiplies letters, followed by the map
induced by the James map `J X → Ωᴹ(ΣX)`, is the map that multiplies meridians. -/
@[reassoc]
theorem tensorAlgebraToHomology_comp_map_jamesMap (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 ↔ x = x₀) :
    tensorAlgebraToHomology X x₀ k ≫ (gradedSingularHomology (ModuleCat.of k k)).map
        (TopCat.ofHom (jamesMap u hu).toContinuousMap) =
      (tensorAlgebraToLoopHomology X x₀ k).hom := by
  rw [tensorAlgebraToHomology_comp_map, tensorAlgebraToLoopHomology_eq_tensorAlgebraLift k
    (mooreMeridian u fun x ↦ (hu x).1) (toPath_mooreMeridian u _),
    homologyLetter_comp_map _ _ _ (jamesMap_letter u hu)]

end JamesReducedProduct

namespace ReducedSuspension

/-- **The Bott–Samelson theorem.** Let `X` be a path-connected space whose basepoint `x₀` is closed
with the homotopy extension property, and let `k` be a commutative ring such that the reduced
homology `H_*(X, x₀; k)` is flat, for instance a field. Then the map from the tensor algebra of
`H_*(X, x₀; k)` to the Pontryagin algebra `H_*(Ωᴹ(ΣX); k)` given by the meridians is an
isomorphism of graded algebras. -/
theorem isIso_tensorAlgebraToLoopHomology [PathConnectedSpace X]
    [∀ q, Module.Flat k ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
      (ModuleCat.of k k) q : ModuleCat.{u} k)]
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) (hx₀ : IsClosed ({x₀} : Set X)) :
    IsIso (tensorAlgebraToLoopHomology X x₀ k) := by
  -- a function vanishing exactly at the basepoint, for the James map
  obtain ⟨N⟩ := nonempty_ndrPair_iff.2 ⟨hx₀, h⟩
  let u : C(X, ℝ≥0) := .comp ⟨unitInterval.toNNReal, by fun_prop⟩ N.control
  have hu (x : X) : u x = 0 ↔ x = x₀ :=
    NNReal.coe_eq_zero.symm.trans (Set.Icc.coe_eq_zero.trans (N.control_eq_zero_iff x))
  have := JamesReducedProduct.isIso_tensorAlgebraToHomology k hx₀ h.nonempty_neighborhoodDeformation
  have hj := JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap u hu h
  let j := (gradedSingularHomology (ModuleCat.of k k)).map
    (TopCat.ofHom (JamesReducedProduct.jamesMap u hu).toContinuousMap)
  have (n : ℕ) : IsIso (j n) := hj.isIso_singularHomologyMap (ModuleCat.of k k) n
  have : IsIso j := GradedObject.isIso_of_isIso_apply j
  have : IsIso ((Mon.forget _).map (tensorAlgebraToLoopHomology X x₀ k)) := by
    rw [Mon.forget_map, ← JamesReducedProduct.tensorAlgebraToHomology_comp_map_jamesMap k u hu]
    exact IsIso.comp_isIso (f := JamesReducedProduct.tensorAlgebraToHomology X x₀ k) (h := j)
  exact isIso_of_reflects_iso _ (Mon.forget _)

/-- **The Bott–Samelson theorem for CW complexes**: for a connected Hausdorff CW complex `X` with
any basepoint and a commutative ring `k` over which the reduced homology of `X` is flat, for
instance a field, the homology algebra of `Ωᴹ(ΣX)` is the tensor algebra of the reduced homology of
`X`. -/
theorem isIso_tensorAlgebraToLoopHomology_of_cwComplex [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] [ConnectedSpace X]
    [∀ q, Module.Flat k ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
      (ModuleCat.of k k) q : ModuleCat.{u} k)] :
    IsIso (tensorAlgebraToLoopHomology X x₀ k) :=
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  isIso_tensorAlgebraToLoopHomology k (hasHomotopyExtensionProperty_singleton_of_cwComplex x₀)
    isClosed_singleton

/-- **The homology algebra of the loop space of a suspension is a tensor algebra**: the isomorphism
of graded algebras `T(H_*(X, x₀; k)) ≅ H_*(Ωᴹ(ΣX); k)` of the Bott–Samelson theorem. -/
def tensorAlgebraLoopHomologyMonIso [PathConnectedSpace X]
    [∀ q, Module.Flat k ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
      (ModuleCat.of k k) q : ModuleCat.{u} k)]
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) (hx₀ : IsClosed ({x₀} : Set X)) :
    Mon.mk (tensorAlgebraObj (gradedReducedSingularHomology (ModuleCat.of k k) X x₀)) ≅
      Mon.mk ((gradedSingularHomology (ModuleCat.of k k)).obj
        (TopCat.of (MooreLoopSpace (ReducedSuspension X x₀) basepoint))) :=
  have := isIso_tensorAlgebraToLoopHomology k h hx₀
  asIso (tensorAlgebraToLoopHomology X x₀ k)

/-- The Bott–Samelson isomorphism is `tensorAlgebraToLoopHomology`, which multiplies meridians. -/
@[simp]
theorem tensorAlgebraLoopHomologyMonIso_hom [PathConnectedSpace X]
    [∀ q, Module.Flat k ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
      (ModuleCat.of k k) q : ModuleCat.{u} k)]
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) (hx₀ : IsClosed ({x₀} : Set X)) :
    (tensorAlgebraLoopHomologyMonIso k h hx₀).hom = tensorAlgebraToLoopHomology X x₀ k :=
  (rfl)

end ReducedSuspension

end TauCeti
