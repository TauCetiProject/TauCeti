/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.OrientedSurface
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.EulerClass
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle.FirstChernClass

/-!
# The adjunction identity of an embedded pseudoholomorphic curve

Let `f : C → N` be a pseudoholomorphic embedding of a closed almost complex surface `(C, j)` into
an almost complex manifold `(N, J)`, for instance an embedded `J`-holomorphic curve of genus `g` in
an almost complex four-manifold, and orient `C` by `j`
(`TauCeti.SmoothAlmostComplexStructure.orientation`). The restricted tangent bundle splits as
`f^* (TN, J) ≃ (TC, j) ⊕ (N_f, J_N)`, so
`c₁(TC, j) + c₁(N_f, J_N) = f^* c₁(TN, J)`
(`TauCeti.SmoothEmbedding.firstChernClass_add_firstChernClass_normal_eq_singularCohomologyMap`).
Evaluating on the fundamental class `[C]`, and using `c₁(TC, j)[C] = χ(C)`
(`TauCeti.SmoothAlmostComplexStructure.evalFundamentalClass_firstChernClass_eq_eulerChar`),
gives

`⟨c₁(TN, J), f_*[C]⟩ = χ(C) + ⟨c₁(N_f, J_N), [C]⟩`

(`TauCeti.SmoothEmbedding.evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal`). When
`C` is connected, `χ(C) = 2 - 2g` for its topological genus `g`
(`TauCeti.Manifold.Orientation.eulerChar_eq_two_sub_two_mul_genus`), so

`⟨c₁(TN, J), f_*[C]⟩ = 2 - 2g + ⟨c₁(N_f, J_N), [C]⟩`

(`TauCeti.SmoothEmbedding.`
`evalFundamentalClass_firstChernClass_eq_two_sub_two_mul_genus_add_normal`). For a curve in the
class `A = f_*[C]` of a symplectic four-manifold with canonical class `κ = -c₁(TN, J)` this reads
`2g - 2 = ⟨c₁(N_f), [C]⟩ + κ · A`, the adjunction formula once the normal Chern number
`⟨c₁(N_f), [C]⟩` is identified with the self-intersection `A · A`; that identification is not made
here. No integrability of `j` or `J` is used.

## Main results

* `TauCeti.SmoothEmbedding.evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal`:
  `⟨c₁(TN, J), f_*[C]⟩ = χ(C) + ⟨c₁(N_f, J_N), [C]⟩` for a pseudoholomorphic embedding of a closed
  almost complex surface.
* `TauCeti.SmoothEmbedding.`
  `evalFundamentalClass_firstChernClass_eq_two_sub_two_mul_genus_add_normal`:
  `⟨c₁(TN, J), f_*[C]⟩ = 2 - 2g + ⟨c₁(N_f, J_N), [C]⟩` when the surface is moreover connected, of
  genus `g`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (the adjunction formula).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {X V G M N : Type} {P : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace G] {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N] [T2Space N] [SigmaCompactSpace N]
  {n : ℕ∞ω} {f : SmoothEmbedding 𝓘(ℝ, X) I' n M N} (hn : n ≠ 0)
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, X) M} {J : SmoothAlmostComplexStructure I' N}
  {k' : ℕ∞} (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ X) (hf : IsPseudoholomorphic j J f)
  (hX : finrank ℝ X = 2)
  (G₂ : Type) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ P = 2 * finrank ℂ G₂)]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ V = 2 * finrank ℂ G')]

/-- **The adjunction identity of an embedded pseudoholomorphic curve.** For a pseudoholomorphic
embedding `f : (C, j) → (N, J)` of a closed almost complex surface into a Hausdorff σ-compact
almost complex manifold, with `C` oriented by `j`, the first Chern class of `(TN, J)` evaluates
on `f_*[C]` to the Euler characteristic of `C` plus the first Chern number of the normal bundle:
`⟨c₁(TN, J), f_*[C]⟩ = χ(C) + ⟨c₁(N_f, J_N), [C]⟩`. -/
theorem evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) M
    (((j.orientation hX).toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨f, f.contMDiff.continuous⟩
        (firstChernClass G' (J.toContMDiff k').toContinuousComplexStructure.Fiber)).down =
      eulerChar M +
        (((j.orientation hX).toHomologicalOrientation hX).evalFundamentalClass hX
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
          (firstChernClass G₂ (f.normalComplexStructure hn J hdim fun x ↦
            mapsTo_tangentRange_of_isPseudoholomorphicAt hn
              (hf.isPseudoholomorphicAt x)).Fiber)).down := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  -- The tangent bundle `(TC, j)` is read with model fibre `ℂ`.
  have : Fact (finrank ℝ X = 2 * finrank ℂ ℂ) := ⟨by simp [hX]⟩
  rw [← HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap,
    ← firstChernClass_add_firstChernClass_normal_eq_singularCohomologyMap (k := ⊤) hn hdim hf
      ℂ G₂ G',
    map_add, ULift.add_down,
    j.evalFundamentalClass_firstChernClass_eq_eulerChar ⊤ ℂ hX]

/-- **The adjunction identity of an embedded pseudoholomorphic curve, in terms of the genus.** For
a pseudoholomorphic embedding `f : (C, j) → (N, J)` of a closed connected almost complex surface
into a Hausdorff σ-compact almost complex manifold, with `C` oriented by `j`, the first Chern class
of `(TN, J)` evaluates on `f_*[C]` to `2 - 2g` plus the first Chern number of the normal bundle,
where `g` is the topological genus of `C`: `⟨c₁(TN, J), f_*[C]⟩ = 2 - 2g + ⟨c₁(N_f, J_N), [C]⟩`. -/
theorem evalFundamentalClass_firstChernClass_eq_two_sub_two_mul_genus_add_normal
    [ConnectedSpace M] :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) M
    (((j.orientation hX).toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨f, f.contMDiff.continuous⟩
        (firstChernClass G' (J.toContMDiff k').toContinuousComplexStructure.Fiber)).down =
      2 - 2 * RiemannSurface.genus M +
        (((j.orientation hX).toHomologicalOrientation hX).evalFundamentalClass hX
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
          (firstChernClass G₂ (f.normalComplexStructure hn J hdim fun x ↦
            mapsTo_tangentRange_of_isPseudoholomorphicAt hn
              (hf.isPseudoholomorphicAt x)).Fiber)).down := by
  rw [evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal hn hdim hf hX G₂ G',
    (j.orientation hX).eulerChar_eq_two_sub_two_mul_genus hX]

end TauCeti.SmoothEmbedding
