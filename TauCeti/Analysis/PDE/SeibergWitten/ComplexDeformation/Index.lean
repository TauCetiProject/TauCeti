/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Section
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Index

/-!
# The index along the homotopy from the Atiyah–Hitchin–Singer operator to `δ_ω`

Let `(M, g, o)` be a closed oriented Riemannian four-manifold, modelled on `ℝⁿ`, with a compatible
almost complex structure `J`. The operators `δ_t = (1 - t) δ₀ + t δ_ω`
(`TauCeti.SeibergWitten.deformationHomotopySection`) of the straight path from the
Atiyah–Hitchin–Singer operator `δ₀ = (-d*, √2 d⁺)` to Taubes's complex-linear operator `δ_ω` are
first-order elliptic differential operators `Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺)` which differ from `δ₀`
by bundle maps (`TauCeti.SeibergWitten.isSectionElliptic_deformationHomotopySection`,
`TauCeti.SeibergWitten.deformationHomotopySection_sub_mem_differentialOperators_zero`). This file
places them in the Fredholm theory of elliptic operators on a closed manifold and shows that their
index does not change along the path.

That theory is developed for operators between complex bundles, so the real operators are
complexified (`ContMDiffSection.complexifyLinearMap`), acting on the sections of `ℂ ⊗ Λ¹ T*M` and
`ℂ ⊗ (Λ⁰ T*M ⊕ Λ⁺)`.

* The complexified `δ_t` is an elliptic classical pseudodifferential operator of order `1`
  (`TauCeti.SeibergWitten.`
  `complexifyLinearMap_deformationHomotopySection_mem_sectionClassicalPseudodifferentialOperators`,
  `TauCeti.SeibergWitten.`
  `isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopySection`).
  So, on a closed manifold, it extends to a Fredholm operator `H^s → H^{s - 1}` between the Sobolev
  spaces of the two bundles for every real `s`
  (`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`), and its cokernel
  on smooth sections is finite-dimensional
  (`TauCeti.IsSectionClassicalElliptic.finiteDimensional_coker`).
* The complexified `δ_t - δ₀` is a classical pseudodifferential operator of order `0`, and
  perturbations of lower order keep the index on smooth sections
  (`TauCeti.IsSectionClassicalElliptic.index_add_of_mem_sub_one`). So the complexified `δ_t` has the
  index of the complexified `δ₀`
  (`TauCeti.SeibergWitten.index_complexifyLinearMap_deformationHomotopySection`).
* A real operator and its complexification have the same index
  (`ContMDiffSection.index_complexifyLinearMap`), so the real operator `δ_t` on smooth sections has
  the index `dim ker - dim coker` of `δ₀` for every `t`
  (`TauCeti.SeibergWitten.index_deformationHomotopySection`). In particular `δ_ω` and `δ₀` have the
  same index.

## Main results

* `TauCeti.SeibergWitten.isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopySection`:
  every complexified `δ_t` is an elliptic classical pseudodifferential operator of order `1`.
* `TauCeti.SeibergWitten.index_deformationHomotopySection`: the index of `δ_t` is the index of `δ₀`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* M. F. Atiyah, N. J. Hitchin and I. M. Singer, *Self-duality in four-dimensional Riemannian
  geometry*, Proc. Roy. Soc. London Ser. A 362 (1978), 425–461, §6 (the deformation complex and its
  index).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the index depends only on the principal symbol).
-/

public section

noncomputable section

open Bundle Module exteriorPower ContMDiffSection
open scoped Manifold ContDiff TensorProduct TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))
  (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M) (hJo : J.IsCompatibleOrientation o)

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

namespace SeibergWitten

/-! ### The complexified operators in the pseudodifferential calculus -/

/-- **The complexified `δ_t` is a classical pseudodifferential operator of order `1`.** -/
theorem
    complexifyLinearMap_deformationHomotopySection_mem_sectionClassicalPseudodifferentialOperators
    (t : ℝ) :
    complexifyLinearMap (deformationHomotopySection o J hJo t) ∈
      sectionClassicalPseudodifferentialOperators 1 := by
  have h := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (deformationHomotopySection_mem_differentialOperators_one o J hJo t)
  -- The ℝ-structures on the fibres `Trivial M ℝ x` carried by the type of `δ_t` are found along
  -- different instance paths than those synthesized here; `convert` reconciles them.
  convert h using 2
  simp

/-- **The complexified `δ_t` is elliptic**, as a classical pseudodifferential operator of
order `1`. -/
theorem isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopySection (t : ℝ) :
    IsSectionClassicalElliptic 1 (complexifyLinearMap (deformationHomotopySection o J hJo t)) := by
  have h := (isSectionClassicalElliptic_complexifyLinearMap_iff
    (deformationHomotopySection_mem_differentialOperators_one o J hJo t)).2
    (isSectionElliptic_deformationHomotopySection o J hJo t)
  simpa using h

/-! ### The index on smooth sections -/

/-- **The index of the complexified `δ_t` does not depend on `t`.** On a closed four-manifold, the
index `dim ker - dim coker` of the complexified `δ_t` acting on smooth sections is that of the
complexified `δ₀`: they differ by an operator of order `0`. -/
theorem index_complexifyLinearMap_deformationHomotopySection [CompactSpace M] (t : ℝ) :
    (complexifyLinearMap (deformationHomotopySection o J hJo t)).index =
      (complexifyLinearMap (deformationHomotopySection o J hJo 0)).index := by
  have hP :=
    complexifyLinearMap_deformationHomotopySection_mem_sectionClassicalPseudodifferentialOperators
      o J hJo 0
  -- `δ_t - δ₀` has order `0`, and so does its complexification. As for `δ_t` itself, `convert`
  -- reconciles the instance paths of the fibres `Trivial M ℝ x`.
  have hR : complexifyLinearMap (deformationHomotopySection o J hJo t) -
      complexifyLinearMap (deformationHomotopySection o J hJo 0) ∈
        sectionClassicalPseudodifferentialOperators 0 := by
    have h := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
      (deformationHomotopySection_sub_mem_differentialOperators_zero o J hJo t)
    rw [map_sub] at h
    convert h using 2 <;> simp
  rw [← add_sub_cancel (complexifyLinearMap (deformationHomotopySection o J hJo 0))
    (complexifyLinearMap (deformationHomotopySection o J hJo t))]
  exact (isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopySection o J hJo 0)
    |>.index_add_of_mem_sub_one hP (by rwa [sub_self])

/-- **The index of `δ_t` on smooth sections is the index of `δ₀`.** On a closed four-manifold, the
real operator `δ_t : Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺)` has the index `dim ker - dim coker` of the
Atiyah–Hitchin–Singer operator `δ₀`, for every `t`; in particular `δ_ω` and `δ₀` have the same
index. -/
theorem index_deformationHomotopySection [CompactSpace M] (t : ℝ) :
    (deformationHomotopySection o J hJo t).index = (asdDeformationSection o).index := by
  have h := index_complexifyLinearMap_deformationHomotopySection o J hJo t
  simpa using h

end SeibergWitten

end TauCeti
