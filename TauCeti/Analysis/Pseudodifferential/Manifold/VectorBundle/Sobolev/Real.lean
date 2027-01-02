/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Eigenspace
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.Conjugation
public import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# Real Sobolev realizations of real operators and their almost complex structures

Let `E → M` and `E' → M` be smooth real vector bundles over a manifold modelled on `ℝⁿ`. A real
operator `D : Γ(E) → Γ(E')` whose complexification is a classical pseudodifferential operator of
order `m` acts between the real Sobolev spaces `H^s(M; E) → H^q(M; E')`, `q ≤ s - m`, the fixed
points of conjugation in the Sobolev spaces of the complexified bundles
(`TauCeti.sectionChartRealSobolevExtension`), and on smooth real sections it agrees with `D`
(`TauCeti.sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace`). This file equips those
spaces with the almost complex
structures of bundle maps, identifies the realizations which intertwine them, and shows that
realizations with the same principal part differ by compact operators: the data from which the
canonical orientations of real elliptic operators are built.

* **Almost complex structures.** A real operator `K : Γ(E) → Γ(E)` whose complexification has
  order `0`, such as a bundle map, with `K ∘ K = -1` on smooth sections, extends to
  `H^s(M; ℂ ⊗ E)` with square `-1`
  (`TauCeti.sectionChartSobolevExtension_complexifyLinearMap_comp_self`), since extensions compose.
  This is an almost complex structure of `H^s(M; ℂ ⊗ E)` as a real space
  (`TauCeti.sectionChartSobolevComplexStructure`). It commutes with conjugation, so it restricts to
  an almost complex structure of the real Sobolev space `H^s(M; E)`
  (`TauCeti.sectionChartRealSobolevComplexStructure`).
* **Complex-linear realizations.** If `D ∘ K = K' ∘ D` on smooth sections, then the extension of
  `D` and its real realization intertwine these almost complex structures
  (`TauCeti.isComplexLinearMap_sectionChartSobolevExtension`,
  `TauCeti.isComplexLinearMap_sectionChartRealSobolevExtension`).
* **Compact differences.** If the complexifications of two real operators `A` and `B` of order `m`
  differ by an operator of order `m' < m`, their real realizations `H^s → H^q`, `q ≤ s - m`, differ
  by a compact operator (`TauCeti.isCompactOperator_sectionChartRealSobolevExtension_sub`), by
  Rellich's theorem.
* **Canonical orientations.** If moreover `A` is elliptic, on a compact manifold, and intertwines
  bundle maps `K` and `K'` squaring to `-1`, then for the target order `q = s - m` the realization
  `H^s → H^(s - m)` of `A` is a complex-linear Fredholm operator and that of `B` a compact
  perturbation of it, so the determinant line of the realization of `B` carries the canonical
  orientation, the complex orientation of the realization of `A` transported along the segment
  between them
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`).
* **Linearity and the Sobolev scale.** The real realization is additive and real homogeneous in
  the operator (`TauCeti.sectionChartRealSobolevExtension_add`,
  `TauCeti.sectionChartRealSobolevExtension_sub`, `TauCeti.sectionChartRealSobolevExtension_smul`),
  so the realization of `A + r (B - A)` is `R_A + r (R_B - R_A)` for the realizations `R_A`, `R_B`
  of `A` and `B`, and every operator of that segment is itself a realization. For `s ≤ u` the
  inclusions `H^u ⊆ H^s` of real Sobolev spaces (`TauCeti.sectionChartRealSobolevInclusion`)
  intertwine the realizations of `D` at the orders
  `u` and `s` (`TauCeti.sectionChartRealSobolevExtension_sectionChartRealSobolevInclusion`) and the
  almost complex structures of a bundle map
  (`TauCeti.sectionChartRealSobolevComplexStructure_sectionChartRealSobolevInclusion`): these are
  the commuting squares through which canonical orientations at two Sobolev orders are compared
  (`TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientation`).

## Main definitions

* `TauCeti.sectionChartSobolevComplexStructure`, `TauCeti.sectionChartRealSobolevComplexStructure`:
  the almost complex structures of `H^s(M; ℂ ⊗ E)` and `H^s(M; E)` given by a bundle map `K` with
  `K ∘ K = -1`.

## Main results

* `TauCeti.sectionChartSobolevExtension_complexifyLinearMap_comp_self`: the extension of such a
  `K` squares to `-1`.
* `TauCeti.sectionChartRealSobolevComplexStructure_toSectionChartRealSobolevSpace`: the almost
  complex structure of `K` on `H^s(M; E)` acts on smooth sections as `K`.
* `TauCeti.isComplexLinearMap_sectionChartRealSobolevExtension`: real realizations of operators
  intertwining bundle maps are complex linear.
* `TauCeti.isCompactOperator_sectionChartRealSobolevExtension_sub`: real realizations of operators
  with the same principal part differ by a compact operator.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (orientations of determinant lines through
  the complex-linear part).
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph ContMDiffSection Module
open scoped ContDiff Manifold Distributions TensorProduct

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization F (π F E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).complexification.baseSet)
  (b : Module.Basis κ ℂ (Complexification F))
  (hb : ∀ k, Complexification.conj F (b k) = b k)

/-! ### Almost complex structures from bundle maps -/

section ComplexStructure

variable {he ψ t ρ hρ b} {K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ]
  Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯}

/-- **The extension of a bundle map squaring to `-1` squares to `-1`.** If `K : Γ(E) → Γ(E)` has
complexification of order `0` and `K ∘ K = -1`, then the extension of its complexification to
`H^s(M; ℂ ⊗ E)` squares to `-1`: extensions compose, and the identity extends to the identity. -/
theorem sectionChartSobolevExtension_complexifyLinearMap_comp_self
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he ψ (fun i ↦ (t i).complexification) ρ hρ b (complexifyLinearMap K) s s ∘L
      sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he ψ (fun i ↦ (t i).complexification) ρ hρ b (complexifyLinearMap K) s s = -1 := by
  have hid : (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F,
      fun x ↦ ℂ ⊗[ℝ] E x⟯ →ₗ[ℂ] _) ∈ sectionClassicalPseudodifferentialOperators 0 :=
    id_mem_sectionClassicalPseudodifferentialOperators
  rw [sectionChartSobolevExtension_comp_of_mem hK hK hψ hρψ hψ hρψ (by simp) (by simp),
    ← complexifyLinearMap_comp, hKK, map_neg, complexifyLinearMap_id,
    sectionChartSobolevExtension_neg_of_mem hid hψ hρψ (by simp),
    sectionChartSobolevExtension_id_self]

variable (he ψ t ρ hρ b)

/-- The extension of a real operator to `H^s(M; ℂ ⊗ E)` commutes with conjugation, as an
endomorphism of the underlying real vector space. -/
theorem sectionChartSobolevConj_sectionChartSobolevExtension_complexifyLinearMap
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (x : sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) :
    sectionChartSobolevConj he ψ t ρ hρ b hb s
        (sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
          he ψ (fun i ↦ (t i).complexification) ρ hρ b (complexifyLinearMap K) s s x) =
      sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he ψ (fun i ↦ (t i).complexification) ρ hρ b (complexifyLinearMap K) s s
          (sectionChartSobolevConj he ψ t ρ hρ b hb s x) :=
  (DFunLike.congr_fun (sectionChartSobolevExtension_comp_sectionChartSobolevConj he ψ t ρ hρ b
    he ψ t ρ hρ b hb hb (complexifyLinearMap_conjEquiv K)
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      hK hψ hρψ (by simp))) x).symm

/-- **The almost complex structure of a bundle map on `H^s(M; ℂ ⊗ E)`.** A real operator
`K : Γ(E) → Γ(E)` whose complexification has order `0`, with `K ∘ K = -1` on smooth sections,
extends to an almost complex structure of the complexified Sobolev space `H^s(M; ℂ ⊗ E)`, viewed as
a real vector space. It commutes with conjugation
(`TauCeti.sectionChartSobolevConj_sectionChartSobolevExtension_complexifyLinearMap`). -/
def sectionChartSobolevComplexStructure
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    AlmostComplexStructure (sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s)
    where
  toLinearMap := ((sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
    he ψ (fun i ↦ (t i).complexification) ρ hρ b (complexifyLinearMap K) s s).restrictScalars ℝ :
      _ →ₗ[ℝ] _)
  square_neg := LinearMap.ext fun x ↦ by
    simpa using DFunLike.congr_fun
      (sectionChartSobolevExtension_complexifyLinearMap_comp_self hK hKK hψ hρψ s) x

/-- The almost complex structure of `K` on `H^s(M; ℂ ⊗ E)` acts as the extension of `K`. -/
@[simp]
theorem sectionChartSobolevComplexStructure_apply
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (x : sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) :
    sectionChartSobolevComplexStructure he ψ t ρ hρ b hK hKK hψ hρψ s x =
      sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he ψ (fun i ↦ (t i).complexification) ρ hρ b (complexifyLinearMap K) s s x :=
  (rfl)

/-- **The almost complex structure of a bundle map on the real Sobolev space.** The almost complex
structure of `K` on `H^s(M; ℂ ⊗ E)` restricts to the real Sobolev space `H^s(M; E)`, the fixed
points of conjugation, acting there as the extension of `K`
(`TauCeti.coe_sectionChartRealSobolevComplexStructure_apply`). -/
def sectionChartRealSobolevComplexStructure
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    AlmostComplexStructure (sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :=
  (sectionChartSobolevComplexStructure he ψ t ρ hρ b hK hKK hψ hρψ s).restrictEigenspace
    (sectionChartSobolevConj_sectionChartSobolevExtension_complexifyLinearMap he ψ t ρ hρ b hb hK
      hψ hρψ s) 1

/-- The almost complex structure of `K` on the real Sobolev space acts as the extension of `K`. -/
@[simp]
theorem coe_sectionChartRealSobolevComplexStructure_apply
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    (sectionChartRealSobolevComplexStructure he ψ t ρ hρ b hb hK hKK hψ hρψ s x :
        sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) =
      sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he ψ (fun i ↦ (t i).complexification) ρ hρ b (complexifyLinearMap K) s s x :=
  AlmostComplexStructure.coe_restrictEigenspace_apply _ _ _ x

/-- **The almost complex structure of a bundle map acts on smooth sections as the bundle map**: the
inclusion `Γ(E) → H^s(M; E)` intertwines `K` and the almost complex structure of `K`. -/
@[simp]
theorem sectionChartRealSobolevComplexStructure_toSectionChartRealSobolevSpace
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    sectionChartRealSobolevComplexStructure he ψ t ρ hρ b hb hK hKK hψ hρψ s
        (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u) =
      toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s (K u) := by
  apply Subtype.ext
  rw [coe_sectionChartRealSobolevComplexStructure_apply, coe_toSectionChartRealSobolevSpace_apply,
    coe_toSectionChartRealSobolevSpace_apply,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hK hψ hρψ (by simp),
    complexifyLinearMap_oneTmulLinearMap]

/-- **The almost complex structure of a bundle map commutes with the inclusions** of real Sobolev
spaces `H^u(M; E) ⊆ H^s(M; E)`, `s ≤ u`, since extensions do. -/
theorem sectionChartRealSobolevComplexStructure_sectionChartRealSobolevInclusion
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s u : ℝ} (hsu : s ≤ u)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb u) :
    sectionChartRealSobolevComplexStructure he ψ t ρ hρ b hb hK hKK hψ hρψ s
        (sectionChartRealSobolevInclusion he ψ t ρ hρ b hb hsu x) =
      sectionChartRealSobolevInclusion he ψ t ρ hρ b hb hsu
        (sectionChartRealSobolevComplexStructure he ψ t ρ hρ b hb hK hKK hψ hρψ u x) := by
  apply Subtype.ext
  rw [coe_sectionChartRealSobolevComplexStructure_apply, coe_sectionChartRealSobolevInclusion_apply,
    coe_sectionChartRealSobolevInclusion_apply, coe_sectionChartRealSobolevComplexStructure_apply]
  exact DFunLike.congr_fun (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem
    hK hψ hρψ hsu hsu (by simp) (by simp)) x.val

end ComplexStructure

/-! ### Realizations of real operators -/

section Realization

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E' : M → Type*} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [TopologicalSpace (TotalSpace G E')] [∀ x, TopologicalSpace (E' x)] [FiberBundle G E']
  [VectorBundle ℝ G E'] [ContMDiffVectorBundle ∞ G E' 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E' x)] [∀ x, IsComplexificationTopology (E' x)]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization G (π G E')) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).complexification.baseSet)
  (b' : Module.Basis κ' ℂ (Complexification G))
  (hb' : ∀ k, Complexification.conj G (b' k) = b' k)
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
  {K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯}
  {K' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
  {m s q : ℝ}

/-- **The real realization agrees with `D` on smooth sections**, for every target order
`q ≤ s - m`. It is not a simp lemma, since `hq` occurs on the left only in a proof, so simp could
not instantiate it; the case `q = s - m` is
`TauCeti.sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace`. -/
theorem sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace_of_le
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) (hq : q ≤ s - m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ hq))
      (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u) =
      toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' q (D u) := by
  apply Subtype.ext
  rw [coe_sectionChartRealSobolevExtension_apply, coe_toSectionChartRealSobolevSpace_apply,
    coe_toSectionChartRealSobolevSpace_apply,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ hq,
    complexifyLinearMap_oneTmulLinearMap]

/-- **The real realization agrees with `D` on smooth sections.** -/
@[simp]
theorem sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m))))
      (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u) =
      toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m) (D u) :=
  sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace_of_le he ψ t ρ hρ b hb he' φ t' χ
    hχ b' hb' hD hψ hρψ s le_rfl u

/-- Extensions of operators `D ∘ K = K' ∘ D` compose to the same operator. -/
private theorem sectionChartSobolevExtension_comp_eq_comp
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hK' : complexifyLinearMap K' ∈ sectionClassicalPseudodifferentialOperators 0)
    (hDK : D ∘ₗ K = K' ∘ₗ D)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' (complexifyLinearMap D) s q ∘L
      sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he ψ (fun i ↦ (t i).complexification) ρ hρ b (complexifyLinearMap K) s s =
      sectionChartSobolevExtension he' φ (fun j ↦ (t' j).complexification) χ hχ b'
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' (complexifyLinearMap K') q q ∘L
      sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' (complexifyLinearMap D) s q := by
  -- Both composites are the extension of the complexification of `D ∘ K = K' ∘ D`.
  rw [sectionChartSobolevExtension_comp_of_mem hK hD hψ hρψ hψ hρψ
      (by simp) (by simpa),
    sectionChartSobolevExtension_comp_of_mem hD hK' hψ hρψ hφ hχφ
      hq (by simp),
    ← complexifyLinearMap_comp, ← complexifyLinearMap_comp, hDK]

/-- **Extensions of operators intertwining bundle maps are complex linear.** Let
`D : Γ(E) → Γ(E')` be a real operator whose complexification has order `m`, and `K`, `K'` real
operators of `E` and `E'` whose complexifications have order `0` (such as bundle maps), squaring to
`-1`, with `D ∘ K = K' ∘ D` on smooth sections. Then the extension
`H^s(M; ℂ ⊗ E) → H^q(M; ℂ ⊗ E')` of the complexification of `D`, `q ≤ s - m`, intertwines the
almost complex structures of `K` and `K'`. -/
theorem isComplexLinearMap_sectionChartSobolevExtension
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hK' : complexifyLinearMap K' ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK' : K' ∘ₗ K' = -LinearMap.id) (hDK : D ∘ₗ K = K' ∘ₗ D)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hq : q ≤ s - m) :
    IsComplexLinearMap (sectionChartSobolevComplexStructure he ψ t ρ hρ b hK hKK hψ hρψ s)
      (sectionChartSobolevComplexStructure he' φ t' χ hχ b' hK' hKK' hφ hχφ q)
      ((sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' (complexifyLinearMap D) s q).restrictScalars
          ℝ : _ →ₗ[ℝ] _) :=
  (isComplexLinearMap_iff_apply _ _ _).2 fun x ↦ DFunLike.congr_fun
    (sectionChartSobolevExtension_comp_eq_comp he ψ t ρ hρ b he' φ t' χ hχ b' hD hK hK' hDK hψ hρψ
      hφ hχφ hq) x

/-- **Real realizations of operators intertwining bundle maps are complex linear.** Let
`D : Γ(E) → Γ(E')` be a real operator whose complexification has order `m`, and `K`, `K'` real
operators of `E` and `E'` whose complexifications have order `0` (such as bundle maps), squaring to
`-1`, with `D ∘ K = K' ∘ D` on smooth sections. Then the real
realization `H^s(M; E) → H^q(M; E')` of `D`, `q ≤ s - m`, intertwines the almost complex
structures of `K` and `K'` on the real Sobolev spaces. -/
theorem isComplexLinearMap_sectionChartRealSobolevExtension
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hK' : complexifyLinearMap K' ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK' : K' ∘ₗ K' = -LinearMap.id) (hDK : D ∘ₗ K = K' ∘ₗ D)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hq : q ≤ s - m) :
    IsComplexLinearMap (sectionChartRealSobolevComplexStructure he ψ t ρ hρ b hb hK hKK hψ hρψ s)
      (sectionChartRealSobolevComplexStructure he' φ t' χ hχ b' hb' hK' hKK' hφ hχφ q)
      (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ hq) :
          _ →ₗ[ℝ] _) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun x ↦ Subtype.ext ?_
  rw [ContinuousLinearMap.coe_coe,
    coe_sectionChartRealSobolevExtension_apply,
    coe_sectionChartRealSobolevComplexStructure_apply,
    coe_sectionChartRealSobolevComplexStructure_apply, coe_sectionChartRealSobolevExtension_apply]
  exact DFunLike.congr_fun (sectionChartSobolevExtension_comp_eq_comp he ψ t ρ hρ b he' φ t' χ hχ
    b' hD hK hK' hDK hψ hρψ hφ hχφ hq) x.val

/-- **Real-linear extensions with the same principal part differ by a compact operator.** Let `A`
and `B` be real operators `Γ(E) → Γ(E')` whose complexifications have order `m` and differ by an
operator of order `m' < m`. The extensions of their complexifications to
`H^s(M; ℂ ⊗ E) → H^q(M; ℂ ⊗ E')`, `q ≤ s - m`, read as real-linear maps, differ by a compact
operator (`TauCeti.isCompactOperator_sectionChartSobolevExtension_sub_of_mem`). -/
theorem isCompactOperator_restrictScalars_sectionChartSobolevExtension_sub_of_mem
    {A B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
    (hA : complexifyLinearMap A ∈ sectionClassicalPseudodifferentialOperators m)
    (hB : complexifyLinearMap B ∈ sectionClassicalPseudodifferentialOperators m)
    {m' : ℝ} (hBA : complexifyLinearMap B - complexifyLinearMap A ∈
      sectionClassicalPseudodifferentialOperators m') (hm : m' < m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    IsCompactOperator ⇑((sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' (complexifyLinearMap B) s
          q).restrictScalars ℝ -
      (sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' (complexifyLinearMap A) s
          q).restrictScalars ℝ) := by
  rw [← ContinuousLinearMap.restrictScalars_sub, ContinuousLinearMap.coe_restrictScalars']
  exact isCompactOperator_sectionChartSobolevExtension_sub_of_mem hB hA hBA hm hψ hρψ hq

/-- **Real realizations with the same principal part differ by a compact operator.** Let `A` and
`B` be real operators `Γ(E) → Γ(E')` whose complexifications have order `m` and differ by an
operator of order `m' < m`. Their real realizations `H^s(M; E) → H^q(M; E')`, `q ≤ s - m`, differ
by a compact operator: the difference factors through the compact inclusion
`H^(s - m') ⊆ H^q`. -/
theorem isCompactOperator_sectionChartRealSobolevExtension_sub
    {A B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
    (hA : complexifyLinearMap A ∈ sectionClassicalPseudodifferentialOperators m)
    (hB : complexifyLinearMap B ∈ sectionClassicalPseudodifferentialOperators m)
    {m' : ℝ} (hBA : complexifyLinearMap B - complexifyLinearMap A ∈
      sectionClassicalPseudodifferentialOperators m') (hm : m' < m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    IsCompactOperator ⇑(sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv B)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hB hψ hρψ hq) -
      sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv A)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hA hψ hρψ hq)) := by
  -- The difference of the real realizations is the restriction of the difference of the
  -- extensions, which is compact.
  have hK := isCompactOperator_restrictScalars_sectionChartSobolevExtension_sub_of_mem he ψ t ρ hρ b
    he' φ t' χ hχ b' hA hB hBA hm hψ hρψ hq
  refine (congrArg IsCompactOperator (funext fun x ↦ Subtype.ext ?_)).mp
    (hK.restrictEigenspace_sub
      (sectionChartSobolevExtension_comp_sectionChartSobolevConj he ψ t ρ hρ b he' φ t' χ hχ b' hb
        hb' (complexifyLinearMap_conjEquiv A)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hA hψ hρψ hq))
      (sectionChartSobolevExtension_comp_sectionChartSobolevConj he ψ t ρ hρ b he' φ t' χ hχ b' hb
        hb' (complexifyLinearMap_conjEquiv B)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hB hψ hρψ hq)) 1)
  simp [coe_sectionChartRealSobolevExtension_apply]


/-- **Real realizations commute with the inclusions.** For `s ≤ u` and `q ≤ q'` with `q ≤ s - m`
and `q' ≤ u - m`, the inclusions `H^u(M; E) ⊆ H^s(M; E)` and `H^q'(M; E') ⊆ H^q(M; E')` of real
Sobolev spaces intertwine the real realizations `H^u(M; E) → H^q'(M; E')` and
`H^s(M; E) → H^q(M; E')` of `D`. -/
theorem sectionChartRealSobolevExtension_sectionChartRealSobolevInclusion
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s u q' : ℝ} (hsu : s ≤ u)
    (hq : q ≤ q') (hqs : q ≤ s - m) (hqs' : q' ≤ u - m)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb u) :
    sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ hqs)
        (sectionChartRealSobolevInclusion he ψ t ρ hρ b hb hsu x) =
      sectionChartRealSobolevInclusion he' φ t' χ hχ b' hb' hq
        (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
          (complexifyLinearMap_conjEquiv D)
          (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ hqs') x) := by
  apply Subtype.ext
  rw [coe_sectionChartRealSobolevExtension_apply, coe_sectionChartRealSobolevInclusion_apply,
    coe_sectionChartRealSobolevInclusion_apply, coe_sectionChartRealSobolevExtension_apply]
  exact DFunLike.congr_fun (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem
    hD hψ hρψ hsu hq hqs hqs') x.val

/-- **Real realizations of sums.** Let `A` and `B` be real operators `Γ(E) → Γ(E')` whose
complexifications have orders `m` and `m'`. For `q ≤ s - m` and `q ≤ s - m'`, the real realization
`H^s(M; E) → H^q(M; E')` of `A + B` is the sum of the real realizations of `A` and `B`
(`TauCeti.sectionChartSobolevExtension_add_of_mem`). -/
theorem sectionChartRealSobolevExtension_add
    {A B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
    {m' : ℝ} (hA : complexifyLinearMap A ∈ sectionClassicalPseudodifferentialOperators m)
    (hB : complexifyLinearMap B ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hq' : q ≤ s - m') :
    sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv (A + B))
        (by
          rw [map_add]
          exact sectionChartSobolevExtension_toSectionChartSobolevSpace_add_of_mem hA hB hψ hρψ hq
            hq') =
      sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
          (complexifyLinearMap_conjEquiv A)
          (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hA hψ hρψ hq) +
        sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
          (complexifyLinearMap_conjEquiv B)
          (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hB hψ hρψ hq') := by
  ext1 x
  apply Subtype.ext
  simp [coe_sectionChartRealSobolevExtension_apply,
    sectionChartSobolevExtension_add_of_mem hA hB hψ hρψ hq hq']

/-- **Real realizations of differences.** Let `A` and `B` be real operators `Γ(E) → Γ(E')` whose
complexifications have orders `m` and `m'`. For `q ≤ s - m` and `q ≤ s - m'`, the real realization
`H^s(M; E) → H^q(M; E')` of `A - B` is the difference of the real realizations of `A` and `B`
(`TauCeti.sectionChartSobolevExtension_sub_of_mem`). -/
theorem sectionChartRealSobolevExtension_sub
    {A B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
    {m' : ℝ} (hA : complexifyLinearMap A ∈ sectionClassicalPseudodifferentialOperators m)
    (hB : complexifyLinearMap B ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hq' : q ≤ s - m') :
    sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv (A - B))
        (by
          rw [map_sub]
          exact sectionChartSobolevExtension_toSectionChartSobolevSpace_sub_of_mem hA hB hψ hρψ hq
            hq') =
      sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
          (complexifyLinearMap_conjEquiv A)
          (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hA hψ hρψ hq) -
        sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
          (complexifyLinearMap_conjEquiv B)
          (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hB hψ hρψ hq') := by
  ext1 x
  apply Subtype.ext
  simp [coe_sectionChartRealSobolevExtension_apply,
    sectionChartSobolevExtension_sub_of_mem hA hB hψ hρψ hq hq']

/-- **Real realizations of real multiples.** For `q ≤ s - m`, the real realization
`H^s(M; E) → H^q(M; E')` of `c • A`, `c : ℝ`, is `c` times the real realization of `A`
(`TauCeti.sectionChartSobolevExtension_smul_of_mem`). -/
theorem sectionChartRealSobolevExtension_smul
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯} (c : ℝ)
    (hA : complexifyLinearMap A ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv (c • A))
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
          (by rw [map_smul]; exact Submodule.smul_of_tower_mem _ c hA) hψ hρψ hq) =
      c • sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv A)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hA hψ hρψ hq) := by
  ext1 x
  apply Subtype.ext
  have h : complexifyLinearMap (c • A) = (c : ℂ) • complexifyLinearMap A := by
    rw [map_smul]; exact (Complex.coe_smul c _).symm
  rw [coe_sectionChartRealSobolevExtension_apply, h,
    sectionChartSobolevExtension_smul_of_mem _ hA hψ hρψ hq]
  simp [coe_sectionChartRealSobolevExtension_apply]

end Realization

end TauCeti
