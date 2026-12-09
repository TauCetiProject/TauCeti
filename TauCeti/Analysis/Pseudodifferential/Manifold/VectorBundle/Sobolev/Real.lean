/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Involution.Complex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.Conjugation

/-!
# Real Sobolev realizations of real operators and their canonical orientations

Let `E → M` and `E' → M` be smooth real vector bundles over a manifold modelled on `ℝⁿ`. A real
operator `D : Γ(E) → Γ(E')` whose complexification is a classical pseudodifferential operator of
order `m` acts between the real Sobolev spaces `H^s(M; E) → H^q(M; E')`, `q ≤ s - m`, the fixed
points of conjugation in the Sobolev spaces of the complexified bundles
(`TauCeti.sectionChartRealSobolevExtension`). This file equips those spaces with the almost complex
structures of bundle maps, identifies the realizations which intertwine them, and builds the
canonical orientations of real elliptic operators.

* **Almost complex structures.** A real operator `K : Γ(E) → Γ(E)` of order `0`, a bundle map,
  with `K ∘ K = -1` on smooth sections, extends to `H^s(M; ℂ ⊗ E)` with square `-1`
  (`TauCeti.sectionChartSobolevExtension_complexifyLinearMap_comp_self`), since extensions
  compose. This is an almost complex structure of `H^s(M; ℂ ⊗ E)` as a real space
  (`TauCeti.sectionChartSobolevComplexStructure`). It commutes with conjugation, so it restricts to
  an almost complex structure of the real Sobolev space `H^s(M; E)`
  (`TauCeti.sectionChartRealSobolevComplexStructure`).
* **Complex-linear realizations.** If `D ∘ K = K' ∘ D` on smooth sections, then the extension of
  `D` and its real realization intertwine these almost complex structures
  (`TauCeti.isComplexLinearMap_sectionChartSobolevExtension`,
  `TauCeti.isComplexLinearMap_sectionChartRealSobolevExtension`).
* **Compact differences.** If the complexifications of two real operators `A` and `B` of order `m`
  differ by an operator of order `m' < m`, their real realizations `H^s → H^(s - m)` differ by a
  compact operator (`TauCeti.isCompactOperator_sectionChartRealSobolevExtension_sub`), by
  Rellich's theorem.
* **Canonical orientations.** If moreover `A` is elliptic, on a compact manifold, and intertwines
  bundle maps `K` and `K'` squaring to `-1`, then the realization of `A` is a complex-linear
  Fredholm operator and that of `B` a compact perturbation of it, so the determinant line of the
  realization of `B` carries the canonical orientation, the complex orientation of the realization
  of `A` transported along the segment between them
  (`TauCeti.sectionChartRealSobolevCanonicalOrientation`).

## Main definitions

* `TauCeti.sectionChartSobolevComplexStructure`, `TauCeti.sectionChartRealSobolevComplexStructure`:
  the almost complex structures of `H^s(M; ℂ ⊗ E)` and `H^s(M; E)` given by a bundle map `K` with
  `K ∘ K = -1`.
* `TauCeti.sectionChartRealSobolevCanonicalOrientation`: the canonical orientation of the real
  realization of a compact perturbation of a complex-linear elliptic operator.

## Main results

* `TauCeti.sectionChartSobolevExtension_complexifyLinearMap_comp_self`: the extension of such a
  `K` squares to `-1`.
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

/-- The complexification of a bundle map has order `0`. -/
private theorem complexifyLinearMap_mem_zero {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {E'' : M → Type*} [∀ x, AddCommGroup (E'' x)]
    [∀ x, Module ℝ (E'' x)] [TopologicalSpace (TotalSpace F' E'')]
    [∀ x, TopologicalSpace (E'' x)] [FiberBundle F' E''] [VectorBundle ℝ F' E'']
    [ContMDiffVectorBundle ∞ F' E'' 𝓘(ℝ, CoordinateSpace n)]
    [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E'' x)] [∀ x, IsComplexificationTopology (E'' x)]
    {K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', E''⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', E''⟯}
    (hK : K ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', E''⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', E''⟯ 0) :
    complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0 := by
  simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hK

/-- **The extension of a bundle map squaring to `-1` squares to `-1`.** If `K : Γ(E) → Γ(E)` has
complexification of order `0` and `K ∘ K = -1`, then the extension of its complexification to
`H^s(M; ℂ ⊗ E)` squares to `-1`: extensions compose, and the identity extends to the identity. -/
theorem sectionChartSobolevExtension_complexifyLinearMap_comp_self
    (hK : K ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ 0)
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
  have hK₀ := complexifyLinearMap_mem_zero hK
  rw [sectionChartSobolevExtension_comp_of_mem hK₀ hK₀ hψ hρψ hψ hρψ (by simp) (by simp),
    ← complexifyLinearMap_comp, hKK, map_neg, complexifyLinearMap_id, ← neg_one_smul ℂ,
    sectionChartSobolevExtension_smul_of_mem (-1 : ℂ) hid hψ hρψ (by simp),
    sectionChartSobolevExtension_id_self]
  ext1 x
  simp

variable (he ψ t ρ hρ b)

/-- The extension of a real operator to `H^s(M; ℂ ⊗ E)` commutes with conjugation, as an
endomorphism of the underlying real vector space. -/
theorem sectionChartSobolevConj_sectionChartSobolevExtension_complexifyLinearMap
    (hK : K ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ 0)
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
      (complexifyLinearMap_mem_zero hK) hψ hρψ (by simp))) x).symm

/-- **The almost complex structure of a bundle map on `H^s(M; ℂ ⊗ E)`.** A real operator
`K : Γ(E) → Γ(E)` whose complexification has order `0`, with `K ∘ K = -1` on smooth sections,
extends to an almost complex structure of the complexified Sobolev space `H^s(M; ℂ ⊗ E)`, viewed as
a real vector space. It commutes with conjugation
(`TauCeti.sectionChartSobolevConj_sectionChartSobolevExtension_complexifyLinearMap`). -/
def sectionChartSobolevComplexStructure
    (hK : K ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ 0)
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
    (hK : K ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ 0)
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
    (hK : K ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ 0)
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
    (hK : K ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    (sectionChartRealSobolevComplexStructure he ψ t ρ hρ b hb hK hKK hψ hρψ s x :
        sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) =
      sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he ψ (fun i ↦ (t i).complexification) ρ hρ b (complexifyLinearMap K) s s x :=
  AlmostComplexStructure.coe_restrictEigenspace_apply _ _ _ x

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

/-- Extensions of operators `D ∘ K = K' ∘ D` compose to the same operator. -/
private theorem sectionChartSobolevExtension_comp_eq_comp
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hK : K ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ 0)
    (hK' : K' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ 0)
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
  rw [sectionChartSobolevExtension_comp_of_mem (complexifyLinearMap_mem_zero hK) hD hψ hρψ hψ hρψ
      (by simp) (by simpa),
    sectionChartSobolevExtension_comp_of_mem hD (complexifyLinearMap_mem_zero hK') hψ hρψ hφ hχφ
      hq (by simp),
    ← complexifyLinearMap_comp, ← complexifyLinearMap_comp, hDK]

/-- **Extensions of operators intertwining bundle maps are complex linear.** Let
`D : Γ(E) → Γ(E')` be a real operator whose complexification has order `m`, and `K`, `K'` bundle
maps of `E` and `E'` squaring to `-1`, with `D ∘ K = K' ∘ D` on smooth sections. Then the extension
`H^s(M; ℂ ⊗ E) → H^q(M; ℂ ⊗ E')` of the complexification of `D`, `q ≤ s - m`, intertwines the
almost complex structures of `K` and `K'`. -/
theorem isComplexLinearMap_sectionChartSobolevExtension
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hK : K ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hK' : K' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ 0)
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
`D : Γ(E) → Γ(E')` be a real operator whose complexification has order `m`, and `K`, `K'` bundle
maps of `E` and `E'` squaring to `-1`, with `D ∘ K = K' ∘ D` on smooth sections. Then the real
realization `H^s(M; E) → H^q(M; E')` of `D`, `q ≤ s - m`, intertwines the almost complex
structures of `K` and `K'` on the real Sobolev spaces. -/
theorem isComplexLinearMap_sectionChartRealSobolevExtension
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hK : K ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hK' : K' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ 0)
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

/-- The extensions to `H^s → H^(s - m)` of the complexifications of two real operators of order `m`
which differ by an operator of order `m' < m` differ by a compact operator. -/
private theorem isCompactOperator_restrictScalars_sectionChartSobolevExtension_sub
    {A B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
    (hA : complexifyLinearMap A ∈ sectionClassicalPseudodifferentialOperators m)
    (hB : complexifyLinearMap B ∈ sectionClassicalPseudodifferentialOperators m)
    {m' : ℝ} (hBA : complexifyLinearMap B - complexifyLinearMap A ∈
      sectionClassicalPseudodifferentialOperators m') (hm : m' < m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) :
    IsCompactOperator ⇑((sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' (complexifyLinearMap B) s
          (s - m)).restrictScalars ℝ -
      (sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' (complexifyLinearMap A) s
          (s - m)).restrictScalars ℝ) := by
  have hK : IsCompactOperator (sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification)
      ρ hρ b he' φ (fun j ↦ (t' j).complexification) χ hχ b'
        (complexifyLinearMap B - complexifyLinearMap A) s (s - m)) :=
    isCompactOperator_sectionChartSobolevExtension_of_mem hBA hψ hρψ (by linarith)
  rwa [sectionChartSobolevExtension_sub_of_mem hB hA hψ hρψ le_rfl le_rfl,
    ← ContinuousLinearMap.coe_restrictScalars' (R := ℝ),
    ContinuousLinearMap.restrictScalars_sub] at hK

/-- **Real realizations with the same principal part differ by a compact operator.** Let `A` and
`B` be real operators `Γ(E) → Γ(E')` whose complexifications have order `m` and differ by an
operator of order `m' < m`. Their real realizations `H^s(M; E) → H^(s - m)(M; E')` differ by a
compact operator: the difference factors through the compact inclusion
`H^(s - m') ⊆ H^(s - m)`. -/
theorem isCompactOperator_sectionChartRealSobolevExtension_sub
    {A B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
    (hA : complexifyLinearMap A ∈ sectionClassicalPseudodifferentialOperators m)
    (hB : complexifyLinearMap B ∈ sectionClassicalPseudodifferentialOperators m)
    {m' : ℝ} (hBA : complexifyLinearMap B - complexifyLinearMap A ∈
      sectionClassicalPseudodifferentialOperators m') (hm : m' < m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) :
    IsCompactOperator ⇑(sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv B)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hB hψ hρψ
          (le_refl (s - m))) -
      sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv A)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hA hψ hρψ
          (le_refl (s - m)))) := by
  -- The difference of the real realizations is the restriction of the difference of the
  -- extensions, which commutes with conjugation.
  have hK := isCompactOperator_restrictScalars_sectionChartSobolevExtension_sub he ψ t ρ hρ b he' φ
    t' χ hχ b' hA hB hBA hm hψ hρψ (s := s)
  have hσ := hK.restrictEigenspace (σE := sectionChartSobolevConj he ψ t ρ hρ b hb s)
    (σF := sectionChartSobolevConj he' φ t' χ hχ b' hb' (s - m)) (by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      sectionChartSobolevExtension_comp_sectionChartSobolevConj he ψ t ρ hρ b he' φ t' χ hχ b' hb
        hb' (complexifyLinearMap_conjEquiv B)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hB hψ hρψ le_rfl),
      sectionChartSobolevExtension_comp_sectionChartSobolevConj he ψ t ρ hρ b he' φ t' χ hχ b' hb
        hb' (complexifyLinearMap_conjEquiv A)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hA hψ hρψ le_rfl)]) 1
  refine (congrArg IsCompactOperator (funext fun x ↦ Subtype.ext ?_)).mp hσ
  simp [coe_sectionChartRealSobolevExtension_apply]

/-! ### The canonical orientation -/

/-- **The canonical orientation of a real elliptic operator** on a compact manifold. Let `A` and
`B` be real operators `Γ(E) → Γ(E')` whose complexifications are classical pseudodifferential
operators of order `m`, with `A` elliptic and `B - A` of order `m' < m`, and let `K`, `K'` be bundle
maps of `E` and `E'` squaring to `-1` with `A ∘ K = K' ∘ A`. The real realization
`H^s(M; E) → H^(s - m)(M; E')` of `A` is a Fredholm operator intertwining the almost complex
structures of `K` and `K'`, and that of `B` differs from it by a compact operator. This is the
canonical orientation of the determinant line of the real realization of `B`
(`TauCeti.sectionChartRealSobolevExtension`): the complex orientation of the realization of `A`
transported along the segment of Fredholm operators between them
(`TauCeti.IsComplexLinearMap.restrictEigenspaceOneCanonicalDetLineOrientation`, for the conjugations
of the complexified Sobolev spaces, whose fixed points are the real Sobolev spaces). -/
def sectionChartRealSobolevCanonicalOrientation [CompactSpace M]
    {A B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
    (hA : complexifyLinearMap A ∈ sectionClassicalPseudodifferentialOperators m)
    (hAe : IsSectionClassicalElliptic m (complexifyLinearMap A))
    (hB : complexifyLinearMap B ∈ sectionClassicalPseudodifferentialOperators m)
    {m' : ℝ} (hBA : complexifyLinearMap B - complexifyLinearMap A ∈
      sectionClassicalPseudodifferentialOperators m') (hm : m' < m)
    (hK : K ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    (hK' : K' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ 0)
    (hKK' : K' ∘ₗ K' = -LinearMap.id) (hAK : A ∘ₗ K = K' ∘ₗ A)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :=
  IsComplexLinearMap.restrictEigenspaceOneCanonicalDetLineOrientation
    (sectionChartSobolevConj_involutive he ψ t ρ hρ b hb s)
    (sectionChartSobolevConj_involutive he' φ t' χ hχ b' hb' (s - m))
    (sectionChartSobolevConj_sectionChartSobolevExtension_complexifyLinearMap he ψ t ρ hρ b hb hK
      hψ hρψ s)
    (sectionChartSobolevConj_sectionChartSobolevExtension_complexifyLinearMap he' φ t' χ hχ b' hb'
      hK' hφ hχφ (s - m))
    (isComplexLinearMap_sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hA hK hKK hK'
      hKK' hAK hψ hρψ hφ hχφ le_rfl)
    (ContinuousLinearMap.isFredholm_restrictScalars_real_iff.2
      (hAe.isFredholm_sectionChartSobolevExtension hA hψ hρψ hφ hχφ s))
    (isCompactOperator_restrictScalars_sectionChartSobolevExtension_sub he ψ t ρ hρ b he' φ t' χ hχ
      b' hA hB hBA hm hψ hρψ)
    (sectionChartSobolevExtension_comp_sectionChartSobolevConj he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
      (complexifyLinearMap_conjEquiv A)
      (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hA hψ hρψ le_rfl))
    (sectionChartSobolevExtension_comp_sectionChartSobolevConj he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
      (complexifyLinearMap_conjEquiv B)
      (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hB hψ hρψ le_rfl))

end Realization

end TauCeti
