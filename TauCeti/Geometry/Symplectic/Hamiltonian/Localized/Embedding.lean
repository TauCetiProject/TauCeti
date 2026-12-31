/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.CompactSupport

/-!
# Hamiltonians on a manifold embedded in a vector space

Transversality for the Floer equation varies the Hamiltonian perturbation along a separable Banach
space of smooth functions. On a manifold `M` such a space comes from an embedding `e : M → V` in a
finite-dimensional vector space: a function `h` on `P × V`, for a space `P` of parameters, gives the
family of Hamiltonians `h(z, e x)` on `M`, and the smooth `h` supported in a compact set
`C ⊆ P × V` have the separable Banach carrier `TauCeti.SupportedInCarrier (P × V) ℝ ⊤ C`.

* The Hamiltonian vector field of `h(z, e ·)` at `x` is a combination of the finitely many vector
  fields of the coordinates of `e`, with coefficients the partial derivatives of `h(z, ·)` at `e x`
  (`TauCeti.SmoothTwoForm.hamiltonianVectorField_comp_eq_sum`). So it is controlled by the first
  derivatives of `h`.
* The families `h(z, e x)` depend smoothly on `h` in the carrier and on `(z, x)` together
  (`TauCeti.contMDiff_supportedInCarrierMap_comp`).
* Every smooth family `K` of Hamiltonians on `M` with compact support, such that `(z, e x)` is in
  the interior of `C` for `(z, x)` in the support, is of the form `h(z, e x)` with `h` supported in
  `C` (`TauCeti.exists_contDiffMapSupportedIn_comp_eq`).
* If `M` is compact and boundaryless and `O ⊆ P` is open and nonempty, there are such an embedding
  and a compact `C ⊆ O × V` whose interior contains `{z} × e(M)` for some `z ∈ O`
  (`TauCeti.exists_isSmoothEmbedding_compacts_forall_mem_interior`). So one separable Banach space
  of perturbations over `O` serves all maps to `M` at the same time.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Sections 3.2 and 8.1.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Lemma 5.34 (extension from
  embedded submanifolds).
-/

public section

open Function Set TopologicalSpace
open scoped Distributions Manifold

namespace TauCeti

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : M → V}

/-- **The Hamiltonian vector field of a function pulled back from a vector space.** If `e : M → V`
is differentiable at `x`, `g : V → ℝ` is differentiable at `e x` and `b` is a basis of `V`, then
`X_{g ∘ e}(x) = ∑ i, ∂ᵢ g(e x) X_{eᵢ}(x)`, where `eᵢ` are the coordinates of `e` in the basis. -/
theorem SmoothTwoForm.hamiltonianVectorField_comp_eq_sum [IsManifold I (⊤ : ℕ∞) M]
    (ω : SmoothTwoForm I M) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) {g : V → ℝ}
    {x : M} (hg : DifferentiableAt ℝ g (e x)) (he : MDifferentiableAt I 𝓘(ℝ, V) e x) :
    ω.hamiltonianVectorField (fun y ↦ g (e y)) x =
      ∑ i, fderiv ℝ g (e x) (b i) • ω.hamiltonianVectorField (fun y ↦ b.repr (e y) i) x := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  -- Only the derivative of `g` at `e x` matters, and that is a linear function of the coordinates.
  have h₁ : ω.hamiltonianVectorField (g ∘ e) x =
      ω.hamiltonianVectorField (fderiv ℝ g (e x) ∘ e) x :=
    ω.hamiltonianVectorField_comp_eq_of_mvfderiv_eq he hg.mdifferentiableAt
      (fderiv ℝ g (e x)).mdifferentiableAt
      (by rw [mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv])
  have h₂ : fderiv ℝ g (e x) ∘ e =
      fun y ↦ (fun i ↦ fderiv ℝ g (e x) (b i)) ⬝ᵥ fun i ↦ b.repr (e y) i := by
    funext y
    conv_lhs => rw [comp_apply, ← b.sum_repr (e y), map_sum]
    simp [dotProduct, mul_comm]
  refine h₁.trans (h₂ ▸ ω.hamiltonianVectorField_dotProduct (fun i ↦ ?_) _)
  exact ((LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt).comp x he

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞} {C : Compacts (P × V)}

/-- **The Hamiltonians of the carrier are jointly smooth on the manifold.** For a `C^n` map
`e : M → V`, the value at `(z, e x)` of an element `h` of the separable Banach carrier of the `C^n`
functions supported in the compact set `C ⊆ P × V` is a `C^n` function of `h`, `z ∈ P` and `x ∈ M`
together. -/
theorem contMDiff_supportedInCarrierMap_comp (he : ContMDiff I 𝓘(ℝ, V) n e) :
    ContMDiff (𝓘(ℝ, SupportedInCarrier (P × V) ℝ n C × P).prod I) 𝓘(ℝ) n
      (uncurry fun (q : SupportedInCarrier (P × V) ℝ n C × P) (x : M) ↦
        supportedInCarrierMap (P × V) ℝ n C q.1 (q.2, e x)) :=
  (contDiff_supportedInCarrierMap_apply (P × V) ℝ n C).contMDiff.comp
    ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk_space
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk_space (he.comp contMDiff_snd)))

/-- **Hamiltonians on an embedded manifold extend to the ambient space.** Let `e : M → V` be a
smooth embedding of a boundaryless manifold in a normed space, and `C ⊆ P × V` a compact set. A
smooth compactly supported family `K : P → M → ℝ` such that `(z, e x)` is in the interior of `C` for
all `(z, x)` in the support of `K` is `K z x = h(z, e x)` for a smooth function `h` on `P × V`
supported in `C`. -/
theorem exists_contDiffMapSupportedIn_comp_eq [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless]
    (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) (⊤ : ℕ∞) e) {K : P → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry K))
    (hKc : HasCompactSupport (uncurry K))
    (hKC : ∀ q ∈ tsupport (uncurry K), (q.1, e q.2) ∈ interior (C : Set (P × V))) :
    ∃ h : 𝓓_{C}(P × V, ℝ), ∀ z x, h (z, e x) = K z x := by
  obtain hK0 | ⟨q, hq⟩ := (tsupport (uncurry K)).eq_empty_or_nonempty
  · exact ⟨0, fun z x ↦ (congrFun (tsupport_eq_empty_iff.1 hK0) (z, x)).symm⟩
  -- The compact set `C` has interior points, so `P` and `V` are finite-dimensional.
  have := C.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup
    (mem_interior_iff_mem_nhds.1 (hKC q hq))
  have : FiniteDimensional ℝ (P × V) := .of_locallyCompactSpace ℝ
  have : FiniteDimensional ℝ P := .of_surjective (LinearMap.fst ℝ P V) LinearMap.fst_surjective
  have : FiniteDimensional ℝ V := .of_surjective (LinearMap.snd ℝ P V) LinearMap.snd_surjective
  -- Extend `K` from the embedded submanifold `P × M` of `P × V`, and cut the extension off.
  obtain ⟨f, hf, -, hfK⟩ := (Manifold.IsSmoothEmbedding.id (I := 𝓘(ℝ, P)) (M := P)).prodMap he
    |>.exists_contMDiff_extension_hasCompactSupport hK hKc
  have hc : IsCompact (Prod.map id e '' tsupport (uncurry K)) :=
    hKc.isCompact.image (continuous_id.prodMap he.isEmbedding.continuous)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, P × V)
    (n := ⊤) hc.isClosed (image_subset_iff.2 hKC)
  refine ⟨.of_support_subset (f := fun q ↦ χ q * f q) (χ.contMDiff.contDiff.mul ?_) fun q hq ↦ ?_,
    fun z x ↦ ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hf
    exact hf.contDiff
  · by_contra h
    exact hq (by simp [hχ0 q h])
  · have hfz : f (z, e x) = K z x := congrFun hfK (z, x)
    by_cases h : (z, x) ∈ tsupport (uncurry K)
    · have h1 : χ (z, e x) = 1 := (eventually_nhdsSet_iff_forall.1 hχ1 _
        (mem_image_of_mem _ h)).self_of_nhds
      exact (congrArg₂ _ h1 hfz).trans (one_mul _)
    · have h0 : K z x = 0 := image_eq_zero_of_notMem_tsupport (f := uncurry K) h
      exact (congrArg _ (hfz.trans h0)).trans ((mul_zero _).trans h0.symm)

/-- **One carrier of Hamiltonians for a compact manifold.** For a compact boundaryless manifold `M`
and a nonempty open set `O` of parameters in a finite-dimensional space `P`, there are a smooth
embedding `e` of `M` in a Euclidean space and a compact set `C ⊆ O × ℝⁿ` whose interior contains
`(z, e x)` for some `z ∈ O` and all `x ∈ M`. -/
theorem exists_isSmoothEmbedding_compacts_forall_mem_interior (I : ModelWithCorners ℝ E G)
    (M : Type*) [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
    [I.Boundaryless] [CompactSpace M] [T2Space M] [FiniteDimensional ℝ P] {O : Set P}
    (hO : IsOpen O) (hOne : O.Nonempty) :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)) (C : Compacts (P × EuclideanSpace ℝ (Fin n))),
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (⊤ : ℕ∞) e ∧
      (C : Set (P × EuclideanSpace ℝ (Fin n))) ⊆ O ×ˢ univ ∧
      ∃ z ∈ O, ∀ x, (z, e x) ∈ interior (C : Set (P × EuclideanSpace ℝ (Fin n))) := by
  have : ProperSpace P := FiniteDimensional.proper_real P
  obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℕ, Nonempty (SmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (⊤ : ℕ∞) M (EuclideanSpace ℝ (Fin n))) := by
    cases isEmpty_or_nonempty M
    · exact ⟨0, ⟨.ofIsSmoothEmbedding (fun _ ↦ 0) ⟨Manifold.IsImmersionOfComplement.isImmersion
        (F := PUnit.{1}) fun x ↦ isEmptyElim x, .of_subsingleton _⟩⟩⟩
    · have := FiniteDimensional.of_locallyCompact_manifold (M := M) I
      exact SmoothEmbedding.exists_nonempty_euclidean_of_compact
  obtain ⟨z, hz⟩ := hOne
  obtain ⟨A, hA, hzA, hAO⟩ := exists_compact_subset hO hz
  obtain ⟨B, hB, heB⟩ := exists_compact_superset
    (isCompact_range e.isSmoothEmbedding.isEmbedding.continuous)
  refine ⟨n, e, ⟨A ×ˢ B, hA.prod hB⟩, e.isSmoothEmbedding,
    prod_mono hAO (subset_univ B), z, hz, fun x ↦ ?_⟩
  rw [Compacts.coe_mk, interior_prod_eq]
  exact ⟨hzA, heB (mem_range_self x)⟩

end TauCeti
