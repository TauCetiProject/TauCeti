/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.Prod.L2
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Truncation
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Spectral truncation of the Laplacian of a closed product

Let `M` and `N` be closed manifolds with smooth Riemannian metrics, and give `M × N` the product
metric. Let `uᵢ` and `vⱼ` be smooth eigenfunctions, `Δ uᵢ = -μᵢ uᵢ` and `Δ vⱼ = -νⱼ vⱼ`, whose
classes form Hilbert bases `b` of `L²(M)` and `b'` of `L²(N)`. The classes of the products
`uᵢ ⊠ vⱼ : (x, y) ↦ uᵢ x * vⱼ y` form the Hilbert basis

`B = (b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N)`

of `L²(M × N)`, the image of the product basis of `L²(M) ⊗̂ L²(N)`, and `uᵢ ⊠ vⱼ` is an
eigenfunction of `-Δ` on `M × N` with eigenvalue `μᵢ + νⱼ`
(`TauCeti.Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul`).
Since the rough Laplacian of the flat connection on the trivial line bundle is `-Δ`, the shifted
connection Laplacians `L = 1 + ∇*∇` of `M`, `N` and `M × N` have the eigenvalues `1 + μᵢ`, `1 + νⱼ`
and `(1 + μᵢ) + (1 + νⱼ) - 1 = μᵢ + νⱼ + 1` in these bases. The spectral truncation of the product
Laplacian at `R²` is the projection

`Π_R = B.projection {(i, j) | μᵢ + νⱼ + 1 ≤ R²}`

onto the products of eigenfunctions with eigenvalue of `L_{M × N}` at most `R²`. This file shows:

* only finitely many pairs `(i, j)` are kept by `Π_R`
  (`TauCeti.Manifold.SobolevH1.finite_setOf_add_add_one_le`), so `Π_R` is the projection onto the
  `Finset` of those pairs, to which the amplification formulas
  `TauCeti.Manifold.prodL2Equiv_rTensorCompletion_symm_projection_coe_finset` and
  `TauCeti.Manifold.prodL2Equiv_lTensorCompletion_symm_projection_coe_finset` of
  `TauCeti.Geometry.Manifold.Riemannian.Prod.L2` apply;
* `Π_R` has finite rank
  (`TauCeti.Manifold.SobolevH1.hasFiniteRange_projection_setOf_add_add_one_le`);
* every bounded operator `T` on `L²(M × N)` is approximated by `T ∘ Π_R` in the operator norm from
  `H¹(M × N)` to the target, `‖T ∘ J - T ∘ Π_R ∘ J‖ ≤ ‖T‖ / R`, where `J : H¹(M × N) → L²(M × N)`
  is the value map
  (`TauCeti.Manifold.SobolevH1.norm_comp_toLp_sub_comp_projection_prod_comp_toLp_le`).

Combined with the amplification formulas of `TauCeti.Geometry.Manifold.Riemannian.Prod.L2`: for
the amplification `S ⊗ 1` of a bounded operator `S` on `L²(M)`, read on `L²(M × N)` through the
unitary `L²(M) ⊗̂ L²(N) ≃ L²(M × N)`, the truncation `(S ⊗ 1) ∘ Π_R` is the finite sum of rank-one
operators `f ↦ ⟪uᵢ ⊠ vⱼ, f⟫ (S uᵢ) ⊠ vⱼ` over the pairs kept by `Π_R`
(`TauCeti.Manifold.prodL2Equiv_rTensorCompletion_symm_projection_coe_finset`), and likewise for
`1 ⊗ S'` (`TauCeti.Manifold.prodL2Equiv_lTensorCompletion_symm_projection_coe_finset`).
When every `S bᵢ` is the class of a smooth function `wᵢ`, as for a smoothing operator `S`, this
finite sum is the integral operator of the smooth kernel

`K((x, y), (x', y')) = ∑ wᵢ(x) vⱼ(y) uᵢ(x') vⱼ(y')`

on `(M × N) × (M × N)`, for any finite set of pairs in place of those kept by `Π_R`
(`TauCeti.Manifold.SobolevH1.exists_rTensorCompletion_comp_projection_eq_integralOperatorL2`), and
likewise for `1 ⊗ S'`
(`TauCeti.Manifold.SobolevH1.exists_lTensorCompletion_comp_projection_eq_integralOperatorL2`).
This is the case `M × N` of the single-manifold statement
`TauCeti.Manifold.SobolevH1.exists_comp_projection_eq_integralOperatorL2`.

Together these approximate the bounded amplified terms `S ⊗ 1` and `1 ⊗ S'` of an operator on
`M × N`, in the norm of `H¹(M × N) → L²(M × N)`, by integral operators with smooth kernels built
from finitely many products of eigenfunctions, with error at most `‖S‖ / R` (respectively
`‖S'‖ / R`): apply the truncation estimate to the amplification read on `L²(M × N)`, whose norm
is at most `‖S‖` by `ContinuousLinearMap.norm_rTensorCompletion_le` (or
`ContinuousLinearMap.norm_lTensorCompletion_le`) and the unitarity of `prodL2Equiv`. These are
`exists_norm_rTensorCompletion_comp_toLp_sub_integralOperatorL2_comp_toLp_le` and
`exists_norm_lTensorCompletion_comp_toLp_sub_integralOperatorL2_comp_toLp_le` in the namespace
`TauCeti.Manifold.SobolevH1`. Such amplified terms arise as the smoothing remainders of the factors
of an external product of two elliptic operators.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9 (the product of two elliptic operators).
* M. Berger, P. Gauduchon, E. Mazet, *Le spectre d'une variété riemannienne*, Lecture Notes in
  Mathematics 194, Springer (1971), Chapter III (the spectrum of a Riemannian product).
-/

public section

open Bundle MeasureTheory UniformSpace TensorProduct
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold.SobolevH1

attribute [local instance] instIsContinuousRiemannianBundleOfContMDiffInfty

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [CompactSpace N] [IsManifold J ∞ N]
  [T2Space N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {ι κ : Type*} {b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M))}
  {b' : HilbertBasis κ ℝ (Lp ℝ 2 (riemannianVolume J N))}
  {u : ι → C^∞⟮I, M; ℝ⟯} {v : κ → C^∞⟮J, N; ℝ⟯} {μ : ι → ℝ} {ν : κ → ℝ}

/-- **Finiteness of the product spectral truncation indices.** Let `uᵢ` and `vⱼ` be smooth
eigenfunctions, `Δ uᵢ = -μᵢ uᵢ` and `Δ vⱼ = -νⱼ vⱼ`, whose classes form Hilbert bases `b` of `L²(M)`
and `b'` of `L²(N)`. Then only finitely many pairs `(i, j)` satisfy `μᵢ + νⱼ + 1 ≤ C`. -/
theorem finite_setOf_add_add_one_le (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    (C : ℝ) : {p : ι × κ | μ p.1 + ν p.2 + 1 ≤ C}.Finite :=
  finite_setOf_add_one_le (μ := fun p ↦ μ p.1 + ν p.2)
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv)
    (fun p ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      (Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul (hμ p.1) (hν p.2))) C

/-- **The spectral truncation of the product Laplacian has finite rank.** Let `uᵢ` and `vⱼ` be
smooth eigenfunctions, `Δ uᵢ = -μᵢ uᵢ` and `Δ vⱼ = -νⱼ vⱼ`, whose classes form Hilbert bases `b` of
`L²(M)` and `b'` of `L²(N)`. In the product basis `B` of `L²(M × N)`, the projection onto the
products `uᵢ ⊠ vⱼ` with `μᵢ + νⱼ + 1 ≤ C` has finite rank. -/
theorem hasFiniteRange_projection_setOf_add_add_one_le (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    (C : ℝ) :
    ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) |>.projection
        {p | μ p.1 + ν p.2 + 1 ≤ C} :
      Lp ℝ 2 (riemannianVolume (I.prod J) (M × N)) →ₗ[ℝ]
        Lp ℝ 2 (riemannianVolume (I.prod J) (M × N))).HasFiniteRange :=
  HilbertBasis.hasFiniteRange_projection _ _ (finite_setOf_add_add_one_le hu hμ hv hν C)

/-- **The spectral truncation estimate on a closed product.** Let `uᵢ` and `vⱼ` be smooth
eigenfunctions, `Δ uᵢ = -μᵢ uᵢ` and `Δ vⱼ = -νⱼ vⱼ`, whose classes form Hilbert bases `b` of `L²(M)`
and `b'` of `L²(N)`, and let `Π_R = B.projection {(i, j) | μᵢ + νⱼ + 1 ≤ R²}` be the spectral
truncation at `R²` of the shifted Laplacian of `M × N` in the product basis `B` of `L²(M × N)`.
For every bounded operator `T` on `L²(M × N)` and `R > 0`,

`‖T ∘ J - T ∘ Π_R ∘ J‖ ≤ ‖T‖ / R`

in the operator norm from `H¹(M × N)`, where `J : H¹(M × N) → L²(M × N)` is the value map. -/
theorem norm_comp_toLp_sub_comp_projection_prod_comp_toLp_le
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Lp ℝ 2 (riemannianVolume (I.prod J) (M × N)) →L[ℝ] X) {R : ℝ} (hR : 0 < R) :
    ‖T ∘L toLp - T ∘L ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) |>.projection
        {p | μ p.1 + ν p.2 + 1 ≤ R ^ 2}) ∘L
        (toLp : SobolevH1 (I.prod J) (M × N) →L[ℝ] _)‖ ≤ ‖T‖ / R :=
  -- The ascription `(· :)` elaborates the term before comparing it with the goal; elaborating it
  -- against the goal unfolds the product basis and exhausts the heartbeat limit.
  (norm_comp_toLp_sub_comp_projection_comp_toLp_le (μ := fun p ↦ μ p.1 + ν p.2)
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv)
    (fun p ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      (Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul (hμ p.1) (hν p.2))) T hR :)

/-! ### Smooth kernels of the truncated amplifications -/

omit [I.Boundaryless] [J.Boundaryless] [CompactSpace M] [T2Space M] [CompactSpace N]
  [T2Space N] in
/-- An operator on `L²(M) ⊗̂ L²(N)`, read on `L²(M × N)` through `prodL2Equiv`, has at most its
norm. -/
private theorem norm_conj_prodL2Equiv_le
    (X : Completion (Lp ℝ 2 (riemannianVolume I M) ⊗[ℝ] Lp ℝ 2 (riemannianVolume J N)) →L[ℝ]
      Completion (Lp ℝ 2 (riemannianVolume I M) ⊗[ℝ] Lp ℝ 2 (riemannianVolume J N))) :
    ‖((prodL2Equiv I M J N).toContinuousLinearEquiv :
          _ →L[ℝ] Lp ℝ 2 (riemannianVolume (I.prod J) (M × N))) ∘L X ∘L
        ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv :
          Lp ℝ 2 (riemannianVolume (I.prod J) (M × N)) →L[ℝ] _)‖ ≤ ‖X‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun f ↦ by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using
      X.le_opNorm ((prodL2Equiv I M J N).symm f)

omit [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N] in
/-- The amplification `S ⊗ 1`, read on `L²(M × N)`, sends the product basis vector `B (i, j)`, the
class of `uᵢ ⊠ vⱼ`, to the class of `f ⊠ vⱼ` when `S bᵢ` is the class of the smooth function `f`. -/
private theorem rTensorCompletion_mapₗᵢ_tensorProduct (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (S : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (riemannianVolume I M)) {p : ι × κ}
    {f : C^∞⟮I, M; ℝ⟯} (hf : S (b p.1) = toLp (ofSmooth f)) :
    (((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
        S.rTensorCompletion (Lp ℝ 2 (riemannianVolume J N)) ∘L
        ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _))
        ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) p) =
      toLp (ofSmooth (f.comp ContMDiffMap.fst * (v p.2).comp ContMDiffMap.snd)) := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, HilbertBasis.mapₗᵢ_apply,
    HilbertBasis.tensorProduct_apply', LinearIsometryEquiv.symm_apply_apply]
  rw [ContinuousLinearMap.rTensorCompletion_tmul, prodL2Equiv_coe_tmul, hf, ← hv,
    toLp_ofSmooth_prod_mul]

omit [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N] in
/-- The amplification `1 ⊗ S'`, read on `L²(M × N)`, sends the product basis vector `B (i, j)`, the
class of `uᵢ ⊠ vⱼ`, to the class of `uᵢ ⊠ g` when `S' b'ⱼ` is the class of the smooth function
`g`. -/
private theorem lTensorCompletion_mapₗᵢ_tensorProduct (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (S' : Lp ℝ 2 (riemannianVolume J N) →L[ℝ] Lp ℝ 2 (riemannianVolume J N)) {p : ι × κ}
    {g : C^∞⟮J, N; ℝ⟯} (hg : S' (b' p.2) = toLp (ofSmooth g)) :
    (((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
        S'.lTensorCompletion (Lp ℝ 2 (riemannianVolume I M)) ∘L
        ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _))
        ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) p) =
      toLp (ofSmooth ((u p.1).comp ContMDiffMap.fst * g.comp ContMDiffMap.snd)) := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, HilbertBasis.mapₗᵢ_apply,
    HilbertBasis.tensorProduct_apply', LinearIsometryEquiv.symm_apply_apply]
  rw [ContinuousLinearMap.lTensorCompletion_tmul, prodL2Equiv_coe_tmul, hg, ← hu,
    toLp_ofSmooth_prod_mul]

omit [I.Boundaryless] [J.Boundaryless] in
/-- **The truncated amplification `(S ⊗ 1) ∘ Π` has a smooth kernel.** Let the classes of smooth
functions `uᵢ` and `vⱼ` form Hilbert bases `b` of `L²(M)` and `b'` of `L²(N)`, let `B` be the
product basis of `L²(M × N)` and `s` a finite set of pairs. For a bounded operator `S` on `L²(M)`
sending each `bᵢ`, `(i, j) ∈ s`, to the class of a smooth function `wᵢ`, as a smoothing operator
does, the amplification `S ⊗ 1`, read on `L²(M × N)` and composed with the projection onto the
`B (i, j)`, `(i, j) ∈ s`, is the integral operator of the smooth kernel

`K((x, y), (x', y')) = ∑_{(i, j) ∈ s} wᵢ(x) vⱼ(y) uᵢ(x') vⱼ(y')`

on `(M × N) × (M × N)`. -/
theorem exists_rTensorCompletion_comp_projection_eq_integralOperatorL2
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (S : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (riemannianVolume I M))
    (s : Finset (ι × κ)) {w : ι → C^∞⟮I, M; ℝ⟯}
    (hw : ∀ p ∈ s, S (b p.1) = toLp (ofSmooth (w p.1))) :
    ∃ K : C^∞⟮(I.prod J).prod (I.prod J), (M × N) × (M × N); ℝ⟯,
      (∀ z z', K (z, z') = ∑ p ∈ s, w p.1 z.1 * v p.2 z.2 * (u p.1 z'.1 * v p.2 z'.2)) ∧
      ((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
          S.rTensorCompletion (Lp ℝ 2 (riemannianVolume J N)) ∘L
          ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
          ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N)).projection s =
        integralOperatorL2 (riemannianVolume (I.prod J) (M × N))
          (riemannianVolume (I.prod J) (M × N))
          (ContinuousMap.toLp 2 ((riemannianVolume (I.prod J) (M × N)).prod
            (riemannianVolume (I.prod J) (M × N))) ℝ (ContinuousMap.ofClass K)) := by
  obtain ⟨K, hK, hT⟩ := exists_comp_projection_eq_integralOperatorL2
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv) _ s
    fun p hp ↦ rTensorCompletion_mapₗᵢ_tensorProduct hv S (hw p hp)
  exact ⟨K, fun z z' ↦ by simp [hK, ContMDiffMap.fst_apply, ContMDiffMap.snd_apply],
    by simpa only [ContinuousLinearMap.comp_assoc] using hT⟩

omit [I.Boundaryless] [J.Boundaryless] in
/-- **The truncated amplification `(1 ⊗ S') ∘ Π` has a smooth kernel.** Let the classes of smooth
functions `uᵢ` and `vⱼ` form Hilbert bases `b` of `L²(M)` and `b'` of `L²(N)`, let `B` be the
product basis of `L²(M × N)` and `s` a finite set of pairs. For a bounded operator `S'` on `L²(N)`
sending each `b'ⱼ`, `(i, j) ∈ s`, to the class of a smooth function `w'ⱼ`, the amplification
`1 ⊗ S'`, read on `L²(M × N)` and composed with the projection onto the `B (i, j)`, `(i, j) ∈ s`,
is the integral operator of the smooth kernel

`K((x, y), (x', y')) = ∑_{(i, j) ∈ s} uᵢ(x) w'ⱼ(y) uᵢ(x') vⱼ(y')`

on `(M × N) × (M × N)`. -/
theorem exists_lTensorCompletion_comp_projection_eq_integralOperatorL2
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (S' : Lp ℝ 2 (riemannianVolume J N) →L[ℝ] Lp ℝ 2 (riemannianVolume J N))
    (s : Finset (ι × κ)) {w' : κ → C^∞⟮J, N; ℝ⟯}
    (hw' : ∀ p ∈ s, S' (b' p.2) = toLp (ofSmooth (w' p.2))) :
    ∃ K : C^∞⟮(I.prod J).prod (I.prod J), (M × N) × (M × N); ℝ⟯,
      (∀ z z', K (z, z') = ∑ p ∈ s, u p.1 z.1 * w' p.2 z.2 * (u p.1 z'.1 * v p.2 z'.2)) ∧
      ((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
          S'.lTensorCompletion (Lp ℝ 2 (riemannianVolume I M)) ∘L
          ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
          ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N)).projection s =
        integralOperatorL2 (riemannianVolume (I.prod J) (M × N))
          (riemannianVolume (I.prod J) (M × N))
          (ContinuousMap.toLp 2 ((riemannianVolume (I.prod J) (M × N)).prod
            (riemannianVolume (I.prod J) (M × N))) ℝ (ContinuousMap.ofClass K)) := by
  obtain ⟨K, hK, hT⟩ := exists_comp_projection_eq_integralOperatorL2
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv) _ s
    fun p hp ↦ lTensorCompletion_mapₗᵢ_tensorProduct hu S' (hw' p hp)
  exact ⟨K, fun z z' ↦ by simp [hK, ContMDiffMap.fst_apply, ContMDiffMap.snd_apply],
    by simpa only [ContinuousLinearMap.comp_assoc] using hT⟩

/-- **Approximation of `S ⊗ 1` by operators with smooth kernels in `H¹(M × N)`.** Let `uᵢ` and `vⱼ`
be smooth eigenfunctions, `Δ uᵢ = -μᵢ uᵢ` and `Δ vⱼ = -νⱼ vⱼ`, whose classes form Hilbert bases `b`
of `L²(M)` and `b'` of `L²(N)`, and let `S` be a bounded operator on `L²(M)` sending each `bᵢ`
with `μᵢ + 1 ≤ R²` to the class of a smooth function, as a smoothing operator does. For `R > 0`
there is an integral operator `T_K` with a smooth kernel `K` on `(M × N) × (M × N)` approximating
the amplification `S ⊗ 1`, read on `L²(M × N)`, in the operator norm from `H¹(M × N)`:

`‖(S ⊗ 1) ∘ J - T_K ∘ J‖ ≤ ‖S‖ / R`,

where `J : H¹(M × N) → L²(M × N)` is the value map. The operator `T_K` is the truncation of
`S ⊗ 1` by the spectral projection of the shifted Laplacian of `M × N` at `R²`
(`TauCeti.Manifold.SobolevH1.exists_rTensorCompletion_comp_projection_eq_integralOperatorL2`). -/
theorem exists_norm_rTensorCompletion_comp_toLp_sub_integralOperatorL2_comp_toLp_le
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    (S : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (riemannianVolume I M)) {R : ℝ} (hR : 0 < R)
    {w : ι → C^∞⟮I, M; ℝ⟯} (hw : ∀ i, μ i + 1 ≤ R ^ 2 → S (b i) = toLp (ofSmooth (w i))) :
    ∃ K : C^∞⟮(I.prod J).prod (I.prod J), (M × N) × (M × N); ℝ⟯,
      ‖(((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
            S.rTensorCompletion (Lp ℝ 2 (riemannianVolume J N)) ∘L
            ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _)) ∘L toLp -
          integralOperatorL2 (riemannianVolume (I.prod J) (M × N))
            (riemannianVolume (I.prod J) (M × N))
            (ContinuousMap.toLp 2 ((riemannianVolume (I.prod J) (M × N)).prod
              (riemannianVolume (I.prod J) (M × N))) ℝ (ContinuousMap.ofClass K)) ∘L
            (toLp : SobolevH1 (I.prod J) (M × N) →L[ℝ] _)‖ ≤ ‖S‖ / R := by
  have hν₀ (j : κ) : 0 ≤ ν j :=
    nonneg_of_mem_weakEigenspace_of_toLp_ne_zero
      (ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (hν j))
      (by rw [hv]; exact b'.orthonormal.ne_zero j)
  obtain ⟨K, hK⟩ := exists_norm_comp_toLp_sub_integralOperatorL2_comp_toLp_le
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv)
    (fun p ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      (Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul (hμ p.1) (hν p.2))) _ hR
    fun p hp ↦ rTensorCompletion_mapₗᵢ_tensorProduct hv S (hw p.1 (by linarith [hν₀ p.2]))
  exact ⟨K, hK.trans (div_le_div_of_nonneg_right ((norm_conj_prodL2Equiv_le _).trans
    (ContinuousLinearMap.norm_rTensorCompletion_le S)) hR.le)⟩

/-- **Approximation of `1 ⊗ S'` by operators with smooth kernels in `H¹(M × N)`.** Let `uᵢ` and
`vⱼ` be smooth eigenfunctions, `Δ uᵢ = -μᵢ uᵢ` and `Δ vⱼ = -νⱼ vⱼ`, whose classes form Hilbert bases
`b` of `L²(M)` and `b'` of `L²(N)`, and let `S'` be a bounded operator on `L²(N)` sending each
`b'ⱼ` with `νⱼ + 1 ≤ R²` to the class of a smooth function. For `R > 0` there is an integral
operator `T_K` with a smooth kernel `K` on `(M × N) × (M × N)` approximating the amplification
`1 ⊗ S'`, read on `L²(M × N)`, in the operator norm from `H¹(M × N)`:

`‖(1 ⊗ S') ∘ J - T_K ∘ J‖ ≤ ‖S'‖ / R`,

where `J : H¹(M × N) → L²(M × N)` is the value map. -/
theorem exists_norm_lTensorCompletion_comp_toLp_sub_integralOperatorL2_comp_toLp_le
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    (S' : Lp ℝ 2 (riemannianVolume J N) →L[ℝ] Lp ℝ 2 (riemannianVolume J N)) {R : ℝ} (hR : 0 < R)
    {w' : κ → C^∞⟮J, N; ℝ⟯} (hw' : ∀ j, ν j + 1 ≤ R ^ 2 → S' (b' j) = toLp (ofSmooth (w' j))) :
    ∃ K : C^∞⟮(I.prod J).prod (I.prod J), (M × N) × (M × N); ℝ⟯,
      ‖(((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
            S'.lTensorCompletion (Lp ℝ 2 (riemannianVolume I M)) ∘L
            ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _)) ∘L toLp -
          integralOperatorL2 (riemannianVolume (I.prod J) (M × N))
            (riemannianVolume (I.prod J) (M × N))
            (ContinuousMap.toLp 2 ((riemannianVolume (I.prod J) (M × N)).prod
              (riemannianVolume (I.prod J) (M × N))) ℝ (ContinuousMap.ofClass K)) ∘L
            (toLp : SobolevH1 (I.prod J) (M × N) →L[ℝ] _)‖ ≤ ‖S'‖ / R := by
  have hμ₀ (i : ι) : 0 ≤ μ i :=
    nonneg_of_mem_weakEigenspace_of_toLp_ne_zero
      (ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (hμ i))
      (by rw [hu]; exact b.orthonormal.ne_zero i)
  obtain ⟨K, hK⟩ := exists_norm_comp_toLp_sub_integralOperatorL2_comp_toLp_le
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv)
    (fun p ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      (Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul (hμ p.1) (hν p.2))) _ hR
    fun p hp ↦ lTensorCompletion_mapₗᵢ_tensorProduct hu S' (hw' p.2 (by linarith [hμ₀ p.1]))
  exact ⟨K, hK.trans (div_le_div_of_nonneg_right ((norm_conj_prodL2Equiv_le _).trans
    (ContinuousLinearMap.norm_lTensorCompletion_le S')) hR.le)⟩

end TauCeti.Manifold.SobolevH1
