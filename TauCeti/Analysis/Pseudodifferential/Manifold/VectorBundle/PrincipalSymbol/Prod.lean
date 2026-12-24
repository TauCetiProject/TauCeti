/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.Prod
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
import TauCeti.Analysis.Normed.Module.TensorProduct.FiniteDimension
import TauCeti.Geometry.Manifold.BumpFunction

/-!
# Bundle-valued homogeneous symbols lifted from a factor to a product, cut off near an axis

Let `M₁` and `M₂` be manifolds modelled on `ℝⁿ¹` and `ℝⁿ²`, charted on `ℝⁿ¹⁺ⁿ²` by products of
charts (`TauCeti.prodEuclideanChartedSpace`), and let `E`, `F` be complex vector bundles over `M₁`
and `G`, `H` complex vector bundles over `M₂`, all with finite-dimensional model fibres. A
covector `ζ` of `M₁ × M₂` at `(x, y)` has the components `ξ` on `T_xM₁` and `η` on `T_yM₂`
(`TauCeti.prodCotangentFst`, `TauCeti.prodCotangentSnd`).

A smooth homogeneous `Hom(E, F)`-valued symbol `s(x, ξ)` of degree `m` on `M₁`
(`TauCeti.sectionHomogeneousCotangentSymbols`), such as the principal symbol of an operator
`P : Γ(E) → Γ(F)`, acts on the external tensor products `E ⊠ G → F ⊠ G` over `M₁ × M₂` as
`s(x, ξ) ⊗ 1`. As for scalar functions (`TauCeti.conicCutoffFstCotangentSymbol`), this lift need
not be smooth along the nonzero covectors with `ξ = 0`, and the remedy is a conic cutoff. For
smooth positively homogeneous `q₁` on `T*M₁` and `q₂` on `T*M₂` of a common degree `k > 0`,
positive at nonzero covectors, such as the squared norms of covectors for Riemannian metrics, and
a conic cutoff `χ` (`TauCeti.ConicCutoff`), the **cut-off lift**

`((x, y), ζ) ↦ χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η))) s(x, ξ) ⊗ 1_{G_y}`

(`TauCeti.sectionConicCutoffFstCotangentSymbol`) is a smooth homogeneous `Hom(E ⊠ G, F ⊠ G)`-valued
symbol of degree `m` on `M₁ × M₂`
(`TauCeti.sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`). It is
`s(x, ξ) ⊗ 1` on the cone `q₂(y, η) ≤ q₁(x, ξ)` minus the zero covector
(`TauCeti.sectionConicCutoffFstCotangentSymbol_of_le`). Likewise a smooth homogeneous
`Hom(G, H)`-valued symbol `s(y, η)` on `M₂` lifts to
`χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η))) 1_{E_x} ⊗ s(y, η)` on `E ⊠ G → E ⊠ H`
(`TauCeti.sectionConicCutoffSndCotangentSymbol`,
`TauCeti.sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`,
`TauCeti.sectionConicCutoffSndCotangentSymbol_of_le`). The bundle on which a lift acts trivially
must be smooth, since its coordinate changes enter the readings of the lift.

The cut-off lifts are **invariant** under products `h = (h₁, h₂)` of diffeomorphisms of `M₁` and
`M₂` (`Diffeomorph.prodCongrProdEuclidean`) when their data are: if `q₁`, `q₂` are invariant under
`h₁`, `h₂`, and `s` is invariant for fibre maps `A x : F (h₁⁻¹ x) → F x`, `B x : E x → E (h₁⁻¹ x)`,
`A x ∘ s(h₁⁻¹ x, ξ ∘ dh₁) ∘ B x = s(x, ξ)`, while the fibre maps `C y : G (h₂⁻¹ y) → G y` and
`D y : G y → G (h₂⁻¹ y)` of the other factor satisfy `C y ∘ D y = 1`, then
`(A ⊗ C) ∘ lift(h⁻¹ p, ζ ∘ dh) ∘ (B ⊗ D) = lift(p, ζ)`
(`TauCeti.map_sectionConicCutoffFstCotangentSymbol_map_prodCongrProdEuclidean`, and
`TauCeti.map_sectionConicCutoffSndCotangentSymbol_map_prodCongrProdEuclidean` for the second
factor). For actions of groups `G₁` on `M₁` and `G₂` on `M₂` by diffeomorphisms, combined by
`Diffeomorph.prodCongrProdEuclideanHom`, this is invariance under `G₁ × G₂` in the form that Haar
averaging asks of a principal symbol before quantizing it to an equivariant operator
(`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq`). It holds because pulling a
covector back along `h` pulls back its two components along `h₁` and `h₂`
(`TauCeti.prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean`).

The uncut lifts `s(x, ξ) ⊗ 1` and `1 ⊗ s(y, η)` (`TauCeti.sectionLiftFstCotangentSymbol`,
`TauCeti.sectionLiftSndCotangentSymbol`) are homogeneous of the degree of `s`, vanish at the zero
covector, and for `s` of positive degree are continuous on the whole cotangent bundle of `M₁ × M₂`:
their readings in trivializations, through cutoffs supported in the base sets, are continuous in
every chart (`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol`,
`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftSndCotangentSymbol`). The cut-off lifts are
the uncut lifts multiplied by their cutoffs (`TauCeti.sectionConicCutoffFstCotangentSymbol_eq_smul`,
`TauCeti.sectionConicCutoffSndCotangentSymbol_eq_smul`). The uncut lifts of invariant symbols are
invariant under products of diffeomorphisms as the cut-off ones are
(`TauCeti.map_sectionLiftFstCotangentSymbol_map_prodCongrProdEuclidean`,
`TauCeti.map_sectionLiftSndCotangentSymbol_map_prodCongrProdEuclidean`), with no condition on
`q₁`, `q₂`.

These are the four entries `σ_P ⊗ 1`, `-(1 ⊗ σ_Q*)`, `1 ⊗ σ_Q` and `σ_P* ⊗ 1` of the cut-off
product symbol `A_χ` of two elliptic operators `P : Γ(E₀) → Γ(E₁)` on `M₁` and
`Q : Γ(F₀) → Γ(F₁)` on `M₂`, from `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` to `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`, read on the
cotangent bundle of `M₁ × M₂`; on Euclidean spaces that symbol is
`TauCeti.HomogeneousSymbol.externalProduct`. The uncut lifts are the entries of the continuous
product symbol `A`, and the straight line from `A` to `A_χ` interpolates each cutoff from `1` to
its value; continuity of the uncut lifts is what makes it a continuous homotopy of principal
symbols, the kind along which the index is invariant
(`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`). On Euclidean spaces this
homotopy is `TauCeti.HomogeneousSymbol.externalProductHomotopy`.

## The proof

Every trivialization of `E ⊠ G` in its atlas is induced by trivializations `t` of `E` and `t₂` of
`G` (`TauCeti.ExternalTensor.exists_eq_externalTensor`), and it reads `u ⊗ w` as `t u ⊗ t₂ w`. So
in trivializations `t ⊠ t₂` of `E ⊠ G` and `t' ⊠ t₂'` of `F ⊠ G`, the lift of `s` sends the frame
vector `t⁻¹ bᵢ ⊗ t₂⁻¹ cⱼ` to `χ(…) t'(s(x, ξ) (t⁻¹ bᵢ)) ⊗ t₂'(t₂⁻¹ cⱼ)`. Expanding the first factor
in a basis `(b'ₖ)`, every reading of the lift is a finite sum of products of

* the cut-off lifts `χ(…) b'ₖ*(t'(s(x, ξ) (t⁻¹ bᵢ)))` of readings of `s`, smooth homogeneous
  functions on the cotangent bundle of `M₁ × M₂` by
  `TauCeti.conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols`, and
* the coordinate changes `y ↦ t₂'(t₂⁻¹ cⱼ)` of `G`, smooth on the overlap of the base sets.

Near each point the readings of `s` are taken through a cutoff on `M₁` equal to `1` there, as
the definition of `TauCeti.sectionHomogeneousCotangentSymbols` asks, and smoothness at that
point is all that `TauCeti.mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt` needs.
For the uncut lift the same expansion has the uncut lifts of the readings of `s` in place of the
cut-off ones; these are continuous by
`TauCeti.continuousOn_chartCotangentSymbol_liftFstCotangentSymbol`, which gives continuity.

## Main definitions

* `TauCeti.sectionLiftFstCotangentSymbol G s`, `TauCeti.sectionLiftSndCotangentSymbol E s`: the
  lifts `s ⊗ 1` and `1 ⊗ s` of a bundle-valued function on the cotangent bundle of a factor to the
  external tensor products.
* `TauCeti.sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s`,
  `TauCeti.sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s`: the cut-off lifts of a
  bundle-valued function on the cotangent bundle of a factor to the external tensor products.

## Main results

* `TauCeti.sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`,
  `TauCeti.sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`: the
  cut-off lifts of smooth homogeneous symbols are smooth homogeneous symbols on `M₁ × M₂`.
* `TauCeti.sectionConicCutoffFstCotangentSymbol_of_le`,
  `TauCeti.sectionConicCutoffSndCotangentSymbol_of_le`: on the cone where its cutoff is `1`, a
  cut-off lift is the uncut lift `s ⊗ 1`, respectively `1 ⊗ s`.
* `TauCeti.map_sectionConicCutoffFstCotangentSymbol_map_prodCongrProdEuclidean`,
  `TauCeti.map_sectionConicCutoffSndCotangentSymbol_map_prodCongrProdEuclidean`: the cut-off lifts
  of invariant data are invariant under products of diffeomorphisms.
* `TauCeti.sectionLiftFstCotangentSymbol_smul`, `TauCeti.sectionLiftSndCotangentSymbol_smul`: the
  uncut lifts of homogeneous symbols are homogeneous.
* `TauCeti.map_sectionLiftFstCotangentSymbol_map_prodCongrProdEuclidean`,
  `TauCeti.map_sectionLiftSndCotangentSymbol_map_prodCongrProdEuclidean`: the uncut lifts of
  invariant symbols are invariant under products of diffeomorphisms.
* `TauCeti.continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol`,
  `TauCeti.continuousOn_chartCotangentSymbol_sectionLiftSndCotangentSymbol`: the uncut lifts of
  smooth homogeneous symbols of positive degree are continuous on the cotangent bundle of
  `M₁ × M₂`.
* `TauCeti.sectionConicCutoffFstCotangentSymbol_conicCutoffLineMap`,
  `TauCeti.sectionConicCutoffSndCotangentSymbol_conicCutoffLineMap`: the cut-off lifts are affine
  in the cutoff, along convex combinations of conic cutoffs (`TauCeti.ConicCutoff.lineMap`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbols) and §9, pp. 526–530 (the external product of
  elliptic operators).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (principal
  symbols as functions on the cotangent bundle).
-/

public section

noncomputable section

open Bundle Module Set Filter
open scoped ContDiff Manifold Topology TensorProduct

namespace TauCeti

/-- A coordinate change of a smooth complex vector bundle `X` over `N`, read at a fixed vector `u`
of the model fibre and paired with a functional `L`, along a map `f` into `N` that is smooth at
`z`: `z ↦ L(t'(t⁻¹ u))` at `f z` is smooth at `z` when `f z` lies over the base sets of `t` and
`t'`. -/
private theorem contDiffAt_continuousLinearMapAt_symm_comp {d n' : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (CoordinateSpace n') N]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {X : N → Type*} [TopologicalSpace (TotalSpace U X)] [∀ y, AddCommGroup (X y)]
    [∀ y, Module ℂ (X y)] [∀ y, Module ℝ (X y)] [∀ y, TopologicalSpace (X y)] [FiberBundle U X]
    [VectorBundle ℂ U X] [VectorBundle ℝ U X] [ContMDiffVectorBundle ∞ U X 𝓘(ℝ, CoordinateSpace n')]
    (t t' : Trivialization U (π U X)) [MemTrivializationAtlas t] [MemTrivializationAtlas t']
    (L : U →L[ℂ] ℂ) (u : U) {f : CoordinateSpace d → N} {z : CoordinateSpace d}
    (hf : ContMDiffAt 𝓘(ℝ, CoordinateSpace d) 𝓘(ℝ, CoordinateSpace n') ∞ f z)
    (hz : f z ∈ t.baseSet ∩ t'.baseSet) :
    ContDiffAt ℝ ∞ (fun z ↦ L (t'.continuousLinearMapAt ℂ (f z) (t.symm (f z) u))) z := by
  have h : ContMDiffOn 𝓘(ℝ, CoordinateSpace n') 𝓘(ℝ, ℂ) ∞
      (fun y ↦ L (t'.continuousLinearMapAt ℂ y (t.symm y u))) (t.baseSet ∩ t'.baseSet) :=
    ((L.restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn
      (t.contMDiffOn_continuousLinearMapAt_symmL t' u)).congr fun y hy ↦ by
        rw [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          t.symmL_apply (R := ℂ) hy.1]
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun y ↦
    L (t'.continuousLinearMapAt ℂ y (t.symm y u))) z
    (h.contMDiffAt ((t.open_baseSet.inter t'.open_baseSet).mem_nhds hz)) hf)

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M₁ → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M₁ → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {G : M₂ → Type*} [TopologicalSpace (TotalSpace V₂ G)] [∀ y, AddCommGroup (G y)]
  [∀ y, Module ℂ (G y)] [∀ y, TopologicalSpace (G y)] [FiberBundle V₂ G] [VectorBundle ℂ V₂ G]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {H : M₂ → Type*} [TopologicalSpace (TotalSpace W₂ H)] [∀ y, AddCommGroup (H y)]
  [∀ y, Module ℂ (H y)] [∀ y, TopologicalSpace (H y)] [FiberBundle W₂ H] [VectorBundle ℂ W₂ H]

attribute [local instance] prodEuclideanChartedSpace

variable (χ : ConicCutoff) (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)

/-! ### The lifts -/

variable (G) in
/-- The **lift** of a `Hom(E, F)`-valued function `s` on the cotangent bundle of the first factor
`M₁` to the external tensor products `E ⊠ G → F ⊠ G` over `M₁ × M₂`: at a covector `ζ` with
component `ξ` on `M₁`, it is `s(x, ξ) ⊗ 1`. For a smooth homogeneous `s` of positive degree it is
continuous
(`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol`), but it need not be
smooth along the nonzero covectors with `ξ = 0`. -/
def sectionLiftFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ F G p :=
  (s p.1 (prodCotangentFst p ζ)).rTensor (G p.2)

variable (E) in
/-- The **lift** of a `Hom(G, H)`-valued function `s` on the cotangent bundle of the second factor
`M₂` to the external tensor products `E ⊠ G → E ⊠ H` over `M₁ × M₂`: at a covector `ζ` with
component `η` on `M₂`, it is `1 ⊗ s(y, η)`. For a smooth homogeneous `s` of positive degree it is
continuous
(`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftSndCotangentSymbol`), but it need not be
smooth along the nonzero covectors with `η = 0`. -/
def sectionLiftSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E H p :=
  (s p.2 (prodCotangentSnd p ζ)).lTensor (E p.1)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The lift from the first factor is `s(x, ξ) ⊗ 1`. -/
theorem sectionLiftFstCotangentSymbol_def
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionLiftFstCotangentSymbol G s p ζ = (s p.1 (prodCotangentFst p ζ)).rTensor (G p.2) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The lift from the second factor is `1 ⊗ s(y, η)`. -/
theorem sectionLiftSndCotangentSymbol_def
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionLiftSndCotangentSymbol E s p ζ = (s p.2 (prodCotangentSnd p ζ)).lTensor (E p.1) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The lift from the first factor sends `u ⊗ w` to `s(x, ξ) u ⊗ w`. -/
@[simp]
theorem sectionLiftFstCotangentSymbol_tmul
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) (u : E p.1)
    (w : G p.2) :
    sectionLiftFstCotangentSymbol G s p ζ (u ⊗ₜ[ℂ] w : ExternalTensor ℂ E G p) =
      (s p.1 (prodCotangentFst p ζ) u ⊗ₜ[ℂ] w : ExternalTensor ℂ F G p) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The lift from the second factor sends `u ⊗ w` to `u ⊗ s(y, η) w`. -/
@[simp]
theorem sectionLiftSndCotangentSymbol_tmul
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) (u : E p.1)
    (w : G p.2) :
    sectionLiftSndCotangentSymbol E s p ζ (u ⊗ₜ[ℂ] w : ExternalTensor ℂ E G p) =
      (u ⊗ₜ[ℂ] s p.2 (prodCotangentSnd p ζ) w : ExternalTensor ℂ E H p) :=
  (rfl)

omit [FiniteDimensional ℂ V] [∀ y, TopologicalSpace (G y)] in
/-- The lift from the first factor of a homogeneous symbol of degree `m` is homogeneous of degree
`m`. -/
theorem sectionLiftFstCotangentSymbol_smul [T2Space M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] {m : ℝ}
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionLiftFstCotangentSymbol G s p (c • ζ) =
      ((c ^ m : ℝ) : ℂ) • sectionLiftFstCotangentSymbol G s p ζ := by
  rw [sectionLiftFstCotangentSymbol_def, sectionLiftFstCotangentSymbol_def, prodCotangentFst_smul,
    apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs _ _ hc]
  exact LinearMap.rTensor_smul _ _ _

omit [FiniteDimensional ℂ V₂] [∀ x, TopologicalSpace (E x)] in
/-- The lift from the second factor of a homogeneous symbol of degree `m` is homogeneous of degree
`m`. -/
theorem sectionLiftSndCotangentSymbol_smul [T2Space M₂]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] {m : ℝ}
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionLiftSndCotangentSymbol E s p (c • ζ) =
      ((c ^ m : ℝ) : ℂ) • sectionLiftSndCotangentSymbol E s p ζ := by
  rw [sectionLiftSndCotangentSymbol_def, sectionLiftSndCotangentSymbol_def, prodCotangentSnd_smul,
    apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs _ _ hc]
  exact LinearMap.lTensor_smul _ _ _

omit [FiniteDimensional ℂ V] [∀ y, TopologicalSpace (G y)] in
/-- At the zero covector the lift from the first factor of a homogeneous symbol is `0`. -/
theorem sectionLiftFstCotangentSymbol_zero [T2Space M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] {m : ℝ}
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m) (p : M₁ × M₂) :
    sectionLiftFstCotangentSymbol G s p
      (0 : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) = 0 := by
  rw [sectionLiftFstCotangentSymbol_def, prodCotangentFst_zero (n₁ := n₁) (n₂ := n₂),
    apply_zero_of_mem_sectionHomogeneousCotangentSymbols hs]
  exact LinearMap.rTensor_zero _

omit [FiniteDimensional ℂ V₂] [∀ x, TopologicalSpace (E x)] in
/-- At the zero covector the lift from the second factor of a homogeneous symbol is `0`. -/
theorem sectionLiftSndCotangentSymbol_zero [T2Space M₂]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] {m : ℝ}
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m) (p : M₁ × M₂) :
    sectionLiftSndCotangentSymbol E s p
      (0 : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) = 0 := by
  rw [sectionLiftSndCotangentSymbol_def, prodCotangentSnd_zero (n₁ := n₁) (n₂ := n₂),
    apply_zero_of_mem_sectionHomogeneousCotangentSymbols hs]
  exact LinearMap.lTensor_zero _

/-! ### The cut-off lifts -/

variable (G) in
/-- The **cut-off lift** of a `Hom(E, F)`-valued function `s` on the cotangent bundle of the first
factor `M₁` to the external tensor products `E ⊠ G → F ⊠ G` over `M₁ × M₂`: at a covector `ζ` with
components `ξ` on `M₁` and `η` on `M₂`, it is `χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η))) s(x, ξ) ⊗ 1`.
The cutoff is that of `TauCeti.conicCutoffFstCotangentSymbol`: for homogeneous `q₁`, `q₂` of a
common positive degree, positive at nonzero covectors, it vanishes near the nonzero covectors with
`ξ = 0`, and it is `0` at the zero covector. -/
def sectionConicCutoffFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ F G p :=
  (χ (q₁ p.1 (prodCotangentFst p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
    (s p.1 (prodCotangentFst p ζ)).rTensor (G p.2)

variable (E) in
/-- The **cut-off lift** of a `Hom(G, H)`-valued function `s` on the cotangent bundle of the second
factor `M₂` to the external tensor products `E ⊠ G → E ⊠ H` over `M₁ × M₂`: at a covector `ζ` with
components `ξ` on `M₁` and `η` on `M₂`, it is `χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η))) 1 ⊗ s(y, η)`.
The cutoff is that of `TauCeti.conicCutoffSndCotangentSymbol`. -/
def sectionConicCutoffSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E H p :=
  (χ (q₂ p.2 (prodCotangentSnd p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
    (s p.2 (prodCotangentSnd p ζ)).lTensor (E p.1)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The cut-off lift from the first factor is `χ(q₁ / (q₁ + q₂)) s(x, ξ) ⊗ 1`. -/
theorem sectionConicCutoffFstCotangentSymbol_def
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ =
      (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        (s p.1 (prodCotangentFst p ζ)).rTensor (G p.2) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The cut-off lift from the second factor is `χ(q₂ / (q₁ + q₂)) 1 ⊗ s(y, η)`. -/
theorem sectionConicCutoffSndCotangentSymbol_def
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ =
      (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        (s p.2 (prodCotangentSnd p ζ)).lTensor (E p.1) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The cut-off lift from the first factor sends `u ⊗ w` to `χ(q₁ / (q₁ + q₂)) s(x, ξ) u ⊗ w`. -/
@[simp]
theorem sectionConicCutoffFstCotangentSymbol_tmul
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) (u : E p.1)
    (w : G p.2) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ (u ⊗ₜ[ℂ] w : ExternalTensor ℂ E G p) =
      (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        (s p.1 (prodCotangentFst p ζ) u ⊗ₜ[ℂ] w : ExternalTensor ℂ F G p) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The cut-off lift from the second factor sends `u ⊗ w` to `χ(q₂ / (q₁ + q₂)) u ⊗ s(y, η) w`. -/
@[simp]
theorem sectionConicCutoffSndCotangentSymbol_tmul
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) (u : E p.1)
    (w : G p.2) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ (u ⊗ₜ[ℂ] w : ExternalTensor ℂ E G p) =
      (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        (u ⊗ₜ[ℂ] s p.2 (prodCotangentSnd p ζ) w : ExternalTensor ℂ E H p) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The cut-off lift from the first factor is the lift `s(x, ξ) ⊗ 1` multiplied by the cutoff
`χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η)))`. -/
theorem sectionConicCutoffFstCotangentSymbol_eq_smul
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ =
      (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        sectionLiftFstCotangentSymbol G s p ζ :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The cut-off lift from the second factor is the lift `1 ⊗ s(y, η)` multiplied by the cutoff
`χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η)))`. -/
theorem sectionConicCutoffSndCotangentSymbol_eq_smul
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ =
      (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        sectionLiftSndCotangentSymbol E s p ζ :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The cut-off lift from the first factor is odd in the symbol. It is not a `simp` lemma: on
pure tensors, `TauCeti.sectionConicCutoffFstCotangentSymbol_tmul` already evaluates the lift of
`-s`, and the two rewrites would not be confluent. -/
theorem sectionConicCutoffFstCotangentSymbol_neg
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ (-s) p ζ =
      -sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [LinearMap.neg_apply, sectionConicCutoffFstCotangentSymbol_tmul,
    sectionConicCutoffFstCotangentSymbol_tmul, Pi.neg_apply, Pi.neg_apply, LinearMap.neg_apply,
    ExternalTensor.neg_tmul, smul_neg]

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The cut-off lift from the second factor is odd in the symbol. It is not a `simp` lemma: on
pure tensors, `TauCeti.sectionConicCutoffSndCotangentSymbol_tmul` already evaluates the lift of
`-s`, and the two rewrites would not be confluent. -/
theorem sectionConicCutoffSndCotangentSymbol_neg
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ (-s) p ζ =
      -sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [LinearMap.neg_apply, sectionConicCutoffSndCotangentSymbol_tmul,
    sectionConicCutoffSndCotangentSymbol_tmul, Pi.neg_apply, Pi.neg_apply, LinearMap.neg_apply,
    ExternalTensor.tmul_neg, smul_neg]

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- On the cone `0 ≤ q₂(y, η) ≤ q₁(x, ξ)` with `q₁(x, ξ) > 0`, the cut-off lift of `s` from the
first factor is `s(x, ξ) ⊗ 1`. -/
theorem sectionConicCutoffFstCotangentSymbol_of_le
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₁ p.1 (prodCotangentFst p ζ)) (hnonneg : 0 ≤ q₂ p.2 (prodCotangentSnd p ζ))
    (hle : q₂ p.2 (prodCotangentSnd p ζ) ≤ q₁ p.1 (prodCotangentFst p ζ)) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ =
      (s p.1 (prodCotangentFst p ζ)).rTensor (G p.2) := by
  rw [sectionConicCutoffFstCotangentSymbol_def, χ.apply_eq_one_of_one_div_two_le,
    Complex.ofReal_one, one_smul]
  rw [le_div_iff₀ (by linarith)]
  linarith

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- On the cone `0 ≤ q₁(x, ξ) ≤ q₂(y, η)` with `q₂(y, η) > 0`, the cut-off lift of `s` from the
second factor is `1 ⊗ s(y, η)`. -/
theorem sectionConicCutoffSndCotangentSymbol_of_le
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₂ p.2 (prodCotangentSnd p ζ)) (hnonneg : 0 ≤ q₁ p.1 (prodCotangentFst p ζ))
    (hle : q₁ p.1 (prodCotangentFst p ζ) ≤ q₂ p.2 (prodCotangentSnd p ζ)) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ =
      (s p.2 (prodCotangentSnd p ζ)).lTensor (E p.1) := by
  rw [sectionConicCutoffSndCotangentSymbol_def, χ.apply_eq_one_of_one_div_two_le,
    Complex.ofReal_one, one_smul]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-! ### Invariance under products of diffeomorphisms -/

section Invariance

variable (h₁ : M₁ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₁), 𝓘(ℝ, CoordinateSpace n₁)⟯ M₁)
  (h₂ : M₂ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₂), 𝓘(ℝ, CoordinateSpace n₂)⟯ M₂)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- **Transport of the lift from the first factor.** Let `ζ'` be a covector at `p'` and `ζ` one at
`p`. If linear maps `A : F p'.1 → F p.1`, `B : E p.1 → E p'.1` carry `s` at the first component of
`ζ'` to `s` at that of `ζ`, and `C : G p'.2 → G p.2`, `D : G p.2 → G p'.2` satisfy `C ∘ D = 1`,
then `A ⊗ C` and `B ⊗ D` carry the lift at `ζ'` to the lift at `ζ`. -/
private theorem map_sectionLiftFstCotangentSymbol_map
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    {p p' : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    {ζ' : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p' →L[ℝ] ℝ}
    (A : F p'.1 →ₗ[ℂ] F p.1) (B : E p.1 →ₗ[ℂ] E p'.1) (C : G p'.2 →ₗ[ℂ] G p.2)
    (D : G p.2 →ₗ[ℂ] G p'.2) (hCD : ∀ w, C (D w) = w)
    (hs : ∀ u, A (s p'.1 (prodCotangentFst p' ζ') (B u)) = s p.1 (prodCotangentFst p ζ) u)
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map A C (sectionLiftFstCotangentSymbol G s p' ζ' (TensorProduct.map B D w)) =
      sectionLiftFstCotangentSymbol G s p ζ w := by
  suffices h : (TensorProduct.map A C : ExternalTensor ℂ F G p' →ₗ[ℂ] ExternalTensor ℂ F G p) ∘ₗ
      sectionLiftFstCotangentSymbol G s p' ζ' ∘ₗ
        (TensorProduct.map B D : ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E G p') =
      sectionLiftFstCotangentSymbol G s p ζ from LinearMap.congr_fun h w
  refine ExternalTensor.linearMap_ext fun u v ↦ ?_
  -- The maps `A ⊗ C` and `B ⊗ D` act on pure tensors of the pullback fibres of `E ⊠ G`, so their
  -- action `TensorProduct.map_tmul` is applied with the fibres stated explicitly.
  have hBD : (TensorProduct.map B D : ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E G p')
      (u ⊗ₜ[ℂ] v) = (B u ⊗ₜ[ℂ] D v : ExternalTensor ℂ E G p') := TensorProduct.map_tmul B D u v
  have hAC : (TensorProduct.map A C : ExternalTensor ℂ F G p' →ₗ[ℂ] ExternalTensor ℂ F G p)
      (s p'.1 (prodCotangentFst p' ζ') (B u) ⊗ₜ[ℂ] D v) =
        (s p.1 (prodCotangentFst p ζ) u ⊗ₜ[ℂ] v : ExternalTensor ℂ F G p) :=
    (TensorProduct.map_tmul A C _ _).trans (congrArg₂ (· ⊗ₜ[ℂ] ·) (hs u) (hCD v))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hBD, sectionLiftFstCotangentSymbol_tmul, hAC,
    sectionLiftFstCotangentSymbol_tmul]

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- **Transport of the cut-off lift from the first factor.** Let `ζ'` be a covector at `p'` and
`ζ` one at `p`, with the same values of `q₁` and `q₂` on their components. If linear maps
`A : F p'.1 → F p.1`, `B : E p.1 → E p'.1` carry `s` at the first component of `ζ'` to `s` at that
of `ζ`, and `C : G p'.2 → G p.2`, `D : G p.2 → G p'.2` satisfy `C ∘ D = 1`, then `A ⊗ C` and
`B ⊗ D` carry the cut-off lift at `ζ'` to the cut-off lift at `ζ`. -/
private theorem map_sectionConicCutoffFstCotangentSymbol_map
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    {p p' : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    {ζ' : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p' →L[ℝ] ℝ}
    (A : F p'.1 →ₗ[ℂ] F p.1) (B : E p.1 →ₗ[ℂ] E p'.1) (C : G p'.2 →ₗ[ℂ] G p.2)
    (D : G p.2 →ₗ[ℂ] G p'.2) (hCD : ∀ w, C (D w) = w)
    (hs : ∀ u, A (s p'.1 (prodCotangentFst p' ζ') (B u)) = s p.1 (prodCotangentFst p ζ) u)
    (hq₁ : q₁ p'.1 (prodCotangentFst p' ζ') = q₁ p.1 (prodCotangentFst p ζ))
    (hq₂ : q₂ p'.2 (prodCotangentSnd p' ζ') = q₂ p.2 (prodCotangentSnd p ζ))
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map A C
        (sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p' ζ' (TensorProduct.map B D w)) =
      sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ w := by
  -- The cut-off lift is the lift times a cutoff, which takes the same value at `ζ'` and `ζ` and
  -- commutes with the linear map `A ⊗ C`.
  rw [sectionConicCutoffFstCotangentSymbol_eq_smul, sectionConicCutoffFstCotangentSymbol_eq_smul,
    hq₁, hq₂, LinearMap.smul_apply,
    ← map_sectionLiftFstCotangentSymbol_map s A B C D hCD hs w]
  exact LinearMap.map_smul
    (TensorProduct.map A C : ExternalTensor ℂ F G p' →ₗ[ℂ] ExternalTensor ℂ F G p) _ _

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- **Invariance of the lift from the first factor.** Let `h₁` and `h₂` be diffeomorphisms of `M₁`
and `M₂`, read on the fibres through linear maps `A x : F (h₁⁻¹ x) → F x`,
`B x : E x → E (h₁⁻¹ x)`, `C y : G (h₂⁻¹ y) → G y` and `D y : G y → G (h₂⁻¹ y)` with
`C y ∘ D y = 1`. If `s` is invariant, `A x ∘ s(h₁⁻¹ x, ξ ∘ dh₁) ∘ B x = s(x, ξ)`, then the lift
`s ⊗ 1` is invariant under `h = (h₁, h₂)` with the fibre maps `A ⊗ C` and `B ⊗ D`:
`(A ⊗ C) ∘ lift(h⁻¹ p, ζ ∘ dh) ∘ (B ⊗ D) = lift(p, ζ)`. -/
theorem map_sectionLiftFstCotangentSymbol_map_prodCongrProdEuclidean
    (A : ∀ x, F (h₁.symm x) →ₗ[ℂ] F x) (B : ∀ x, E x →ₗ[ℂ] E (h₁.symm x))
    (C : ∀ y, G (h₂.symm y) →ₗ[ℂ] G y) (D : ∀ y, G y →ₗ[ℂ] G (h₂.symm y))
    (hCD : ∀ y w, C y (D y w) = w)
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (hs : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) u,
      A x (s (h₁.symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x)))
        (B x u)) = s x ξ u)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map (A p.1) (C p.2)
        (sectionLiftFstCotangentSymbol G s ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          (TensorProduct.map (B p.1) (D p.2) w)) =
      sectionLiftFstCotangentSymbol G s p ζ w := by
  -- The first component of the covector pulled back to `h⁻¹ p` is pulled back from that of `ζ`.
  have hFst := prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean h₁ h₂
    ((h₁.prodCongrProdEuclidean h₂).symm p) ζ
  rw [Diffeomorph.apply_symm_apply] at hFst
  -- The point `h⁻¹ p` is `(h₁⁻¹ p.1, h₂⁻¹ p.2)` by definition, so the invariance hypothesis at
  -- `p.1` closes the side condition once the component is rewritten.
  exact map_sectionLiftFstCotangentSymbol_map s (p' := (h₁.prodCongrProdEuclidean h₂).symm p)
    (A p.1) (B p.1) (C p.2) (D p.2) (hCD p.2) (fun u ↦ by rw [hFst]; exact hs p.1 _ u) w

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- **Invariance of the cut-off lift from the first factor.** Let `h₁` and `h₂` be
diffeomorphisms of `M₁` and `M₂`, read on the fibres through linear maps
`A x : F (h₁⁻¹ x) → F x`, `B x : E x → E (h₁⁻¹ x)`, `C y : G (h₂⁻¹ y) → G y` and
`D y : G y → G (h₂⁻¹ y)` with `C y ∘ D y = 1`. If `s` is invariant,
`A x ∘ s(h₁⁻¹ x, ξ ∘ dh₁) ∘ B x = s(x, ξ)`, and `q₁`, `q₂` are invariant under `h₁`, `h₂`, then
the cut-off lift of `s` is invariant under `h = (h₁, h₂)` with the fibre maps `A ⊗ C` and `B ⊗ D`:
`(A ⊗ C) ∘ lift(h⁻¹ p, ζ ∘ dh) ∘ (B ⊗ D) = lift(p, ζ)`. -/
theorem map_sectionConicCutoffFstCotangentSymbol_map_prodCongrProdEuclidean
    (A : ∀ x, F (h₁.symm x) →ₗ[ℂ] F x) (B : ∀ x, E x →ₗ[ℂ] E (h₁.symm x))
    (C : ∀ y, G (h₂.symm y) →ₗ[ℂ] G y) (D : ∀ y, G y →ₗ[ℂ] G (h₂.symm y))
    (hCD : ∀ y w, C y (D y w) = w)
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (hs : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) u,
      A x (s (h₁.symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x)))
        (B x u)) = s x ξ u)
    (hq₁ : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ), q₁ (h₁.symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x))) =
        q₁ x ξ)
    (hq₂ : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ), q₂ (h₂.symm y)
      (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y))) =
        q₂ y η)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map (A p.1) (C p.2)
        (sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          (TensorProduct.map (B p.1) (D p.2) w)) =
      sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ w := by
  -- The components of the covector pulled back to `h⁻¹ p` are pulled back from those of `ζ`.
  have hFst := prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean h₁ h₂
    ((h₁.prodCongrProdEuclidean h₂).symm p) ζ
  have hSnd := prodCotangentSnd_comp_mfderiv_prodCongrProdEuclidean h₁ h₂
    ((h₁.prodCongrProdEuclidean h₂).symm p) ζ
  rw [Diffeomorph.apply_symm_apply] at hFst hSnd
  -- The point `h⁻¹ p` is `(h₁⁻¹ p.1, h₂⁻¹ p.2)` by definition, so the invariance hypotheses at
  -- `p.1` and `p.2` close the side conditions once the components are rewritten.
  exact map_sectionConicCutoffFstCotangentSymbol_map χ q₁ q₂ s
    (p' := (h₁.prodCongrProdEuclidean h₂).symm p) (A p.1) (B p.1) (C p.2) (D p.2) (hCD p.2)
    (fun u ↦ by rw [hFst]; exact hs p.1 _ u) (by rw [hFst]; exact hq₁ p.1 _)
    (by rw [hSnd]; exact hq₂ p.2 _) w

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- **Transport of the lift from the second factor.** Let `ζ'` be a covector at `p'` and `ζ` one at
`p`. If linear maps `C : H p'.2 → H p.2`, `D : G p.2 → G p'.2` carry `s` at the second component of
`ζ'` to `s` at that of `ζ`, and `A : E p'.1 → E p.1`, `B : E p.1 → E p'.1` satisfy `A ∘ B = 1`,
then `A ⊗ C` and `B ⊗ D` carry the lift at `ζ'` to the lift at `ζ`. -/
private theorem map_sectionLiftSndCotangentSymbol_map
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    {p p' : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    {ζ' : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p' →L[ℝ] ℝ}
    (A : E p'.1 →ₗ[ℂ] E p.1) (B : E p.1 →ₗ[ℂ] E p'.1) (C : H p'.2 →ₗ[ℂ] H p.2)
    (D : G p.2 →ₗ[ℂ] G p'.2) (hAB : ∀ u, A (B u) = u)
    (hs : ∀ w, C (s p'.2 (prodCotangentSnd p' ζ') (D w)) = s p.2 (prodCotangentSnd p ζ) w)
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map A C (sectionLiftSndCotangentSymbol E s p' ζ' (TensorProduct.map B D w)) =
      sectionLiftSndCotangentSymbol E s p ζ w := by
  suffices h : (TensorProduct.map A C : ExternalTensor ℂ E H p' →ₗ[ℂ] ExternalTensor ℂ E H p) ∘ₗ
      sectionLiftSndCotangentSymbol E s p' ζ' ∘ₗ
        (TensorProduct.map B D : ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E G p') =
      sectionLiftSndCotangentSymbol E s p ζ from LinearMap.congr_fun h w
  refine ExternalTensor.linearMap_ext fun u v ↦ ?_
  -- As for the first factor, `TensorProduct.map_tmul` is applied with the fibres stated
  -- explicitly.
  have hBD : (TensorProduct.map B D : ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E G p')
      (u ⊗ₜ[ℂ] v) = (B u ⊗ₜ[ℂ] D v : ExternalTensor ℂ E G p') := TensorProduct.map_tmul B D u v
  have hAC : (TensorProduct.map A C : ExternalTensor ℂ E H p' →ₗ[ℂ] ExternalTensor ℂ E H p)
      (B u ⊗ₜ[ℂ] s p'.2 (prodCotangentSnd p' ζ') (D v)) =
        (u ⊗ₜ[ℂ] s p.2 (prodCotangentSnd p ζ) v : ExternalTensor ℂ E H p) :=
    (TensorProduct.map_tmul A C _ _).trans (congrArg₂ (· ⊗ₜ[ℂ] ·) (hAB u) (hs v))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hBD, sectionLiftSndCotangentSymbol_tmul, hAC,
    sectionLiftSndCotangentSymbol_tmul]

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- **Transport of the cut-off lift from the second factor.** Let `ζ'` be a covector at `p'` and
`ζ` one at `p`, with the same values of `q₁` and `q₂` on their components. If linear maps
`C : H p'.2 → H p.2`, `D : G p.2 → G p'.2` carry `s` at the second component of `ζ'` to `s` at
that of `ζ`, and `A : E p'.1 → E p.1`, `B : E p.1 → E p'.1` satisfy `A ∘ B = 1`, then `A ⊗ C` and
`B ⊗ D` carry the cut-off lift at `ζ'` to the cut-off lift at `ζ`. -/
private theorem map_sectionConicCutoffSndCotangentSymbol_map
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    {p p' : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    {ζ' : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p' →L[ℝ] ℝ}
    (A : E p'.1 →ₗ[ℂ] E p.1) (B : E p.1 →ₗ[ℂ] E p'.1) (C : H p'.2 →ₗ[ℂ] H p.2)
    (D : G p.2 →ₗ[ℂ] G p'.2) (hAB : ∀ u, A (B u) = u)
    (hs : ∀ w, C (s p'.2 (prodCotangentSnd p' ζ') (D w)) = s p.2 (prodCotangentSnd p ζ) w)
    (hq₁ : q₁ p'.1 (prodCotangentFst p' ζ') = q₁ p.1 (prodCotangentFst p ζ))
    (hq₂ : q₂ p'.2 (prodCotangentSnd p' ζ') = q₂ p.2 (prodCotangentSnd p ζ))
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map A C
        (sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p' ζ' (TensorProduct.map B D w)) =
      sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ w := by
  -- The cut-off lift is the lift times a cutoff, which takes the same value at `ζ'` and `ζ` and
  -- commutes with the linear map `A ⊗ C`.
  rw [sectionConicCutoffSndCotangentSymbol_eq_smul, sectionConicCutoffSndCotangentSymbol_eq_smul,
    hq₁, hq₂, LinearMap.smul_apply,
    ← map_sectionLiftSndCotangentSymbol_map s A B C D hAB hs w]
  exact LinearMap.map_smul
    (TensorProduct.map A C : ExternalTensor ℂ E H p' →ₗ[ℂ] ExternalTensor ℂ E H p) _ _

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- **Invariance of the lift from the second factor.** Let `h₁` and `h₂` be diffeomorphisms of
`M₁` and `M₂`, read on the fibres through linear maps `A x : E (h₁⁻¹ x) → E x`,
`B x : E x → E (h₁⁻¹ x)` with `A x ∘ B x = 1`, and `C y : H (h₂⁻¹ y) → H y`,
`D y : G y → G (h₂⁻¹ y)`. If `s` is invariant, `C y ∘ s(h₂⁻¹ y, η ∘ dh₂) ∘ D y = s(y, η)`, then
the lift `1 ⊗ s` is invariant under `h = (h₁, h₂)` with the fibre maps `A ⊗ C` and `B ⊗ D`:
`(A ⊗ C) ∘ lift(h⁻¹ p, ζ ∘ dh) ∘ (B ⊗ D) = lift(p, ζ)`. -/
theorem map_sectionLiftSndCotangentSymbol_map_prodCongrProdEuclidean
    (A : ∀ x, E (h₁.symm x) →ₗ[ℂ] E x) (B : ∀ x, E x →ₗ[ℂ] E (h₁.symm x))
    (C : ∀ y, H (h₂.symm y) →ₗ[ℂ] H y) (D : ∀ y, G y →ₗ[ℂ] G (h₂.symm y))
    (hAB : ∀ x u, A x (B x u) = u)
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (hs : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) w,
      C y (s (h₂.symm y)
        (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y)))
        (D y w)) = s y η w)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map (A p.1) (C p.2)
        (sectionLiftSndCotangentSymbol E s ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          (TensorProduct.map (B p.1) (D p.2) w)) =
      sectionLiftSndCotangentSymbol E s p ζ w := by
  -- The second component of the covector pulled back to `h⁻¹ p` is pulled back from that of `ζ`.
  have hSnd := prodCotangentSnd_comp_mfderiv_prodCongrProdEuclidean h₁ h₂
    ((h₁.prodCongrProdEuclidean h₂).symm p) ζ
  rw [Diffeomorph.apply_symm_apply] at hSnd
  -- As for the first factor, `h⁻¹ p` is `(h₁⁻¹ p.1, h₂⁻¹ p.2)` by definition.
  exact map_sectionLiftSndCotangentSymbol_map s (p' := (h₁.prodCongrProdEuclidean h₂).symm p)
    (A p.1) (B p.1) (C p.2) (D p.2) (hAB p.1) (fun w ↦ by rw [hSnd]; exact hs p.2 _ w) w

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- **Invariance of the cut-off lift from the second factor.** Let `h₁` and `h₂` be
diffeomorphisms of `M₁` and `M₂`, read on the fibres through linear maps
`A x : E (h₁⁻¹ x) → E x`, `B x : E x → E (h₁⁻¹ x)` with `A x ∘ B x = 1`, and
`C y : H (h₂⁻¹ y) → H y`, `D y : G y → G (h₂⁻¹ y)`. If `s` is invariant,
`C y ∘ s(h₂⁻¹ y, η ∘ dh₂) ∘ D y = s(y, η)`, and `q₁`, `q₂` are invariant under `h₁`, `h₂`, then
the cut-off lift of `s` is invariant under `h = (h₁, h₂)` with the fibre maps `A ⊗ C` and `B ⊗ D`:
`(A ⊗ C) ∘ lift(h⁻¹ p, ζ ∘ dh) ∘ (B ⊗ D) = lift(p, ζ)`. -/
theorem map_sectionConicCutoffSndCotangentSymbol_map_prodCongrProdEuclidean
    (A : ∀ x, E (h₁.symm x) →ₗ[ℂ] E x) (B : ∀ x, E x →ₗ[ℂ] E (h₁.symm x))
    (C : ∀ y, H (h₂.symm y) →ₗ[ℂ] H y) (D : ∀ y, G y →ₗ[ℂ] G (h₂.symm y))
    (hAB : ∀ x u, A x (B x u) = u)
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (hs : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) w,
      C y (s (h₂.symm y)
        (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y)))
        (D y w)) = s y η w)
    (hq₁ : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ), q₁ (h₁.symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x))) =
        q₁ x ξ)
    (hq₂ : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ), q₂ (h₂.symm y)
      (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y))) =
        q₂ y η)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map (A p.1) (C p.2)
        (sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          (TensorProduct.map (B p.1) (D p.2) w)) =
      sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ w := by
  -- The components of the covector pulled back to `h⁻¹ p` are pulled back from those of `ζ`.
  have hFst := prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean h₁ h₂
    ((h₁.prodCongrProdEuclidean h₂).symm p) ζ
  have hSnd := prodCotangentSnd_comp_mfderiv_prodCongrProdEuclidean h₁ h₂
    ((h₁.prodCongrProdEuclidean h₂).symm p) ζ
  rw [Diffeomorph.apply_symm_apply] at hFst hSnd
  -- As for the first factor, `h⁻¹ p` is `(h₁⁻¹ p.1, h₂⁻¹ p.2)` by definition.
  exact map_sectionConicCutoffSndCotangentSymbol_map χ q₁ q₂ s
    (p' := (h₁.prodCongrProdEuclidean h₂).symm p) (A p.1) (B p.1) (C p.2) (D p.2) (hAB p.1)
    (fun w ↦ by rw [hSnd]; exact hs p.2 _ w) (by rw [hFst]; exact hq₁ p.1 _)
    (by rw [hSnd]; exact hq₂ p.2 _) w

end Invariance

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The cut-off lift from the first factor is affine in the cutoff: for the convex combination
`χ_s = (1 - s) χ₀ + s χ₁` of two conic cutoffs (`TauCeti.ConicCutoff.lineMap`), the lift for
`χ_s` is `(1 - s)` times the lift for `χ₀` plus `s` times the lift for `χ₁`. -/
theorem sectionConicCutoffFstCotangentSymbol_conicCutoffLineMap (χ₀ χ₁ : ConicCutoff)
    (s : unitInterval)
    (f : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffFstCotangentSymbol G (χ₀.lineMap χ₁ s) q₁ q₂ f p ζ =
      (1 - ((s : ℝ) : ℂ)) • sectionConicCutoffFstCotangentSymbol G χ₀ q₁ q₂ f p ζ +
        ((s : ℝ) : ℂ) • sectionConicCutoffFstCotangentSymbol G χ₁ q₁ q₂ f p ζ := by
  simp only [sectionConicCutoffFstCotangentSymbol_def, ConicCutoff.lineMap_apply,
    AffineMap.lineMap_apply_module, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, add_smul, mul_smul]
  -- Both sides now agree term by term; they differ only in that the scalar multiplications on the
  -- right are those of maps between the external tensor products, which are the tensor products
  -- of the fibres by definition (`TauCeti.ExternalTensor`).
  rfl

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The cut-off lift from the second factor is affine in the cutoff: for the convex combination
`χ_s = (1 - s) χ₀ + s χ₁` of two conic cutoffs (`TauCeti.ConicCutoff.lineMap`), the lift for
`χ_s` is `(1 - s)` times the lift for `χ₀` plus `s` times the lift for `χ₁`. -/
theorem sectionConicCutoffSndCotangentSymbol_conicCutoffLineMap (χ₀ χ₁ : ConicCutoff)
    (s : unitInterval)
    (f : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffSndCotangentSymbol E (χ₀.lineMap χ₁ s) q₁ q₂ f p ζ =
      (1 - ((s : ℝ) : ℂ)) • sectionConicCutoffSndCotangentSymbol E χ₀ q₁ q₂ f p ζ +
        ((s : ℝ) : ℂ) • sectionConicCutoffSndCotangentSymbol E χ₁ q₁ q₂ f p ζ := by
  simp only [sectionConicCutoffSndCotangentSymbol_def, ConicCutoff.lineMap_apply,
    AffineMap.lineMap_apply_module, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, add_smul, mul_smul]
  -- Both sides now agree term by term; they differ only in that the scalar multiplications on the
  -- right are those of maps between the external tensor products, which are the tensor products
  -- of the fibres by definition (`TauCeti.ExternalTensor`).
  rfl

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- At the zero covector the cut-off lift from the first factor is `0`. -/
private theorem sectionConicCutoffFstCotangentSymbol_apply_zero
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0) (p : M₁ × M₂) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p 0 = 0 := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [sectionConicCutoffFstCotangentSymbol_tmul, LinearMap.zero_apply]
  simp [hq₁0, hq₂0, χ.apply_eq_zero_of_le_one_div_four (t := 0) (by norm_num)]

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- At the zero covector the cut-off lift from the second factor is `0`. -/
private theorem sectionConicCutoffSndCotangentSymbol_apply_zero
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0) (p : M₁ × M₂) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p 0 = 0 := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [sectionConicCutoffSndCotangentSymbol_tmul, LinearMap.zero_apply]
  simp [hq₁0, hq₂0, χ.apply_eq_zero_of_le_one_div_four (t := 0) (by norm_num)]

omit [FiniteDimensional ℂ V] [∀ y, TopologicalSpace (G y)] in
/-- The cut-off lift from the first factor of a homogeneous symbol of degree `m` is homogeneous of
degree `m`, since its cutoff ratio is homogeneous of degree `0`. -/
theorem sectionConicCutoffFstCotangentSymbol_smul [T2Space M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
    {k m : ℝ} (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p (c • ζ) =
      ((c ^ m : ℝ) : ℂ) • sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  simp only [LinearMap.smul_apply, sectionConicCutoffFstCotangentSymbol_tmul,
    prodCotangentFst_smul, prodCotangentSnd_smul,
    div_add_apply_smul_of_mem_homogeneousCotangentSymbols hq₁ hq₂ hc,
    apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs _ _ hc,
    ← ExternalTensor.smul_tmul']
  exact smul_comm _ _ _

omit [FiniteDimensional ℂ V₂] [∀ x, TopologicalSpace (E x)] in
/-- The cut-off lift from the second factor of a homogeneous symbol of degree `m` is homogeneous of
degree `m`, since its cutoff ratio is homogeneous of degree `0`. -/
theorem sectionConicCutoffSndCotangentSymbol_smul [T2Space M₂]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]
    {k m : ℝ} (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p (c • ζ) =
      ((c ^ m : ℝ) : ℂ) • sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  simp only [LinearMap.smul_apply, sectionConicCutoffSndCotangentSymbol_tmul,
    prodCotangentFst_smul, prodCotangentSnd_smul, add_comm (q₁ _ _),
    div_add_apply_smul_of_mem_homogeneousCotangentSymbols hq₂ hq₁ hc,
    apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs _ _ hc,
    ExternalTensor.tmul_smul]
  exact smul_comm _ _ _

/-! ### Readings in frames -/

/-- The reading of the lift of `s` from the first factor in trivializations `t ⊠ t₂` of
`E ⊠ G` and `t' ⊠ t₂'` of `F ⊠ G`, through a cutoff `g` supported in their base sets, at a vector
`v` and a functional `ℓ`: at a point `(x, y)` where the cutoff `g₁` on `M₁` is `1`, it is the
finite sum over basis vectors `bᵢ ⊗ cⱼ` and `b'ₖ` of the coordinates of `v`, the coordinate
changes `ℓ(b'ₖ ⊗ t₂'(t₂⁻¹ cⱼ))` of `G`, and the lifts of the readings
`g₁² b'ₖ*(t'(s(x, ξ) (t⁻¹ bᵢ)))` of `s`. -/
private theorem mul_apply_sectionLiftFstCotangentSymbol_eq_sum
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (t₂' : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂']
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ) {g : M₁ × M₂ → ℝ}
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    {g₁ : M₁ → ℝ} {p : M₁ × M₂} (hp : g₁ p.1 = 1)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (g p : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ p
      (sectionLiftFstCotangentSymbol G s p ζ ((t.externalTensor ℂ t₂).symm p v))) =
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ k : Fin (finrank ℂ W),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij * ((g p : ℂ) *
          (ℓ (ProjectiveTensor.mk (finBasis ℂ W k ⊗ₜ[ℂ]
            t₂'.continuousLinearMapAt ℂ p.2 (t₂.symm p.2 (finBasis ℂ V₂ ij.2)))) *
          liftFstCotangentSymbol (fun x ξ ↦ ((g₁ x * g₁ x : ℝ) : ℂ) *
            LinearMap.toContinuousLinearMap ((finBasis ℂ W).coord k)
              (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x (finBasis ℂ V ij.1))))) p ζ)) := by
  by_cases hgp : g p = 0
  · simp [hgp]
  obtain ⟨⟨hpt', hpt₂'⟩, hpt, hpt₂⟩ := hgT (subset_tsupport _ hgp)
  have hmem : p ∈ (t.externalTensor ℂ t₂).baseSet := by
    rw [Trivialization.baseSet_externalTensor]
    exact ⟨hpt, hpt₂⟩
  -- `(u, w) ↦ ℓ (u ⊗ w)` is bilinear.
  have hβ : ∀ (u : W) (w : V₂), ℓ (ProjectiveTensor.mk (u ⊗ₜ[ℂ] w)) =
      (TensorProduct.mk ℂ W V₂).compr₂
        (ℓ.toLinearMap ∘ₗ (ProjectiveTensor.linearEquiv ℂ W V₂).symm.toLinearMap) u w := by
    simp
  conv_lhs => rw [← (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).sum_repr v,
    ← Trivialization.symmL_apply (R := ℂ) _ hmem]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  -- On the basis vector `bᵢ ⊗ cⱼ` the reading is `ℓ (t'(s(t⁻¹ bᵢ)) ⊗ t₂'(t₂⁻¹ cⱼ))`.
  rw [Trivialization.symmL_apply (R := ℂ) _ hmem, ProjectiveTensor.basis_apply,
    Trivialization.externalTensor_symm_apply_tmul ⟨hpt, hpt₂⟩,
    sectionLiftFstCotangentSymbol_tmul,
    Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hpt', hpt₂'⟩]
  conv_lhs => rw [← (finBasis ℂ W).sum_repr (t'.continuousLinearMapAt ℂ p.1 _)]
  simp only [hβ, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    liftFstCotangentSymbol_apply, Finset.mul_sum, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, hp, mul_one, Complex.ofReal_one, one_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The reading of the lift of `s` from the second factor in trivializations `t ⊠ t₂` of
`E ⊠ G` and `t' ⊠ t₂'` of `E ⊠ H`, through a cutoff `g` supported in their base sets, at a vector
`v` and a functional `ℓ`: at a point `(x, y)` where the cutoff `g₂` on `M₂` is `1`, it is the
finite sum over basis vectors `bᵢ ⊗ cⱼ` and `c'ₗ` of the coordinates of `v`, the coordinate
changes `ℓ(t'(t⁻¹ bᵢ) ⊗ c'ₗ)` of `E`, and the lifts of the readings
`g₂² c'ₗ*(t₂'(s(y, η) (t₂⁻¹ cⱼ)))` of `s`. -/
private theorem mul_apply_sectionLiftSndCotangentSymbol_eq_sum
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    (t₂' : Trivialization W₂ (π W₂ H)) [MemTrivializationAtlas t₂']
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ) {g : M₁ × M₂ → ℝ}
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    {g₂ : M₂ → ℝ} {p : M₁ × M₂} (hp : g₂ p.2 = 1)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (g p : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ p
      (sectionLiftSndCotangentSymbol E s p ζ ((t.externalTensor ℂ t₂).symm p v))) =
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ l : Fin (finrank ℂ W₂),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij * ((g p : ℂ) *
          (ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ p.1 (t.symm p.1 (finBasis ℂ V ij.1))
            ⊗ₜ[ℂ] finBasis ℂ W₂ l)) *
          liftSndCotangentSymbol (fun y η ↦ ((g₂ y * g₂ y : ℝ) : ℂ) *
            LinearMap.toContinuousLinearMap ((finBasis ℂ W₂).coord l)
              (t₂'.continuousLinearMapAt ℂ y (s y η (t₂.symm y (finBasis ℂ V₂ ij.2))))) p ζ)) := by
  by_cases hgp : g p = 0
  · simp [hgp]
  obtain ⟨⟨hpt', hpt₂'⟩, hpt, hpt₂⟩ := hgT (subset_tsupport _ hgp)
  have hmem : p ∈ (t.externalTensor ℂ t₂).baseSet := by
    rw [Trivialization.baseSet_externalTensor]
    exact ⟨hpt, hpt₂⟩
  -- `(u, w) ↦ ℓ (u ⊗ w)` is bilinear.
  have hβ : ∀ (u : V) (w : W₂), ℓ (ProjectiveTensor.mk (u ⊗ₜ[ℂ] w)) =
      (TensorProduct.mk ℂ V W₂).compr₂
        (ℓ.toLinearMap ∘ₗ (ProjectiveTensor.linearEquiv ℂ V W₂).symm.toLinearMap) u w := by
    simp
  conv_lhs => rw [← (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).sum_repr v,
    ← Trivialization.symmL_apply (R := ℂ) _ hmem]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  -- On the basis vector `bᵢ ⊗ cⱼ` the reading is `ℓ (t'(t⁻¹ bᵢ) ⊗ t₂'(s(t₂⁻¹ cⱼ)))`.
  rw [Trivialization.symmL_apply (R := ℂ) _ hmem, ProjectiveTensor.basis_apply,
    Trivialization.externalTensor_symm_apply_tmul ⟨hpt, hpt₂⟩,
    sectionLiftSndCotangentSymbol_tmul,
    Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hpt', hpt₂'⟩]
  conv_lhs => rw [← (finBasis ℂ W₂).sum_repr (t₂'.continuousLinearMapAt ℂ p.2 _)]
  simp only [hβ, map_sum, map_smul, smul_eq_mul, liftSndCotangentSymbol_apply,
    Finset.mul_sum, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, hp, mul_one,
    Complex.ofReal_one, one_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The reading of the cut-off lift of `s` from the first factor in trivializations `t ⊠ t₂` of
`E ⊠ G` and `t' ⊠ t₂'` of `F ⊠ G`, through a cutoff `g` supported in their base sets, at a vector
`v` and a functional `ℓ`: at a point `(x, y)` where the cutoff `g₁` on `M₁` is `1`, it is the
finite sum over basis vectors `bᵢ ⊗ cⱼ` and `b'ₖ` of the coordinates of `v`, the coordinate
changes `ℓ(b'ₖ ⊗ t₂'(t₂⁻¹ cⱼ))` of `G`, and the cut-off lifts of the readings
`g₁² b'ₖ*(t'(s(x, ξ) (t⁻¹ bᵢ)))` of `s`. -/
private theorem mul_apply_sectionConicCutoffFstCotangentSymbol_eq_sum
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (t₂' : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂']
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ) {g : M₁ × M₂ → ℝ}
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    {g₁ : M₁ → ℝ} {p : M₁ × M₂} (hp : g₁ p.1 = 1)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (g p : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ p
      (sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ ((t.externalTensor ℂ t₂).symm p v))) =
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ k : Fin (finrank ℂ W),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij * ((g p : ℂ) *
          (ℓ (ProjectiveTensor.mk (finBasis ℂ W k ⊗ₜ[ℂ]
            t₂'.continuousLinearMapAt ℂ p.2 (t₂.symm p.2 (finBasis ℂ V₂ ij.2)))) *
          conicCutoffFstCotangentSymbol χ q₁ q₂ (fun x ξ ↦ ((g₁ x * g₁ x : ℝ) : ℂ) *
            LinearMap.toContinuousLinearMap ((finBasis ℂ W).coord k)
              (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x (finBasis ℂ V ij.1))))) p ζ)) := by
  rw [sectionConicCutoffFstCotangentSymbol_eq_smul, LinearMap.smul_apply, map_smul, map_smul,
    smul_eq_mul, mul_left_comm,
    mul_apply_sectionLiftFstCotangentSymbol_eq_sum s t t₂ t' t₂' v ℓ hgT hp ζ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [conicCutoffFstCotangentSymbol_eq_mul]
  ring

/-- The reading of the cut-off lift of `s` from the second factor in trivializations `t ⊠ t₂` of
`E ⊠ G` and `t' ⊠ t₂'` of `E ⊠ H`, through a cutoff `g` supported in their base sets, at a vector
`v` and a functional `ℓ`: at a point `(x, y)` where the cutoff `g₂` on `M₂` is `1`, it is the
finite sum over basis vectors `bᵢ ⊗ cⱼ` and `c'ₗ` of the coordinates of `v`, the coordinate
changes `ℓ(t'(t⁻¹ bᵢ) ⊗ c'ₗ)` of `E`, and the cut-off lifts of the readings
`g₂² c'ₗ*(t₂'(s(y, η) (t₂⁻¹ cⱼ)))` of `s`. -/
private theorem mul_apply_sectionConicCutoffSndCotangentSymbol_eq_sum
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    (t₂' : Trivialization W₂ (π W₂ H)) [MemTrivializationAtlas t₂']
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ) {g : M₁ × M₂ → ℝ}
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    {g₂ : M₂ → ℝ} {p : M₁ × M₂} (hp : g₂ p.2 = 1)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (g p : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ p
      (sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ ((t.externalTensor ℂ t₂).symm p v))) =
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ l : Fin (finrank ℂ W₂),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij * ((g p : ℂ) *
          (ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ p.1 (t.symm p.1 (finBasis ℂ V ij.1))
            ⊗ₜ[ℂ] finBasis ℂ W₂ l)) *
          conicCutoffSndCotangentSymbol χ q₁ q₂ (fun y η ↦ ((g₂ y * g₂ y : ℝ) : ℂ) *
            LinearMap.toContinuousLinearMap ((finBasis ℂ W₂).coord l)
              (t₂'.continuousLinearMapAt ℂ y (s y η (t₂.symm y (finBasis ℂ V₂ ij.2))))) p ζ)) := by
  rw [sectionConicCutoffSndCotangentSymbol_eq_smul, LinearMap.smul_apply, map_smul, map_smul,
    smul_eq_mul, mul_left_comm,
    mul_apply_sectionLiftSndCotangentSymbol_eq_sum s t t₂ t' t₂' v ℓ hgT hp ζ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [conicCutoffSndCotangentSymbol_eq_mul]
  ring

/-! ### The cut-off lifts are smooth homogeneous symbols -/

section Fst

variable [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] [∀ y, Module ℝ (G y)] [VectorBundle ℝ V₂ G]
  [ContMDiffVectorBundle ∞ V₂ G 𝓘(ℝ, CoordinateSpace n₂)]

omit [FiniteDimensional ℂ W] [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] in
/-- A coordinate change of `G` read in a chart `e` of the maximal atlas of `M₁ × M₂`: paired with a
fixed vector `w` of the first tensor factor and a functional `ℓ`, the map
`z ↦ ℓ(w ⊗ t₂'(t₂⁻¹ u))` at the second component of `e⁻¹ z` is smooth at points `z` of the chart
target over the base sets of `t₂` and `t₂'`. -/
private theorem contDiffAt_tmul_continuousLinearMapAt_symm_snd
    (t₂ t₂' : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂] [MemTrivializationAtlas t₂']
    (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ) (w : W) (u : V₂)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {z : CoordinateSpace (n₁ + n₂)} (hz : z ∈ e.target)
    (hzt : (e.symm z).2 ∈ t₂.baseSet ∩ t₂'.baseSet) :
    ContDiffAt ℝ ∞ (fun z : CoordinateSpace (n₁ + n₂) ↦
      ℓ (ProjectiveTensor.mk (w ⊗ₜ[ℂ] t₂'.continuousLinearMapAt ℂ (e.symm z).2
        (t₂.symm (e.symm z).2 u)))) z :=
  (contDiffAt_continuousLinearMapAt_symm_comp t₂ t₂' (ℓ.comp (LinearMap.toContinuousLinearMap
    ((ProjectiveTensor.linearEquiv ℂ W V₂).symm.toLinearMap ∘ₗ TensorProduct.mk ℂ W V₂ w))) u
    (contMDiff_snd_prodEuclideanChartedSpace.contMDiffAt.comp _
      ((contMDiffOn_symm_of_mem_maximalAtlas he z hz).contMDiffAt (e.open_target.mem_nhds hz)))
    hzt).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp)

/-- The readings of the cut-off lift of `s` from the first factor, in trivializations induced by
those of the factors and through a cutoff `g` supported in their base sets, are smooth in every
chart of the maximal atlas of `M₁ × M₂` at the nonzero frequencies over the support of `g`. -/
private theorem contDiffWithinAt_sectionConicCutoffFstCotangentSymbol {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (t₂' : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂'] {g : M₁ × M₂ → ℝ}
    (hg : ContMDiff 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ) ∞ g)
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {p : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hp : p ∈ e.target ×ˢ {η | η ≠ 0}) (hpg : e.symm p.1 ∈ tsupport g) :
    ContDiffWithinAt ℝ ∞ (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ (e.symm q.1)
        (sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s (e.symm q.1)
          ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e (e.symm q.1)))
          ((t.externalTensor ℂ t₂).symm (e.symm q.1) v))))
      (e.target ×ˢ {η | η ≠ 0}) p := by
  obtain ⟨⟨hx₀t', hx₀t₂'⟩, hx₀t, hx₀t₂⟩ := hgT hpg
  -- A cutoff `g₁` equal to `1` near the first component of `e⁻¹ p`, inside the base sets.
  obtain ⟨g₁, hg₁, hg₁1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n₁)) (n := ∞)
    ((t.open_baseSet.inter t'.open_baseSet).mem_nhds ⟨hx₀t, hx₀t'⟩)
  have hsymm : ContMDiffAt 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞
      e.symm p.1 :=
    (contMDiffOn_symm_of_mem_maximalAtlas he p.1 hp.1).contMDiffAt (e.open_target.mem_nhds hp.1)
  -- The terms of the sum given by `mul_apply_sectionConicCutoffFstCotangentSymbol_eq_sum` are
  -- smooth near `p`: the cutoff `g`, the coordinate changes of `G`, and the cut-off lifts of the
  -- readings of `s`.
  have hgp : ContDiffAt ℝ ∞ (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ)) p :=
    (contMDiffAt_iff_contDiffAt.1 (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp _
      (hg.contMDiffAt.comp _ hsymm))).comp p contDiffAt_fst
  have hhp : ∀ (j : Fin (finrank ℂ V₂)) (k : Fin (finrank ℂ W)), ContDiffAt ℝ ∞
      (fun z : CoordinateSpace (n₁ + n₂) ↦
        ℓ (ProjectiveTensor.mk (finBasis ℂ W k ⊗ₜ[ℂ] t₂'.continuousLinearMapAt ℂ (e.symm z).2
          (t₂.symm (e.symm z).2 (finBasis ℂ V₂ j))))) p.1 := fun j k ↦
    contDiffAt_tmul_continuousLinearMapAt_symm_snd t₂ t₂' ℓ _ _ he hp.1 ⟨hx₀t₂, hx₀t₂'⟩
  have hlp : ∀ (i : Fin (finrank ℂ V)) (k : Fin (finrank ℂ W)), ContDiffAt ℝ ∞
      (chartCotangentSymbol (conicCutoffFstCotangentSymbol χ q₁ q₂ (fun x ξ ↦
        ((g₁ x * g₁ x : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W).coord k)
          (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x (finBasis ℂ V i)))))) e) p := fun i k ↦
    ((mem_homogeneousCotangentSymbols_iff.1
      (conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols χ q₁ q₂ hk hq₁ hq₂ hq₁pos
        hq₂pos (mem_sectionHomogeneousCotangentSymbols_iff.1 hs t g₁
          (hg₁.trans inter_subset_left) _ t' g₁ (hg₁.trans inter_subset_right) _))).2.2 e
        he).contDiffAt ((e.open_target.prod isOpen_ne).mem_nhds hp)
  refine (ContDiffAt.congr_of_eventuallyEq
    (ContDiffAt.sum (s := (Finset.univ : Finset (Fin (finrank ℂ V) × Fin (finrank ℂ V₂))))
      fun ij _ ↦ ContDiffAt.sum (s := (Finset.univ : Finset (Fin (finrank ℂ W)))) fun k _ ↦
        (contDiffAt_const (c := (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v
          ij)).mul (hgp.mul (((hhp ij.2 k).comp p contDiffAt_fst).mul (hlp ij.1 k)))) ?_
    ).contDiffWithinAt
  filter_upwards [((e.continuousAt_symm hp.1).comp continuousAt_fst).eventually
    (continuous_fst.continuousAt.eventually hg₁1)] with q hq
  simp only [chartCotangentSymbol_apply]
  exact mul_apply_sectionConicCutoffFstCotangentSymbol_eq_sum χ q₁ q₂ s t t₂ t' t₂' v ℓ hgT hq _

/-- **The cut-off lift from the first factor is a smooth homogeneous symbol.** Let `q₁` and `q₂` be
smooth positively homogeneous functions of a common degree `k > 0` on the cotangent bundles of
`M₁` and `M₂`, positive at nonzero covectors, and let `G` be a smooth complex vector bundle over
`M₂`. If `s` is a smooth homogeneous `Hom(E, F)`-valued symbol of degree `m` on `M₁`, then its
cut-off lift `((x, y), ζ) ↦ χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η))) s(x, ξ) ⊗ 1` is a smooth
homogeneous `Hom(E ⊠ G, F ⊠ G)`-valued symbol of degree `m` on `M₁ × M₂`. -/
theorem sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols {k m : ℝ}
    (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s ∈
      sectionHomogeneousCotangentSymbols (n₁ + n₂) (ProjectiveTensor ℂ V V₂)
        (ExternalTensor ℂ E G) (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F G) m := by
  have hq₁0 : ∀ x, q₁ x 0 = 0 := fun x ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x)
  have hq₂0 : ∀ y, q₂ y 0 = 0 := fun y ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y)
  refine mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt (fun p ↦ ?_)
    (fun p ζ c hc ↦ ?_) fun T _ T' _ g hg hgT v ℓ e he p hp hpg ↦ ?_
  · exact sectionConicCutoffFstCotangentSymbol_apply_zero χ q₁ q₂ s hq₁0 hq₂0 p
  · exact sectionConicCutoffFstCotangentSymbol_smul χ q₁ q₂ hq₁ hq₂ hs p ζ hc
  -- The trivializations of `E ⊠ G` and `F ⊠ G` are induced by those of the factors.
  obtain ⟨t, _, t₂, _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T
  obtain ⟨t', _, t₂', _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T'
  rw [Trivialization.baseSet_externalTensor, Trivialization.baseSet_externalTensor] at hgT
  exact contDiffWithinAt_sectionConicCutoffFstCotangentSymbol χ q₁ q₂ hk hq₁ hq₂ hq₁pos hq₂pos hs
    t t₂ t' t₂' hg hgT v ℓ he hp hpg

/-- The readings of the lift of `s` from the first factor, in trivializations induced by those of
the factors and through a continuous cutoff `g` supported in their base sets, are continuous in
every chart of the maximal atlas of `M₁ × M₂` at the points over the support of `g`. -/
private theorem continuousAt_sectionLiftFstCotangentSymbol {m : ℝ} (hm : 0 < m)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (t₂' : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂']
    {g : M₁ × M₂ → ℝ} (hg : Continuous g)
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {p : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)} (hp : p.1 ∈ e.target)
    (hpg : e.symm p.1 ∈ tsupport g) :
    ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ (e.symm q.1)
        (sectionLiftFstCotangentSymbol G s (e.symm q.1)
          ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e (e.symm q.1)))
          ((t.externalTensor ℂ t₂).symm (e.symm q.1) v)))) p := by
  obtain ⟨⟨hx₀t', hx₀t₂'⟩, hx₀t, hx₀t₂⟩ := hgT hpg
  -- A cutoff `g₁` equal to `1` near the first component of `e⁻¹ p`, inside the base sets.
  obtain ⟨g₁, hg₁, hg₁1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n₁)) (n := ∞)
    ((t.open_baseSet.inter t'.open_baseSet).mem_nhds ⟨hx₀t, hx₀t'⟩)
  -- The terms of the sum given by `mul_apply_sectionLiftFstCotangentSymbol_eq_sum` are continuous
  -- at `p`: the cutoff, the coordinate changes of `G`, and the lifts of the readings of `s`.
  have hgp : ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ)) p :=
    (Complex.continuous_ofReal.continuousAt.comp (hg.continuousAt.comp
      (e.continuousAt_symm hp))).comp continuousAt_fst
  have hhp : ∀ (j : Fin (finrank ℂ V₂)) (k : Fin (finrank ℂ W)), ContinuousAt
      (fun z : CoordinateSpace (n₁ + n₂) ↦
        ℓ (ProjectiveTensor.mk (finBasis ℂ W k ⊗ₜ[ℂ] t₂'.continuousLinearMapAt ℂ (e.symm z).2
          (t₂.symm (e.symm z).2 (finBasis ℂ V₂ j))))) p.1 := fun j k ↦
    (contDiffAt_tmul_continuousLinearMapAt_symm_snd t₂ t₂' ℓ _ _ he hp ⟨hx₀t₂, hx₀t₂'⟩).continuousAt
  have hlp : ∀ (i : Fin (finrank ℂ V)) (k : Fin (finrank ℂ W)), ContinuousAt
      (chartCotangentSymbol (liftFstCotangentSymbol (fun x ξ ↦
        ((g₁ x * g₁ x : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W).coord k)
          (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x (finBasis ℂ V i)))))) e) p :=
    fun i k ↦ (continuousOn_chartCotangentSymbol_liftFstCotangentSymbol (M₂ := M₂) hm
      (mem_sectionHomogeneousCotangentSymbols_iff.1 hs t g₁ (hg₁.trans inter_subset_left) _ t' g₁
        (hg₁.trans inter_subset_right) _) he).continuousAt
      ((e.open_target.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  have hsum : ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ k : Fin (finrank ℂ W),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij *
          ((g (e.symm q.1) : ℂ) *
            (ℓ (ProjectiveTensor.mk (finBasis ℂ W k ⊗ₜ[ℂ]
              t₂'.continuousLinearMapAt ℂ (e.symm q.1).2
                (t₂.symm (e.symm q.1).2 (finBasis ℂ V₂ ij.2)))) *
            chartCotangentSymbol (liftFstCotangentSymbol (fun x ξ ↦
              ((g₁ x * g₁ x : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W).coord k)
                (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x (finBasis ℂ V ij.1)))))) e q))) p :=
    tendsto_finsetSum _ fun ij _ ↦ tendsto_finsetSum _ fun k _ ↦ continuousAt_const.mul
      (hgp.mul (((hhp ij.2 k).comp continuousAt_fst).mul (hlp ij.1 k)))
  refine hsum.congr ?_
  filter_upwards [((e.continuousAt_symm hp).comp continuousAt_fst).eventually
    (continuous_fst.continuousAt.eventually hg₁1)] with q hq
  simp only [chartCotangentSymbol_apply]
  exact (mul_apply_sectionLiftFstCotangentSymbol_eq_sum s t t₂ t' t₂' v ℓ hgT hq _).symm

/-- **The lift from the first factor is continuous.** Let `G` be a smooth complex vector bundle over
`M₂`. If `s` is a smooth homogeneous `Hom(E, F)`-valued symbol of positive degree `m` on `M₁`, the
readings `φ(x, y) ψ(x, y) ℓ(T'(s(x, ξ) ⊗ 1) (T⁻¹ v))` of its lift `s ⊗ 1` to `E ⊠ G → F ⊠ G`, in
trivializations `T` of `E ⊠ G` and `T'` of `F ⊠ G` through smooth cutoffs `φ`, `ψ` supported in
their base sets, are continuous in every chart of the maximal atlas of `M₁ × M₂`, on the chart
target times all frequencies. These are the readings of
`TauCeti.sectionHomogeneousCotangentSymbols`, with continuity in place of smoothness, which can
fail along the nonzero covectors with `ξ = 0`. -/
theorem continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol {m : ℝ} (hm : 0 < m)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m)
    (T : Trivialization (ProjectiveTensor ℂ V V₂)
      (π (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E G))) [MemTrivializationAtlas T]
    (φ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hφ : tsupport φ ⊆ T.baseSet)
    (v : ProjectiveTensor ℂ V V₂)
    (T' : Trivialization (ProjectiveTensor ℂ W V₂)
      (π (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F G))) [MemTrivializationAtlas T']
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hψ : tsupport ψ ⊆ T'.baseSet)
    (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)) :
    ContinuousOn (chartCotangentSymbol (fun p ζ ↦ ((ψ p * φ p : ℝ) : ℂ) *
        ℓ (T'.continuousLinearMapAt ℂ p (sectionLiftFstCotangentSymbol G s p ζ (T.symm p v)))) e)
      (e.target ×ˢ univ) := by
  refine continuousOn_chartCotangentSymbol_of_continuousAt T φ hφ v T' ψ hψ ℓ
    fun hg hgT p hp hpg ↦ ?_
  -- The trivializations of `E ⊠ G` and `F ⊠ G` are induced by those of the factors.
  obtain ⟨t, _, t₂, _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T
  obtain ⟨t', _, t₂', _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T'
  rw [Trivialization.baseSet_externalTensor, Trivialization.baseSet_externalTensor] at hgT
  exact continuousAt_sectionLiftFstCotangentSymbol hm hs t t₂ t' t₂' hg hgT v ℓ he hp hpg

end Fst

section Snd

variable [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n₁)]

omit [FiniteDimensional ℂ W₂] [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] in
/-- A coordinate change of `E` read in a chart `e` of the maximal atlas of `M₁ × M₂`: paired with a
fixed vector `w` of the second tensor factor and a functional `ℓ`, the map
`z ↦ ℓ(t'(t⁻¹ u) ⊗ w)` at the first component of `e⁻¹ z` is smooth at points `z` of the chart
target over the base sets of `t` and `t'`. -/
private theorem contDiffAt_tmul_continuousLinearMapAt_symm_fst
    (t t' : Trivialization V (π V E)) [MemTrivializationAtlas t] [MemTrivializationAtlas t']
    (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ) (u : V) (w : W₂)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {z : CoordinateSpace (n₁ + n₂)} (hz : z ∈ e.target)
    (hzt : (e.symm z).1 ∈ t.baseSet ∩ t'.baseSet) :
    ContDiffAt ℝ ∞ (fun z : CoordinateSpace (n₁ + n₂) ↦
      ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ (e.symm z).1
        (t.symm (e.symm z).1 u) ⊗ₜ[ℂ] w))) z :=
  (contDiffAt_continuousLinearMapAt_symm_comp t t' (ℓ.comp (LinearMap.toContinuousLinearMap
    ((ProjectiveTensor.linearEquiv ℂ V W₂).symm.toLinearMap ∘ₗ (TensorProduct.mk ℂ V W₂).flip w)))
    u (contMDiff_fst_prodEuclideanChartedSpace.contMDiffAt.comp _
      ((contMDiffOn_symm_of_mem_maximalAtlas he z hz).contMDiffAt (e.open_target.mem_nhds hz)))
    hzt).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp)

/-- The readings of the cut-off lift of `s` from the second factor, in trivializations induced by
those of the factors and through a cutoff `g` supported in their base sets, are smooth in every
chart of the maximal atlas of `M₁ × M₂` at the nonzero frequencies over the support of `g`. -/
private theorem contDiffWithinAt_sectionConicCutoffSndCotangentSymbol {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    (t₂' : Trivialization W₂ (π W₂ H)) [MemTrivializationAtlas t₂'] {g : M₁ × M₂ → ℝ}
    (hg : ContMDiff 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ) ∞ g)
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {p : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hp : p ∈ e.target ×ˢ {η | η ≠ 0}) (hpg : e.symm p.1 ∈ tsupport g) :
    ContDiffWithinAt ℝ ∞ (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ (e.symm q.1)
        (sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s (e.symm q.1)
          ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e (e.symm q.1)))
          ((t.externalTensor ℂ t₂).symm (e.symm q.1) v))))
      (e.target ×ˢ {η | η ≠ 0}) p := by
  obtain ⟨⟨hx₀t', hx₀t₂'⟩, hx₀t, hx₀t₂⟩ := hgT hpg
  -- A cutoff `g₂` equal to `1` near the second component of `e⁻¹ p`, inside the base sets.
  obtain ⟨g₂, hg₂, hg₂1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n₂)) (n := ∞)
    ((t₂.open_baseSet.inter t₂'.open_baseSet).mem_nhds ⟨hx₀t₂, hx₀t₂'⟩)
  have hsymm : ContMDiffAt 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞
      e.symm p.1 :=
    (contMDiffOn_symm_of_mem_maximalAtlas he p.1 hp.1).contMDiffAt (e.open_target.mem_nhds hp.1)
  -- The terms of the sum given by `mul_apply_sectionConicCutoffSndCotangentSymbol_eq_sum` are
  -- smooth near `p`: the cutoff `g`, the coordinate changes of `E`, and the cut-off lifts of the
  -- readings of `s`.
  have hgp : ContDiffAt ℝ ∞ (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ)) p :=
    (contMDiffAt_iff_contDiffAt.1 (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp _
      (hg.contMDiffAt.comp _ hsymm))).comp p contDiffAt_fst
  have hhp : ∀ (i : Fin (finrank ℂ V)) (l : Fin (finrank ℂ W₂)), ContDiffAt ℝ ∞
      (fun z : CoordinateSpace (n₁ + n₂) ↦
        ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ (e.symm z).1
          (t.symm (e.symm z).1 (finBasis ℂ V i)) ⊗ₜ[ℂ] finBasis ℂ W₂ l))) p.1 := fun i l ↦
    contDiffAt_tmul_continuousLinearMapAt_symm_fst t t' ℓ _ _ he hp.1 ⟨hx₀t, hx₀t'⟩
  have hlp : ∀ (j : Fin (finrank ℂ V₂)) (l : Fin (finrank ℂ W₂)), ContDiffAt ℝ ∞
      (chartCotangentSymbol (conicCutoffSndCotangentSymbol χ q₁ q₂ (fun y η ↦
        ((g₂ y * g₂ y : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W₂).coord l)
          (t₂'.continuousLinearMapAt ℂ y (s y η (t₂.symm y (finBasis ℂ V₂ j)))))) e) p :=
    fun j l ↦ ((mem_homogeneousCotangentSymbols_iff.1
      (conicCutoffSndCotangentSymbol_mem_homogeneousCotangentSymbols χ q₁ q₂ hk hq₁ hq₂ hq₁pos
        hq₂pos (mem_sectionHomogeneousCotangentSymbols_iff.1 hs t₂ g₂
          (hg₂.trans inter_subset_left) _ t₂' g₂ (hg₂.trans inter_subset_right) _))).2.2 e
        he).contDiffAt ((e.open_target.prod isOpen_ne).mem_nhds hp)
  refine (ContDiffAt.congr_of_eventuallyEq
    (ContDiffAt.sum (s := (Finset.univ : Finset (Fin (finrank ℂ V) × Fin (finrank ℂ V₂))))
      fun ij _ ↦ ContDiffAt.sum (s := (Finset.univ : Finset (Fin (finrank ℂ W₂)))) fun l _ ↦
        (contDiffAt_const (c := (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v
          ij)).mul (hgp.mul (((hhp ij.1 l).comp p contDiffAt_fst).mul (hlp ij.2 l)))) ?_
    ).contDiffWithinAt
  filter_upwards [((e.continuousAt_symm hp.1).comp continuousAt_fst).eventually
    (continuous_snd.continuousAt.eventually hg₂1)] with q hq
  simp only [chartCotangentSymbol_apply]
  exact mul_apply_sectionConicCutoffSndCotangentSymbol_eq_sum χ q₁ q₂ s t t₂ t' t₂' v ℓ hgT hq _

/-- **The cut-off lift from the second factor is a smooth homogeneous symbol.** Let `q₁` and `q₂` be
smooth positively homogeneous functions of a common degree `k > 0` on the cotangent bundles of
`M₁` and `M₂`, positive at nonzero covectors, and let `E` be a smooth complex vector bundle over
`M₁`. If `s` is a smooth homogeneous `Hom(G, H)`-valued symbol of degree `m` on `M₂`, then its
cut-off lift `((x, y), ζ) ↦ χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η))) 1 ⊗ s(y, η)` is a smooth
homogeneous `Hom(E ⊠ G, E ⊠ H)`-valued symbol of degree `m` on `M₁ × M₂`. -/
theorem sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols {k m : ℝ}
    (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s ∈
      sectionHomogeneousCotangentSymbols (n₁ + n₂) (ProjectiveTensor ℂ V V₂)
        (ExternalTensor ℂ E G) (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E H) m := by
  have hq₁0 : ∀ x, q₁ x 0 = 0 := fun x ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x)
  have hq₂0 : ∀ y, q₂ y 0 = 0 := fun y ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y)
  refine mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt (fun p ↦ ?_)
    (fun p ζ c hc ↦ ?_) fun T _ T' _ g hg hgT v ℓ e he p hp hpg ↦ ?_
  · exact sectionConicCutoffSndCotangentSymbol_apply_zero χ q₁ q₂ s hq₁0 hq₂0 p
  · exact sectionConicCutoffSndCotangentSymbol_smul χ q₁ q₂ hq₁ hq₂ hs p ζ hc
  -- The trivializations of `E ⊠ G` and `E ⊠ H` are induced by those of the factors.
  obtain ⟨t, _, t₂, _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T
  obtain ⟨t', _, t₂', _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T'
  rw [Trivialization.baseSet_externalTensor, Trivialization.baseSet_externalTensor] at hgT
  exact contDiffWithinAt_sectionConicCutoffSndCotangentSymbol χ q₁ q₂ hk hq₁ hq₂ hq₁pos hq₂pos hs
    t t₂ t' t₂' hg hgT v ℓ he hp hpg

/-- The readings of the lift of `s` from the second factor, in trivializations induced by those of
the factors and through a continuous cutoff `g` supported in their base sets, are continuous in
every chart of the maximal atlas of `M₁ × M₂` at the points over the support of `g`. -/
private theorem continuousAt_sectionLiftSndCotangentSymbol {m : ℝ} (hm : 0 < m)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    (t₂' : Trivialization W₂ (π W₂ H)) [MemTrivializationAtlas t₂']
    {g : M₁ × M₂ → ℝ} (hg : Continuous g)
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {p : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)} (hp : p.1 ∈ e.target)
    (hpg : e.symm p.1 ∈ tsupport g) :
    ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ (e.symm q.1)
        (sectionLiftSndCotangentSymbol E s (e.symm q.1)
          ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e (e.symm q.1)))
          ((t.externalTensor ℂ t₂).symm (e.symm q.1) v)))) p := by
  obtain ⟨⟨hx₀t', hx₀t₂'⟩, hx₀t, hx₀t₂⟩ := hgT hpg
  -- A cutoff `g₂` equal to `1` near the second component of `e⁻¹ p`, inside the base sets.
  obtain ⟨g₂, hg₂, hg₂1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n₂)) (n := ∞)
    ((t₂.open_baseSet.inter t₂'.open_baseSet).mem_nhds ⟨hx₀t₂, hx₀t₂'⟩)
  -- The terms of the sum given by `mul_apply_sectionLiftSndCotangentSymbol_eq_sum` are continuous
  -- at `p`: the cutoff, the coordinate changes of `E`, and the lifts of the readings of `s`.
  have hgp : ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ)) p :=
    (Complex.continuous_ofReal.continuousAt.comp (hg.continuousAt.comp
      (e.continuousAt_symm hp))).comp continuousAt_fst
  have hhp : ∀ (i : Fin (finrank ℂ V)) (l : Fin (finrank ℂ W₂)), ContinuousAt
      (fun z : CoordinateSpace (n₁ + n₂) ↦
        ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ (e.symm z).1
          (t.symm (e.symm z).1 (finBasis ℂ V i)) ⊗ₜ[ℂ] finBasis ℂ W₂ l))) p.1 := fun i l ↦
    (contDiffAt_tmul_continuousLinearMapAt_symm_fst t t' ℓ _ _ he hp ⟨hx₀t, hx₀t'⟩).continuousAt
  have hlp : ∀ (j : Fin (finrank ℂ V₂)) (l : Fin (finrank ℂ W₂)), ContinuousAt
      (chartCotangentSymbol (liftSndCotangentSymbol (fun y η ↦
        ((g₂ y * g₂ y : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W₂).coord l)
          (t₂'.continuousLinearMapAt ℂ y (s y η (t₂.symm y (finBasis ℂ V₂ j)))))) e) p :=
    fun j l ↦ (continuousOn_chartCotangentSymbol_liftSndCotangentSymbol (M₁ := M₁) hm
      (mem_sectionHomogeneousCotangentSymbols_iff.1 hs t₂ g₂ (hg₂.trans inter_subset_left) _ t₂'
        g₂ (hg₂.trans inter_subset_right) _) he).continuousAt
      ((e.open_target.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  have hsum : ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ l : Fin (finrank ℂ W₂),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij *
          ((g (e.symm q.1) : ℂ) *
            (ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ (e.symm q.1).1
              (t.symm (e.symm q.1).1 (finBasis ℂ V ij.1)) ⊗ₜ[ℂ] finBasis ℂ W₂ l)) *
            chartCotangentSymbol (liftSndCotangentSymbol (fun y η ↦
              ((g₂ y * g₂ y : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W₂).coord l)
                (t₂'.continuousLinearMapAt ℂ y (s y η (t₂.symm y (finBasis ℂ V₂ ij.2))))))
              e q))) p :=
    tendsto_finsetSum _ fun ij _ ↦ tendsto_finsetSum _ fun l _ ↦ continuousAt_const.mul
      (hgp.mul (((hhp ij.1 l).comp continuousAt_fst).mul (hlp ij.2 l)))
  refine hsum.congr ?_
  filter_upwards [((e.continuousAt_symm hp).comp continuousAt_fst).eventually
    (continuous_snd.continuousAt.eventually hg₂1)] with q hq
  simp only [chartCotangentSymbol_apply]
  exact (mul_apply_sectionLiftSndCotangentSymbol_eq_sum s t t₂ t' t₂' v ℓ hgT hq _).symm

/-- **The lift from the second factor is continuous.** Let `E` be a smooth complex vector bundle
over `M₁`. If `s` is a smooth homogeneous `Hom(G, H)`-valued symbol of positive degree `m` on
`M₂`, the readings `φ(x, y) ψ(x, y) ℓ(T'(1 ⊗ s(y, η)) (T⁻¹ v))` of its lift `1 ⊗ s` to
`E ⊠ G → E ⊠ H`, in trivializations `T` of `E ⊠ G` and `T'` of `E ⊠ H` through smooth cutoffs
`φ`, `ψ` supported in their base sets, are continuous in every chart of the maximal atlas of
`M₁ × M₂`, on the chart target times all frequencies. Smoothness can fail along the nonzero
covectors with `η = 0`. -/
theorem continuousOn_chartCotangentSymbol_sectionLiftSndCotangentSymbol {m : ℝ} (hm : 0 < m)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m)
    (T : Trivialization (ProjectiveTensor ℂ V V₂)
      (π (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E G))) [MemTrivializationAtlas T]
    (φ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hφ : tsupport φ ⊆ T.baseSet)
    (v : ProjectiveTensor ℂ V V₂)
    (T' : Trivialization (ProjectiveTensor ℂ V W₂)
      (π (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E H))) [MemTrivializationAtlas T']
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hψ : tsupport ψ ⊆ T'.baseSet)
    (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)) :
    ContinuousOn (chartCotangentSymbol (fun p ζ ↦ ((ψ p * φ p : ℝ) : ℂ) *
        ℓ (T'.continuousLinearMapAt ℂ p (sectionLiftSndCotangentSymbol E s p ζ (T.symm p v)))) e)
      (e.target ×ˢ univ) := by
  refine continuousOn_chartCotangentSymbol_of_continuousAt T φ hφ v T' ψ hψ ℓ
    fun hg hgT p hp hpg ↦ ?_
  -- The trivializations of `E ⊠ G` and `E ⊠ H` are induced by those of the factors.
  obtain ⟨t, _, t₂, _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T
  obtain ⟨t', _, t₂', _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T'
  rw [Trivialization.baseSet_externalTensor, Trivialization.baseSet_externalTensor] at hgT
  exact continuousAt_sectionLiftSndCotangentSymbol hm hs t t₂ t' t₂' hg hgT v ℓ he hp hpg

end Snd

end TauCeti
