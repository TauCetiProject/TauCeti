/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Prod
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Core
public import TauCeti.RepresentationTheory.Continuous.GraphSpace
public import TauCeti.RepresentationTheory.Continuous.HermitianDilation
public import TauCeti.RepresentationTheory.Continuous.TensorProduct.Completion
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Equivariance of the graded tensor sum

Let `π` and `ρ` be continuous representations of monoids `G` and `H` on Hilbert spaces `E` and
`F`, and let `A` and `B` be self-adjoint operators on `E` and `F`, with Hilbert bases of
eigenvectors, commuting with `π` and `ρ`. Let `Γ` be a grading of `E` commuting with `π` and only
connecting eigenvectors of `A` with opposite eigenvalues. Then the graded tensor sum

`D = A ⊗ 1 + Γ ⊗ B`

on `E ⊗̂ F` (`HilbertBasis.gradedTensorSum`) commutes with the external tensor product
representation `π ⊠̂ ρ` of `G × H` (`ContRepresentation.externalTensorCompletion`):
`HilbertBasis.isEquivariant_gradedTensorSum`. Indeed, on a pure tensor of vectors of the domains

`D ((π g ⊗ ρ h) (x ⊗ y)) = A (π g x) ⊗ ρ h y + Γ (π g x) ⊗ B (ρ h y) = (π g ⊗ ρ h) (D (x ⊗ y))`,

and these pure tensors span a core of `D` (`HilbertBasis.hasCore_gradedTensorSum`), so the closed
operator `D` is equivariant (`LinearPMap.IsEquivariant.of_hasCore`).

The total grading `Γ ⊗ Γ'`, for a grading `Γ'` of `F` commuting with `ρ`, commutes with `π ⊠̂ ρ`
(`ContRepresentation.commute_mapLCompletion_externalTensorCompletion`). So the even-to-odd block
`D⁺` of `D` for the total grading is an intertwining map of `G × H`-representations
(`LinearPMap.evenToOddIntertwiningMap`). For the Hermitian dilations `D_P` and `D_Q` of equivariant
elliptic operators `P` and `Q` (`LinearPMap.IsEquivariant.hermitianDilation`), this is the
operator `D_P ⊗ 1 + Γ ⊗ D_Q` by which Atiyah and Singer form the external product of a
`G`-equivariant and an `H`-equivariant elliptic operator, equivariant for `G × H`.

## Main results

* `HilbertBasis.isEquivariant_gradedTensorSum`: the graded tensor sum `A ⊗ 1 + Γ ⊗ B` commutes
  with `π ⊠̂ ρ`.
* `HilbertBasis.isEquivariant_gradedTensorSum_of_hermitianDilation`: in particular, the graded
  tensor sum `D_A ⊗ 1 + Γ ⊗ D_B` of the Hermitian dilations of equivariant closed operators
  commutes with `(π₀ ⊕ π₁) ⊠̂ (ρ₀ ⊕ ρ₁)`.
* `ContRepresentation.commute_mapLCompletion_withLpProdMap_id_neg_externalTensorCompletion`: the
  total grading `Γ ⊗ Γ`, for `Γ = 1 ⊕ -1`, commutes with `(π₀ ⊕ π₁) ⊠̂ (ρ₀ ⊕ ρ₁)`.
* `ContRepresentation.continuous_externalTensorCompletion_withLpProd_apply`: for strongly
  continuous unitary representations, `(π₀ ⊕ π₁) ⊠̂ (ρ₀ ⊕ ρ₁)` is strongly continuous.
* `ContRepresentation.evenOddIsometryCompletion_externalTensorCompletion_withLpProd_apply`: the
  splitting into even and odd parts carries `(π₀ ⊕ π₁) ⊠̂ (ρ₀ ⊕ ρ₁)` to
  `(π₀ ⊠̂ ρ₀ ⊕ π₁ ⊠̂ ρ₁) ⊕ (π₁ ⊠̂ ρ₀ ⊕ π₀ ⊠̂ ρ₁)`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9, for the product of a `G`-equivariant and an `H`-equivariant elliptic operator,
  equivariant for `G × H`.
-/

public section

open LinearPMap TensorProduct UniformSpace
open scoped InnerProductSpace

variable {ι κ 𝕜 G H E F : Type*} [RCLike 𝕜] [Monoid G] [Monoid H] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 H F} {Γ : E →L[𝕜] E}

namespace HilbertBasis

variable [CompleteSpace E] [CompleteSpace F] {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F}
  {lam : ι → ℝ} {mu : κ → ℝ} {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}

/-- **The graded tensor sum of equivariant operators is equivariant.** Let `A` and `B` be
self-adjoint operators with Hilbert bases `b` and `c` of eigenvectors, with real eigenvalues,
commuting with representations `π` of `G` and `ρ` of `H`, and let `Γ` be a grading commuting with
`π` which only connects `b i` to basis vectors `b k` with `λ k = -λ i`. Then the graded tensor sum
`D = A ⊗ 1 + Γ ⊗ B` commutes with the external tensor product representation `π ⊠̂ ρ` of
`G × H`. -/
theorem isEquivariant_gradedTensorSum (hA : IsSelfAdjoint A)
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hB : IsSelfAdjoint B) (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1) (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hAπ : A.IsEquivariant π π) (hBρ : B.IsEquivariant ρ ρ) (hΓπ : ∀ g, Commute Γ (π g)) :
    (b.gradedTensorSum c lam mu Γ).IsEquivariant (π.externalTensorCompletion ρ)
      (π.externalTensorCompletion ρ) := by
  set D := b.gradedTensorSum c lam mu Γ
  -- The pure tensors of vectors of the domains of `A` and `B` span a core of `D`.
  have hcore := hasCore_gradedTensorSum (c := c) (mu := mu) hA.isFormalAdjoint hb
    hB.isFormalAdjoint hc hΓ hΓ2 hΓb hA.isClosed.hasCore_domain hB.isClosed.hasCore_domain
  have hgraph (x : A.domain) (y : B.domain) :=
    coe_tmul_mem_graph_gradedTensorSum_of_isFormalAdjoint (Γ := Γ) (lam := lam) (mu := mu)
      hA.isFormalAdjoint hb hB.isFormalAdjoint hc x y
  refine IsEquivariant.of_hasCore hcore (IsEquivariant.of_domain_eq_span
    (by rw [domRestrict_domain, inf_eq_left.2 hcore.le_domain]) ?_)
  rintro g _ ⟨x, hx, y, hy, rfl⟩ v hv
  -- `v = D (x ⊗ y) = A x ⊗ y + Γ x ⊗ B y`.
  obtain rfl := D.mem_graph_snd_inj (le_graph_of_le domRestrict_le hv) (hgraph ⟨x, hx⟩ ⟨y, hy⟩) rfl
  have hx' := hAπ.apply_mem_domain g.1 ⟨x, hx⟩
  have hy' := hBρ.apply_mem_domain g.2 ⟨y, hy⟩
  have hk := hgraph ⟨_, hx'⟩ ⟨_, hy'⟩
  -- The image `π g x ⊗ ρ h y` is again a pure tensor of the core, with image under `D` the image
  -- of `D (x ⊗ y)`.
  have hu : π.externalTensorCompletion ρ g ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) =
      ((π g.1 x ⊗ₜ[𝕜] ρ g.2 y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) :=
    ContRepresentation.externalTensorCompletion_apply_coe_tmul g x y
  have hw : π.externalTensorCompletion ρ g
      ((A ⟨x, hx⟩ ⊗ₜ[𝕜] y + Γ x ⊗ₜ[𝕜] B ⟨y, hy⟩ : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) =
      ((A ⟨_, hx'⟩ ⊗ₜ[𝕜] ρ g.2 y + Γ (π g.1 x) ⊗ₜ[𝕜] B ⟨_, hy'⟩ : E ⊗[𝕜] F) :
        Completion (E ⊗[𝕜] F)) := by
    have hΓx : π g.1 (Γ x) = Γ (π g.1 x) := congr($((hΓπ g.1).eq) x).symm
    rw [Completion.coe_add, Completion.coe_add, _root_.map_add,
      ContRepresentation.externalTensorCompletion_apply_coe_tmul,
      ContRepresentation.externalTensorCompletion_apply_coe_tmul, ← hAπ.map_apply,
      ← hBρ.map_apply, hΓx]
  rw [hu, hw]
  have hdom := mem_domain_of_mem_graph hk
  refine (mem_graph_iff _).2 ⟨⟨_, Submodule.mem_inf.2
    ⟨Submodule.subset_span ⟨_, hx', _, hy', rfl⟩, hdom⟩⟩, rfl, ?_⟩
  exact (domRestrict_apply rfl).trans ((image_iff hdom).2 hk).symm

/-! ### Hermitian dilations -/

section HermitianDilation

variable {ι κ 𝕜 G H V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜] [Group G] [Group H]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]
  {π₀ : ContRepresentation 𝕜 G V₀} {π₁ : ContRepresentation 𝕜 G V₁}
  {ρ₀ : ContRepresentation 𝕜 H W₀} {ρ₁ : ContRepresentation 𝕜 H W₁}
  {A : V₀ →ₗ.[𝕜] V₁} {B : W₀ →ₗ.[𝕜] W₁} {lam : ι → ℝ} {mu : κ → ℝ}
  {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))} {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))}

/-- **The graded tensor sum of two equivariant Hermitian dilations is equivariant.** If `A` and `B`
commute with unitary representations `π₀, π₁` of `G` and `ρ₀, ρ₁` of `H`, then
`D = D_A ⊗ 1 + Γ ⊗ D_B` commutes with `(π₀ ⊕ π₁) ⊠̂ (ρ₀ ⊕ ρ₁)`. -/
theorem isEquivariant_gradedTensorSum_of_hermitianDilation (hA : A.IsClosed)
    (hAd : Dense (A.domain : Set V₀)) (hB : B.IsClosed) (hBd : Dense (B.domain : Set W₀))
    (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
      A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hc : ∀ j, ∃ hj : c j ∈ B.hermitianDilation.domain,
      B.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hAπ : A.IsEquivariant π₀ π₁) (hBρ : B.IsEquivariant ρ₀ ρ₁) (hπ₀u : π₀.IsUnitary)
    (hπ₁u : π₁.IsUnitary) (hρ₀u : ρ₀.IsUnitary) (hρ₁u : ρ₁.IsUnitary) :
    (b.gradedTensorSum c lam mu
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
          (-ContinuousLinearMap.id 𝕜 V₁))).IsEquivariant
      ((π₀.withLpProd 2 π₁).externalTensorCompletion (ρ₀.withLpProd 2 ρ₁))
      ((π₀.withLpProd 2 π₁).externalTensorCompletion (ρ₀.withLpProd 2 ρ₁)) :=
  isEquivariant_gradedTensorSum (isSelfAdjoint_hermitianDilation hA hAd) hb
    (isSelfAdjoint_hermitianDilation hB hBd) hc
    ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
    (hAπ.hermitianDilation hAd hπ₀u hπ₁u) (hBρ.hermitianDilation hBd hρ₀u hρ₁u)
    (ContRepresentation.commute_withLpProdMap_id_neg_withLpProd π₀ π₁)

end HermitianDilation

end HilbertBasis

namespace ContRepresentation

variable {𝕜 G H V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜] [Monoid G] [Monoid H]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁]

variable (π₀ : ContRepresentation 𝕜 G V₀) (π₁ : ContRepresentation 𝕜 G V₁)
  (ρ₀ : ContRepresentation 𝕜 H W₀) (ρ₁ : ContRepresentation 𝕜 H W₁) in
/-- **The total grading commutes with the external tensor product of direct sums.** The total
grading `Γ ⊗ Γ`, for the gradings `Γ = 1 ⊕ -1` of `V₀ ⊕ V₁` and `W₀ ⊕ W₁`, commutes with the action
of `G × H` by `(π₀ ⊕ π₁) ⊠̂ (ρ₀ ⊕ ρ₁)`. -/
theorem commute_mapLCompletion_withLpProdMap_id_neg_externalTensorCompletion (g : G × H) :
    Commute
      (mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
        ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)))
      ((π₀.withLpProd 2 π₁).externalTensorCompletion (ρ₀.withLpProd 2 ρ₁) g) :=
  commute_mapLCompletion_externalTensorCompletion (commute_withLpProdMap_id_neg_withLpProd π₀ π₁)
    (commute_withLpProdMap_id_neg_withLpProd ρ₀ ρ₁) g

variable (π₀ : ContRepresentation 𝕜 G V₀) (π₁ : ContRepresentation 𝕜 G V₁)
  (ρ₀ : ContRepresentation 𝕜 H W₀) (ρ₁ : ContRepresentation 𝕜 H W₁) in
/-- **The splitting into even and odd parts is equivariant.** The splitting of
`(V₀ ⊕ V₁) ⊗̂ (W₀ ⊕ W₁)` into `((V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁)) ⊕ ((V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁))`
(`TensorProduct.evenOddIsometryCompletion`) carries `(π₀ ⊕ π₁) ⊠̂ (ρ₀ ⊕ ρ₁)` to
`(π₀ ⊠̂ ρ₀ ⊕ π₁ ⊠̂ ρ₁) ⊕ (π₁ ⊠̂ ρ₀ ⊕ π₀ ⊠̂ ρ₁)`. -/
theorem evenOddIsometryCompletion_externalTensorCompletion_withLpProd_apply (g : G × H)
    (z : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) :
    evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁
        ((π₀.withLpProd 2 π₁).externalTensorCompletion (ρ₀.withLpProd 2 ρ₁) g z) =
      WithLp.toLp 2
        (((π₀.externalTensorCompletion ρ₀).withLpProd 2 (π₁.externalTensorCompletion ρ₁)) g
          (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ z).fst,
        ((π₁.externalTensorCompletion ρ₀).withLpProd 2 (π₀.externalTensorCompletion ρ₁)) g
          (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ z).snd) := by
  rw [externalTensorCompletion_apply, withLpProd_apply_eq_withLpProdMap,
    withLpProd_apply_eq_withLpProdMap, evenOddIsometryCompletion_mapLCompletion_withLpProdMap]
  simp [ContinuousLinearMap.withLpProdMap_apply]

variable {π₀ : ContRepresentation 𝕜 G V₀} {π₁ : ContRepresentation 𝕜 G V₁}
  {ρ₀ : ContRepresentation 𝕜 H W₀} {ρ₁ : ContRepresentation 𝕜 H W₁}

/-- **The external tensor product of direct sums of unitary representations is strongly
continuous.** If `π₀, π₁` and `ρ₀, ρ₁` are strongly continuous unitary representations, then so is
`(π₀ ⊕ π₁) ⊠̂ (ρ₀ ⊕ ρ₁)`. This is `ContRepresentation.continuous_externalTensorCompletion_apply`
for direct sums, with the uniform bounds given by unitarity. -/
theorem continuous_externalTensorCompletion_withLpProd_apply [TopologicalSpace G]
    [TopologicalSpace H] (hπ₀ : ∀ v, Continuous fun g ↦ π₀ g v)
    (hπ₁ : ∀ v, Continuous fun g ↦ π₁ g v) (hρ₀ : ∀ w, Continuous fun h ↦ ρ₀ h w)
    (hρ₁ : ∀ w, Continuous fun h ↦ ρ₁ h w) (hπ₀u : π₀.IsUnitary) (hπ₁u : π₁.IsUnitary)
    (hρ₀u : ρ₀.IsUnitary) (hρ₁u : ρ₁.IsUnitary)
    (u : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) :
    Continuous fun p ↦ (π₀.withLpProd 2 π₁).externalTensorCompletion (ρ₀.withLpProd 2 ρ₁) p u :=
  continuous_externalTensorCompletion_apply (continuous_withLpProd_apply hπ₀ hπ₁)
    (continuous_withLpProd_apply hρ₀ hρ₁) (hπ₀u.withLpProd hπ₁u).exists_norm_le
    (hρ₀u.withLpProd hρ₁u).exists_norm_le u

end ContRepresentation
