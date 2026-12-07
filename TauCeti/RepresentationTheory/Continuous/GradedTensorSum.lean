/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Core
public import TauCeti.RepresentationTheory.Continuous.GraphSpace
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

* `ContRepresentation.commute_mapLCompletion_externalTensorCompletion`: `Γ ⊗ Γ'` commutes with
  `π ⊠̂ ρ` when `Γ` and `Γ'` commute with `π` and `ρ`.
* `HilbertBasis.isEquivariant_gradedTensorSum`: the graded tensor sum `A ⊗ 1 + Γ ⊗ B` commutes
  with `π ⊠̂ ρ`.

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

namespace ContRepresentation

/-- **The total grading commutes with the external tensor product.** If `Γ` commutes with every
`π g` and `Γ'` with every `ρ h`, then `Γ ⊗ Γ'` commutes with every `π g ⊗ ρ h`. -/
theorem commute_mapLCompletion_externalTensorCompletion {Γ' : F →L[𝕜] F}
    (hΓ : ∀ g, Commute Γ (π g)) (hΓ' : ∀ h, Commute Γ' (ρ h)) (g : G × H) :
    Commute (mapLCompletion Γ Γ') (π.externalTensorCompletion ρ g) := by
  rw [externalTensorCompletion_apply, Commute, SemiconjBy, ← mapLCompletion_mul,
    ← mapLCompletion_mul, (hΓ g.1).eq, (hΓ' g.2).eq]

end ContRepresentation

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

end HilbertBasis
