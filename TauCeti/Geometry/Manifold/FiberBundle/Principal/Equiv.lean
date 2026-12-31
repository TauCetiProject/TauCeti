/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Prod
public import TauCeti.Topology.FiberBundle.Principal.Tensor
import TauCeti.Geometry.Manifold.FiberBundle.Principal.SmoothOfComp

/-!
# Smoothness of canonical maps and equivalences of principal bundles

An equivalence `ψ : P ≃ P'` of principal bundles (`TauCeti.PrincipalBundle.Equiv`) is a continuous
fibrewise equivariant bijection. It is `C^n` when the induced map of the charted total spaces,
`TauCeti.ManifoldTotalSpace.fiberwiseMap fun b ↦ ψ.toEquiv b`, is; the inverse is then `C^n` too
(`TauCeti.PrincipalBundle.contMDiff_symm_of_equivariant`). This file shows that fibre
products preserve `C^n` equivalences, that the canonical maps to extensions, tensor products and
inverses are `C^n`, and that the canonical equivalence `P ⊗ (P ⊗ Q⁻¹)⁻¹ ≃ Q` for a commutative
structure group is `C^n`.

## Main results

* `TauCeti.PrincipalBundle.Equiv.contMDiff_fiberwiseMap_fiberProd`: the equivalence
  `(p, q) ↦ (φ p, ψ q)` of fibre products is `C^n` when `φ` and `ψ` are.
* `TauCeti.PrincipalBundle.Extend.contMDiff_fiberwiseMap_inl`: the canonical map `p ↦ [p, 1]` to
  the extension along a `C^n` homomorphism is `C^n`.
* `TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_tensorMk`,
  `TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_inverseInl`: the canonical maps `(q, r) ↦ q ⊗ r`
  and `q ↦ [q, 1]` to the tensor product and the inverse are `C^n`.
* `TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_tensorInverseTensorInverseEquiv`: for a
  commutative structure group, `P ⊗ (P ⊗ Q⁻¹)⁻¹ ≃ Q` is `C^n`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §10.
-/

public section

open Bundle Manifold MulOpposite
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {n : ℕ∞ω} {𝕜 B G H : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners 𝕜 EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {P P' : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace (TotalSpace G P')] [∀ b, TopologicalSpace (P' b)] [FiberBundle G P']
  [∀ b, MulAction Gᵐᵒᵖ (P' b)]

section Inl

variable [PrincipalBundle G P] [ContinuousMul H] [ContMDiffMul IH n H]

/-- The canonical map `p ↦ [p, 1]` to the extension along a `C^n` homomorphism, as a map of the
fibres, is `C^n`. This is `TauCeti.PrincipalBundle.Extend.contMDiff_inl` for `fiberwiseMap`. -/
theorem Extend.contMDiff_fiberwiseMap_inl {ρ : G →* H} (hρ : Continuous ρ)
    (hρ' : ContMDiff IG IH n ρ) :
    ContMDiff (IB.prod IG) (IB.prod IH) n
      (fiberwiseMap (F := G) (F' := H) fun b (p : P b) ↦ Extend.inl ρ hρ p) := by
  rw [ManifoldTotalSpace.fiberwiseMap_eq]
  exact Extend.contMDiff_inl hρ hρ'

end Inl

namespace Equiv

/-- **Fibre products of `C^n` equivalences are `C^n`**: the equivalence `(p, q) ↦ (φ p, ψ q)` is
`C^n` when `φ` and `ψ` are. -/
theorem contMDiff_fiberwiseMap_fiberProd {Q Q' : B → Type*}
    [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]
    [∀ b, MulAction Hᵐᵒᵖ (Q b)]
    [TopologicalSpace (TotalSpace H Q')] [∀ b, TopologicalSpace (Q' b)] [FiberBundle H Q']
    [∀ b, MulAction Hᵐᵒᵖ (Q' b)]
    {φ : Equiv G P P'} {ψ : Equiv H Q Q'}
    (hφ : ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) fun b ↦ φ.toEquiv b))
    (hψ : ContMDiff (IB.prod IH) (IB.prod IH) n
      (fiberwiseMap (F := H) (F' := H) fun b ↦ ψ.toEquiv b)) :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod (IG.prod IH)) n
      (fiberwiseMap (F := G × H) (F' := G × H) fun b ↦ (φ.fiberProd ψ).toEquiv b) :=
  FiberProd.contMDiff_fiberwiseMap_mk_iff.2
    ⟨hφ.fiberwiseMap_comp FiberProd.contMDiff_fiberwiseMap_fst,
      hψ.fiberwiseMap_comp FiberProd.contMDiff_fiberwiseMap_snd⟩

end Equiv

/-! ### Tensor products and inverses -/

section Tensor

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [ChartedSpace HG A] [LieGroup IG n A] {Q R : B → Type*}
  [TopologicalSpace (TotalSpace A Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle A Q]
  [∀ b, MulAction Aᵐᵒᵖ (Q b)] [PrincipalBundle A Q]
  [TopologicalSpace (TotalSpace A R)] [∀ b, TopologicalSpace (R b)] [FiberBundle A R]
  [∀ b, MulAction Aᵐᵒᵖ (R b)] [PrincipalBundle A R]

/-- The map `(q, r) ↦ q ⊗ r` from the fibre product to the tensor product is `C^n`. -/
theorem contMDiff_fiberwiseMap_tensorMk :
    ContMDiff (IB.prod (IG.prod IG)) (IB.prod IG) n
      (fiberwiseMap (F := A × A) (F' := A)
        fun b (z : FiberProd Q R b) ↦ Tensor.mk A z.fst z.snd) := by
  simp only [Tensor.mk_def]
  exact Extend.contMDiff_fiberwiseMap_inl (P := FiberProd Q R) _ (contMDiff_mul IG n)

/-- The map `q ↦ [q, 1]` to the inverse bundle is `C^n`. -/
theorem contMDiff_fiberwiseMap_inverseInl :
    ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := A) (F' := A) fun b (q : Q b) ↦
        Extend.inl (ContinuousMonoidHom.inv A : A →* A)
          (map_continuous (ContinuousMonoidHom.inv A)) q) :=
  Extend.contMDiff_fiberwiseMap_inl _ (contMDiff_inv IG n)

/-- **The equivalence `Q ⊗ (Q ⊗ R⁻¹)⁻¹ ≃ R` is `C^n`** for principal bundles with commutative Lie
structure group. -/
theorem contMDiff_fiberwiseMap_tensorInverseTensorInverseEquiv :
    ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := A) (F' := A) fun b ↦
        (tensorInverseTensorInverseEquiv (G := A) Q R).toEquiv b) := by
  -- The equivalence sends the image of the `C^n` map `(q, r) ↦ q ⊗ [q ⊗ [r, 1], 1]` to `r`.
  have hfst := FiberProd.contMDiff_fiberwiseMap_fst (n := n) (IB := IB) (IG := IG) (IH := IG)
    (G := A) (H := A) (P := Q) (Q := R)
  have hsnd := FiberProd.contMDiff_fiberwiseMap_snd (n := n) (IB := IB) (IG := IG) (IH := IG)
    (G := A) (H := A) (P := Q) (Q := R)
  have hinner := contMDiff_fiberwiseMap_tensorMk.fiberwiseMap_comp
    (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
      ⟨hfst, contMDiff_fiberwiseMap_inverseInl.fiberwiseMap_comp hsnd⟩)
  have houter := contMDiff_fiberwiseMap_tensorMk.fiberwiseMap_comp
    (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
      ⟨hfst, contMDiff_fiberwiseMap_inverseInl.fiberwiseMap_comp hinner⟩)
  refine contMDiff_fiberwiseMap_of_comp contMDiff_id
    (fun b q g ↦ (tensorInverseTensorInverseEquiv Q R).map_smul b q g) houter ?_
  convert hsnd using 2
  funext b z
  exact tensorInverseTensorInverseEquiv_toEquiv_tensorMk z.fst z.snd

end Tensor

end TauCeti.PrincipalBundle
