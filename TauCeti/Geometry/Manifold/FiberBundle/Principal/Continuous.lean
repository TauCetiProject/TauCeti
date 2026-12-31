/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equivariant
public import TauCeti.Topology.FiberBundle.Principal.Equiv

/-!
# Topological principal bundles as `C^0` principal bundles

Every fibre bundle over a charted space is a `C^0` fibre bundle
(`TauCeti.ContMDiffFiberBundle.zero`). For principal bundles, equivariant
isomorphisms which are `C^0` for the charts through the fibre are the same as equivalences of
topological principal bundles (`TauCeti.PrincipalBundle.Equiv`). Results about `C^n` principal
bundles that hold for every regularity `n`, such as the classification by nonabelian Čech `H¹`,
therefore apply to topological principal bundles by taking `n = 0`.

## Main results

* `TauCeti.PrincipalBundle.Equiv.ofContMDiff`: a `C^n` equivariant isomorphism of principal bundles
  is an equivalence of topological principal bundles.
* `TauCeti.PrincipalBundle.Equiv.contMDiff_fiberwiseMap_symm`,
  `TauCeti.PrincipalBundle.Equiv.contMDiff_fiberwiseMap_trans`: inverses and composites of `C^n`
  equivalences of principal bundles are `C^n`.
* `TauCeti.PrincipalBundle.nonempty_equiv_iff_exists_contMDiff_zero`: two principal bundles are
  equivalent exactly when there is a `C^0` equivariant isomorphism between them.
-/

public section

open Bundle MulOpposite
open TauCeti.ManifoldTotalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners 𝕜 EB HB) {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

namespace PrincipalBundle

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  (IG : ModelWithCorners 𝕜 EG HG) {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P Q : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

variable {IB IG} in
/-- **An equivariant isomorphism of principal bundles which is `C^n` for the charts through the
fibre is an equivalence of topological principal bundles.** -/
noncomputable def Equiv.ofContMDiff {n : ℕ∞ω} [LieGroup IG n G] (φ : ∀ b, P b ≃ Q b)
    (hφ : ∀ b (g : G) (p : P b), φ b (op g • p) = op g • φ b p)
    (h : ContMDiff (IB.prod IG) (IB.prod IG) n (fiberwiseMap (F := G) (F' := G) fun b ↦ φ b)) :
    PrincipalBundle.Equiv G P Q where
  toEquiv := φ
  continuous_toFun := continuous_fiberwiseMap_iff.1 h.continuous
  continuous_invFun :=
    continuous_fiberwiseMap_iff.1 (contMDiff_symm_of_equivariant φ hφ h).continuous
  map_smul b p g := hφ b g p

variable {IB IG} in
/-- The fibrewise equivalences of `ofContMDiff φ` are `φ`. -/
@[simp]
theorem Equiv.ofContMDiff_toEquiv {n : ℕ∞ω} [LieGroup IG n G] (φ : ∀ b, P b ≃ Q b)
    (hφ : ∀ b (g : G) (p : P b), φ b (op g • p) = op g • φ b p)
    (h : ContMDiff (IB.prod IG) (IB.prod IG) n (fiberwiseMap (F := G) (F' := G) fun b ↦ φ b)) :
    (Equiv.ofContMDiff φ hφ h).toEquiv = φ :=
  (rfl)

variable {IB IG} in
/-- **The inverse of a `C^n` equivalence of principal bundles is `C^n`.** -/
theorem Equiv.contMDiff_fiberwiseMap_symm {n : ℕ∞ω} [LieGroup IG n G]
    (φ : PrincipalBundle.Equiv G P Q)
    (hφ : ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) fun b ↦ φ.toEquiv b)) :
    ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) fun b ↦ φ.symm.toEquiv b) :=
  contMDiff_symm_of_equivariant (fun b ↦ φ.toEquiv b) (fun b g p ↦ φ.map_smul b p g) hφ

variable {IB IG} in
omit [PrincipalBundle G P] in
/-- The identity equivalence of a principal bundle is `C^n`. -/
theorem Equiv.contMDiff_fiberwiseMap_refl {n : ℕ∞ω} :
    ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) fun b ↦ (Equiv.refl G P).toEquiv b) :=
  ManifoldTotalSpace.contMDiff_fiberwiseMap_refl

variable {IB IG} in
omit [PrincipalBundle G P] [PrincipalBundle G Q] in
/-- The composite of two `C^n` equivalences of principal bundles is `C^n`. -/
theorem Equiv.contMDiff_fiberwiseMap_trans {n : ℕ∞ω}
    {R : B → Type*} [TopologicalSpace (TotalSpace G R)] [∀ b, TopologicalSpace (R b)]
    [FiberBundle G R] [∀ b, MulAction Gᵐᵒᵖ (R b)]
    (φ : PrincipalBundle.Equiv G P Q) (ψ : PrincipalBundle.Equiv G Q R)
    (hφ : ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) fun b ↦ φ.toEquiv b))
    (hψ : ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) fun b ↦ ψ.toEquiv b)) :
    ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) fun b ↦ (φ.trans ψ).toEquiv b) :=
  hψ.fiberwiseMap_comp hφ

/-- **Equivalences of topological principal bundles are the `C^0` equivariant isomorphisms.** Two
principal bundles are equivalent exactly when there is an equivariant isomorphism over the base
between them which is `C^0` for the charts through the fibre. -/
theorem nonempty_equiv_iff_exists_contMDiff_zero [IsTopologicalGroup G] :
    Nonempty (PrincipalBundle.Equiv G P Q) ↔
      ∃ φ : ∀ b, P b ≃ Q b, (∀ b (g : G) (p : P b), φ b (op g • p) = op g • φ b p) ∧
        ContMDiff (IB.prod IG) (IB.prod IG) 0
          (fiberwiseMap (F := G) (F' := G) fun b ↦ φ b) :=
  ⟨fun ⟨ψ⟩ ↦ ⟨ψ.toEquiv, fun b g p ↦ ψ.map_smul b p g,
      contMDiff_zero_fiberwiseMap_iff.2 ψ.continuous_toFun⟩,
    fun ⟨φ, hφ, h⟩ ↦ ⟨.ofContMDiff φ hφ h⟩⟩

end PrincipalBundle

end TauCeti
