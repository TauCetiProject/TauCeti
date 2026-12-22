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
(`TauCeti.contMDiffFiberBundle_zero`), because its coordinate changes are continuous. For principal
bundles, equivariant isomorphisms which are `C^0` for the charts through the fibre are the same as
equivalences of topological principal bundles (`TauCeti.PrincipalBundle.Equiv`). Results about `C^n`
principal bundles that hold for every regularity `n`, such as the classification by nonabelian Čech
`H¹`, therefore apply to topological principal bundles by taking `n = 0`.

## Main results

* `TauCeti.contMDiffFiberBundle_zero`: every fibre bundle is `C^0`.
* `TauCeti.PrincipalBundle.Equiv.ofContMDiff`: a `C^n` equivariant isomorphism of principal bundles
  is an equivalence of topological principal bundles.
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

/-- **Every fibre bundle is a `C^0` fibre bundle**: its coordinate changes are continuous. -/
theorem contMDiffFiberBundle_zero {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF]
    {HF : Type*} [TopologicalSpace HF] (IF : ModelWithCorners 𝕜 EF HF)
    (F : Type*) [TopologicalSpace F] [ChartedSpace HF F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] :
    ContMDiffFiberBundle 0 F E IB IF where
  contMDiffOn_coordChange e e' _ _ := contMDiffOn_zero_iff.2 <| by
    have h : ContinuousOn (fun p : B × F ↦ e' (e.toOpenPartialHomeomorph.symm p))
        ((e.baseSet ∩ e'.baseSet) ×ˢ Set.univ) :=
      e'.continuousOn.comp (e.toOpenPartialHomeomorph.continuousOn_symm.mono fun p hp ↦
          e.mem_target.2 hp.1.1)
        fun p hp ↦ e'.mem_source.2 (by rw [e.proj_symm_apply' hp.1.1]; exact hp.1.2)
    refine (continuous_snd.comp_continuousOn h).congr fun p hp ↦ ?_
    rw [Function.comp_apply, ← e.mk_coordChange e' hp.1.1 hp.1.2]

namespace PrincipalBundle

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  (IG : ModelWithCorners 𝕜 EG HG) {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P Q : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

variable {IB IG} in
omit [Group G] [PrincipalBundle G P] [PrincipalBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] in
/-- A fibrewise map which is `C^n` for the charts through the fibre is continuous. -/
private theorem continuous_totalSpace_of_contMDiff {n : ℕ∞ω} {φ : ∀ b, P b → Q b}
    (h : ContMDiff (IB.prod IG) (IB.prod IG) n (fiberwiseMap (F := G) (F' := G) φ)) :
    Continuous fun p : TotalSpace G P ↦ (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace G Q) :=
  ((homeomorph G Q).symm.continuous.comp (h.continuous.comp (homeomorph G P).continuous)).congr
    fun p ↦ by
      rw [Function.comp_apply, Function.comp_apply, fiberwiseMap_homeomorph,
        Homeomorph.symm_apply_apply]

variable {IB IG} in
/-- **An equivariant isomorphism of principal bundles which is `C^n` for the charts through the
fibre is an equivalence of topological principal bundles.** -/
noncomputable def Equiv.ofContMDiff {n : ℕ∞ω} [LieGroup IG n G] (φ : ∀ b, P b ≃ Q b)
    (hφ : ∀ b (g : G) (p : P b), φ b (op g • p) = op g • φ b p)
    (h : ContMDiff (IB.prod IG) (IB.prod IG) n (fiberwiseMap (F := G) (F' := G) fun b ↦ φ b)) :
    PrincipalBundle.Equiv G P Q where
  toEquiv := φ
  continuous_toFun := continuous_totalSpace_of_contMDiff h
  continuous_invFun := continuous_totalSpace_of_contMDiff (contMDiff_symm_of_equivariant φ hφ h)
  map_smul b p g := hφ b g p

variable {IB IG} in
/-- The fibrewise equivalences of `ofContMDiff φ` are `φ`. -/
@[simp]
theorem Equiv.ofContMDiff_toEquiv {n : ℕ∞ω} [LieGroup IG n G] (φ : ∀ b, P b ≃ Q b)
    (hφ : ∀ b (g : G) (p : P b), φ b (op g • p) = op g • φ b p)
    (h : ContMDiff (IB.prod IG) (IB.prod IG) n (fiberwiseMap (F := G) (F' := G) fun b ↦ φ b)) :
    (Equiv.ofContMDiff φ hφ h).toEquiv = φ :=
  (rfl)

/-- **Equivalences of topological principal bundles are the `C^0` equivariant isomorphisms.** Two
principal bundles are equivalent exactly when there is an equivariant isomorphism over the base
between them which is `C^0` for the charts through the fibre. -/
theorem nonempty_equiv_iff_exists_contMDiff_zero [IsTopologicalGroup G] :
    Nonempty (PrincipalBundle.Equiv G P Q) ↔
      ∃ φ : ∀ b, P b ≃ Q b, (∀ b (g : G) (p : P b), φ b (op g • p) = op g • φ b p) ∧
        ContMDiff (IB.prod IG) (IB.prod IG) 0
          (fiberwiseMap (F := G) (F' := G) fun b ↦ φ b) := by
  refine ⟨fun ⟨ψ⟩ ↦ ⟨ψ.toEquiv, fun b g p ↦ ψ.map_smul b p g, contMDiff_zero_iff.2 ?_⟩,
    fun ⟨φ, hφ, h⟩ ↦ ⟨.ofContMDiff φ hφ h⟩⟩
  refine ((homeomorph G Q).continuous.comp
    (ψ.continuous_toFun.comp (homeomorph G P).symm.continuous)).congr fun x ↦ ?_
  obtain ⟨p, rfl⟩ := (homeomorph G P).surjective x
  rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply,
    fiberwiseMap_homeomorph]

end PrincipalBundle

end TauCeti
