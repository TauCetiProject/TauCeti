/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Basic
public import TauCeti.Topology.FiberBundle.Associated.Map

/-!
# Smooth maps of associated bundles

An equivariant `C^n` map of model fibres induces a `C^n` map of associated bundles.
The induced map is expressed in the existing charts through the fibre, without choosing
new bundle structures. In particular, smooth representation intertwiners descend to smooth
maps of associated bundles. The statements also cover nonlinear maps and finite regularity.
For normed model fibres, `ContMDiffWithinAt.associatedBundleMap` and its variants
use the usual total-space charts.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§10.7 and 10.9.
-/

public section

open Bundle MulOpposite Set TauCeti TauCeti.AssociatedBundle
open scoped Manifold Topology ContDiff

variable {n : ℕ∞ω} {𝕜 B G F F' M : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [Group G] [TopologicalSpace G]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} [TopologicalSpace F] [ChartedSpace HF F]
  [MulAction G F] [ContinuousSMul G F]
  {EF' : Type*} [NormedAddCommGroup EF'] [NormedSpace 𝕜 EF']
  {HF' : Type*} [TopologicalSpace HF'] {IF' : ModelWithCorners 𝕜 EF' HF'}
  [TopologicalSpace F'] [ChartedSpace HF' F'] [MulAction G F'] [ContinuousSMul G F']
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {y : M → TotalSpace F (AssociatedBundle G P F)} {s : Set M} {x₀ : M}

/-- Applying a `C^n` equivariant fibre map preserves `C^n` families within a set at a point. -/
theorem ContMDiffWithinAt.associatedBundleTotalSpaceMap (f : F →[G] F')
    (hf : ContMDiffAt IF IF' n f
      (trivializationAt F (AssociatedBundle G P F) (y x₀).proj (y x₀)).2)
    (hy : ContMDiffWithinAt IM (IB.prod IF) n
      (fun x ↦ ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) (y x)) s x₀) :
    ContMDiffWithinAt IM (IB.prod IF') n
      (fun x ↦ ManifoldTotalSpace.homeomorph F' (AssociatedBundle G P F')
        (totalSpaceMap f (y x))) s x₀ := by
  rw [ManifoldTotalSpace.contMDiffWithinAt_iff] at hy ⊢
  simp only [totalSpaceMap_proj]
  refine ⟨hy.1, ?_⟩
  have hx₀ := mem_baseSet_trivializationAt G P (y x₀).proj
  have hcoord := hf.comp_contMDiffWithinAt x₀ hy.2
  refine hcoord.congr_of_eventuallyEq ?_
    (congrArg Prod.snd (trivializationAt_totalSpaceMap f hx₀ (y x₀).snd))
  filter_upwards [hy.1.continuousWithinAt
    ((trivializationAt G P (y x₀).proj).open_baseSet.mem_nhds hx₀)] with x hx
  exact congrArg Prod.snd (trivializationAt_totalSpaceMap f hx (y x).snd)

/-- Applying a `C^n` equivariant fibre map preserves families `C^n` at a point. -/
theorem ContMDiffAt.associatedBundleTotalSpaceMap (f : F →[G] F')
    (hf : ContMDiffAt IF IF' n f
      (trivializationAt F (AssociatedBundle G P F) (y x₀).proj (y x₀)).2)
    (hy : ContMDiffAt IM (IB.prod IF) n
      (fun x ↦ ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) (y x)) x₀) :
    ContMDiffAt IM (IB.prod IF') n
      (fun x ↦ ManifoldTotalSpace.homeomorph F' (AssociatedBundle G P F')
        (totalSpaceMap f (y x))) x₀ :=
  ContMDiffWithinAt.associatedBundleTotalSpaceMap f hf hy

/-- Applying a `C^n` equivariant fibre map preserves families `C^n` on a set. -/
theorem ContMDiffOn.associatedBundleTotalSpaceMap (f : F →[G] F') (hf : ContMDiff IF IF' n f)
    (hy : ContMDiffOn IM (IB.prod IF) n
      (fun x ↦ ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) (y x)) s) :
    ContMDiffOn IM (IB.prod IF') n
      (fun x ↦ ManifoldTotalSpace.homeomorph F' (AssociatedBundle G P F')
        (totalSpaceMap f (y x))) s :=
  fun x hx ↦ (hy x hx).associatedBundleTotalSpaceMap f (hf _)

/-- Applying a `C^n` equivariant fibre map preserves `C^n` families. -/
theorem ContMDiff.associatedBundleTotalSpaceMap (f : F →[G] F') (hf : ContMDiff IF IF' n f)
    (hy : ContMDiff IM (IB.prod IF) n
      (fun x ↦ ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) (y x))) :
    ContMDiff IM (IB.prod IF') n
      (fun x ↦ ManifoldTotalSpace.homeomorph F' (AssociatedBundle G P F')
        (totalSpaceMap f (y x))) :=
  fun x ↦ ContMDiffAt.associatedBundleTotalSpaceMap f (hf _) (hy x)

section SelfModel

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [MulAction G V] [ContinuousSMul G V] [MulAction G W] [ContinuousSMul G W]
  {b : M → B} {v : ∀ x, AssociatedBundle G P V (b x)}

/-- For normed model fibres, applying a fibre map smooth at the preferred fibre coordinate
preserves smoothness of a family within a set at the point. -/
theorem ContMDiffWithinAt.associatedBundleMap (φ : V →[G] W)
    (hφ : ContMDiffAt 𝓘(𝕜, V) 𝓘(𝕜, W) n φ
      (trivializationAt V (AssociatedBundle G P V) (b x₀) (TotalSpace.mk' V (b x₀) (v x₀))).2)
    (hv : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, V)) n
      (fun x ↦ TotalSpace.mk' V (b x) (v x)) s x₀) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, W)) n
      (fun x ↦ TotalSpace.mk' W (b x) (AssociatedBundle.map φ (v x))) s x₀ := by
  rw [contMDiffWithinAt_totalSpace_iff, ← ManifoldTotalSpace.contMDiffWithinAt_iff] at hv ⊢
  simpa only [AssociatedBundle.totalSpaceMap_mk'] using
    (ContMDiffWithinAt.associatedBundleTotalSpaceMap
      (y := fun x ↦ TotalSpace.mk' V (b x) (v x)) φ hφ hv)

/-- Applying an equivariant fibre map smooth at the preferred fibre coordinate preserves
smoothness of a family at the point. -/
theorem ContMDiffAt.associatedBundleMap (φ : V →[G] W)
    (hφ : ContMDiffAt 𝓘(𝕜, V) 𝓘(𝕜, W) n φ
      (trivializationAt V (AssociatedBundle G P V) (b x₀) (TotalSpace.mk' V (b x₀) (v x₀))).2)
    (hv : ContMDiffAt IM (IB.prod 𝓘(𝕜, V)) n (fun x ↦ TotalSpace.mk' V (b x) (v x)) x₀) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, W)) n
      (fun x ↦ TotalSpace.mk' W (b x) (AssociatedBundle.map φ (v x))) x₀ :=
  ContMDiffWithinAt.associatedBundleMap φ hφ hv

/-- Applying a smooth equivariant fibre map preserves smoothness of a family on a set. -/
theorem ContMDiffOn.associatedBundleMap (φ : V →[G] W)
    (hφ : ContMDiff 𝓘(𝕜, V) 𝓘(𝕜, W) n φ)
    (hv : ContMDiffOn IM (IB.prod 𝓘(𝕜, V)) n (fun x ↦ TotalSpace.mk' V (b x) (v x)) s) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, W)) n
      (fun x ↦ TotalSpace.mk' W (b x) (AssociatedBundle.map φ (v x))) s :=
  fun x hx ↦ (hv x hx).associatedBundleMap φ (hφ _)

/-- Applying a smooth equivariant fibre map preserves smoothness of a family. -/
theorem ContMDiff.associatedBundleMap (φ : V →[G] W)
    (hφ : ContMDiff 𝓘(𝕜, V) 𝓘(𝕜, W) n φ)
    (hv : ContMDiff IM (IB.prod 𝓘(𝕜, V)) n (fun x ↦ TotalSpace.mk' V (b x) (v x))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, W)) n
      (fun x ↦ TotalSpace.mk' W (b x) (AssociatedBundle.map φ (v x))) :=
  fun x ↦ ContMDiffAt.associatedBundleMap φ (hφ _) (hv x)

end SelfModel

namespace TauCeti.AssociatedBundle

/-- The map of associated total spaces induced by a `C^n` equivariant fibre map is `C^n`. -/
theorem contMDiff_totalSpaceMap (f : F →[G] F') (hf : ContMDiff IF IF' n f) :
    ContMDiff (IB.prod IF) (IB.prod IF') n
      (fun v : ManifoldTotalSpace F (AssociatedBundle G P F) ↦
        ManifoldTotalSpace.homeomorph F' (AssociatedBundle G P F')
          (totalSpaceMap f ((ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm v))) :=
  ContMDiff.associatedBundleTotalSpaceMap f hf
    (contMDiff_id.congr fun v ↦ (ManifoldTotalSpace.homeomorph F _).apply_symm_apply v)

/-- A smooth equivariant map between normed model fibres descends to a smooth map of native
associated total spaces. -/
theorem contMDiff_totalSpaceMap_native
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [MulAction G F₁] [ContinuousSMul G F₁]
    [MulAction G F₂] [ContinuousSMul G F₂]
    (f : F₁ →[G] F₂) (hf : ContMDiff 𝓘(𝕜, F₁) 𝓘(𝕜, F₂) n f) :
    ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n (totalSpaceMap (P := P) f) := by
  refine (ManifoldTotalSpace.contMDiff_toTotalSpace
    (contMDiff_totalSpaceMap (P := P) (IB := IB) f hf)).congr fun x ↦ ?_
  simp only [Homeomorph.symm_apply_apply]

/-- An equivariant diffeomorphism of fibres induces a diffeomorphism of associated bundles. -/
noncomputable def diffeomorph (f : F ≃ₘ^n⟮IF, IF'⟯ F')
    (hf : ∀ (g : G) v, f (g • v) = g • f v) :
    ManifoldTotalSpace F (AssociatedBundle G P F) ≃ₘ^n⟮IB.prod IF, IB.prod IF'⟯
      ManifoldTotalSpace F' (AssociatedBundle G P F') where
  toEquiv := ((ManifoldTotalSpace.homeomorph F _).symm.trans
    ((homeomorph (P := P) f.toHomeomorph hf).trans
      (ManifoldTotalSpace.homeomorph F' _))).toEquiv
  contMDiff_toFun := by
    let φ : F →[G] F' := ⟨f.toHomeomorph, hf⟩
    have hφ : ⇑φ = f.toHomeomorph := rfl
    have hφ_smooth : ContMDiff IF IF' n φ := by
      simpa only [hφ, Diffeomorph.coe_toHomeomorph] using f.contMDiff
    refine (contMDiff_totalSpaceMap (P := P) (IB := IB) φ hφ_smooth).congr fun v ↦ ?_
    exact congrArg (ManifoldTotalSpace.homeomorph F' _)
      (homeomorph_apply f.toHomeomorph hf ((ManifoldTotalSpace.homeomorph F _).symm v))
  contMDiff_invFun := by
    let ψ := (⟨f.toHomeomorph, hf⟩ : F →[G] F').inverse
      f.toHomeomorph.symm f.toHomeomorph.left_inv f.toHomeomorph.right_inv
    have hψ : ⇑ψ = f.toHomeomorph.symm := rfl
    have hψ_smooth : ContMDiff IF' IF n ψ := by
      simpa only [hψ, Diffeomorph.coe_toHomeomorph_symm] using f.symm.contMDiff
    refine (contMDiff_totalSpaceMap (P := P) (IB := IB) ψ hψ_smooth).congr fun v ↦ ?_
    exact congrArg (ManifoldTotalSpace.homeomorph F _)
      (homeomorph_symm_apply f.toHomeomorph hf ((ManifoldTotalSpace.homeomorph F' _).symm v))

/-- The induced diffeomorphism is the associated map transported to the manifold type copies. -/
theorem diffeomorph_apply (f : F ≃ₘ^n⟮IF, IF'⟯ F')
    (hf : ∀ (g : G) v, f (g • v) = g • f v)
    (v : ManifoldTotalSpace F (AssociatedBundle G P F)) :
    diffeomorph (IB := IB) (P := P) f hf v =
      ManifoldTotalSpace.homeomorph F' _
        (totalSpaceMap (⟨f, hf⟩ : F →[G] F')
          ((ManifoldTotalSpace.homeomorph F _).symm v)) := by
  exact congrArg (ManifoldTotalSpace.homeomorph F' _)
    (homeomorph_apply f.toHomeomorph hf ((ManifoldTotalSpace.homeomorph F _).symm v))

/-- The induced diffeomorphism sends the class of `(p, v)` to that of `(p, f v)`. -/
@[simp]
theorem diffeomorph_mk (f : F ≃ₘ^n⟮IF, IF'⟯ F')
    (hf : ∀ (g : G) v, f (g • v) = g • f v) {b : B} (p : P b) (v : F) :
    diffeomorph (IB := IB) (P := P) f hf
        (ManifoldTotalSpace.homeomorph F _ ⟨b, mk G p v⟩) =
      ManifoldTotalSpace.homeomorph F' _ ⟨b, mk G p (f v)⟩ := by
  have hφ : ⇑(⟨f, hf⟩ : F →[G] F') = f := rfl
  rw [diffeomorph_apply, Homeomorph.symm_apply_apply, totalSpaceMap_mk, hφ]

/-- The inverse induced diffeomorphism applies the inverse fibre map to each class. -/
@[simp]
theorem diffeomorph_symm_mk (f : F ≃ₘ^n⟮IF, IF'⟯ F')
    (hf : ∀ (g : G) v, f (g • v) = g • f v) {b : B} (p : P b) (v : F') :
    (diffeomorph (IB := IB) (P := P) f hf).symm
        (ManifoldTotalSpace.homeomorph F' _ ⟨b, mk G p v⟩) =
      ManifoldTotalSpace.homeomorph F _ ⟨b, mk G p (f.symm v)⟩ := by
  apply (diffeomorph (IB := IB) (P := P) f hf).injective
  simp

end TauCeti.AssociatedBundle
