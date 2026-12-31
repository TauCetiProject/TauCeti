/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

-- The local-diffeomorphism witnesses are needed to construct their product.
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Products of local diffeomorphisms

The product of two partial diffeomorphisms has product source and target. Applying this to local
representatives shows that the product of two local diffeomorphisms is a local diffeomorphism.
Conversely, the factors of a product map that is a local diffeomorphism are local diffeomorphisms
(`IsLocalDiffeomorphAt.fst_of_prodMap`, stated for the first factor).
-/

public noncomputable section

open Set
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F F' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H H' G G' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  {J : ModelWithCorners 𝕜 F G} {J' : ModelWithCorners 𝕜 F' G'}
  {M M' N N' : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  [TopologicalSpace N] [ChartedSpace G N] [TopologicalSpace N'] [ChartedSpace G' N']
  {n : ℕ∞ω}

/-- The product of partial diffeomorphisms, on the product of their sources. -/
def PartialDiffeomorph.prod (e : PartialDiffeomorph I I' M M' n)
    (f : PartialDiffeomorph J J' N N' n) :
    PartialDiffeomorph (I.prod J) (I'.prod J') (M × N) (M' × N') n where
  toPartialEquiv := e.toPartialEquiv.prod f.toPartialEquiv
  open_source := e.open_source.prod f.open_source
  open_target := e.open_target.prod f.open_target
  contMDiffOn_toFun := e.contMDiffOn.prodMap f.contMDiffOn
  contMDiffOn_invFun := e.symm.contMDiffOn.prodMap f.symm.contMDiffOn

/-- The source of a product partial diffeomorphism is the product of its sources. -/
@[simp]
theorem PartialDiffeomorph.prod_source (e : PartialDiffeomorph I I' M M' n)
    (f : PartialDiffeomorph J J' N N' n) : (e.prod f).source = e.source ×ˢ f.source := (rfl)

/-- The target of a product partial diffeomorphism is the product of its targets. -/
@[simp]
theorem PartialDiffeomorph.prod_target (e : PartialDiffeomorph I I' M M' n)
    (f : PartialDiffeomorph J J' N N' n) : (e.prod f).target = e.target ×ˢ f.target := (rfl)

/-- A product partial diffeomorphism acts componentwise. -/
@[simp]
theorem PartialDiffeomorph.prod_apply (e : PartialDiffeomorph I I' M M' n)
    (f : PartialDiffeomorph J J' N N' n) (z : M × N) : (e.prod f) z = (e z.1, f z.2) := (rfl)

/-- The inverse of a product is the product of the inverses. -/
@[simp]
theorem PartialDiffeomorph.prod_symm (e : PartialDiffeomorph I I' M M' n)
    (f : PartialDiffeomorph J J' N N' n) : (e.prod f).symm = e.symm.prod f.symm := (rfl)

/-- The product map is a local diffeomorphism at a pair of points where its factors are. -/
theorem IsLocalDiffeomorphAt.prodMap {f : M → M'} {g : N → N'} {x : M} {y : N}
    (hf : IsLocalDiffeomorphAt I I' n f x) (hg : IsLocalDiffeomorphAt J J' n g y) :
    IsLocalDiffeomorphAt (I.prod J) (I'.prod J') n (Prod.map f g) (x, y) := by
  obtain ⟨e, hx, he⟩ := hf
  obtain ⟨e', hy, he'⟩ := hg
  exact ⟨e.prod e', ⟨hx, hy⟩, fun z hz ↦ Prod.ext (he hz.1) (he' hz.2)⟩

/-- Products of local diffeomorphisms are local diffeomorphisms. -/
theorem IsLocalDiffeomorph.prodMap {f : M → M'} {g : N → N'}
    (hf : IsLocalDiffeomorph I I' n f) (hg : IsLocalDiffeomorph J J' n g) :
    IsLocalDiffeomorph (I.prod J) (I'.prod J') n (Prod.map f g) :=
  fun z ↦ (hf z.1).prodMap (hg z.2)

/-- **The first factor of a local diffeomorphism of products is a local diffeomorphism.** If
`Prod.map f g` is a `C^n` local diffeomorphism at `(x, y)`, then `f` is one at `x`: its local
inverse sends `x'` to the first component of the local inverse of `Prod.map f g` at `(x', g y)`. -/
theorem IsLocalDiffeomorphAt.fst_of_prodMap {f : M → M'} {g : N → N'} {x : M} {y : N}
    (h : IsLocalDiffeomorphAt (I.prod J) (I'.prod J') n (Prod.map f g) (x, y)) :
    IsLocalDiffeomorphAt I I' n f x := by
  obtain ⟨Ψ, hxy, hΨ⟩ := h
  have hf {z : M} (hz : (z, y) ∈ Ψ.source) : Ψ (z, y) = (f z, g y) := (hΨ hz).symm
  have hi : ContMDiff I (I.prod J) n fun z : M ↦ (z, y) := contMDiff_id.prodMk contMDiff_const
  have hi' : ContMDiff I' (I'.prod J') n fun z : M' ↦ (z, g y) :=
    contMDiff_id.prodMk contMDiff_const
  have hsymm {z : M} (hz : (z, y) ∈ Ψ.source) : Ψ.symm (f z, g y) = (z, y) := by
    rw [← hf hz]
    exact Ψ.left_inv hz
  -- The candidate local inverse is defined where its lift to `M × {y}` stays in the source of `Ψ`.
  have hr : ContMDiffOn I' I n (fun z ↦ (Ψ.symm (z, g y)).1) ((fun z ↦ (z, g y)) ⁻¹' Ψ.target) :=
    contMDiff_fst.comp_contMDiffOn
      (Ψ.symm.contMDiffOn.comp hi'.contMDiffOn fun _ hz ↦ hz)
  let e : PartialDiffeomorph I I' M M' n :=
    { toFun := f
      invFun := fun z ↦ (Ψ.symm (z, g y)).1
      source := (fun z ↦ (z, y)) ⁻¹' Ψ.source
      target := (fun z ↦ (z, g y)) ⁻¹' Ψ.target ∩
        (fun z ↦ (Ψ.symm (z, g y)).1) ⁻¹' ((fun z ↦ (z, y)) ⁻¹' Ψ.source)
      map_source' := fun z hz ↦ ⟨mem_preimage.2 (hf hz ▸ Ψ.map_source hz), by
        rw [mem_preimage, hsymm hz]
        exact hz⟩
      map_target' := fun z hz ↦ hz.2
      left_inv' := fun z hz ↦ congrArg Prod.fst (hsymm hz)
      right_inv' := fun z hz ↦
        congrArg Prod.fst ((hΨ (Ψ.map_target hz.1)).trans (Ψ.right_inv hz.1))
      open_source := Ψ.open_source.preimage hi.continuous
      open_target := hr.continuousOn.isOpen_inter_preimage
        (Ψ.open_target.preimage hi'.continuous) (Ψ.open_source.preimage hi.continuous)
      contMDiffOn_toFun := (contMDiff_fst.comp_contMDiffOn
        (Ψ.contMDiffOn.comp hi.contMDiffOn fun _ hz ↦ hz)).congr fun z hz ↦
          (congrArg Prod.fst (hf hz)).symm
      contMDiffOn_invFun := hr.mono Set.inter_subset_left }
  exact ⟨e, hxy, fun z _ ↦ rfl⟩
