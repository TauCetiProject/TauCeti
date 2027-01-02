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

The product of two partial diffeomorphisms has product source and target
(`PartialDiffeomorph.prod`). Between normed spaces it is also a partial diffeomorphism of the
product normed spaces (`PartialDiffeomorph.prodSpace`). Applying the first statement to local
representatives shows that the product of two local diffeomorphisms is a local diffeomorphism.
Conversely, the factors of a product map that is a local diffeomorphism are local diffeomorphisms
(`IsLocalDiffeomorphAt.snd_of_prodMap`, stated for the second factor).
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

/-! ### Products over normed spaces

The model with corners of `E × F` as a normed space and the product of those of `E` and `F` are
equal, but not by definition. -/

/-- The product of partial diffeomorphisms of normed spaces, as a partial diffeomorphism of the
normed space `E × F`. It is `PartialDiffeomorph.prod`, read in the model with corners of the normed
space `E × F` instead of the product model. -/
def PartialDiffeomorph.prodSpace (e : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E') E E' n)
    (f : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F') F F' n) :
    PartialDiffeomorph 𝓘(𝕜, E × F) 𝓘(𝕜, E' × F') (E × F) (E' × F') n where
  toPartialEquiv := e.toPartialEquiv.prod f.toPartialEquiv
  open_source := e.open_source.prod f.open_source
  open_target := e.open_target.prod f.open_target
  contMDiffOn_toFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      ← chartedSpaceSelf_prod]
    exact e.contMDiffOn.prodMap f.contMDiffOn
  contMDiffOn_invFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      ← chartedSpaceSelf_prod]
    exact e.symm.contMDiffOn.prodMap f.symm.contMDiffOn

/-- The source of a product of partial diffeomorphisms of normed spaces. -/
@[simp]
theorem PartialDiffeomorph.prodSpace_source (e : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E') E E' n)
    (f : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F') F F' n) :
    (e.prodSpace f).source = e.source ×ˢ f.source := (rfl)

/-- The target of a product of partial diffeomorphisms of normed spaces. -/
@[simp]
theorem PartialDiffeomorph.prodSpace_target (e : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E') E E' n)
    (f : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F') F F' n) :
    (e.prodSpace f).target = e.target ×ˢ f.target := (rfl)

/-- A product of partial diffeomorphisms of normed spaces acts componentwise. -/
@[simp]
theorem PartialDiffeomorph.prodSpace_apply (e : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E') E E' n)
    (f : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F') F F' n) (z : E × F) :
    (e.prodSpace f) z = (e z.1, f z.2) := (rfl)

/-- The inverse of a product is the product of the inverses. -/
@[simp]
theorem PartialDiffeomorph.prodSpace_symm (e : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E') E E' n)
    (f : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F') F F' n) :
    (e.prodSpace f).symm = e.symm.prodSpace f.symm := (rfl)

/-! ### Products of local diffeomorphisms -/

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

/-- **The second factor of a local diffeomorphism of products is a local diffeomorphism.** If
`Prod.map f g` is a `C^n` local diffeomorphism at `(x, y)`, then `g` is one at `y`. -/
theorem IsLocalDiffeomorphAt.snd_of_prodMap {f : M → M'} {g : N → N'} {x : M} {y : N}
    (h : IsLocalDiffeomorphAt (I.prod J) (I'.prod J') n (Prod.map f g) (x, y)) :
    IsLocalDiffeomorphAt J J' n g y := by
  obtain ⟨Ψ, hxy, hΨ⟩ := h
  have hg {z : N} (hz : (x, z) ∈ Ψ.source) : Ψ (x, z) = (f x, g z) := (hΨ hz).symm
  have hi : ContMDiff J (I.prod J) n fun z : N ↦ (x, z) := contMDiff_const.prodMk contMDiff_id
  have hi' : ContMDiff J' (I'.prod J') n fun z : N' ↦ (f x, z) :=
    contMDiff_const.prodMk contMDiff_id
  have hsymm {z : N} (hz : (x, z) ∈ Ψ.source) : Ψ.symm (f x, g z) = (x, z) := by
    rw [← hg hz]
    exact Ψ.left_inv hz
  -- The local inverse of `g` sends `y'` to the second component of the local inverse of
  -- `Prod.map f g` at `(f x, y')`; it is defined where its lift to `{x} × N` stays in the source
  -- of `Ψ`.
  have hr : ContMDiffOn J' J n (fun z ↦ (Ψ.symm (f x, z)).2) ((fun z ↦ (f x, z)) ⁻¹' Ψ.target) :=
    contMDiff_snd.comp_contMDiffOn
      (Ψ.symm.contMDiffOn.comp hi'.contMDiffOn fun _ hz ↦ hz)
  let e : PartialDiffeomorph J J' N N' n :=
    { toFun := g
      invFun := fun z ↦ (Ψ.symm (f x, z)).2
      source := (fun z ↦ (x, z)) ⁻¹' Ψ.source
      target := (fun z ↦ (f x, z)) ⁻¹' Ψ.target ∩
        (fun z ↦ (Ψ.symm (f x, z)).2) ⁻¹' ((fun z ↦ (x, z)) ⁻¹' Ψ.source)
      map_source' := fun z hz ↦ ⟨mem_preimage.2 (hg hz ▸ Ψ.map_source hz), by
        rw [mem_preimage, hsymm hz]
        exact hz⟩
      map_target' := fun z hz ↦ hz.2
      left_inv' := fun z hz ↦ congrArg Prod.snd (hsymm hz)
      right_inv' := fun z hz ↦
        congrArg Prod.snd ((hΨ (Ψ.map_target hz.1)).trans (Ψ.right_inv hz.1))
      open_source := Ψ.open_source.preimage hi.continuous
      open_target := hr.continuousOn.isOpen_inter_preimage
        (Ψ.open_target.preimage hi'.continuous) (Ψ.open_source.preimage hi.continuous)
      contMDiffOn_toFun := (contMDiff_snd.comp_contMDiffOn
        (Ψ.contMDiffOn.comp hi.contMDiffOn fun _ hz ↦ hz)).congr fun z hz ↦
          (congrArg Prod.snd (hg hz)).symm
      contMDiffOn_invFun := hr.mono Set.inter_subset_left }
  exact ⟨e, hxy, fun z _ ↦ rfl⟩
