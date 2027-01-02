/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Pulling back sections of an invertible sheaf along a morphism

Let `f : Y ⟶ X` be a morphism of schemes, for instance the inclusion of a closed subscheme, and `s₀`
a section over an open `U` of an invertible sheaf on `X`, without zeros on `f(Y) ∩ U`. If functions
on `f⁻¹ U` are pullbacks of functions on `U`, then sections over `f⁻¹ U` are pullbacks of multiples
of `s₀` (`Scheme.Hom.exists_pullbackSections_smul_eq`), and each section over `U` pulls back to zero
after subtracting a multiple of `s₀` (`Scheme.Hom.exists_pullbackSections_sub_smul_eq_zero`).

If this holds for all affine opens `U` of `X`, for instance if `f_* 𝒪_Y = 𝒪_X` or if `f` is a closed
immersion, then the nonvanishing locus of a section over `f⁻¹ U`, for any open `U`, of an invertible
sheaf pulled back from `X` is the preimage of an open of `X`
(`Scheme.Hom.exists_preimage_eq_nonvanishingLocus`).

For a bundled line bundle `L` on `X`, the nonvanishing locus of the pull-back of a global section
`s` of `L`, as a section of the pulled-back line bundle, is the preimage of the nonvanishing locus
of `s` (`InvertibleSheaf.nonvanishingLocus_pullbackSections`).
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Suppose that every function on `f⁻¹ U` is the pullback of a function on `U`, and that the
section `s₀` over `U` of the invertible sheaf `M` vanishes at no point of `f(Y) ∩ U`. Then every
section over `f⁻¹ U` of the pullback of `M` along `f` is the pullback of some multiple `c • s₀`. -/
theorem exists_pullbackSections_smul_eq (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {U : X.Opens}
    (hf : Function.Surjective (f.app U)) {s₀ : Γ(M, U)}
    (hs₀ : Set.range f ∩ U ⊆ M.nonvanishingLocus s₀)
    (g : Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U)) :
    ∃ c : Γ(X, U), f.pullbackSections M U (c • s₀) = g := by
  have hle : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ M.nonvanishingLocus s₀ := fun z hz ↦ hs₀ ⟨Set.mem_range_self z, hz⟩
  rw [← nonvanishingLocus_pullbackSections] at hle
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus hle g
  obtain ⟨c, rfl⟩ := hf r
  exact ⟨c, (map_smulₛₗ _ c s₀).trans hr⟩

/-- Suppose that every function on `f⁻¹ U` is the pullback of a function on `U`, and that the
section `s₀` over `U` of the invertible sheaf `M` vanishes at no point of `f(Y) ∩ U`. Then for every
section `t` of `M` over `U`, some `t - c • s₀` pulls back to zero along `f`. -/
theorem exists_pullbackSections_sub_smul_eq_zero (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {U : X.Opens}
    (hf : Function.Surjective (f.app U)) {s₀ : Γ(M, U)}
    (hs₀ : Set.range f ∩ U ⊆ M.nonvanishingLocus s₀) (t : Γ(M, U)) :
    ∃ c : Γ(X, U), f.pullbackSections M U (t - c • s₀) = 0 :=
  (f.exists_pullbackSections_smul_eq M hf hs₀ (f.pullbackSections M U t)).imp
    fun _ hc ↦ (map_sub _ _ _).trans (sub_eq_zero.mpr hc.symm)

/-- **Nonvanishing loci of sections of pulled back sheaves are preimages.** Suppose that, for every
affine open `W ⊆ U`, every function on `f⁻¹ W` is the pullback of a function on `W`. Then the
nonvanishing locus of a section over `f⁻¹ U` of the pullback along `f` of an invertible sheaf is the
preimage of an open of `X`. -/
theorem exists_preimage_eq_nonvanishingLocus (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {U : X.Opens} (hf : ∀ W ≤ U, IsAffineOpen W → Function.Surjective (f.app W))
    (s : Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U)) :
    ∃ V : X.Opens, f ⁻¹ᵁ V = ((Scheme.Modules.pullback f).obj M).nonvanishingLocus s := by
  -- It is enough to find such an open in a neighbourhood of every point of the locus.
  suffices h : ∀ y ∈ ((Scheme.Modules.pullback f).obj M).nonvanishingLocus s, ∃ V : X.Opens,
      f y ∈ V ∧ f ⁻¹ᵁ V ≤ ((Scheme.Modules.pullback f).obj M).nonvanishingLocus s by
    have gc := Order.rightAdj_gc f.base.frameHom
    refine ⟨Order.rightAdj f.base.frameHom _, le_antisymm (gc.l_u_le _) fun y hy ↦ ?_⟩
    obtain ⟨V, hyV, hV⟩ := h y hy
    exact gc.le_u hV hyV
  intro y hy
  -- Near `f y` the sheaf `M` has a generator `a`, and `s` is there the pullback of a multiple of
  -- `a`.
  obtain ⟨U', hU', hyU', hUU'⟩ := exists_isAffineOpen_mem_and_subset
    (x := f y) (U := U) (nonvanishingLocus_le s hy)
  obtain ⟨a, ha⟩ := M.exists_mem_nonvanishingLocus_of_isAffineOpen hU' hyU'
  let j : M.nonvanishingLocus a ⟶ U' := homOfLE (M.nonvanishingLocus_le a)
  let i : f ⁻¹ᵁ M.nonvanishingLocus a ⟶ f ⁻¹ᵁ U := homOfLE (f.preimage_mono (j.le.trans hUU'))
  obtain ⟨c, hc⟩ := f.exists_pullbackSections_smul_eq M
    (hf _ (j.le.trans hUU') (hU'.nonvanishingLocus a)) (s₀ := M.presheaf.map j.op a)
    (fun x hx ↦ by simpa [nonvanishingLocus_map] using hx.2)
    (((Scheme.Modules.pullback f).obj M).presheaf.map i.op s)
  have hV : f ⁻¹ᵁ M.nonvanishingLocus (c • M.presheaf.map j.op a) =
      f ⁻¹ᵁ M.nonvanishingLocus a ⊓ ((Scheme.Modules.pullback f).obj M).nonvanishingLocus s := by
    rw [← f.nonvanishingLocus_pullbackSections, hc, nonvanishingLocus_map]
  exact ⟨_, hV.ge ⟨ha, hy⟩, hV.trans_le inf_le_right⟩

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X Y : Scheme.{u}}

/-- The locus where the pull-back of a global section of a line bundle generates the pulled-back
line bundle is the preimage of the locus where the section generates. -/
-- Not a `simp` lemma: `Opens.map_top` rewrites `g ⁻¹ᵁ ⊤` in the type of the pulled-back section, so
-- the left-hand side is not in `simp` normal form.
theorem nonvanishingLocus_pullbackSections (g : Y ⟶ X) (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) :
    ((InvertibleSheaf.pullback g).obj L).obj.nonvanishingLocus (U := ⊤)
        (g.pullbackSections L.obj ⊤ s) =
      g ⁻¹ᵁ L.obj.nonvanishingLocus s :=
  -- The module underlying the pulled-back line bundle is by definition the pull-back of the
  -- underlying module (`InvertibleSheaf.pullback_obj_obj`), and `g ⁻¹ᵁ ⊤` is by definition `⊤`
  -- (`Scheme.Hom.preimage_top`), so the module-level lemma applies as stated.
  g.nonvanishingLocus_pullbackSections s

end TauCeti.AlgebraicGeometry.InvertibleSheaf
