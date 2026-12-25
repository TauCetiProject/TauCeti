/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.Cover
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Lift
import TauCeti.AlgebraicGeometry.Morphisms.Separated.Glue

/-!
# A morphism given by theta functions over a valuation ring

Let `O` be a valuation ring with fraction field `ℂ`, `X` a reduced scheme over `O`, and
`φ : V → X(ℂ)` a family of complex points of `X` over `O` with dense image, analytic everywhere
and periodic under a full lattice `L`. Let `θ` be theta coordinates of positive type `D` along `φ`
for sections `s i` of a line bundle `M` without common zero, and suppose that for every `a` in
the dual lattice `L^⊥` an endomorphism `g a` of `X` moves `φ z` to `φ (z + a)`, with a lift `Λ a`
to the sections of `M`, as in `exists_ne_zero_forall_iSup_nonvanishingLocus_le` (namespace
`TauCeti.AlgebraicGeometry.HasThetaCoordinates`).

Let `Y` be a second scheme over `O` with a line bundle `M'` whose sections `s' k` define a closed
immersion into projective space over `O`, and `φ' : V → Y(ℂ)` a family of points of `Y` over `O`
along which the `s' k` have theta coordinates `θ'` of the same type `D`, moved by endomorphisms
`g' a` of `Y` as `φ` is moved by the `g a`. Then the map `φ z ↦ φ' z` is a morphism of schemes
over `O`: there is a unique `ψ : X ⟶ Y` over `O` with `ψ (φ z) = φ' z` for all `z`. For an
abelian scheme `X` over `O` with a uniformisation `φ` of its complex points, this extends a map of
complex tori written in theta functions to a morphism of schemes over `O`.

## The proof

For one `γ ≠ 0`, the theta functions `γ • θ'_k` are the theta evaluations of sections `t k` of
`M`, and an open set that contains the nonvanishing loci of the `t k` and its own preimages under
the `g a` is all of `X`, by `exists_ne_zero_forall_iSup_nonvanishingLocus_le`. On the open `U`
where some `t k` does not vanish, which contains all the points `φ z`, the `t k` and the `s' k`
give each `φ z` and `φ' z` a common vector of homogeneous coordinates, so a morphism
`ψ_U : U ⟶ Y` maps `φ z` to `φ' z`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_hom_iSup_nonvanishingLocus_of_dense`). So the
preimages of `U` under the composites of the `g a` cover `X`, and the conjugates of `ψ_U` under
these composites, with the `g' (-a)` composed in the reverse order, glue to an extension `ψ` of
`ψ_U` (`AlgebraicGeometry.Scheme.Hom.exists_ι_comp_eq_of_forall_preimage_le`).

## Main result

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.existsUnique_hom_comp_eq`: the unique morphism
  `ψ : X ⟶ Y` over `O` with `ψ (φ z) = φ' z` for all `z`.

## References

* D. Mumford, *Abelian Varieties*, §3, for theta functions as homogeneous coordinates of the
  points of a complex torus in a projective embedding.
* R. Hartshorne, *Algebraic Geometry*, II.7.1, for morphisms to projective space given by
  sections of a line bundle.
* Compare `New.Variety.exists_hom_of_hasThetaCoords` (`Lib/Shimura/ArcExtension`, in the folder
  `grh` of https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), cited for the extension of homomorphisms of
  theta-polarised tori over a valuation ring. It obtains the morphism from a section of the graph
  and the valuative criterion of properness; here it is given by homogeneous coordinates on an
  open set and extended by conjugation.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

open SchemePointTopology

variable {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Algebra O ℂ] [IsFractionRing O ℂ]
  {X Y : Scheme.{0}} [X.Over (Spec (.of O))] [Y.Over (Spec (.of O))]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  {φ : V → Points (R := ℂ) (X ↘ Spec (.of O))} {φ' : V → Points (R := ℂ) (Y ↘ Spec (.of O))}
  {M : X.Modules} [SheafOfModules.isInvertible X M] {ι : Type*} [Finite ι]
  {s : ι → Γ(M, ⊤)} {D : AppellHumbertData L} {θ : V → ι → ℂ}
  {M' : InvertibleSheaf Y} {κ : Type} [Finite κ] {s' : κ → Γ(M'.obj, ⊤)} {θ' : V → κ → ℂ}

/-- **A morphism given by theta functions over a valuation ring.** Let `O` be a valuation ring
with fraction field `ℂ`, `X` a reduced scheme over `O`, and `φ` a family of complex points of `X`
over `O` with dense image, analytic everywhere and periodic under a full lattice `L`, with theta
coordinates `θ` of positive type `D` for sections `s i` of a line bundle `M` without common zero.
Let `N` be a natural number whose image in `O` is a unit and such that `N L^⊥ ⊆ L`, and for
`a ∈ L^⊥` let `g a` be endomorphisms of `X` that move `φ z` to `φ (z + a)` and have lifts `Λ a`
to the sections of `M` with `u • Λ a (Λ (-a) t) = t` for some `u ∈ O`. Let `Y` be a scheme over
`O` with a line bundle `M'` whose sections `s' k` define a closed immersion into projective space
over `O`, and `φ'` a family of complex points of `Y` over `O` along which the `s' k` have theta
coordinates `θ'` of the same type `D`, with endomorphisms `g' a` of `Y` that move `φ' z` to
`φ' (z + a)`. Then there is a unique morphism `ψ : X ⟶ Y` over `O` with `ψ (φ z) = φ' z` for all
`z`. -/
theorem existsUnique_hom_comp_eq [IsReduced X] (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ)
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hD : D.IsPositive) {N : ℕ} (hN : IsUnit (N : O))
    (hNL : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L)
    {g : V → (X ⟶ X)} {Λ : V → Γ(M, ⊤) → Γ(M, ⊤)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule L, (g a).IsSectionLift M M (Λ a))
    (hg : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ z, (φ z).val ≫ g a = (φ (z + a)).val)
    (hu : ∀ a ∈ D.riemannForm.dualSubmodule L, ∃ u : O, ∀ t, u • Λ a (Λ (-a) t) = t)
    (h' : HasThetaCoordinates M'.obj s' (fun z ↦ (φ' z).val) D θ')
    (hs' : ⨆ k, M'.obj.nonvanishingLocus (s' k) = ⊤)
    [IsClosedImmersion (M'.projectiveMap s'
      ((Scheme.ΓSpecIso (.of O)).inv ≫ (Y ↘ Spec (.of O)).appTop).hom hs')]
    {g' : V → (Y ⟶ Y)}
    (hg' : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ z, (φ' z).val ≫ g' a = (φ' (z + a)).val) :
    ∃! ψ : X ⟶ Y, ψ ≫ Y ↘ Spec (.of O) = X ↘ Spec (.of O) ∧
      ∀ z, (φ z).val ≫ ψ = (φ' z).val := by
  obtain ⟨k₀, hk₀⟩ := h'.exists_ne_zero hs' 0
  -- sections `t k` with theta evaluations `γ • θ'_k`, such that an open containing their
  -- nonvanishing loci and its own preimages under the `g a` is all of `X`
  obtain ⟨γ, hγ, hex, hcov⟩ := exists_ne_zero_forall_iSup_nonvanishingLocus_le hφ hL h
    (h.exists_ne_zero hs) hd hD hN hNL hΛ hg hu (f := fun k z ↦ θ' z k) h'.mem_thetaSpace
    ⟨k₀, fun h0 ↦ hk₀ (congrFun h0 0)⟩
  choose t ht using hex
  have hdX : Dense (⋃ z, Set.range (φ z).val) :=
    hd.mono (Set.range_subset_iff.2 fun z ↦ Set.mem_iUnion.2 ⟨z, _, rfl⟩)
  -- `φ z` and `φ' z` lie over the same point of `Spec O`
  have hxy (z : V) :
      (φ z).val.appTop.hom.comp ((Scheme.ΓSpecIso (.of O)).inv ≫ (X ↘ Spec (.of O)).appTop).hom =
        (φ' z).val.appTop.hom.comp
          ((Scheme.ΓSpecIso (.of O)).inv ≫ (Y ↘ Spec (.of O)).appTop).hom := by
    have h1 := congrArg (fun f ↦ ((Scheme.ΓSpecIso (.of O)).inv ≫ f.appTop).hom)
      ((φ z).property.trans (φ' z).property.symm)
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_assoc] using h1
  -- the morphism `ψ_U` on `U`, from the common homogeneous coordinates `γ • θ' z`
  obtain ⟨ψU, hψU⟩ := InvertibleSheaf.exists_hom_iSup_nonvanishingLocus_of_dense ⟨M, ‹_›⟩ M'
    ((Scheme.ΓSpecIso (.of O)).inv ≫ (X ↘ Spec (.of O)).appTop).hom
    ((Scheme.ΓSpecIso (.of O)).inv ≫ (Y ↘ Spec (.of O)).appTop).hom hs' (s := t)
    (v := fun z k ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (γ * θ' z k))
    (fun z _ ↦ hdX z) hxy
    (fun z ↦ by simpa [ht] using h.isHomogeneousCoordinates_thetaEval z t)
    fun z ↦ h'.isHomogeneousCoordinates_mul z hγ
  -- the conjugates of `ψ_U` under composites of the `g a` glue
  have : IsSeparated (Y ↘ Spec (.of O)) := by
    rw [← M'.projectiveMap_appTop_toSpecCoeff s' hs' (Y ↘ Spec (.of O))]
    infer_instance
  have : Y.IsSeparated := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of O))
  obtain ⟨ψ, hψι⟩ := ψU.exists_ι_comp_eq_of_forall_preimage_le
    (g := fun a : D.riemannForm.dualSubmodule L ↦ g a) (g' := fun a ↦ g' (-(a : V)))
    (fun W hUW hW ↦ top_unique (hs.ge.trans (hcov t ht W (fun k ↦ (le_iSup _ k).trans hUW)
      fun a ha ↦ hW ⟨a, ha⟩))) hdX hψU fun a z ↦
      ⟨z + a, hg a a.property z, by rw [hg' _ (neg_mem a.property), add_neg_cancel_right]⟩
  have hψ (z : V) : (φ z).val ≫ ψ = (φ' z).val := by
    obtain ⟨p, hp, hpy⟩ := hψU z
    rw [← hp, Category.assoc, hψι, hpy]
  -- `ψ` lies over `O`, and is unique, as both hold on the dense points `φ z`
  have hψO : ψ ≫ Y ↘ Spec (.of O) = X ↘ Spec (.of O) :=
    ext_of_dense_iUnion_range_of_isSeparated (terminal.from _) (terminal.hom_ext _ _) _ hdX
      fun z ↦ by rw [reassoc_of% hψ z, (φ' z).property, (φ z).property]
  exact ⟨ψ, ⟨hψO, hψ⟩, fun ψ' hψ' ↦ ext_of_dense_iUnion_range_of_isSeparated
    (Y ↘ Spec (.of O)) (hψ'.1.trans hψO.symm) _ hdX fun z ↦ (hψ'.2 z).trans (hψ z).symm⟩

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
