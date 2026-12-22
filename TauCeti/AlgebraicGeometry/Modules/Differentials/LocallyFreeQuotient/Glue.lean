/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.Stalk
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.Unique
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.GlueQuotient

/-!
# Glueing locally free quotients of the differentials, and the stalk criterion

Let `X` be a reduced scheme locally of finite presentation over `Spec k` whose smooth locus of
dimension `d`, `X_sm^{(d)}`, is dense. A locally free quotient of rank `d` of `Ω_{X/k}` is bijective
on the stalks at the points of `X_sm^{(d)}`, so its kernel consists of the sections of `Ω_{X/k}`
vanishing on `X_sm^{(d)}`. Hence locally free quotients of rank `d` on the members of an open cover
glue to one on `X`, and `HasLocallyFreeQuotientOfDifferentials k X d` is a local condition.

Since a surjection `Ω[𝒪_{X,x}⁄k] → 𝒪_{X,x}^d` spreads out to a neighbourhood of `x`, the condition
can be tested on stalks: it holds if and only if such a surjection exists at every point of `X`.

Over a field `k`, the finiteness hypothesis is that `X` is locally of finite type: Mathlib then
derives `LocallyOfFinitePresentation` from `LocallyOfFiniteType` by an instance, since `Spec k` is
locally Noetherian (`AlgebraicGeometry.LocallyOfFinitePresentation.iff_locallyOfFiniteType`).

## Main results

* `hasLocallyFreeQuotientOfDifferentials_iff_forall_exists_open` and
  `hasLocallyFreeQuotientOfDifferentials_iff_of_iSup_eq_top`: the predicate is local;
* `hasLocallyFreeQuotientOfDifferentials_iff_of_openCover`: the predicate can be tested on the
  members of an open cover of `X` by schemes over `Spec k`;
* `hasLocallyFreeQuotientOfDifferentials_iff_forall_exists_surjective_stalk`: the stalk criterion.

## References

* A. Nobile, *Notes on Nash modification*, Section 2 and Proposition 2.3.
* D. Duarte and L. Núñez-Betancourt, *Nash blowups in prime characteristic*, Lemma 2.4.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance] Scheme.algebraOfOver

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of k))] [IsReduced X] {d : ℕ}

/-- For an open immersion `f : U ⟶ X` over `Spec k`, a locally free quotient of rank `d` of
`Ω_{U/k}`, seen as a quotient of the restriction of `Ω_{X/k}`, is injective on the stalks at the
points of `U` lying in the smooth locus of `X` of dimension `d`. -/
private theorem injective_stalkₗ_restrictIso_hom_comp {k : Type u} [CommRing k]
    {X U : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFinitePresentation (X ↘ Spec (.of k))]
    [U.Over (Spec (.of k))] (f : U ⟶ X) [IsOpenImmersion f] [f.IsOver (Spec (.of k))] {d : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank U d) (q : U.relativeDifferentials k ⟶ E.obj.obj) [Epi q]
    {y : U} (hy : f y ∈ smoothLocusOfDim k X d) :
    Function.Injective (((relativeDifferentialsRestrictIso k f).hom ≫ q).stalkₗ y) := by
  have : LocallyOfFinitePresentation (U ↘ Spec (.of k)) := by
    rw [← comp_over f (Spec (.of k))]
    infer_instance
  have hy' : y ∈ smoothLocusOfDim k U d := by
    rwa [← preimage_smoothLocusOfDim_eq k X f d]
  rw [Scheme.Modules.Hom.stalkₗ_comp, LinearMap.coe_comp]
  exact (stalkₗ_bijective_of_mem_smoothLocusOfDim E q hy').injective.comp
    (Scheme.Modules.Hom.stalkₗ_injective_of_mono _ y)

/-- **Glueing locally free quotients of the differentials.** On a reduced scheme `X` whose smooth
locus of dimension `d` is dense, `Ω_{X/k}` admits a locally free quotient of rank `d` if and only if
every point of `X` has an open neighbourhood `V` such that `Ω_{V/k}` admits one. -/
theorem hasLocallyFreeQuotientOfDifferentials_iff_forall_exists_open
    (hX : Dense (smoothLocusOfDim k X d : Set X)) :
    HasLocallyFreeQuotientOfDifferentials k X d ↔
      ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ HasLocallyFreeQuotientOfDifferentials k V d := by
  refine ⟨fun h x ↦ ⟨⊤, trivial, h.restrict ⊤⟩, fun h ↦ ?_⟩
  obtain ⟨E, q, hq, -⟩ := FiniteLocallyFreeSheaf.exists_epi_fixedRank_of_forall_exists_open
    (M := X.relativeDifferentials k) (r := d) hX fun x ↦ by
      obtain ⟨V, hxV, hV⟩ := h x
      obtain ⟨E, q, _⟩ := (hasLocallyFreeQuotientOfDifferentials_iff k V d).mp hV
      exact ⟨V, hxV, E, (relativeDifferentialsRestrictIso k V.ι).hom ≫ q, inferInstance,
        fun y hy ↦ injective_stalkₗ_restrictIso_hom_comp V.ι E q hy⟩
  exact (hasLocallyFreeQuotientOfDifferentials_iff k X d).mpr ⟨E, q, hq⟩

/-- On a reduced scheme `X` whose smooth locus of dimension `d` is dense, `Ω_{X/k}` admits a locally
free quotient of rank `d` if and only if its restriction to every member of a given covering family
of open subschemes does. -/
theorem hasLocallyFreeQuotientOfDifferentials_iff_of_iSup_eq_top
    (hX : Dense (smoothLocusOfDim k X d : Set X)) {ι : Type*} (V : ι → X.Opens)
    (hV : ⨆ i, V i = ⊤) :
    HasLocallyFreeQuotientOfDifferentials k X d ↔
      ∀ i, HasLocallyFreeQuotientOfDifferentials k (V i) d := by
  refine ⟨fun h i ↦ h.restrict (V i), fun h ↦ ?_⟩
  refine (hasLocallyFreeQuotientOfDifferentials_iff_forall_exists_open hX).mpr fun x ↦ ?_
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hV.ge (TopologicalSpace.Opens.mem_top x))
  exact ⟨V i, hi, h i⟩

/-- On a reduced scheme `X` whose smooth locus of dimension `d` is dense, `Ω_{X/k}` admits a locally
free quotient of rank `d` if and only if `Ω_{U/k}` does for every member `U` of a given open cover
of `X` by schemes over `Spec k`. -/
theorem hasLocallyFreeQuotientOfDifferentials_iff_of_openCover
    (hX : Dense (smoothLocusOfDim k X d : Set X)) (𝒰 : X.OpenCover)
    [∀ i, (𝒰.X i).Over (Spec (.of k))] [∀ i, (𝒰.f i).IsOver (Spec (.of k))] :
    HasLocallyFreeQuotientOfDifferentials k X d ↔
      ∀ i, HasLocallyFreeQuotientOfDifferentials k (𝒰.X i) d := by
  refine ⟨fun h i ↦ h.of_isOpenImmersion (𝒰.f i), fun h ↦ ?_⟩
  refine (hasLocallyFreeQuotientOfDifferentials_iff_of_iSup_eq_top hX
    (fun i ↦ (𝒰.f i).opensRange) 𝒰.iSup_opensRange).mpr fun i ↦ ?_
  have : (𝒰.f i).isoOpensRange.inv.IsOver (Spec (.of k)) :=
    ⟨by rw [Iso.inv_comp_eq, ← comp_over (𝒰.f i) (Spec (.of k)),
      ← comp_over (𝒰.f i).opensRange.ι (Spec (.of k)), Scheme.Hom.isoOpensRange_hom_ι_assoc]⟩
  exact (h i).of_isOpenImmersion (𝒰.f i).isoOpensRange.inv

/-- **The stalk criterion for locally free quotients of the differentials.** On a reduced scheme `X`
whose smooth locus of dimension `d` is dense, `Ω_{X/k}` admits a locally free quotient of rank `d`
if and only if at every point `x` there is a surjective `𝒪_{X,x}`-linear map
`Ω[𝒪_{X,x}⁄k] → 𝒪_{X,x}^d`. -/
theorem hasLocallyFreeQuotientOfDifferentials_iff_forall_exists_surjective_stalk
    (hX : Dense (smoothLocusOfDim k X d : Set X)) :
    HasLocallyFreeQuotientOfDifferentials k X d ↔
      ∀ x : X, ∃ g : Ω[X.presheaf.stalk x⁄k] →ₗ[X.presheaf.stalk x]
        (Fin d → X.presheaf.stalk x), Function.Surjective g := by
  refine ⟨fun h x ↦ h.exists_surjective_stalk x, fun h ↦ ?_⟩
  refine (hasLocallyFreeQuotientOfDifferentials_iff_forall_exists_open hX).mpr fun x ↦ ?_
  obtain ⟨g, hg⟩ := h x
  exact exists_mem_hasLocallyFreeQuotientOfDifferentials_of_surjective x g hg

end TauCeti.AlgebraicGeometry
