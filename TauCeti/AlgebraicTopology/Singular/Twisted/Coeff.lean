/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic

/-!
# Simplex coefficients and support of twisted singular chains

Each degree of the twisted singular chain complex `twistedChainComplex L` is the coproduct, over
singular `k`-simplices `σ`, of the fibre of `L` at `initialVertex σ`. Projecting onto the summand
of a simplex `ρ` gives the coefficient morphism `twistedChainComplexCoeff L ρ`.

This file develops the coefficient projections of twisted singular chains: extensionality by
coefficients (`twistedChainComplex_ext_coeff`), finite support
(`finite_support_twistedChainComplexCoeff`), finite-sum reconstruction
(`sum_ιTwistedChainComplex_twistedChainComplexCoeff`,
`finsum_ιTwistedChainComplex_twistedChainComplexCoeff`), the total coefficient of the single
simplex chains of an arbitrary family of coefficients
(`finsum_twistedChainComplexCoeff_ιTwistedChainComplex_support`), preservation of support under the
boundary map (`range_simplexMap_subset_of_twistedChainComplexCoeff_d_ne_zero`), and compatibility
with the chain map induced by an injective continuous map
(`twistedChainComplexMap_f_comp_twistedChainComplexCoeff`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits

open scoped Simplicial

universe u v w

namespace TauCeti

namespace LocalCoefficientSystem

variable {R : Type u} [Ring R] {X Y : TopCat.{v}}

section Coeff

variable (L : LocalCoefficientSystem.{u, v, max v w} R X) {k : ℕ}

open Classical in
/-- The coefficient of a twisted chain on a singular `k`-simplex `ρ`: the projection of the
coproduct of simplex fibres onto the summand of `ρ`. -/
def twistedChainComplexCoeff (ρ : (TopCat.toSSet.obj X) _⦋k⦌) :
    (twistedChainComplex L).X k ⟶ L.obj (initialVertex ρ) :=
  twistedChainComplexDesc L fun σ ↦ if h : σ = ρ then eqToHom (by rw [h]) else 0

/-- The coefficient on `ρ` of a chain supported on `ρ` is its coefficient. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_twistedChainComplexCoeff (ρ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ιTwistedChainComplex L k ρ ≫ twistedChainComplexCoeff L ρ = 𝟙 _ := by
  simp [twistedChainComplexCoeff]

/-- The coefficient on `ρ` of a chain supported on a different simplex vanishes. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_twistedChainComplexCoeff_of_ne {σ ρ : (TopCat.toSSet.obj X) _⦋k⦌}
    (h : σ ≠ ρ) : ιTwistedChainComplex L k σ ≫ twistedChainComplexCoeff L ρ = 0 := by
  simp [twistedChainComplexCoeff, h]

/-- The coefficient on `ρ` of a chain supported on `ρ` is its coefficient. -/
@[simp]
lemma twistedChainComplexCoeff_ιTwistedChainComplex_apply (ρ : (TopCat.toSSet.obj X) _⦋k⦌)
    (x : L.obj (initialVertex ρ)) :
    (twistedChainComplexCoeff L ρ).hom ((ιTwistedChainComplex L k ρ).hom x) = x :=
  congrArg (fun f ↦ f.hom x) (ιTwistedChainComplex_twistedChainComplexCoeff L ρ)

/-- The coefficient on `ρ` of a chain supported on a different simplex vanishes. -/
@[simp]
lemma twistedChainComplexCoeff_ιTwistedChainComplex_apply_of_ne
    {σ ρ : (TopCat.toSSet.obj X) _⦋k⦌} (h : σ ≠ ρ) (x : L.obj (initialVertex σ)) :
    (twistedChainComplexCoeff L ρ).hom ((ιTwistedChainComplex L k σ).hom x) = 0 :=
  congrArg (fun f ↦ f.hom x) (ιTwistedChainComplex_twistedChainComplexCoeff_of_ne L h)

/-- A chain supported on a single simplex `τ` only has a nonzero coefficient on `τ`. -/
lemma eq_of_twistedChainComplexCoeff_ιTwistedChainComplex_ne_zero
    {σ τ : (TopCat.toSSet.obj X) _⦋k⦌} {x : L.obj (initialVertex τ)}
    (h : (twistedChainComplexCoeff L σ).hom ((ιTwistedChainComplex L k τ).hom x) ≠ 0) : τ = σ :=
  by_contra fun hne ↦ h (twistedChainComplexCoeff_ιTwistedChainComplex_apply_of_ne L hne _)

/-- Summing a family of additive maps out of the simplex fibres against the coefficients of a
finite sum of chains, each supported on one simplex, applies the maps summand by summand. -/
lemma finsum_twistedChainComplexCoeff_sum {M : Type*} [AddCommMonoid M]
    (g : ∀ τ : (TopCat.toSSet.obj X) _⦋k⦌, L.obj (initialVertex τ) →+ M) {ι : Type*}
    (s : Finset ι) (σ : ι → (TopCat.toSSet.obj X) _⦋k⦌) (x : ∀ i, L.obj (initialVertex (σ i))) :
    ∑ᶠ τ, g τ ((twistedChainComplexCoeff L τ).hom (∑ i ∈ s, (ιTwistedChainComplex L k (σ i)).hom
      (x i))) = ∑ i ∈ s, g (σ i) (x i) := by
  have hsingle : ∀ i, ∑ᶠ τ, g τ ((twistedChainComplexCoeff L τ).hom
      ((ιTwistedChainComplex L k (σ i)).hom (x i))) = g (σ i) (x i) := fun i ↦ by
    rw [finsum_eq_single _ (σ i) fun τ hτ ↦ by
      rw [twistedChainComplexCoeff_ιTwistedChainComplex_apply_of_ne L (Ne.symm hτ), map_zero],
      twistedChainComplexCoeff_ιTwistedChainComplex_apply]
  simp_rw [map_sum]
  rw [← sum_finsum_comm _ _ fun i _ ↦ (Set.finite_singleton (σ i)).subset fun τ hτ ↦
    Set.mem_singleton_iff.2 <| by_contra fun h ↦ hτ <| by
      simp only [twistedChainComplexCoeff_ιTwistedChainComplex_apply_of_ne L (Ne.symm h),
        map_zero]]
  exact Finset.sum_congr rfl fun i _ ↦ hsingle i

open Classical in
/-- The coefficient projections factor through the identification of a degree of the twisted
chain complex with the direct sum of the simplex fibres. -/
private lemma twistedChainComplexCoeff_eq_component (ρ : (TopCat.toSSet.obj X) _⦋k⦌) :
    twistedChainComplexCoeff L ρ =
      (eqToIso (twistedChainComplex_X L k) ≪≫ ModuleCat.coprodIsoDirectSum _).hom ≫
        ModuleCat.ofHom (DirectSum.component R _
          (fun σ : (TopCat.toSSet.obj X) _⦋k⦌ ↦ L.obj (initialVertex σ)) ρ) := by
  refine twistedChainComplex_hom_ext L fun σ ↦ ?_
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, ιTwistedChainComplex_eqToHom_assoc]
  rw [← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom, ← ModuleCat.ofHom_comp]
  by_cases h : σ = ρ
  · subst h
    simp
  · simp [ιTwistedChainComplex_twistedChainComplexCoeff_of_ne L h, DirectSum.component_comp_lof, h]

/-- A twisted chain is determined by its coefficients. -/
lemma twistedChainComplex_ext_coeff {y y' : (twistedChainComplex L).X k}
    (h : ∀ ρ, (twistedChainComplexCoeff L ρ).hom y = (twistedChainComplexCoeff L ρ).hom y') :
    y = y' := by
  classical
  let e := eqToIso (twistedChainComplex_X L k) ≪≫ ModuleCat.coprodIsoDirectSum
    (fun σ : (TopCat.toSSet.obj X) _⦋k⦌ ↦ L.obj (initialVertex σ))
  refine (ModuleCat.mono_iff_injective e.hom).1 inferInstance
    (DirectSum.ext_component R fun ρ ↦ ?_)
  simpa only [twistedChainComplexCoeff_eq_component, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom] using h ρ

/-- A twisted chain has only finitely many nonzero coefficients. -/
lemma finite_support_twistedChainComplexCoeff (y : (twistedChainComplex L).X k) :
    {ρ : (TopCat.toSSet.obj X) _⦋k⦌ | (twistedChainComplexCoeff L ρ).hom y ≠ 0}.Finite := by
  classical
  let e := eqToIso (twistedChainComplex_X L k) ≪≫ ModuleCat.coprodIsoDirectSum
    (fun σ : (TopCat.toSSet.obj X) _⦋k⦌ ↦ L.obj (initialVertex σ))
  refine (e.hom.hom y).support.finite_toSet.subset fun ρ hρ ↦ ?_
  simpa [twistedChainComplexCoeff_eq_component, e, ← DirectSum.apply_eq_component] using hρ

/-- The coefficient on `τ` of a finite sum of chains, each supported on a single simplex of `s`, is
the summand on `τ`, provided that this summand vanishes when `τ ∉ s`. -/
lemma twistedChainComplexCoeff_sum_ιTwistedChainComplex_apply
    {s : Finset ((TopCat.toSSet.obj X) _⦋k⦌)}
    (f : ∀ σ : (TopCat.toSSet.obj X) _⦋k⦌, L.obj (initialVertex σ))
    {τ : (TopCat.toSSet.obj X) _⦋k⦌} (hτ : τ ∉ s → f τ = 0) :
    (twistedChainComplexCoeff L τ).hom (∑ σ ∈ s, (ιTwistedChainComplex L k σ).hom (f σ)) = f τ := by
  rw [map_sum]
  by_cases hτs : τ ∈ s
  · rw [Finset.sum_eq_single_of_mem τ hτs fun σ _ h ↦
      twistedChainComplexCoeff_ιTwistedChainComplex_apply_of_ne L h _,
      twistedChainComplexCoeff_ιTwistedChainComplex_apply]
  · rw [Finset.sum_eq_zero fun σ hσ ↦ twistedChainComplexCoeff_ιTwistedChainComplex_apply_of_ne L
      (fun (h : σ = τ) ↦ hτs (h ▸ hσ)) _, hτ hτs]

/-- A twisted chain is the sum of the chains supported on single simplices carrying its
coefficients, over any finite set of simplices containing all those with nonzero coefficient. -/
lemma sum_ιTwistedChainComplex_twistedChainComplexCoeff (y : (twistedChainComplex L).X k)
    {s : Finset ((TopCat.toSSet.obj X) _⦋k⦌)}
    (hs : ∀ ρ, (twistedChainComplexCoeff L ρ).hom y ≠ 0 → ρ ∈ s) :
    ∑ ρ ∈ s, (ιTwistedChainComplex L k ρ).hom ((twistedChainComplexCoeff L ρ).hom y) = y :=
  twistedChainComplex_ext_coeff L fun τ ↦
    twistedChainComplexCoeff_sum_ιTwistedChainComplex_apply L _ fun hτ ↦ not_not.1 (mt (hs τ) hτ)

/-- A twisted chain is the finite sum of the chains supported on single simplices given by its
coefficients. -/
lemma finsum_ιTwistedChainComplex_twistedChainComplexCoeff (y : (twistedChainComplex L).X k) :
    ∑ᶠ σ, (ιTwistedChainComplex L k σ).hom ((twistedChainComplexCoeff L σ).hom y) = y := by
  refine twistedChainComplex_ext_coeff L fun ρ ↦ ?_
  rw [map_finsum _ ((finite_support_twistedChainComplexCoeff L y).subset fun σ hσ h ↦
      hσ (by simp [h])),
    finsum_eq_single _ ρ fun σ hσ ↦
      twistedChainComplexCoeff_ιTwistedChainComplex_apply_of_ne L hσ _,
    twistedChainComplexCoeff_ιTwistedChainComplex_apply]

/-- For a family `c` of coefficients on the `k`-simplices, possibly nonzero on infinitely many of
them, the chains supported on single simplices with the nonzero coefficients of `c` have total
coefficient `c ρ` on each simplex `ρ`. -/
lemma finsum_twistedChainComplexCoeff_ιTwistedChainComplex_support
    (c : ∀ σ : (TopCat.toSSet.obj X) _⦋k⦌, L.obj (initialVertex σ))
    (ρ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ∑ᶠ i : {σ // c σ ≠ 0}, (twistedChainComplexCoeff L ρ).hom
      ((ιTwistedChainComplex L k i.val).hom (c i.val)) = c ρ := by
  by_cases hρ : c ρ = 0
  · rw [hρ, finsum_eq_zero_of_forall_eq_zero fun i ↦
      twistedChainComplexCoeff_ιTwistedChainComplex_apply_of_ne L
        (fun h ↦ i.property (h ▸ hρ)) _]
  · rw [finsum_eq_single _ ⟨ρ, hρ⟩ fun i hi ↦
      twistedChainComplexCoeff_ιTwistedChainComplex_apply_of_ne L
        (fun h ↦ hi (Subtype.ext h)) _]
    exact twistedChainComplexCoeff_ιTwistedChainComplex_apply L ρ (c ρ)

/-- The coefficient on a `k`-simplex `ρ` of the boundary of a chain supported on a
`(k + 1)`-simplex `σ` vanishes unless `ρ` is a face of `σ`. -/
lemma ιTwistedChainComplex_d_twistedChainComplexCoeff_of_forall_ne
    {ρ : (TopCat.toSSet.obj X) _⦋k⦌} {σ : (TopCat.toSSet.obj X) _⦋k + 1⦌}
    (h : ∀ i : Fin (k + 2), (TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ ≠ ρ) :
    ιTwistedChainComplex L (k + 1) σ ≫ (twistedChainComplex L).d (k + 1) k ≫
      twistedChainComplexCoeff L ρ = 0 := by
  simp [Preadditive.sum_comp, ιTwistedChainComplex_twistedChainComplexCoeff_of_ne L (h _)]

/-- The coefficient on `ρ` of the twisted boundary of a chain supported on `σ` vanishes unless `ρ`
is a face of `σ`. -/
lemma twistedChainComplexCoeff_d_ιTwistedChainComplex_apply_of_forall_ne
    {ρ : (TopCat.toSSet.obj X) _⦋k⦌} {σ : (TopCat.toSSet.obj X) _⦋k + 1⦌}
    (h : ∀ i : Fin (k + 2), (TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ ≠ ρ)
    (x : L.obj (initialVertex σ)) :
    (twistedChainComplexCoeff L ρ).hom (((twistedChainComplex L).d (k + 1) k).hom
      ((ιTwistedChainComplex L (k + 1) σ).hom x)) = 0 :=
  congrArg (fun f ↦ f.hom x) (ιTwistedChainComplex_d_twistedChainComplexCoeff_of_forall_ne L h)

/-- The twisted boundary of a chain supported in a set `s` is supported in `s`. -/
lemma range_simplexMap_subset_of_twistedChainComplexCoeff_d_ne_zero
    {z : (twistedChainComplex L).X (k + 1)} {s : Set X}
    (hz : ∀ σ, (twistedChainComplexCoeff L σ).hom z ≠ 0 → Set.range (TopCat.simplexMap σ) ⊆ s)
    {ρ : (TopCat.toSSet.obj X) _⦋k⦌}
    (hρ : (twistedChainComplexCoeff L ρ).hom (((twistedChainComplex L).d (k + 1) k).hom z) ≠ 0) :
    Set.range (TopCat.simplexMap ρ) ⊆ s := by
  -- Expand `z` as the finite sum of its single-simplex parts; some summand contributes to `ρ`.
  have hfin := finite_support_twistedChainComplexCoeff L z
  rw [← finsum_ιTwistedChainComplex_twistedChainComplexCoeff L z,
    map_finsum _ (hfin.subset fun σ hσ h ↦ hσ (by simp only [h, map_zero])),
    map_finsum _ (hfin.subset fun σ hσ h ↦ hσ (by simp only [h, map_zero]))] at hρ
  obtain ⟨σ, hσ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hρ)
  have hσz : (twistedChainComplexCoeff L σ).hom z ≠ 0 := fun h ↦
    hσ (by rw [h, map_zero, map_zero, map_zero])
  -- That summand is supported on `σ`, so `ρ` is a face of `σ`.
  obtain ⟨i, rfl⟩ :
      ∃ i : Fin (k + 2), (TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ = ρ := by
    by_contra! hne
    exact hσ (twistedChainComplexCoeff_d_ιTwistedChainComplex_apply_of_forall_ne L hne _)
  exact (TopCat.range_simplexMap_map_subset _ σ).trans (hz σ hσz)

end Coeff

section Map

variable (f : X ⟶ Y) (L : LocalCoefficientSystem.{u, v, max v w} R Y)

/-- Along an injective map, the coefficient of a pushed-forward chain on the image of a simplex
is the coefficient of the original chain on that simplex. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexMap_f_comp_twistedChainComplexCoeff [Mono f] {k : ℕ}
    (τ : (TopCat.toSSet.obj X) _⦋k⦌) :
    (twistedChainComplexMap f L).f k ≫
        twistedChainComplexCoeff L ((TopCat.toSSet.map f).app _ τ) =
      twistedChainComplexCoeff ((pullback f.hom).obj L) τ := by
  refine twistedChainComplex_hom_ext _ fun σ ↦ ?_
  rw [ιTwistedChainComplex_twistedChainComplexMap_f_assoc]
  -- The fibres of `L` at the image vertex and of the pullback at the original vertex agree only
  -- definitionally, so the two sides are compared through `Eq.trans` rather than rewriting.
  by_cases h : σ = τ
  · subst h
    exact (ιTwistedChainComplex_twistedChainComplexCoeff L _).trans
      (ιTwistedChainComplex_twistedChainComplexCoeff ((pullback f.hom).obj L) σ).symm
  · exact (ιTwistedChainComplex_twistedChainComplexCoeff_of_ne L
      fun h' ↦ h (injective_of_mono ((TopCat.toSSet.map f).app _) h')).trans
        (ιTwistedChainComplex_twistedChainComplexCoeff_of_ne ((pullback f.hom).obj L) h).symm

/-- Along an injective map, the coefficient of a pushed-forward chain on the image of a simplex
is the coefficient of the original chain on that simplex. -/
@[simp]
lemma twistedChainComplexCoeff_twistedChainComplexMap_f_apply [Mono f] {k : ℕ}
    (τ : (TopCat.toSSet.obj X) _⦋k⦌) (c : ((pullback f.hom).obj L).twistedChainComplex.X k) :
    (twistedChainComplexCoeff L ((TopCat.toSSet.map f).app _ τ)).hom
        (((twistedChainComplexMap f L).f k).hom c) =
      (twistedChainComplexCoeff ((pullback f.hom).obj L) τ).hom c :=
  congrArg (fun φ ↦ φ.hom c) (twistedChainComplexMap_f_comp_twistedChainComplexCoeff f L τ)

end Map

end LocalCoefficientSystem

end TauCeti
