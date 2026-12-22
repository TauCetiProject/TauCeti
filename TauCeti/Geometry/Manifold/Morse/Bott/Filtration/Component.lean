/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Filtration
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Single-value bands and component complexes of the Bott filtration

When all critical components in an order-connected set `s` of values share the same critical value,
there are no trajectories between them
(`TauCeti.BottChainData.restrict_differential_apply_of_value_eq`), so the Bott complex of `s` is
the direct sum of the Bott complexes `TauCeti.BottChainData.componentComplex` of its individual
components (`TauCeti.BottChainData.isBilimitComplexOnBicone`).

The Bott complex of a single component `C` has in total degree `n` the chains of degree `n - λ_C`
on `C` (`TauCeti.BottChainData.mem_totalDegree_restrictGrading_eq_iff`), with differential
`(-1)^λ_C ∂`, so its homology in total degree `n` is the homology `H_(n - λ_C)(C)` of the chain
complex `TauCeti.BottChainData.componentChains` of the chains on `C` with the boundary `∂`
(`TauCeti.BottChainData.componentComplexHomologyIso`, up to a universe lift). Consequently, if a
band of the critical-value filtration (`TauCeti.Geometry.Manifold.Morse.Bott.Filtration`) contains
a single critical value, the first page of the critical-value spectral sequence at `(p, q)` with
`p + q = -n` is `E_(p,q) = ⊕_(C in the band) H_(n - λ_C)(C)`, the direct sum of the shifted
homologies of its components (`TauCeti.BottChainData.spectralSequenceFirstPageXIsoBiproduct`).

## Main declarations

* `TauCeti.BottChainData.restrict_differential_apply_of_value_eq`: a band with a single critical
  value carries no trajectories.
* `TauCeti.BottChainData.componentChains`, `TauCeti.BottChainData.componentComplex`,
  `TauCeti.BottChainData.componentComplexHomologyIso`: the chain complex of a single component, its
  Bott complex, and the shifted homology identification.
* `TauCeti.BottChainData.complexOnBicone`, `TauCeti.BottChainData.isBilimitComplexOnBicone`,
  `TauCeti.BottChainData.homologyComplexOnIsoBiproduct`: direct-sum decomposition of a single-value
  band and its homology.
* `TauCeti.BottChainData.spectralSequenceFirstPageXIsoBiproduct`: the first page of the
  critical-value spectral sequence for a band with a single critical value.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
-/

public section

open CategoryTheory Limits HomologicalComplex Set

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] {ι : Type*} {M : ι → Type*} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] [Fintype ι] (B : BottChainData R ι M)
  (v : ι → ℝ) (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)

/-- **A band with a single value carries no trajectories.** If all values in `s` agree, no
pushforward joins two components with value in `s`, so the Bott differential of these components
is the internal boundary `(-1)^λ_C ∂` of each of them. -/
theorem restrict_differential_apply_of_value_eq (s : Set ℝ) [s.OrdConnected]
    [DecidablePred (· ∈ s)] (hs : ∀ C D, v C ∈ s → v D ∈ s → v C = v D) (x : ∀ C, M C)
    (D : ι) :
    (B.restrict (fun C ↦ v C ∈ s)
        (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv s)).differential x D =
      (B.rank D : ℤ).negOnePow • B.boundary D (x D) := by
  rw [restrict_differential_apply, add_eq_left]
  refine Finset.sum_eq_zero fun C _ ↦ ?_
  split_ifs with h
  · rw [correspondence_apply, hv C D (hs C D h.1 h.2).le, LinearMap.zero_apply, smul_zero]
  · rfl

variable {S : ∀ C, ℤ → Submodule R (M C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))

/-! ### The components of a band with a single value -/

section Component

include hv in
/-- No broken trajectory leaves and returns to a single component, as nonzero pushforwards
strictly lower the value. -/
theorem pushforward_comp_pushforward_eq_zero_of_eq (C : ι) (D E F : ι) (hD : D = C)
    (hF : F = C) (_ : ¬E = C) : B.pushforward E F ∘ₗ B.pushforward D E = 0 := by
  rw [hD, hF]
  by_cases h : v C ≤ v E
  · rw [hv C E h, LinearMap.comp_zero]
  · rw [hv E C (not_le.1 h).le, LinearMap.zero_comp]

/-- **The chain complex of a component** `C`: the chains `S C j` of degree `j` on `C`, with the
internal boundary `∂` of `C`. -/
-- The body is exposed so that the terms of the complex compute to the chains of each degree,
-- which the identification `TauCeti.BottChainData.componentComplexHomologyIso` is built on.
@[expose]
noncomputable def componentChains (C : ι) : ChainComplex (ModuleCat R) ℤ :=
  ChainComplex.of (fun j ↦ ModuleCat.of R (S C j))
    (fun j ↦ ModuleCat.ofHom ((B.boundary C).restrict fun x hx ↦ by
      simpa using hboundary C (j + 1) x hx))
    (fun j ↦ by
      ext x : 2
      exact Subtype.ext (LinearMap.congr_fun (B.boundary_comp_boundary C) x.val))

/-- The term of the chain complex of `C` in degree `j` consists of the chains of degree `j` on
`C`. -/
theorem componentChains_X (C : ι) (j : ℤ) :
    (B.componentChains hboundary C).X j = ModuleCat.of R (S C j) := (rfl)

/-- The differential of the chain complex of `C` is the boundary of `C`. -/
theorem componentChains_d_apply (C : ι) {i k : ℤ} (hik : i = k + 1) (x : S C i) :
    ((((B.componentChains hboundary C).d i k).hom x : S C k)).val = B.boundary C x.val := by
  subst hik
  simp only [componentChains, ChainComplex.of_d, ModuleCat.hom_ofHom]
  exact LinearMap.coe_restrict_apply _ _

variable [DecidableEq ι]

/-- **The Bott complex of a single component** `C`: its chains in total degree `n` are the chains
of degree `n - λ_C` on `C`, with differential `(-1)^λ_C ∂`. -/
noncomputable abbrev componentComplex (C : ι) : ChainComplex (ModuleCat R) ℤ :=
  B.chainComplexOn (· = C) (B.pushforward_comp_pushforward_eq_zero_of_eq v hv C) hboundary
    hpushforward

/-- **The Bott data of a single component** `C`: the boundary of `C`, and no pushforwards. -/
abbrev componentData (C : ι) : BottChainData R ι M :=
  B.restrict (· = C) (B.pushforward_comp_pushforward_eq_zero_of_eq v hv C)

/-- The differential of the Bott complex of a single component `C` is `(-1)^λ_C ∂`. -/
theorem componentComplex_d_apply (C : ι) {i k : ℤ} (hik : i = k + 1)
    (x : (B.componentData v hv C).totalDegree (restrictGrading (· = C) S) i) :
    (((B.componentComplex v hv hboundary hpushforward C).d i k).hom x :
        (B.componentData v hv C).totalDegree (restrictGrading (· = C) S) k).val C =
      (B.rank C : ℤ).negOnePow • B.boundary C (x.val C) := by
  subst hik
  rw [chainComplexOn_d_apply, restrict_differential_apply, add_eq_left]
  refine Finset.sum_eq_zero fun D _ ↦ ?_
  split_ifs with hD
  · rw [hD.1, correspondence_apply, hv C C le_rfl, LinearMap.zero_apply, smul_zero]
  · rfl

/-- The short complex of the Bott complex of a single component `C` in total degree `n` is that of
the chain complex of `C` in degree `n - λ_C`, lifted to the universe of the Bott complex:
evaluation at `C`, multiplied by `(-1)^λ_C` in total degree `n`, identifies the differential
`(-1)^λ_C ∂` with `∂`. -/
noncomputable def componentComplexScIso (C : ι) (n : ℤ) :
    (B.componentComplex v hv hboundary hpushforward C).sc' (n + 1) n (n - 1) ≅
      ((B.componentChains hboundary C).sc' (n - B.rank C + 1) (n - B.rank C)
        (n - B.rank C - 1)).map (ModuleCat.uliftFunctor R) :=
  ShortComplex.isoMk
    (((B.componentData v hv C).componentTotalDegreeEquiv C 1
      (by rw [restrict_rank]; ring : _ = n - B.rank C + 1)).trans
        ULift.moduleEquiv.symm).toModuleIso
    (((B.componentData v hv C).componentTotalDegreeEquiv C (B.rank C : ℤ).negOnePow
      (by rw [restrict_rank] : _ = n - B.rank C)).trans ULift.moduleEquiv.symm).toModuleIso
    (((B.componentData v hv C).componentTotalDegreeEquiv C 1
      (by rw [restrict_rank]; ring : _ = n - B.rank C - 1)).trans
        ULift.moduleEquiv.symm).toModuleIso
    (ModuleCat.hom_ext (LinearMap.ext fun (x : (B.componentData v hv C).totalDegree
        (restrictGrading (· = C) S) (n + 1)) ↦ ULift.ext (Subtype.ext (by
      -- On chains, the square states `∂ (x C) = (-1)^λ_C • (-1)^λ_C • ∂ (x C)`; the terms of the
      -- complexes are the modules of chains only after unfolding, so `change` states it there.
      change (((B.componentChains hboundary C).d (n - B.rank C + 1) (n - B.rank C)).hom
          ((B.componentData v hv C).componentTotalDegreeEquiv C 1
            (by rw [restrict_rank]; ring : _ = n - B.rank C + 1) x) : S C _).val =
        ((B.componentData v hv C).componentTotalDegreeEquiv C (B.rank C : ℤ).negOnePow
          (by rw [restrict_rank] : _ = n - B.rank C)
          (((B.componentComplex v hv hboundary hpushforward C).d (n + 1) n).hom x) : M C)
      rw [B.componentChains_d_apply hboundary C rfl, componentTotalDegreeEquiv_apply_coe]
      refine Eq.trans ?_ ((B.componentData v hv C).componentTotalDegreeEquiv_apply_coe C
        (B.rank C : ℤ).negOnePow _ _).symm
      rw [B.componentComplex_d_apply v hv hboundary hpushforward C rfl, smul_smul,
        Int.units_mul_self, one_smul, one_smul]))))
    (ModuleCat.hom_ext (LinearMap.ext fun (x : (B.componentData v hv C).totalDegree
        (restrictGrading (· = C) S) n) ↦ ULift.ext (Subtype.ext (by
      -- On chains, the square states `∂ ((-1)^λ_C • x C) = (-1)^λ_C • ∂ (x C)`; as above, the
      -- terms of the complexes are the modules of chains only after unfolding, so `change` states
      -- it there.
      change (((B.componentChains hboundary C).d (n - B.rank C) (n - B.rank C - 1)).hom
          ((B.componentData v hv C).componentTotalDegreeEquiv C (B.rank C : ℤ).negOnePow
            (by rw [restrict_rank] : _ = n - B.rank C) x) : S C _).val =
        ((B.componentData v hv C).componentTotalDegreeEquiv C 1
          (by rw [restrict_rank]; ring : _ = n - B.rank C - 1)
          (((B.componentComplex v hv hboundary hpushforward C).d n (n - 1)).hom x) : M C)
      rw [B.componentChains_d_apply hboundary C (by ring), componentTotalDegreeEquiv_apply_coe]
      refine Eq.trans ?_ ((B.componentData v hv C).componentTotalDegreeEquiv_apply_coe C 1 _ _).symm
      rw [B.componentComplex_d_apply v hv hboundary hpushforward C (by ring), one_smul,
        LinearMap.map_smul_of_tower]))))

/-- In total degree `n`, the identification `TauCeti.BottChainData.componentComplexScIso`
evaluates a chain at `C` and multiplies it by `(-1)^λ_C`. -/
theorem componentComplexScIso_hom_τ₂_apply (C : ι) (n : ℤ)
    (x : (B.componentData v hv C).totalDegree (restrictGrading (· = C) S) n) :
    Subtype.val (p := (· ∈ S C (n - B.rank C)))
        ((B.componentComplexScIso v hv hboundary hpushforward C n).hom.τ₂.hom x).down =
      (B.rank C : ℤ).negOnePow • x.val C :=
  (B.componentData v hv C).componentTotalDegreeEquiv_apply_coe C (B.rank C : ℤ).negOnePow _ x

/-- **The homology of the Bott complex of a single component** `C` in total degree `n` is the
homology `H_(n - λ_C)(C)` of the chains on `C`, lifted to the universe of the Bott complex
(`TauCeti.BottChainData.componentComplexScIso`). -/
noncomputable def componentComplexHomologyIso (C : ι) (n : ℤ) :
    (B.componentComplex v hv hboundary hpushforward C).homology n ≅
      (ModuleCat.uliftFunctor R).obj ((B.componentChains hboundary C).homology (n - B.rank C)) :=
  (B.componentComplex v hv hboundary hpushforward C).homologyIsoSc' (n + 1) n (n - 1)
      (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (B.componentComplexScIso v hv hboundary hpushforward C n) ≪≫
    ((B.componentChains hboundary C).sc' _ _ _).mapHomologyIso (ModuleCat.uliftFunctor R) ≪≫
    (ModuleCat.uliftFunctor R).mapIso ((B.componentChains hboundary C).homologyIsoSc'
      (n - B.rank C + 1) (n - B.rank C) (n - B.rank C - 1) (by simp) (by simp)).symm

variable (s : Set ℝ) [s.OrdConnected] [DecidablePred (· ∈ s)]
  (hs : ∀ C D, v C ∈ s → v D ∈ s → v C = v D)

/-- The bicone exhibiting the Bott complex of the components with value in `s`, all of the same
value, as the direct sum of the Bott complexes of these components: the inclusions of the single
components and the projections onto them. -/
-- The body is exposed so that the vertex, projections and inclusions of the bicone, stated by the
-- `@[simps]` lemmas, are the complex of the band and the restrictions to and inclusions of its
-- components.
@[expose, simps]
noncomputable def complexOnBicone :
    Bicone fun C : {C // v C ∈ s} ↦ B.componentComplex v hv hboundary hpushforward C.val where
  pt := B.complexOn v hv hboundary hpushforward s
  π C := B.chainComplexOnRestriction _ _ hboundary hpushforward _
    (fun _ hD ↦ hD ▸ C.property) fun D E hD hE _ ↦ hv D E (hs D E hD (hE ▸ C.property)).le
  ι C := B.chainComplexOnInclusion _ _ hboundary hpushforward _
    (fun _ hD ↦ hD ▸ C.property) fun D E hD hE _ ↦ hv D E (hs D E (hD ▸ C.property) hE).le
  ι_π C D := by
    ext k x : 3
    rw [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    split_ifs with h
    · subst h
      rw [eqToHom_refl, id_f, ModuleCat.hom_id, LinearMap.id_apply]
      refine Subtype.ext ?_
      -- The terms of `chainComplexOn` compute to the total-degree submodules only after unfolding,
      -- so `erw` is needed to rewrite under `Subtype.val`.
      erw [chainComplexOnRestriction_f_apply_coe, chainComplexOnInclusion_f_apply_coe]
      exact B.restrictProj_eq_self _ _ x.property
    · rw [zero_f, ModuleCat.hom_zero, LinearMap.zero_apply]
      refine Subtype.ext (funext fun E ↦ ?_)
      erw [chainComplexOnRestriction_f_apply_coe, chainComplexOnInclusion_f_apply_coe,
        ZeroMemClass.coe_zero, Pi.zero_apply]
      by_cases hE : E = D.val
      · subst hE
        simp only [restrictProj_apply, ite_true]
        exact B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property
          fun h' ↦ h (Subtype.ext h'.symm)
      · simp [hE]

/-- The bicone of the components with value in `s` is a direct sum: the chains on the components
with value in `s` are the sums of their projections to the single components. -/
noncomputable def isBilimitComplexOnBicone :
    (B.complexOnBicone v hv hboundary hpushforward s hs).IsBilimit :=
  isBilimitOfTotal _ <| HomologicalComplex.hom_ext _ _ fun k ↦ by
    -- the chains of total degree `k` on the components with value in `s`
    let T := (B.restrict (fun D ↦ v D ∈ s)
      (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv s)).totalDegree
        (restrictGrading (fun D ↦ v D ∈ s) S) k
    have hT (C : {C // v C ∈ s}) (y : ∀ C, M C) (hy : y ∈ T) :
        restrictProj R (· = C.val) y ∈ T :=
      (mem_totalDegree_iff _ _).2 fun D ↦ restrictGrading_mono S (fun D hD ↦ hD ▸ C.property) D _
        (restrictProj_apply_mem_restrictGrading S ((mem_totalDegree_iff _ _).1 hy D)
          fun D hD ↦ hD ▸ C.property)
    -- each summand is the projection onto the chains of a single component
    have hP (C : {C // v C ∈ s}) : ((B.complexOnBicone v hv hboundary hpushforward s hs).π C ≫
        (B.complexOnBicone v hv hboundary hpushforward s hs).ι C).f k =
          ModuleCat.ofHom ((restrictProj R (· = C.val)).restrict (p := T) (q := T) (hT C)) := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
      rw [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
      -- As in `complexOnBicone`, `erw` unfolds `chainComplexOn` under `Subtype.val`.
      erw [complexOnBicone_ι, complexOnBicone_π, chainComplexOnInclusion_f_apply_coe,
        chainComplexOnRestriction_f_apply_coe, ModuleCat.hom_ofHom, LinearMap.coe_restrict_apply]
    rw [show (∑ C, (B.complexOnBicone v hv hboundary hpushforward s hs).π C ≫
        (B.complexOnBicone v hv hboundary hpushforward s hs).ι C).f k =
          ∑ C, ((B.complexOnBicone v hv hboundary hpushforward s hs).π C ≫
            (B.complexOnBicone v hv hboundary hpushforward s hs).ι C).f k from
        (HomologicalComplex.eval _ _ k).map_sum _ _, Finset.sum_congr rfl fun C _ ↦ hP C]
    -- The sum is stated between the total-degree pieces, which are the terms of the complexes
    -- only after unfolding `chainComplexOn`, so it is proved there and closed by `exact`.
    have key : (∑ C, ModuleCat.ofHom ((restrictProj R (· = C.val)).restrict (p := T) (q := T)
        (hT C)) : ModuleCat.of R T ⟶ ModuleCat.of R T) = 𝟙 _ := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (funext fun E ↦ ?_))
      rw [ModuleCat.hom_sum, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
      simp only [ModuleCat.hom_ofHom, LinearMap.coe_restrict_apply, restrictProj_apply,
        ModuleCat.hom_id, LinearMap.id_apply]
      by_cases hE : v E ∈ s
      · rw [Fintype.sum_eq_single ⟨E, hE⟩ fun C hC ↦ ite_eq_right_iff.2 fun h ↦
          absurd (Subtype.ext h.symm) hC]
        simp
      · rw [Finset.sum_eq_zero fun C _ ↦ ite_eq_right_iff.2 fun (h : E = C.val) ↦
          absurd (h ▸ C.property) hE]
        exact (B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property hE).symm
    exact key

/-- **The homology of a band with a single value is the direct sum of the homologies of its
components.** If all values in `s` agree, there are no trajectories between the components with
value in `s`, so their Bott complex is the direct sum of the Bott complexes of the single
components (`TauCeti.BottChainData.isBilimitComplexOnBicone`), and its homology is the direct
sum of their homologies. -/
noncomputable def homologyComplexOnIsoBiproduct (n : ℤ) :
    (B.complexOn v hv hboundary hpushforward s).homology n ≅
      ⨁ fun C : {C // v C ∈ s} ↦
        (B.componentComplex v hv hboundary hpushforward C.val).homology n :=
  biproduct.uniqueUpToIso _
    (b := (homologyFunctor _ _ n).mapBicone (B.complexOnBicone v hv hboundary hpushforward s hs))
    -- The homology functor is additive, so it keeps the relation `∑ π ≫ ι = 𝟙`; Mathlib's
    -- preservation instance `Functor.preservesFiniteBiproductsOfAdditive` only covers index types
    -- in `Type`, whereas the components form a type in any universe.
    (isBilimitOfTotal _ <| by
      have h : ∑ C, (homologyFunctor (ModuleCat R) _ n).map
          ((B.complexOnBicone v hv hboundary hpushforward s hs).π C ≫
            (B.complexOnBicone v hv hboundary hpushforward s hs).ι C) = 𝟙 _ := by
        rw [← Functor.map_sum, IsBilimit.total (B.isBilimitComplexOnBicone v hv hboundary
          hpushforward s hs), CategoryTheory.Functor.map_id]
      simp only [CategoryTheory.Functor.map_comp] at h
      exact h)

end Component

variable {a : ℤ → ℝ} (ha : Monotone a)

/-- **The first page of the critical-value spectral sequence for a single critical value per
band.** If all values in the band `Ioc (a q) (a (q + 1))` agree, the object at `(p, q)` on the first
page, with `p + q = -n`, is the direct sum `⊕ H_(n - λ_C)(C)` over the components `C` in the band
of the homology in degree `n - λ_C` of the chains on `C` (`TauCeti.BottChainData.componentChains`),
lifted to the universe of the Bott complex (`TauCeti.BottChainData.componentComplexHomologyIso`).
-/
noncomputable def spectralSequenceFirstPageXIsoBiproduct [DecidableEq ι] (pq : ℤ × ℤ) (n : ℤ)
    (hn : pq.1 + pq.2 = -n)
    (hband : ∀ C D, v C ∈ Ioc (a pq.2) (a (pq.2 + 1)) → v D ∈ Ioc (a pq.2) (a (pq.2 + 1)) →
      v C = v D) :
    ((B.spectralSequence v hv hboundary hpushforward ha).page 2).X pq ≅
      ⨁ fun C : {C // v C ∈ Ioc (a pq.2) (a (pq.2 + 1))} ↦ (ModuleCat.uliftFunctor R).obj
        ((B.componentChains hboundary C.val).homology (n - B.rank C.val)) :=
  B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha pq n hn ≪≫
    B.homologyComplexOnIsoBiproduct v hv hboundary hpushforward _ hband n ≪≫
    biproduct.mapIso fun C ↦ B.componentComplexHomologyIso v hv hboundary hpushforward C.val n

/-- The identification of the first page with a direct sum of homologies of components is the
identification with the homology of the band
(`TauCeti.BottChainData.spectralSequenceFirstPageXIso`) followed by the splitting of the band into
its components (`TauCeti.BottChainData.homologyComplexOnIsoBiproduct`). -/
theorem spectralSequenceFirstPageXIsoBiproduct_def [DecidableEq ι] (pq : ℤ × ℤ) (n : ℤ)
    (hn : pq.1 + pq.2 = -n)
    (hband : ∀ C D, v C ∈ Ioc (a pq.2) (a (pq.2 + 1)) → v D ∈ Ioc (a pq.2) (a (pq.2 + 1)) →
      v C = v D) :
    B.spectralSequenceFirstPageXIsoBiproduct v hv hboundary hpushforward ha pq n hn hband =
      B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha pq n hn ≪≫
        B.homologyComplexOnIsoBiproduct v hv hboundary hpushforward _ hband n ≪≫
        biproduct.mapIso fun C ↦
          B.componentComplexHomologyIso v hv hboundary hpushforward C.val n :=
  (rfl)


end BottChainData

end TauCeti
