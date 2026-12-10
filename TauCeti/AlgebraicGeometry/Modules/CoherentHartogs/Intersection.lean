/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.CoherentHartogs.Basic
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import TauCeti.RingTheory.SerreCondition.Basic
import TauCeti.AlgebraicGeometry.Scheme.Depth
import TauCeti.RingTheory.Localization.Away.AdjoinInv
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Hartogs intersection for Laurent chart families

On an integral locally Noetherian scheme `X`, the sections of `𝒪_X` over a nonempty open subset `W`
equal the intersection of the section rings over a cover of `W` by nonempty opens, inside the
function field `K(X)`. When every point outside `W` has local ring of depth at least two,
coherent Hartogs extension (`AlgebraicGeometry.Scheme.presheaf_map_leTop_bijective_of_two_le_depth`)
identifies this intersection with the global functions `Γ(X, 𝒪_X)`.

For a nonempty family of finite coordinate lists of nonzero global functions
`x_{t,i} ∈ Γ(X, 𝒪_X)`, each Laurent subalgebra `C[x_{t,i}^{±1}]` lies in `Γ(X, D(∏_i x_{t,i}))`.
Their intersection lies in `Γ(X, 𝒪_X)` whenever all points outside `⋃_t D(∏_i x_{t,i})` have depth
at least two.

For an affine integral Noetherian scheme `Spec R` with fraction field `F`, the section ring on a
basic open `D(a)` identifies with `R[a⁻¹]` inside `F`. Moreover, if `R` satisfies Serre's
condition `(S₂)`, any open containing the generic point and all height-one primes has depth
at least two on its complement. In particular, `⋂_t R[a_t⁻¹] = R` for a nonempty family of
nonzero elements whose basic opens cover every height-one prime.

## Main results

* `AlgebraicGeometry.Scheme.iInf_range_germToFunctionField_eq_range`: sections over a nonempty
  open equal the intersection of sections over a cover by nonempty opens inside `K(X)`.
* `AlgebraicGeometry.Scheme.iInf_range_germToFunctionField_eq_range_top_of_two_le_depth`: Hartogs
  intersection over a cover whose complement has depth at least two.
* `AlgebraicGeometry.Scheme.iInf_adjoin_range_union_range_inv_le_range_top_of_two_le_depth`:
  inclusion of the intersection of Laurent algebras into global functions under the depth-two
  hypothesis.
* `TauCeti.iInf_adjoin_inv_eq_range_of_two_le_depth` and
  `TauCeti.iInf_adjoin_inv_eq_range_of_satisfiesSerreS_two`: affine intersection `⋂_t R[a_t⁻¹] = R`
  under the depth-two hypothesis and under Serre's `(S₂)` condition.

## References

* [Stacks Project, Lemma 31.5.11](https://stacks.math.columbia.edu/tag/0E9I)
* [Stacks Project, Lemma 10.157.6](https://stacks.math.columbia.edu/tag/031T)
-/

public section

open CategoryTheory Opposite TopologicalSpace IsLocalRing

namespace AlgebraicGeometry.Scheme

universe u

variable (X : Scheme.{u}) [IsIntegral X]

/-- On an integral locally Noetherian scheme, if every point outside the union of a nonempty
family of nonempty opens `U_t` has local ring of depth at least two, then the intersection of the
section rings `Γ(X, U_t)` inside `K(X)` equals the ring of global functions `Γ(X, 𝒪_X)`. -/
theorem iInf_range_germToFunctionField_eq_range_top_of_two_le_depth [IsLocallyNoetherian X]
    {ι : Type*} [Nonempty ι] (U : ι → X.Opens) [∀ t, Nonempty (U t)]
    (hdepth : ∀ x ∉ ⨆ t, U t,
      2 ≤ depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    ⨅ t, (X.germToFunctionField (U t)).hom.range = (X.germToFunctionField ⊤).hom.range := by
  obtain ⟨t₀⟩ := ‹Nonempty ι›
  obtain ⟨x, hx⟩ := ‹∀ t, Nonempty (U t)› t₀
  have hne : Nonempty (⨆ t, U t : X.Opens) := ⟨⟨x, Opens.mem_iSup.mpr ⟨t₀, hx⟩⟩⟩
  rw [X.iInf_range_germToFunctionField_eq_range U rfl]
  ext f
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := (X.presheaf_map_leTop_bijective_of_two_le_depth _ hdepth).2 s
    exact ⟨r, by simp [← hs]⟩
  · refine ⟨X.presheaf.map (homOfLE le_top).op r, ?_⟩
    simp [← hr]

/-- If the complement of the union of a nonempty family of nonempty opens has depth at least
two, the intersection of their section subalgebras is the image of the global functions. -/
theorem iInf_sectionsRangeSubalgebra_eq_range_top_of_two_le_depth [IsLocallyNoetherian X]
    (C : Type*) [CommSemiring C] [Algebra C Γ(X, ⊤)] [Algebra C X.functionField]
    [IsScalarTower C Γ(X, ⊤) X.functionField]
    {ι : Type*} [Nonempty ι] (U : ι → X.Opens) [∀ t, Nonempty (U t)]
    (hdepth : ∀ p ∉ ⨆ t, U t,
      2 ≤ depth (ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p))) :
    ⨅ t, X.sectionsRangeSubalgebra C (U t) =
      (IsScalarTower.toAlgHom C Γ(X, ⊤) X.functionField).range := by
  rw [← X.sectionsRangeSubalgebra_top C]
  ext f
  have hf := congrArg (f ∈ ·)
    (X.iInf_range_germToFunctionField_eq_range_top_of_two_le_depth U hdepth)
  simpa only [Algebra.mem_iInf, mem_sectionsRangeSubalgebra, Subring.mem_iInf] using hf.to_iff

/-- **Finite Laurent families on a scheme.** Let `x_{t,i}` be a nonempty finite-coordinate family
of nonzero global functions on an integral locally Noetherian scheme `X`. If every point outside
`⋃_t D(∏_i x_{t,i})` has local ring of depth at least two, then the intersection of the Laurent
algebras `C[x_{t,i}^{±1}]` inside `K(X)` is contained in `Γ(X, 𝒪_X)`. -/
theorem iInf_adjoin_range_union_range_inv_le_range_top_of_two_le_depth [IsLocallyNoetherian X]
    {C : Type*} [CommSemiring C] [Algebra C Γ(X, ⊤)] [Algebra C X.functionField]
    [IsScalarTower C Γ(X, ⊤) X.functionField]
    {ι : Type*} [Nonempty ι] {κ : ι → Type*} [∀ t, Fintype (κ t)]
    (x : ∀ t, κ t → Γ(X, ⊤)) (hx : ∀ t i, x t i ≠ 0)
    (hdepth : ∀ p ∉ ⨆ t, X.basicOpen (∏ i, x t i),
      2 ≤ depth (ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p))) :
    ⨅ t, Algebra.adjoin C
      (Set.range (fun i ↦ algebraMap Γ(X, ⊤) X.functionField (x t i)) ∪
        Set.range (fun i ↦ (algebraMap Γ(X, ⊤) X.functionField (x t i))⁻¹)) ≤
      (IsScalarTower.toAlgHom C Γ(X, ⊤) X.functionField).range := by
  have hne : ∀ t, Nonempty (X.basicOpen (∏ i, x t i)) := fun t ↦
    ⟨⟨genericPoint X, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem_basicOpen
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx t i)⟩⟩
  calc
    ⨅ t, Algebra.adjoin C
        (Set.range (fun i ↦ algebraMap Γ(X, ⊤) X.functionField (x t i)) ∪
          Set.range (fun i ↦ (algebraMap Γ(X, ⊤) X.functionField (x t i))⁻¹))
      ≤ ⨅ t, X.sectionsRangeSubalgebra C (X.basicOpen (∏ i, x t i)) :=
        iInf_mono fun t ↦ X.adjoin_range_union_range_inv_le_sectionsRangeSubalgebra (x t) (hx t)
    _ = (IsScalarTower.toAlgHom C Γ(X, ⊤) X.functionField).range :=
      X.iInf_sectionsRangeSubalgebra_eq_range_top_of_two_le_depth C _ hdepth

/-- When each Laurent algebra `C[x_{t,i}^{±1}]` equals the section ring over `D(∏_i x_{t,i})`,
their intersection under the depth-two hypothesis equals `Γ(X, 𝒪_X)`. -/
theorem iInf_adjoin_range_union_range_inv_eq_range_top_of_two_le_depth [IsLocallyNoetherian X]
    {C : Type*} [CommSemiring C] [Algebra C Γ(X, ⊤)] [Algebra C X.functionField]
    [IsScalarTower C Γ(X, ⊤) X.functionField]
    {ι : Type*} [Nonempty ι] {κ : ι → Type*} [∀ t, Fintype (κ t)]
    (x : ∀ t, κ t → Γ(X, ⊤)) (hx : ∀ t i, x t i ≠ 0)
    (hdepth : ∀ p ∉ ⨆ t, X.basicOpen (∏ i, x t i),
      2 ≤ depth (ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p)))
    (heq : ∀ t,
      letI : Nonempty (X.basicOpen (∏ i, x t i)) :=
        ⟨⟨genericPoint X, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem_basicOpen
          (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx t i)⟩⟩
      Algebra.adjoin C
        (Set.range (fun i ↦ algebraMap Γ(X, ⊤) X.functionField (x t i)) ∪
          Set.range (fun i ↦ (algebraMap Γ(X, ⊤) X.functionField (x t i))⁻¹)) =
        X.sectionsRangeSubalgebra C (X.basicOpen (∏ i, x t i))) :
    ⨅ t, Algebra.adjoin C
      (Set.range (fun i ↦ algebraMap Γ(X, ⊤) X.functionField (x t i)) ∪
        Set.range (fun i ↦ (algebraMap Γ(X, ⊤) X.functionField (x t i))⁻¹)) =
      (IsScalarTower.toAlgHom C Γ(X, ⊤) X.functionField).range := by
  have hne : ∀ t, Nonempty (X.basicOpen (∏ i, x t i)) := fun t ↦
    ⟨⟨genericPoint X, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem_basicOpen
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx t i)⟩⟩
  calc
    ⨅ t, Algebra.adjoin C
        (Set.range (fun i ↦ algebraMap Γ(X, ⊤) X.functionField (x t i)) ∪
          Set.range (fun i ↦ (algebraMap Γ(X, ⊤) X.functionField (x t i))⁻¹))
      = ⨅ t, X.sectionsRangeSubalgebra C (X.basicOpen (∏ i, x t i)) :=
        iInf_congr fun t ↦ heq t
    _ = (IsScalarTower.toAlgHom C Γ(X, ⊤) X.functionField).range :=
      X.iInf_sectionsRangeSubalgebra_eq_range_top_of_two_le_depth C _ hdepth

end AlgebraicGeometry.Scheme

namespace TauCeti

open _root_.AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- **Affine Hartogs intersection.** Let `R` be a Noetherian ring with fraction field `F` and let
`a_t` be a nonempty family of nonzero elements of `R`. If every prime outside `⋃_t D(a_t)` has
local ring of depth at least two, then `⋂_t R[a_t⁻¹] = R` inside `F`. -/
theorem iInf_adjoin_inv_eq_range_of_two_le_depth [IsNoetherianRing R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    {ι : Type*} [Nonempty ι] (a : ι → R) (ha : ∀ t, a t ≠ 0)
    (hdepth : ∀ p : PrimeSpectrum R, p ∉ ⨆ t, PrimeSpectrum.basicOpen (a t) →
      2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal))) :
    ⨅ t, Algebra.adjoin R {(algebraMap R F (a t))⁻¹} = (Algebra.ofId R F).range := by
  have : IsDomain R :=
    (IsFractionRing.isDomain_iff_isField (R := R) (K := F)).mpr (Field.toIsField F)
  let R' : CommRingCat.{u} := .of R
  let U : ι → (Spec R').Opens := fun t ↦ PrimeSpectrum.basicOpen (a t)
  have hne : ∀ t, Nonempty (U t) := fun t ↦
    ⟨⟨(⊥ : PrimeSpectrum R), (PrimeSpectrum.mem_basicOpen (a t) ⊥).mpr (by simpa using ha t)⟩⟩
  have hscheme := (Spec R').iInf_range_germToFunctionField_eq_range_top_of_two_le_depth U
    fun p hp ↦ (hdepth p hp).trans_eq
      (Scheme.Hom.depth_stalk_eq_depth_localization (𝟙 (Spec R')) p).symm
  let _ : Algebra R' F := inferInstanceAs (Algebra R F)
  have _ : IsFractionRing R' F := inferInstanceAs (IsFractionRing R F)
  let e : (Spec R').functionField ≃ₐ[R'] F :=
    IsLocalization.algEquiv (nonZeroDivisors R') (Spec R').functionField F
  have hspec : ⨅ t, Algebra.adjoin R' {(algebraMap R' (Spec R').functionField (a t))⁻¹} =
      (Algebra.ofId R' (Spec R').functionField).range := by
    ext f
    have hf := (congrArg (f ∈ ·) hscheme).to_iff
    have hbas : ∀ t, ((Spec R').germToFunctionField (U t)).hom.range =
        (Algebra.adjoin R' {(algebraMap R' (Spec R').functionField (a t))⁻¹}).toSubring :=
      fun t ↦ Scheme.range_germToFunctionField_Spec_basicOpen R' (ha t)
    simpa only [Algebra.mem_iInf, Algebra.mem_bot, Subring.mem_iInf, hbas,
      Scheme.range_germToFunctionField_Spec_top R', Subalgebra.mem_toSubring,
      AlgHom.mem_range, Algebra.ofId_apply] using hf
  have hmap := congrArg (fun S : Subalgebra R' (Spec R').functionField ↦ S.map e.toAlgHom) hspec
  -- Use the bundled ring in the target to match the base of the localization equivalence.
  -- Its carrier and its algebra on `F` are definitionally those of `R`.
  change ⨅ t, Algebra.adjoin R' {(algebraMap R' F (a t))⁻¹} = (Algebra.ofId R' F).range
  simpa only [Algebra.map_iInf e.toAlgHom e.injective, AlgHom.map_adjoin_singleton,
    AlgEquiv.coe_toAlgHom, map_inv₀, e.commutes, Algebra.range_ofId, Algebra.map_bot] using hmap

/-- **Affine Hartogs intersection under `(S₂)`.** Let `R` be a Noetherian ring satisfying `(S₂)`
with fraction field `F`, and let `a_t` be a nonempty family of nonzero elements of `R`. If every
prime of height one avoids at least one `a_t`, then `⋂_t R[a_t⁻¹] = R` inside `F`. -/
theorem iInf_adjoin_inv_eq_range_of_satisfiesSerreS_two [IsNoetherianRing R]
    (hS₂ : Module.SatisfiesSerreS 2 R R) {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    {ι : Type*} [Nonempty ι] (a : ι → R) (ha : ∀ t, a t ≠ 0)
    (hcover : ∀ p : Ideal R, p.IsPrime → p.height = 1 → ∃ t, a t ∉ p) :
    ⨅ t, Algebra.adjoin R {(algebraMap R F (a t))⁻¹} = (Algebra.ofId R F).range := by
  have : IsDomain R :=
    (IsFractionRing.isDomain_iff_isField (R := R) (K := F)).mpr (Field.toIsField F)
  refine iInf_adjoin_inv_eq_range_of_two_le_depth a ha
    (hS₂.two_le_depth_of_forall_height_eq_one _ ?_ fun p _ hp ↦ ?_)
  · obtain ⟨t₀⟩ := ‹Nonempty ι›
    exact Opens.mem_iSup.mpr ⟨t₀, by simpa using ha t₀⟩
  · obtain ⟨t, ht⟩ := hcover p ‹_› hp
    exact Opens.mem_iSup.mpr ⟨t, ht⟩

/-- The affine Hartogs intersection `⋂_t R[a_t⁻¹] = R` as an equality of `C`-subalgebras. -/
theorem iInf_adjoin_inv_restrictScalars_eq_range_of_two_le_depth [IsNoetherianRing R]
    (C : Type*) {F : Type*} [CommSemiring C] [Field F] [Algebra C R] [Algebra C F] [Algebra R F]
    [IsScalarTower C R F] [IsFractionRing R F]
    {ι : Type*} [Nonempty ι] (a : ι → R) (ha : ∀ t, a t ≠ 0)
    (hdepth : ∀ p : PrimeSpectrum R, p ∉ ⨆ t, PrimeSpectrum.basicOpen (a t) →
      2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal))) :
    ⨅ t, (Algebra.adjoin R {(algebraMap R F (a t))⁻¹}).restrictScalars C =
      (IsScalarTower.toAlgHom C R F).range := by
  ext f
  have hf := (congrArg (f ∈ ·)
    (iInf_adjoin_inv_eq_range_of_two_le_depth a ha hdepth)).to_iff
  simpa only [Algebra.mem_iInf, Subalgebra.mem_restrictScalars, AlgHom.mem_range,
    IsScalarTower.coe_toAlgHom', Algebra.ofId_apply] using hf

/-- **Finite Laurent families over a Noetherian ring.** Let `R` be a Noetherian ring with fraction
field `F` and coefficient subsemiring `C`. For a nonempty finite-coordinate family `x_{t,i}` of
nonzero elements of `R`, if every prime outside `⋃_t D(∏_i x_{t,i})` has depth at least two, then
`⋂_t C[x_{t,i}^{±1}] ≤ R` inside `F`. -/
theorem iInf_adjoin_range_union_range_inv_le_range_of_two_le_depth [IsNoetherianRing R]
    {C F : Type*} [CommSemiring C] [Field F] [Algebra C R] [Algebra C F] [Algebra R F]
    [IsScalarTower C R F] [IsFractionRing R F]
    {ι : Type*} [Nonempty ι] {κ : ι → Type*} [∀ t, Fintype (κ t)]
    (x : ∀ t, κ t → R) (hx : ∀ t i, x t i ≠ 0)
    (hdepth : ∀ p : PrimeSpectrum R, p ∉ ⨆ t, PrimeSpectrum.basicOpen (∏ i, x t i) →
      2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal))) :
    ⨅ t, Algebra.adjoin C
      (Set.range (fun i ↦ algebraMap R F (x t i)) ∪
        Set.range (fun i ↦ (algebraMap R F (x t i))⁻¹)) ≤
      (IsScalarTower.toAlgHom C R F).range := by
  have : IsDomain R :=
    (IsFractionRing.isDomain_iff_isField (R := R) (K := F)).mpr (Field.toIsField F)
  have ha : ∀ t, ∏ i, x t i ≠ 0 := fun t ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx t i
  have hfx : ∀ t i, algebraMap R F (x t i) ≠ 0 := fun t i ↦
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (hx t i)
  calc
    ⨅ t, Algebra.adjoin C
        (Set.range (fun i ↦ algebraMap R F (x t i)) ∪
          Set.range (fun i ↦ (algebraMap R F (x t i))⁻¹))
      ≤ ⨅ t, (Algebra.adjoin R {(algebraMap R F (∏ i, x t i))⁻¹}).restrictScalars C :=
        iInf_mono fun t ↦ adjoin_range_union_range_inv_le_adjoin_inv (x t) (hfx t)
    _ = (IsScalarTower.toAlgHom C R F).range :=
      iInf_adjoin_inv_restrictScalars_eq_range_of_two_le_depth C _ ha hdepth

/-- When each Laurent algebra `C[x_{t,i}^{±1}]` equals `R[(∏_i x_{t,i})⁻¹]`, their intersection
under the depth-two hypothesis equals `R` inside `F`. -/
theorem iInf_adjoin_range_union_range_inv_eq_range_of_two_le_depth [IsNoetherianRing R]
    {C F : Type*} [CommSemiring C] [Field F] [Algebra C R] [Algebra C F] [Algebra R F]
    [IsScalarTower C R F] [IsFractionRing R F]
    {ι : Type*} [Nonempty ι] {κ : ι → Type*} [∀ t, Fintype (κ t)]
    (x : ∀ t, κ t → R) (hx : ∀ t i, x t i ≠ 0)
    (hdepth : ∀ p : PrimeSpectrum R, p ∉ ⨆ t, PrimeSpectrum.basicOpen (∏ i, x t i) →
      2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)))
    (heq : ∀ t, Algebra.adjoin C
      (Set.range (fun i ↦ algebraMap R F (x t i)) ∪
        Set.range (fun i ↦ (algebraMap R F (x t i))⁻¹)) =
      (Algebra.adjoin R {(algebraMap R F (∏ i, x t i))⁻¹}).restrictScalars C) :
    ⨅ t, Algebra.adjoin C
      (Set.range (fun i ↦ algebraMap R F (x t i)) ∪
        Set.range (fun i ↦ (algebraMap R F (x t i))⁻¹)) =
      (IsScalarTower.toAlgHom C R F).range := by
  have : IsDomain R :=
    (IsFractionRing.isDomain_iff_isField (R := R) (K := F)).mpr (Field.toIsField F)
  have ha : ∀ t, ∏ i, x t i ≠ 0 := fun t ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx t i
  calc
    ⨅ t, Algebra.adjoin C
        (Set.range (fun i ↦ algebraMap R F (x t i)) ∪
          Set.range (fun i ↦ (algebraMap R F (x t i))⁻¹))
      = ⨅ t, (Algebra.adjoin R {(algebraMap R F (∏ i, x t i))⁻¹}).restrictScalars C :=
        iInf_congr heq
    _ = (IsScalarTower.toAlgHom C R F).range :=
      iInf_adjoin_inv_restrictScalars_eq_range_of_two_le_depth C _ ha hdepth

end TauCeti
