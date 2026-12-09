/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.CoherentHartogs
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import TauCeti.RingTheory.SerreCondition.Basic
import TauCeti.AlgebraicGeometry.Scheme.Depth
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Finite Laurent chart families and Hartogs intersection

On an integral locally Noetherian scheme `X`, the sections of `𝒪_X` over an open subset `W`
equal the intersection of the section rings over any cover of `W`, inside the function field
`K(X)`. When every point outside `W` has local ring of depth at least two, coherent Hartogs
extension (`AlgebraicGeometry.Scheme.presheaf_map_leTop_bijective_of_two_le_depth`) identifies
this intersection with the global functions `Γ(X, 𝒪_X)`.

Applied to a finite family of coordinate lists `x_{t,i} ∈ Γ(X, 𝒪_X)` and the basic opens `D(∏_i
x_{t,i})`, the Laurent subalgebras `C[x_{t,i}^{±1}]` lie in `Γ(X, D(∏_i x_{t,i}))`, so their
intersection lies in `Γ(X, 𝒪_X)` whenever all points outside `⋃_t D(∏_i x_{t,i})` have depth
at least two.

For an affine integral Noetherian scheme `Spec R` with fraction field `F`, the section ring on a
basic open `D(a)` identifies with `R[a⁻¹]` inside `F`. Moreover, if `R` satisfies Serre's
condition `(S₂)`, any open containing all height-one primes automatically has depth at least two
on its complement, so `⋂_t R[a_t⁻¹] = R` whenever the elements `a_t` generate the unit ideal in
codimension one.

## Main results

* `AlgebraicGeometry.Scheme.iInf_range_germToFunctionField_eq_range`: sections over an open equal
  the intersection of sections over any open cover inside `K(X)`.
* `AlgebraicGeometry.Scheme.iInf_range_germToFunctionField_eq_range_top_of_two_le_depth`: Hartogs
  intersection over a cover whose complement has depth at least two.
* `AlgebraicGeometry.Scheme.iInf_laurentSubalgebra_le_range_top_of_two_le_depth`: finite Laurent
  family inclusion into global functions under the depth-two hypothesis.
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

/-- Inside the function field of an integral scheme, the ring of sections over a nonempty open
subset `W` equals the intersection of the section rings over any nonempty open cover of `W`. -/
theorem iInf_range_germToFunctionField_eq_range {ι : Type*} (U : ι → X.Opens)
    [∀ t, Nonempty (U t)] {W : X.Opens} [Nonempty W] (hW : ⨆ t, U t = W) :
    ⨅ t, (X.germToFunctionField (U t)).hom.range = (X.germToFunctionField W).hom.range := by
  refine le_antisymm ?_ (le_iInf fun t f hf ↦ ?_)
  · intro f hf
    refine TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range
      fun y hy ↦ ?_
    rw [← hW, Opens.mem_iSup] at hy
    obtain ⟨t, hyt⟩ := hy
    obtain ⟨a, ha⟩ := (Subring.mem_iInf.mp hf t)
    refine ⟨X.presheaf.germ (U t) y hyt a, ?_⟩
    rw [Scheme.algebraMap_germ_eq_germToFunctionField X hyt a, ha]
  · obtain ⟨a, rfl⟩ := hf
    have hUtW : U t ≤ W := hW ▸ le_iSup U t
    refine ⟨X.presheaf.map (homOfLE hUtW).op a, ?_⟩
    exact X.presheaf.germ_res_apply (homOfLE hUtW) (genericPoint X) _ a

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

/-- On an integral scheme, the basic open of a nonzero global section is nonempty. -/
theorem nonempty_basicOpen_of_ne_zero {a : Γ(X, ⊤)} (ha : a ≠ 0) : Nonempty (X.basicOpen a) := by
  have hbot : X.basicOpen a ≠ ⊥ := by rwa [ne_eq, basicOpen_eq_bot_iff]
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp fun he ↦ hbot (SetLike.coe_injective he)
  exact ⟨⟨x, hx⟩⟩

/-- The image of `Γ(X, U)` inside `K(X)` as a `C`-subalgebra, for any coefficient semiring `C`
mapping into `Γ(X, 𝒪_X)`. -/
noncomputable def sectionsRangeSubalgebra (C : Type*) [CommSemiring C] [Algebra C Γ(X, ⊤)]
    [Algebra C X.functionField] [IsScalarTower C Γ(X, ⊤) X.functionField]
    (U : X.Opens) [Nonempty U] : Subalgebra C X.functionField where
  toSubsemiring := (X.germToFunctionField U).hom.range.toSubsemiring
  algebraMap_mem' c := by
    refine ⟨X.presheaf.map (homOfLE le_top).op (algebraMap C Γ(X, ⊤) c), ?_⟩
    rw [IsScalarTower.algebraMap_apply C Γ(X, ⊤) X.functionField]
    exact X.presheaf.germ_res_apply (homOfLE le_top) (genericPoint X) _ _

/-- Membership in `sectionsRangeSubalgebra` is membership in the range of `germToFunctionField`. -/
@[simp]
theorem mem_sectionsRangeSubalgebra {C : Type*} [CommSemiring C] [Algebra C Γ(X, ⊤)]
    [Algebra C X.functionField] [IsScalarTower C Γ(X, ⊤) X.functionField]
    {U : X.Opens} [Nonempty U] {f : X.functionField} :
    f ∈ X.sectionsRangeSubalgebra C U ↔ f ∈ (X.germToFunctionField U).hom.range :=
  Iff.rfl

/-- Over `⊤`, `sectionsRangeSubalgebra` is the range of the global-functions map into `K(X)`. -/
@[simp]
theorem sectionsRangeSubalgebra_top (C : Type*) [CommSemiring C] [Algebra C Γ(X, ⊤)]
    [Algebra C X.functionField] [IsScalarTower C Γ(X, ⊤) X.functionField] :
    X.sectionsRangeSubalgebra C ⊤ = (IsScalarTower.toAlgHom C Γ(X, ⊤) X.functionField).range := by
  ext f
  simp only [mem_sectionsRangeSubalgebra, AlgHom.mem_range, IsScalarTower.coe_toAlgHom']
  rfl

/-- The Laurent subalgebra `C[x_i^{±1}]` inside `K(X)` for a finite family of nonzero global
functions `x_i` is contained in the section ring over the basic open `D(∏_i x_i)`. -/
theorem laurentSubalgebra_le_sectionsRangeSubalgebra {C : Type*} [CommSemiring C]
    [Algebra C Γ(X, ⊤)] [Algebra C X.functionField] [IsScalarTower C Γ(X, ⊤) X.functionField]
    {κ : Type*} [Fintype κ] (x : κ → Γ(X, ⊤)) (hx : ∀ i, x i ≠ 0) :
    letI : Nonempty (X.basicOpen (∏ i, x i)) :=
      X.nonempty_basicOpen_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i)
    Algebra.adjoin C
      (Set.range (fun i ↦ algebraMap Γ(X, ⊤) X.functionField (x i)) ∪
        Set.range (fun i ↦ (algebraMap Γ(X, ⊤) X.functionField (x i))⁻¹)) ≤
      X.sectionsRangeSubalgebra C (X.basicOpen (∏ i, x i)) := by
  set a := ∏ i, x i
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i
  have : Nonempty (X.basicOpen a) := X.nonempty_basicOpen_of_ne_zero ha
  have hu : ∀ i, IsUnit (X.presheaf.map (X.basicOpen_le a).hom.op (x i)) := by
    classical
    have hprod : IsUnit (∏ i, X.presheaf.map (X.basicOpen_le a).hom.op (x i)) := by
      rw [← map_prod]
      exact X.toRingedSpace.isUnit_res_basicOpen a
    intro i
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hprod
    exact isUnit_of_mul_isUnit_left hprod
  refine Algebra.adjoin_le ?_
  rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · refine ⟨X.presheaf.map (X.basicOpen_le a).hom.op (x i), ?_⟩
    exact X.presheaf.germ_res_apply (X.basicOpen_le a).hom (genericPoint X) _ (x i)
  · obtain ⟨u, hu_eq⟩ := hu i
    refine ⟨(u⁻¹ : Γ(X, X.basicOpen a)ˣ), ?_⟩
    have hmul : X.germToFunctionField (X.basicOpen a) (u : Γ(X, X.basicOpen a)) =
        algebraMap Γ(X, ⊤) X.functionField (x i) := by
      rw [hu_eq]
      exact X.presheaf.germ_res_apply (X.basicOpen_le a).hom (genericPoint X) _ (x i)
    have hinv : X.germToFunctionField (X.basicOpen a) (u⁻¹ : Γ(X, X.basicOpen a)ˣ) =
        (algebraMap Γ(X, ⊤) X.functionField (x i))⁻¹ := by
      rw [map_units_inv, hmul]
    exact hinv

/-- **Finite Laurent families on a scheme.** Let `x_{t,i}` be a nonempty finite-coordinate family
of nonzero global functions on an integral locally Noetherian scheme `X`. If every point outside
`⋃_t D(∏_i x_{t,i})` has local ring of depth at least two, then the intersection of the Laurent
algebras `C[x_{t,i}^{±1}]` inside `K(X)` is contained in `Γ(X, 𝒪_X)`. -/
theorem iInf_laurentSubalgebra_le_range_top_of_two_le_depth [IsLocallyNoetherian X]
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
    X.nonempty_basicOpen_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx t i)
  calc
    ⨅ t, Algebra.adjoin C
        (Set.range (fun i ↦ algebraMap Γ(X, ⊤) X.functionField (x t i)) ∪
          Set.range (fun i ↦ (algebraMap Γ(X, ⊤) X.functionField (x t i))⁻¹))
      ≤ ⨅ t, X.sectionsRangeSubalgebra C (X.basicOpen (∏ i, x t i)) :=
        iInf_mono fun t ↦ X.laurentSubalgebra_le_sectionsRangeSubalgebra (x t) (hx t)
    _ = (IsScalarTower.toAlgHom C Γ(X, ⊤) X.functionField).range := by
        rw [← X.sectionsRangeSubalgebra_top C]
        ext f
        simp only [Algebra.mem_iInf, mem_sectionsRangeSubalgebra]
        have hf := congrArg (f ∈ ·)
          (X.iInf_range_germToFunctionField_eq_range_top_of_two_le_depth
            (fun t ↦ X.basicOpen (∏ i, x t i)) hdepth)
        simpa only [Subring.mem_iInf] using hf.to_iff

/-- When each Laurent algebra `C[x_{t,i}^{±1}]` equals the section ring over `D(∏_i x_{t,i})`,
their intersection under the depth-two hypothesis equals `Γ(X, 𝒪_X)`. -/
theorem iInf_laurentSubalgebra_eq_range_top_of_two_le_depth [IsLocallyNoetherian X]
    {C : Type*} [CommSemiring C] [Algebra C Γ(X, ⊤)] [Algebra C X.functionField]
    [IsScalarTower C Γ(X, ⊤) X.functionField]
    {ι : Type*} [Nonempty ι] {κ : ι → Type*} [∀ t, Fintype (κ t)]
    (x : ∀ t, κ t → Γ(X, ⊤)) (hx : ∀ t i, x t i ≠ 0)
    (hdepth : ∀ p ∉ ⨆ t, X.basicOpen (∏ i, x t i),
      2 ≤ depth (ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p)))
    (heq : ∀ t,
      letI : Nonempty (X.basicOpen (∏ i, x t i)) :=
        X.nonempty_basicOpen_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx t i)
      Algebra.adjoin C
        (Set.range (fun i ↦ algebraMap Γ(X, ⊤) X.functionField (x t i)) ∪
          Set.range (fun i ↦ (algebraMap Γ(X, ⊤) X.functionField (x t i))⁻¹)) =
        X.sectionsRangeSubalgebra C (X.basicOpen (∏ i, x t i))) :
    ⨅ t, Algebra.adjoin C
      (Set.range (fun i ↦ algebraMap Γ(X, ⊤) X.functionField (x t i)) ∪
        Set.range (fun i ↦ (algebraMap Γ(X, ⊤) X.functionField (x t i))⁻¹)) =
      (IsScalarTower.toAlgHom C Γ(X, ⊤) X.functionField).range := by
  have hne : ∀ t, Nonempty (X.basicOpen (∏ i, x t i)) := fun t ↦
    X.nonempty_basicOpen_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx t i)
  calc
    ⨅ t, Algebra.adjoin C
        (Set.range (fun i ↦ algebraMap Γ(X, ⊤) X.functionField (x t i)) ∪
          Set.range (fun i ↦ (algebraMap Γ(X, ⊤) X.functionField (x t i))⁻¹))
      = ⨅ t, X.sectionsRangeSubalgebra C (X.basicOpen (∏ i, x t i)) :=
        iInf_congr fun t ↦ heq t
    _ = (IsScalarTower.toAlgHom C Γ(X, ⊤) X.functionField).range := by
        rw [← X.sectionsRangeSubalgebra_top C]
        ext f
        simp only [Algebra.mem_iInf, mem_sectionsRangeSubalgebra]
        have hf := congrArg (f ∈ ·)
          (X.iInf_range_germToFunctionField_eq_range_top_of_two_le_depth
            (fun t ↦ X.basicOpen (∏ i, x t i)) hdepth)
        simpa only [Subring.mem_iInf] using hf.to_iff

end AlgebraicGeometry.Scheme

namespace TauCeti

open _root_.AlgebraicGeometry

section Spec

private lemma germToFunctionField_algebraMap_spec (R : CommRingCat.{u}) [IsDomain R]
    (U : (Spec R).Opens) [Nonempty U] (r : R) :
    (Spec R).germToFunctionField U (algebraMap R Γ(Spec R, U) r) =
      algebraMap R (Spec R).functionField r := by
  have h1 : algebraMap R Γ(Spec R, U) r =
      (Spec R).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso R).inv r) := by
    rw [IsAffineOpen.algebraMap_Spec_obj]
    rfl
  rw [h1, (Spec R).presheaf.germ_res_apply (homOfLE le_top) (genericPoint (Spec R)) _]
  exact StructureSheaf.algebraMap_germ (R := R) ⊤ (genericPoint (Spec R)) trivial
    |> fun e ↦ congrArg (fun φ ↦ φ r) e

private lemma spec_range_germToFunctionField_basicOpen (R : CommRingCat.{u}) [IsDomain R]
    {a : R} (U : (Spec R).Opens) (hU : U = PrimeSpectrum.basicOpen a) (ha : a ≠ 0) :
    letI : Nonempty U :=
      ⟨⟨(⊥ : PrimeSpectrum R), hU ▸ (PrimeSpectrum.mem_basicOpen a ⊥).mpr (by simpa using ha)⟩⟩
    ((Spec R).germToFunctionField U).hom.range =
      (Algebra.adjoin R {(algebraMap R (Spec R).functionField a)⁻¹}).toSubring := by
  have : Nonempty U :=
    ⟨⟨(⊥ : PrimeSpectrum R), hU ▸ (PrimeSpectrum.mem_basicOpen a ⊥).mpr (by simpa using ha)⟩⟩
  have hloc : IsLocalization.Away a Γ(Spec R, U) :=
    hU ▸ StructureSheaf.IsLocalization.to_basicOpen R a
  apply le_antisymm
  · rintro f ⟨z, rfl⟩
    obtain ⟨n, r, hz⟩ := IsLocalization.Away.surj a z
    have hpow : (algebraMap R (Spec R).functionField a) ^ n *
        (Spec R).germToFunctionField U z = algebraMap R (Spec R).functionField r := by
      rw [← map_pow, ← germToFunctionField_algebraMap_spec R U, ← map_mul, mul_comm, map_pow, hz,
        germToFunctionField_algebraMap_spec R U]
    have ha0 : algebraMap R (Spec R).functionField a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (Spec R).functionField)).mpr ha
    have hdiv : (Spec R).germToFunctionField U z =
        algebraMap R (Spec R).functionField r *
          ((algebraMap R (Spec R).functionField a)⁻¹) ^ n := by
      rw [← hpow, inv_pow, mul_comm (algebraMap R _ a ^ n), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero n ha0), mul_one]
    rw [hdiv]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) n)
  · let S : Subalgebra R (Spec R).functionField :=
      { toSubsemiring := ((Spec R).germToFunctionField U).hom.range.toSubsemiring
        algebraMap_mem' r := ⟨algebraMap R _ r, germToFunctionField_algebraMap_spec R U r⟩ }
    have hle : Algebra.adjoin R {(algebraMap R (Spec R).functionField a)⁻¹} ≤ S := by
      refine Algebra.adjoin_le fun f hf ↦ ?_
      rw [Set.mem_singleton_iff.mp hf]
      obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Γ(Spec R, U)) a
      refine ⟨(u⁻¹ : Γ(Spec R, U)ˣ), ?_⟩
      have hmul : (Spec R).germToFunctionField U (u : Γ(Spec R, U)) =
          algebraMap R (Spec R).functionField a := by
        rw [hu]
        exact germToFunctionField_algebraMap_spec R U a
      have hinv : (Spec R).germToFunctionField U (u⁻¹ : Γ(Spec R, U)ˣ) =
          (algebraMap R (Spec R).functionField a)⁻¹ := by
        rw [map_units_inv, hmul]
      exact hinv
    exact fun f hf ↦ hle hf

private lemma spec_range_germToFunctionField_top (R : CommRingCat.{u}) [IsDomain R] :
    ((Spec R).germToFunctionField ⊤).hom.range =
      (Algebra.ofId R (Spec R).functionField).range.toSubring := by
  ext f
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · refine ⟨(Scheme.ΓSpecIso R).hom s, ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.ofId_apply,
      ← germToFunctionField_algebraMap_spec R ⊤]
    have hs' : algebraMap R Γ(Spec R, ⊤) ((Scheme.ΓSpecIso R).hom s) = s := by
      rw [IsAffineOpen.algebraMap_Spec_obj]
      simp
    simpa only [hs'] using hs
  · refine ⟨algebraMap R Γ(Spec R, ⊤) r, ?_⟩
    rw [germToFunctionField_algebraMap_spec]
    exact hr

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
      fun t ↦ spec_range_germToFunctionField_basicOpen R' (U t) rfl (ha t)
    simpa only [Algebra.mem_iInf, Algebra.mem_bot, Subring.mem_iInf, hbas,
      spec_range_germToFunctionField_top R', Subalgebra.mem_toSubring,
      AlgHom.mem_range, Algebra.ofId_apply] using hf
  ext f
  have hmem : ∀ t, f ∈ Algebra.adjoin R {(algebraMap R F (a t))⁻¹} ↔
      e.symm f ∈ Algebra.adjoin R' {(algebraMap R' (Spec R').functionField (a t))⁻¹} := by
    intro t
    have hmap : (Algebra.adjoin R' {(algebraMap R' (Spec R').functionField (a t))⁻¹}).map
        e.toAlgHom = Algebra.adjoin R' {(algebraMap R F (a t))⁻¹} := by
      simp [AlgHom.map_adjoin, Set.image_singleton, e.commutes]
      rfl
    rw [← show Algebra.adjoin R' {(algebraMap R F (a t))⁻¹} =
      Algebra.adjoin R {(algebraMap R F (a t))⁻¹} from rfl, ← hmap]
    exact ⟨fun ⟨y, hy, hyf⟩ ↦ by simpa [← hyf] using hy,
      fun h ↦ ⟨e.symm f, h, by simp⟩⟩
  have hrng : f ∈ (Algebra.ofId R F).range ↔
      e.symm f ∈ (Algebra.ofId R' (Spec R').functionField).range := by
    simp only [AlgHom.mem_range, Algebra.ofId_apply]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by simp [← hr]; rfl⟩,
      fun ⟨r, hr⟩ ↦ ⟨r, by simpa using congrArg e hr⟩⟩
  have hf := (congrArg (e.symm f ∈ ·) hspec).to_iff
  simpa only [Algebra.mem_iInf, hmem, hrng] using hf

/-- In a Noetherian domain `R` satisfying Serre's condition `(S₂)`, any open subset of `Spec R`
containing the generic point and all primes of height one has depth at least two at every point
outside it. -/
theorem two_le_depth_of_satisfiesSerreS_two_of_forall_height_eq_one [IsDomain R]
    (hS₂ : Module.SatisfiesSerreS 2 R R) (W : Opens (PrimeSpectrum R))
    (hbot : (⊥ : PrimeSpectrum R) ∈ W)
    (hheight : ∀ (p : Ideal R) (hp : p.IsPrime), p.height = 1 → (⟨p, hp⟩ : PrimeSpectrum R) ∈ W) :
    ∀ p : PrimeSpectrum R, p ∉ W →
      2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal)) := by
  intro p hp
  have hp_ne_bot : p.asIdeal ≠ ⊥ := fun h ↦
    hp (PrimeSpectrum.ext (h.trans (PrimeSpectrum.asIdeal_bot).symm) ▸ hbot)
  have hp_ht_ne_zero : p.asIdeal.height ≠ 0 := by
    rwa [ne_eq, Ideal.height_eq_zero_iff_eq_bot]
  have hp_ht_ne_one : p.asIdeal.height ≠ 1 := fun h ↦ hp (hheight p.asIdeal p.isPrime h)
  have hp_ht_ge_two : 2 ≤ p.asIdeal.height := by
    rcases lt_trichotomy p.asIdeal.height 1 with h0 | h1 | h2
    · exact absurd (Order.lt_one_iff.mp h0) hp_ht_ne_zero
    · exact absurd h1 hp_ht_ne_one
    · exact Order.add_one_le_of_lt h2
  have hdim : (2 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime p.asIdeal) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal]
    exact WithBot.coe_le_coe.mpr hp_ht_ge_two
  have hserre := (Module.satisfiesSerreS_self_iff.mp hS₂ p.asIdeal)
  rw [min_eq_left (by exact_mod_cast hdim), ← WithBot.coe_natCast, WithBot.coe_le_coe] at hserre
  exact_mod_cast hserre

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
    (two_le_depth_of_satisfiesSerreS_two_of_forall_height_eq_one hS₂ _ ?_ fun p _ hp ↦ ?_)
  · obtain ⟨t₀⟩ := ‹Nonempty ι›
    exact Opens.mem_iSup.mpr ⟨t₀, by simpa using ha t₀⟩
  · obtain ⟨t, ht⟩ := hcover p ‹_› hp
    exact Opens.mem_iSup.mpr ⟨t, ht⟩

/-- For a finite family of nonzero elements `x_i ∈ R`, the Laurent algebra `C[x_i^{±1}]` inside
`F` is contained in `R[(∏_i x_i)⁻¹]`. -/
theorem laurentSubalgebra_le_adjoin_inv {C F : Type*} [CommSemiring C] [Field F]
    [Algebra C R] [Algebra C F] [Algebra R F] [IsScalarTower C R F]
    {κ : Type*} [Fintype κ] (x : κ → R) (hx : ∀ i, algebraMap R F (x i) ≠ 0) :
    Algebra.adjoin C
      (Set.range (fun i ↦ algebraMap R F (x i)) ∪
        Set.range (fun i ↦ (algebraMap R F (x i))⁻¹)) ≤
      (Algebra.adjoin R {(algebraMap R F (∏ i, x i))⁻¹}).restrictScalars C := by
  classical
  refine Algebra.adjoin_le ?_
  rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact Subalgebra.algebraMap_mem (Algebra.adjoin R {(algebraMap R F (∏ j, x j))⁻¹}) (x i)
  · have hprod : algebraMap R F (∏ i, x i) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx j
    have hinv : (algebraMap R F (x i))⁻¹ =
        algebraMap R F (∏ j ∈ Finset.univ.erase i, x j) *
          (algebraMap R F (∏ j, x j))⁻¹ := by
      have hmul : algebraMap R F (x i) * algebraMap R F (∏ j ∈ Finset.univ.erase i, x j) =
          algebraMap R F (∏ j, x j) := by
        rw [← map_mul, Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      apply mul_left_cancel₀ (hx i)
      rw [mul_inv_cancel₀ (hx i), ← mul_assoc, hmul, mul_inv_cancel₀ hprod]
    dsimp only
    rw [hinv]
    exact Subalgebra.mul_mem (Algebra.adjoin R {(algebraMap R F (∏ j, x j))⁻¹})
      (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin (Set.mem_singleton _))

/-- **Finite Laurent families over a Noetherian ring.** Let `R` be a Noetherian ring with fraction
field `F` and coefficient subsemiring `C`. For a nonempty finite-coordinate family `x_{t,i}` of
nonzero elements of `R`, if every prime outside `⋃_t D(∏_i x_{t,i})` has depth at least two, then
`⋂_t C[x_{t,i}^{±1}] ≤ R` inside `F`. -/
theorem iInf_laurentSubalgebra_le_range_of_two_le_depth [IsNoetherianRing R]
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
        iInf_mono fun t ↦ laurentSubalgebra_le_adjoin_inv (x t) (hfx t)
    _ = (IsScalarTower.toAlgHom C R F).range := by
        ext f
        have hf := (congrArg (f ∈ ·)
          (iInf_adjoin_inv_eq_range_of_two_le_depth (fun t ↦ ∏ i, x t i) ha hdepth)).to_iff
        simpa only [Algebra.mem_iInf, Subalgebra.mem_restrictScalars, Algebra.mem_bot,
          AlgHom.mem_range, IsScalarTower.coe_toAlgHom', Algebra.ofId_apply] using hf

/-- When each Laurent algebra `C[x_{t,i}^{±1}]` equals `R[(∏_i x_{t,i})⁻¹]`, their intersection
under the depth-two hypothesis equals `R` inside `F`. -/
theorem iInf_laurentSubalgebra_eq_range_of_two_le_depth [IsNoetherianRing R]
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
    _ = (IsScalarTower.toAlgHom C R F).range := by
        ext f
        have hf := (congrArg (f ∈ ·)
          (iInf_adjoin_inv_eq_range_of_two_le_depth (fun t ↦ ∏ i, x t i) ha hdepth)).to_iff
        simpa only [Algebra.mem_iInf, Subalgebra.mem_restrictScalars, Algebra.mem_bot,
          AlgHom.mem_range, IsScalarTower.coe_toAlgHom', Algebra.ofId_apply] using hf

end Spec

end TauCeti
