/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.RingTheory.LocalRing.Length

/-!
# Ideal sheaves of residue-field points

The scheme-theoretic image of a residue-field point is its reduced closure. For a closed point
this gives the ideal of a reduced point, and its pullback along a closed subscheme containing
the point is the corresponding residue-field ideal on that subscheme. For a closed point,
containment in a power of its ideal can be checked at its stalk
(`IdealSheafData.le_vanishingIdeal_closure_singleton_pow_iff`).
When the support consists of finitely many closed points, an open neighbourhood isolates
each point and the corresponding stalk quotient has finite length.

Adapted from [QPainleve, IdealSheaf/ResidueField](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/ResidueField.lean)
(Apache-2.0).
-/

public section

open CategoryTheory IsLocalRing TopologicalSpace

namespace AlgebraicGeometry.Scheme

universe u

variable {X Y : Scheme.{u}}

/-- The residue-field morphism cuts out the reduced closure of its point. -/
theorem ker_fromSpecResidueField_eq_vanishingIdeal (p : X) :
    (X.fromSpecResidueField p).ker =
      IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩ := by
  rw [Hom.ker_eq_vanishingIdeal_closure_range, range_fromSpecResidueField]
  exact congrArg _ (Closeds.ext (by rw [Closeds.coe_closure, Closeds.coe_mk]))

/-- The support of the residue-field ideal of a closed point is its singleton. -/
theorem support_ker_fromSpecResidueField_of_isClosed {p : X} (hp : IsClosed ({p} : Set X)) :
    ((X.fromSpecResidueField p).ker.support : Set X) = {p} := by
  rw [ker_fromSpecResidueField_eq_vanishingIdeal, IdealSheafData.coe_support_vanishingIdeal,
    Closeds.coe_mk, hp.closure_eq]

/-- Pulling a point ideal back along a morphism missing the closed point gives the unit ideal,
and conversely. -/
theorem Hom.comap_ker_fromSpecResidueField_eq_top_iff (i : Y ⟶ X) {p : X}
    (hp : IsClosed ({p} : Set X)) :
    (X.fromSpecResidueField p).ker.comap i = ⊤ ↔ p ∉ Set.range i := by
  rw [← IdealSheafData.support_eq_bot_iff, ← Closeds.coe_eq_empty,
    IdealSheafData.support_comap, Closeds.coe_preimage,
    support_ker_fromSpecResidueField_of_isClosed hp, Set.preimage_singleton_eq_empty]

/-- Pullback along a closed immersion containing a point recovers its residue-field ideal on the
source. The point may be nonclosed. -/
@[simp]
theorem Hom.comap_ker_fromSpecResidueField_apply (i : Y ⟶ X) [IsClosedImmersion i] (p : Y) :
    (X.fromSpecResidueField (i p)).ker.comap i = (Y.fromSpecResidueField p).ker := by
  rw [← Hom.ker_comp_of_isIso (Spec.map (i.residueFieldMap p)),
    i.SpecMap_residueFieldMap_fromSpecResidueField, Hom.comap_ker_comp_of_isClosedImmersion]

/-- At a point, the stalk of the ideal of its reduced closure is the maximal ideal. -/
theorem stalkIdeal_ker_fromSpecResidueField (p : X) :
    (X.fromSpecResidueField p).ker.stalkIdeal p = IsLocalRing.maximalIdeal _ := by
  obtain ⟨U, hU, hp, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top p)
  rw [ker_fromSpecResidueField_eq_vanishingIdeal, IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ p hp,
    IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes hp specializes_rfl,
    TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id]

namespace IdealSheafData

/-- An ideal sheaf cosupported at a single point contains a power of the maximal ideal at that
point whenever its local ring is Noetherian. The unit ideal is included. -/
theorem exists_maximalIdeal_pow_le_stalkIdeal_of_support_subset_singleton
    (I : X.IdealSheafData) {p : X} [IsNoetherianRing (X.presheaf.stalk p)]
    (hI : (I.support : Set X) ⊆ {p}) :
    ∃ n : ℕ, IsLocalRing.maximalIdeal (X.presheaf.stalk p) ^ n ≤ I.stalkIdeal p := by
  have hrad : IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩ ≤ I.radical := by
    rw [← IdealSheafData.vanishingIdeal_support]
    exact IdealSheafData.vanishingIdeal_antimono fun x hx ↦ subset_closure (hI hx)
  have h := IdealSheafData.stalkIdeal_mono hrad p
  rw [← ker_fromSpecResidueField_eq_vanishingIdeal, stalkIdeal_ker_fromSpecResidueField]
    at h
  obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top p)
  rw [I.radical.stalkIdeal_eq_map ⟨U, hU⟩ p hpU, IdealSheafData.radical_ideal,
    I.map_radical_ideal_germ ⟨U, hU⟩ p hpU, ← I.stalkIdeal_eq_map ⟨U, hU⟩ p hpU] at h
  exact Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)

/-- The open neighbourhood of `p` obtained by removing the other points of a finite closed
support. Restricting to this open isolates the contribution of the stalk at `p`. -/
noncomputable def supportIsolatingOpen {X : Scheme.{u}} (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite) (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X))
    (p : X) : X.Opens :=
  ⟨((I.support : Set X) \ {p})ᶜ, by
    rw [isOpen_compl_iff, ← Set.biUnion_of_singleton ((I.support : Set X) \ {p})]
    exact hfin.sdiff.isClosed_biUnion fun q hq ↦ hclosed q hq.1⟩

/-- The point singled out by `supportIsolatingOpen` lies in that open. -/
theorem mem_supportIsolatingOpen {X : Scheme.{u}} (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite) (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X))
    (p : X) : p ∈ supportIsolatingOpen I hfin hclosed p :=
  fun h ↦ h.2 rfl

/-- On `supportIsolatingOpen`, the ideal sheaf is supported only at the chosen point. -/
theorem support_comap_supportIsolatingOpen_subset {X : Scheme.{u}} (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite) (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X))
    (p : X) :
    ((I.comap (supportIsolatingOpen I hfin hclosed p).ι).support :
        Set (supportIsolatingOpen I hfin hclosed p).toScheme) ⊆
      {⟨p, mem_supportIsolatingOpen I hfin hclosed p⟩} := by
  intro x hx
  rw [support_comap] at hx
  refine Subtype.ext ?_
  by_contra hne
  exact x.property ⟨hx, hne⟩

/-- At every point, an ideal sheaf with finite closed support contains a power of the maximal
ideal in the stalk, on a locally Noetherian scheme. -/
theorem exists_maximalIdeal_pow_le_stalkIdeal_of_finite_support
    {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite)
    (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X)) {p : X} :
    ∃ s : ℕ, maximalIdeal (X.presheaf.stalk p) ^ s ≤ I.stalkIdeal p := by
  let U := supportIsolatingOpen I hfin hclosed p
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  let pU : U.toScheme := ⟨p, mem_supportIsolatingOpen I hfin hclosed p⟩
  have : IsNoetherianRing (U.toScheme.presheaf.stalk pU) := inferInstance
  obtain ⟨s, hs⟩ := (I.comap U.ι).exists_maximalIdeal_pow_le_stalkIdeal_of_support_subset_singleton
    (support_comap_supportIsolatingOpen_subset I hfin hclosed p)
  let e := (asIso (U.ι.stalkMap pU)).commRingCatIsoToRingEquiv
  have hs' : maximalIdeal (X.presheaf.stalk (U.ι pU)) ^ s ≤ I.stalkIdeal (U.ι pU) := by
    rw [← Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := I.stalkIdeal (U.ι pU)),
      ← Ideal.comap_map_of_bijective e.toRingHom e.bijective
        (I := maximalIdeal (X.presheaf.stalk (U.ι pU)) ^ s)]
    refine Ideal.comap_mono ?_
    simp only [RingEquiv.toRingHom_eq_coe, Ideal.map_pow, map_ringEquiv_maximalIdeal e]
    rw [← RingEquiv.toRingHom_eq_coe, ← I.stalkIdeal_comap_of_isIso U.ι pU]
    exact hs
  refine ⟨s, ?_⟩
  convert hs' <;> simp [pU]

/-- An ideal sheaf with finite closed support has finite stalk colength on a locally
Noetherian scheme. -/
theorem length_quotient_stalkIdeal_lt_top_of_finite_support {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite)
    (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X)) {p : X} :
    Module.length (X.presheaf.stalk p) (X.presheaf.stalk p ⧸ I.stalkIdeal p) < ⊤ := by
  obtain ⟨s, hs⟩ := I.exists_maximalIdeal_pow_le_stalkIdeal_of_finite_support hfin hclosed (p := p)
  have hfinLen : Module.length (X.presheaf.stalk p)
      (X.presheaf.stalk p ⧸ maximalIdeal (X.presheaf.stalk p) ^ s) < ⊤ :=
    (Module.length_ne_top_iff.mpr (TauCeti.isFiniteLength_quotient_maximalIdeal_pow s)).lt_top
  exact (TauCeti.length_quotient_anti hs).trans_lt hfinLen

/-- For a closed point `x`, an ideal sheaf lies in the `r`th power of the ideal sheaf of `x`
exactly when its stalk ideal at `x` lies in the `r`th power of the maximal ideal of `𝒪_{X,x}`. -/
theorem le_vanishingIdeal_closure_singleton_pow_iff {x : X} (hx : IsClosed ({x} : Set X))
    {I : X.IdealSheafData} {r : ℕ} :
    I ≤ vanishingIdeal ⟨closure {x}, isClosed_closure⟩ ^ r ↔
      I.stalkIdeal x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ r := by
  rw [le_iff_forall_stalkIdeal_le]
  refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
  · simpa only [stalkIdeal_pow, ← ker_fromSpecResidueField_eq_vanishingIdeal,
      stalkIdeal_ker_fromSpecResidueField] using h x
  rw [stalkIdeal_pow]
  by_cases hy : y = x
  · subst hy
    rwa [← ker_fromSpecResidueField_eq_vanishingIdeal, stalkIdeal_ker_fromSpecResidueField]
  -- Away from the closed point `x`, the ideal sheaf of `x` is the unit ideal.
  have hy' : y ∉ (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).support := by
    rwa [← SetLike.mem_coe, coe_support_vanishingIdeal, Closeds.coe_mk, hx.closure_eq]
  rw [stalkIdeal_eq_top_of_notMem_support _ hy', Ideal.top_pow]
  exact le_top

end IdealSheafData

end AlgebraicGeometry.Scheme
