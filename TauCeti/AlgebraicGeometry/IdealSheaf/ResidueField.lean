/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Reduced
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Ideal sheaves of residue-field points

The scheme-theoretic image of a residue-field point is its reduced closure. For a closed point
this gives the ideal of a reduced point, and its pullback along a closed subscheme containing
the point is the corresponding residue-field ideal on that subscheme. For a closed point,
containment in a power of its ideal can be checked at its stalk
(`IdealSheafData.le_vanishingIdeal_closure_singleton_pow_iff`). Along any morphism, the
residue-field ideal of a point pushes forward to that of its image
(`Hom.map_ker_fromSpecResidueField`). The ideal of a reduced closed subscheme is the product of the
ideal of a closed point of it and the ideal of the other points, if these form a closed set
(`IdealSheafData.eq_vanishingIdeal_mul_ker_fromSpecResidueField`).

Adapted from [QPainleve, IdealSheaf/ResidueField](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/ResidueField.lean)
(Apache-2.0).
-/

public section

open CategoryTheory TopologicalSpace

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

/-- The pushforward of the ideal of the reduced closure of a point is the ideal of the reduced
closure of its image. The point may be nonclosed. -/
@[simp]
theorem Hom.map_ker_fromSpecResidueField (f : X ⟶ Y) (p : X) :
    (X.fromSpecResidueField p).ker.map f = (Y.fromSpecResidueField (f p)).ker := by
  rw [ker_fromSpecResidueField_eq_vanishingIdeal, ker_fromSpecResidueField_eq_vanishingIdeal,
    IdealSheafData.map_vanishingIdeal]
  exact congrArg _ (Closeds.ext (by rw [Closeds.coe_closure, Closeds.coe_mk, Closeds.coe_mk,
    closure_image_closure f.continuous, Set.image_singleton]))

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

/-- A point belongs to the support of an ideal sheaf exactly when its residue-field
morphism factors through the closed subscheme of the ideal sheaf. -/
theorem mem_support_iff_le_ker_fromSpecResidueField (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ I ≤ (X.fromSpecResidueField x).ker := by
  constructor
  · intro hx
    rw [← I.ker_subschemeι]
    apply I.subschemeι.ker_le_ker_of_range_subset
    rw [I.range_subschemeι, X.range_fromSpecResidueField, Set.singleton_subset_iff]
    exact hx
  · intro hx
    have h := (X.fromSpecResidueField x).range_subset_ker_support.trans (support_antitone hx)
    rwa [X.range_fromSpecResidueField, Set.singleton_subset_iff] at h

/-- An ideal sheaf is the unit ideal if its pullback to every residue field is the unit ideal. -/
theorem eq_top_of_forall_comap_fromSpecResidueField_eq_top (I : X.IdealSheafData)
    (h : ∀ x : X, I.comap (X.fromSpecResidueField x) = ⊤) : I = ⊤ := by
  rw [← I.support_eq_bot_iff]
  apply Closeds.ext
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hopen := (I.comap_eq_top_iff (X.fromSpecResidueField x)).mp (h x)
  let p : Spec (X.residueField x) := default
  have hp : p ∈ X.fromSpecResidueField x ⁻¹ᵁ I.support.compl := by
    rw [hopen]
    exact Opens.mem_top p
  -- Membership in this inverse image excludes the residue-field point from the support.
  change X.fromSpecResidueField x p ∉ I.support at hp
  rw [Scheme.fromSpecResidueField_apply] at hp
  exact hp hx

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

/-- Let `J` be the ideal of a reduced closed subscheme and `q` a closed point of its support such
that the other points of the support form a closed set. Then `J` is the product of the vanishing
ideal of the other points and the ideal of `q`. -/
theorem eq_vanishingIdeal_mul_ker_fromSpecResidueField (J : X.IdealSheafData)
    [IsReduced J.subscheme] {q : X} (hq : q ∈ J.support) (hqc : IsClosed ({q} : Set X))
    (hcl : IsClosed ((J.support : Set X) \ {q})) :
    J = vanishingIdeal ⟨(J.support : Set X) \ {q}, hcl⟩ * (X.fromSpecResidueField q).ker := by
  have hdisj : Disjoint (vanishingIdeal ⟨(J.support : Set X) \ {q}, hcl⟩).support
      (X.fromSpecResidueField q).ker.support := by
    rw [disjoint_iff, ← Closeds.coe_eq_empty, Closeds.coe_inf, coe_support_vanishingIdeal,
      support_ker_fromSpecResidueField_of_isClosed hqc, Closeds.coe_mk]
    exact Set.sdiff_inter_self
  rw [mul_eq_inf_of_disjoint_support hdisj, ker_fromSpecResidueField_eq_vanishingIdeal q,
    ← vanishingIdeal_sup]
  refine J.vanishingIdeal_support_of_isReduced.symm.trans (congrArg _ (Closeds.ext ?_))
  simp only [Closeds.coe_sup, Closeds.coe_mk, hqc.closure_eq,
    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hq)]

end IdealSheafData

end AlgebraicGeometry.Scheme
