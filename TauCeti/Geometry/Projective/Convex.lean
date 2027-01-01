/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Analysis.Normed.Group.Bounded
public import TauCeti.Analysis.Convex.Cone.Salient
public import TauCeti.LinearAlgebra.Projectivization.Basic
public import TauCeti.Topology.Algebra.Projectivization

/-!
# Convex and properly convex sets in projective space

For a finite-dimensional real normed space `V`, this file defines convex and properly convex
subsets of the projective space `ℙ ℝ V` and proves the cone description of properly convex sets
from `HigherTeichmullerTheoryDictionary` §1.2: a set is properly convex exactly when it is the
projectivisation of a convex cone whose closure is salient.

A subset `Ω` of `ℙ ℝ V` is *convex* (`IsProjConvex`) when it lies in an affine chart
`A_f = {[v] : f v ≠ 0}` of a nonzero linear form `f` and its image under the chart
`[v] ↦ v / f v` (`Projectivization.normalizedRep f`) is convex. It is *properly convex*
(`IsProperlyConvex`) when it and its closure are convex.

Main results:

* `isProperlyConvex_iff_exists_convexCone`: `Ω` is properly convex if and only if
  `Ω = ℙ(C)` for a convex cone `C` whose closure is salient.
* `convex_normalizedRep_image_iff_of_chart`: convexity in an affine chart does not depend on the
  chart, whenever the set lies in both charts.
* `closure_coneProjectivization`: the closure of the projectivisation of a convex cone `C` is the
  projectivisation of the closure of `C`.
* `IsProperlyConvex.exists_isBounded_chart`: the closure of a properly convex set lies in an
  affine chart and is bounded there.
* `isProjConvex_linearProjectionDomain` and `isProperlyConvex_singleton`: every affine chart is
  projectively convex, and every point of projective space is properly convex.

## References

* P.-L. Blayac and G. Viaggi, *Divisible convex sets with properly embedded cones*, Publ. Math.
  IHÉS 141 (2025), 99–189 (BV25), §3.1.
* J. Danciger, F. Guéritaud and F. Kassel, *Convex cocompact actions in real projective
  geometry*, arXiv:1704.08711 (DGK24), §1.1 and §2.1.
-/

public section

open Set
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Projectivisation of a set of vectors -/

/-- The projectivisation `ℙ(C) = {[v] : v ∈ C, v ≠ 0}` of a set `C` of vectors. -/
def coneProjectivization (C : Set V) : Set (ℙ ℝ V) :=
  {x | ∃ (v : V) (hv : v ≠ 0), v ∈ C ∧ mk ℝ v hv = x}

/-- The projectivisation of the empty set is empty. -/
@[simp]
theorem coneProjectivization_empty : coneProjectivization (∅ : Set V) = ∅ := by
  ext x
  simp [coneProjectivization]

/-- Projectivisation is monotone in the cone. -/
theorem coneProjectivization_mono {C D : Set V} (h : C ⊆ D) :
    coneProjectivization C ⊆ coneProjectivization D := by
  rintro x ⟨v, hv, hvC, rfl⟩
  exact ⟨v, hv, h hvC, rfl⟩

/-! ### Convex and properly convex sets -/

/-- A subset `Ω` of `ℙ ℝ V` is *convex* when it lies in an affine chart `A_f = {[v] : f v ≠ 0}`
of a nonzero linear form `f` and its image in `{f = 1}` under the chart map `normalizedRep f` is
convex. -/
def IsProjConvex (Ω : Set (ℙ ℝ V)) : Prop :=
  ∃ f : V →ₗ[ℝ] ℝ, f ≠ 0 ∧ Ω ⊆ linearProjectionDomain f ∧
    Convex ℝ (normalizedRep f '' Ω)

/-- A subset `Ω` of `ℙ ℝ V` is *properly convex* when it and its closure in `ℙ ℝ V` are convex. -/
def IsProperlyConvex (Ω : Set (ℙ ℝ V)) : Prop :=
  IsProjConvex Ω ∧ IsProjConvex (closure Ω)

/-- If a linear form is nonzero on a convex set, it has constant nonzero sign there. -/
private lemma sign_const_on_convex {S : Set V} (hS : Convex ℝ S) {g : V →ₗ[ℝ] ℝ}
    (hSg : ∀ u ∈ S, g u ≠ 0) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (0 < g u ∧ 0 < g v) ∨ (g u < 0 ∧ g v < 0) := by
  rcases lt_or_gt_of_ne (hSg u hu) with hune | hupos
  · rcases lt_or_gt_of_ne (hSg v hv) with hvneg | hvpos
    · exact Or.inr ⟨hune, hvneg⟩
    · exfalso
      set t : ℝ := (-g u) / (g v - g u) with htdef
      have hden : 0 < g v - g u := by linarith
      have ht_pos : 0 < t := div_pos (by linarith) hden
      have ht_lt : t < 1 := by rw [div_lt_one hden]; linarith
      have hmem : (1 - t) • u + t • v ∈ S :=
        hS hu hv (by linarith) ht_pos.le (by ring)
      have hzero : g ((1 - t) • u + t • v) = 0 := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have ht : t * (g v - g u) = -g u := by
          rw [htdef]; field_simp
        nlinarith
      exact hSg _ hmem hzero
  · rcases lt_or_gt_of_ne (hSg v hv) with hvneg | hvpos
    · exfalso
      set t : ℝ := g u / (g u - g v) with htdef
      have hden : 0 < g u - g v := by linarith
      have ht_pos : 0 < t := div_pos hupos hden
      have ht_lt : t < 1 := by rw [div_lt_one hden]; linarith
      have hmem : (1 - t) • u + t • v ∈ S :=
        hS hu hv (by linarith) ht_pos.le (by ring)
      have hzero : g ((1 - t) • u + t • v) = 0 := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have ht : t * (g u - g v) = g u := by
          rw [htdef]; field_simp
        nlinarith
      exact hSg _ hmem hzero
    · exact Or.inl ⟨hupos, hvpos⟩

/-- If `fa` and `fb` have the same nonzero sign and `fc = sa * fa + sb * fb` is a convex
combination of them, then `fc` has that sign and the reparametrised coefficients
`fc⁻¹ * (sa * fa)` and `fc⁻¹ * (sb * fb)` are nonnegative. -/
private lemma inv_mul_nonneg_of_same_sign {fa fb fc sa sb : ℝ} (hsa : 0 ≤ sa) (hsb : 0 ≤ sb)
    (hab : sa + sb = 1) (hfc : fc = sa * fa + sb * fb)
    (hsign : (0 < fa ∧ 0 < fb) ∨ (fa < 0 ∧ fb < 0)) :
    fc ≠ 0 ∧ 0 ≤ fc⁻¹ * (sa * fa) ∧ 0 ≤ fc⁻¹ * (sb * fb) := by
  rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hfcpos : 0 < fc := by
      rw [hfc]
      rcases eq_or_lt_of_le hsa with hsa0 | hsa_pos
      · have hsb1 : sb = 1 := by linarith
        rw [← hsa0, zero_mul, zero_add, hsb1, one_mul]
        exact h2
      · have h1' : 0 < sa * fa := mul_pos hsa_pos h1
        have h2' : 0 ≤ sb * fb := mul_nonneg hsb h2.le
        linarith
    exact ⟨hfcpos.ne', mul_nonneg (inv_nonneg.mpr hfcpos.le) (mul_nonneg hsa h1.le),
      mul_nonneg (inv_nonneg.mpr hfcpos.le) (mul_nonneg hsb h2.le)⟩
  · have hfcneg : fc < 0 := by
      rw [hfc]
      rcases eq_or_lt_of_le hsa with hsa0 | hsa_pos
      · have hsb1 : sb = 1 := by linarith
        rw [← hsa0, zero_mul, zero_add, hsb1, one_mul]
        exact h2
      · have h1' : sa * fa < 0 := mul_neg_of_pos_of_neg hsa_pos h1
        have h2' : sb * fb ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsb h2.le
        linarith
    exact ⟨hfcneg.ne, mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hfcneg.le)
      (mul_nonpos_of_nonneg_of_nonpos hsa h1.le),
      mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hfcneg.le)
      (mul_nonpos_of_nonneg_of_nonpos hsb h2.le)⟩

/-- A point lying in two affine charts has normalized representatives related by the scalar
`(g (normalizedRep f x))⁻¹`; in particular `f` of the `g`-representative is that scalar. -/
private lemma normalizedRep_chart_relation {f g : V →ₗ[ℝ] ℝ} {x : ℙ ℝ V}
    (hx_f : x ∈ linearProjectionDomain f) :
    normalizedRep g x = (g (normalizedRep f x))⁻¹ • normalizedRep f x ∧
      f (normalizedRep g x) = (g (normalizedRep f x))⁻¹ := by
  have h1 : normalizedRep g x = (g (normalizedRep f x))⁻¹ • normalizedRep f x := by
    conv_lhs => rw [← mk_normalizedRep hx_f]
    rw [normalizedRep_mk]
  exact ⟨h1, by rw [h1, map_smul, smul_eq_mul, apply_normalizedRep hx_f, mul_one]⟩

/-- On the `f`-chart image of a set contained in the `g`-chart, `g` is nonzero. -/
private lemma g_ne_zero_on_normalizedRep_image {f g : V →ₗ[ℝ] ℝ} {Ω : Set (ℙ ℝ V)}
    (hΩf : Ω ⊆ linearProjectionDomain f) (hΩg : Ω ⊆ linearProjectionDomain g) :
    ∀ w ∈ normalizedRep f '' Ω, g w ≠ 0 := by
  rintro w ⟨z, hzΩ, rfl⟩ h0
  have hrel := normalizedRep_chart_relation (g := g) (hΩf hzΩ)
  rw [h0, inv_zero, zero_smul] at hrel
  exact normalizedRep_ne_zero (hΩg hzΩ) hrel.1

/-- **Chart change preserves convexity.** If `Ω` lies in the affine charts of both `f` and `g`
and its image under `normalizedRep f` is convex, then its image under `normalizedRep g` is
convex. -/
private lemma convex_normalizedRep_image_of_convex {f g : V →ₗ[ℝ] ℝ} {Ω : Set (ℙ ℝ V)}
    (hΩf : Ω ⊆ linearProjectionDomain f) (hΩg : Ω ⊆ linearProjectionDomain g)
    (hconv : Convex ℝ (normalizedRep f '' Ω)) :
    Convex ℝ (normalizedRep g '' Ω) := by
  rintro a ⟨x, hxΩ, rfl⟩ b ⟨y, hyΩ, rfl⟩ sa sb hsa hsb hab
  set u : V := normalizedRep f x with hu_def
  set v : V := normalizedRep f y with hv_def
  set a : V := normalizedRep g x with ha_def
  set b : V := normalizedRep g y with hb_def
  obtain ⟨ha_eq, hfa⟩ : a = (g u)⁻¹ • u ∧ f a = (g u)⁻¹ := by
    rw [ha_def, hu_def]; exact normalizedRep_chart_relation (g := g) (hΩf hxΩ)
  obtain ⟨hb_eq, hfb⟩ : b = (g v)⁻¹ • v ∧ f b = (g v)⁻¹ := by
    rw [hb_def, hv_def]; exact normalizedRep_chart_relation (g := g) (hΩf hyΩ)
  have hsign := sign_const_on_convex hconv (g_ne_zero_on_normalizedRep_image hΩf hΩg)
    (u := u) (v := v) ⟨x, hxΩ, hu_def.symm⟩ ⟨y, hyΩ, hv_def.symm⟩
  have hsign' : (0 < f a ∧ 0 < f b) ∨ (f a < 0 ∧ f b < 0) := by
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [hfa]; exact inv_pos.mpr h1, by rw [hfb]; exact inv_pos.mpr h2⟩
    · exact Or.inr ⟨by rw [hfa]; exact inv_lt_zero'.2 h1, by rw [hfb]; exact inv_lt_zero'.2 h2⟩
  set c : V := sa • a + sb • b with hc_def
  have hfc_eq : f c = sa * f a + sb * f b := by simp [c, map_add, map_smul, smul_eq_mul]
  have hmain := inv_mul_nonneg_of_same_sign hsa hsb hab hfc_eq hsign'
  have ha_rep : a = f a • u := by rw [hfa]; exact ha_eq
  have hb_rep : b = f b • v := by rw [hfb]; exact hb_eq
  have hc_exp : c = (sa * f a) • u + (sb * f b) • v := by
    conv_lhs => rw [hc_def, ha_rep, hb_rep]
    simp only [smul_smul]
  set w : V := (f c)⁻¹ • c with hw_def
  have hw_eq : w = ((f c)⁻¹ * (sa * f a)) • u + ((f c)⁻¹ * (sb * f b)) • v := by
    rw [hw_def, hc_exp]; simp only [smul_add, smul_smul]
  have hwS : w ∈ normalizedRep f '' Ω := by
    have hmem := hconv ⟨x, hxΩ, hu_def.symm⟩ ⟨y, hyΩ, hv_def.symm⟩ hmain.2.1 hmain.2.2 (by
      rw [show (f c)⁻¹ * (sa * f a) + (f c)⁻¹ * (sb * f b) =
        (f c)⁻¹ * (sa * f a + sb * f b) from by ring, ← hfc_eq, inv_mul_cancel₀ hmain.1])
    rwa [← hw_eq] at hmem
  obtain ⟨z, hzΩ, hzw⟩ := hwS
  have hgc : g c = 1 := by
    rw [hc_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      apply_normalizedRep (hΩg hxΩ), apply_normalizedRep (hΩg hyΩ), mul_one, mul_one, hab]
  have hcw : c = f c • w := by
    rw [hw_def, smul_smul, mul_inv_cancel₀ hmain.1, one_smul]
  have hgw : g w = (f c)⁻¹ := by
    rw [hcw, map_smul, smul_eq_mul] at hgc
    exact eq_inv_of_mul_eq_one_right hgc
  have hnorm : normalizedRep g z = c := by
    conv_lhs => rw [← mk_normalizedRep (hΩf hzΩ)]
    rw [normalizedRep_mk, hzw, hgw, inv_inv]
    exact hcw.symm
  exact ⟨z, hzΩ, hnorm⟩


/-- **Chart independence.** If `Ω` lies in the affine charts of both `f` and `g`, then its image
under `normalizedRep f` is convex if and only if its image under `normalizedRep g` is convex. -/
theorem convex_normalizedRep_image_iff_of_chart {f g : V →ₗ[ℝ] ℝ} {Ω : Set (ℙ ℝ V)}
    (hΩf : Ω ⊆ linearProjectionDomain f) (hΩg : Ω ⊆ linearProjectionDomain g) :
    Convex ℝ (normalizedRep f '' Ω) ↔ Convex ℝ (normalizedRep g '' Ω) :=
  ⟨fun h => convex_normalizedRep_image_of_convex hΩf hΩg h,
    fun h => convex_normalizedRep_image_of_convex hΩg hΩf h⟩

/-- On any affine chart in which a convex set lies, its image is convex. -/
theorem IsProjConvex.convex_normalizedRep {Ω : Set (ℙ ℝ V)} (h : IsProjConvex Ω)
    {f : V →ₗ[ℝ] ℝ} (hΩf : Ω ⊆ linearProjectionDomain f) :
    Convex ℝ (normalizedRep f '' Ω) := by
  obtain ⟨g, -, hΩg, hconv⟩ := h
  exact (convex_normalizedRep_image_iff_of_chart hΩf hΩg).2 hconv

/-- A set lying in an affine chart is projectively convex exactly when its chart image is
convex. -/
theorem isProjConvex_iff_convex_normalizedRep {Ω : Set (ℙ ℝ V)} {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0)
    (hΩf : Ω ⊆ linearProjectionDomain f) :
    IsProjConvex Ω ↔ Convex ℝ (normalizedRep f '' Ω) :=
  ⟨fun h => h.convex_normalizedRep hΩf, fun h => ⟨f, hf, hΩf, h⟩⟩

/-- In a finite-dimensional nontrivial normed space there is a nonzero linear form. -/
private lemma exists_ne_zero_linearForm [FiniteDimensional ℝ V] [Nontrivial V] :
    ∃ f : V →ₗ[ℝ] ℝ, f ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv
  exact ⟨f.toLinearMap, fun h => hf (by simpa using congrArg (fun g : V →ₗ[ℝ] ℝ => g v) h)⟩

/-- The empty set is projectively convex in positive dimension. -/
theorem isProjConvex_empty [FiniteDimensional ℝ V] [Nontrivial V] :
    IsProjConvex (∅ : Set (ℙ ℝ V)) := by
  obtain ⟨f, hf⟩ := exists_ne_zero_linearForm (V := V)
  exact ⟨f, hf, by simp, by simpa using (convex_empty : Convex ℝ (∅ : Set V))⟩

/-- Proper convexity is convexity of the set together with convexity of its closure. -/
theorem isProperlyConvex_iff (Ω : Set (ℙ ℝ V)) :
    IsProperlyConvex Ω ↔ IsProjConvex Ω ∧ IsProjConvex (closure Ω) :=
  Iff.rfl

/-- A properly convex set is projectively convex. -/
theorem IsProperlyConvex.isProjConvex {Ω : Set (ℙ ℝ V)} (h : IsProperlyConvex Ω) :
    IsProjConvex Ω :=
  h.1

/-- The closure of a properly convex set is projectively convex. -/
theorem IsProperlyConvex.isProjConvex_closure {Ω : Set (ℙ ℝ V)} (h : IsProperlyConvex Ω) :
    IsProjConvex (closure Ω) :=
  h.2

/-- The empty set is properly convex in positive dimension. -/
theorem isProperlyConvex_empty [FiniteDimensional ℝ V] [Nontrivial V] :
    IsProperlyConvex (∅ : Set (ℙ ℝ V)) := by
  rw [isProperlyConvex_iff, closure_empty]
  exact ⟨isProjConvex_empty, isProjConvex_empty⟩

/-! ### Closure of the projectivisation of a convex cone -/

/-- The preimage under `mk'` of the projectivisation of a convex cone `C` is the union of `C`
and `-C`, away from the origin: a nonzero vector spans a line of `ℙ(C)` exactly when it or its
negative lies in `C`. -/
private lemma preimage_coneProjectivization {C : ConvexCone ℝ V} :
    (mk' ℝ ⁻¹' coneProjectivization (C : Set V) : Set {v : V // v ≠ 0}) =
      {v | v.val ∈ C ∨ -v.val ∈ C} := by
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, coneProjectivization]
  constructor
  · rintro ⟨w, hw0, hwC, hEq⟩
    rw [mk'_eq_mk, mk_eq_mk_iff' ℝ w v.val hw0 v.property] at hEq
    obtain ⟨a, ha⟩ := hEq
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, zero_smul] at ha
      exact hw0 ha.symm
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · right
      convert C.smul_mem (inv_pos.mpr (neg_pos.mpr hneg)) hwC using 1
      rw [← ha, smul_smul]
      have hmul : (-a)⁻¹ * a = -1 := by field_simp
      rw [hmul, neg_one_smul]
    · left
      convert C.smul_mem (inv_pos.mpr hpos) hwC using 1
      rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  · rintro (hv | hnv)
    · exact ⟨v.val, v.property, hv, by rw [mk'_eq_mk]⟩
    · refine ⟨-v.val, neg_ne_zero.mpr v.property, hnv, ?_⟩
      rw [mk'_eq_mk, mk_eq_mk_iff' ℝ (-v.val) v.val (neg_ne_zero.mpr v.property) v.property]
      exact ⟨-1, by simp⟩

/-- The projectivisation of a closed convex cone is closed. -/
theorem isClosed_coneProjectivization {C : ConvexCone ℝ V} (hC : IsClosed (C : Set V)) :
    IsClosed (coneProjectivization (C : Set V)) := by
  rw [← isQuotientMap_mk'.isClosed_preimage]
  rw [preimage_coneProjectivization]
  have hneg : IsClosed {x : V | -x ∈ C} := hC.preimage continuous_neg
  have h : IsClosed ((Subtype.val : {v : V // v ≠ 0} → V) ⁻¹'
      ((C : Set V) ∪ {x : V | -x ∈ C})) :=
    (hC.union hneg).preimage continuous_subtypeVal
  convert h using 1
  ext v
  simp

/-- The closure of the projectivisation of a convex cone `C` is the projectivisation of the
closure of `C`. -/
theorem closure_coneProjectivization (C : ConvexCone ℝ V) :
    closure (coneProjectivization (C : Set V)) = coneProjectivization (C.closure : Set V) := by
  have hclosed : IsClosed (C.closure : Set V) := by
    rw [ConvexCone.coe_closure]
    exact isClosed_closure
  refine subset_antisymm ?_ ?_
  · calc closure (coneProjectivization (C : Set V))
        ⊆ closure (coneProjectivization (C.closure : Set V)) :=
          closure_mono (coneProjectivization_mono subset_closure)
      _ = coneProjectivization (C.closure : Set V) :=
          (isClosed_coneProjectivization hclosed).closure_eq
  · intro x hx
    obtain ⟨v, hv0, hvC, rfl⟩ := hx
    rw [mem_closure_iff]
    intro o ho hxo
    have hU : IsOpen (mk' ℝ ⁻¹' o : Set {w : V // w ≠ 0}) := ho.preimage continuous_mk'
    rw [isOpen_induced_iff] at hU
    obtain ⟨W, hWopen, hWU⟩ := hU
    have hvW : v ∈ W := by
      have hmem : (⟨v, hv0⟩ : {w : V // w ≠ 0}) ∈ mk' ℝ ⁻¹' o := by
        rw [Set.mem_preimage]
        simpa [mk'_eq_mk] using hxo
      rw [← hWU] at hmem
      simpa using hmem
    have hW'open : IsOpen (W ∩ ({0}ᶜ : Set V)) := hWopen.inter isOpen_compl_singleton
    obtain ⟨w, hwW, hwC⟩ := (mem_closure_iff.1 hvC) _ hW'open ⟨hvW, hv0⟩
    have hw0 : w ≠ 0 := hwW.2
    refine ⟨mk ℝ w hw0, ?_, ?_⟩
    · have hmem : (⟨w, hw0⟩ : {w : V // w ≠ 0}) ∈ mk' ℝ ⁻¹' o := by
        rw [← hWU]
        exact hwW.1
      simpa [mk'_eq_mk] using hmem
    · exact ⟨w, hw0, hwC, rfl⟩

/-! ### The convex cone over a set of vectors -/

/-- The convex cone over a convex set `S`: the origin together with all positive scalar multiples
of the points of `S`. -/
def coneOver (S : Set V) (hS : Convex ℝ S) : ConvexCone ℝ V where
  carrier := {x | x = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ v ∈ S, x = t • v}
  smul_mem' := by
    intro c hc x hx
    rcases hx with rfl | ⟨t, ht, v, hvS, rfl⟩
    · left
      simp
    · right
      exact ⟨c * t, mul_pos hc ht, v, hvS, by rw [smul_smul]⟩
  add_mem' := by
    intro x hx y hy
    rcases hx with hx0 | ⟨t, ht, u, huS, rfl⟩
    · rw [hx0, zero_add]
      exact hy
    rcases hy with hy0 | ⟨s, hs, v, hvS, rfl⟩
    · rw [hy0, add_zero]
      exact Or.inr ⟨t, ht, u, huS, rfl⟩
    · right
      have hts : 0 < t + s := add_pos ht hs
      refine ⟨t + s, hts, (t / (t + s)) • u + (s / (t + s)) • v, ?_, ?_⟩
      · exact hS huS hvS (a := t / (t + s)) (b := s / (t + s)) (by positivity) (by positivity)
          (by field_simp)
      · rw [smul_add, smul_smul, smul_smul]
        have h1 : (t + s) * (t / (t + s)) = t := by field_simp
        have h2 : (t + s) * (s / (t + s)) = s := by field_simp
        rw [h1, h2]

/-- Membership in the cone over a convex set. -/
theorem mem_coneOver_iff {S : Set V} {hS : Convex ℝ S} {x : V} :
    x ∈ coneOver S hS ↔ x = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ v ∈ S, x = t • v :=
  Iff.rfl

/-- On the cone over a set where `g` equals `1`, the form `g` is positive away from the
origin. -/
private lemma coneOver_pos_of_mem {S : Set V} (hS : Convex ℝ S) {g : V →ₗ[ℝ] ℝ}
    (hSg : ∀ v ∈ S, g v = 1) {x : V} (hx : x ∈ coneOver S hS) (hx0 : x ≠ 0) : 0 < g x := by
  rcases hx with rfl | ⟨t, ht, v, hvS, rfl⟩
  · exact absurd rfl hx0
  · rw [map_smul, smul_eq_mul, hSg v hvS, mul_one]
    exact ht

/-- In the closure of the cone over a set on which `g` equals `1`, the form `g` is
nonnegative. -/
private lemma g_nonneg_of_mem_closure_coneOver {S : Set V} (hS : Convex ℝ S) {g : V →ₗ[ℝ] ℝ}
    (hg : Continuous g) (hSg : ∀ v ∈ S, g v = 1) {x : V} (hx : x ∈ (coneOver S hS).closure) :
    0 ≤ g x := by
  have hsub : (coneOver S hS : Set V) ⊆ {y | 0 ≤ g y} := by
    rintro y (rfl | ⟨t, ht, v, hvS, rfl⟩)
    · simp
    · rw [Set.mem_ofPred_eq, map_smul, smul_eq_mul, hSg v hvS, mul_one]
      exact ht.le
  have hclosed : IsClosed {y : V | 0 ≤ g y} := isClosed_le continuous_const hg
  exact hclosed.closure_subset_iff.2 hsub hx

/-- If `0 < R` and `‖v‖ ≤ R`, then `‖t • v‖ < ‖x‖ / 2` once `t < ‖x‖ / (2 (R + 1))`. -/
private lemma norm_smul_lt_half {R t : ℝ} {v x : V} (hR : 0 < R) (ht : 0 < t)
    (hvR : ‖v‖ ≤ R) (ht_small : t < ‖x‖ / (2 * (R + 1))) : ‖t • v‖ < ‖x‖ / 2 := by
  have h1 : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have h2 : t * ‖v‖ ≤ t * R := by gcongr
  have h3 : t * R < (‖x‖ / (2 * (R + 1))) * R := by gcongr
  have h4 : (‖x‖ / (2 * (R + 1))) * R ≤ ‖x‖ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg x, hR.le]
  rw [h1]
  linarith

/-- In the closure of the cone over a nonempty bounded set `S ⊆ {g = 1}`, a point with `g = 0`
is zero: boundedness prevents positive multiples of points of `S` from approaching a nonzero
point of the hyperplane `{g = 0}`. -/
private lemma eq_zero_of_mem_closure_coneOver_of_g_eq_zero {S : Set V} (hS : Convex ℝ S)
    {g : V →ₗ[ℝ] ℝ} (hg : Continuous g) (hSg : ∀ v ∈ S, g v = 1)
    (hSbdd : ∃ R, ∀ v ∈ S, ‖v‖ ≤ R) (hSne : S.Nonempty) {x : V}
    (hx : x ∈ (coneOver S hS).closure) (hgx : g x = 0) : x = 0 := by
  by_contra hx0
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨R, hR⟩ := hSbdd
  obtain ⟨v0, hv0S⟩ := hSne
  have hv0ne : v0 ≠ 0 := by
    intro h
    have h1 := hSg v0 hv0S
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hRpos : 0 < R := (norm_pos_iff.mpr hv0ne).trans_le (hR v0 hv0S)
  obtain ⟨ε1, hε1pos, hε1⟩ := Metric.continuousAt_iff.1 hg.continuousAt
    (‖x‖ / (2 * (R + 1))) (by positivity)
  set ε : ℝ := min ε1 (‖x‖ / 2)
  have hεpos : 0 < ε := lt_min hε1pos (half_pos hxpos)
  obtain ⟨c, hcC, hdc⟩ := Metric.mem_closure_iff.1 hx ε hεpos
  have hdc' : dist c x < ε := by rwa [dist_comm] at hdc
  have hcne : c ≠ 0 := by
    intro h0
    have hdist : dist c x = ‖x‖ := by rw [h0]; simp [dist_eq_norm]
    have hlt : dist c x < ‖x‖ / 2 := lt_of_lt_of_le hdc' (min_le_right _ _)
    rw [hdist] at hlt
    linarith
  rcases hcC with hc0 | ⟨t, ht, v, hvS, hc_eq⟩
  · exact hcne hc0
  subst hc_eq
  have hgc : g (t • v) = t := by rw [map_smul, smul_eq_mul, hSg v hvS, mul_one]
  have hcont := hε1 (show dist (t • v) x < ε1 from lt_of_lt_of_le hdc' (min_le_left _ _))
  rw [hgc, hgx] at hcont
  have ht_small : t < ‖x‖ / (2 * (R + 1)) := by
    simpa [Real.norm_eq_abs, abs_of_pos ht, dist_eq_norm] using hcont
  have hnormc : ‖t • v‖ < ‖x‖ / 2 := norm_smul_lt_half hRpos ht (hR v hvS) ht_small
  have htri : ‖x‖ ≤ dist (t • v) x + ‖t • v‖ := by
    simpa [dist_eq_norm, norm_sub_rev, sub_add_cancel] using norm_add_le (x - t • v) (t • v)
  have hlt : dist (t • v) x < ‖x‖ / 2 := lt_of_lt_of_le hdc' (min_le_right _ _)
  linarith

/-- In the closure of the cone over a bounded convex set `S` on which `g` equals `1`, every
nonzero point has `g > 0`. -/
private lemma closure_coneOver_subset {S : Set V} (hS : Convex ℝ S) {g : V →ₗ[ℝ] ℝ}
    (hg : Continuous g) (hSg : ∀ v ∈ S, g v = 1) (hSbdd : ∃ R, ∀ v ∈ S, ‖v‖ ≤ R)
    (hSne : S.Nonempty) {x : V} (hx : x ∈ (coneOver S hS).closure) :
    x = 0 ∨ 0 < g x := by
  have hx_nonneg : 0 ≤ g x := g_nonneg_of_mem_closure_coneOver hS hg hSg hx
  rcases lt_or_ge (0 : ℝ) (g x) with hpos | hnonpos
  · exact Or.inr hpos
  · exact Or.inl (eq_zero_of_mem_closure_coneOver_of_g_eq_zero hS hg hSg hSbdd hSne hx
      (le_antisymm hnonpos hx_nonneg))


/-- The closure of the cone over a bounded convex set `S` on which `g` equals `1` is salient. -/
private lemma salient_closure_coneOver {S : Set V} (hS : Convex ℝ S) {g : V →ₗ[ℝ] ℝ}
    (hg : Continuous g) (hSg : ∀ v ∈ S, g v = 1) (hSbdd : ∃ R, ∀ v ∈ S, ‖v‖ ≤ R)
    (hSne : S.Nonempty) : (coneOver S hS).closure.Salient := by
  intro x hx hx0 hnegx
  have hxpos : 0 < g x := by
    rcases closure_coneOver_subset hS hg hSg hSbdd hSne hx with h | h
    · exact absurd h hx0
    · exact h
  have hnegpos := (closure_coneOver_subset hS hg hSg hSbdd hSne hnegx).resolve_left
    (neg_ne_zero.mpr hx0)
  rw [map_neg] at hnegpos
  linarith

/-- Every nonempty properly convex set is the projectivisation of a convex cone whose closure
is salient. -/
private lemma exists_convexCone_of_ne_empty [FiniteDimensional ℝ V] {Ω : Set (ℙ ℝ V)}
    (h : IsProperlyConvex Ω) (hΩempty : Ω ≠ ∅) :
    ∃ C : ConvexCone ℝ V, C.closure.Salient ∧ Ω = coneProjectivization (C : Set V) := by
  obtain ⟨g, -, hΩg_cl, -⟩ := h.2
  obtain ⟨f, -, hΩf, hconv_f⟩ := h.1
  have hgcont : Continuous g := g.continuous_of_finiteDimensional
  have hΩg : Ω ⊆ linearProjectionDomain g := subset_closure.trans hΩg_cl
  have hconv_Ω : Convex ℝ (normalizedRep g '' Ω) :=
    (convex_normalizedRep_image_iff_of_chart hΩf hΩg).1 hconv_f
  set S : Set V := normalizedRep g '' Ω
  have hSbdd : ∃ R, ∀ v ∈ S, ‖v‖ ≤ R := by
    have hTcompact : IsCompact (normalizedRep g '' closure Ω) :=
      isClosed_closure.isCompact.image_of_continuousOn
        ((continuousOn_normalizedRep hgcont).mono hΩg_cl)
    obtain ⟨R, hR⟩ := hTcompact.exists_bound_of_continuousOn (f := id) continuousOn_id
    exact ⟨R, fun v hvS => hR v (image_mono subset_closure hvS)⟩
  have hSg : ∀ v ∈ S, g v = 1 := by
    rintro v ⟨x, hxΩ, rfl⟩
    exact apply_normalizedRep (hΩg hxΩ)
  have hSne : S.Nonempty := by
    obtain ⟨x, hxΩ⟩ := Set.ne_empty_iff_nonempty.1 hΩempty
    exact ⟨normalizedRep g x, x, hxΩ, rfl⟩
  let C : ConvexCone ℝ V := coneOver S hconv_Ω
  refine ⟨C, salient_closure_coneOver hconv_Ω hgcont hSg hSbdd hSne, ?_⟩
  ext x
  constructor
  · intro hxΩ
    have hvS : normalizedRep g x ∈ S := ⟨x, hxΩ, rfl⟩
    have hvne : normalizedRep g x ≠ 0 := normalizedRep_ne_zero (hΩg hxΩ)
    have hmem : normalizedRep g x ∈ (C : Set V) := by
      right
      exact ⟨1, one_pos, normalizedRep g x, hvS, by simp⟩
    exact ⟨normalizedRep g x, hvne, hmem, mk_normalizedRep (hΩg hxΩ)⟩
  · rintro ⟨w, hw0, hwC, rfl⟩
    rcases hwC with hw0' | ⟨t, -, v, hvS, rfl⟩
    · exact absurd hw0' hw0
    obtain ⟨y, hyΩ, rfl⟩ := hvS
    have hyne : normalizedRep g y ≠ 0 := normalizedRep_ne_zero (hΩg hyΩ)
    have hmk : mk ℝ (t • normalizedRep g y) hw0 =
        mk ℝ (normalizedRep g y) hyne := by
      rw [mk_eq_mk_iff' ℝ (t • normalizedRep g y) (normalizedRep g y) hw0 hyne]
      exact ⟨t, rfl⟩
    rw [hmk, mk_normalizedRep (hΩg hyΩ)]
    exact hyΩ

/-- Every properly convex set is the projectivisation of a convex cone whose closure is
salient. -/
theorem IsProperlyConvex.exists_convexCone [FiniteDimensional ℝ V] [Nontrivial V]
    {Ω : Set (ℙ ℝ V)} (h : IsProperlyConvex Ω) :
    ∃ C : ConvexCone ℝ V, C.closure.Salient ∧ Ω = coneProjectivization (C : Set V) := by
  by_cases hΩempty : Ω = ∅
  · refine ⟨⊥, ?_, ?_⟩
    · have hbot : (⊥ : ConvexCone ℝ V).closure = ⊥ := by
        ext x
        simp
      rw [hbot]
      intro x hx
      exact (ConvexCone.notMem_bot hx).elim
    · rw [hΩempty]
      ext x
      simp [coneProjectivization]
  · exact exists_convexCone_of_ne_empty h hΩempty


/-! ### The converse: projectivisations of salient cones are properly convex -/

/-- The level set `{f = 1}` of a linear form is convex. -/
private lemma convex_eq_one (f : V →ₗ[ℝ] ℝ) : Convex ℝ {x : V | f x = 1} := by
  intro x hx y hy a b _ _ hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [map_add, map_smul, map_smul, hx, hy, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]

/-- Every affine chart of projective space is projectively convex. -/
theorem isProjConvex_linearProjectionDomain [FiniteDimensional ℝ V] [Nontrivial V]
    (f : V →ₗ[ℝ] ℝ) : IsProjConvex (linearProjectionDomain f) := by
  by_cases hf : f = 0
  · subst hf
    have hempty : linearProjectionDomain (0 : V →ₗ[ℝ] ℝ) = ∅ := by
      ext x
      rw [mem_linearProjectionDomain_iff]
      simp
    rw [hempty]
    exact isProjConvex_empty
  · refine ⟨f, hf, fun _ hx => hx, ?_⟩
    have himg : normalizedRep f '' linearProjectionDomain f = {v : V | f v = 1} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact apply_normalizedRep hx
      · intro hy
        simp only [Set.mem_ofPred_eq] at hy
        have hyne : y ≠ 0 := by
          intro h
          rw [h, map_zero] at hy
          exact zero_ne_one hy
        refine ⟨mk ℝ y hyne, ?_, ?_⟩
        · rw [mk_mem_linearProjectionDomain_iff, hy]
          exact one_ne_zero
        · rw [normalizedRep_mk, hy, inv_one, one_smul]
    rw [himg]
    exact convex_eq_one f

/-- If a linear form is positive on the nonzero points of a convex cone `C`, then the
projectivisation of `C` has chart image `C ∩ {f = 1}` in the chart of `f`. -/
private lemma normalizedRep_image_coneProjectivization {C : ConvexCone ℝ V} {f : V →ₗ[ℝ] ℝ}
    (hf : ∀ x ∈ C, x ≠ 0 → 0 < f x) :
    normalizedRep f '' coneProjectivization (C : Set V) = (C : Set V) ∩ {x | f x = 1} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hvC, rfl⟩ := hx
    rw [normalizedRep_mk]
    refine ⟨C.smul_mem (inv_pos.mpr (hf v hvC hv)) hvC, ?_⟩
    change f ((f v)⁻¹ • v) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hf v hvC hv).ne']
  · rintro ⟨hyC, hfy⟩
    simp only [Set.mem_ofPred_eq] at hfy
    have hy : y ≠ 0 := by
      intro h
      rw [h, map_zero] at hfy
      exact zero_ne_one hfy
    refine ⟨mk ℝ y hy, ⟨y, hy, hyC, rfl⟩, ?_⟩
    rw [normalizedRep_mk, hfy, inv_one, one_smul]

/-- The projectivisation of a convex cone whose closure is salient is properly convex. -/
theorem isProperlyConvex_coneProjectivization [FiniteDimensional ℝ V] [Nontrivial V]
    {C : ConvexCone ℝ V} (hC : C.closure.Salient) :
    IsProperlyConvex (coneProjectivization (C : Set V)) := by
  by_cases hΩ : coneProjectivization (C : Set V) = ∅
  · rw [hΩ]
    exact isProperlyConvex_empty
  · obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.1 hΩ
    obtain ⟨v0, hv0ne, hv0C, -⟩ := hx
    have hcl : IsClosed (C.closure : Set V) := by
      rw [ConvexCone.coe_closure]
      exact isClosed_closure
    obtain ⟨f, hfpos⟩ := ConvexCone.Salient.exists_strongDual_forall_pos hC hcl
    let F : V →ₗ[ℝ] ℝ := f.toLinearMap
    have hFpos : ∀ x ∈ C, x ≠ 0 → 0 < F x := by
      intro x hxC hx0
      exact hfpos x (subset_closure hxC) hx0
    have hFpos_cl : ∀ x ∈ C.closure, x ≠ 0 → 0 < F x := fun x hx hx0 => hfpos x hx hx0
    have hFne : F ≠ 0 := by
      intro h
      have hpos := hFpos v0 hv0C hv0ne
      rw [h] at hpos
      simp at hpos
    have hsubC : coneProjectivization (C : Set V) ⊆ linearProjectionDomain F := by
      rintro _ ⟨v, hv, hvC, rfl⟩
      rw [mk_mem_linearProjectionDomain_iff]
      exact (hFpos v hvC hv).ne'
    have hsubCcl : coneProjectivization (C.closure : Set V) ⊆ linearProjectionDomain F := by
      rintro _ ⟨v, hv, hvC, rfl⟩
      rw [mk_mem_linearProjectionDomain_iff]
      exact (hFpos_cl v hvC hv).ne'
    have hclΩ : closure (coneProjectivization (C : Set V)) =
        coneProjectivization (C.closure : Set V) :=
      closure_coneProjectivization C
    refine ⟨?_, ?_⟩
    · rw [isProjConvex_iff_convex_normalizedRep hFne hsubC,
        normalizedRep_image_coneProjectivization hFpos]
      exact C.convex.inter (convex_eq_one F)
    · rw [isProjConvex_iff_convex_normalizedRep hFne (by rw [hclΩ]; exact hsubCcl),
        hclΩ, normalizedRep_image_coneProjectivization hFpos_cl]
      exact C.closure.convex.inter (convex_eq_one F)

/-- **The cone description of properly convex sets.** For a finite-dimensional real normed space
`V` of positive dimension, a subset of `ℙ ℝ V` is properly convex if and only if it is the
projectivisation of a convex cone whose closure is salient. -/
theorem isProperlyConvex_iff_exists_convexCone [FiniteDimensional ℝ V] [Nontrivial V]
    (Ω : Set (ℙ ℝ V)) :
    IsProperlyConvex Ω ↔
      ∃ C : ConvexCone ℝ V, C.closure.Salient ∧ Ω = coneProjectivization (C : Set V) :=
  ⟨fun h => h.exists_convexCone, by
    rintro ⟨C, hC, rfl⟩
    exact isProperlyConvex_coneProjectivization hC⟩

/-! ### Bounded charts and examples -/

/-- The closure of a properly convex set lies in an affine chart, and its image in that chart is
bounded. -/
theorem IsProperlyConvex.exists_isBounded_chart [FiniteDimensional ℝ V] [Nontrivial V]
    {Ω : Set (ℙ ℝ V)} (h : IsProperlyConvex Ω) :
    ∃ f : V →ₗ[ℝ] ℝ, f ≠ 0 ∧ closure Ω ⊆ linearProjectionDomain f ∧
      Bornology.IsBounded (normalizedRep f '' closure Ω) := by
  by_cases hΩempty : Ω = ∅
  · obtain ⟨f, hf⟩ := exists_ne_zero_linearForm (V := V)
    exact ⟨f, hf, by simp [hΩempty], by simp [hΩempty]⟩
  · obtain ⟨C, hCsal, hΩ⟩ := h.exists_convexCone
    have hΩne : (coneProjectivization (C : Set V)).Nonempty := by
      rw [← hΩ]
      exact Set.ne_empty_iff_nonempty.1 hΩempty
    obtain ⟨x, hx⟩ := hΩne
    obtain ⟨v0, hv0ne, hv0C, -⟩ := hx
    have hcl : IsClosed (C.closure : Set V) := by
      rw [ConvexCone.coe_closure]
      exact isClosed_closure
    obtain ⟨f, hfpos⟩ := ConvexCone.Salient.exists_strongDual_forall_pos hCsal hcl
    let F : V →ₗ[ℝ] ℝ := f.toLinearMap
    have hFne : F ≠ 0 := by
      intro h0
      have hpos : 0 < F v0 := hfpos v0 (subset_closure hv0C) hv0ne
      rw [h0] at hpos
      simp at hpos
    have hsub : closure Ω ⊆ linearProjectionDomain F := by
      rw [hΩ, closure_coneProjectivization]
      rintro _ ⟨v, hv, hvC, rfl⟩
      rw [mk_mem_linearProjectionDomain_iff]
      exact (hfpos v hvC hv).ne'
    refine ⟨F, hFne, hsub, ?_⟩
    have hcont : ContinuousOn (normalizedRep F) (linearProjectionDomain F) :=
      continuousOn_normalizedRep F.continuous_of_finiteDimensional
    exact (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono hsub)).isBounded

/-- A point of projective space is projectively convex. -/
theorem isProjConvex_singleton (x : ℙ ℝ V) : IsProjConvex ({x} : Set (ℙ ℝ V)) := by
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) x.rep_ne_zero
  let F : V →ₗ[ℝ] ℝ := f.toLinearMap
  have hFne : F ≠ 0 := by
    intro h0
    have hne : F x.rep ≠ 0 := by simpa [F] using hf
    rw [h0] at hne
    simp at hne
  have hxF : x ∈ linearProjectionDomain F := by
    rw [mem_linearProjectionDomain_iff]
    simpa [F] using hf
  have hsub : ({x} : Set (ℙ ℝ V)) ⊆ linearProjectionDomain F := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rwa [hy]
  rw [isProjConvex_iff_convex_normalizedRep hFne hsub]
  simp [Set.image_singleton]

/-- A point of projective space is properly convex. -/
theorem isProperlyConvex_singleton (x : ℙ ℝ V) :
    IsProperlyConvex ({x} : Set (ℙ ℝ V)) := by
  have hx := isProjConvex_singleton x
  refine ⟨hx, ?_⟩
  rw [isClosed_singleton.closure_eq]
  exact hx

end Projectivization
