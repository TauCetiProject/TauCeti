/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.Principalization
public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Blowup.Point.Factorization
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.RingTheory.Ideal.Cotangent.LocalRing
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.Topology.KrullDimension.Basic

/-!
# Factoring surface modifications through a centre point blowup

Let `f : X ⟶ Y` be a modification (proper birational morphism) between regular Noetherian integral
schemes of dimension at most two. For every point `y` in the centre `f.centre`, `f` factors through
the blowup of `Y` at `y` (`AlgebraicGeometry.Scheme.Hom.exists_comp_blowupToBase_eq_of_mem_centre`).

The proof follows Hartshorne V.5.3 and the inductive step of Stacks Lemma 54.17.1 (Tag 0C5R).
Principalization yields a minimal-length regular
point tower over `X` mapping to the blowup of `Y` at `y`. If the tower is nonempty, its last
exceptional curve maps either to a closed point (allowing descent through the last blowup,
contradicting minimality) or onto the generic point of the exceptional curve over `y` (yielding a
transcendental ratio in the stalk there, which by Nakayama makes the composite morphism quasi-finite
at the blown-up point, contradicting that `y` lies in the centre).

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_comp_blowupToBase_eq_of_mem_centre`

## References

* The inductive step of [The Stacks Project, Lemma 54.17.1 (Tag 0C5R)](https://stacks.math.columbia.edu/tag/0C5R).
* R. Hartshorne, *Algebraic Geometry*, Chapter V, Proposition 5.3.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme.IdealSheafData

attribute [local instance] specializationOrder

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Transport the exceptional chart data through the stalk isomorphism before applying the
cotangent criterion to the composite local map. -/
private theorem map_maximalIdeal_eq_of_chart_ratio
    {R B V₀ V : Type*} [CommRing R] [CommRing B] [CommRing V₀] [CommRing V]
    [IsLocalRing R] [IsRegularLocalRing B] [IsLocalRing V₀] [IsLocalRing V]
    (hdimB : ringKrullDim B = 2) (hdimV₀ : ringKrullDim V₀ = 1)
    (φ : R →+* B) [IsLocalHom φ] (ψ : B →+* V) [IsLocalHom ψ]
    (b₀ : R →+* V₀) [IsLocalHom b₀] (eg : V₀ ≃+* V)
    (hψφ : ψ.comp φ = eg.toRingHom.comp b₀) (hfin : (ResidueField.map φ).Finite)
    {a g : R} {t : V₀} (hgen : Ideal.span {a, g} = maximalIdeal R)
    (hspan_a : Ideal.span {b₀ a} = maximalIdeal V₀) (hrel : b₀ g = t * b₀ a)
    (htrans : letI := (ResidueField.map b₀).toAlgebra
      Transcendental (ResidueField R) (IsLocalRing.residue V₀ t)) :
    (maximalIdeal R).map φ = maximalIdeal B := by
  have hV : ¬ IsField V := by
    intro hf
    have hz := ringKrullDim_eq_zero_of_isField hf
    rw [← ringKrullDim_eq_of_ringEquiv eg, hdimV₀] at hz
    norm_num at hz
  have hcomp (x) : ψ (φ x) = eg (b₀ x) := congrFun (congrArg DFunLike.coe hψφ) x
  have hspan : Ideal.span {ψ (φ a)} = maximalIdeal V := by
    rw [hcomp, ← Set.image_singleton, ← RingEquiv.coe_toRingHom, ← Ideal.map_span, hspan_a]
    exact IsLocalRing.map_ringEquiv_maximalIdeal eg
  have hrel' : ψ (φ g) = eg t * ψ (φ a) := by
    rw [hcomp, hcomp, hrel, map_mul]
  let : IsLocalHom eg.toRingHom := isLocalHom_toRingHom eg
  have hres : ResidueField.map (ψ.comp φ) =
      (ResidueField.map eg.toRingHom).comp (ResidueField.map b₀) := by
    rw [← ResidueField.map_comp]
    simp only [hψφ]
  have htrans' : letI := (ResidueField.map (ψ.comp φ)).toAlgebra
      Transcendental (ResidueField R) (IsLocalRing.residue V (eg t)) := by
    let := (ResidueField.map b₀).toAlgebra
    let := (ResidueField.map (ψ.comp φ)).toAlgebra
    have hsquare : (algebraMap (ResidueField R) (ResidueField V)).comp (RingHom.id _) =
        (ResidueField.mapEquiv eg).toRingHom.comp
          (algebraMap (ResidueField R) (ResidueField V₀)) := by
      rw [RingHom.comp_id, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, hres]
      exact RingHom.ext fun x ↦ (ResidueField.mapEquiv_apply eg (ResidueField.map b₀ x)).symm
    have htr := htrans.ringHom_of_comp_eq (RingHom.id _) (ResidueField.mapEquiv eg).toRingHom
      Function.surjective_id (ResidueField.mapEquiv eg).injective hsquare
    simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ResidueField.mapEquiv_apply,
      ResidueField.map_residue] using htr
  have halg : letI := (ResidueField.map φ).toAlgebra
      Algebra.IsAlgebraic (ResidueField R) (ResidueField B) :=
    letI := (ResidueField.map φ).toAlgebra
    have : Module.Finite _ _ := hfin
    Algebra.IsAlgebraic.of_finite _ _
  have ha : a ∈ maximalIdeal R := hgen ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hg : g ∈ maximalIdeal R := hgen ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hB : Module.finrank (ResidueField B) (CotangentSpace B) = 2 := by
    rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_eq_two hdimB
  exact TauCeti.IsLocalRing.map_maximalIdeal_eq_of_transcendental_ratio
    hB hV φ ψ halg ha hg hspan hrel' htrans'

open Scheme.IdealSheafData in
/-- If the generic point of the exceptional curve of a point blowup of `W'` maps onto
the generic point of the exceptional curve over `y ∈ h.centre`, Nakayama's lemma makes `h`
quasi-finite at `p`, contradicting `y ∈ h.centre`. -/
private theorem notMem_centre_of_coheight_eq_one_of_apply_eq
    {W' Y : Scheme.{u}} [IsIntegral W'] [IsIntegral Y]
    [IsRegular W'] [IsRegular Y] (hY : topologicalKrullDim Y ≤ 2)
    (h : W' ⟶ Y) [IsModification h] {y : Y}
    {p : W'} (hp : IsClosed ({p} : Set W')) (hdimp : ringKrullDim (W'.presheaf.stalk p) = 2)
    {ηp : (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowup}
    (hηp_p : (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase ηp = p)
    {ηy : (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowup} (hηy_co : coheight ηy = 1)
    (hηy_p : (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowupToBase ηy = y)
    (g : (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowup ⟶
      (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowup)
    (hcomm : g ≫ (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowupToBase =
      (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase ≫ h)
    (hgη : g ηp = ηy) : y ∉ h.centre := by
  intro hy
  let Pp := vanishingIdeal ⟨closure {p}, isClosed_closure⟩
  have hhp := (congrArg (fun k : Pp.blowup ⟶ Y ↦ k ηp) hcomm).symm
  simp only [Scheme.Hom.comp_apply, hgη, hηy_p, hηp_p] at hhp
  subst hhp
  let Py := vanishingIdeal ⟨closure {h p}, isClosed_closure⟩
  have hycl : IsClosed ({h p} : Set Y) := h.centre_subset_closedPoints hY hy
  have hdimy := ringKrullDim_stalk_eq_two_of_mem_centre hY h hy
  have hproper := support_vanishingIdeal_closure_singleton_ne_top (p := h p)
    (by rw [hdimy]; norm_num)
  have : IsIntegral Py.blowup := isIntegral_blowup hproper
  have : IsModification Pp.blowupToBase :=
    isModification_blowupToBase_of_irreducibleSpace
      (support_vanishingIdeal_closure_singleton_ne_top (by rw [hdimp]; norm_num))
  have : IsModification Py.blowupToBase := isModification_blowupToBase_of_irreducibleSpace hproper
  have : IsModification (g ≫ Py.blowupToBase) := hcomm.symm ▸ inferInstance
  have : IsModification g := IsModification.of_comp g Py.blowupToBase
  have : IsRegular Py.blowup := isRegular_blowup_vanishingIdeal_closure_singleton hycl hdimy
  have : IsRegular Pp.blowup := isRegular_blowup_vanishingIdeal_closure_singleton hp hdimp
  have : IsIso (g.stalkMap ηp) :=
    g.isIso_stalkMap_of_mem_isoLocus (hgη ▸ g.mem_isoLocus_of_coheight_eq_one hηy_co)
  obtain ⟨a, g_el, t, hgen, hspan_a, hrel, htrans⟩ :=
    exists_regular_pair_transcendental_residue_ratio_stalk_exceptional hycl hdimy hηy_p
      hηy_co
  let eg := (asIso ((Py.blowup.presheaf.stalkCongr (.of_eq hgη.symm)).hom ≫
    g.stalkMap ηp)).commRingCatIsoToRingEquiv
  let := Pp.blowupToBase.stalkAlgebraOfApplyEq hηp_p
  let ψ := algebraMap (W'.presheaf.stalk p) (Pp.blowup.presheaf.stalk ηp)
  have : IsLocalHom ψ := Pp.blowupToBase.isLocalHom_algebraMap_stalkAlgebraOfApplyEq hηp_p
  let := Py.blowupToBase.stalkAlgebraOfApplyEq hηy_p
  let b₀ := algebraMap (Y.presheaf.stalk (h p)) (Py.blowup.presheaf.stalk ηy)
  have : IsLocalHom b₀ := Py.blowupToBase.isLocalHom_algebraMap_stalkAlgebraOfApplyEq hηy_p
  let := g.stalkAlgebraOfApplyEq hgη
  have heg : eg.toRingHom =
      algebraMap (Py.blowup.presheaf.stalk ηy) (Pp.blowup.presheaf.stalk ηp) := by
    rw [RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom, asIso_hom,
      g.algebraMap_stalkAlgebraOfApplyEq hgη, TopCat.Presheaf.stalkCongr_hom]
  have hψφ : ψ.comp (h.stalkMap p).hom = eg.toRingHom.comp b₀ := by
    simpa only [heg, h.algebraMap_stalkAlgebraOfApplyEq_rfl p] using
      algebraMap_stalkAlgebraOfApplyEq_comp Pp.blowupToBase h g Py.blowupToBase
        hcomm.symm hηp_p hgη rfl hηy_p
  have hdimηy : ringKrullDim (Py.blowup.presheaf.stalk ηy) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hηy_co, WithBot.coe_one]
  have hfin := h.finite_residueFieldMap_of_isClosed hp
  have hmax := map_maximalIdeal_eq_of_chart_ratio
    hdimp hdimηy (h.stalkMap p).hom ψ b₀ eg hψφ hfin hgen hspan_a hrel htrans
  have hqf := h.quasiFiniteAt_of_map_maximalIdeal_eq hmax hfin
  exact (h.mem_isoLocus_iff_notMem_centre.mp (h.mem_isoLocus_of_quasiFiniteAt hqf)) hy

open Scheme.IdealSheafData in
/-- Principalization yields a regular point tower over `X` mapping to `Bl_y Y`. -/
private theorem exists_blowupTower_lift_of_mem_centre
    {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y]
    [IsRegular X] [IsRegular Y] (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (f : X ⟶ Y) [IsModification f] {y : Y} (hy : y ∈ f.centre) :
    ∃ (m : ℕ) (W : Scheme.{u}) (T : BlowupTower X m W)
      (g : W ⟶ (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowup),
      BlowupTower.IsRegularPointTower X T ∧
      g ≫ (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowupToBase = T.toBase ≫ f := by
  let P := vanishingIdeal ⟨closure {y}, isClosed_closure⟩
  have hycl : IsClosed ({y} : Set Y) := f.centre_subset_closedPoints hY hy
  have hPf_ne : P.comap f ≠ ⊥ := fun hbot ↦ by
    have hmem : genericPoint X ∈ (P.comap f).support := by rw [hbot, support_bot]; trivial
    have hcl_mem : f (genericPoint X) ∈ closure ({y} : Set Y) := by
      rw [← SetLike.mem_coe, support_comap] at hmem; exact hmem
    have hfy : f (genericPoint X) = y := by rwa [hycl.closure_eq, Set.mem_singleton_iff] at hcl_mem
    have : Nonempty f.isoLocus := (IsModification.dense_isoLocus f).nonempty.to_subtype
    exact (f.mem_isoLocus_iff_notMem_centre.mp
      ((f.genericPoint_eq_of_isDominant.symm.trans hfy) ▸
        TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem f.isoLocus)) hy
  obtain ⟨m, W, T, hT, hcart⟩ :=
    exists_isRegularPointTower_isEffectiveCartier_comap_of_topologicalKrullDim_le_two hX hPf_ne
  rw [← comap_comp] at hcart
  exact ⟨m, W, T, P.blowupLift (T.toBase ≫ f) hcart, hT, P.blowupLift_blowupToBase _ hcart⟩

/-- **Single-step factorization.** This is Hartshorne V.5.3, the inductive step of
Stacks Lemma 54.17.1 (Tag 0C5R). Let `f : X ⟶ Y` be a modification between regular
Noetherian integral schemes of dimension at most two. For every point
`y` in the centre of `f`, the morphism `f` factors through the blowup of `Y` at `y`. -/
theorem exists_comp_blowupToBase_eq_of_mem_centre
    {X Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsRegular X] [IsRegular Y]
    (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (f : X ⟶ Y) [IsModification f] {y : Y} (hy : y ∈ f.centre) :
    ∃ g : X ⟶
        (Scheme.IdealSheafData.vanishingIdeal (X := Y) ⟨closure {y}, isClosed_closure⟩).blowup,
      g ≫ (Scheme.IdealSheafData.vanishingIdeal
        (X := Y) ⟨closure {y}, isClosed_closure⟩).blowupToBase = f := by
  let P := vanishingIdeal ⟨closure {y}, isClosed_closure⟩
  have := (IsModification.birational f).irreducibleSpace
  have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have hycl : IsClosed ({y} : Set Y) := f.centre_subset_closedPoints hY hy
  have hdimy : ringKrullDim (Y.presheaf.stalk y) = 2 :=
    ringKrullDim_stalk_eq_two_of_mem_centre hY f hy
  obtain ⟨ηy, hηy_p, hηy_co, -, hηy_uniq⟩ :=
    Scheme.IdealSheafData.exists_coheight_one_closure_eq_preimage_blowupToBase hycl hdimy
  have hne := exists_blowupTower_lift_of_mem_centre hX hY f hy
  classical
  obtain ⟨W, T, g, hT, hg⟩ := Nat.find_spec hne
  generalize hm : Nat.find hne = m at T
  cases T with
  | nil => exact ⟨g, by simpa only [BlowupTower.toBase_nil, Category.id_comp] using hg⟩
  | @snoc n W' T' I =>
    obtain ⟨hT', p, hp, _, hdimp, rfl⟩ := BlowupTower.IsRegularPointTower.snoc_iff.mp hT
    rw [BlowupTower.toBase_snoc, Category.assoc] at hg
    have := hT'.isIntegral; have := hT'.isRegular; have := hT'.isModification_toBase
    have := isNoetherian_of_finiteType T'.toBase
    obtain ⟨ηp, hηp_p, -, hηp_cl, -⟩ :=
      Scheme.IdealSheafData.exists_coheight_one_closure_eq_preimage_blowupToBase hp hdimp
    by_cases hcl : IsClosed ({g ηp} : Set P.blowup)
    · obtain ⟨g', -, hg'⟩ :=
        Scheme.IdealSheafData.exists_factor_blowup_of_closure_eq_preimage_of_isClosed_apply
          hp hdimp hηp_cl g hcl P.blowupToBase (T'.toBase ≫ f) hg
      exact (Nat.find_min hne (hm ▸ Nat.lt_succ_self n) ⟨W', T', g', hT', hg'⟩).elim
    · have hg_ηp : P.blowupToBase (g ηp) = (T'.toBase ≫ f) p := by
        have := congrArg (fun k ↦ k ηp) hg
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hηp_p] at this; exact this
      have hpy : (T'.toBase ≫ f) p = y := by
        by_contra hne_y
        have hcl_hp : IsClosed ({(T'.toBase ≫ f) p} : Set Y) := by
          simpa only [Set.image_singleton] using (T'.toBase ≫ f).isClosedMap _ hp
        have hsub :=
          subsingleton_preimage_blowupToBase_vanishingIdeal_closure_singleton hycl hne_y
        have hEq : ({g ηp} : Set P.blowup) = P.blowupToBase ⁻¹' {(T'.toBase ≫ f) p} := by
          ext z; exact ⟨fun hz ↦ by rw [hz, Set.mem_preimage, Set.mem_singleton_iff, hg_ηp],
            fun hz ↦ hsub hz hg_ηp⟩
        exact hcl (hEq ▸ hcl_hp.preimage P.blowupToBase.continuous)
      have hy' : y ∈ (T'.toBase ≫ f).centre :=
        centre_comp T'.toBase f ▸ Or.inl hy
      exact (notMem_centre_of_coheight_eq_one_of_apply_eq hY (T'.toBase ≫ f)
        hp hdimp hηp_p hηy_co hηy_p g hg (hηy_uniq _ (hg_ηp.trans hpy) hcl) hy').elim

end AlgebraicGeometry.Scheme.Hom
