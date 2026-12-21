/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.Principalization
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
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo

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

/-- A comparison of point blowups over a modification is an isomorphism on stalks
above a point of coheight one on the target blowup. -/
private theorem isIso_stalkMap_of_comp_blowupToBase
    {W' Y : Scheme.{u}} [IsIntegral W'] [IsIntegral Y] [IsRegular W'] [IsRegular Y]
    (h : W' ⟶ Y) [IsModification h] {p : W'} {y : Y}
    (hp : IsClosed ({p} : Set W')) (hdimp : ringKrullDim (W'.presheaf.stalk p) = 2)
    (hycl : IsClosed ({y} : Set Y)) (hdimy : ringKrullDim (Y.presheaf.stalk y) = 2)
    {ηp : (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowup}
    {ηy : (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowup} (hηy_co : coheight ηy = 1)
    (g : (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowup ⟶
      (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowup)
    (hcomm : g ≫ (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowupToBase =
      (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase ≫ h)
    (hgη : g ηp = ηy) : IsIso (g.stalkMap ηp) := by
  let Pp := vanishingIdeal ⟨closure {p}, isClosed_closure⟩
  let Py := vanishingIdeal ⟨closure {y}, isClosed_closure⟩
  have hproper := support_vanishingIdeal_closure_singleton_ne_top (p := y)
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
  exact g.isIso_stalkMap_of_mem_isoLocus (hgη ▸ g.mem_isoLocus_of_coheight_eq_one hηy_co)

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
  have : IsIso (g.stalkMap ηp) :=
    isIso_stalkMap_of_comp_blowupToBase h hp hdimp hycl hdimy hηy_co g hcomm hgη
  obtain ⟨a, g_el, t, -, -, hspan_a, hrel, htrans⟩ :=
    exists_regular_pair_transcendental_residue_ratio_stalk_exceptional hycl hdimy hηy_p hηy_co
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
      algebraMap_stalkAlgebraOfApplyEq_comp_congr Pp.blowupToBase h g Py.blowupToBase
        hcomm.symm hηp_p hgη rfl hηy_p
  have hηy_notField : ¬ IsField (Py.blowup.presheaf.stalk ηy) := fun hf ↦ by
    simpa [ringKrullDim_stalk_eq_coheight, hηy_co] using ringKrullDim_eq_zero_of_isField hf
  have hfin := h.finite_residueFieldMap_of_isClosed hp
  let ψ' := eg.symm.toRingHom.comp ψ
  let : IsLocalHom eg.symm.toRingHom := isLocalHom_toRingHom eg.symm
  have hcomp : ψ'.comp (h.stalkMap p).hom = b₀ := by
    rw [show ψ' = eg.symm.toRingHom.comp ψ from rfl, RingHom.comp_assoc, hψφ]
    ext x
    simp
  have hmax :=
    TauCeti.IsLocalRing.map_maximalIdeal_eq_of_ringKrullDim_eq_two_of_transcendental_ratio
      hdimp hηy_notField (h.stalkMap p).hom ψ' hfin (a := a) (g := g_el) (t := t)
      (by rw [← RingHom.comp_apply, hcomp]; exact hspan_a)
      (by rw [← RingHom.comp_apply, ← RingHom.comp_apply, hcomp]; exact hrel)
      (by
        rwa [show ResidueField.map (ψ'.comp (h.stalkMap p).hom) = ResidueField.map b₀ by
          simp only [hcomp]])
  have hqf := h.quasiFiniteAt_of_map_maximalIdeal_eq hmax hfin
  exact (h.mem_isoLocus_iff_notMem_centre.mp (h.mem_isoLocus_of_quasiFiniteAt hqf)) hy

/-- A non-closed point of the blowup at `y` whose image is closed lies over `y`. -/
private theorem blowupToBase_eq_of_not_isClosed {Y : Scheme.{u}} {y : Y}
    (hy : IsClosed ({y} : Set Y)) {q : (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowup}
    (hq : IsClosed ({(vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowupToBase q} : Set Y))
    (hqncl : ¬ IsClosed ({q} : Set _)) :
    (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowupToBase q = y := by
  by_contra hne
  have hsub :=
    subsingleton_preimage_blowupToBase_vanishingIdeal_closure_singleton_of_ne hy hne
  exact hqncl (hsub.eq_singleton_of_mem rfl ▸ hq.preimage (Scheme.Hom.continuous _))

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
        Scheme.IdealSheafData.exists_blowupToBase_comp_eq_and_comp_eq_of_isClosed_apply
          hp hdimp hηp_cl g hcl P.blowupToBase (T'.toBase ≫ f) hg
      exact (Nat.find_min hne (hm ▸ Nat.lt_succ_self n) ⟨W', T', g', hT', hg'⟩).elim
    · have hg_ηp : P.blowupToBase (g ηp) = (T'.toBase ≫ f) p := by
        have := congrArg (fun k ↦ k ηp) hg
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hηp_p] at this; exact this
      have hcl_hp : IsClosed ({(T'.toBase ≫ f) p} : Set Y) := by
        simpa only [Set.image_singleton] using (T'.toBase ≫ f).isClosedMap _ hp
      have hpy : P.blowupToBase (g ηp) = y :=
        blowupToBase_eq_of_not_isClosed hycl (hg_ηp.symm ▸ hcl_hp) hcl
      have hy' : y ∈ (T'.toBase ≫ f).centre :=
        centre_comp T'.toBase f ▸ Or.inl hy
      exact (notMem_centre_of_coheight_eq_one_of_apply_eq hY (T'.toBase ≫ f)
        hp hdimp hηp_p hηy_co hηy_p g hg (hηy_uniq _ hpy hcl) hy').elim

end AlgebraicGeometry.Scheme.Hom
