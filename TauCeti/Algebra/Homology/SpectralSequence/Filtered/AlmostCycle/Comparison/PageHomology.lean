/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Page.Homology

/-!
# The next page of the spectral sequence of a filtration by submodules, on almost cycles

Let `𝓕` be a filtration by submodules of a cochain complex of modules `K`. The objects of the
spectral sequence `CochainComplex.SubmoduleFiltration.spectralSequence` of `𝓕` are identified with
the pages of almost cycles `E_r^{s,n} = Z_r^{s,n} / (Z_{r-1}^{s+1,n} + B_{r-1}^{s,n})`
(`CochainComplex.SubmoduleFiltration.spectralSequencePageXIso`). The spectral sequence also
identifies the cohomology of page `r` with page `r + 1`. This file describes this identification on
almost cycles: an almost cycle `x ∈ Z_{r+1}^{s,n}` of depth `r + 1` has a class on page `r` which
is a cycle of the differential `d_r`, and the identification sends the cohomology class of this
cycle to the class of `x` on page `r + 1`.

## Main results

* `CochainComplex.SubmoduleFiltration.ofHom_mkQ_comp_inclusion_spectralSequencePageXIso_inv_d`: the
  class on page `r` of an almost cycle of depth `r + 1` is a `d_r`-cycle.
* `CochainComplex.SubmoduleFiltration.liftCycles_homologyπ_spectralSequence_iso_hom`: the
  identification of the cohomology of page `r` with page `r + 1` sends the cohomology class of this
  cycle to the class of the almost cycle on page `r + 1`.
* `CochainComplex.SubmoduleFiltration.liftCycles_homologyπ_spectralSequence_iso_hom_apply`: the
  same statement, elementwise.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2, proof of Theorem 2.6.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K)
  {r : ℤ} (hr : 1 ≤ r) (s : ℤ) (n : ℕ)

/-- **The class on page `r` of an almost cycle of depth `r + 1` is a `d_r`-cycle.** Through the
identification `CochainComplex.SubmoduleFiltration.spectralSequencePageXIso` of page `r` with the
almost-cycle page, the map sending an almost cycle `x ∈ Z_{r+1}^{s,n}` to its class on page `r` is
killed by the differential `d_r` of `CochainComplex.SubmoduleFiltration.spectralSequence`. -/
@[reassoc]
theorem ofHom_mkQ_comp_inclusion_spectralSequencePageXIso_inv_d (t : ℤ) (hn : s + t = n)
    (st'' : ℤ × ℤ) :
    (ModuleCat.ofHom (Submodule.mkQ _ ∘ₗ Submodule.inclusion (𝓕.almostCycles_succ_le r s n)) ≫
        (𝓕.spectralSequencePageXIso hr s n t hn).inv) ≫
      (𝓕.spectralSequence.page r).d (s, t) st'' = 0 := by
  by_cases h : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel (s, t) st''
  · obtain rfl : st'' = (s + r, t + 1 - r) := by
      rw [← (h : (s, t) + (r, 1 - r) = st'')]
      ext <;> dsimp
      omega
    rw [← cancel_mono (𝓕.spectralSequencePageXIso hr (s + r) (n + 1) (t + 1 - r)
        (by push_cast; omega)).hom]
    simp only [Category.assoc]
    rw [← 𝓕.spectralSequencePageXIso_hom_pageD hr s n rfl t _ hn, Iso.inv_hom_id_assoc,
      zero_comp]
    ext x
    have hx := (TauCeti.BigradedDifferential.mem_cycles_iff _ _).1
      (𝓕.toPageCycles r s n x).property
    rw [coe_toPageCycles_apply] at hx
    simpa using hx
  · rw [(𝓕.spectralSequence.page r).shape _ _ h, comp_zero]

/-- The class in `Hⁿ(F^s/F^{s+r+1})` of an almost cycle of depth `r + 1`, read as the cohomology of
a quotient of the increasing filtration `t ↦ F^{-t}`. -/
private noncomputable def toCokernelHomology :
    ModuleCat.of R (𝓕.almostCycles (r + 1) s n) ⟶
      (cokernel (𝓕.extendFiltrationFunctor.map
        (TauCeti.eIntHomOfLE (show -(s + (r + 1)) ≤ -s by omega)))).homology (n : ℤ) :=
  ModuleCat.ofHom (𝓕.toQuotientHomology (-(-s)) (-(-(s + (r + 1)))) (neg_neg s).le
      (neg_neg _).le n) ≫
    ((𝓕.quotient (-(-s)) (-(-(s + (r + 1))))).extendHomologyIso ComplexShape.embeddingUpNat
      (rfl : ComplexShape.embeddingUpNat.f n = n)).inv ≫
    homologyMap (𝓕.cokernelExtendIso (show -(s + (r + 1)) ≤ -s by omega)).inv (n : ℤ)

/-- On page `r + 1`, `toCokernelHomology` represents the class of the almost cycle. -/
private lemma toCokernelHomology_comp_cokernelHomologyToPage :
    𝓕.toCokernelHomology hr s n ≫
        𝓕.cokernelHomologyToPage (r := r + 1) (hr.trans (Int.le_add_one le_rfl)) s n =
      ModuleCat.ofHom (Submodule.mkQ _ : 𝓕.almostCycles (r + 1) s n →ₗ[R] 𝓕.page (r + 1) s n) := by
  have h : 𝓕.toCokernelHomology hr s n ≫
      homologyMap (𝓕.cokernelExtendIso (show -(s + (r + 1)) ≤ -s by omega)).hom (n : ℤ) ≫
      ((𝓕.quotient (-(-s)) (-(-(s + (r + 1))))).extendHomologyIso ComplexShape.embeddingUpNat
        (rfl : ComplexShape.embeddingUpNat.f n = n)).hom =
      ModuleCat.ofHom (𝓕.toQuotientHomology (-(-s)) (-(-(s + (r + 1)))) (neg_neg s).le
        (neg_neg _).le n) := by
    simp only [toCokernelHomology, Category.assoc, ← homologyMap_comp_assoc, Iso.inv_hom_id,
      homologyMap_id, Category.id_comp, Category.comp_id]
  ext x
  have hx := congr(($h).hom x)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply] at hx
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hom_cokernelHomologyToPage, LinearMap.comp_apply,
    LinearMap.comp_apply, hx]
  exact 𝓕.quotientHomologyToPage_toQuotientHomology _ _ _ _ _ _ x

private lemma cokernelMapOfLE_comp_cokernelExtendIso_hom :
    cokernelMapOfLE 𝓕.extendFiltrationFunctor (show -(s + (r + 1)) ≤ -(s + r) by omega)
      (show -(s + r) ≤ -s by omega) ≫ (𝓕.cokernelExtendIso (show -(s + r) ≤ -s by omega)).hom =
      (𝓕.cokernelExtendIso (show -(s + (r + 1)) ≤ -s by omega)).hom ≫
        extendMap (𝓕.quotientMap le_rfl (show -(-(s + r)) ≤ -(-(s + (r + 1))) by omega))
          ComplexShape.embeddingUpNat := by
  convert 𝓕.cokernel_map_comp_cokernelExtendIso_hom (show -(s + (r + 1)) ≤ -(s + r) by omega)
    (show -(s + (r + 1)) ≤ -s by omega) (show -(s + r) ≤ -s by omega) le_rfl
    (by rw [Functor.map_eIntHomOfLE_comp, Functor.map_eIntHomOfLE_comp]) using 3
  rw [show TauCeti.eIntHomOfLE (le_refl (-s)) = 𝟙 _ from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id]

/-- On page `r`, the image of `toCokernelHomology` in `Hⁿ(F^s/F^{s+r})` represents the class of the
almost cycle. -/
private lemma toCokernelHomology_comp_homologyMap_cokernelMapOfLE_comp_cokernelHomologyToPage :
    𝓕.toCokernelHomology hr s n ≫ homologyMap (cokernelMapOfLE 𝓕.extendFiltrationFunctor
      (show -(s + (r + 1)) ≤ -(s + r) by omega) (show -(s + r) ≤ -s by omega)) (n : ℤ) ≫
      𝓕.cokernelHomologyToPage hr s n =
      ModuleCat.ofHom (Submodule.mkQ _ ∘ₗ Submodule.inclusion (𝓕.almostCycles_succ_le r s n)) := by
  have h : 𝓕.toCokernelHomology hr s n ≫ homologyMap (cokernelMapOfLE 𝓕.extendFiltrationFunctor
      (show -(s + (r + 1)) ≤ -(s + r) by omega) (show -(s + r) ≤ -s by omega)) (n : ℤ) ≫
      homologyMap (𝓕.cokernelExtendIso (show -(s + r) ≤ -s by omega)).hom (n : ℤ) ≫
      ((𝓕.quotient (-(-s)) (-(-(s + r)))).extendHomologyIso ComplexShape.embeddingUpNat
        (rfl : ComplexShape.embeddingUpNat.f n = n)).hom =
      ModuleCat.ofHom (𝓕.toQuotientHomology (-(-s)) (-(-(s + (r + 1)))) (neg_neg s).le
        (neg_neg _).le n) ≫
        homologyMap (𝓕.quotientMap le_rfl (show -(-(s + r)) ≤ -(-(s + (r + 1))) by omega)) n := by
    simp only [toCokernelHomology, Category.assoc, ← homologyMap_comp_assoc,
      𝓕.cokernelMapOfLE_comp_cokernelExtendIso_hom hr s, Iso.inv_hom_id_assoc]
    congr 1
    rw [extendHomologyIso_hom_naturality, Iso.inv_hom_id_assoc]
  ext x
  have hx := congr(($h).hom x)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    homologyMap_quotientMap_toQuotientHomology] at hx
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    hom_cokernelHomologyToPage, LinearMap.comp_apply, LinearMap.comp_apply, hx,
    ← 𝓕.toQuotientHomology_inclusion (𝓕.almostCycles_succ_le r s n) _ _ _ (neg_neg _).le]
  exact 𝓕.quotientHomologyToPage_toQuotientHomology _ _ _ _ _ _ _

/-- **The identification of the cohomology of page `r` with page `r + 1`, on almost cycles.** The
identification `(CochainComplex.SubmoduleFiltration.spectralSequence 𝓕).iso r (r + 1)` sends the
cohomology class of the class on page `r` of an almost cycle `x ∈ Z_{r+1}^{s,n}` of depth `r + 1`, a
`d_r`-cycle by
`CochainComplex.SubmoduleFiltration.ofHom_mkQ_comp_inclusion_spectralSequencePageXIso_inv_d`, to the
class of `x` on page `r + 1`. -/
@[reassoc]
theorem liftCycles_homologyπ_spectralSequence_iso_hom (t : ℤ) (hn : s + t = n) (st'' : ℤ × ℤ)
    (hst : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next (s, t) = st'') :
    (𝓕.spectralSequence.page r).liftCycles
        (ModuleCat.ofHom (Submodule.mkQ _ ∘ₗ Submodule.inclusion (𝓕.almostCycles_succ_le r s n)) ≫
          (𝓕.spectralSequencePageXIso hr s n t hn).inv) st'' hst
        (𝓕.ofHom_mkQ_comp_inclusion_spectralSequencePageXIso_inv_d hr s n t hn st'') ≫
      (𝓕.spectralSequence.page r).homologyπ (s, t) ≫
      (𝓕.spectralSequence.iso r (r + 1) (s, t) rfl hr).hom ≫
      (𝓕.spectralSequencePageXIso (r := r + 1) (by omega) s n t hn).hom =
    ModuleCat.ofHom (Submodule.mkQ _ : 𝓕.almostCycles (r + 1) s n →ₗ[R] 𝓕.page (r + 1) s n) := by
  obtain rfl : st'' = (s + r, t + 1 - r) := by
    rw [← hst]
    exact (ComplexShape.up' _).next_eq'
      (show (s, t) + (r, 1 - r) = (s + r, t + 1 - r) from Prod.ext rfl (by dsimp; omega))
  -- The image of `toCokernelHomology` in `Hⁿ(F^s/F^{s+r})` represents the class on page `r` of the
  -- almost cycle; on page `r`, it is a cycle of the differential.
  let y := homologyMap (cokernelMapOfLE 𝓕.extendFiltrationFunctor
      (show -(s + (r + 1)) ≤ -(s + r) by omega) (show -(s + r) ≤ -s by omega)) (n : ℤ) ≫
    toSpectralSequencePageX 𝓕.extendFiltrationFunctor (r + 1) (by omega) (2 * s + t + 1, -s - 1)
      (-(s + r)) (-s) (by dsimp; omega) (by dsimp; omega) (n : ℤ) (by dsimp; omega) ≫
    (decreasingFiltrationSpectralSequencePageXIso _ 𝓕.antitone_extendSubobject r (r + 1) hr rfl s t
      _ _ rfl rfl).inv
  have hy : y ≫ (𝓕.spectralSequence.page r).d (s, t) (s + r, t + 1 - r) = 0 := by
    rw [← cancel_mono (decreasingFiltrationSpectralSequencePageXIso _ 𝓕.antitone_extendSubobject r
      (r + 1) hr rfl (s + r) (t + 1 - r) _ _ rfl rfl).hom]
    simp only [y, Category.assoc]
    rw [← decreasingFiltrationSpectralSequencePageXIso_hom_d, Iso.inv_hom_id_assoc, zero_comp,
      ← Category.assoc]
    exact homologyMap_cokernelMapOfLE_toSpectralSequencePageX_d _ (r + 1) (by omega) _ _
      (-(s + (r + 1))) (-(s + r)) (-s) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) _
      (by dsimp; omega)
  have hx : ModuleCat.ofHom
      (Submodule.mkQ _ ∘ₗ Submodule.inclusion (𝓕.almostCycles_succ_le r s n)) ≫
      (𝓕.spectralSequencePageXIso hr s n t hn).inv = 𝓕.toCokernelHomology hr s n ≫ y := by
    rw [Iso.comp_inv_eq]
    simp only [y, Category.assoc]
    rw [toSpectralSequencePageX_comp_spectralSequencePageXIso_hom,
      toCokernelHomology_comp_homologyMap_cokernelMapOfLE_comp_cokernelHomologyToPage]
  -- On cycles of this form, the identification of the cohomology of page `r` with page `r + 1` is
  -- that of the spectral sequence of `t ↦ F^{-t}` on pages `r + 1` and `r + 2`.
  have key : (𝓕.spectralSequence.page r).liftCycles y (s + r, t + 1 - r) hst hy ≫
      (𝓕.spectralSequence.page r).homologyπ (s, t) ≫
      (𝓕.spectralSequence.iso r (r + 1) (s, t) rfl hr).hom ≫
      (decreasingFiltrationSpectralSequencePageXIso _ 𝓕.antitone_extendSubobject (r + 1) (r + 1 + 1)
        (by omega) rfl s t _ _ rfl rfl).hom =
      toSpectralSequencePageX 𝓕.extendFiltrationFunctor (r + 1 + 1) (by omega)
        (2 * s + t + 1, -s - 1) (-(s + (r + 1))) (-s) (by dsimp; omega) (by dsimp; omega) (n : ℤ)
        (by dsimp; omega) := by
    rw [decreasingFiltrationSpectralSequence_liftCycles_homologyπ_iso_hom _ _ r (r + 1) (r + 1)
      (r + 1 + 1) hr rfl rfl (by omega) s t y hy]
    simp only [y, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact CochainComplex.liftCycles_homologyπ_spectralSequence_iso_hom _ (r + 1) (r + 1 + 1) rfl
      (by omega) _ _ rfl (-(s + (r + 1))) (-(s + r)) (-s) (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) _ (by dsimp; omega)
  simp only [hx]
  rw [← HomologicalComplex.comp_liftCycles _ _ _ _ hy, Category.assoc]
  refine Eq.trans ?_ (𝓕.toCokernelHomology_comp_cokernelHomologyToPage hr s n)
  rw [← toSpectralSequencePageX_comp_spectralSequencePageXIso_hom 𝓕 (by omega : 1 ≤ r + 1) s n t hn,
    ← key]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Elementwise form of
`CochainComplex.SubmoduleFiltration.liftCycles_homologyπ_spectralSequence_iso_hom`: the
identification of the cohomology of page `r` with page `r + 1` sends the cohomology class of the
class on page `r` of an almost cycle `x ∈ Z_{r+1}^{s,n}` to the class of `x` on page `r + 1`. -/
theorem liftCycles_homologyπ_spectralSequence_iso_hom_apply (t : ℤ) (hn : s + t = n)
    (x : 𝓕.almostCycles (r + 1) s n) :
    (𝓕.spectralSequencePageXIso (r := r + 1) (by omega) s n t hn).hom.hom
        (((𝓕.spectralSequence.page r).liftCycles
            (ModuleCat.ofHom (Submodule.mkQ _ ∘ₗ
                Submodule.inclusion (𝓕.almostCycles_succ_le r s n)) ≫
              (𝓕.spectralSequencePageXIso hr s n t hn).inv) _ rfl
            (𝓕.ofHom_mkQ_comp_inclusion_spectralSequencePageXIso_inv_d hr s n t hn _) ≫
          (𝓕.spectralSequence.page r).homologyπ (s, t) ≫
          (𝓕.spectralSequence.iso r (r + 1) (s, t) rfl hr).hom).hom x) =
      Submodule.Quotient.mk x := by
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    Submodule.mkQ_apply] using
    congr(($(𝓕.liftCycles_homologyπ_spectralSequence_iso_hom hr s n t hn _ rfl)).hom x)

end SubmoduleFiltration

end CochainComplex
