/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# The next page as a quotient or a subobject of a page

The object at a position `pq` of the page `r' = r + 1` of a spectral sequence `E` is the homology
of the page `r` at `pq`. If the differential of the page `r` leaving `pq` vanishes, this homology
is the cokernel of the differential arriving at `pq`, so the page `r'` at `pq` is a quotient of
the page `r` at `pq` (`CategoryTheory.SpectralSequence.pageXToNextPageX`). Dually, if the
differential arriving at `pq` vanishes, the page `r'` at `pq` is a subobject of the page `r` at
`pq` (`CategoryTheory.SpectralSequence.nextPageXToPageX`).

These are the maps `E_r ↠ E_{r+1}` and `E_{r+1} ↪ E_r` from which the edge maps of a
spectral sequence are composed.

## Main declarations

* `CategoryTheory.SpectralSequence.pageXToNextPageX`: the quotient map
  `E_r^{pq} ↠ E_{r'}^{pq}` when the differential of the page `r` leaving `pq` vanishes, with
  `E_r^{pq₀} ⟶ E_r^{pq} ↠ E_{r'}^{pq}` exact
  (`CategoryTheory.SpectralSequence.exact_d_pageXToNextPageX`), natural in the spectral sequence
  (`CategoryTheory.SpectralSequence.Hom.comm_pageXToNextPageX`).
* `CategoryTheory.SpectralSequence.nextPageXToPageX`: the inclusion `E_{r'}^{pq} ↪ E_r^{pq}`
  when the differential of the page `r` arriving at `pq` vanishes, with
  `E_{r'}^{pq} ↪ E_r^{pq} ⟶ E_r^{pq'}` exact
  (`CategoryTheory.SpectralSequence.exact_nextPageXToPageX_d`), natural in the spectral sequence
  (`CategoryTheory.SpectralSequence.Hom.comm_nextPageXToPageX`).

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Definition 5.2.1 (the page `E^{r+1}` is the homology of the page `E^r`).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.SpectralSequence

variable {C κ : Type*} [Category* C] [Abelian C] {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence C c r₀) (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)

section ToNextPage

variable {pq pq' : κ} (hpq' : (c r).next pq = pq') (hd : (E.page r hr).d pq pq' = 0)

/-- **The quotient map `E_r ↠ E_{r'}`.** If the differential of the page `r` leaving `pq`
vanishes, the homology of the page `r` at `pq` is the cokernel of the differential arriving at
`pq`; this is the quotient map from the page `r` to the page `r' = r + 1` at `pq`. -/
noncomputable def pageXToNextPageX : (E.page r hr).X pq ⟶ (E.page r').X pq :=
  (E.page r hr).pOpcycles pq ≫ ((E.page r hr).isoHomologyι pq pq' hpq' hd).inv ≫
    (E.iso r r' pq hrr' hr).hom

/-- `pageXToNextPageX` is the projection onto the opcycles, followed by the inverse of
`HomologicalComplex.isoHomologyι` and the identification of the homology of the page `r` with
the page `r'`. -/
lemma pageXToNextPageX_def :
    E.pageXToNextPageX r r' hrr' hr hpq' hd =
      (E.page r hr).pOpcycles pq ≫ ((E.page r hr).isoHomologyι pq pq' hpq' hd).inv ≫
        (E.iso r r' pq hrr' hr).hom :=
  (rfl)

instance epi_pageXToNextPageX : Epi (E.pageXToNextPageX r r' hrr' hr hpq' hd) := by
  rw [pageXToNextPageX_def]
  infer_instance

/-- A differential of the page `r` arriving at `pq`, followed by `pageXToNextPageX`, is zero. -/
@[reassoc (attr := simp)]
lemma d_pageXToNextPageX (pq₀ : κ) :
    (E.page r hr).d pq₀ pq ≫ E.pageXToNextPageX r r' hrr' hr hpq' hd = 0 := by
  simp [pageXToNextPageX_def]

/-- The differential of the page `r` arriving at `pq`, followed by the quotient map
`pageXToNextPageX` to the page `r'`, is exact. The source `pq₀` of the differential is given
through `hpq₀ : (c r).prev pq = pq₀`. -/
lemma exact_d_pageXToNextPageX {pq₀ : κ} (hpq₀ : (c r).prev pq = pq₀) :
    (ShortComplex.mk ((E.page r hr).d pq₀ pq) (E.pageXToNextPageX r r' hrr' hr hpq' hd)
      (E.d_pageXToNextPageX r r' hrr' hr hpq' hd pq₀)).Exact :=
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) _ _ _ (Category.id_comp _).symm
    (E.pageXToNextPageX_def r r' hrr' hr hpq' hd) _
    (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk ((E.page r hr).d pq₀ pq) ((E.page r hr).pOpcycles pq) (by simp))
      ((E.page r hr).opcyclesIsCokernel pq₀ pq hpq₀))

/-- **Naturality of the quotient map `E_r ↠ E_{r'}`.** A morphism of spectral sequences commutes
with the quotient maps `pageXToNextPageX` of its source and target. -/
@[reassoc]
lemma Hom.comm_pageXToNextPageX {E' : SpectralSequence C c r₀} (f : E ⟶ E')
    (hd' : (E'.page r hr).d pq pq' = 0) :
    (f.hom r hr).f pq ≫ E'.pageXToNextPageX r r' hrr' hr hpq' hd' =
      E.pageXToNextPageX r r' hrr' hr hpq' hd ≫ (f.hom r').f pq := by
  have h : HomologicalComplex.opcyclesMap (f.hom r hr) pq ≫
      ((E'.page r hr).isoHomologyι pq pq' hpq' hd').inv =
        ((E.page r hr).isoHomologyι pq pq' hpq' hd).inv ≫
          HomologicalComplex.homologyMap (f.hom r hr) pq := by
    rw [Iso.comp_inv_eq, Category.assoc, HomologicalComplex.isoHomologyι_hom,
      HomologicalComplex.homologyι_naturality,
      ← HomologicalComplex.isoHomologyι_hom _ pq pq' hpq' hd, Iso.inv_hom_id_assoc]
  rw [pageXToNextPageX_def, pageXToNextPageX_def, ← HomologicalComplex.p_opcyclesMap_assoc,
    reassoc_of% h, f.comm r r' pq hrr' hr, Category.assoc, Category.assoc]

end ToNextPage

section FromNextPage

variable {pq₀ pq : κ} (hpq₀ : (c r).prev pq = pq₀) (hd : (E.page r hr).d pq₀ pq = 0)

/-- **The inclusion `E_{r'} ↪ E_r`.** If the differential of the page `r` arriving at `pq`
vanishes, the homology of the page `r` at `pq` is the kernel of the differential leaving `pq`;
this is the inclusion of the page `r' = r + 1` into the page `r` at `pq`. -/
noncomputable def nextPageXToPageX : (E.page r').X pq ⟶ (E.page r hr).X pq :=
  (E.iso r r' pq hrr' hr).inv ≫ ((E.page r hr).isoHomologyπ pq₀ pq hpq₀ hd).inv ≫
    (E.page r hr).iCycles pq

/-- `nextPageXToPageX` is the identification of the page `r'` with the homology of the page `r`,
followed by the inverse of `HomologicalComplex.isoHomologyπ` and the inclusion of the cycles. -/
lemma nextPageXToPageX_def :
    E.nextPageXToPageX r r' hrr' hr hpq₀ hd =
      (E.iso r r' pq hrr' hr).inv ≫ ((E.page r hr).isoHomologyπ pq₀ pq hpq₀ hd).inv ≫
        (E.page r hr).iCycles pq :=
  (rfl)

instance mono_nextPageXToPageX : Mono (E.nextPageXToPageX r r' hrr' hr hpq₀ hd) := by
  rw [nextPageXToPageX_def]
  infer_instance

/-- `nextPageXToPageX` followed by a differential of the page `r` leaving `pq` is zero. -/
@[reassoc (attr := simp)]
lemma nextPageXToPageX_d (pq' : κ) :
    E.nextPageXToPageX r r' hrr' hr hpq₀ hd ≫ (E.page r hr).d pq pq' = 0 := by
  simp [nextPageXToPageX_def]

/-- **Naturality of the inclusion `E_{r'} ↪ E_r`.** A morphism of spectral sequences commutes
with the inclusions `nextPageXToPageX` of its source and target. -/
@[reassoc]
lemma Hom.comm_nextPageXToPageX {E' : SpectralSequence C c r₀} (f : E ⟶ E')
    (hd' : (E'.page r hr).d pq₀ pq = 0) :
    (f.hom r').f pq ≫ E'.nextPageXToPageX r r' hrr' hr hpq₀ hd' =
      E.nextPageXToPageX r r' hrr' hr hpq₀ hd ≫ (f.hom r hr).f pq := by
  have h' : (f.hom r').f pq ≫ (E'.iso r r' pq hrr' hr).inv =
      (E.iso r r' pq hrr' hr).inv ≫ HomologicalComplex.homologyMap (f.hom r hr) pq := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, f.comm r r' pq hrr' hr]
  have h : HomologicalComplex.homologyMap (f.hom r hr) pq ≫
      ((E'.page r hr).isoHomologyπ pq₀ pq hpq₀ hd').inv =
        ((E.page r hr).isoHomologyπ pq₀ pq hpq₀ hd).inv ≫
          HomologicalComplex.cyclesMap (f.hom r hr) pq := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, HomologicalComplex.isoHomologyπ_hom,
      HomologicalComplex.isoHomologyπ_hom, HomologicalComplex.homologyπ_naturality]
  rw [nextPageXToPageX_def, nextPageXToPageX_def, reassoc_of% h', reassoc_of% h,
    HomologicalComplex.cyclesMap_i, Category.assoc, Category.assoc]

/-- The inclusion `nextPageXToPageX` of the page `r'`, followed by the differential of the
page `r` leaving `pq`, is exact. The target `pq'` of the differential is given through
`hpq' : (c r).next pq = pq'`. -/
lemma exact_nextPageXToPageX_d {pq' : κ} (hpq' : (c r).next pq = pq') :
    (ShortComplex.mk (E.nextPageXToPageX r r' hrr' hr hpq₀ hd) ((E.page r hr).d pq pq')
      (E.nextPageXToPageX_d r r' hrr' hr hpq₀ hd pq')).Exact :=
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ _ _ _ (𝟙 _)
    ((E.nextPageXToPageX_def r r' hrr' hr hpq₀ hd).trans (Category.assoc _ _ _).symm)
    (Category.comp_id _).symm _
    (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk ((E.page r hr).iCycles pq) ((E.page r hr).d pq pq') (by simp))
      ((E.page r hr).cyclesIsKernel pq pq' hpq'))

end FromNextPage

end CategoryTheory.SpectralSequence
