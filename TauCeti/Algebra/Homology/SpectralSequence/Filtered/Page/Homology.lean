/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.PageHomology
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Page

/-!
# The next page of the spectral sequence of a filtered complex, on representatives

Let `G : EInt ⥤ CochainComplex C ℤ` be a functor whose transition maps are monomorphisms, for
instance the functor of an increasing filtration of a cochain complex, and write `G_b/G_a` for the
cokernel of `G_a ⟶ G_b`. On page `r ≥ 2` of the spectral sequence
`CochainComplex.spectralSequence G`, the elements of the object at `pq = (p, q)` are represented by
the classes of `H^n(G_{q+1}/G_{q-r+2})`, `n = p + q` (`CochainComplex.toSpectralSequencePageX`).
The spectral sequence identifies the cohomology of page `r` at `pq` with the object at `pq` on
page `r + 1` (`(CochainComplex.spectralSequence G).iso r (r + 1) pq`). This file describes this
identification on representatives.

A class `x ∈ H^n(G_{q+1}/G_{q-r+1})` represents an element of page `r + 1`. Its image in
`H^n(G_{q+1}/G_{q-r+2})` represents an element of page `r`, which is a cycle of the differential
`d_r` (`CochainComplex.homologyMap_cokernelMapOfLE_toSpectralSequencePageX_d`), and the
identification sends the cohomology class of this cycle to the element of page `r + 1` represented
by `x` (`CochainComplex.liftCycles_homologyπ_spectralSequence_iso_hom`). For a filtration of a
complex of modules, a class `x` is the class of an element `z ∈ G_{q+1}` with `dz ∈ G_{q-r+1}`:
its class on page `r` is a `d_r`-cycle, and the identification sends its cohomology class to the
class of `z` on page `r + 1`.

## Main results

* `CochainComplex.homologyMap_cokernelMapOfLE_toSpectralSequencePageX_d`: the elements of page `r`
  represented by the images of the classes of `H^n(G_{q+1}/G_{q-r+1})` are `d_r`-cycles.
* `CochainComplex.liftCycles_homologyπ_spectralSequence_iso_hom`: the identification of the
  cohomology of page `r` with page `r + 1` on these cycles.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2, proof of Theorem 2.6.
-/

public section

open CategoryTheory Limits ComposableArrows

open TauCeti (eIntHomOfLE)

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] (G : EInt ⥤ CochainComplex C ℤ)
  [∀ {a b : EInt} (f : a ⟶ b), Mono (G.map f)]

/-- The element of page `r` represented by the image in `H^n(G_{i₂}/G_{i₀})` of a class of
`H^n(G_{i₂}/G_{i₀'})`, with `i₀' = q - r + 1`, `i₀ = q - r + 2` and `i₂ = q + 1`, is the canonical
map `E^n(i₀' ≤ q ≤ i₂ ≤ q + r - 1) ⟶ E^n(i₀ ≤ q ≤ i₂ ≤ q + r - 1)` applied to the element of
`E^n(i₀' ≤ q ≤ i₂ ≤ q + r - 1)` represented by the class. -/
private lemma homologyMap_cokernelMapOfLE_toSpectralSequencePageX (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (i₀' i₀ i₂ : ℤ) (h₀' : i₀' = pq.2 - r + 1) (h₀ : i₀ = pq.2 - r + 2)
    (h₂ : i₂ = pq.2 + 1) (n : ℤ) (hn : n = pq.1 + pq.2) :
    HomologicalComplex.homologyMap
        (cokernelMapOfLE G (show i₀' ≤ i₀ by lia) (show i₀ ≤ i₂ by lia)) n ≫
      toSpectralSequencePageX G r hr pq i₀ i₂ h₀ h₂ n hn =
    ((spectralObjectHIsoCokernel G (eIntHomOfLE (show i₀' ≤ i₂ by lia)) n).inv ≫
      (spectralObject G).toE (eIntHomOfLE (show i₀' ≤ pq.2 by lia))
        (eIntHomOfLE (show pq.2 ≤ i₂ by lia)) (eIntHomOfLE (show i₂ ≤ pq.2 + r - 1 by lia))
        (eIntHomOfLE (show i₀' ≤ i₂ by lia)) rfl (n - 1) n (n + 1)) ≫
      (spectralObject G).mapFourδ₁Toδ₀' (i₀' : EInt) (i₀ : EInt) (pq.2 : EInt) (i₂ : EInt)
        ((pq.2 + r - 1 : ℤ) : EInt) (by simp; lia) (by simp; lia) (by simp; lia) (by simp; lia)
        (n - 1) n (n + 1) ≫
      ((spectralObject G).spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological r hr
        pq i₀ pq.2 i₂ (pq.2 + r - 1 : ℤ) (by rw [h₀]; rfl) rfl (by rw [h₂]; rfl) rfl
        (n - 1) n (n + 1) hn).inv := by
  subst h₀' h₀ h₂
  have hβ : HomologicalComplex.homologyMap
        (cokernelMapOfLE G (show pq.2 - r + 1 ≤ pq.2 - r + 2 by lia)
          (show pq.2 - r + 2 ≤ pq.2 + 1 by lia)) n ≫
        (spectralObjectHIsoCokernel G (eIntHomOfLE (show pq.2 - r + 2 ≤ pq.2 + 1 by lia)) n).inv =
      (spectralObjectHIsoCokernel G (eIntHomOfLE (show pq.2 - r + 1 ≤ pq.2 + 1 by lia)) n).inv ≫
        ((spectralObject G).H n).map
          (homMk₁ (eIntHomOfLE (show pq.2 - r + 1 ≤ pq.2 - r + 2 by lia)) (𝟙 _)
            (Subsingleton.elim _ _) :
            mk₁ (eIntHomOfLE (show pq.2 - r + 1 ≤ pq.2 + 1 by lia)) ⟶
              mk₁ (eIntHomOfLE (show pq.2 - r + 2 ≤ pq.2 + 1 by lia))) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      spectralObject_H_map_comp_spectralObjectHIsoCokernel_hom]
    exact congrArg (fun f ↦ _ ≫ HomologicalComplex.homologyMap f n)
      ((cancel_epi (cokernel.π _)).1 (by simp))
  rw [toSpectralSequencePageX_eq G r hr pq _ _ rfl rfl n hn pq.2 (pq.2 + r - 1) rfl rfl (n - 1)
    (n + 1) rfl rfl, reassoc_of% hβ]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact ((spectralObject G).toE_map (n₀ := n - 1) (n₁ := n) (n₂ := n + 1)
    (β := homMk₁ (eIntHomOfLE (show pq.2 - r + 1 ≤ pq.2 - r + 2 by lia)) (𝟙 _)
      (Subsingleton.elim _ _)) (hβ₀ := rfl) (hβ₁ := rfl) ..).symm

/-- **The representatives of page `r + 1` are `d_r`-cycles on page `r`.** Let `x` be a class of
`H^n(G_{i₂}/G_{i₀'})`, with `i₀' = q - r + 1`, `i₂ = q + 1` and `n = p + q`. The element of page `r`
represented by its image in `H^n(G_{i₂}/G_{i₀})`, `i₀ = q - r + 2`, is killed by the differential
`d_r` leaving `pq = (p, q)`. -/
@[reassoc]
theorem homologyMap_cokernelMapOfLE_toSpectralSequencePageX_d (r : ℤ) (hr : 2 ≤ r)
    (pq pq'' : ℤ × ℤ) (i₀' i₀ i₂ : ℤ) (h₀' : i₀' = pq.2 - r + 1) (h₀ : i₀ = pq.2 - r + 2)
    (h₂ : i₂ = pq.2 + 1) (n : ℤ) (hn : n = pq.1 + pq.2) :
    (HomologicalComplex.homologyMap
        (cokernelMapOfLE G (show i₀' ≤ i₀ by lia) (show i₀ ≤ i₂ by lia)) n ≫
      toSpectralSequencePageX G r hr pq i₀ i₂ h₀ h₂ n hn) ≫
      ((spectralSequence G).page r).d pq pq'' = 0 := by
  rw [homologyMap_cokernelMapOfLE_toSpectralSequencePageX G r hr pq i₀' i₀ i₂ h₀' h₀ h₂ n hn,
    Category.assoc, (spectralObject G).mapFourδ₁Toδ₀'_spectralSequencePageXIso_inv_d
    Abelian.SpectralObject.coreE₂Cohomological r (r + 1) rfl hr pq pq'' i₀' i₀ pq.2 i₂
    (pq.2 + r - 1 : ℤ) (by rw [h₀']; dsimp; congr 1; lia) (by rw [h₀]; rfl) rfl (by rw [h₂]; rfl)
    rfl (n - 1) n (n + 1) hn, comp_zero]

/-- **The next page on representatives.** Let `x` be a class of `H^n(G_{i₂}/G_{i₀'})`, with
`i₀' = q - r + 1`, `i₂ = q + 1` and `n = p + q`. The identification of the cohomology of page `r`
at `pq = (p, q)` with the object at `pq` on page `r' = r + 1` sends the cohomology class of the
`d_r`-cycle represented by the image of `x` in `H^n(G_{i₂}/G_{i₀})`, `i₀ = q - r + 2`, to the
element of page `r'` represented by `x`. -/
@[reassoc]
theorem liftCycles_homologyπ_spectralSequence_iso_hom (r r' : ℤ) (hrr' : r + 1 = r')
    (hr : 2 ≤ r) (pq pq'' : ℤ × ℤ) (hpq : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next pq = pq'')
    (i₀' i₀ i₂ : ℤ) (h₀' : i₀' = pq.2 - r + 1) (h₀ : i₀ = pq.2 - r + 2) (h₂ : i₂ = pq.2 + 1)
    (n : ℤ) (hn : n = pq.1 + pq.2) :
    ((spectralSequence G).page r).liftCycles
        (HomologicalComplex.homologyMap
            (cokernelMapOfLE G (show i₀' ≤ i₀ by lia) (show i₀ ≤ i₂ by lia)) n ≫
          toSpectralSequencePageX G r hr pq i₀ i₂ h₀ h₂ n hn) pq'' hpq
        (homologyMap_cokernelMapOfLE_toSpectralSequencePageX_d G r hr pq pq'' i₀' i₀ i₂ h₀' h₀ h₂
          n hn) ≫
      ((spectralSequence G).page r).homologyπ pq ≫ ((spectralSequence G).iso r r' pq hrr' hr).hom =
    toSpectralSequencePageX G r' (by lia) pq i₀' i₂ (by lia) h₂ n hn := by
  subst hrr'
  simp only [homologyMap_cokernelMapOfLE_toSpectralSequencePageX G r hr pq i₀' i₀ i₂ h₀' h₀ h₂ n
    hn]
  rw [← HomologicalComplex.comp_liftCycles _ _ _ _
    ((spectralObject G).mapFourδ₁Toδ₀'_spectralSequencePageXIso_inv_d
      Abelian.SpectralObject.coreE₂Cohomological r (r + 1) rfl hr pq pq'' i₀' i₀ pq.2 i₂
      (pq.2 + r - 1 : ℤ) (by rw [h₀']; dsimp; congr 1; lia) (by rw [h₀]; rfl) rfl (by rw [h₂]; rfl)
      rfl (n - 1) n (n + 1) hn), Category.assoc,
    (spectralObject G).liftCycles_homologyπ_spectralSequence_iso_hom
      Abelian.SpectralObject.coreE₂Cohomological r (r + 1) rfl hr pq pq'' hpq i₀' i₀ pq.2 i₂
      (pq.2 + r - 1 : ℤ) (pq.2 + (r + 1) - 1 : ℤ) (by rw [h₀']; dsimp; congr 1; lia)
      (by rw [h₀]; rfl) rfl (by rw [h₂]; rfl) rfl rfl (n - 1) n (n + 1) hn,
    toSpectralSequencePageX_eq G (r + 1) (by lia) pq _ _ _ h₂ n hn pq.2 (pq.2 + (r + 1) - 1) rfl
      rfl (n - 1) (n + 1) rfl rfl, Category.assoc]
  congr 1
  rw [← Category.assoc]
  congr 1
  exact ((spectralObject G).toE_map (n₀ := n - 1) (n₁ := n) (n₂ := n + 1) (β := 𝟙 _)
    (hβ₀ := rfl) (hβ₁ := rfl) ..).trans (by rw [CategoryTheory.Functor.map_id, Category.id_comp])

end CochainComplex
