/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Page

/-!
# Vanishing of higher differentials from liftable first-page cycles

Let `G : EInt ⥤ CochainComplex C ℤ` be a functor whose transition maps are monomorphisms, for
instance the functor of an increasing filtration of a cochain complex, and write `G_b/G_a` for the
cokernel of `G_a ⟶ G_b`. The cycles of the first differential at `(p, q)` are the image of
`H^n(G_{q+1}/G_{q-1}) ⟶ H^n(G_{q+1}/G_q)`, where `n = p + q`. Suppose that each of them lifts
to `H^n(G_{q+1}/G_a)` for some `a ≤ q - r + 1`. Then the differential `d_r` of page `r ≥ 3` out of
`(p, q)` vanishes (`CochainComplex.spectralSequence_page_d_eq_zero_of_forall_comp_eq_zero`).

The lifting hypothesis is stated without elements: every morphism out of `H^n(G_{q+1}/G_q)` that
vanishes on the image of `H^n(G_{q+1}/G_a)` vanishes on the image of `H^n(G_{q+1}/G_{q-1})`.

The proof computes `d_r` through the monomorphism `CochainComplex.fromSpectralSequencePageX`
(`CochainComplex.d_fromSpectralSequencePageX`): on the element represented by
`x ∈ H^n(G_{q+1}/G_{q-r+2})`, it is the connecting map
`H^n(G_{q+r-1}/G_q) ⟶ H^{n+1}(G_q/G_{q-r+1})` applied to the image of `x`. By naturality of
connecting maps this is the connecting map `H^n(G_{q+1}/G_q) ⟶ H^{n+1}(G_q/G_a)` applied to the
image of `x` in `H^n(G_{q+1}/G_q)`, followed by a map. For `r ≥ 3` that image comes from
`H^n(G_{q+1}/G_{q-1})`, so it is a first-page cycle, which lifts to `H^n(G_{q+1}/G_a)`, and the
connecting map vanishes on such lifts by exactness.

For a filtered space, the hypothesis says that the classes of `H_n(X_{q+1}, X_q)` coming from
`H_n(X_{q+1}, X_{q-1})` come from `H_n(X_{q+1}, X_a)`. This is how the higher differentials of the
Serre spectral sequence of a product vanish.

## Main results

* `CochainComplex.spectralSequence_page_d_eq_zero_of_forall_comp_eq_zero`: if the cycles of the
  first differential at `(p, q)` lift to `H^n(G_{q+1}/G_a)`, the differential `d_r` out of `(p, q)`
  vanishes for `3 ≤ r ≤ q - a + 1`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2, proof of Theorem 2.6.
-/

public section

open CategoryTheory Limits

open TauCeti (eIntHomOfLE)

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] (G : EInt ⥤ CochainComplex C ℤ)
  [∀ {a b : EInt} (f : a ⟶ b), Mono (G.map f)]

/-- The map of cokernels induced by an identity ladder is the identity. -/
private lemma cokernel_map_id_id {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    cokernel.map f f (𝟙 X) (𝟙 Y) (by simp) = 𝟙 _ := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  simp

/-- If every first-page cycle at `(p, q)` lifts to `H^n(G_{q+1}/G_a)`, the connecting map
`H^n(G_{q+1}/G_q) ⟶ H^{n+1}(G_q/G_a)` vanishes on the image of `H^n(G_{q+1}/G_{q-1})`: it vanishes
on the lifts by exactness. -/
private lemma homologyMap_cokernelMap_comp_δ_eq_zero (q a n : ℤ) (ha : a ≤ q)
    (h : ∀ ⦃Z : C⦄ (φ : (cokernel (G.map (eIntHomOfLE (show q ≤ q + 1 by lia)))).homology n ⟶ Z),
      HomologicalComplex.homologyMap
          (cokernel.map (G.map (eIntHomOfLE (show a ≤ q + 1 by lia)))
            (G.map (eIntHomOfLE (show q ≤ q + 1 by lia))) (G.map (eIntHomOfLE ha))
            (𝟙 _) (by rw [Category.comp_id, ← G.map_comp]; rfl)) n ≫ φ = 0 →
        HomologicalComplex.homologyMap
          (cokernel.map (G.map (eIntHomOfLE (show q - 1 ≤ q + 1 by lia)))
            (G.map (eIntHomOfLE (show q ≤ q + 1 by lia)))
            (G.map (eIntHomOfLE (show q - 1 ≤ q by lia))) (𝟙 _)
            (by rw [Category.comp_id, ← G.map_comp]; rfl)) n ≫ φ = 0) :
    HomologicalComplex.homologyMap
        (cokernel.map (G.map (eIntHomOfLE (show q - 1 ≤ q + 1 by lia)))
          (G.map (eIntHomOfLE (show q ≤ q + 1 by lia)))
          (G.map (eIntHomOfLE (show q - 1 ≤ q by lia))) (𝟙 _)
          (by rw [Category.comp_id, ← G.map_comp]; rfl)) n ≫
      (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE ha))
        (G.map (eIntHomOfLE (show q ≤ q + 1 by lia)))).δ n (n + 1) rfl = 0 := by
  have h₁ : q ≤ q + 1 := by lia
  have h₂ : a ≤ q + 1 := by lia
  have hS := TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE ha))
    (G.map (eIntHomOfLE h₁))
  refine h (hS.δ n (n + 1) rfl) ?_
  -- The map `H^n(G_{q+1}/G_a) ⟶ H^n(G_{q+1}/G_q)` is the second map of the short exact sequence
  -- `G_q/G_a ⟶ G_{q+1}/G_a ⟶ G_{q+1}/G_q`, up to the identification of `G_{q+1}/G_a`.
  have he : cokernel.map (G.map (eIntHomOfLE h₂)) (G.map (eIntHomOfLE h₁)) (G.map (eIntHomOfLE ha))
      (𝟙 _) (by rw [Category.comp_id, ← G.map_comp]; rfl) =
      (cokernelIsoOfEq (by rw [← G.map_comp]; rfl)).inv ≫
        (TauCeti.cokernelCompSequence (G.map (eIntHomOfLE ha)) (G.map (eIntHomOfLE h₁))).g := by
    refine (cancel_epi (cokernel.π _)).1 ?_
    simp
  rw [he, HomologicalComplex.homologyMap_comp, Category.assoc, hS.comp_δ n (n + 1) rfl, comp_zero]

/-- For `r ≥ 3` and `a ≤ q - r + 1`, if the connecting map `H^n(G_{q+1}/G_q) ⟶ H^{n+1}(G_q/G_a)`
vanishes on the image of `H^n(G_{q+1}/G_{q-1})`, then the connecting map
`H^n(G_{q+r-1}/G_q) ⟶ H^{n+1}(G_q/G_{q-r+1})` vanishes on the image of `H^n(G_{q+1}/G_{q-r+2})`:
the map between these quotients factors through `H^n(G_{q+1}/G_{q-1})`, and the two connecting maps
are compared by naturality. -/
private lemma homologyMap_cokernelMap_comp_δ_eq_zero_of_le (r : ℤ) (hr : 3 ≤ r) (q a n : ℤ)
    (ha : a ≤ q - r + 1)
    (h : HomologicalComplex.homologyMap
        (cokernel.map (G.map (eIntHomOfLE (show q - 1 ≤ q + 1 by lia)))
          (G.map (eIntHomOfLE (show q ≤ q + 1 by lia)))
          (G.map (eIntHomOfLE (show q - 1 ≤ q by lia))) (𝟙 _)
          (by rw [Category.comp_id, ← G.map_comp]; rfl)) n ≫
      (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE (show a ≤ q by lia)))
        (G.map (eIntHomOfLE (show q ≤ q + 1 by lia)))).δ n (n + 1) rfl = 0) :
    HomologicalComplex.homologyMap
        (cokernel.map (G.map (eIntHomOfLE (show q - r + 2 ≤ q + 1 by lia)))
          (G.map (eIntHomOfLE (show q ≤ q + r - 1 by lia)))
          (G.map (eIntHomOfLE (show q - r + 2 ≤ q by lia)))
          (G.map (eIntHomOfLE (show q + 1 ≤ q + r - 1 by lia)))
          (by simp only [← G.map_comp]; rfl)) n ≫
      (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE (show q - r + 1 ≤ q by lia)))
        (G.map (eIntHomOfLE (show q ≤ q + r - 1 by lia)))).δ n (n + 1) rfl = 0 := by
  have h₁ : q - r + 2 ≤ q - 1 := by lia
  have h₂ : q - r + 1 ≤ q := by lia
  have h₃ : q ≤ q + r - 1 := by lia
  have h₄ : q + 1 ≤ q + r - 1 := by lia
  have h₉ : q ≤ q + 1 := by lia
  have h₁₀ : a ≤ q := by lia
  -- The ladder from the triple `(q - r + 1, q, q + 1)` to the triple `(q - r + 1, q, q + r - 1)`.
  let φ := TauCeti.cokernelCompSequenceMap (a := G.map (eIntHomOfLE h₂))
    (b := G.map (eIntHomOfLE h₉)) (a' := G.map (eIntHomOfLE h₂)) (b' := G.map (eIntHomOfLE h₃))
    (𝟙 _) (𝟙 _) (G.map (eIntHomOfLE h₄)) (by simp) (by rw [Category.id_comp, ← G.map_comp]; rfl)
  -- The ladder from the triple `(a, q, q + 1)` to the triple `(q - r + 1, q, q + 1)`.
  let ψ := TauCeti.cokernelCompSequenceMap (a := G.map (eIntHomOfLE h₁₀))
    (b := G.map (eIntHomOfLE h₉)) (a' := G.map (eIntHomOfLE h₂)) (b' := G.map (eIntHomOfLE h₉))
    (G.map (eIntHomOfLE ha)) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, ← G.map_comp]; rfl) (by simp)
  have hψ : ψ.τ₃ = 𝟙 _ := by
    simp only [ψ, TauCeti.cokernelCompSequenceMap_τ₃]
    exact cokernel_map_id_id _
  have hφδ := HomologicalComplex.HomologySequence.δ_naturality φ
    (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE h₂)) (G.map (eIntHomOfLE h₉)))
    (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE h₂)) (G.map (eIntHomOfLE h₃)))
    n (n + 1) rfl
  have hψδ := HomologicalComplex.HomologySequence.δ_naturality ψ
    (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE h₁₀)) (G.map (eIntHomOfLE h₉)))
    (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE h₂)) (G.map (eIntHomOfLE h₉)))
    n (n + 1) rfl
  rw [hψ, HomologicalComplex.homologyMap_id, Category.id_comp] at hψδ
  -- The map `G_{q+1}/G_{q-r+2} ⟶ G_{q+r-1}/G_q` factors through `G_{q+1}/G_{q-1}` and
  -- `G_{q+1}/G_q`.
  have hfac : cokernel.map (G.map (eIntHomOfLE (show q - r + 2 ≤ q + 1 by lia)))
      (G.map (eIntHomOfLE h₃)) (G.map (eIntHomOfLE (show q - r + 2 ≤ q by lia)))
      (G.map (eIntHomOfLE h₄)) (by simp only [← G.map_comp]; rfl) =
      cokernel.map (G.map (eIntHomOfLE (show q - r + 2 ≤ q + 1 by lia)))
          (G.map (eIntHomOfLE (show q - 1 ≤ q + 1 by lia))) (G.map (eIntHomOfLE h₁)) (𝟙 _)
          (by rw [Category.comp_id, ← G.map_comp]; rfl) ≫
        cokernel.map (G.map (eIntHomOfLE (show q - 1 ≤ q + 1 by lia)))
          (G.map (eIntHomOfLE h₉)) (G.map (eIntHomOfLE (show q - 1 ≤ q by lia))) (𝟙 _)
          (by rw [Category.comp_id, ← G.map_comp]; rfl) ≫ φ.τ₃ := by
    refine (cancel_epi (cokernel.π _)).1 ?_
    simp only [φ, TauCeti.cokernelCompSequenceMap_τ₃, cokernel.π_desc, cokernel.π_desc_assoc,
      Category.id_comp]
  rw [hfac, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    Category.assoc, Category.assoc, ← hφδ, ← hψδ]
  simp only [Category.assoc]
  rw [reassoc_of% h]
  simp

/-- **Liftable first-page cycles have vanishing higher differentials.** Let `r ≥ 3` and
`a ≤ q - r + 1`. Suppose that every morphism out of `H^n(G_{q+1}/G_q)`, `n = p + q`, which vanishes
on the image of `H^n(G_{q+1}/G_a)` vanishes on the image of `H^n(G_{q+1}/G_{q-1})`, that is, every
cycle of the first differential at `(p, q)` lifts to `H^n(G_{q+1}/G_a)`. Then the differential of
page `r` from `(p, q)` to `(p + r, q - r + 1)` vanishes. -/
theorem spectralSequence_page_d_eq_zero_of_forall_comp_eq_zero (r : ℤ) (hr : 3 ≤ r)
    (p q a n : ℤ) (ha : a ≤ q - r + 1) (hn : n = p + q)
    (h : ∀ ⦃Z : C⦄ (φ : (cokernel (G.map (eIntHomOfLE (show q ≤ q + 1 by lia)))).homology n ⟶ Z),
      HomologicalComplex.homologyMap
          (cokernel.map (G.map (eIntHomOfLE (show a ≤ q + 1 by lia)))
            (G.map (eIntHomOfLE (show q ≤ q + 1 by lia))) (G.map (eIntHomOfLE (show a ≤ q by lia)))
            (𝟙 _) (by rw [Category.comp_id, ← G.map_comp]; rfl)) n ≫ φ = 0 →
        HomologicalComplex.homologyMap
          (cokernel.map (G.map (eIntHomOfLE (show q - 1 ≤ q + 1 by lia)))
            (G.map (eIntHomOfLE (show q ≤ q + 1 by lia)))
            (G.map (eIntHomOfLE (show q - 1 ≤ q by lia))) (𝟙 _)
            (by rw [Category.comp_id, ← G.map_comp]; rfl)) n ≫ φ = 0) :
    ((spectralSequence G).page r).d (p, q) (p + r, q - r + 1) = 0 := by
  have h₂ : 2 ≤ r := by lia
  have hδ := homologyMap_cokernelMap_comp_δ_eq_zero_of_le G r hr q a n ha
    (homologyMap_cokernelMap_comp_δ_eq_zero G q a n (by lia) h)
  -- Compute `d_r` through the epimorphism onto the source page object and the monomorphism out of
  -- the target page object.
  rw [← cancel_epi (toSpectralSequencePageX G r h₂ (p, q) (q - r + 2) (q + 1) rfl rfl n hn),
    ← cancel_mono (fromSpectralSequencePageX G r h₂ (p + r, q - r + 1) (q - r + 1) q rfl
      (by dsimp; lia) (n + 1) (by dsimp; lia)), comp_zero, zero_comp, Category.assoc,
    d_fromSpectralSequencePageX G r h₂ p q (q - r + 1) q (q + r - 1) rfl rfl rfl n hn,
    toSpectralSequencePageX_fromSpectralSequencePageX_assoc G r h₂ (p, q) (q - r + 2) q
      (q + 1) (q + r - 1) rfl rfl rfl rfl n hn]
  exact hδ

end CochainComplex
