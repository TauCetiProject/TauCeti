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
vanishes on the image of `H^n(G_{q+1}/G_a)` vanishes on the image of `H^n(G_{q+1}/G_{q-1})`. These
images are taken along the maps `G_c/G_a ⟶ G_c/G_b` of quotients for `a ≤ b ≤ c`
(`CochainComplex.cokernelMapOfLE`).

The proof uses the criterion `CochainComplex.spectralSequence_page_d_eq_zero_iff`: the differential
`d_r` vanishes if the connecting map `H^n(G_{q+1}/G_q) ⟶ H^{n+1}(G_q/G_{q-r+1})` vanishes on the
image of `H^n(G_{q+1}/G_{q-r+2})`. For `r ≥ 3` that image comes from `H^n(G_{q+1}/G_{q-1})`, so it
consists of first-page cycles, which lift to `H^n(G_{q+1}/G_a)`. By naturality the connecting map
factors through the one to `H^{n+1}(G_q/G_a)`, which vanishes on such lifts by exactness.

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

/-- If every first-page cycle at `(p, q)` lifts to `H^n(G_{q+1}/G_a)`, the connecting map
`H^n(G_{q+1}/G_q) ⟶ H^{n+1}(G_q/G_a)` vanishes on the image of `H^n(G_{q+1}/G_{q-1})`: it vanishes
on the lifts by exactness. -/
private lemma homologyMap_cokernelMap_comp_δ_eq_zero (q a n : ℤ) (ha : a ≤ q)
    (h : ∀ ⦃Z : C⦄ (φ : (cokernel (G.map (eIntHomOfLE (show q ≤ q + 1 by lia)))).homology n ⟶ Z),
      HomologicalComplex.homologyMap (cokernelMapOfLE G ha (show q ≤ q + 1 by lia)) n ≫ φ = 0 →
        HomologicalComplex.homologyMap
          (cokernelMapOfLE G (show q - 1 ≤ q by lia) (show q ≤ q + 1 by lia)) n ≫ φ = 0) :
    HomologicalComplex.homologyMap
        (cokernelMapOfLE G (show q - 1 ≤ q by lia) (show q ≤ q + 1 by lia)) n ≫
      (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE ha))
        (G.map (eIntHomOfLE (show q ≤ q + 1 by lia)))).δ n (n + 1) rfl = 0 := by
  have h₁ : q ≤ q + 1 := by lia
  have hS := TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE ha))
    (G.map (eIntHomOfLE h₁))
  refine h (hS.δ n (n + 1) rfl) ?_
  rw [cokernelMapOfLE_eq_cokernelIsoOfEq_inv_comp_g, HomologicalComplex.homologyMap_comp,
    Category.assoc, hS.comp_δ n (n + 1) rfl, comp_zero]

/-- **Liftable first-page cycles have vanishing higher differentials.** Let `r ≥ 3` and
`a ≤ q - r + 1`. Suppose that every morphism out of `H^n(G_{q+1}/G_q)`, `n = p + q`, which vanishes
on the image of `H^n(G_{q+1}/G_a)` vanishes on the image of `H^n(G_{q+1}/G_{q-1})`, that is, every
cycle of the first differential at `(p, q)` lifts to `H^n(G_{q+1}/G_a)`. Then the differential of
page `r` from `(p, q)` to `(p + r, q - r + 1)` vanishes. -/
theorem spectralSequence_page_d_eq_zero_of_forall_comp_eq_zero (r : ℤ) (hr : 3 ≤ r)
    (p q a n : ℤ) (ha : a ≤ q - r + 1) (hn : n = p + q)
    (h : ∀ ⦃Z : C⦄ (φ : (cokernel (G.map (eIntHomOfLE (show q ≤ q + 1 by lia)))).homology n ⟶ Z),
      HomologicalComplex.homologyMap
          (cokernelMapOfLE G (show a ≤ q by lia) (show q ≤ q + 1 by lia)) n ≫ φ = 0 →
        HomologicalComplex.homologyMap
          (cokernelMapOfLE G (show q - 1 ≤ q by lia) (show q ≤ q + 1 by lia)) n ≫ φ = 0) :
    ((spectralSequence G).page r).d (p, q) (p + r, q - r + 1) = 0 := by
  have h₀ : a ≤ q := by lia
  have h₁ : q - r + 1 ≤ q := by lia
  have h₂ : q ≤ q + 1 := by lia
  have h₃ : q - r + 2 ≤ q - 1 := by lia
  have h₄ : q - 1 ≤ q := by lia
  -- The ladder from the triple `(a, q, q + 1)` to the triple `(q - r + 1, q, q + 1)`.
  let ψ := TauCeti.cokernelCompSequenceMap (a := G.map (eIntHomOfLE h₀))
    (b := G.map (eIntHomOfLE h₂)) (a' := G.map (eIntHomOfLE h₁)) (b' := G.map (eIntHomOfLE h₂))
    (G.map (eIntHomOfLE ha)) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, G.map_eIntHomOfLE_comp])
    (by simp)
  have hψ : ψ.τ₃ = 𝟙 _ := by simp [ψ]
  have hψδ := HomologicalComplex.HomologySequence.δ_naturality ψ
    (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE h₀)) (G.map (eIntHomOfLE h₂)))
    (TauCeti.cokernelCompSequence_shortExact (G.map (eIntHomOfLE h₁)) (G.map (eIntHomOfLE h₂)))
    n (n + 1) rfl
  rw [hψ, HomologicalComplex.homologyMap_id, Category.id_comp] at hψδ
  -- The map `G_{q+1}/G_{q-r+2} ⟶ G_{q+1}/G_q` factors through `G_{q+1}/G_{q-1}`.
  have hfac : cokernelMapOfLE G (h₃.trans h₄) h₂ =
      cokernelMapOfLE G h₃ (h₄.trans h₂) ≫ cokernelMapOfLE G h₄ h₂ := by
    refine (cancel_epi (cokernel.π _)).1 ?_
    simp
  rw [spectralSequence_page_d_eq_zero_iff G r (by lia) p q _ _ n rfl rfl hn, hfac,
    HomologicalComplex.homologyMap_comp, Category.assoc, ← hψδ,
    reassoc_of% homologyMap_cokernelMap_comp_δ_eq_zero G q a n h₀ h, zero_comp, comp_zero]

end CochainComplex
