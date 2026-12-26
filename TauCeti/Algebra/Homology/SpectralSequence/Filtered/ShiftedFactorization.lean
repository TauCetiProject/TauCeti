/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Comparison
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Naturality
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso

/-!
# Maps of filtered complexes factoring through a map that raises the filtration

Let `K₀`, `K₁`, `M` and `L` be cochain complexes with increasing filtrations, and let

`K₀ ⟶ M ⟵ K₁`

be morphisms of filtered complexes `u₀` and `u₁`, the second a quasi-isomorphism on every piece of
the filtrations, so that `u₁` induces an isomorphism of spectral sequences. Let `c : M ⟶ L` be a
morphism of complexes which need not preserve the filtrations, but raises them by at most `s`, such
that `f₀ = u₀ ≫ c` and `f₁ = u₁ ≫ c` do preserve them. Then `f₀` and `f₁` need not induce the same
maps on the first pages, compared through `u₀` and the inverse of `u₁`, but they do on every page
`r ≥ s + 2` (`CochainComplex.comp_spectralSequenceMap_filtrationFunctorMap_hom_eq`). In the
classical homological numbering, in which page `r` is `E_{r - 1}`, they agree from `E_{s + 1}` on.

For `K₀ = K₁` and `M` a cylinder of `K₀`, this is the comparison of two homotopic maps
`CochainComplex.spectralSequenceMap_filtrationFunctorMap_hom_eq_of_homotopy`. The form given here
applies when `K₀` and `K₁` are different complexes, related only through `M`, as are the chains of
the pullbacks of a Serre fibration along two homotopic maps.

The proof compares the maps on representatives. The object at `(p, q)` of page `r` is the image of
`H^n(F_{q+1}/F_{q-r+2}) ⟶ H^n(F_{q+r-1}/F_q)`, and for `r ≥ s + 2` the morphism `c` induces a map
from `H^n(M_{q+1}/M_{q-r+2})` to `H^n(L_{q+r-1}/L_q)`.

## Main results

* `CochainComplex.comp_spectralSequenceMap_filtrationFunctorMap_hom_eq`: the comparison of `f₀` and
  `f₁` on the pages `r ≥ s + 2`.

## References

* H. Cartan, S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956, Chapter XV,
  §3 (homotopies raising the filtration).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, Section 2.2.
-/

public section

open CategoryTheory Limits Abelian.SpectralObject

open TauCeti (eIntHomOfLE)

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] {K K₀ K₁ M L : CochainComplex C ℤ}
  {F : ℤ → Subobject K} {F₀ : ℤ → Subobject K₀} {F₁ : ℤ → Subobject K₁} {P : ℤ → Subobject M}
  {G : ℤ → Subobject L} (hF : Monotone F) (hF₀ : Monotone F₀) (hF₁ : Monotone F₁) (hP : Monotone P)
  (hG : Monotone G)

/-- A morphism of complexes raising the filtrations by at most `s` restricts to a map from the
piece `P a` to every piece `G b` with `a + s ≤ b`. -/
private lemma exists_comp_filtrationFunctorArrow_eq_comp_of_add_le {c : M ⟶ L} {s : ℤ}
    (hc : ∀ n, (G (n + s)).Factors ((P n).arrow ≫ c)) {a b : ℤ} (hab : a + s ≤ b) :
    ∃ k : (filtrationFunctor P hP).obj a ⟶ (filtrationFunctor G hG).obj b,
      k ≫ filtrationFunctorArrow G hG b = filtrationFunctorArrow P hP a ≫ c := by
  refine ⟨eqToHom (filtrationFunctor_obj_coe P hP a) ≫
    (G b).factorThru _ (Subobject.factors_of_le _ (hG hab) (hc a)) ≫
      eqToHom (filtrationFunctor_obj_coe G hG b).symm, ?_⟩
  simp [filtrationFunctorArrow_coe]

variable {hF hP hG} in
/-- Let `f = u ≫ c`, where `u` and `f` preserve the filtrations. If `k₀` and `k₂` are restrictions
of `c` to pieces of the filtrations, then the map of quotients `F_{i₂}/F_{i₀} ⟶ G_{i₃}/G_{i₁}`
which `f` induces is the one which `u` induces, followed by the one which `k₀` and `k₂` induce. -/
private lemma cokernelMap_filtrationFunctorMap_comp_eq {u : K ⟶ M} {c : M ⟶ L} {f : K ⟶ L}
    (hf : ∀ n, (G n).Factors ((F n).arrow ≫ f)) (hu : ∀ n, (P n).Factors ((F n).arrow ≫ u))
    (huc : u ≫ c = f) {i₀ i₁ i₂ i₃ : ℤ} (h₀₂ : i₀ ≤ i₂) (h₀₁ : i₀ ≤ i₁) (h₁₃ : i₁ ≤ i₃)
    (h₂₃ : i₂ ≤ i₃) {k₀ : (filtrationFunctor P hP).obj i₀ ⟶ (filtrationFunctor G hG).obj i₁}
    {k₂ : (filtrationFunctor P hP).obj i₂ ⟶ (filtrationFunctor G hG).obj i₃}
    (hk₂ : k₂ ≫ filtrationFunctorArrow G hG i₃ = filtrationFunctorArrow P hP i₂ ≫ c)
    (hk : k₀ ≫ (filtrationFunctor G hG).map (eIntHomOfLE h₁₃) =
      (filtrationFunctor P hP).map (eIntHomOfLE h₀₂) ≫ k₂) :
    cokernel.map ((filtrationFunctor F hF).map (eIntHomOfLE h₀₂))
          ((filtrationFunctor G hG).map (eIntHomOfLE h₀₂))
          ((filtrationFunctorMap hF hG f hf).app i₀) ((filtrationFunctorMap hF hG f hf).app i₂)
          ((filtrationFunctorMap hF hG f hf).naturality _).symm ≫
        cokernel.map ((filtrationFunctor G hG).map (eIntHomOfLE h₀₂))
          ((filtrationFunctor G hG).map (eIntHomOfLE h₁₃))
          ((filtrationFunctor G hG).map (eIntHomOfLE h₀₁))
          ((filtrationFunctor G hG).map (eIntHomOfLE h₂₃))
          (by simp only [← Functor.map_comp]; rfl) =
      cokernel.map ((filtrationFunctor F hF).map (eIntHomOfLE h₀₂))
          ((filtrationFunctor P hP).map (eIntHomOfLE h₀₂))
          ((filtrationFunctorMap hF hP u hu).app i₀) ((filtrationFunctorMap hF hP u hu).app i₂)
          ((filtrationFunctorMap hF hP u hu).naturality _).symm ≫
        cokernel.map _ _ k₀ k₂ hk := by
  have key : (filtrationFunctorMap hF hG f hf).app i₂ ≫
      (filtrationFunctor G hG).map (eIntHomOfLE h₂₃) =
        (filtrationFunctorMap hF hP u hu).app i₂ ≫ k₂ := by
    rw [← cancel_mono (filtrationFunctorArrow G hG i₃), Category.assoc, Category.assoc,
      filtrationFunctor_map_comp_arrow, hk₂]
    simp only [filtrationFunctorArrow, filtrationFunctorMap_app_comp,
      filtrationFunctorMap_app_comp_assoc, Category.assoc, huc]
  refine coequalizer.hom_ext ?_
  simp only [cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc, Category.assoc]
  rw [← reassoc_of% key]

variable {hF₀ hF₁ hP} in
/-- Let `φ` be a morphism of pages with `φ ≫ u₁ = u₀`, where `u₁` is a quasi-isomorphism on every
piece of the filtrations. On representatives in the cohomology of the quotients
`F_{q+1}/F_{q-r+2}`, the morphism `φ` is the map `v` with `v ≫ u₁ = u₀`. -/
private lemma exists_toSpectralSequencePageX_comp_eq {u₀ : K₀ ⟶ M} {u₁ : K₁ ⟶ M}
    (hu₀ : ∀ n, (P n).Factors ((F₀ n).arrow ≫ u₀)) (hu₁ : ∀ n, (P n).Factors ((F₁ n).arrow ≫ u₁))
    (hq : ∀ n : ℤ, QuasiIso ((filtrationFunctorMap hF₁ hP u₁ hu₁).app n)) (r : ℤ) (hr : 2 ≤ r)
    (φ : (spectralSequence (filtrationFunctor F₀ hF₀)).page r ⟶
      (spectralSequence (filtrationFunctor F₁ hF₁)).page r)
    (hφ : φ ≫ (spectralSequenceMap coreE₂Cohomological
        (spectralObjectMap (filtrationFunctorMap hF₁ hP u₁ hu₁))).hom r hr =
      (spectralSequenceMap coreE₂Cohomological
        (spectralObjectMap (filtrationFunctorMap hF₀ hP u₀ hu₀))).hom r hr) (pq : ℤ × ℤ) :
    ∃ v, v ≫ HomologicalComplex.homologyMap (cokernel.map _ _ _ _
          ((filtrationFunctorMap hF₁ hP u₁ hu₁).naturality
            (eIntHomOfLE (show pq.2 - r + 2 ≤ pq.2 + 1 by lia))).symm) (pq.1 + pq.2) =
        HomologicalComplex.homologyMap (cokernel.map _ _ _ _
          ((filtrationFunctorMap hF₀ hP u₀ hu₀).naturality
            (eIntHomOfLE (show pq.2 - r + 2 ≤ pq.2 + 1 by lia))).symm) (pq.1 + pq.2) ∧
      toSpectralSequencePageX (filtrationFunctor F₀ hF₀) r hr pq _ _ rfl rfl _ rfl ≫ φ.f pq =
        v ≫ toSpectralSequencePageX (filtrationFunctor F₁ hF₁) r hr pq _ _ rfl rfl _ rfl := by
  -- The map of quotients induced by `u₁` is invertible in cohomology.
  have := hq (pq.2 - r + 2)
  have := hq (pq.2 + 1)
  have := HomologicalComplex.quasiIso_cokernel_map _ _ _ _
    ((filtrationFunctorMap hF₁ hP u₁ hu₁).naturality
      (eIntHomOfLE (show pq.2 - r + 2 ≤ pq.2 + 1 by lia)))
  have := isIso_spectralSequenceMap_hom_f_of_quasiIso _ hq r hr pq
  refine ⟨_ ≫ inv (HomologicalComplex.homologyMap (cokernel.map _ _ _ _
    ((filtrationFunctorMap hF₁ hP u₁ hu₁).naturality
      (eIntHomOfLE (show pq.2 - r + 2 ≤ pq.2 + 1 by lia))).symm) (pq.1 + pq.2)),
    by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id], ?_⟩
  rw [← cancel_mono (((spectralSequenceMap coreE₂Cohomological
    (spectralObjectMap (filtrationFunctorMap hF₁ hP u₁ hu₁))).hom r hr).f pq), Category.assoc,
    Category.assoc, ← HomologicalComplex.comp_f, hφ, toSpectralSequencePageX_naturality,
    toSpectralSequencePageX_naturality, Category.assoc, IsIso.inv_hom_id_assoc]

variable {hF₀ hF₁ hP hG} in
/-- **Maps factoring through a map raising the filtration by `s` agree from page `s + 2` on.** Let
`u₀ : K₀ ⟶ M` and `u₁ : K₁ ⟶ M` be morphisms of filtered complexes, the second a quasi-isomorphism
on every piece of the filtrations, and let `c : M ⟶ L` be a morphism of complexes sending each
piece `P n` into `G (n + s)`. Suppose that `f₀ = u₀ ≫ c` and `f₁ = u₁ ≫ c` preserve the filtrations.
Then on every page `r ≥ s + 2` the morphism induced by `f₀` is the morphism `φ` obtained from `u₀`
and the inverse of `u₁`, that is with `φ ≫ u₁ = u₀`, followed by the morphism induced by `f₁`. In
the classical homological numbering, in which page `r` is `E_{r - 1}`, this holds from `E_{s + 1}`
on. -/
theorem comp_spectralSequenceMap_filtrationFunctorMap_hom_eq {u₀ : K₀ ⟶ M} {u₁ : K₁ ⟶ M}
    {c : M ⟶ L} {f₀ : K₀ ⟶ L} {f₁ : K₁ ⟶ L}
    (hu₀ : ∀ n, (P n).Factors ((F₀ n).arrow ≫ u₀)) (hu₁ : ∀ n, (P n).Factors ((F₁ n).arrow ≫ u₁))
    (hf₀ : ∀ n, (G n).Factors ((F₀ n).arrow ≫ f₀)) (hf₁ : ∀ n, (G n).Factors ((F₁ n).arrow ≫ f₁))
    (hq : ∀ n : ℤ, QuasiIso ((filtrationFunctorMap hF₁ hP u₁ hu₁).app n))
    (h₀ : u₀ ≫ c = f₀) (h₁ : u₁ ≫ c = f₁) (s : ℤ)
    (hc : ∀ n, (G (n + s)).Factors ((P n).arrow ≫ c)) (r : ℤ) (hr : 2 ≤ r) (hsr : s + 2 ≤ r)
    (φ : (spectralSequence (filtrationFunctor F₀ hF₀)).page r ⟶
      (spectralSequence (filtrationFunctor F₁ hF₁)).page r)
    (hφ : φ ≫ (spectralSequenceMap coreE₂Cohomological
        (spectralObjectMap (filtrationFunctorMap hF₁ hP u₁ hu₁))).hom r hr =
      (spectralSequenceMap coreE₂Cohomological
        (spectralObjectMap (filtrationFunctorMap hF₀ hP u₀ hu₀))).hom r hr) :
    φ ≫ (spectralSequenceMap coreE₂Cohomological
        (spectralObjectMap (filtrationFunctorMap hF₁ hG f₁ hf₁))).hom r hr =
      (spectralSequenceMap coreE₂Cohomological
        (spectralObjectMap (filtrationFunctorMap hF₀ hG f₀ hf₀))).hom r hr := by
  ext pq : 1
  have h₀₂ : pq.2 - r + 2 ≤ pq.2 + 1 := by lia
  have h₀₁ : pq.2 - r + 2 ≤ pq.2 := by lia
  have h₁₃ : pq.2 ≤ pq.2 + r - 1 := by lia
  have h₂₃ : pq.2 + 1 ≤ pq.2 + r - 1 := by lia
  -- The restrictions of `c` which induce the map from `H^n(M_{q+1}/M_{q-r+2})` to
  -- `H^n(L_{q+r-1}/L_q)`.
  obtain ⟨k₀, hk₀⟩ := exists_comp_filtrationFunctorArrow_eq_comp_of_add_le hP hG hc
    (show pq.2 - r + 2 + s ≤ pq.2 by lia)
  obtain ⟨k₂, hk₂⟩ := exists_comp_filtrationFunctorArrow_eq_comp_of_add_le hP hG hc
    (show pq.2 + 1 + s ≤ pq.2 + r - 1 by lia)
  have hk : k₀ ≫ (filtrationFunctor G hG).map (eIntHomOfLE h₁₃) =
      (filtrationFunctor P hP).map (eIntHomOfLE h₀₂) ≫ k₂ := by
    rw [← cancel_mono (filtrationFunctorArrow G hG (pq.2 + r - 1 : ℤ)), Category.assoc,
      Category.assoc, hk₂, filtrationFunctor_map_comp_arrow, hk₀,
      ← Category.assoc ((filtrationFunctor P hP).map _), filtrationFunctor_map_comp_arrow]
  -- `φ` is represented by the map `v` of cohomology of quotients with `v ≫ u₁ = u₀`.
  obtain ⟨v, hv, hrep⟩ := exists_toSpectralSequencePageX_comp_eq hu₀ hu₁ hq r hr φ hφ pq
  rw [← cancel_epi (toSpectralSequencePageX (filtrationFunctor F₀ hF₀) r hr pq _ _ rfl rfl _ rfl),
    ← cancel_mono (fromSpectralSequencePageX (filtrationFunctor G hG) r hr pq _ _ rfl rfl _ rfl)]
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [reassoc_of% hrep, toSpectralSequencePageX_naturality_assoc,
    toSpectralSequencePageX_naturality_assoc,
    toSpectralSequencePageX_fromSpectralSequencePageX _ _ _ _ _ _ _ _ rfl rfl rfl rfl,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  have e₁ := congrArg (HomologicalComplex.homologyMap · (pq.1 + pq.2))
    (cokernelMap_filtrationFunctorMap_comp_eq (hF := hF₁) hf₁ hu₁ h₁ h₀₂ h₀₁ h₁₃ h₂₃ hk₂ hk)
  have e₀ := congrArg (HomologicalComplex.homologyMap · (pq.1 + pq.2))
    (cokernelMap_filtrationFunctorMap_comp_eq (hF := hF₀) hf₀ hu₀ h₀ h₀₂ h₀₁ h₁₃ h₂₃ hk₂ hk)
  refine ((congrArg (v ≫ ·) (e₁.trans (HomologicalComplex.homologyMap_comp _ _ _))).trans
    ?_).trans (e₀.trans (HomologicalComplex.homologyMap_comp _ _ _)).symm
  rw [reassoc_of% hv]

end CochainComplex
