/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Monoid

/-!
# The finite adelic unitary group at finitely many split places

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group and
`w : σ → HeightOneSpectrum (𝓞 E)` a finite family of finite places that are pairwise distinct and
pairwise non-conjugate: `wᵢ ≠ wⱼ` for `i ≠ j` and `conj wᵢ ≠ wⱼ` for all `i, j` (so every `wᵢ` is
split). The split-place embeddings `ι_{wᵢ} : GL_n(E_{wᵢ}) → G_f`
(`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`) have disjoint supports `{wᵢ, conj wᵢ}`, so their
images commute, and together they give the homomorphism

`ι_w : ∏ᵢ GL_n(E_{wᵢ}) → G_f`, `(gᵢ)ᵢ ↦ ∏ᵢ ι_{wᵢ}(gᵢ)`.

It is a continuous injective homomorphism onto the elements supported on `⋃ᵢ {wᵢ, conj wᵢ}`, and
`ι_w(g) ∈ K₀` exactly when every `gᵢ` lies in `GL_n(𝒪_{wᵢ})`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces E ι hw hconj`: the homomorphism
  `ι_w : ∏ᵢ GL_n(E_{wᵢ}) → G_f`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.pairwise_commute_ofSplitPlace`: the embeddings `ι_{wᵢ}`
  pairwise commute.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces_apply`: `ι_w(g) = ∏ᵢ ι_{wᵢ}(gᵢ)`.
* `TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitPlaces`,
  `TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_ofSplitPlaces`,
  `TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitPlaces_of_notMem`: the components of `ι_w(g)`.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces_injective`,
  `TauCeti.finiteAdelicUnitaryGroup.continuous_ofSplitPlaces`: `ι_w` is injective and continuous.
* `TauCeti.finiteAdelicUnitaryGroup.range_ofSplitPlaces_eq_supportedOn`: the image of `ι_w` is
  `supportedOn E ι (⋃ i, {w i, (w i).conjPlace})`, and
  `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces_proj_of_mem_supportedOn`: an element `x` of it is
  the image of the tuple `(x_{wᵢ})ᵢ` of its components.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces_mem_integralAdelicUnitaryGroup_iff`:
  `ι_w(g) ∈ K₀` exactly when `gᵢ ∈ GL_n(𝒪_{wᵢ})` for every `i`.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93.

## Provenance

Adapted from Tau Ceti PR #50096 by sqrt-of-2. Adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean`, declarations `New.ofSplitPlaces`,
`New.atPlace_ofSplitPlaces`, `New.ofSplitPlaces_mem_supportedOn` and
`New.ofSplitPlaces_mem_stdLevel`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)}

variable (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j)

include hw hconj

/-- The embeddings `ι_{wᵢ}` at pairwise distinct, pairwise non-conjugate places commute. -/
theorem pairwise_commute_ofSplitPlace :
    Pairwise fun i j ↦ ∀ (g : GL ι ((w i).adicCompletion E)) (h : GL ι ((w j).adicCompletion E)),
      Commute (ofSplitPlace E ι (w i) (hconj i i) g) (ofSplitPlace E ι (w j) (hconj j j) h) :=
  fun i j hij g h ↦ commute_ofSplitPlace_of_ne (hconj i i) (hconj j j) (fun e ↦ hij (hw e).symm)
    (hconj i j).symm g h

variable [Fintype σ]

variable (E ι) in
/-- The **embedding `ι_w : ∏ᵢ GL_n(E_{wᵢ}) → G_f` at finitely many split places** `wᵢ`, pairwise
distinct (`hw`) and pairwise non-conjugate (`hconj`): the product of the commuting elements
`ι_{wᵢ}(gᵢ)` (`ofSplitPlace`). -/
def ofSplitPlaces : (∀ i, GL ι ((w i).adicCompletion E)) →* finiteAdelicUnitaryGroup E ι :=
  MonoidHom.noncommPiCoprod (fun i ↦ ofSplitPlace E ι (w i) (hconj i i))
    (pairwise_commute_ofSplitPlace hw hconj)

/-- `ι_w(g)` is the product of the commuting elements `ι_{wᵢ}(gᵢ)`. -/
theorem ofSplitPlaces_apply (g : ∀ i, GL ι ((w i).adicCompletion E)) :
    ofSplitPlaces E ι hw hconj g = Finset.univ.noncommProd
      (fun i ↦ ofSplitPlace E ι (w i) (hconj i i) (g i))
      (Pairwise.set_pairwise (fun _ _ hij ↦ pairwise_commute_ofSplitPlace hw hconj hij _ _) _) :=
  MonoidHom.noncommPiCoprod_apply _ g

/-- On a tuple with a single nontrivial entry `g` at `i`, `ι_w` is `ι_{wᵢ}(g)`. -/
@[simp]
theorem ofSplitPlaces_mulSingle [DecidableEq σ] (i : σ) (g : GL ι ((w i).adicCompletion E)) :
    ofSplitPlaces E ι hw hconj (Pi.mulSingle i g) = ofSplitPlace E ι (w i) (hconj i i) g := by
  rw [ofSplitPlaces]
  exact MonoidHom.noncommPiCoprod_mulSingle (N := fun i ↦ GL ι ((w i).adicCompletion E)) _ i g

/-- The component of `ι_w(g)` at `wᵢ` is `gᵢ`. -/
@[simp]
theorem proj_ofSplitPlaces (g : ∀ i, GL ι ((w i).adicCompletion E)) (i : σ) :
    proj E ι (w i) (ofSplitPlaces E ι hw hconj g) = g i := by
  classical
  have h : (proj E ι (w i)).comp (ofSplitPlaces E ι hw hconj) = Pi.evalMonoidHom _ i := by
    refine MonoidHom.pi_ext fun j x ↦ ?_
    rw [MonoidHom.comp_apply, ofSplitPlaces_mulSingle, Pi.evalMonoidHom_apply]
    rcases eq_or_ne j i with rfl | hji
    · rw [proj_ofSplitPlace_self, Pi.mulSingle_eq_same]
    · rw [proj_ofSplitPlace_of_ne _ (fun e ↦ hji (hw e).symm) (hconj j i).symm,
        Pi.mulSingle_eq_of_ne hji.symm]
  simpa only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply] using DFunLike.congr_fun h g

/-- The component of `ι_w(g)` at `conj wᵢ` is `(σ(gᵢ)⁻¹)ᵀ`, for the isomorphism
`σ : E_{wᵢ} ≃ E_{conj wᵢ}` extending the conjugation of `E`. -/
@[simp]
theorem proj_conjPlace_ofSplitPlaces (g : ∀ i, GL ι ((w i).adicCompletion E)) (i : σ) :
    proj E ι (w i).conjPlace (ofSplitPlaces E ι hw hconj g) =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
        (adicCompletionCongr (w i) (w i).conjPlace (complexConj E).toRingEquiv
          (valuation_conjPlace (w i)) : (w i).adicCompletion E →+* (w i).conjPlace.adicCompletion E)
        (g i)) := by
  rw [proj_conjPlace, proj_ofSplitPlaces]

/-- **`ι_w(g)` is supported on `⋃ᵢ {wᵢ, conj wᵢ}`.** -/
@[simp]
theorem ofSplitPlaces_mem_supportedOn (g : ∀ i, GL ι ((w i).adicCompletion E)) :
    ofSplitPlaces E ι hw hconj g ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) := by
  suffices h : (ofSplitPlaces E ι hw hconj).range ≤
      supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) from h ⟨g, rfl⟩
  rw [ofSplitPlaces, MonoidHom.noncommPiCoprod_range]
  exact iSup_le fun i ↦ (range_ofSplitPlace_eq_supportedOn (hconj i i)).le.trans <|
    supportedOn_mono (Set.subset_iUnion (fun j ↦ ({w j, (w j).conjPlace} : Set _)) i)

/-- The component of `ι_w(g)` at a place outside `⋃ᵢ {wᵢ, conj wᵢ}` is `1`. -/
@[simp]
theorem proj_ofSplitPlaces_of_notMem {u : HeightOneSpectrum (𝓞 E)}
    (hu : u ∉ ⋃ i, ({w i, (w i).conjPlace} : Set (HeightOneSpectrum (𝓞 E))))
    (g : ∀ i, GL ι ((w i).adicCompletion E)) : proj E ι u (ofSplitPlaces E ι hw hconj g) = 1 :=
  mem_supportedOn_iff.mp (ofSplitPlaces_mem_supportedOn hw hconj g) u hu

/-- `ι_w` is injective. -/
theorem ofSplitPlaces_injective : Function.Injective (ofSplitPlaces E ι hw hconj) :=
  fun g h hgh ↦ funext fun i ↦ by
    simpa only [proj_ofSplitPlaces] using congrArg (proj E ι (w i)) hgh

/-- `ι_w` is continuous. -/
@[fun_prop]
theorem continuous_ofSplitPlaces : Continuous (ofSplitPlaces E ι hw hconj) :=
  MonoidHom.continuous_noncommPiCoprod _ fun i ↦ continuous_ofSplitPlace (hconj i i)

/-- An element `x` supported on `⋃ᵢ {wᵢ, conj wᵢ}` is the image under `ι_w` of the tuple of its
components at the `wᵢ`. -/
theorem ofSplitPlaces_proj_of_mem_supportedOn {x : finiteAdelicUnitaryGroup E ι}
    (hx : x ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace})) :
    ofSplitPlaces E ι hw hconj (fun i ↦ proj E ι (w i) x) = x :=
  ext_proj_of_mem_supportedOn_iUnion_pair (ofSplitPlaces_mem_supportedOn hw hconj _) hx
    (proj_ofSplitPlaces hw hconj _)

/-- **The image of `ι_w`** is `supportedOn E ι (⋃ i, {w i, (w i).conjPlace})`. -/
theorem range_ofSplitPlaces_eq_supportedOn :
    (ofSplitPlaces E ι hw hconj).range = supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) :=
  le_antisymm (by rintro _ ⟨g, rfl⟩; exact ofSplitPlaces_mem_supportedOn hw hconj g)
    fun _ hx ↦ ⟨_, ofSplitPlaces_proj_of_mem_supportedOn hw hconj hx⟩

/-- **`ι_w(g)` lies in `K₀` exactly when `gᵢ ∈ GL_n(𝒪_{wᵢ})` for every `i`.** -/
theorem ofSplitPlaces_mem_integralAdelicUnitaryGroup_iff {g : ∀ i, GL ι ((w i).adicCompletion E)} :
    ofSplitPlaces E ι hw hconj g ∈ integralAdelicUnitaryGroup E ι ↔ ∀ i,
      g i ∈ (GeneralLinearGroup.map (n := ι) ((w i).adicCompletionIntegers E).subtype).range := by
  simp only [mem_integralAdelicUnitaryGroup_iff_of_mem_supportedOn_iUnion_pair
    (ofSplitPlaces_mem_supportedOn hw hconj g), proj_ofSplitPlaces]

end TauCeti.finiteAdelicUnitaryGroup
