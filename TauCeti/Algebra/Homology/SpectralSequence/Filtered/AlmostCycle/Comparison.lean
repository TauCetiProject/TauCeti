/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import TauCeti.Algebra.Homology.Embedding.ExtendSubobject
public import TauCeti.Algebra.Homology.ModuleCat.Extend
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Page

/-!
# The objects of the almost-cycle pages are those of the spectral sequence of the filtration

Let `K` be an `ℕ`-indexed cochain complex of modules over a commutative ring `R` with a decreasing
filtration `F^s K` by subcomplexes (`CochainComplex.SubmoduleFiltration`). Its pages were built in
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle` from almost cycles,

`E_r^{s,n} = Z_r^{s,n} / (Z_{r-1}^{s+1,n} + B_{r-1}^{s,n})`
(`CochainComplex.SubmoduleFiltration.page`),

so that products of representatives can be checked elementwise. This file identifies their objects
with those of the pages of the spectral sequence of the filtration in the sense of
`CochainComplex.spectralSequence`, on which the convergence and naturality theorems of Tau Ceti's
filtered complexes are proved.

* **The almost-cycle page between two cohomology groups.** For `r ≥ 1`, sending an almost cycle
  `x ∈ Z_r^{s,n}` to its class in `Hⁿ(F^s/F^{s+r})` is onto, and its class on page `r` only depends
  on that class (`CochainComplex.SubmoduleFiltration.quotientHomologyToPage`). Sending it to its
  class in `Hⁿ(F^{s-r+1}/F^{s+1})` is well defined and injective on page `r`
  (`CochainComplex.SubmoduleFiltration.pageToQuotientHomology`). The composite is the map
  `Hⁿ(F^s/F^{s+r}) → Hⁿ(F^{s-r+1}/F^{s+1})` induced by the inclusions
  (`CochainComplex.SubmoduleFiltration.pageToQuotientHomology_comp_quotientHomologyToPage`), so
  page `r` is the image of that map (McCleary, proof of Theorem 2.6).
* **The filtration by subobjects.** The submodules `F^s Kⁿ` form subcomplexes
  (`CochainComplex.SubmoduleFiltration.subcomplex`), and read in degrees `ℤ` along
  `ComplexShape.embeddingUpNat` they form a decreasing filtration of `K` by subobjects
  (`CochainComplex.SubmoduleFiltration.extendSubobject`), whose spectral sequence is
  `CochainComplex.SubmoduleFiltration.spectralSequence`. Its quotients are the quotient complexes
  `F^s/F^{s'}` (`CochainComplex.SubmoduleFiltration.cokernelExtendIso`).
* **The comparison.** On page `r ≥ 1` of that spectral sequence, the object at `(s, t)` is also
  the image of `Hⁿ(F^s/F^{s+r}) → Hⁿ(F^{s-r+1}/F^{s+1})`, `n = s + t`
  (`CochainComplex.spectralSequencePageXIsoImage`). Both being images of the same map, the object
  at `(s, t)` is the almost-cycle page `E_r^{s,n}`
  (`CochainComplex.SubmoduleFiltration.spectralSequencePageXIso`), compatibly with the maps from
  `Hⁿ(F^s/F^{s+r})` and to `Hⁿ(F^{s-r+1}/F^{s+1})`
  (`CochainComplex.SubmoduleFiltration.toSpectralSequencePageX_comp_spectralSequencePageXIso_hom`,
  `CochainComplex.SubmoduleFiltration.spectralSequencePageXIso_hom_comp_pageToCokernelHomology`).

The comparison of the differentials `d_r` is not made here.

## Main definitions

In the namespace `CochainComplex.SubmoduleFiltration`:

* `quotientHomologyToPage`, `pageToQuotientHomology`: the projection of `Hⁿ(F^s/F^{s+r})` onto
  page `r` and the inclusion of page `r` into `Hⁿ(F^{s-r+1}/F^{s+1})`.
* `extendSubobject`: the filtration of `K` by the subcomplexes `F^s K`, read in degrees `ℤ` as a
  filtration by subobjects.
* `spectralSequence`: the spectral sequence of the filtration, in the classical cohomological
  indexing starting on page `1`.
* `spectralSequencePageXIso`: its object at `(s, t)` on page `r ≥ 1` is `E_r^{s,s+t}`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2, proof of Theorem 2.6.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K)

/-! ### Page `r` between the cohomology of two quotient complexes -/

section Page

variable {r s : ℤ} (hr : 1 ≤ r)

/-- The class in `Hⁿ(F^a/F^b)` of an almost cycle of filtration `s` and depth `r`, for `a ≤ s` and
`b ≤ s + r`. -/
def toQuotientHomology (a b : ℤ) (ha : a ≤ s) (hb : b ≤ s + r) (n : ℕ) :
    𝓕.almostCycles r s n →ₗ[R] (𝓕.quotient a b).homology n :=
  𝓕.quotientHomologyClass (fun _ hx ↦ 𝓕.antitone n ha (𝓕.mem_F_of_mem_almostCycles hx))
    fun _ hx ↦ 𝓕.antitone (n + 1) hb (𝓕.d_mem_F_of_mem_almostCycles hx)

/-- Every class of `Hⁿ(F^s/F^{s+r})` is the class of an almost cycle of depth `r`. -/
theorem toQuotientHomology_surjective (a b : ℤ) (ha : a = s) (hb : b = s + r) (n : ℕ) :
    Function.Surjective (𝓕.toQuotientHomology a b ha.le hb.le n) := by
  subst a b
  exact 𝓕.quotientHomologyClass_surjective _ _ fun x hx hdx ↦
    𝓕.mem_almostCycles_iff.2 ⟨hx, hdx⟩

/-- The map `Hⁿ(F^a/F^b) → Hⁿ(F^c/F^d)` induced by the inclusions sends the class of an almost
cycle to its class. -/
theorem homologyMap_quotientMap_toQuotientHomology {a b c d : ℤ} (hca : c ≤ a) (hdb : d ≤ b)
    (ha : a ≤ s) (hb : b ≤ s + r) (n : ℕ) (x : 𝓕.almostCycles r s n) :
    homologyMap (𝓕.quotientMap hca hdb) n (𝓕.toQuotientHomology a b ha hb n x) =
      𝓕.toQuotientHomology c d (hca.trans ha) (hdb.trans hb) n x := by
  unfold toQuotientHomology
  rw [homologyMap_quotientMap_quotientHomologyClass _ _ _ _ _ _ _ le_rfl]
  exact congrArg _ (Subtype.ext (Submodule.coe_inclusion le_rfl x))

include hr in
/-- An almost cycle whose class in `Hⁿ(F^s/F^{s+r})` vanishes vanishes on page `r`: it is
`a + dw` with `a ∈ F^{s+r}` and `w ∈ F^s`. -/
theorem mem_sup_of_toQuotientHomology_eq_zero (a b : ℤ) (ha : a = s) (hb : b = s + r) {n : ℕ}
    (x : 𝓕.almostCycles r s n) (hx : 𝓕.toQuotientHomology a b ha.le hb.le n x = 0) :
    (x : K.X n) ∈ 𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n := by
  subst a b
  -- An element of `F^{s+r}` whose differential lies in `F^{s+r}` is an almost cycle of
  -- filtration `s + 1` and depth `r - 1`.
  have hmem {y : K.X n} (hy : y ∈ 𝓕.F (s + r) n)
      (hdy : (K.d n (n + 1)).hom y ∈ 𝓕.F (s + r) (n + 1)) :
      y ∈ 𝓕.almostCycles (r - 1) (s + 1) n :=
    𝓕.mem_almostCycles_iff.2
      ⟨𝓕.antitone n (by omega) hy, by rwa [show s + 1 + (r - 1) = s + r by omega]⟩
  cases n with
  | zero =>
    rw [toQuotientHomology, quotientHomologyClass_eq_zero_iff_mem_F] at hx
    exact Submodule.mem_sup_left (hmem hx (𝓕.d_mem_F_of_mem_almostCycles x.property))
  | succ m =>
    rw [toQuotientHomology, quotientHomologyClass_eq_zero_iff_exists_sub_d_mem] at hx
    obtain ⟨w, hw, hxw⟩ := hx
    refine Submodule.mem_sup.2 ⟨_, hmem hxw ?_, _, (𝓕.mem_almostBoundaries_succ_iff).2
      ⟨w, 𝓕.mem_almostCycles_iff.2 ⟨𝓕.antitone m (by omega) hw, ?_⟩, rfl⟩, sub_add_cancel _ _⟩
    · rw [map_sub, K.d_comp_d_apply m (m + 1) (m + 1 + 1), sub_zero]
      exact 𝓕.d_mem_F_of_mem_almostCycles x.property
    · rw [show s - (r - 1) + (r - 1) = s by omega]
      exact 𝓕.d_mem s m hw

/-- **The projection of `Hⁿ(F^s/F^{s+r})` onto page `r`**: the class of an almost cycle `x` of
depth `r` in `Hⁿ(F^a/F^b)`, `a = s` and `b = s + r`, is sent to the class of `x` on page `r`. -/
def quotientHomologyToPage (a b : ℤ) (ha : a = s) (hb : b = s + r) (n : ℕ) :
    (𝓕.quotient a b).homology n →ₗ[R] 𝓕.page r s n :=
  Submodule.factor (fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype]
      exact 𝓕.mem_sup_of_toQuotientHomology_eq_zero hr a b ha hb x hx) ∘ₗ
    ((𝓕.toQuotientHomology a b ha.le hb.le n).quotKerEquivOfSurjective
      (𝓕.toQuotientHomology_surjective a b ha hb n)).symm.toLinearMap

@[simp]
theorem quotientHomologyToPage_toQuotientHomology (a b : ℤ) (ha : a = s) (hb : b = s + r)
    (n : ℕ) (x : 𝓕.almostCycles r s n) :
    𝓕.quotientHomologyToPage hr a b ha hb n (𝓕.toQuotientHomology a b ha.le hb.le n x) =
      Submodule.Quotient.mk x := by
  rw [quotientHomologyToPage, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  exact Submodule.factor_mk _ x

/-- Every element of page `r` comes from a class of `Hⁿ(F^s/F^{s+r})`. -/
theorem quotientHomologyToPage_surjective (a b : ℤ) (ha : a = s) (hb : b = s + r) (n : ℕ) :
    Function.Surjective (𝓕.quotientHomologyToPage hr a b ha hb n) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨_, 𝓕.quotientHomologyToPage_toQuotientHomology hr a b ha hb n x⟩

include hr in
/-- The class in `Hⁿ(F^{s-r+1}/F^{s+1})` of an almost cycle of filtration `s` and depth `r` vanishes
exactly when the almost cycle vanishes on page `r`. -/
theorem toQuotientHomology_eq_zero_iff_mem_sup (c d : ℤ) (hc : c = s - r + 1) (hd : d = s + 1)
    {n : ℕ} (x : 𝓕.almostCycles r s n) :
    𝓕.toQuotientHomology c d (by omega) (by omega) n x = 0 ↔
      (x : K.X n) ∈ 𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n := by
  subst c d
  cases n with
  | zero =>
    rw [toQuotientHomology, quotientHomologyClass_eq_zero_iff_mem_F, almostBoundaries_zero,
      sup_bot_eq]
    exact ⟨fun h ↦ 𝓕.mem_almostCycles_iff.2 ⟨h, 𝓕.antitone 1 (by omega)
      (𝓕.d_mem_F_of_mem_almostCycles x.property)⟩, 𝓕.mem_F_of_mem_almostCycles⟩
  | succ m =>
    rw [toQuotientHomology, quotientHomologyClass_eq_zero_iff_exists_sub_d_mem]
    constructor
    · -- `x = (x - dw) + dw`, with `x - dw ∈ Z_{r-1}^{s+1}` and `w ∈ Z_{r-1}^{s-r+1}`.
      rintro ⟨w, hw, hxw⟩
      have hdw : (K.d m (m + 1)).hom w ∈ 𝓕.F s (m + 1) := by
        rw [← sub_sub_cancel (x : K.X (m + 1)) ((K.d m (m + 1)).hom w)]
        exact sub_mem (𝓕.mem_F_of_mem_almostCycles x.property) (𝓕.antitone (m + 1) (by omega) hxw)
      refine Submodule.mem_sup.2 ⟨_, 𝓕.mem_almostCycles_iff.2 ⟨hxw, ?_⟩, _,
        (𝓕.mem_almostBoundaries_succ_iff).2 ⟨w, 𝓕.mem_almostCycles_iff.2
          ⟨by rwa [show s - (r - 1) = s - r + 1 by omega], ?_⟩, rfl⟩, sub_add_cancel _ _⟩
      · rw [map_sub, K.d_comp_d_apply m (m + 1) (m + 1 + 1), sub_zero,
          show s + 1 + (r - 1) = s + r by omega]
        exact 𝓕.d_mem_F_of_mem_almostCycles x.property
      · rwa [show s - (r - 1) + (r - 1) = s by omega]
    · -- `x = a + dw` with `a ∈ F^{s+1}` and `w ∈ F^{s-r+1}`.
      intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
      obtain ⟨w, hw, rfl⟩ := (𝓕.mem_almostBoundaries_succ_iff).1 hb
      refine ⟨w, by simpa [show s - (r - 1) = s - r + 1 by omega] using
        𝓕.mem_F_of_mem_almostCycles hw, ?_⟩
      rw [← hab, add_sub_cancel_right]
      exact 𝓕.mem_F_of_mem_almostCycles ha

/-- **The inclusion of page `r` into `Hⁿ(F^{s-r+1}/F^{s+1})`**: the class of an almost cycle `x` of
filtration `s` and depth `r` on page `r` is sent to its class in `Hⁿ(F^c/F^d)`, `c = s - r + 1` and
`d = s + 1`. -/
def pageToQuotientHomology (c d : ℤ) (hc : c = s - r + 1) (hd : d = s + 1) (n : ℕ) :
    𝓕.page r s n →ₗ[R] (𝓕.quotient c d).homology n :=
  Submodule.liftQ _ (𝓕.toQuotientHomology c d (by omega) (by omega) n) fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
    exact (𝓕.toQuotientHomology_eq_zero_iff_mem_sup hr c d hc hd x).2 hx

@[simp]
theorem pageToQuotientHomology_mk (c d : ℤ) (hc : c = s - r + 1) (hd : d = s + 1) (n : ℕ)
    (x : 𝓕.almostCycles r s n) :
    𝓕.pageToQuotientHomology hr c d hc hd n (Submodule.Quotient.mk x) =
      𝓕.toQuotientHomology c d (by omega) (by omega) n x :=
  (rfl)

/-- Page `r` embeds into `Hⁿ(F^{s-r+1}/F^{s+1})`. -/
theorem pageToQuotientHomology_injective (c d : ℤ) (hc : c = s - r + 1) (hd : d = s + 1)
    (n : ℕ) : Function.Injective (𝓕.pageToQuotientHomology hr c d hc hd n) := by
  rw [← LinearMap.ker_eq_bot, pageToQuotientHomology]
  refine Submodule.ker_liftQ_eq_bot _ _ _ fun x hx ↦ ?_
  rw [Submodule.mem_comap, Submodule.coe_subtype]
  exact (𝓕.toQuotientHomology_eq_zero_iff_mem_sup hr c d hc hd x).1 hx

/-- **Page `r` is the image of `Hⁿ(F^s/F^{s+r}) → Hⁿ(F^{s-r+1}/F^{s+1})`**: the map induced by the
inclusions factors as the projection onto page `r` followed by the inclusion of page `r`. -/
theorem pageToQuotientHomology_comp_quotientHomologyToPage (a b c d : ℤ) (ha : a = s)
    (hb : b = s + r) (hc : c = s - r + 1) (hd : d = s + 1) (n : ℕ) :
    𝓕.pageToQuotientHomology hr c d hc hd n ∘ₗ 𝓕.quotientHomologyToPage hr a b ha hb n =
      (homologyMap (𝓕.quotientMap (show c ≤ a by omega) (show d ≤ b by omega)) n).hom := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := 𝓕.toQuotientHomology_surjective a b ha hb n y
  rw [LinearMap.comp_apply, quotientHomologyToPage_toQuotientHomology, pageToQuotientHomology_mk,
    homologyMap_quotientMap_toQuotientHomology]

end Page

/-! ### The filtration by subobjects -/

section Subobject

/-- The filtration `F^s K` of `K`, read as a decreasing filtration by subcomplexes of the cochain
complex `K.extend ComplexShape.embeddingUpNat` indexed by `ℤ`. -/
def extendSubobject (s : ℤ) : Subobject (K.extend ComplexShape.embeddingUpNat) :=
  (Subobject.mk (𝓕.subcomplexι s)).extend ComplexShape.embeddingUpNat

theorem extendSubobject_eq_mk (s : ℤ) :
    𝓕.extendSubobject s =
      Subobject.mk (extendMap (𝓕.subcomplexι s) ComplexShape.embeddingUpNat) :=
  Subobject.extend_mk _ _

theorem antitone_extendSubobject : Antitone 𝓕.extendSubobject := fun _ _ h ↦
  Subobject.extend_mono _
    (Subobject.mk_le_mk_of_comm (𝓕.subcomplexMap h) (𝓕.subcomplexMap_comp_subcomplexι h))

/-- The filtration `t ↦ F^{-t}` by subobjects is increasing. -/
theorem monotone_extendSubobject_comp_neg : Monotone (𝓕.extendSubobject ∘ fun t ↦ -t) :=
  𝓕.antitone_extendSubobject.comp fun _ _ h ↦ neg_le_neg h

/-- **The spectral sequence of the filtration**, the spectral sequence
`CochainComplex.decreasingFiltrationSpectralSequence` of the filtration by subcomplexes
`CochainComplex.SubmoduleFiltration.extendSubobject`. -/
abbrev spectralSequence : CohomologicalSpectralSequence (ModuleCat.{v} R) 1 :=
  decreasingFiltrationSpectralSequence _ 𝓕.antitone_extendSubobject

/-- The increasing filtration `t ↦ F^{-t}` behind
`CochainComplex.SubmoduleFiltration.spectralSequence`, as a functor. -/
abbrev extendFiltrationFunctor : EInt ⥤ CochainComplex (ModuleCat.{v} R) ℤ :=
  filtrationFunctor (𝓕.extendSubobject ∘ fun t ↦ -t) 𝓕.monotone_extendSubobject_comp_neg

/-- The quotient `G_q/G_p` of the increasing filtration `G_t = F^{-t}`, for `p ≤ q`, is the quotient
complex `F^{-q}/F^{-p}`, read in degrees `ℤ`. -/
def cokernelExtendIso {p q : ℤ} (hpq : p ≤ q) :
    cokernel (𝓕.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE hpq)) ≅
      (𝓕.quotient (-q) (-p)).extend ComplexShape.embeddingUpNat :=
  have hS := (𝓕.shortExact_subcomplex (neg_le_neg hpq)).extend ComplexShape.embeddingUpNat
  have := hS.epi_g
  cokernelFiltrationFunctorMapIsoOfIsColimit _ _
    (fun p ↦ extendMap (𝓕.subcomplexι (-p)) ComplexShape.embeddingUpNat)
    (fun p ↦ 𝓕.extendSubobject_eq_mk (-p)) hpq
    (extendMap (𝓕.subcomplexMap (neg_le_neg hpq)) _)
    (by rw [← extendMap_comp, subcomplexMap_comp_subcomplexι])
    (extendMap (𝓕.subcomplexπ (-q) (-p)) _)
    (by rw [← extendMap_comp, subcomplexMap_comp_subcomplexπ, extendMap_zero])
    hS.exact.gIsCokernel

/-- The isomorphism `CochainComplex.SubmoduleFiltration.cokernelExtendIso` identifies the
projection onto the cokernel with the projection `F^{-q} ⟶ F^{-q}/F^{-p}`. -/
@[reassoc]
theorem π_cokernelExtendIso_hom {p q : ℤ} (hpq : p ≤ q) :
    cokernel.π _ ≫ (𝓕.cokernelExtendIso hpq).hom =
      (filtrationFunctorObjIsoOfEqMk (𝓕.extendSubobject ∘ fun t ↦ -t)
          𝓕.monotone_extendSubobject_comp_neg (p := q)
          (extendMap (𝓕.subcomplexι (-q)) _) (𝓕.extendSubobject_eq_mk (-q))).hom ≫
        extendMap (𝓕.subcomplexπ (-q) (-p)) ComplexShape.embeddingUpNat := by
  rw [cokernelExtendIso]
  exact π_cokernelFiltrationFunctorMapIsoOfIsColimit_hom _ _ _ _ _ _ _ _ _ _

/-- The map of quotients `F^{-i₂}/F^{-i₀} ⟶ F^{-i₃}/F^{-i₁}` of the increasing filtration
`t ↦ F^{-t}` is the map of quotient complexes induced by the inclusions. -/
@[reassoc]
theorem cokernel_map_comp_cokernelExtendIso_hom {i₀ i₁ i₂ i₃ : ℤ} (h₀₁ : i₀ ≤ i₁)
    (h₀₂ : i₀ ≤ i₂) (h₁₃ : i₁ ≤ i₃) (h₂₃ : i₂ ≤ i₃) (w) :
    cokernel.map (𝓕.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE h₀₂))
        (𝓕.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE h₁₃))
        (𝓕.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE h₀₁))
        (𝓕.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE h₂₃)) w ≫
        (𝓕.cokernelExtendIso h₁₃).hom =
      (𝓕.cokernelExtendIso h₀₂).hom ≫
        extendMap (𝓕.quotientMap (neg_le_neg h₂₃) (neg_le_neg h₀₁))
          ComplexShape.embeddingUpNat := by
  rw [← cancel_epi (cokernel.π _), cokernel.map, cokernel.π_desc_assoc, Category.assoc,
    π_cokernelExtendIso_hom, π_cokernelExtendIso_hom_assoc,
    filtrationFunctor_map_comp_objIsoOfEqMk_hom_assoc (𝓕.extendSubobject ∘ fun t ↦ -t)
      𝓕.monotone_extendSubobject_comp_neg
      (fun p ↦ extendMap (𝓕.subcomplexι (-p)) ComplexShape.embeddingUpNat)
      (fun p ↦ 𝓕.extendSubobject_eq_mk (-p)) h₂₃
      (extendMap (𝓕.subcomplexMap (neg_le_neg h₂₃)) _)
      (by rw [← extendMap_comp, subcomplexMap_comp_subcomplexι]),
    ← extendMap_comp, ← extendMap_comp, subcomplexπ_comp_quotientMap]

end Subobject

/-! ### The pages of the spectral sequence of the filtration -/

section SpectralSequence

variable {r : ℤ} (hr : 1 ≤ r) (s : ℤ) (n : ℕ)

/-- The projection of `Hⁿ(F^s/F^{s+r})`, written as the cohomology of the quotient
`F^{-i₂}/F^{-i₀}` of the increasing filtration `t ↦ F^{-t}` with `i₀ = -(s + r)` and `i₂ = -s`, onto
page `r` (`CochainComplex.SubmoduleFiltration.quotientHomologyToPage`). -/
def cokernelHomologyToPage :
    (cokernel (𝓕.extendFiltrationFunctor.map
        (TauCeti.eIntHomOfLE (show -(s + r) ≤ -s by omega)))).homology (n : ℤ) ⟶
      ModuleCat.of R (𝓕.page r s n) :=
  ModuleCat.ofHom (𝓕.quotientHomologyToPage hr _ _ (neg_neg s) (neg_neg _) n ∘ₗ
    ((𝓕.quotient (-(-s)) (-(-(s + r)))).extendHomologyIso ComplexShape.embeddingUpNat
      (rfl : ComplexShape.embeddingUpNat.f n = n)).hom.hom ∘ₗ
    (homologyMap (𝓕.cokernelExtendIso _).hom (n : ℤ)).hom)

theorem hom_cokernelHomologyToPage :
    (𝓕.cokernelHomologyToPage hr s n).hom =
      𝓕.quotientHomologyToPage hr _ _ (neg_neg s) (neg_neg _) n ∘ₗ
        ((𝓕.quotient (-(-s)) (-(-(s + r)))).extendHomologyIso ComplexShape.embeddingUpNat
          (rfl : ComplexShape.embeddingUpNat.f n = n)).hom.hom ∘ₗ
        (homologyMap (𝓕.cokernelExtendIso (show -(s + r) ≤ -s by omega)).hom (n : ℤ)).hom :=
  (rfl)

/-- Every element of page `r` comes from a class of `Hⁿ(F^s/F^{s+r})`, read as the cohomology of a
quotient of the increasing filtration `t ↦ F^{-t}`. -/
theorem cokernelHomologyToPage_surjective :
    Function.Surjective (𝓕.cokernelHomologyToPage hr s n).hom := by
  have h₁ : Function.Surjective
      (homologyMap (𝓕.cokernelExtendIso (show -(s + r) ≤ -s by omega)).hom (n : ℤ)).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have h₂ : Function.Surjective ((𝓕.quotient (-(-s)) (-(-(s + r)))).extendHomologyIso
      ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f n = n)).hom.hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  exact (𝓕.quotientHomologyToPage_surjective hr _ _ (neg_neg s) (neg_neg _) n).comp (h₂.comp h₁)

instance : Epi (𝓕.cokernelHomologyToPage hr s n) :=
  (ModuleCat.epi_iff_surjective _).2 (𝓕.cokernelHomologyToPage_surjective hr s n)

/-- The inclusion of page `r` into `Hⁿ(F^{s-r+1}/F^{s+1})`
(`CochainComplex.SubmoduleFiltration.pageToQuotientHomology`), written as the cohomology of the
quotient `F^{-i₃}/F^{-i₁}` of the increasing filtration `t ↦ F^{-t}` with `i₁ = -s - 1` and
`i₃ = -s - 1 + r`. -/
def pageToCokernelHomology :
    ModuleCat.of R (𝓕.page r s n) ⟶
      (cokernel (𝓕.extendFiltrationFunctor.map
        (TauCeti.eIntHomOfLE (show -s - 1 ≤ -s - 1 + r by omega)))).homology (n : ℤ) :=
  ModuleCat.ofHom ((homologyMap (𝓕.cokernelExtendIso _).inv (n : ℤ)).hom ∘ₗ
    ((𝓕.quotient (-(-s - 1 + r)) (-(-s - 1))).extendHomologyIso ComplexShape.embeddingUpNat
      (rfl : ComplexShape.embeddingUpNat.f n = n)).inv.hom ∘ₗ
    𝓕.pageToQuotientHomology hr (-(-s - 1 + r)) (-(-s - 1)) (by omega) (by omega) n)

theorem hom_pageToCokernelHomology :
    (𝓕.pageToCokernelHomology hr s n).hom =
      (homologyMap (𝓕.cokernelExtendIso (show -s - 1 ≤ -s - 1 + r by omega)).inv (n : ℤ)).hom ∘ₗ
        ((𝓕.quotient (-(-s - 1 + r)) (-(-s - 1))).extendHomologyIso ComplexShape.embeddingUpNat
          (rfl : ComplexShape.embeddingUpNat.f n = n)).inv.hom ∘ₗ
        𝓕.pageToQuotientHomology hr (-(-s - 1 + r)) (-(-s - 1)) (by omega) (by omega) n :=
  (rfl)

/-- Page `r` embeds into `Hⁿ(F^{s-r+1}/F^{s+1})`, read as the cohomology of a quotient of the
increasing filtration `t ↦ F^{-t}`. -/
theorem pageToCokernelHomology_injective :
    Function.Injective (𝓕.pageToCokernelHomology hr s n).hom := by
  have h₁ : Function.Injective
      (homologyMap (𝓕.cokernelExtendIso (show -s - 1 ≤ -s - 1 + r by omega)).inv (n : ℤ)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have h₂ : Function.Injective ((𝓕.quotient (-(-s - 1 + r)) (-(-s - 1))).extendHomologyIso
      ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f n = n)).inv.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact h₁.comp (h₂.comp (𝓕.pageToQuotientHomology_injective hr _ _ _ _ n))

instance : Mono (𝓕.pageToCokernelHomology hr s n) :=
  (ModuleCat.mono_iff_injective _).2 (𝓕.pageToCokernelHomology_injective hr s n)

/-- The projection onto page `r` followed by its inclusion is the map
`Hⁿ(F^s/F^{s+r}) → Hⁿ(F^{s-r+1}/F^{s+1})` induced by the inclusions, written for the quotients of
the increasing filtration `t ↦ F^{-t}`. -/
theorem cokernelHomologyToPage_comp_pageToCokernelHomology :
    𝓕.cokernelHomologyToPage hr s n ≫ 𝓕.pageToCokernelHomology hr s n =
      homologyMap (cokernel.map
        (𝓕.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE (show -(s + r) ≤ -s by omega)))
        (𝓕.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE (show -s - 1 ≤ -s - 1 + r by omega)))
        (𝓕.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE (show -(s + r) ≤ -s - 1 by omega)))
        (𝓕.extendFiltrationFunctor.map (TauCeti.eIntHomOfLE (show -s ≤ -s - 1 + r by omega)))
        (by
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg _ (Subsingleton.elim _ _))) (n : ℤ) := by
  have hmap := 𝓕.cokernel_map_comp_cokernelExtendIso_hom (show -(s + r) ≤ -s - 1 by omega)
    (show -(s + r) ≤ -s by omega) (show -s - 1 ≤ -s - 1 + r by omega)
    (show -s ≤ -s - 1 + r by omega) (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (Subsingleton.elim _ _))
  rw [← Iso.eq_comp_inv] at hmap
  have hcomp := 𝓕.pageToQuotientHomology_comp_quotientHomologyToPage hr (-(-s)) (-(-(s + r)))
    (-(-s - 1 + r)) (-(-s - 1)) (neg_neg s) (neg_neg _) (by omega) (by omega) n
  have hext := (Iso.eq_comp_inv _).2 (extendHomologyIso_hom_naturality
    (𝓕.quotientMap (show -(-s - 1 + r) ≤ -(-s) by omega) (show -(-s - 1) ≤ -(-(s + r)) by omega))
    ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl))
  rw [hmap, homologyMap_comp, homologyMap_comp, hext]
  ext x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hom_cokernelHomologyToPage,
    hom_pageToCokernelHomology]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (𝓕.pageToQuotientHomology _ _ _ _ _ n), hcomp]

/-- **The objects of the pages of the spectral sequence of a filtration by submodules are its
almost-cycle pages.** On every page `r ≥ 1`, the object at `(s, t)` of the spectral sequence
`CochainComplex.SubmoduleFiltration.spectralSequence` of the filtration, in total degree
`n = s + t`, is the page `E_r^{s,n} = Z_r^{s,n} / (Z_{r-1}^{s+1,n} + B_{r-1}^{s,n})` built from
almost cycles (`CochainComplex.SubmoduleFiltration.page`). -/
def spectralSequencePageXIso (t : ℤ) (hn : s + t = n) :
    (𝓕.spectralSequence.page r).X (s, t) ≅ ModuleCat.of R (𝓕.page r s n) :=
  have := strongEpi_of_epi (𝓕.cokernelHomologyToPage hr s n)
  decreasingFiltrationSpectralSequencePageXIso _ _ r (r + 1) hr rfl s t _ _ rfl rfl ≪≫
    spectralSequencePageXIsoImage 𝓕.extendFiltrationFunctor (r + 1) (by omega)
      (2 * s + t + 1, -s - 1) (-(s + r)) (-s - 1) (-s) (-s - 1 + r) (by dsimp; omega) rfl
      (by dsimp; omega) (by dsimp; omega) (n : ℤ) (by dsimp; omega) ≪≫
    (image.isoStrongEpiMono _ _
      (𝓕.cokernelHomologyToPage_comp_pageToCokernelHomology hr s n)).symm

/-- On representatives, the isomorphism
`CochainComplex.SubmoduleFiltration.spectralSequencePageXIso` sends the element of page `r`
represented by a class of `Hⁿ(F^s/F^{s+r})` (`CochainComplex.toSpectralSequencePageX`) to the class
on the almost-cycle page of an almost cycle representing it
(`CochainComplex.SubmoduleFiltration.cokernelHomologyToPage`). -/
@[reassoc]
theorem toSpectralSequencePageX_comp_spectralSequencePageXIso_hom (t : ℤ) (hn : s + t = n) :
    toSpectralSequencePageX 𝓕.extendFiltrationFunctor (r + 1) (by omega) (2 * s + t + 1, -s - 1)
        (-(s + r)) (-s) (by dsimp; omega) (by dsimp; omega) (n : ℤ) (by dsimp; omega) ≫
        (decreasingFiltrationSpectralSequencePageXIso _ _ r (r + 1) hr rfl s t _ _ rfl rfl).inv ≫
        (𝓕.spectralSequencePageXIso hr s n t hn).hom =
      𝓕.cokernelHomologyToPage hr s n := by
  have := strongEpi_of_epi (𝓕.cokernelHomologyToPage hr s n)
  rw [← cancel_mono (𝓕.pageToCokernelHomology hr s n), spectralSequencePageXIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    image.isoStrongEpiMono_inv_comp_mono,
    toSpectralSequencePageX_spectralSequencePageXIsoImage_hom_assoc, image.fac,
    cokernelHomologyToPage_comp_pageToCokernelHomology]

/-- The isomorphism `CochainComplex.SubmoduleFiltration.spectralSequencePageXIso` is compatible with
the inclusions of the page into `Hⁿ(F^{s-r+1}/F^{s+1})`: `CochainComplex.fromSpectralSequencePageX`
on the spectral sequence and `CochainComplex.SubmoduleFiltration.pageToCokernelHomology` on the
almost-cycle page. -/
@[reassoc]
theorem spectralSequencePageXIso_hom_comp_pageToCokernelHomology (t : ℤ) (hn : s + t = n) :
    (𝓕.spectralSequencePageXIso hr s n t hn).hom ≫ 𝓕.pageToCokernelHomology hr s n =
      (decreasingFiltrationSpectralSequencePageXIso _ _ r (r + 1) hr rfl s t _ _ rfl rfl).hom ≫
        fromSpectralSequencePageX 𝓕.extendFiltrationFunctor (r + 1) (by omega)
          (2 * s + t + 1, -s - 1) (-s - 1) (-s - 1 + r) rfl (by dsimp; omega) (n : ℤ)
          (by dsimp; omega) := by
  have := strongEpi_of_epi (𝓕.cokernelHomologyToPage hr s n)
  rw [spectralSequencePageXIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, image.isoStrongEpiMono_inv_comp_mono,
    spectralSequencePageXIsoImage_hom_ι]

end SpectralSequence

end SubmoduleFiltration

end CochainComplex
