/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
public import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.Topology.KrullDimension.Basic
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.RingTheory.Filtration
import TauCeti.AlgebraicGeometry.Blowup.Colon
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.Blowup.Point.Support
import TauCeti.AlgebraicGeometry.Blowup.Point.Transform
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.Transform
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.DivisorialPart
import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.LocalRing.Length
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Principalization of ideal sheaves on regular surfaces by point blowup towers

Let `X` be a regular Noetherian integral scheme of dimension at most two and let `I ≠ ⊥` be a
nonzero quasi-coherent ideal sheaf on `X`. Splitting `I = D · J` into its divisorial part `D` (an
effective Cartier divisor) and a residual ideal `J` cosupported at finitely many closed points of
dimension two (`exists_isEffectiveCartier_mul_eq`), it suffices to principalize ideals cosupported
at finitely many closed regular points of local dimension two.

At each such point `p`, the colength `ℓ(𝒪_{X,p} ⧸ I_p)` is finite and strictly decreases at all
points of the transform over `p` (`length_quotient_stalkIdeal_blowupTransform_lt`), while remaining
unchanged away from `p`. By well-foundedness of the Dershowitz–Manna ordering on colength
multisets, a finite tower of closed regular point blowups makes the inverse image of `I` an
effective Cartier divisor (`exists_isRegularPointTower_isEffectiveCartier_comap`), and therefore
factors through the blowup `Bl_I X` (`exists_isRegularPointTower_factor_blowup`).

## Main results

* `IsEffectiveCartier.comap_blowupTower`: effective Cartier divisors remain effective Cartier when
  pulled back along any blowup tower.
* `exists_isRegularPointTower_isEffectiveCartier_comap_of_finite_support`: principalization of
  ideals supported at finitely many closed regular surface points.
* `exists_isRegularPointTower_isEffectiveCartier_comap`: principalization of nonzero ideal sheaves
  on regular Noetherian integral schemes of dimension `≤ 2`.
* `exists_isRegularPointTower_factor_blowup`: every blowup along a nonzero ideal sheaf on a
  regular Noetherian integral surface is dominated by a finite tower of closed point blowups.

## References

* [The Stacks Project, Lemma 54.17.1](https://stacks.math.columbia.edu/tag/0C5R), factoring
  modifications via principalization.
* [The Stacks Project, Lemma 54.4.3](https://stacks.math.columbia.edu/tag/0C5H), principalization
  of ideals on regular surfaces by point blowups.
-/

public section

open CategoryTheory IsLocalRing TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

section General

variable {X : Scheme.{u}}

/-- The pullback of an effective Cartier divisor along any blowup tower is an effective Cartier
divisor. -/
theorem IsEffectiveCartier.comap_blowupTower {n : ℕ} {Y : Scheme.{u}}
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) (T : BlowupTower X n Y) :
    (D.comap T.toBase).IsEffectiveCartier := by
  induction T with
  | nil => simpa [BlowupTower.toBase_nil] using hD
  | snoc T I ih =>
    rw [BlowupTower.toBase_snoc, comap_comp]
    exact ih.comap_blowupToBase I

private theorem comap_blowupMapOfEq_blowupTransform {X' : Scheme.{u}} (g : X' ⟶ X)
    {P I : X.IdealSheafData} {r : ℕ} (hI : I ≤ P ^ r) {J : X'.IdealSheafData}
    (h : J = P.comap g) :
    (P.blowupTransform I r).comap (P.blowupMapOfEq h) = J.blowupTransform (I.comap g) r := by
  subst h
  rw [blowupMapOfEq_rfl]
  exact comap_blowupTransform_blowupMap hI g

end General

section FiniteSupport

private theorem isClosed_diff_singleton {X : Scheme.{u}} (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite) (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X))
    (p : X) : IsClosed ((I.support : Set X) \ {p}) := by
  classical
  have heq : (I.support : Set X) \ {p} = ⋃ q ∈ hfin.toFinset.erase p, ({q} : Set X) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_erase,
      Set.Finite.mem_toFinset, SetLike.mem_coe]
    exact ⟨fun ⟨hx, hne⟩ ↦ ⟨x, ⟨hne, hx⟩, rfl⟩, fun ⟨q, ⟨hne, hq⟩, hx⟩ ↦ hx ▸ ⟨hq, hne⟩⟩
  rw [heq]
  exact isClosed_biUnion_finset fun q hq ↦
    hclosed q (hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hq))

private noncomputable def isolatedPointOpen {X : Scheme.{u}} (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite) (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X))
    (p : X) : X.Opens :=
  ⟨((I.support : Set X) \ {p})ᶜ, (isClosed_diff_singleton I hfin hclosed p).isOpen_compl⟩

private theorem mem_isolatedPointOpen {X : Scheme.{u}} (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite) (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X))
    (p : X) : p ∈ isolatedPointOpen I hfin hclosed p :=
  fun h ↦ h.2 rfl

private theorem support_comap_isolatedPointOpen {X : Scheme.{u}} (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite) (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X))
    (p : X) :
    ((I.comap (isolatedPointOpen I hfin hclosed p).ι).support :
        Set (isolatedPointOpen I hfin hclosed p).toScheme) ⊆
      {⟨p, mem_isolatedPointOpen I hfin hclosed p⟩} := by
  intro x hx
  rw [support_comap] at hx
  refine Subtype.ext ?_
  by_contra hne
  exact x.property ⟨hx, hne⟩

private theorem stalkIdeal_comap_ringEquiv {Y Z : Scheme.{u}} (f : Y ⟶ Z) (I : Z.IdealSheafData)
    (y : Y) [IsIso (f.stalkMap y)] :
    (I.comap f).stalkIdeal y =
      (I.stalkIdeal (f y)).map (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.toRingHom := by
  rw [stalkIdeal_comap, RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom,
    asIso_hom]

private theorem exists_maximalIdeal_pow_le_stalkIdeal {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite)
    (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X)) {p : X} :
    ∃ s : ℕ, maximalIdeal (X.presheaf.stalk p) ^ s ≤ I.stalkIdeal p := by
  let U := isolatedPointOpen I hfin hclosed p
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  let pU : U.toScheme := ⟨p, mem_isolatedPointOpen I hfin hclosed p⟩
  have : IsNoetherianRing (U.toScheme.presheaf.stalk pU) := inferInstance
  obtain ⟨s, hs⟩ := (I.comap U.ι).exists_maximalIdeal_pow_le_stalkIdeal_of_support_subset_singleton
    (support_comap_isolatedPointOpen I hfin hclosed p)
  let e := (asIso (U.ι.stalkMap pU)).commRingCatIsoToRingEquiv
  have hs' : maximalIdeal (X.presheaf.stalk (U.ι pU)) ^ s ≤ I.stalkIdeal (U.ι pU) := by
    rw [← Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := I.stalkIdeal (U.ι pU)),
      ← Ideal.comap_map_of_bijective e.toRingHom e.bijective
        (I := maximalIdeal (X.presheaf.stalk (U.ι pU)) ^ s)]
    refine Ideal.comap_mono ?_
    simp only [RingEquiv.toRingHom_eq_coe, Ideal.map_pow, map_ringEquiv_maximalIdeal e]
    rw [← RingEquiv.toRingHom_eq_coe, ← stalkIdeal_comap_ringEquiv U.ι I pU]
    exact hs
  refine ⟨s, ?_⟩
  convert hs' <;> simp [pU]

private theorem length_quotient_stalkIdeal_lt_top {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite)
    (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X)) {p : X} :
    Module.length (X.presheaf.stalk p) (X.presheaf.stalk p ⧸ I.stalkIdeal p) < ⊤ := by
  obtain ⟨s, hs⟩ := exists_maximalIdeal_pow_le_stalkIdeal I hfin hclosed (p := p)
  have hfinLen : Module.length (X.presheaf.stalk p)
      (X.presheaf.stalk p ⧸ maximalIdeal (X.presheaf.stalk p) ^ s) < ⊤ :=
    (Module.length_ne_top_iff.mpr (TauCeti.isFiniteLength_quotient_maximalIdeal_pow s)).lt_top
  exact (TauCeti.length_quotient_anti hs).trans_lt hfinLen

private theorem exists_order_stalkIdeal {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite)
    (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X)) {p : X} (hp : p ∈ I.support)
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    ∃ r : ℕ, r ≠ 0 ∧ I ≤ vanishingIdeal ⟨closure {p}, isClosed_closure⟩ ^ r ∧
      ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1) := by
  classical
  obtain ⟨s, hs⟩ := exists_maximalIdeal_pow_le_stalkIdeal I hfin hclosed (p := p)
  have hex : ∃ d : ℕ, ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (d + 1) := by
    by_contra h
    push Not at h
    have hm_le : maximalIdeal (X.presheaf.stalk p) ^ s ≤
        ⨅ d : ℕ, maximalIdeal (X.presheaf.stalk p) ^ d :=
      hs.trans (le_iInf fun d ↦ (h d).trans (Ideal.pow_le_pow_right (Nat.le_succ d)))
    have hbot : maximalIdeal (X.presheaf.stalk p) ^ s = ⊥ :=
      le_bot_iff.mp (hm_le.trans_eq
        (Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top'))
    have hne : maximalIdeal (X.presheaf.stalk p) ≠ ⊥ := fun hm0 ↦ by
      have h0 : ringKrullDim (X.presheaf.stalk p) = 0 :=
        ringKrullDim_eq_zero_of_isField ((IsLocalRing.isField_iff_maximalIdeal_eq).2 hm0)
      rw [hdim] at h0
      norm_num at h0
    exact pow_ne_zero s hne hbot
  let r := Nat.find hex
  have hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1) := Nat.find_spec hex
  have hr0 : r ≠ 0 := fun hr0 ↦ hr' (by
    simpa only [hr0, zero_add, pow_one] using
      IsLocalRing.le_maximalIdeal ((I.mem_support_iff_stalkIdeal_ne_top p).mp hp))
  have hr : I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ r := by
    have h := Nat.find_min hex (Nat.pred_lt hr0)
    rwa [not_not, Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr0)] at h
  exact ⟨r, hr0, (le_vanishingIdeal_closure_singleton_pow_iff (hclosed p hp)).mpr hr, hr'⟩

private theorem length_quotient_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) :
    Module.length B (B ⧸ I.map e.toRingHom) = Module.length A (A ⧸ I) := by
  have hker : RingHom.ker (e : A →+* B) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ e.injective (by simpa using hx)
  change Module.length B (B ⧸ I.map (e : A →+* B)) = Module.length A (A ⧸ I)
  rw [Ideal.length_quotient_map_of_surjective I e.surjective, hker, sup_bot_eq]

private theorem isClosed_singleton_of_openImmersion_fiber {Y Z X : Scheme.{u}} (j : Y ⟶ Z)
    [IsOpenImmersion j] (bZ : Z ⟶ X) (bY : Y ⟶ X) (hcomp : j ≫ bZ = bY) {p : X}
    (hp : IsClosed ({p} : Set X)) (hrng : ∀ z : Z, bZ z = p → z ∈ Set.range j) {z₀ : Y}
    (hz₀ : bY z₀ = p) (hclosed₀ : IsClosed ({z₀} : Set Y)) :
    IsClosed ({j z₀} : Set Z) := by
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun w hw ↦ ?_) subset_closure
  have hwb : bZ w = p := by
    have hmem : bZ w ∈ closure (bZ '' {j z₀}) :=
      image_closure_subset_closure_image bZ.continuous ⟨w, hw, rfl⟩
    rw [Set.image_singleton, ← Scheme.Hom.comp_apply, hcomp, hz₀, hp.closure_eq] at hmem
    exact hmem
  obtain ⟨w₀, rfl⟩ := hrng w hwb
  have hw₀ : w₀ ∈ closure {z₀} := by
    rw [j.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
    exact hw
  rw [hclosed₀.closure_eq, Set.mem_singleton_iff] at hw₀
  rw [hw₀]
  exact Set.mem_singleton _

private theorem hr'_comap_isolatedPointOpen {X : Scheme.{u}} (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite) (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X))
    {p : X} {r : ℕ} (hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1)) :
    let U := isolatedPointOpen I hfin hclosed p
    let pU : U.toScheme := ⟨p, mem_isolatedPointOpen I hfin hclosed p⟩
    ¬ (I.comap U.ι).stalkIdeal pU ≤ maximalIdeal (U.toScheme.presheaf.stalk pU) ^ (r + 1) := by
  intro U pU hle
  let e := (asIso (U.ι.stalkMap pU)).commRingCatIsoToRingEquiv
  apply hr'
  have hs' : I.stalkIdeal (U.ι pU) ≤ maximalIdeal (X.presheaf.stalk (U.ι pU)) ^ (r + 1) := by
    rw [← Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := I.stalkIdeal (U.ι pU)),
      ← Ideal.comap_map_of_bijective e.toRingHom e.bijective
        (I := maximalIdeal (X.presheaf.stalk (U.ι pU)) ^ (r + 1))]
    refine Ideal.comap_mono ?_
    simp only [RingEquiv.toRingHom_eq_coe, Ideal.map_pow, map_ringEquiv_maximalIdeal e]
    rw [← RingEquiv.toRingHom_eq_coe, ← stalkIdeal_comap_ringEquiv U.ι I pU]
    exact hle
  convert hs' <;> simp [pU]

private theorem blowupMapOfEq_props {X' X : Scheme.{u}} {g : X' ⟶ X} [IsOpenImmersion g]
    (P : X.IdealSheafData) {J : X'.IdealSheafData} (h : J = P.comap g) :
    IsOpenImmersion (P.blowupMapOfEq h) ∧
      Set.range (P.blowupMapOfEq h) = Set.range (P.blowupMap g) := by
  subst h
  rw [blowupMapOfEq_rfl]
  exact ⟨inferInstance, rfl⟩

private theorem mem_range_blowupMapOfEq_isolatedPointOpen {X : Scheme.{u}} (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite) (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X))
    (p : X) :
    let U := isolatedPointOpen I hfin hclosed p
    let pU : U.toScheme := ⟨p, mem_isolatedPointOpen I hfin hclosed p⟩
    let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
    let P_U := vanishingIdeal (X := U.toScheme) ⟨closure {pU}, isClosed_closure⟩
    have hPU : P_U = P.comap U.ι := (comap_vanishingIdeal_closure_singleton_apply U.ι pU).symm
    ∀ w : P.blowup, P.blowupToBase w = p → w ∈ Set.range (P.blowupMapOfEq hPU) := by
  intro U pU P P_U hPU w hwp
  have hw_in : w ∈ ((P.blowupMap U.ι).opensRange : Set P.blowup) := by
    rw [P.opensRange_blowupMap U.ι]
    change P.blowupToBase w ∈ U.ι.opensRange
    rw [Scheme.Opens.opensRange_ι]
    exact hwp ▸ mem_isolatedPointOpen I hfin hclosed p
  rw [Scheme.Hom.coe_opensRange, ← (blowupMapOfEq_props P hPU).2] at hw_in
  exact hw_in

private theorem blowupTransform_over_point_finite {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite)
    (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X)) {p : X}
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    {r : ℕ} (hr : I ≤ vanishingIdeal ⟨closure {p}, isClosed_closure⟩ ^ r)
    (hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1)) :
    let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
    {z : P.blowup | z ∈ (P.blowupTransform I r).support ∧ P.blowupToBase z = p}.Finite := by
  intro P
  let U := isolatedPointOpen I hfin hclosed p
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  let pU : U.toScheme := ⟨p, mem_isolatedPointOpen I hfin hclosed p⟩
  let P_U := vanishingIdeal (X := U.toScheme) ⟨closure {pU}, isClosed_closure⟩
  have hPU : P_U = P.comap U.ι := (comap_vanishingIdeal_closure_singleton_apply U.ι pU).symm
  let j : P_U.blowup ⟶ P.blowup := P.blowupMapOfEq hPU
  have he_p : X.presheaf.stalk p ≃+* U.toScheme.presheaf.stalk pU :=
    (asIso (U.ι.stalkMap pU)).commRingCatIsoToRingEquiv
  have : IsRegularLocalRing (U.toScheme.presheaf.stalk pU) := .of_ringEquiv he_p
  have hdimU : ringKrullDim (U.toScheme.presheaf.stalk pU) = 2 := by
    rw [← ringKrullDim_eq_of_ringEquiv he_p, hdim]
  have hfinU := finite_support_blowupTransform hdimU
    (support_comap_isolatedPointOpen I hfin hclosed p)
    (hr'_comap_isolatedPointOpen I hfin hclosed hr')
  refine (hfinU.image j).subset fun z ⟨hzI', hzp⟩ ↦ ?_
  obtain ⟨z₀, rfl⟩ := mem_range_blowupMapOfEq_isolatedPointOpen I hfin hclosed p z hzp
  refine ⟨z₀, ?_, rfl⟩
  rw [← comap_blowupMapOfEq_blowupTransform U.ι hr hPU, support_comap]
  exact hzI'

private theorem blowupTransform_over_point_stalk {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite)
    (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X)) {p : X} (hp : p ∈ I.support)
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    {r : ℕ} (hr : I ≤ vanishingIdeal ⟨closure {p}, isClosed_closure⟩ ^ r)
    (hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1)) :
    let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
    ∀ z ∈ (P.blowupTransform I r).support, P.blowupToBase z = p →
      IsClosed ({z} : Set P.blowup) ∧ IsRegularLocalRing (P.blowup.presheaf.stalk z) ∧
        ringKrullDim (P.blowup.presheaf.stalk z) = 2 := by
  intro P z hzI' hzp
  let U := isolatedPointOpen I hfin hclosed p
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  let pU : U.toScheme := ⟨p, mem_isolatedPointOpen I hfin hclosed p⟩
  let P_U := vanishingIdeal (X := U.toScheme) ⟨closure {pU}, isClosed_closure⟩
  have hPU : P_U = P.comap U.ι := (comap_vanishingIdeal_closure_singleton_apply U.ι pU).symm
  let j : P_U.blowup ⟶ P.blowup := P.blowupMapOfEq hPU
  have hj_open : IsOpenImmersion j := (blowupMapOfEq_props P hPU).1
  obtain ⟨z₀, rfl⟩ := mem_range_blowupMapOfEq_isolatedPointOpen I hfin hclosed p z hzp
  have hz₀_supp : z₀ ∈ (P_U.blowupTransform (I.comap U.ι) r).support := by
    rw [← comap_blowupMapOfEq_blowupTransform U.ι hr hPU, support_comap]; exact hzI'
  have hz₀_p : P_U.blowupToBase z₀ = pU :=
    U.ι.isOpenEmbedding.injective ((P.blowupMapOfEq_blowupToBase_apply hPU z₀).symm.trans hzp)
  have he_p : X.presheaf.stalk p ≃+* U.toScheme.presheaf.stalk pU :=
    (asIso (U.ι.stalkMap pU)).commRingCatIsoToRingEquiv
  have : IsRegularLocalRing (U.toScheme.presheaf.stalk pU) := .of_ringEquiv he_p
  have : IsIso (j.stalkMap z₀) := ((IsOpenImmersion.iff_isIso_stalkMap (f := j)).mp hj_open).2 z₀
  have he_z₀ : P.blowup.presheaf.stalk (j z₀) ≃+* P_U.blowup.presheaf.stalk z₀ :=
    (asIso (j.stalkMap z₀)).commRingCatIsoToRingEquiv
  have hdimU : ringKrullDim (U.toScheme.presheaf.stalk pU) = 2 := by
    rw [← ringKrullDim_eq_of_ringEquiv he_p, hdim]
  have hIU_sub := support_comap_isolatedPointOpen I hfin hclosed p
  have hr'U := hr'_comap_isolatedPointOpen I hfin hclosed hr'
  have : IsNoetherianRing (U.toScheme.presheaf.stalk pU) := inferInstance
  have hreg_z₀ : IsRegularLocalRing (P_U.blowup.presheaf.stalk z₀) :=
    isRegularLocalRing_stalk_blowup_vanishingIdeal_closure_singleton hdimU hz₀_p
  refine ⟨isClosed_singleton_of_openImmersion_fiber j P.blowupToBase (P_U.blowupToBase ≫ U.ι)
      (P.blowupMapOfEq_blowupToBase hPU) (hclosed p hp)
      (mem_range_blowupMapOfEq_isolatedPointOpen I hfin hclosed p)
      (by rw [Scheme.Hom.comp_apply, hz₀_p, Scheme.Opens.ι_apply])
      (isClosed_singleton_of_mem_support_blowupTransform hdimU hIU_sub hr'U hz₀_supp),
    .of_ringEquiv he_z₀.symm, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv he_z₀]
  exact ringKrullDim_stalk_eq_two_of_mem_support_blowupTransform hdimU hIU_sub hr'U hz₀_supp

private theorem length_quotient_stalkIdeal_comap {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (I : Z.IdealSheafData) (y : Y) [IsIso (f.stalkMap y)] :
    Module.length (Y.presheaf.stalk y) (Y.presheaf.stalk y ⧸ (I.comap f).stalkIdeal y) =
      Module.length (Z.presheaf.stalk (f y))
        (Z.presheaf.stalk (f y) ⧸ I.stalkIdeal (f y)) := by
  rw [stalkIdeal_comap_ringEquiv f I y, length_quotient_ringEquiv]

private theorem blowupTransform_over_point_length_lt {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite)
    (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X)) {p : X}
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    {r : ℕ} (hr0 : r ≠ 0) (hr : I ≤ vanishingIdeal ⟨closure {p}, isClosed_closure⟩ ^ r)
    (hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1)) :
    let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
    let I' := P.blowupTransform I r
    ∀ z ∈ I'.support, P.blowupToBase z = p →
      Module.length (P.blowup.presheaf.stalk z) (P.blowup.presheaf.stalk z ⧸ I'.stalkIdeal z) <
        Module.length (X.presheaf.stalk p) (X.presheaf.stalk p ⧸ I.stalkIdeal p) := by
  intro P I' z _ hzp
  let U := isolatedPointOpen I hfin hclosed p
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  let pU : U.toScheme := ⟨p, mem_isolatedPointOpen I hfin hclosed p⟩
  let P_U := vanishingIdeal (X := U.toScheme) ⟨closure {pU}, isClosed_closure⟩
  have hPU : P_U = P.comap U.ι := (comap_vanishingIdeal_closure_singleton_apply U.ι pU).symm
  let j : P_U.blowup ⟶ P.blowup := P.blowupMapOfEq hPU
  have hj_open : IsOpenImmersion j := (blowupMapOfEq_props P hPU).1
  obtain ⟨z₀, rfl⟩ := mem_range_blowupMapOfEq_isolatedPointOpen I hfin hclosed p z hzp
  have hz₀_p : P_U.blowupToBase z₀ = pU :=
    U.ι.isOpenEmbedding.injective ((P.blowupMapOfEq_blowupToBase_apply hPU z₀).symm.trans hzp)
  have he_p : X.presheaf.stalk p ≃+* U.toScheme.presheaf.stalk pU :=
    (asIso (U.ι.stalkMap pU)).commRingCatIsoToRingEquiv
  have : IsRegularLocalRing (U.toScheme.presheaf.stalk pU) := .of_ringEquiv he_p
  have : IsIso (j.stalkMap z₀) := ((IsOpenImmersion.iff_isIso_stalkMap (f := j)).mp hj_open).2 z₀
  have hdimU : ringKrullDim (U.toScheme.presheaf.stalk pU) = 2 := by
    rw [← ringKrullDim_eq_of_ringEquiv he_p, hdim]
  have : IsNoetherianRing (U.toScheme.presheaf.stalk pU) := inferInstance
  obtain ⟨s, hs⟩ := (I.comap U.ι).exists_maximalIdeal_pow_le_stalkIdeal_of_support_subset_singleton
    (support_comap_isolatedPointOpen I hfin hclosed p)
  have hrU : I.comap U.ι ≤ P_U ^ r := by rw [hPU, ← comap_pow]; exact comap_mono U.ι hr
  have hlt := length_quotient_stalkIdeal_blowupTransform_lt hdimU hrU hr0 hs
    (hr'_comap_isolatedPointOpen I hfin hclosed hr') hz₀_p
  have hze_len : Module.length (P.blowup.presheaf.stalk (j z₀))
      (P.blowup.presheaf.stalk (j z₀) ⧸ I'.stalkIdeal (j z₀)) =
      Module.length (P_U.blowup.presheaf.stalk z₀) (P_U.blowup.presheaf.stalk z₀ ⧸
        (P_U.blowupTransform (I.comap U.ι) r).stalkIdeal z₀) := by
    rw [← comap_blowupMapOfEq_blowupTransform U.ι hr hPU, length_quotient_stalkIdeal_comap]
  have hpe_len : Module.length (U.toScheme.presheaf.stalk pU)
      (U.toScheme.presheaf.stalk pU ⧸ (I.comap U.ι).stalkIdeal pU) =
      Module.length (X.presheaf.stalk p) (X.presheaf.stalk p ⧸ I.stalkIdeal p) := by
    rw [length_quotient_stalkIdeal_comap U.ι I pU]
    exact (fun q (hq : q = p) ↦ by subst hq; rfl) (U.ι pU) (Scheme.Opens.ι_apply U pU)
  rw [hze_len, ← hpe_len]
  exact hlt

private theorem disjoint_compl_singleton_vanishingIdeal {X : Scheme.{u}} {p : X}
    (hp : IsClosed ({p} : Set X)) :
    Disjoint (({p} : Set X)ᶜ) (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).support :=
  Set.disjoint_left.mpr fun x hxV hxP ↦ by
    have hmem : x ∈ closure {p} := by rwa [coe_support_vanishingIdeal] at hxP
    exact hxV (hp.closure_eq ▸ hmem)

private theorem isIso_stalkMap_of_ne_closedPoint {X : Scheme.{u}} {p : X}
    (hp : IsClosed ({p} : Set X)) :
    let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
    ∀ {z : P.blowup}, P.blowupToBase z ≠ p → IsIso (P.blowupToBase.stalkMap z) := by
  intro P z hzp
  let V : X.Opens := ⟨({p} : Set X)ᶜ, hp.isOpen_compl⟩
  have hdisj : Disjoint (V : Set X) P.support := disjoint_compl_singleton_vanishingIdeal hp
  have : IsIso (P.blowupToBase ∣_ V) := P.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  let zV : (P.blowupToBase ⁻¹ᵁ V).toScheme := ⟨z, hzp⟩
  have h_open : IsOpenImmersion ((P.blowupToBase ∣_ V) ≫ V.ι) := inferInstance
  have h_eq : IsIso (((P.blowupToBase ∣_ V) ≫ V.ι).stalkMap zV) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp h_open).2 zV
  rw [morphismRestrict_ι, Scheme.Hom.stalkMap_comp] at h_eq
  have : IsIso ((P.blowupToBase ⁻¹ᵁ V).ι.stalkMap zV) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 zV
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (P.blowupToBase.stalkMap ((P.blowupToBase ⁻¹ᵁ V).ι zV))
    ((P.blowupToBase ⁻¹ᵁ V).ι.stalkMap zV) _ h_eq

private theorem blowupTransform_away_from_point_stalk {X : Scheme.{u}} {I : X.IdealSheafData}
    {p : X} (hp : IsClosed ({p} : Set X)) (r : ℕ) :
    let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
    let I' := P.blowupTransform I r
    ∀ {z : P.blowup}, P.blowupToBase z ≠ p →
      (z ∈ I'.support ↔ P.blowupToBase z ∈ I.support) ∧
        (IsClosed ({P.blowupToBase z} : Set X) → IsClosed ({z} : Set P.blowup)) ∧
        (IsRegularLocalRing (X.presheaf.stalk (P.blowupToBase z)) →
          IsRegularLocalRing (P.blowup.presheaf.stalk z)) ∧
        ringKrullDim (P.blowup.presheaf.stalk z) =
          ringKrullDim (X.presheaf.stalk (P.blowupToBase z)) ∧
        Module.length (P.blowup.presheaf.stalk z) (P.blowup.presheaf.stalk z ⧸ I'.stalkIdeal z) =
          Module.length (X.presheaf.stalk (P.blowupToBase z))
            (X.presheaf.stalk (P.blowupToBase z) ⧸ I.stalkIdeal (P.blowupToBase z)) := by
  intro P I' z hzp
  let V : X.Opens := ⟨({p} : Set X)ᶜ, hp.isOpen_compl⟩
  have hdisj : Disjoint (V : Set X) P.support := disjoint_compl_singleton_vanishingIdeal hp
  have : IsIso (P.blowupToBase ∣_ V) := P.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hiso : IsIso (P.blowupToBase.stalkMap z) := isIso_stalkMap_of_ne_closedPoint hp hzp
  let e : X.presheaf.stalk (P.blowupToBase z) ≃+* P.blowup.presheaf.stalk z :=
    (asIso (P.blowupToBase.stalkMap z)).commRingCatIsoToRingEquiv
  have hstalk_eq : I'.stalkIdeal z = (I.stalkIdeal (P.blowupToBase z)).map e.toRingHom :=
    P.stalkIdeal_blowupTransform_of_notMem_support I r fun h ↦ hdisj.le_bot ⟨hzp, h⟩
  refine ⟨?_, fun hcz ↦ ?_, fun _ ↦ .of_ringEquiv e, ringKrullDim_eq_of_ringEquiv e.symm, ?_⟩
  · rw [mem_support_iff_stalkIdeal_ne_top, mem_support_iff_stalkIdeal_ne_top, hstalk_eq]
    refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ h ▸ Ideal.map_top _⟩
    rw [← Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := I.stalkIdeal _), h,
      Ideal.comap_top]
  · rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun w hw ↦ ?_) subset_closure
    have hwb : P.blowupToBase w = P.blowupToBase z := by
      have hmem : P.blowupToBase w ∈ closure (P.blowupToBase '' {z}) :=
        image_closure_subset_closure_image P.blowupToBase.continuous ⟨w, hw, rfl⟩
      rwa [Set.image_singleton, hcz.closure_eq] at hmem
    let wV : (P.blowupToBase ⁻¹ᵁ V).toScheme :=
      ⟨w, by change P.blowupToBase w ∈ ({p} : Set X)ᶜ; rw [hwb]; exact hzp⟩
    let zV : (P.blowupToBase ⁻¹ᵁ V).toScheme := ⟨z, hzp⟩
    have hfv : (P.blowupToBase ∣_ V) wV = (P.blowupToBase ∣_ V) zV := by
      apply V.ι.isOpenEmbedding.injective
      change ((P.blowupToBase ∣_ V) ≫ V.ι) wV = ((P.blowupToBase ∣_ V) ≫ V.ι) zV
      rw [morphismRestrict_ι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact hwb
    exact congrArg Subtype.val ((ConcreteCategory.bijective_of_isIso
      (P.blowupToBase ∣_ V).base).injective hfv)
  · rw [hstalk_eq, length_quotient_ringEquiv]

private theorem blowupTransform_away_from_point_bij {X : Scheme.{u}} (I : X.IdealSheafData)
    {p : X} (hp : IsClosed ({p} : Set X)) (r : ℕ) :
    let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
    let I' := P.blowupTransform I r
    Set.BijOn P.blowupToBase {z : P.blowup | z ∈ I'.support ∧ P.blowupToBase z ≠ p}
      ((I.support : Set X) \ {p}) := by
  intro P I'
  let V : X.Opens := ⟨({p} : Set X)ᶜ, hp.isOpen_compl⟩
  have : IsIso (P.blowupToBase ∣_ V) :=
    P.isIso_blowupToBase_restrict_of_disjoint_support (disjoint_compl_singleton_vanishingIdeal hp)
  let fV := P.blowupToBase ∣_ V
  refine ⟨fun z ⟨hzI', hzp⟩ ↦ ⟨(blowupTransform_away_from_point_stalk hp r hzp).1.mp hzI', hzp⟩,
    fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun q ⟨hqI, hqp⟩ ↦ ?_⟩
  · let w₁ : (P.blowupToBase ⁻¹ᵁ V).toScheme := ⟨z₁, hz₁.2⟩
    let w₂ : (P.blowupToBase ⁻¹ᵁ V).toScheme := ⟨z₂, hz₂.2⟩
    have hfv : fV w₁ = fV w₂ := by
      apply V.ι.isOpenEmbedding.injective
      change (fV ≫ V.ι) w₁ = (fV ≫ V.ι) w₂
      rw [morphismRestrict_ι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact heq
    exact congrArg Subtype.val ((ConcreteCategory.bijective_of_isIso fV.base).injective hfv)
  · let qV : V.toScheme := ⟨q, hqp⟩
    let z := (P.blowupToBase ⁻¹ᵁ V).ι (inv fV qV)
    have hz_eq : P.blowupToBase z = q := by
      have h1 : fV (inv fV qV) = qV := by
        change (inv fV ≫ fV) qV = qV
        rw [IsIso.inv_hom_id]
        rfl
      have h2 : ((P.blowupToBase ⁻¹ᵁ V).ι ≫ P.blowupToBase) (inv fV qV) = V.ι qV := by
        rw [← morphismRestrict_ι, Scheme.Hom.comp_apply, h1]
      rw [Scheme.Hom.comp_apply] at h2
      exact h2
    have hzp : P.blowupToBase z ≠ p := hz_eq ▸ hqp
    refine ⟨z, ⟨(blowupTransform_away_from_point_stalk hp r hzp).1.mpr ?_, hzp⟩, hz_eq⟩
    rwa [hz_eq]

private noncomputable def supportColengthMultiset {X : Scheme.{u}} (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite) : Multiset ℕ :=
  hfin.toFinset.val.map fun p ↦
    (Module.length (X.presheaf.stalk p) (X.presheaf.stalk p ⧸ I.stalkIdeal p)).toNat

private theorem finite_support_blowupTransform_step {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite)
    (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X)) {p : X} (hp : p ∈ I.support)
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    {r : ℕ} (hr : I ≤ vanishingIdeal ⟨closure {p}, isClosed_closure⟩ ^ r)
    (hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1)) :
    (((vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowupTransform I r).support :
      Set (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup).Finite := by
  let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
  have hover := blowupTransform_over_point_finite I hfin hclosed hdim hr hr'
  have hbij := blowupTransform_away_from_point_bij I (hclosed p hp) r
  have haway :
      {z : P.blowup | z ∈ (P.blowupTransform I r).support ∧ P.blowupToBase z ≠ p}.Finite :=
    ((hfin.sdiff (t := {p})).subset fun q hq ↦ by
      simpa only [← hbij.image_eq] using hq).of_finite_image hbij.injOn
  refine (hover.union haway).subset fun z hz ↦ ?_
  by_cases hzp : P.blowupToBase z = p
  · exact Or.inl ⟨hz, hzp⟩
  · exact Or.inr ⟨hz, hzp⟩

private theorem blowupTransform_step_points {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite)
    (hpts : ∀ q ∈ I.support, IsClosed ({q} : Set X) ∧ IsRegularLocalRing (X.presheaf.stalk q) ∧
      ringKrullDim (X.presheaf.stalk q) = 2)
    {p : X} (hp : p ∈ I.support) {r : ℕ}
    (hr : I ≤ vanishingIdeal ⟨closure {p}, isClosed_closure⟩ ^ r)
    (hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1)) :
    let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
    ∀ z ∈ (P.blowupTransform I r).support,
      IsClosed ({z} : Set P.blowup) ∧ IsRegularLocalRing (P.blowup.presheaf.stalk z) ∧
        ringKrullDim (P.blowup.presheaf.stalk z) = 2 := by
  intro P z hz
  have hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X) := fun q hq ↦ (hpts q hq).1
  have : IsRegularLocalRing (X.presheaf.stalk p) := (hpts p hp).2.1
  by_cases hzp : P.blowupToBase z = p
  · exact blowupTransform_over_point_stalk I hfin hclosed hp (hpts p hp).2.2 hr hr' z hz hzp
  · have hst := blowupTransform_away_from_point_stalk (I := I) (hclosed p hp) r hzp
    have hq := hpts (P.blowupToBase z) (hst.1.mp hz)
    exact ⟨hst.2.1 hq.1, hst.2.2.1 hq.2.1, hst.2.2.2.1.trans hq.2.2⟩

private theorem toNat_lt_of_lt_top {a b : ℕ∞} (hab : a < b) (hb : b < ⊤) : a.toNat < b.toNat := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hb.ne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hab.trans hb).ne
  rw [← hm, ← hn, ENat.toNat_natCast, ENat.toNat_natCast]
  exact_mod_cast (hn ▸ hm ▸ hab)

open Classical in
private theorem supportColengthMultiset_away_eq {X : Scheme.{u}} (I : X.IdealSheafData)
    (hfin : (I.support : Set X).Finite) {p : X} (hp_closed : IsClosed ({p} : Set X))
    (r : ℕ) (hfin' : (((vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowupTransform
      I r).support : Set
        (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup).Finite) :
    let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
    let I' := P.blowupTransform I r
    let ℓ : X → ℕ := fun q ↦
      (Module.length (X.presheaf.stalk q) (X.presheaf.stalk q ⧸ I.stalkIdeal q)).toNat
    let ℓ' : P.blowup → ℕ := fun z ↦
      (Module.length (P.blowup.presheaf.stalk z)
        (P.blowup.presheaf.stalk z ⧸ I'.stalkIdeal z)).toNat
    (hfin'.toFinset.filter (fun z ↦ P.blowupToBase z ≠ p)).val.map ℓ' =
      (hfin.toFinset.erase p).val.map ℓ := by
  intro P I' ℓ ℓ'
  have hbij := blowupTransform_away_from_point_bij I hp_closed r
  refine Multiset.ext.mpr fun a ↦ ?_
  simp only [Multiset.count_map, ← Finset.filter_val]
  refine Finset.card_bij (fun z _ ↦ P.blowupToBase z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe,
      Finset.mem_erase] at hz ⊢
    have hst := blowupTransform_away_from_point_stalk (I := I) hp_closed r hz.1.2
    refine ⟨⟨hz.1.2, hst.1.mp hz.1.1⟩, ?_⟩
    dsimp only [ℓ, ℓ'] at hz ⊢
    rw [hz.2, hst.2.2.2.2]
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hz₁ hz₂
    exact hbij.injOn hz₁.1 hz₂.1 heq
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_erase, Set.Finite.mem_toFinset,
      SetLike.mem_coe] at hq
    obtain ⟨z, hz, hzq⟩ := hbij.2.2 ⟨hq.1.2, hq.1.1⟩
    have hst := blowupTransform_away_from_point_stalk (I := I) hp_closed r hz.2
    refine ⟨z, ?_, hzq⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe]
    exact ⟨hz, by dsimp [ℓ, ℓ'] at hq ⊢; rw [hst.2.2.2.2, hzq, hq.2]⟩

private theorem supportColengthMultiset_lt_of_step {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hfin : (I.support : Set X).Finite)
    (hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X)) {p : X} (hp : p ∈ I.support)
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    {r : ℕ} (hr0 : r ≠ 0) (hr : I ≤ vanishingIdeal ⟨closure {p}, isClosed_closure⟩ ^ r)
    (hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1))
    (hfin' : (((vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowupTransform
      I r).support : Set
        (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup).Finite) :
    Multiset.IsDershowitzMannaLT
      (supportColengthMultiset
        ((vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowupTransform I r) hfin')
      (supportColengthMultiset I hfin) := by
  classical
  let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
  let I' := P.blowupTransform I r
  let ℓ : X → ℕ := fun q ↦
    (Module.length (X.presheaf.stalk q) (X.presheaf.stalk q ⧸ I.stalkIdeal q)).toNat
  let ℓ' : P.blowup → ℕ := fun z ↦
    (Module.length (P.blowup.presheaf.stalk z) (P.blowup.presheaf.stalk z ⧸ I'.stalkIdeal z)).toNat
  let s_over := hfin'.toFinset.filter (fun z ↦ P.blowupToBase z = p)
  let s_away := hfin'.toFinset.filter (fun z ↦ P.blowupToBase z ≠ p)
  have hsplit' : hfin'.toFinset.val = s_away.val + s_over.val := by
    rw [add_comm]
    exact (Multiset.filter_add_not (fun z ↦ P.blowupToBase z = p) hfin'.toFinset.val).symm
  have hsplit : hfin.toFinset.val = (hfin.toFinset.erase p).val + {p} := by
    conv_lhs => rw [← Finset.insert_erase (hfin.mem_toFinset.mpr hp)]
    rw [Finset.insert_val_of_notMem (Finset.notMem_erase p _), add_comm, Multiset.singleton_add]
  refine ⟨(hfin.toFinset.erase p).val.map ℓ, s_over.val.map ℓ', {ℓ p},
    Multiset.singleton_ne_zero _, ?_, ?_, fun y hy ↦ ?_⟩
  · change hfin'.toFinset.val.map ℓ' = (hfin.toFinset.erase p).val.map ℓ + s_over.val.map ℓ'
    rw [hsplit', Multiset.map_add, supportColengthMultiset_away_eq I hfin (hclosed p hp) r hfin']
  · change hfin.toFinset.val.map ℓ = (hfin.toFinset.erase p).val.map ℓ + {ℓ p}
    rw [hsplit, Multiset.map_add, Multiset.map_singleton]
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    simp only [Finset.mem_val, Finset.mem_filter, s_over, Set.Finite.mem_toFinset,
      SetLike.mem_coe] at hz
    refine ⟨ℓ p, Multiset.mem_singleton_self _, ?_⟩
    exact toNat_lt_of_lt_top
      (blowupTransform_over_point_length_lt I hfin hclosed hdim hr0 hr hr' z hz.1 hz.2)
      (length_quotient_stalkIdeal_lt_top I hfin hclosed)

private theorem principalize_of_supportColengthMultiset (M : Multiset ℕ)
    {X : Scheme.{u}} [IsLocallyNoetherian X] {I : X.IdealSheafData}
    (hfin : (I.support : Set X).Finite)
    (hpts : ∀ p ∈ I.support, IsClosed ({p} : Set X) ∧ IsRegularLocalRing (X.presheaf.stalk p) ∧
      ringKrullDim (X.presheaf.stalk p) = 2)
    (hM : supportColengthMultiset I hfin = M) :
    ∃ (n : ℕ) (Y : Scheme.{u}) (T : BlowupTower X n Y),
      BlowupTower.IsRegularPointTower X T ∧ (I.comap T.toBase).IsEffectiveCartier := by
  induction M using (Multiset.wellFounded_isDershowitzMannaLT (α := ℕ)).induction generalizing
      X I with
  | h M ih =>
    by_cases hne : (I.support : Set X).Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hclosed : ∀ q ∈ I.support, IsClosed ({q} : Set X) := fun q hq ↦ (hpts q hq).1
      have : IsRegularLocalRing (X.presheaf.stalk p) := (hpts p hp).2.1
      obtain ⟨r, hr0, hr, hr'⟩ := exists_order_stalkIdeal I hfin hclosed hp (hpts p hp).2.2
      let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
      let I' := P.blowupTransform I r
      have : IsLocallyNoetherian P.blowup := LocallyOfFiniteType.isLocallyNoetherian P.blowupToBase
      have hfin' := finite_support_blowupTransform_step I hfin hclosed hp (hpts p hp).2.2 hr hr'
      have hpts' := blowupTransform_step_points I hfin hpts hp hr hr'
      have hlt :=
        supportColengthMultiset_lt_of_step I hfin hclosed hp (hpts p hp).2.2 hr0 hr hr' hfin'
      obtain ⟨m, Z, T', hT', hcart'⟩ := ih _ (hM ▸ hlt) hfin' hpts' rfl
      let T := (BlowupTower.nil.snoc P).append T'
      refine ⟨1 + m, Z, T, BlowupTower.IsRegularPointTower.append
          (.snoc .nil p (hclosed p hp) inferInstance (hpts p hp).2.2) hT', ?_⟩
      have hcomap : I.comap T.toBase =
          ((P.comap P.blowupToBase).comap T'.toBase) ^ r * I'.comap T'.toBase := by
        rw [BlowupTower.toBase_append, BlowupTower.toBase_snoc, BlowupTower.toBase_nil,
          Category.comp_id, comap_comp, P.comap_blowupToBase_eq_pow_mul_blowupTransform hr,
          comap_mul, comap_pow]
      rw [hcomap]
      exact TauCeti.isEffectiveCartier_mul (TauCeti.isEffectiveCartier_pow
        (P.isEffectiveCartier_comap_blowupToBase.comap_blowupTower T') r) hcart'
    · rw [Set.not_nonempty_iff_eq_empty, ← TopologicalSpace.Closeds.coe_bot, SetLike.coe_set_eq,
        support_eq_bot_iff] at hne
      refine ⟨0, X, .nil, .nil, ?_⟩
      simp [hne, BlowupTower.toBase_nil]

/-- **Principalization of ideal sheaves supported at finitely many closed regular surface points.**
Given a locally Noetherian scheme `X` and an ideal sheaf `I` supported at finitely many closed
points whose local rings are regular of dimension two, there is a finite tower of closed regular
point blowups `T : BlowupTower X n Y` such that `I.comap T.toBase` is an effective Cartier
divisor. -/
theorem exists_isRegularPointTower_isEffectiveCartier_comap_of_finite_support
    {X : Scheme.{u}} [IsLocallyNoetherian X] {I : X.IdealSheafData}
    (hfin : (I.support : Set X).Finite)
    (hpts : ∀ p ∈ I.support, IsClosed ({p} : Set X) ∧ IsRegularLocalRing (X.presheaf.stalk p) ∧
      ringKrullDim (X.presheaf.stalk p) = 2) :
    ∃ (n : ℕ) (Y : Scheme.{u}) (T : BlowupTower X n Y),
      BlowupTower.IsRegularPointTower X T ∧ (I.comap T.toBase).IsEffectiveCartier :=
  principalize_of_supportColengthMultiset _ hfin hpts rfl

end FiniteSupport

section Global

/-- **Principalization of nonzero ideal sheaves on regular surfaces.** Let `X` be a regular
Noetherian integral scheme of dimension at most two and `I ≠ ⊥` a nonzero ideal sheaf on `X`.
Then there is a finite tower of closed regular point blowups `T : BlowupTower X n Y` such that the
inverse image `I.comap T.toBase` is an effective Cartier divisor. -/
theorem exists_isRegularPointTower_isEffectiveCartier_comap
    {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsRegular X]
    (hX : topologicalKrullDim X ≤ 2) {I : X.IdealSheafData} (hI : I ≠ ⊥) :
    ∃ (n : ℕ) (Y : Scheme.{u}) (T : BlowupTower X n Y),
      BlowupTower.IsRegularPointTower X T ∧ (I.comap T.toBase).IsEffectiveCartier := by
  obtain ⟨D, J, hD, rfl, hcodim⟩ := exists_isEffectiveCartier_mul_eq hI
  have hpts : ∀ p ∈ J.support, IsClosed ({p} : Set X) ∧ IsRegularLocalRing (X.presheaf.stalk p) ∧
      ringKrullDim (X.presheaf.stalk p) = 2 := by
    intro p hp
    have hco : Order.coheight p = 2 := le_antisymm
      (WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim p).trans hX))
      (hcodim p hp)
    have hclosed : IsClosed ({p} : Set X) :=
      TauCeti.isClosed_singleton_of_forall_coheight_le_of_coheight_eq
        (fun y ↦ WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim y).trans hX)) hco
    have hdim : ringKrullDim (X.presheaf.stalk p) = 2 := by
      rw [ringKrullDim_stalk_eq_coheight, hco]
      norm_num
    exact ⟨hclosed, inferInstance, hdim⟩
  have hfin : (J.support : Set X).Finite :=
    J.support.isClosed.finite_of_subset_closedPoints fun p hp ↦ (hpts p hp).1
  obtain ⟨n, Y, T, hT, hJ⟩ := exists_isRegularPointTower_isEffectiveCartier_comap_of_finite_support
    hfin hpts
  refine ⟨n, Y, T, hT, ?_⟩
  rw [comap_mul]
  exact TauCeti.isEffectiveCartier_mul (hD.comap_blowupTower T) hJ

/-- **Domination of blowups of regular surfaces by point blowup towers.** Let `X` be a regular
Noetherian integral scheme of dimension at most two and `I ≠ ⊥` a nonzero ideal sheaf on `X`.
Then there is a finite tower of closed regular point blowups `T : BlowupTower X n Y` whose total
projection factors through the blowup `I.blowupToBase : Bl_I X ⟶ X`. -/
theorem exists_isRegularPointTower_factor_blowup
    {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsRegular X]
    (hX : topologicalKrullDim X ≤ 2) {I : X.IdealSheafData} (hI : I ≠ ⊥) :
    ∃ (n : ℕ) (Y : Scheme.{u}) (T : BlowupTower X n Y) (h : Y ⟶ I.blowup),
      BlowupTower.IsRegularPointTower X T ∧ h ≫ I.blowupToBase = T.toBase := by
  obtain ⟨n, Y, T, hT, hcart⟩ := exists_isRegularPointTower_isEffectiveCartier_comap hX hI
  exact ⟨n, Y, T, I.blowupLift T.toBase hcart, hT, I.blowupLift_blowupToBase T.toBase hcart⟩

end Global

end AlgebraicGeometry.Scheme.IdealSheafData

