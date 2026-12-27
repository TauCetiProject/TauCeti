/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Twisted.AddBasepoint
public import TauCeti.LowDimTopology.Heegaard.Twisted.CoefficientChange
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# The derived change of coefficients after adding a basepoint

Adding a basepoint to a Heegaard diagram `H` in a region that already contains one
(`TauCeti.HeegaardRegionSystem.addBasepoint`) creates one new periodic domain, the class
`C_α - C_β` of the sphere around the new basepoint
(`TauCeti.HeegaardRegionSystem.addBasepointPeriodicDomainsEquiv`). The raw hat complex of the new
diagram is `CF̂(H) ⊗ W`, where `W` is spanned by the two new intersection points `p` and `q` and
has zero differential
(`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv_comp_hatDifferential`).
Its twisted homology is the twisted homology of `H`, with `t = t^{C_α - C_β}` acting as `1`
(`TauCeti.HeegaardRegionSystem.addBasepointTwistedHomologyEquiv`). When `H` has no periodic
domains, setting `t = 1` in the twisted homology therefore misses half of the hat homology. This
file shows that `Tor` accounts for exactly that half, as the derived change of coefficients along
the non-flat augmentation predicts.

Suppose that `H` has no periodic domains, as for a singly pointed diagram of a rational homology
sphere. Then the periodic domains of the new diagram are the multiples of `C_α - C_β`
(`TauCeti.HeegaardRegionSystem.zmultiples_addBasepointPeriodicDomainsEquiv_zero_one_eq_top_iff`),
its group ring is `R = 𝔽₂[t, t⁻¹]`, and the Bockstein triangle of
`TauCeti.LowDimTopology.Heegaard.Twisted.CoefficientChange` relates its twisted homology `HF_tw`
to its hat homology `HF̂`. Since `1 + t` annihilates `HF_tw`, the triangle is a short exact
sequence

`0 → HF_tw --(t ↦ 1)--> HF̂ --δ--> HF_tw → 0`

(`homologyMap_augmentationChainMap_addBasepoint_injective` and
`twistedHatBockstein_addBasepoint_surjective`), whose last term is
`Tor₁^R(HF_tw, R ⧸ (1 + t))` (`TauCeti.HeegaardRegionSystem.addBasepointTwistedTorOneIso` and
`addBasepointTwistedTorOneIso_toLinearEquiv_twistedHatTorOneMap`). Without periodic domains the
twisted homology of `H` is its hat homology
(`homologyMap_augmentationChainMap_bijective_of_periodicDomains_eq_bot`), so both ends of the
sequence are `HF̂(H)`. The two maps are explicit:

* the reduction `t ↦ 1` of the twisted class corresponding to the class of a twisted cycle `z` of
  `H` is the hat class of the reduction of `z` placed at the new point `q`
  (`homologyMap_augmentationChainMap_addBasepointTwistedHomologyEquiv_symm`);
* the Bockstein of the hat class of a cycle `c` corresponds to the hat class of the component of `c`
  at the new point `p`
  (`homologyMap_augmentationChainMap_addBasepointTwistedHomologyEquiv_twistedHatBockstein`).

So the reduced twisted homology is the copy `HF̂(H) ⊗ q` of the raw splitting, and the extra copy
`HF̂(H) ⊗ p`, which the underived substitution `t = 1` misses, is the `Tor₁` term. For the
twice-pointed diagram of `S³` this is the computation `HF_tw = R ⧸ (1 + t) = 𝔽₂`, `HF̂ = 𝔽₂²` and
`Tor₁^R(R ⧸ (1 + t), 𝔽₂) = 𝔽₂`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.addBasepointTwistedTorOneIso`: `Tor₁` of the twisted homology after
  adding a basepoint, against `R ⧸ (1 + t)`, is the twisted homology itself.

## Main results

* `twistedHatBockstein_addBasepoint_surjective` and
  `homologyMap_augmentationChainMap_addBasepoint_injective`: without periodic domains in the
  original diagram, the Bockstein triangle is a short exact sequence.
* `addBasepointTwistedTorOneIso_toLinearEquiv_twistedHatTorOneMap`: the map to `Tor₁` is the
  Bockstein map.
* `homologyMap_augmentationChainMap_addBasepointTwistedHomologyEquiv_symm` and
  `homologyMap_augmentationChainMap_addBasepointTwistedHomologyEquiv_twistedHatBockstein`: the
  reduction is the inclusion at `q` and the Bockstein map is the projection to `p`.

All of these are in the namespace `TauCeti.HeegaardRegionSystem`.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §9
  (twisted coefficients for diagrams with several basepoints).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §8 (Floer homology with twisted
  coefficients, including coefficients in a module over the group ring).
-/

public section

open MonoidAlgebra

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

section General

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {r₀ : Region}

/-! ### The Bockstein triangle is a short exact sequence -/

section Homology

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}
  {r : H.ReferenceDomains} (hr₀ : r₀ ∈ Set.range H.basepoint)
  (h₀ : ∀ x y E, H.IsDomainBetween x y E → (∀ z, E (H.basepoint z) = 0) → 0 ≤ E →
    H.maslovIndex χ x y E = 0 → E = 0)
  (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0)
  (hper : H.periodicDomains = ⊥)

include hr₀ h₀ hd hper

/-- **The Bockstein map after adding a basepoint is onto.** If the original diagram has no
periodic domains, every class of the twisted homology of the diagram with an added basepoint is
killed by `1 + t`, so it is the Bockstein of a hat class. -/
theorem twistedHatBockstein_addBasepoint_surjective :
    Function.Surjective (twistedHatBockstein
      (zmultiples_addBasepointPeriodicDomainsEquiv_zero_one_eq_top_iff.mpr hper)
      (H.addBasepointPeriodicDomainsEquiv_zero_one_ne_zero r₀)
      (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd)) := fun z =>
  (exact_twistedHatBockstein_smul _ _ _ z).mp
    (H.addBasepoint_one_add_single_smul_eq_zero hr₀ h₀ hd z)

/-- **The reduction `t ↦ 1` after adding a basepoint is injective on homology.** If the original
diagram has no periodic domains, a twisted class of the diagram with an added basepoint which
reduces to zero in the hat homology is a multiple of `1 + t`, hence zero. -/
theorem homologyMap_augmentationChainMap_addBasepoint_injective :
    Function.Injective (LinearMap.homologyMap (H.addBasepoint r₀).augmentationChainMap
      (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd)
      (hatDifferential_comp_self_eq_zero_of_twisted
        (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd))
      augmentationChainMap_comp_twistedHatDifferential) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨w, rfl⟩ := (exact_smul_homologyMap_augmentationChainMap
    (zmultiples_addBasepointPeriodicDomainsEquiv_zero_one_eq_top_iff.mpr hper)
    (H.addBasepointPeriodicDomainsEquiv_zero_one_ne_zero r₀) _ z).mp hz
  exact H.addBasepoint_one_add_single_smul_eq_zero hr₀ h₀ hd w

end Homology

/-! ### The explicit maps -/

section Explicit

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}
  {r : H.ReferenceDomains} (hr₀ : r₀ ∈ Set.range H.basepoint)
  (h₀ : ∀ x y E, H.IsDomainBetween x y E → (∀ z, E (H.basepoint z) = 0) → 0 ≤ E →
    H.maslovIndex χ x y E = 0 → E = 0)
  (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0)
  (hper : H.periodicDomains = ⊥)

include hr₀ h₀ hd

omit hd in
/-- A chain of the diagram with an added basepoint which vanishes at the generators `(x, 0)` and
has coefficients pushed forward from a twisted cycle of the original diagram at the generators
`(x, 1)` is a twisted cycle. -/
private theorem addBasepointChainProdEquiv_symm_zero_mem_ker
    {z : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)}
    (hz : z ∈ LinearMap.ker (H.twistedHatDifferential r χ)) :
    (H.addBasepointChainProdEquiv r₀).symm (0, z.mapRange (H.addBasepointTwistedRingHom r₀)
      (map_zero _)) ∈ LinearMap.ker
        ((H.addBasepoint r₀).twistedHatDifferential (r.addBasepoint hr₀)
          (addBasepointEuler χ r₀)) := by
  rw [LinearMap.mem_ker]
  refine H.ext_addBasepointGenerator r₀ (fun y => ?_) (fun y => ?_)
  · simp [twistedHatDifferential_addBasepoint_apply H hr₀ y (h₀ · y)]
  · simp only [twistedHatDifferential_addBasepoint_apply H hr₀ y (h₀ · y),
      addBasepointChainProdEquiv_symm_apply_one, addBasepointChainProdEquiv_symm_apply_zero,
      Finsupp.mapRange_apply, ← map_mul, ← map_sum, ← twistedHatDifferential_apply_eq_sum,
      LinearMap.mem_ker.mp hz]
    simp

/-- **The reduction `t ↦ 1` lands at the new point `q`.** The twisted class of the diagram with an
added basepoint corresponding to the class of a twisted cycle `z` of the original diagram
(`TauCeti.HeegaardRegionSystem.addBasepointTwistedHomologyEquiv`) reduces, along `t ↦ 1`, to the
hat class of the reduction of `z` placed at the generators `(x, 1)`. -/
theorem homologyMap_augmentationChainMap_addBasepointTwistedHomologyEquiv_symm
    {z : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)}
    (hz : z ∈ LinearMap.ker (H.twistedHatDifferential r χ)) :
    LinearMap.homologyMap (H.addBasepoint r₀).augmentationChainMap
        (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd)
        (hatDifferential_comp_self_eq_zero_of_twisted
          (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd))
        augmentationChainMap_comp_twistedHatDifferential
        ((H.addBasepointTwistedHomologyEquiv hr₀ h₀ hd).symm
          ((H.twistedHatDifferential r χ).homologyπ hd ⟨z, hz⟩)) =
      ((H.addBasepoint r₀).hatDifferential (addBasepointEuler χ r₀)).homologyπ
        (hatDifferential_comp_self_eq_zero_of_twisted
          (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd))
        ⟨(H.addBasepointChainProdEquiv r₀).symm (0, H.augmentationChainMap z),
          (H.mem_ker_hatDifferential_addBasepoint_iff r₀ hr₀).mpr ⟨by simp, by
            simpa using LinearMap.map_mem_ker_of_comp_eq _
              augmentationChainMap_comp_twistedHatDifferential hz⟩⟩ := by
  have hz' := addBasepointChainProdEquiv_symm_zero_mem_ker hr₀ h₀ hz
  have hsymm : (H.addBasepointTwistedHomologyEquiv hr₀ h₀ hd).symm
      ((H.twistedHatDifferential r χ).homologyπ hd ⟨z, hz⟩) =
        ((H.addBasepoint r₀).twistedHatDifferential (r.addBasepoint hr₀)
          (addBasepointEuler χ r₀)).homologyπ _ ⟨_, hz'⟩ := by
    rw [AddEquiv.symm_apply_eq, LinearMap.homologyπ_apply, LinearMap.homologyπ_apply,
      addBasepointTwistedHomologyEquiv_mk]
    congr 2
    ext y
    simp
  rw [hsymm, LinearMap.homologyMap_homologyπ]
  congr 2
  refine H.ext_addBasepointGenerator r₀ (fun y => ?_) (fun y => ?_) <;>
  simp

omit hr₀ h₀ hd in
include hper in
/-- Without periodic domains, the twisted coefficients of the original diagram, pushed into the
group ring of the diagram with an added basepoint, annihilate every `𝔽₂`-cycle of the hat
differential. -/
private theorem sum_algebraMap_mul_addBasepointTwistedRingHom_eq_zero
    {w : H.Generator →₀ ZMod 2}
    (hw : w ∈ LinearMap.ker (H.hatDifferential χ)) (y : H.Generator) :
    ∑ x, algebraMap (ZMod 2)
        (MonoidAlgebra (ZMod 2) (Multiplicative (H.addBasepoint r₀).periodicDomains)) (w x) *
      H.addBasepointTwistedRingHom r₀ (H.twistedHatCoefficient r χ x y) = 0 := by
  have hι (a : ZMod 2) : algebraMap (ZMod 2)
      (MonoidAlgebra (ZMod 2) (Multiplicative (H.addBasepoint r₀).periodicDomains)) a =
        H.addBasepointTwistedRingHom r₀ (algebraMap (ZMod 2) _ a) :=
    RingHom.congr_fun (RingHom.ext_zmod _
      ((H.addBasepointTwistedRingHom r₀).comp (algebraMap (ZMod 2) _))) a
  have h := congr($(twistedHatDifferential_mapRange_algebraMap_of_periodicDomains_eq_bot
    (r := r) (χ := χ) hper w) y)
  rw [twistedHatDifferential_apply_eq_sum, LinearMap.mem_ker.mp hw] at h
  simp_rw [hι, ← map_mul, ← map_sum]
  simpa using congrArg (H.addBasepointTwistedRingHom r₀) h

include hper in
/-- **The Bockstein map reads the component at the new point `p`.** If the original diagram has no
periodic domains, the Bockstein of the hat class of a cycle `c` of the diagram with an added
basepoint corresponds, under `TauCeti.HeegaardRegionSystem.addBasepointTwistedHomologyEquiv` and
the identification of the twisted with the hat homology of the original diagram
(`homologyMap_augmentationChainMap_bijective_of_periodicDomains_eq_bot`), to the hat class of the
component of `c` at the generators `(x, 0)`. -/
theorem homologyMap_augmentationChainMap_addBasepointTwistedHomologyEquiv_twistedHatBockstein
    {c : (H.addBasepoint r₀).Generator →₀ ZMod 2}
    (hc : c ∈ LinearMap.ker ((H.addBasepoint r₀).hatDifferential (addBasepointEuler χ r₀))) :
    LinearMap.homologyMap H.augmentationChainMap hd
        (hatDifferential_comp_self_eq_zero_of_twisted hd)
        augmentationChainMap_comp_twistedHatDifferential
        (H.addBasepointTwistedHomologyEquiv hr₀ h₀ hd
          (twistedHatBockstein
            (zmultiples_addBasepointPeriodicDomainsEquiv_zero_one_eq_top_iff.mpr hper)
            (H.addBasepointPeriodicDomainsEquiv_zero_one_ne_zero r₀)
            (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd)
            (((H.addBasepoint r₀).hatDifferential (addBasepointEuler χ r₀)).homologyπ
              (hatDifferential_comp_self_eq_zero_of_twisted
                (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd)) ⟨c, hc⟩))) =
      (H.hatDifferential χ).homologyπ (hatDifferential_comp_self_eq_zero_of_twisted hd)
        ⟨(H.addBasepointChainProdEquiv r₀ c).1,
          ((H.mem_ker_hatDifferential_addBasepoint_iff r₀ hr₀).mp hc).1⟩ := by
  obtain ⟨hc₀, hc₁⟩ := (H.mem_ker_hatDifferential_addBasepoint_iff r₀ hr₀).mp hc
  have hP := H.addBasepointPeriodicDomainsEquiv_zero_one_ne_zero r₀
  -- The lift `b` of `c` to twisted chains has boundary `(1 + t) a`, where `a` is the lift of the
  -- component of `c` at the generators `(x, 0)`, placed at the generators `(x, 1)`.
  set b := c.mapRange (algebraMap (ZMod 2)
    (MonoidAlgebra (ZMod 2) (Multiplicative (H.addBasepoint r₀).periodicDomains))) (map_zero _)
  set a := (H.addBasepointChainProdEquiv r₀).symm (0, (H.addBasepointChainProdEquiv r₀ c).1.mapRange
    (algebraMap (ZMod 2)
      (MonoidAlgebra (ZMod 2) (Multiplicative (H.addBasepoint r₀).periodicDomains))) (map_zero _))
  have hab : (H.addBasepoint r₀).twistedHatDifferential (r.addBasepoint hr₀)
      (addBasepointEuler χ r₀) b =
        (1 + single (Multiplicative.ofAdd (H.addBasepointPeriodicDomainsEquiv r₀ (0, 1)))
          (1 : ZMod 2)) • a := by
    refine H.ext_addBasepointGenerator r₀ (fun y => ?_) (fun y => ?_)
    · simpa [b, a, twistedHatDifferential_addBasepoint_apply H hr₀ y (h₀ · y), coe_algebraMap]
        using sum_algebraMap_mul_addBasepointTwistedRingHom_eq_zero (r₀ := r₀) (r := r) hper hc₀ y
    · simpa [b, a, twistedHatDifferential_addBasepoint_apply H hr₀ y (h₀ · y), coe_algebraMap,
        mul_comm (1 + single (Multiplicative.ofAdd (H.addBasepointPeriodicDomainsEquiv r₀ (0, 1)))
          (1 : ZMod 2))]
        using sum_algebraMap_mul_addBasepointTwistedRingHom_eq_zero (r₀ := r₀) (r := r) hper hc₁ y
  have hb : (H.addBasepoint r₀).augmentationChainMap b = c := by
    ext g
    simp [b, coe_algebraMap]
  -- `a` is a cycle, since `(1 + t) ∂ a = ∂ ∂ b = 0` and `1 + t` is not a zero divisor.
  have ha : a ∈ LinearMap.ker ((H.addBasepoint r₀).twistedHatDifferential (r.addBasepoint hr₀)
      (addBasepointEuler χ r₀)) := by
    rw [LinearMap.mem_ker]
    refine (isSMulRegular_one_add_single (ofAdd_eq_one.not.mpr hP) (1 : ZMod 2)).finsupp ?_
    -- `IsSMulRegular.finsupp` leaves the beta-redex `(fun x => u • x) _ = (fun x => u • x) 0`.
    beta_reduce
    rw [smul_zero, ← map_smul, ← hab, ← LinearMap.comp_apply,
      H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd, LinearMap.zero_apply]
  have hc' : (⟨c, hc⟩ : LinearMap.ker ((H.addBasepoint r₀).hatDifferential
      (addBasepointEuler χ r₀))) = ⟨_, hb ▸ hc⟩ := Subtype.ext hb.symm
  rw [hc', twistedHatBockstein_homologyπ _ hP _ hab _ ha, LinearMap.homologyπ_apply,
    addBasepointTwistedHomologyEquiv_mk, LinearMap.homologyMap_mk, LinearMap.homologyπ_apply]
  congr 2
  ext y
  simp [a, coe_algebraMap]

end Explicit

end General

/-! ### The `Tor` term

Mathlib's `Tor` is defined for modules in the universe of the ring, so this section takes the
intersection points and the regions in one universe, as in
`TauCeti.HeegaardRegionSystem.twistedHatTorOneMap`. -/

section Tor

open CategoryTheory

variable {n : ℕ} {Point Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {r₀ : Region} [Fintype Point]
  [DecidableEq Region] [Fintype Region] {χ : Region → ℤ} {r : H.ReferenceDomains}
  (hr₀ : r₀ ∈ Set.range H.basepoint)
  (h₀ : ∀ x y E, H.IsDomainBetween x y E → (∀ z, E (H.basepoint z) = 0) → 0 ≤ E →
    H.maslovIndex χ x y E = 0 → E = 0)
  (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0)

/-- **`Tor₁` after adding a basepoint is the twisted homology.** The twisted homology `HF_tw` of the
diagram with an added basepoint is killed by `1 + t`, which is not a zero divisor of the group ring
`R` of its periodic domains, so `Tor₁^R(HF_tw, R ⧸ (1 + t))` is `HF_tw` itself
(`ModuleCat.torOneQuotientSpanSingletonIsoOfIsTorsionBy`). -/
noncomputable def addBasepointTwistedTorOneIso :
    ((Tor (ModuleCat.{v}
        (MonoidAlgebra (ZMod 2) (Multiplicative (H.addBasepoint r₀).periodicDomains))) 1).obj
        (ModuleCat.of _ (((H.addBasepoint r₀).twistedHatDifferential (r.addBasepoint hr₀)
          (addBasepointEuler χ r₀)).homology
          (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd)))).obj
        (ModuleCat.of _
          (MonoidAlgebra (ZMod 2) (Multiplicative (H.addBasepoint r₀).periodicDomains) ⧸
            Ideal.span {1 + single (Multiplicative.ofAdd
              (H.addBasepointPeriodicDomainsEquiv r₀ (0, 1))) (1 : ZMod 2)})) ≅
      ModuleCat.of _ (((H.addBasepoint r₀).twistedHatDifferential (r.addBasepoint hr₀)
          (addBasepointEuler χ r₀)).homology
          (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd)) :=
  ModuleCat.torOneQuotientSpanSingletonIsoOfIsTorsionBy
    (isSMulRegular_one_add_single
      (ofAdd_eq_one.not.mpr (H.addBasepointPeriodicDomainsEquiv_zero_one_ne_zero r₀)) 1)
    fun z => H.addBasepoint_one_add_single_smul_eq_zero hr₀ h₀ hd z

/-- The map of `TauCeti.HeegaardRegionSystem.addBasepointTwistedTorOneIso` is
`ModuleCat.torOneQuotientSpanSingletonIso`, from `Tor₁` to the `(1 + t)`-torsion of the twisted
homology, followed by the inclusion of that torsion, which is everything. -/
@[simp, reassoc]
theorem addBasepointTwistedTorOneIso_hom :
    (addBasepointTwistedTorOneIso hr₀ h₀ hd).hom =
      (ModuleCat.torOneQuotientSpanSingletonIso
          (isSMulRegular_one_add_single
            (ofAdd_eq_one.not.mpr (H.addBasepointPeriodicDomainsEquiv_zero_one_ne_zero r₀)) 1)
          _).hom ≫
        ModuleCat.ofHom (Submodule.torsionBy _ _ _).subtype :=
  ModuleCat.torOneQuotientSpanSingletonIsoOfIsTorsionBy_hom _ _

/-- **The map to `Tor₁` is the Bockstein map.** If the original diagram has no periodic domains,
then under `TauCeti.HeegaardRegionSystem.addBasepointTwistedTorOneIso` the map
`TauCeti.HeegaardRegionSystem.twistedHatTorOneMap` from the hat homology of the diagram with an
added basepoint to `Tor₁` is its Bockstein map. -/
@[simp]
theorem addBasepointTwistedTorOneIso_toLinearEquiv_twistedHatTorOneMap
    (hper : H.periodicDomains = ⊥)
    (x : ((H.addBasepoint r₀).hatDifferential (addBasepointEuler χ r₀)).homology
      (hatDifferential_comp_self_eq_zero_of_twisted
        (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd))) :
    (addBasepointTwistedTorOneIso hr₀ h₀ hd).toLinearEquiv
        (twistedHatTorOneMap
          (zmultiples_addBasepointPeriodicDomainsEquiv_zero_one_eq_top_iff.mpr hper)
          (H.addBasepointPeriodicDomainsEquiv_zero_one_ne_zero r₀)
          (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd) x) =
      twistedHatBockstein
        (zmultiples_addBasepointPeriodicDomainsEquiv_zero_one_eq_top_iff.mpr hper)
        (H.addBasepointPeriodicDomainsEquiv_zero_one_ne_zero r₀)
        (H.twistedHatDifferential_addBasepoint_comp_self_eq_zero hr₀ h₀ hd) x := by
  rw [← coe_torOneQuotientSpanSingletonIso_twistedHatTorOneMap, Iso.toLinearEquiv_apply,
    Iso.toLinearEquiv_apply, addBasepointTwistedTorOneIso_hom]
  simp

end Tor

end HeegaardRegionSystem

end TauCeti
