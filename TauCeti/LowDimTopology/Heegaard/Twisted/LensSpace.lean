/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram
public import TauCeti.LowDimTopology.Heegaard.Twisted.AddBasepoint.CoefficientChange
public import TauCeti.Algebra.Homology.SquareZero.Cone
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Exactness

/-!
# The twisted hat complex of a lens space with an added basepoint

The genus-one diagram of a lens space `L(p, q)` (`TauCeti.HeegaardRegionSystem.lensSpace`) has no
nonzero domain from a generator to itself avoiding the basepoint, and no domain between distinct
generators, so the Koszul comparison of
`TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_apply` applies. Its twisted hat
differential vanishes, and after adding a basepoint in the basepoint region the twisted hat
differential sends the generator `(x, 0)` to `(1 + t) (x, 1)` and `(x, 1)` to `0`
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_lensSpace_apply`). Its cycles are
the chains vanishing on the generators `(x, 0)`, since `1 + t` is not a zero divisor
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_lensSpace_eq_zero_iff`).

For `L(1, 1) = S³` this is the twice-pointed diagram of `S³`: the raw complex has two generators and
zero differential, while the twisted one is the injective multiplication by `1 + t` on the group
ring `R = 𝔽₂[t, t⁻¹]` of the single new periodic domain.

The twisted hat complex of the twice-pointed diagram is the mapping cone of multiplication by
`1 + t` on the twisted chains of the genus-one diagram
(`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv_comp_twistedHatDifferential_lensSpace`),
so its homology is a sum of copies of `R ⧸ (1 + t)`, one for each intersection point
(`TauCeti.HeegaardRegionSystem.addBasepointLensSpaceTwistedHomologyEquiv`). Since `1 + t` generates
the augmentation ideal, `R ⧸ (1 + t)` is `𝔽₂`, so the twisted homology has `𝔽₂`-rank `p`.

The lens space has no periodic domains, so the derived change of coefficients of
`TauCeti.LowDimTopology.Heegaard.Twisted.AddBasepoint.CoefficientChange` applies: the reduction
`t ↦ 1` is injective on the twisted homology of the twice-pointed diagram
(`TauCeti.HeegaardRegionSystem.homologyMap_augmentationChainMap_addBasepoint_lensSpace_injective`),
and the Bockstein map onto it is surjective
(`TauCeti.HeegaardRegionSystem.twistedHatBockstein_addBasepoint_lensSpace_surjective`). The ranks
of this short exact sequence are `p`, `2 p` and `p`: the twisted homology has rank `p`, the hat
homology has rank `2 p`
(`TauCeti.HeegaardRegionSystem.finrank_hatHomology_addBasepoint_lensSpace`), and the `Tor₁` term,
which accounts for the classes that the underived substitution `t = 1` misses, is again a sum of
`p` copies of `R ⧸ (1 + t)`, of rank `p`
(`TauCeti.HeegaardRegionSystem.finrank_torOne_addBasepoint_lensSpace`). For `S³` these are the
ranks `1`, `2` and `1` of `R ⧸ (1 + t)`, of `HF̂ ⊗ W` and of `Tor₁^R(R ⧸ (1 + t), R ⧸ (1 + t))`.

## Main results

* `TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_lensSpace_apply` and
  `TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_lensSpace_eq_zero_iff`: the
  twisted hat complex of the diagram of a lens space with an added basepoint.
* `TauCeti.HeegaardRegionSystem.twistedHatDifferential_lensSpace`: the twisted hat differential of
  the genus-one diagram vanishes.
* `TauCeti.HeegaardRegionSystem.twistedHatBockstein_addBasepoint_lensSpace_surjective` and
  `TauCeti.HeegaardRegionSystem.homologyMap_augmentationChainMap_addBasepoint_lensSpace_injective`:
  the Bockstein triangle of the twice-pointed diagram is a short exact sequence.
* `TauCeti.HeegaardRegionSystem.addBasepointLensSpaceTwistedHomologyEquiv`: the twisted homology of
  the twice-pointed diagram is a sum of copies of `R ⧸ (1 + t)`.
* `TauCeti.HeegaardRegionSystem.addBasepointLensSpaceTorOneEquiv`: the `Tor₁` term is again a sum
  of copies of `R ⧸ (1 + t)`.
* `TauCeti.HeegaardRegionSystem.finrank_homology_twistedHatDifferential_addBasepoint_lensSpace` and
  `TauCeti.HeegaardRegionSystem.finrank_torOne_addBasepoint_lensSpace`: the ranks `p` of the
  twisted homology and of the `Tor₁` term. The rank `2 p` of the hat homology is
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_addBasepoint_lensSpace`.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §10
  (twisted coefficients for diagrams with several basepoints).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §8 (Floer homology with twisted
  coefficients).
-/

public section

open MonoidAlgebra

namespace TauCeti

namespace HeegaardRegionSystem

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {s : ZMod p}
  (r : (lensSpace p q s).ReferenceDomains)

/-- **The twisted hat complex of a lens space with an added basepoint.** After adding a basepoint to
the genus-one diagram of `L(p, q)` in its basepoint region, the twisted hat differential sends a
chain `c` to the chain whose coefficient at `(y, 1)` is `(1 + t) c(y, 0)` and whose coefficient at
`(y, 0)` is zero: the direct sum over the generators of the Koszul complex of `1 + t`. For `p = 1`
this is the twice-pointed diagram of `S³`. -/
theorem twistedHatDifferential_addBasepoint_lensSpace_apply
    (c : ((lensSpace p q s).addBasepoint s).Generator →₀
      MonoidAlgebra (ZMod 2) (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains))
    (y : (lensSpace p q s).Generator) (k : Fin 2) :
    ((lensSpace p q s).addBasepoint s).twistedHatDifferential
        (r.addBasepoint mem_range_basepoint_lensSpace)
        (addBasepointEuler 1 s) c ((lensSpace p q s).addBasepointGenerator s y k) =
      if k = 1 then c ((lensSpace p q s).addBasepointGenerator s y 0) *
        (1 + single (Multiplicative.ofAdd
          ((lensSpace p q s).addBasepointPeriodicDomainsEquiv s (0, 1))) 1)
      else 0 := by
  rw [twistedHatDifferential_addBasepoint_apply _ _ y
    (eq_zero_of_isDomainBetween_of_maslovIndex_eq_zero_lensSpace 1 · y)]
  simp [twistedHatCoefficient_eq_zero_of_hatDomains_eq_empty (hatDomains_lensSpace _ _)]

/-- **The cycles of the twisted hat complex of a lens space with an added basepoint** are the
chains vanishing on the generators `(x, 0)`: the coefficient `1 + t` is not a zero divisor. -/
theorem twistedHatDifferential_addBasepoint_lensSpace_eq_zero_iff
    (c : ((lensSpace p q s).addBasepoint s).Generator →₀
      MonoidAlgebra (ZMod 2) (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains)) :
    ((lensSpace p q s).addBasepoint s).twistedHatDifferential
        (r.addBasepoint mem_range_basepoint_lensSpace)
        (addBasepointEuler 1 s) c = 0 ↔
      ∀ x, c ((lensSpace p q s).addBasepointGenerator s x 0) = 0 := by
  constructor
  · intro h x
    have := twistedHatDifferential_addBasepoint_lensSpace_apply r c x 1
    simp only [h, Finsupp.zero_apply, ite_true] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (one_add_single_ne_zero (by simp) _)
  · intro h
    ext g
    obtain ⟨⟨y, k⟩, rfl⟩ := ((lensSpace p q s).addBasepointGeneratorEquiv s).surjective g
    rw [addBasepointGeneratorEquiv_apply, twistedHatDifferential_addBasepoint_lensSpace_apply,
      h, zero_mul, ite_self, Finsupp.zero_apply]

/-- The twisted hat differential of the genus-one diagram of `L(p, q)` vanishes: no domain is
counted. -/
@[simp]
theorem twistedHatDifferential_lensSpace : (lensSpace p q s).twistedHatDifferential r 1 = 0 := by
  ext c x y
  simp [twistedHatDifferential_apply_eq_sum,
    twistedHatCoefficient_eq_zero_of_hatDomains_eq_empty (hatDomains_lensSpace _ _)]

/-- The twisted hat differential of the genus-one diagram of `L(p, q)` squares to zero, since it
vanishes. -/
theorem twistedHatDifferential_lensSpace_comp_self_eq_zero :
    (lensSpace p q s).twistedHatDifferential r 1 ∘ₗ (lensSpace p q s).twistedHatDifferential r 1 =
      0 := by
  simp

/-- The twisted hat differential of the twice-pointed diagram of `L(p, q)` squares to zero
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_comp_self_eq_zero`). -/
theorem twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero :
    ((lensSpace p q s).addBasepoint s).twistedHatDifferential
        (r.addBasepoint mem_range_basepoint_lensSpace) (addBasepointEuler 1 s) ∘ₗ
      ((lensSpace p q s).addBasepoint s).twistedHatDifferential
        (r.addBasepoint mem_range_basepoint_lensSpace) (addBasepointEuler 1 s) = 0 :=
  (lensSpace p q s).twistedHatDifferential_addBasepoint_comp_self_eq_zero
    mem_range_basepoint_lensSpace (eq_zero_of_isDomainBetween_of_maslovIndex_eq_zero_lensSpace 1)
    (twistedHatDifferential_lensSpace_comp_self_eq_zero r)

/-- **Every twisted class of the twice-pointed diagram of a lens space is the Bockstein of a hat
class.** After adding a basepoint to the genus-one diagram of `L(p, q)`, the Bockstein map from the
hat homology to the twisted homology is surjective
(`TauCeti.HeegaardRegionSystem.twistedHatBockstein_addBasepoint_surjective`). Under
`TauCeti.HeegaardRegionSystem.addBasepointTwistedTorOneIso` this Bockstein map is the map to `Tor₁`
(`TauCeti.HeegaardRegionSystem.addBasepointTwistedTorOneIso_toLinearEquiv_twistedHatTorOneMap`). -/
theorem twistedHatBockstein_addBasepoint_lensSpace_surjective :
    Function.Surjective (twistedHatBockstein
      (zmultiples_addBasepointPeriodicDomainsEquiv_zero_one_eq_top_iff.mpr
        periodicDomains_lensSpace)
      ((lensSpace p q s).addBasepointPeriodicDomainsEquiv_zero_one_ne_zero s)
      (twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero r)) :=
  twistedHatBockstein_addBasepoint_surjective mem_range_basepoint_lensSpace
    (eq_zero_of_isDomainBetween_of_maslovIndex_eq_zero_lensSpace 1)
    (twistedHatDifferential_lensSpace_comp_self_eq_zero r) periodicDomains_lensSpace

/-- **The reduction `t ↦ 1` is injective on the twisted homology of the twice-pointed diagram of a
lens space**
(`TauCeti.HeegaardRegionSystem.homologyMap_augmentationChainMap_addBasepoint_injective`): the
twisted homology embeds in the hat homology, as the classes at the generators `(x, 1)`
(`homologyMap_augmentationChainMap_addBasepointTwistedHomologyEquiv_symm`). -/
theorem homologyMap_augmentationChainMap_addBasepoint_lensSpace_injective :
    Function.Injective
      (LinearMap.homologyMap ((lensSpace p q s).addBasepoint s).augmentationChainMap
        (twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero r)
        (hatDifferential_comp_self_eq_zero_of_twisted
          (twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero r))
        augmentationChainMap_comp_twistedHatDifferential) :=
  homologyMap_augmentationChainMap_addBasepoint_injective mem_range_basepoint_lensSpace
    (eq_zero_of_isDomainBetween_of_maslovIndex_eq_zero_lensSpace 1)
    (twistedHatDifferential_lensSpace_comp_self_eq_zero r) periodicDomains_lensSpace

/-! ### The twisted homology of the twice-pointed diagram, and its `𝔽₂`-ranks -/

section Ranks

/-- **The twisted hat complex of a lens space with an added basepoint is a mapping cone.** Under the
splitting of a chain into its components at the generators `(x, 0)` and at the generators `(x, 1)`
(`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`), the twisted hat differential is the
cone `(m, n) ↦ (0, (1 + t) • m)` of multiplication by `1 + t` on the twisted chains of the
genus-one diagram, with zero differentials on both sides. -/
theorem addBasepointChainProdEquiv_comp_twistedHatDifferential_lensSpace :
    ((lensSpace p q s).addBasepointChainProdEquiv s).toLinearMap ∘ₗ
        ((lensSpace p q s).addBasepoint s).twistedHatDifferential
          (r.addBasepoint mem_range_basepoint_lensSpace) (addBasepointEuler 1 s) =
      LinearMap.mappingCone 0 0
          (DistribSMul.toLinearMap _ _ (1 + single (Multiplicative.ofAdd
            ((lensSpace p q s).addBasepointPeriodicDomainsEquiv s (0, 1))) 1 :
              MonoidAlgebra (ZMod 2)
                (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains))) ∘ₗ
        ((lensSpace p q s).addBasepointChainProdEquiv s).toLinearMap := by
  refine LinearMap.ext fun c => Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_)
  · simp [twistedHatDifferential_addBasepoint_lensSpace_apply]
  · simpa [twistedHatDifferential_addBasepoint_lensSpace_apply] using mul_comm _ _

/-- **The twisted homology of a lens space with an added basepoint.** After adding a basepoint to
the genus-one diagram of `L(p, q)` in its basepoint region, the twisted hat homology over the group
ring `R = 𝔽₂[t, t⁻¹]` of the new periodic domain is the direct sum, over the generators of the
genus-one diagram, of copies of `R ⧸ (1 + t)`: multiplication by `1 + t` is injective, so the
complex has no homology at the generators `(x, 0)`, and its cokernel is `R ⧸ (1 + t)` at each
generator `(x, 1)`. For `S³ = L(1, 1)` this is the single copy `R ⧸ (1 + t)`. The construction
follows the one of `TauCeti.HeegaardRegionSystem.circleTimesSphereTwistedHomologyEquiv` for the
genus-one diagram of `S¹ × S²`. -/
noncomputable def addBasepointLensSpaceTwistedHomologyEquiv :
    (((lensSpace p q s).addBasepoint s).twistedHatDifferential
        (r.addBasepoint mem_range_basepoint_lensSpace) (addBasepointEuler 1 s)).homology
        (twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero r) ≃ₗ[
      MonoidAlgebra (ZMod 2) (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains)]
      ((lensSpace p q s).Generator →₀
        MonoidAlgebra (ZMod 2) (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains) ⧸
          Ideal.span {1 + single (Multiplicative.ofAdd
            ((lensSpace p q s).addBasepointPeriodicDomainsEquiv s (0, 1))) (1 : ZMod 2)}) :=
  ((lensSpace p q s).addBasepointChainProdEquiv s).homologyEquiv _
      (LinearMap.mappingCone_zero_zero_comp_self _)
      (addBasepointChainProdEquiv_comp_twistedHatDifferential_lensSpace r) ≪≫ₗ
    LinearMap.mappingConeZeroZeroHomologyEquiv _ ≪≫ₗ
    LinearEquiv.prodCongr
      (LinearEquiv.ofEq _ ⊥ (LinearMap.ker_eq_bot.mpr fun _ _ h =>
        (isSMulRegular_one_add_single (ofAdd_eq_one.not.mpr
          ((lensSpace p q s).addBasepointPeriodicDomainsEquiv_zero_one_ne_zero s)) 1).finsupp h))
      (Submodule.quotEquivOfEq _ _ (by
          rw [Submodule.ideal_span_singleton_smul, Submodule.pointwise_smul_def,
            LinearMap.range_eq_map]) ≪≫ₗ
        (TensorProduct.tensorQuotEquivQuotSMul _ _).symm ≪≫ₗ
        TensorProduct.finsuppScalarLeft _ _ _) ≪≫ₗ
    LinearEquiv.uniqueProd

/-- The class of a twisted cycle `c` goes to the classes modulo `1 + t` of its coefficients at the
generators `(x, 1)`. -/
@[simp]
theorem addBasepointLensSpaceTwistedHomologyEquiv_mk
    (c : LinearMap.ker (((lensSpace p q s).addBasepoint s).twistedHatDifferential
      (r.addBasepoint mem_range_basepoint_lensSpace) (addBasepointEuler 1 s)))
    (x : (lensSpace p q s).Generator) :
    addBasepointLensSpaceTwistedHomologyEquiv r (Submodule.Quotient.mk c) x =
      Ideal.Quotient.mk _
        ((c : ((lensSpace p q s).addBasepoint s).Generator →₀ MonoidAlgebra (ZMod 2)
          (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains))
            ((lensSpace p q s).addBasepointGenerator s x 1)) := by
  simp [addBasepointLensSpaceTwistedHomologyEquiv, ← Algebra.algebraMap_eq_smul_one]

/-- **The `𝔽₂`-rank of the twisted homology of a lens space with an added basepoint** is `p`, the
number of generators of the genus-one diagram of `L(p, q)`: the twisted homology is a sum of `p`
copies of `R ⧸ (1 + t) = 𝔽₂` (`addBasepointLensSpaceTwistedHomologyEquiv`). For `S³ = L(1, 1)` with
two basepoints it is `1`, half the rank `2` of the hat homology
(`TauCeti.HeegaardRegionSystem.finrank_hatHomology_addBasepoint_lensSpace`). -/
theorem finrank_homology_twistedHatDifferential_addBasepoint_lensSpace :
    Module.finrank (ZMod 2)
      ((((lensSpace p q s).addBasepoint s).twistedHatDifferential
        (r.addBasepoint mem_range_basepoint_lensSpace) (addBasepointEuler 1 s)).homology
        (twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero r)) = p := by
  rw [((addBasepointLensSpaceTwistedHomologyEquiv r).restrictScalars (ZMod 2)).finrank_eq,
    Module.finrank_finsupp,
    MonoidAlgebra.finrank_quotient_span_one_add_single_of_zmultiples_eq_top _
      (zmultiples_addBasepointPeriodicDomainsEquiv_zero_one_eq_top_iff.mpr
        periodicDomains_lensSpace), mul_one,
    ← Fintype.card_of_bijective (lensSpaceGenerator_bijective (p := p) (q := q) (r := s)),
    ZMod.card]

/-- **`Tor₁` of the twisted homology of a lens space with an added basepoint.** The `Tor₁` term
`Tor₁^R(HF_tw, R ⧸ (1 + t))` of the derived change of coefficients `t ↦ 1`
(`TauCeti.HeegaardRegionSystem.addBasepointTwistedTorOneIso`) is again a sum of copies of
`R ⧸ (1 + t)`, one for each generator of the genus-one diagram of `L(p, q)`. Each copy is `𝔽₂`
(`MonoidAlgebra.finrank_quotient_span_one_add_single_of_zmultiples_eq_top`), so
these `p` dimensions (`TauCeti.HeegaardRegionSystem.finrank_torOne_addBasepoint_lensSpace`) are the
half of the hat homology, of rank `2 p`
(`TauCeti.HeegaardRegionSystem.finrank_hatHomology_addBasepoint_lensSpace`), which the reduction of
the twisted homology misses. For `S³` this is
`Tor₁^R(R ⧸ (1 + t), R ⧸ (1 + t)) = 𝔽₂`. -/
noncomputable def addBasepointLensSpaceTorOneEquiv :
    ((CategoryTheory.Tor (ModuleCat.{0} (MonoidAlgebra (ZMod 2)
        (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains))) 1).obj
        (ModuleCat.of _ ((((lensSpace p q s).addBasepoint s).twistedHatDifferential
          (r.addBasepoint mem_range_basepoint_lensSpace) (addBasepointEuler 1 s)).homology
          (twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero r)))).obj
        (ModuleCat.of _
          (MonoidAlgebra (ZMod 2)
              (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains) ⧸
            Ideal.span {1 + single (Multiplicative.ofAdd
              ((lensSpace p q s).addBasepointPeriodicDomainsEquiv s (0, 1))) (1 : ZMod 2)})) ≃ₗ[
      MonoidAlgebra (ZMod 2) (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains)]
      ((lensSpace p q s).Generator →₀
        MonoidAlgebra (ZMod 2) (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains) ⧸
          Ideal.span {1 + single (Multiplicative.ofAdd
            ((lensSpace p q s).addBasepointPeriodicDomainsEquiv s (0, 1))) (1 : ZMod 2)}) :=
  (addBasepointTwistedTorOneIso mem_range_basepoint_lensSpace
      (eq_zero_of_isDomainBetween_of_maslovIndex_eq_zero_lensSpace 1)
      (twistedHatDifferential_lensSpace_comp_self_eq_zero r)).toLinearEquiv ≪≫ₗ
    addBasepointLensSpaceTwistedHomologyEquiv r

/-- The identification of `Tor₁` is `TauCeti.HeegaardRegionSystem.addBasepointTwistedTorOneIso`
followed by `TauCeti.HeegaardRegionSystem.addBasepointLensSpaceTwistedHomologyEquiv`. -/
@[simp]
theorem addBasepointLensSpaceTorOneEquiv_apply (x) :
    addBasepointLensSpaceTorOneEquiv r x =
      addBasepointLensSpaceTwistedHomologyEquiv r
        ((addBasepointTwistedTorOneIso mem_range_basepoint_lensSpace
          (eq_zero_of_isDomainBetween_of_maslovIndex_eq_zero_lensSpace 1)
          (twistedHatDifferential_lensSpace_comp_self_eq_zero r)).hom x) :=
  (rfl)

/-- **The `𝔽₂`-rank of `Tor₁` for a lens space with an added basepoint** is `p`, the number of
generators of the genus-one diagram of `L(p, q)`: the `Tor₁` term of the derived change of
coefficients `t ↦ 1` is a sum of `p` copies of `R ⧸ (1 + t) = 𝔽₂`
(`TauCeti.HeegaardRegionSystem.addBasepointLensSpaceTorOneEquiv`). Its `𝔽₂`-structure is the
restriction of scalars along `𝔽₂ → R`. For `S³ = L(1, 1)` with two basepoints it is `1`. -/
theorem finrank_torOne_addBasepoint_lensSpace :
    Module.finrank (ZMod 2)
      ((ModuleCat.restrictScalars (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2)
        (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains)))).obj
        (((CategoryTheory.Tor (ModuleCat.{0} (MonoidAlgebra (ZMod 2)
          (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains))) 1).obj
          (ModuleCat.of _ ((((lensSpace p q s).addBasepoint s).twistedHatDifferential
            (r.addBasepoint mem_range_basepoint_lensSpace) (addBasepointEuler 1 s)).homology
            (twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero r)))).obj
          (ModuleCat.of _
            (MonoidAlgebra (ZMod 2)
                (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains) ⧸
              Ideal.span {1 + single (Multiplicative.ofAdd
                ((lensSpace p q s).addBasepointPeriodicDomainsEquiv s (0, 1))) (1 : ZMod 2)})))) =
      p := by
  rw [LinearEquiv.finrank_eq (M := (ModuleCat.restrictScalars (algebraMap (ZMod 2) _)).obj _)
    { (addBasepointLensSpaceTorOneEquiv r).toAddEquiv with
      map_smul' c x := (map_smul (addBasepointLensSpaceTorOneEquiv r) (algebraMap (ZMod 2) _ c)
        x).trans (algebraMap_smul _ c _) },
    ← ((addBasepointLensSpaceTwistedHomologyEquiv r).restrictScalars (ZMod 2)).finrank_eq,
    finrank_homology_twistedHatDifferential_addBasepoint_lensSpace]

end Ranks

end HeegaardRegionSystem

end TauCeti
