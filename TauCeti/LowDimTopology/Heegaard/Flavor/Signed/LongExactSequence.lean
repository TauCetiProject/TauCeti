/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Triangle
public import TauCeti.Algebra.Homology.SquareZero.Bockstein
public import TauCeti.Algebra.Homology.SquareZero.Localization
public import TauCeti.Algebra.Module.LocalizedModule.Away.Cokernel
public import TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Basic
import Mathlib.RingTheory.Localization.BaseChange

/-!
# The integral long exact sequences relating `HF̂`, `HF⁻`, `HF^∞` and `HF⁺`

For signs `ε(x, y, D) ∈ ℤˣ` on domains, standing for an orientation system, the signed minus,
infinity and plus differentials of a Heegaard diagram
(`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Basic`) and the signed hat differential
(`TauCeti.HeegaardRegionSystem.signedHatDifferential`) are the integral Heegaard Floer
differentials. When the signed minus differential squares to zero, they define the integral
homologies `HF⁻`, `HF^∞` and `HF⁺`, modules over `ℤ[X]` in which `X` acts as `U`
(`TauCeti.HeegaardRegionSystem.signedMinusHomology`,
`TauCeti.HeegaardRegionSystem.signedInfinityHomology`,
`TauCeti.HeegaardRegionSystem.signedPlusHomology`), and, when the counts are finite, the integral
hat homology `HF̂` (`TauCeti.HeegaardRegionSystem.signedHatHomology`). This file proves that they
are related by the three long exact sequences of Ozsváth and Szabó, over `ℤ`. Since the modules are
not graded here, each closes up into an exact triangle:

* `HF⁻ --U--> HF⁻ → HF̂ → HF⁻ --U--> HF⁻`, from `0 → CF⁻ --U--> CF⁻ → CF̂ → 0`. The map
  `TauCeti.HeegaardRegionSystem.signedMinusToHat` sets `U = 0`, and the connecting map is the
  Bockstein map `TauCeti.HeegaardRegionSystem.signedHatToMinus`: the class of the reduction of `b`
  modulo `U`, where `∂⁻ b = U a`, goes to the class of `a`.
* `HF̂ → HF⁺ --U--> HF⁺ → HF̂ → HF⁺`, from `0 → CF̂ → CF⁺ --U--> CF⁺ → 0`. The map
  `TauCeti.HeegaardRegionSystem.signedHatToPlusHomology` sends the class of `x` to the class of
  `U⁻¹ x`, and the connecting map `TauCeti.HeegaardRegionSystem.signedPlusToHat` sends the class of
  `U b`, where `∂⁺ b` is the class of `U⁻¹ a`, to the class of `a`.
* `HF⁻ → HF^∞ → HF⁺ → HF⁻ → HF^∞`, from `0 → CF⁻ → CF^∞ → CF⁺ → 0`. The connecting map
  `TauCeti.HeegaardRegionSystem.signedPlusToMinus` sends the class of the image of `b` in `CF⁺`,
  where `∂^∞ b` has polynomial coefficients, to the class of `∂^∞ b` in `HF⁻`. Since `HF^∞` is the
  localization of `HF⁻` at the powers of `U`
  (`TauCeti.HeegaardRegionSystem.isLocalizedModule_signedMinusToInfinity`), its image is the
  `U`-power torsion of `HF⁻` (`TauCeti.HeegaardRegionSystem.mem_range_signedPlusToMinus_iff`).

The three short exact sequences of chain modules are the instances for the signed differentials
of the coefficient-free short exact sequences of
`TauCeti.LowDimTopology.Heegaard.Flavor.ExactSequence`, and the connecting maps are the generic
ones of `TauCeti.Algebra.Homology.SquareZero.Bockstein`. In the sequence through `HF̂` and `HF⁻`,
`signedMinusToHat` is semilinear along the constant coefficient `ℤ[X] → ℤ`. In the sequence through
`HF̂` and `HF⁺`, the inclusion of `CF̂` is only `ℤ`-linear, so it is taken on `CF⁺` regarded as an
abelian group, whose homology is `HF⁺` again (`LinearMap.homologyRestrictScalarsEquiv`). As a
consequence of either triangle, `HF̂` vanishes exactly when `U` acts bijectively on `HF⁻`, and
exactly when it acts bijectively on `HF⁺` (`Function.Exact.subsingleton_iff_bijective_smul`).

The same sequences with coefficients in `ZMod 2` are
`TauCeti.LowDimTopology.Heegaard.Flavor.LongExactSequence`. As there, these are homologies of
counts of domains: `∂ ∘ ∂ = 0` for the signed minus differential is a hypothesis, and so is the
finiteness of the counts for the sequences through `HF̂`, which makes the signed hat differential
the reduction of the signed minus differential modulo `U`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.signedMinusHomology`,
  `TauCeti.HeegaardRegionSystem.signedInfinityHomology`,
  `TauCeti.HeegaardRegionSystem.signedPlusHomology` and
  `TauCeti.HeegaardRegionSystem.signedHatHomology`: the integral homologies.
* `TauCeti.HeegaardRegionSystem.signedMinusToInfinity` and
  `TauCeti.HeegaardRegionSystem.signedInfinityToPlus`: the maps `HF⁻ → HF^∞ → HF⁺`.
* `TauCeti.HeegaardRegionSystem.signedMinusToHat`: the map `HF⁻ → HF̂` setting `U = 0`.
* `TauCeti.HeegaardRegionSystem.signedHatToMinus`: the Bockstein map `HF̂ → HF⁻`.
* `TauCeti.HeegaardRegionSystem.signedHatToPlusHomology`: the map `HF̂ → HF⁺`.
* `TauCeti.HeegaardRegionSystem.signedPlusToHat`: the connecting map `HF⁺ → HF̂`.
* `TauCeti.HeegaardRegionSystem.signedPlusToMinus`: the connecting map `HF⁺ → HF⁻`.

## Main results

* `TauCeti.HeegaardRegionSystem.exact_X_smul_signedMinusToHat`,
  `TauCeti.HeegaardRegionSystem.exact_signedMinusToHat_signedHatToMinus` and
  `TauCeti.HeegaardRegionSystem.exact_signedHatToMinus_X_smul`: the exact triangle of `HF⁻` and
  `HF̂`.
* `TauCeti.HeegaardRegionSystem.exact_signedHatToPlusHomology_X_smul`,
  `TauCeti.HeegaardRegionSystem.exact_X_smul_signedPlusToHat` and
  `TauCeti.HeegaardRegionSystem.exact_signedPlusToHat_signedHatToPlusHomology`: the exact triangle
  of `HF̂` and `HF⁺`.
* `TauCeti.HeegaardRegionSystem.exact_signedMinusToInfinity_signedInfinityToPlus`,
  `TauCeti.HeegaardRegionSystem.exact_signedInfinityToPlus_signedPlusToMinus` and
  `TauCeti.HeegaardRegionSystem.exact_signedPlusToMinus_signedMinusToInfinity`: the exact triangle
  of `HF⁻`, `HF^∞` and `HF⁺`.
* `TauCeti.HeegaardRegionSystem.signedMinusToHat_surjective_iff`: `HF⁻ → HF̂` is onto exactly when
  `HF⁻` has no `U`-torsion.
* `subsingleton_signedHatHomology_iff_bijective_X_smul_signedMinusHomology` and
  `subsingleton_signedHatHomology_iff_bijective_X_smul_signedPlusHomology`, in the namespace
  `TauCeti.HeegaardRegionSystem`: `HF̂` vanishes exactly when `U` is bijective on `HF⁻`, and exactly
  when it is bijective on `HF⁺`.
* `TauCeti.HeegaardRegionSystem.mem_range_signedPlusToMinus_iff`: the image of `HF⁺ → HF⁻` is the
  `U`-power torsion of `HF⁻`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems)
  and §4.1 (the long exact sequences relating `HF̂`, `HF⁻`, `HF^∞` and `HF⁺`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ} {χ : Region → ℤ}

/-! ### The maps of the short exact sequences are chain maps -/

section ChainMaps

variable (H ε χ) in
/-- The inclusion `CF⁻ → CF^∞` of the chains with polynomial coefficients is a chain map: it
intertwines the signed minus differential with the signed infinity differential. -/
theorem mapRange_linearMap_comp_signedMinusDifferential :
    Finsupp.mapRange.linearMap (Algebra.linearMap ℤ[X] ℤ[T;T⁻¹]) ∘ₗ
        H.signedMinusDifferential ε χ =
      (H.signedInfinityDifferential ε χ).restrictScalars ℤ[X] ∘ₗ
        Finsupp.mapRange.linearMap (Algebra.linearMap ℤ[X] ℤ[T;T⁻¹]) := by
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply,
    coe_algebraLinearMap_eq_toLaurent, LinearMap.restrictScalars_apply,
    signedInfinityDifferential_mapRange_toLaurent]

variable (H ε χ) in
/-- The quotient map `CF^∞ → CF⁺` is a chain map: it intertwines the signed infinity differential
with the signed plus differential. -/
theorem mkQ_comp_signedInfinityDifferential :
    (H.minusLattice ℤ).mkQ ∘ₗ (H.signedInfinityDifferential ε χ).restrictScalars ℤ[X] =
      H.signedPlusDifferential ε χ ∘ₗ (H.minusLattice ℤ).mkQ :=
  LinearMap.ext fun c => (signedPlusDifferential_mk c).symm

/-- When the signed minus differential squares to zero, so does the signed infinity differential
viewed as a `ℤ[X]`-linear map. -/
theorem restrictScalars_signedInfinityDifferential_comp_self_eq_zero
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) :
    (H.signedInfinityDifferential ε χ).restrictScalars ℤ[X] ∘ₗ
        (H.signedInfinityDifferential ε χ).restrictScalars ℤ[X] = 0 := by
  rw [← LinearMap.restrictScalars_comp, signedInfinityDifferential_comp_self_eq_zero_iff.mpr h,
    LinearMap.restrictScalars_zero]

/-- When the signed minus differential squares to zero, so does the signed plus differential viewed
as a `ℤ`-linear map. -/
theorem restrictScalars_signedPlusDifferential_comp_self_eq_zero
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) :
    (H.signedPlusDifferential ε χ).restrictScalars ℤ ∘ₗ
        (H.signedPlusDifferential ε χ).restrictScalars ℤ = 0 := by
  rw [← LinearMap.restrictScalars_comp, signedPlusDifferential_comp_self_eq_zero h,
    LinearMap.restrictScalars_zero]

/-- **The inclusion of `CF̂` into `CF⁺` intertwines the signed differentials.** When the counts are
finite, the signed plus differential of the class of `U⁻¹ x` is the class of `U⁻¹` times the signed
hat differential of `x`. -/
theorem signedPlusDifferential_hatToPlus (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
    (c : H.Generator →₀ ℤ) :
    H.signedPlusDifferential ε χ (H.hatToPlus c) = H.hatToPlus (H.signedHatDifferential ε χ c) :=
  apply_hatToPlus signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
    (mapRange_constantCoeff_signedMinusDifferential hfin) c

/-- The inclusion of `CF̂` into `CF⁺` is a chain map for the signed differentials, as a composition
of `ℤ`-linear maps. -/
theorem hatToPlus_comp_signedHatDifferential (hfin : ∀ x y, (H.minusDomains χ x y).Finite) :
    H.hatToPlus ∘ₗ H.signedHatDifferential ε χ =
      (H.signedPlusDifferential ε χ).restrictScalars ℤ ∘ₗ H.hatToPlus :=
  LinearMap.ext fun c => (signedPlusDifferential_hatToPlus hfin c).symm

/-- Setting `U = 0` is a chain map from `CF⁻` to `CF̂` for the signed differentials when the counts
are finite, as a composition of semilinear maps. -/
theorem reduceU_comp_signedMinusDifferential (hfin : ∀ x y, (H.minusDomains χ x y).Finite) :
    H.reduceU ∘ₛₗ H.signedMinusDifferential ε χ = H.signedHatDifferential ε χ ∘ₛₗ H.reduceU :=
  LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, reduceU_apply, reduceU_apply]
    exact mapRange_constantCoeff_signedMinusDifferential hfin c

/-- Multiplication by `U` on `CF⁺` is a chain map for the signed plus differential, as a semilinear
map from `CF⁺` regarded as an abelian group. -/
theorem plusXSMul_comp_signedPlusDifferential :
    H.plusXSMul ∘ₛₗ (H.signedPlusDifferential ε χ).restrictScalars ℤ =
      H.signedPlusDifferential ε χ ∘ₛₗ H.plusXSMul :=
  LinearMap.ext fun y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, plusXSMul_apply, plusXSMul_apply,
      LinearMap.restrictScalars_apply, map_smul]

end ChainMaps

/-! ### The integral homologies -/

section Homology

variable (H ε χ) in
/-- The integral `HF⁻`: the homology of the signed minus differential, a module over `ℤ[X]` in
which `X` acts as `U`. -/
abbrev signedMinusHomology
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) : Type _ :=
  (H.signedMinusDifferential ε χ).homology h

variable (H ε χ) in
/-- The integral `HF^∞`: the homology of the signed infinity differential, as a module over `ℤ[X]`
in which `X` acts as `U`. -/
abbrev signedInfinityHomology
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) : Type _ :=
  ((H.signedInfinityDifferential ε χ).restrictScalars ℤ[X]).homology
    (restrictScalars_signedInfinityDifferential_comp_self_eq_zero h)

variable (H ε χ) in
/-- The integral `HF⁺`: the homology of the signed plus differential on `CF⁺ = CF^∞ ⧸ CF⁻`, a
module over `ℤ[X]` in which `X` acts as `U`. -/
abbrev signedPlusHomology
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) : Type _ :=
  (H.signedPlusDifferential ε χ).homology (signedPlusDifferential_comp_self_eq_zero h)

variable (H ε χ) in
/-- The integral `HF̂`: the homology of the signed hat differential, an abelian group. -/
abbrev signedHatHomology
    (hd : H.signedHatDifferential ε χ ∘ₗ H.signedHatDifferential ε χ = 0) : Type _ :=
  (H.signedHatDifferential ε χ).homology hd

variable (H) in
/-- The map `HF⁻ → HF^∞` on integral homology induced by the inclusion of `CF⁻` into `CF^∞`. -/
noncomputable def signedMinusToInfinity
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) :
    H.signedMinusHomology ε χ h →ₗ[ℤ[X]] H.signedInfinityHomology ε χ h :=
  LinearMap.homologyMap _ h (restrictScalars_signedInfinityDifferential_comp_self_eq_zero h)
    (H.mapRange_linearMap_comp_signedMinusDifferential ε χ)

variable (H) in
/-- The map `HF^∞ → HF⁺` on integral homology induced by the quotient map from `CF^∞` to
`CF⁺ = CF^∞ ⧸ CF⁻`. -/
noncomputable def signedInfinityToPlus
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) :
    H.signedInfinityHomology ε χ h →ₗ[ℤ[X]] H.signedPlusHomology ε χ h :=
  LinearMap.homologyMap _ (restrictScalars_signedInfinityDifferential_comp_self_eq_zero h)
    (signedPlusDifferential_comp_self_eq_zero h) (H.mkQ_comp_signedInfinityDifferential ε χ)

variable (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0)

/-- `HF⁻ → HF^∞` sends the class of a cycle to the class of the same chain with Laurent
coefficients. -/
@[simp]
theorem signedMinusToInfinity_mk (z : LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedMinusToInfinity h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨Finsupp.mapRange.linearMap
        (Algebra.linearMap ℤ[X] ℤ[T;T⁻¹]) z,
        LinearMap.map_mem_ker_of_comp_eq _ (H.mapRange_linearMap_comp_signedMinusDifferential ε χ)
          z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- `HF^∞ → HF⁺` sends the class of a cycle to the class of its image in `CF⁺`. -/
@[simp]
theorem signedInfinityToPlus_mk
    (z : LinearMap.ker ((H.signedInfinityDifferential ε χ).restrictScalars ℤ[X])) :
    H.signedInfinityToPlus h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (z : H.Generator →₀ ℤ[T;T⁻¹]),
        LinearMap.map_mem_ker_of_comp_eq _ (H.mkQ_comp_signedInfinityDifferential ε χ)
          z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- **`HF^∞` is the localization of `HF⁻` at the powers of `U`**, over `ℤ`: the inclusion of `CF⁻`
into `CF^∞` is the localization of `CF⁻` at the powers of `U = X`, and homology commutes with
localization. -/
theorem isLocalizedModule_signedMinusToInfinity :
    IsLocalizedModule (Submonoid.powers (X : ℤ[X])) (H.signedMinusToInfinity h) :=
  LinearMap.isLocalizedModule_homologyMap _ _ _ _ _

/-- **The kernel of `HF⁻ → HF^∞` is the `U`-power torsion of the integral `HF⁻`.** -/
theorem signedMinusToInfinity_eq_zero_iff (a : H.signedMinusHomology ε χ h) :
    H.signedMinusToInfinity h a = 0 ↔ ∃ k : ℕ, (X : ℤ[X]) ^ k • a = 0 := by
  have := isLocalizedModule_signedMinusToInfinity h
  rw [IsLocalizedModule.eq_zero_iff (Submonoid.powers X)]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨_, k, rfl⟩, hk⟩

end Homology

variable (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
  (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0)

/-! ### `HF⁻ --U--> HF⁻ → HF̂ → HF⁻` -/

section MinusHat

variable (H) in
/-- The map `HF⁻ → HF̂` on integral homology induced by setting `U = 0`. It is semilinear along the
constant coefficient `ℤ[X] → ℤ`. -/
noncomputable def signedMinusToHat :
    H.signedMinusHomology ε χ h →ₛₗ[(constantCoeff : ℤ[X] →+* ℤ)]
      H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h) :=
  LinearMap.homologyMap H.reduceU h _ (reduceU_comp_signedMinusDifferential hfin)

/-- `HF⁻ → HF̂` sends the class of a cycle `c` to the class of its reduction modulo `U`. -/
theorem signedMinusToHat_homologyπ {c : H.Generator →₀ ℤ[X]}
    (hc : c ∈ LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedMinusToHat hfin h ((H.signedMinusDifferential ε χ).homologyπ h ⟨c, hc⟩) =
      (H.signedHatDifferential ε χ).homologyπ _ ⟨H.reduceU c,
        LinearMap.map_mem_ker_of_comp_eq _ (reduceU_comp_signedMinusDifferential hfin) hc⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ hc

variable (H) in
/-- The **integral Bockstein map** `HF̂ → HF⁻`, the connecting map of
`0 → CF⁻ --U--> CF⁻ → CF̂ → 0` over `ℤ`: the class of the reduction of `b` modulo `U`, where
`∂⁻ b = U a`, goes to the class of `a` (`TauCeti.HeegaardRegionSystem.signedHatToMinus_homologyπ`).
-/
noncomputable def signedHatToMinus :
    H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h) →ₗ[ℤ]
      H.signedMinusHomology ε χ h :=
  (LinearMap.bockstein h (signedHatDifferential_comp_self_eq_zero hfin h)
    isRegular_X.left.isSMulRegular.finsupp reduceU_surjective exact_X_smul_reduceU
    (reduceU_comp_signedMinusDifferential hfin)).toIntLinearMap

/-- **The integral Bockstein map on classes.** If `∂⁻ b = U a` for a cycle `a`, the Bockstein map
sends the class of the reduction of `b` modulo `U` to the class of `a`. -/
theorem signedHatToMinus_homologyπ {a b : H.Generator →₀ ℤ[X]}
    (hab : H.signedMinusDifferential ε χ b = (X : ℤ[X]) • a)
    (hb : H.reduceU b ∈ LinearMap.ker (H.signedHatDifferential ε χ))
    (ha : a ∈ LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedHatToMinus hfin h ((H.signedHatDifferential ε χ).homologyπ _ ⟨H.reduceU b, hb⟩) =
      (H.signedMinusDifferential ε χ).homologyπ h ⟨a, ha⟩ :=
  LinearMap.bockstein_homologyπ (π := H.reduceU (R := ℤ)) _ _ _ _ _ _ hab hb ha

/-- **Exactness at the source of `HF⁻ → HF̂`.** A class of the integral `HF⁻` vanishes in `HF̂`
exactly when it is divisible by `U`. -/
theorem exact_X_smul_signedMinusToHat :
    Function.Exact (fun a : H.signedMinusHomology ε χ h => (X : ℤ[X]) • a)
      (H.signedMinusToHat hfin h) :=
  LinearMap.exact_smul_homologyMap h _ isRegular_X.left.isSMulRegular.finsupp
    reduceU_surjective exact_X_smul_reduceU _

/-- **Exactness at `HF̂`.** A class of the integral `HF̂` comes from `HF⁻` exactly when its
Bockstein vanishes. -/
theorem exact_signedMinusToHat_signedHatToMinus :
    Function.Exact (H.signedMinusToHat hfin h) (H.signedHatToMinus hfin h) :=
  LinearMap.exact_homologyMap_bockstein h _ isRegular_X.left.isSMulRegular.finsupp
    reduceU_surjective exact_X_smul_reduceU _

/-- **Exactness at the target of the Bockstein map.** The Bocksteins are exactly the classes of the
integral `HF⁻` killed by `U`. -/
theorem exact_signedHatToMinus_X_smul :
    Function.Exact (H.signedHatToMinus hfin h)
      (fun a : H.signedMinusHomology ε χ h => (X : ℤ[X]) • a) :=
  LinearMap.exact_bockstein_smul h _ isRegular_X.left.isSMulRegular.finsupp
    reduceU_surjective exact_X_smul_reduceU _

/-- **The integral `HF̂` vanishes exactly when `U` acts bijectively on the integral `HF⁻`.** -/
theorem subsingleton_signedHatHomology_iff_bijective_X_smul_signedMinusHomology :
    Subsingleton (H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h)) ↔
      Function.Bijective fun a : H.signedMinusHomology ε χ h => (X : ℤ[X]) • a :=
  (exact_X_smul_signedMinusToHat hfin h).subsingleton_iff_bijective_smul
    (exact_signedMinusToHat_signedHatToMinus hfin h) (exact_signedHatToMinus_X_smul hfin h)

/-- **`HF⁻ → HF̂` is onto exactly when the integral `HF⁻` has no `U`-torsion**: by exactness, the
Bockstein map vanishes exactly when `U` is injective on `HF⁻`. -/
theorem signedMinusToHat_surjective_iff :
    Function.Surjective (H.signedMinusToHat hfin h) ↔
      IsSMulRegular (H.signedMinusHomology ε χ h) (X : ℤ[X]) :=
  LinearMap.homologyMap_surjective_iff_isSMulRegular h _ isRegular_X.left.isSMulRegular.finsupp
    reduceU_surjective exact_X_smul_reduceU _

end MinusHat

/-! ### `HF̂ → HF⁺ --U--> HF⁺ → HF̂` -/

section HatPlus

variable (H) in
/-- The map `HF̂ → HF⁺` on integral homology induced by the inclusion
`TauCeti.HeegaardRegionSystem.hatToPlus` of `CF̂` into `CF⁺` as the kernel of `U`: the class of `x`
goes to the class of `U⁻¹ x`. -/
noncomputable def signedHatToPlusHomology :
    H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h) →ₗ[ℤ]
      H.signedPlusHomology ε χ h :=
  ((H.signedPlusDifferential ε χ).homologyRestrictScalarsEquiv ℤ
      (signedPlusDifferential_comp_self_eq_zero h)).toLinearMap ∘ₗ
    LinearMap.homologyMap H.hatToPlus _ (restrictScalars_signedPlusDifferential_comp_self_eq_zero h)
      (hatToPlus_comp_signedHatDifferential hfin)

/-- `HF̂ → HF⁺` sends the class of a cycle `c` to the class of `hatToPlus c`. -/
theorem signedHatToPlusHomology_homologyπ {c : H.Generator →₀ ℤ}
    (hc : c ∈ LinearMap.ker (H.signedHatDifferential ε χ)) :
    H.signedHatToPlusHomology hfin h ((H.signedHatDifferential ε χ).homologyπ _ ⟨c, hc⟩) =
      (H.signedPlusDifferential ε χ).homologyπ (signedPlusDifferential_comp_self_eq_zero h)
        ⟨H.hatToPlus c,
          LinearMap.map_mem_ker_of_comp_eq _ (hatToPlus_comp_signedHatDifferential hfin) hc⟩ := by
  rw [LinearMap.homologyπ_apply, LinearMap.homologyπ_apply, signedHatToPlusHomology,
    LinearMap.comp_apply, LinearMap.homologyMap_mk, LinearEquiv.coe_toLinearMap,
    LinearMap.homologyRestrictScalarsEquiv_mk]

/-- On the homology of `CF⁺` regarded as an abelian group, the map induced by `U` is `U` acting on
the integral `HF⁺`. -/
private theorem homologyMap_plusXSMul_signed
    (x : ((H.signedPlusDifferential ε χ).restrictScalars ℤ).homology
      (restrictScalars_signedPlusDifferential_comp_self_eq_zero h)) :
    LinearMap.homologyMap H.plusXSMul _ (signedPlusDifferential_comp_self_eq_zero h)
        plusXSMul_comp_signedPlusDifferential x =
      (X : ℤ[X]) • (H.signedPlusDifferential ε χ).homologyRestrictScalarsEquiv ℤ
        (signedPlusDifferential_comp_self_eq_zero h) x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.homologyMap_mk, LinearMap.homologyRestrictScalarsEquiv_mk,
    ← Submodule.Quotient.mk_smul]
  exact congrArg _ (Subtype.ext (by simp [plusXSMul_apply]))

variable (H) in
/-- The connecting map `HF⁺ → HF̂` of `0 → CF̂ → CF⁺ --U--> CF⁺ → 0` over `ℤ`: the class of `U b`,
where `∂⁺ b = hatToPlus a`, goes to the class of `a`
(`TauCeti.HeegaardRegionSystem.signedPlusToHat_homologyπ`). -/
noncomputable def signedPlusToHat :
    H.signedPlusHomology ε χ h →ₗ[ℤ]
      H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h) :=
  (LinearMap.homologyδ (signedHatDifferential_comp_self_eq_zero hfin h)
    (restrictScalars_signedPlusDifferential_comp_self_eq_zero h)
    (signedPlusDifferential_comp_self_eq_zero h) (hatToPlus_comp_signedHatDifferential hfin)
    hatToPlus_injective plusXSMul_surjective exact_hatToPlus_plusXSMul
    plusXSMul_comp_signedPlusDifferential).toIntLinearMap

/-- **The connecting map `HF⁺ → HF̂` on classes.** If `∂⁺ b = hatToPlus a` for a cycle `a` of `CF̂`,
the connecting map sends the class of `U b` to the class of `a`. -/
theorem signedPlusToHat_homologyπ {a : H.Generator →₀ ℤ}
    {b : (H.Generator →₀ ℤ[T;T⁻¹]) ⧸ H.minusLattice ℤ}
    (hab : H.signedPlusDifferential ε χ b = H.hatToPlus a)
    (hb : H.plusXSMul b ∈ LinearMap.ker (H.signedPlusDifferential ε χ))
    (ha : a ∈ LinearMap.ker (H.signedHatDifferential ε χ)) :
    H.signedPlusToHat hfin h ((H.signedPlusDifferential ε χ).homologyπ _ ⟨H.plusXSMul b, hb⟩) =
      (H.signedHatDifferential ε χ).homologyπ _ ⟨a, ha⟩ :=
  LinearMap.homologyδ_homologyπ (π := H.plusXSMul (R := ℤ)) _ _ _ _ _ _ _ _ hab hb ha

/-- **Exactness at the source of `U` on `HF⁺`.** A class of the integral `HF⁺` is killed by `U`
exactly when it comes from `HF̂`. -/
theorem exact_signedHatToPlusHomology_X_smul :
    Function.Exact (H.signedHatToPlusHomology hfin h)
      (fun y : H.signedPlusHomology ε χ h => (X : ℤ[X]) • y) := by
  set E := (H.signedPlusDifferential ε χ).homologyRestrictScalarsEquiv ℤ
    (signedPlusDifferential_comp_self_eq_zero h)
  have hE := LinearMap.exact_homologyMap_homologyMap
    (signedHatDifferential_comp_self_eq_zero hfin h)
    (restrictScalars_signedPlusDifferential_comp_self_eq_zero h)
    (signedPlusDifferential_comp_self_eq_zero h) (hatToPlus_comp_signedHatDifferential hfin)
    hatToPlus_injective plusXSMul_surjective exact_hatToPlus_plusXSMul
    (plusXSMul_comp_signedPlusDifferential (ε := ε) (χ := χ))
  intro y
  obtain ⟨y, rfl⟩ := E.surjective y
  dsimp only
  rw [← homologyMap_plusXSMul_signed h, hE y]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, by
    rw [signedHatToPlusHomology, LinearMap.comp_apply, hc, LinearEquiv.coe_toLinearMap]⟩,
    fun ⟨c, hc⟩ => ⟨c, E.injective hc⟩⟩

/-- **Exactness at the target of `U` on `HF⁺`.** A class of the integral `HF⁺` is divisible by `U`
exactly when its image under the connecting map vanishes. -/
theorem exact_X_smul_signedPlusToHat :
    Function.Exact (fun y : H.signedPlusHomology ε χ h => (X : ℤ[X]) • y)
      (H.signedPlusToHat hfin h) := by
  set E := (H.signedPlusDifferential ε χ).homologyRestrictScalarsEquiv ℤ
    (signedPlusDifferential_comp_self_eq_zero h)
  have hδ := LinearMap.exact_homologyMap_homologyδ
    (signedHatDifferential_comp_self_eq_zero hfin h)
    (restrictScalars_signedPlusDifferential_comp_self_eq_zero h)
    (signedPlusDifferential_comp_self_eq_zero h) (hatToPlus_comp_signedHatDifferential hfin)
    hatToPlus_injective plusXSMul_surjective exact_hatToPlus_plusXSMul
    (plusXSMul_comp_signedPlusDifferential (ε := ε) (χ := χ))
  intro y
  refine (hδ y).trans ⟨fun ⟨x, hx⟩ => ⟨E x, ?_⟩, fun ⟨x, hx⟩ => ⟨E.symm x, ?_⟩⟩
  · rw [← hx, homologyMap_plusXSMul_signed h]
  · rw [homologyMap_plusXSMul_signed h, LinearEquiv.apply_symm_apply]
    exact hx

/-- **Exactness at `HF̂`.** A class of the integral `HF̂` vanishes in `HF⁺` exactly when it is the
image of the connecting map `HF⁺ → HF̂`. -/
theorem exact_signedPlusToHat_signedHatToPlusHomology :
    Function.Exact (H.signedPlusToHat hfin h) (H.signedHatToPlusHomology hfin h) := by
  have hδ := LinearMap.exact_homologyδ_homologyMap
    (signedHatDifferential_comp_self_eq_zero hfin h)
    (restrictScalars_signedPlusDifferential_comp_self_eq_zero h)
    (signedPlusDifferential_comp_self_eq_zero h) (hatToPlus_comp_signedHatDifferential hfin)
    hatToPlus_injective plusXSMul_surjective exact_hatToPlus_plusXSMul
    (plusXSMul_comp_signedPlusDifferential (ε := ε) (χ := χ))
  intro x
  rw [signedHatToPlusHomology, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff]
  exact hδ x

/-- **The integral `HF̂` vanishes exactly when `U` acts bijectively on the integral `HF⁺`.** -/
theorem subsingleton_signedHatHomology_iff_bijective_X_smul_signedPlusHomology :
    Subsingleton (H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h)) ↔
      Function.Bijective fun y : H.signedPlusHomology ε χ h => (X : ℤ[X]) • y :=
  (exact_X_smul_signedPlusToHat hfin h).subsingleton_iff_bijective_smul
    (exact_signedPlusToHat_signedHatToPlusHomology hfin h)
    (exact_signedHatToPlusHomology_X_smul hfin h)

end HatPlus

/-! ### `HF⁻ → HF^∞ → HF⁺ → HF⁻` -/

section MinusPlus

/-- **Exactness at `HF^∞`.** A class of the integral `HF^∞` vanishes in `HF⁺` exactly when it comes
from `HF⁻`. -/
theorem exact_signedMinusToInfinity_signedInfinityToPlus :
    Function.Exact (H.signedMinusToInfinity h) (H.signedInfinityToPlus h) := by
  -- The additive maps underlying the signed infinity differential and its restriction of scalars
  -- agree.
  have hd : ((H.signedInfinityDifferential ε χ).restrictScalars ℤ[X]).toAddMonoidHom =
      (H.signedInfinityDifferential ε χ).toAddMonoidHom :=
    AddMonoidHom.ext fun c => by simp
  refine LinearMap.exact_homologyMap_of_isShortExactDifferential _ _ _ _ _ _ _ ?_
  rw [Finsupp.mapRange.linearMap_toAddMonoidHom, algebraLinearMap_toAddMonoidHom, hd]
  exact isShortExactDifferential_mapRange_toLaurent_mkQ
    signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk h

variable (H) in
/-- The connecting map `HF⁺ → HF⁻` of `0 → CF⁻ → CF^∞ → CF⁺ → 0` over `ℤ`: the class of the image
of `b` in `CF⁺`, where `∂^∞ b` is a chain `a` with polynomial coefficients, goes to the class of
`a` (`TauCeti.HeegaardRegionSystem.signedPlusToMinus_homologyπ`). -/
noncomputable def signedPlusToMinus :
    H.signedPlusHomology ε χ h →ₗ[ℤ[X]] H.signedMinusHomology ε χ h where
  toAddHom := (LinearMap.homologyδ h
    (restrictScalars_signedInfinityDifferential_comp_self_eq_zero h)
    (signedPlusDifferential_comp_self_eq_zero h)
    (H.mapRange_linearMap_comp_signedMinusDifferential ε χ)
    mapRange_algebraLinearMap_injective (Submodule.mkQ_surjective _)
    exact_mapRange_algebraLinearMap_mkQ
    (H.mkQ_comp_signedInfinityDifferential ε χ)).toAddHom
  map_smul' :=
    LinearMap.homologyδ_smul h (restrictScalars_signedInfinityDifferential_comp_self_eq_zero h)
      (signedPlusDifferential_comp_self_eq_zero h)
      (H.mapRange_linearMap_comp_signedMinusDifferential ε χ)
      mapRange_algebraLinearMap_injective (Submodule.mkQ_surjective _)
      exact_mapRange_algebraLinearMap_mkQ
      (H.mkQ_comp_signedInfinityDifferential ε χ)

/-- **The connecting map `HF⁺ → HF⁻` on classes.** If `∂^∞ b` is a cycle `a` of `CF⁻` viewed in
`CF^∞`, the connecting map sends the class of the image of `b` in `CF⁺` to the class of `a`. -/
theorem signedPlusToMinus_homologyπ {a : H.Generator →₀ ℤ[X]}
    {b : H.Generator →₀ ℤ[T;T⁻¹]}
    (hab : H.signedInfinityDifferential ε χ b = Finsupp.mapRange toLaurent (map_zero _) a)
    (hb : Submodule.Quotient.mk b ∈ LinearMap.ker (H.signedPlusDifferential ε χ))
    (ha : a ∈ LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedPlusToMinus h ((H.signedPlusDifferential ε χ).homologyπ _ ⟨Submodule.Quotient.mk b, hb⟩)
      = (H.signedMinusDifferential ε χ).homologyπ h ⟨a, ha⟩ :=
  LinearMap.homologyδ_homologyπ (π := (H.minusLattice ℤ).mkQ) _ _ _ _ _ _ _ _
    (by simpa [coe_algebraLinearMap_eq_toLaurent] using hab) hb ha

/-- **Exactness at `HF⁺`.** A class of the integral `HF⁺` comes from `HF^∞` exactly when its image
in `HF⁻` under the connecting map vanishes. -/
theorem exact_signedInfinityToPlus_signedPlusToMinus :
    Function.Exact (H.signedInfinityToPlus h) (H.signedPlusToMinus h) :=
  LinearMap.exact_homologyMap_homologyδ _ _ _ _ _ _ _ _

/-- **Exactness at `HF⁻`.** A class of the integral `HF⁻` vanishes in `HF^∞` exactly when it is the
image of the connecting map `HF⁺ → HF⁻`. -/
theorem exact_signedPlusToMinus_signedMinusToInfinity :
    Function.Exact (H.signedPlusToMinus h) (H.signedMinusToInfinity h) :=
  LinearMap.exact_homologyδ_homologyMap _ _ _ _ _ _ _ _

/-- **The image of `HF⁺ → HF⁻` is the `U`-power torsion of the integral `HF⁻`**, its reduced part:
by exactness it is the kernel of the localization `HF⁻ → HF^∞`. -/
theorem mem_range_signedPlusToMinus_iff (a : H.signedMinusHomology ε χ h) :
    a ∈ LinearMap.range (H.signedPlusToMinus h) ↔ ∃ k : ℕ, (X : ℤ[X]) ^ k • a = 0 := by
  rw [LinearMap.mem_range, ← signedMinusToInfinity_eq_zero_iff h]
  exact ((exact_signedPlusToMinus_signedMinusToInfinity h) a).symm

end MinusPlus

end HeegaardRegionSystem

end TauCeti
