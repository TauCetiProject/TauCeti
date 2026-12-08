/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.LongExactSequence
public import TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Basic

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
`TauCeti.LowDimTopology.Heegaard.Flavor.ExactSequence`, and the maps and triangles of homology are
the instances of the coefficient-free ones of
`TauCeti.LowDimTopology.Heegaard.Flavor.LongExactSequence`. In the sequence through `HF̂` and `HF⁻`,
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
* `TauCeti.HeegaardRegionSystem.isLocalizedModule_signedMinusToInfinity`,
  `TauCeti.HeegaardRegionSystem.X_smul_signedInfinityHomology_bijective`,
  `TauCeti.HeegaardRegionSystem.exists_X_pow_smul_eq_signedMinusToInfinity` and
  `TauCeti.HeegaardRegionSystem.signedMinusToInfinity_eq_zero_iff`: `HF^∞` is the localization of
  `HF⁻` at the powers of `U`, so `U` is bijective on `HF^∞`, every class of `HF^∞` is a class of
  `HF⁻` divided by a power of `U`, and the kernel of `HF⁻ → HF^∞` is the `U`-power torsion.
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

/-- `HF⁻ → HF^∞` is the map induced on integral homology by the inclusion `CF⁻ → CF^∞`, in the form
consumed by the generic `LinearMap.homologyMap` API outside this module. -/
theorem homologyMap_mapRange_eq_signedMinusToInfinity :
    LinearMap.homologyMap _ h (restrictScalars_signedInfinityDifferential_comp_self_eq_zero h)
      (H.mapRange_linearMap_comp_signedMinusDifferential ε χ) = H.signedMinusToInfinity h :=
  (rfl)

/-- `HF^∞ → HF⁺` is the map induced on integral homology by the quotient map `CF^∞ → CF⁺`, in the
form consumed by the generic `LinearMap.homologyMap` API outside this module. -/
theorem homologyMap_mkQ_eq_signedInfinityToPlus :
    LinearMap.homologyMap (H.minusLattice ℤ).mkQ _ (signedPlusDifferential_comp_self_eq_zero h)
      (H.mkQ_comp_signedInfinityDifferential ε χ) = H.signedInfinityToPlus h :=
  (rfl)

/-- **`HF^∞` is the localization of `HF⁻` at the powers of `U`**, over `ℤ`: the inclusion of `CF⁻`
into `CF^∞` is the localization of `CF⁻` at the powers of `U = X`, and homology commutes with
localization. -/
theorem isLocalizedModule_signedMinusToInfinity :
    IsLocalizedModule (Submonoid.powers (X : ℤ[X])) (H.signedMinusToInfinity h) :=
  isLocalizedModule_homologyMap_mapRange signedInfinityDifferential_mapRange_toLaurent h

/-- **`U` acts bijectively on the integral `HF^∞`.** -/
theorem X_smul_signedInfinityHomology_bijective :
    Function.Bijective fun b : H.signedInfinityHomology ε χ h => (X : ℤ[X]) • b :=
  X_smul_homology_restrictScalars_bijective signedInfinityDifferential_mapRange_toLaurent h

/-- Every class of the integral `HF^∞` becomes the image of a class of the integral `HF⁻` after
multiplication by a power of `U`. -/
theorem exists_X_pow_smul_eq_signedMinusToInfinity (b : H.signedInfinityHomology ε χ h) :
    ∃ (k : ℕ) (a : H.signedMinusHomology ε χ h), (X : ℤ[X]) ^ k • b = H.signedMinusToInfinity h a :=
  exists_X_pow_smul_eq_homologyMap_mapRange signedInfinityDifferential_mapRange_toLaurent h b

/-- **The kernel of `HF⁻ → HF^∞` is the `U`-power torsion of the integral `HF⁻`.** -/
theorem signedMinusToInfinity_eq_zero_iff (a : H.signedMinusHomology ε χ h) :
    H.signedMinusToInfinity h a = 0 ↔ ∃ k : ℕ, (X : ℤ[X]) ^ k • a = 0 :=
  homologyMap_mapRange_eq_zero_iff signedInfinityDifferential_mapRange_toLaurent h a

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

/-- `HF⁻ → HF̂` sends the class of a cycle `z` to the class of its reduction modulo `U`. -/
@[simp]
theorem signedMinusToHat_mk (z : LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedMinusToHat hfin h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.reduceU z,
        LinearMap.map_mem_ker_of_comp_eq _ (reduceU_comp_signedMinusDifferential hfin)
          z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- `HF⁻ → HF̂` sends the class of a cycle `c` to the class of its reduction modulo `U`, stated on
`LinearMap.homologyπ`. -/
theorem signedMinusToHat_homologyπ {c : H.Generator →₀ ℤ[X]}
    (hc : c ∈ LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedMinusToHat hfin h ((H.signedMinusDifferential ε χ).homologyπ h ⟨c, hc⟩) =
      (H.signedHatDifferential ε χ).homologyπ _ ⟨H.reduceU c,
        LinearMap.map_mem_ker_of_comp_eq _ (reduceU_comp_signedMinusDifferential hfin) hc⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ hc

/-- `HF⁻ → HF̂` is the map induced on integral homology by setting `U = 0`, in the form consumed by
the generic `LinearMap.homologyMap` API outside this module. -/
theorem homologyMap_reduceU_eq_signedMinusToHat :
    LinearMap.homologyMap H.reduceU h (signedHatDifferential_comp_self_eq_zero hfin h)
      (reduceU_comp_signedMinusDifferential hfin) = H.signedMinusToHat hfin h :=
  (rfl)

variable (H) in
/-- The **integral Bockstein map** `HF̂ → HF⁻`, the connecting map of
`0 → CF⁻ --U--> CF⁻ → CF̂ → 0` over `ℤ`: the class of the reduction of `b` modulo `U`, where
`∂⁻ b = U a`, goes to the class of `a` (`TauCeti.HeegaardRegionSystem.signedHatToMinus_homologyπ`).
-/
noncomputable def signedHatToMinus :
    H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h) →ₗ[ℤ]
      H.signedMinusHomology ε χ h :=
  H.homologyHatToMinus (mapRange_constantCoeff_signedMinusDifferential hfin) h

/-- **The integral Bockstein map on classes.** If `∂⁻ b = U a` for a cycle `a`, the Bockstein map
sends the class of the reduction of `b` modulo `U` to the class of `a`. -/
theorem signedHatToMinus_homologyπ {a b : H.Generator →₀ ℤ[X]}
    (hab : H.signedMinusDifferential ε χ b = (X : ℤ[X]) • a)
    (hb : H.reduceU b ∈ LinearMap.ker (H.signedHatDifferential ε χ))
    (ha : a ∈ LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedHatToMinus hfin h ((H.signedHatDifferential ε χ).homologyπ _ ⟨H.reduceU b, hb⟩) =
      (H.signedMinusDifferential ε χ).homologyπ h ⟨a, ha⟩ :=
  homologyHatToMinus_homologyπ _ _ hab hb ha

/-- The integral Bockstein map is `TauCeti.HeegaardRegionSystem.homologyHatToMinus` for the signed
minus differential, in the form consumed by the generic API outside this module. -/
theorem homologyHatToMinus_eq_signedHatToMinus :
    H.homologyHatToMinus (mapRange_constantCoeff_signedMinusDifferential hfin) h =
      H.signedHatToMinus hfin h :=
  (rfl)

/-- **Exactness at the source of `HF⁻ → HF̂`.** A class of the integral `HF⁻` vanishes in `HF̂`
exactly when it is divisible by `U`. -/
theorem exact_X_smul_signedMinusToHat :
    Function.Exact (fun a : H.signedMinusHomology ε χ h => (X : ℤ[X]) • a)
      (H.signedMinusToHat hfin h) :=
  exact_X_smul_homologyMap_reduceU (mapRange_constantCoeff_signedMinusDifferential hfin) h

/-- **Exactness at `HF̂`.** A class of the integral `HF̂` comes from `HF⁻` exactly when its
Bockstein vanishes. -/
theorem exact_signedMinusToHat_signedHatToMinus :
    Function.Exact (H.signedMinusToHat hfin h) (H.signedHatToMinus hfin h) :=
  exact_homologyMap_reduceU_homologyHatToMinus _ _

/-- **Exactness at the target of the Bockstein map.** The Bocksteins are exactly the classes of the
integral `HF⁻` killed by `U`. -/
theorem exact_signedHatToMinus_X_smul :
    Function.Exact (H.signedHatToMinus hfin h)
      (fun a : H.signedMinusHomology ε χ h => (X : ℤ[X]) • a) :=
  exact_homologyHatToMinus_X_smul _ _

/-- **The integral `HF̂` vanishes exactly when `U` acts bijectively on the integral `HF⁻`.** -/
theorem subsingleton_signedHatHomology_iff_bijective_X_smul_signedMinusHomology :
    Subsingleton (H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h)) ↔
      Function.Bijective fun a : H.signedMinusHomology ε χ h => (X : ℤ[X]) • a :=
  subsingleton_homology_iff_bijective_X_smul_minus
    (mapRange_constantCoeff_signedMinusDifferential hfin) h

/-- **`HF⁻ → HF̂` is onto exactly when the integral `HF⁻` has no `U`-torsion**: by exactness, the
Bockstein map vanishes exactly when `U` is injective on `HF⁻`. -/
theorem signedMinusToHat_surjective_iff :
    Function.Surjective (H.signedMinusToHat hfin h) ↔
      IsSMulRegular (H.signedMinusHomology ε χ h) (X : ℤ[X]) :=
  homologyMap_reduceU_surjective_iff (mapRange_constantCoeff_signedMinusDifferential hfin) h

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
  H.homologyHatToPlus signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
    (mapRange_constantCoeff_signedMinusDifferential hfin) h

/-- `HF̂ → HF⁺` sends the class of a cycle `z` to the class of `hatToPlus z`. -/
@[simp]
theorem signedHatToPlusHomology_mk (z : LinearMap.ker (H.signedHatDifferential ε χ)) :
    H.signedHatToPlusHomology hfin h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.hatToPlus z,
        LinearMap.map_mem_ker_of_comp_eq _ (hatToPlus_comp_signedHatDifferential hfin)
          z.property⟩ :=
  homologyHatToPlus_mk _ _ _ _ z

/-- `HF̂ → HF⁺` sends the class of a cycle `c` to the class of `hatToPlus c`, stated on
`LinearMap.homologyπ`. -/
theorem signedHatToPlusHomology_homologyπ {c : H.Generator →₀ ℤ}
    (hc : c ∈ LinearMap.ker (H.signedHatDifferential ε χ)) :
    H.signedHatToPlusHomology hfin h ((H.signedHatDifferential ε χ).homologyπ _ ⟨c, hc⟩) =
      (H.signedPlusDifferential ε χ).homologyπ (signedPlusDifferential_comp_self_eq_zero h)
        ⟨H.hatToPlus c,
          LinearMap.map_mem_ker_of_comp_eq _ (hatToPlus_comp_signedHatDifferential hfin) hc⟩ := by
  rw [LinearMap.homologyπ_apply, LinearMap.homologyπ_apply]
  exact signedHatToPlusHomology_mk hfin h ⟨c, hc⟩

/-- The integral map `HF̂ → HF⁺` is `TauCeti.HeegaardRegionSystem.homologyHatToPlus` for the signed
differentials, in the form consumed by the generic API outside this module. -/
theorem homologyHatToPlus_eq_signedHatToPlusHomology :
    H.homologyHatToPlus signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
      (mapRange_constantCoeff_signedMinusDifferential hfin) h = H.signedHatToPlusHomology hfin h :=
  (rfl)

variable (H) in
/-- The connecting map `HF⁺ → HF̂` of `0 → CF̂ → CF⁺ --U--> CF⁺ → 0` over `ℤ`: the class of `U b`,
where `∂⁺ b = hatToPlus a`, goes to the class of `a`
(`TauCeti.HeegaardRegionSystem.signedPlusToHat_homologyπ`). -/
noncomputable def signedPlusToHat :
    H.signedPlusHomology ε χ h →ₗ[ℤ]
      H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h) :=
  H.homologyPlusToHat signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
    (mapRange_constantCoeff_signedMinusDifferential hfin) h

/-- **The connecting map `HF⁺ → HF̂` on classes.** If `∂⁺ b = hatToPlus a` for a cycle `a` of `CF̂`,
the connecting map sends the class of `U b` to the class of `a`. -/
theorem signedPlusToHat_homologyπ {a : H.Generator →₀ ℤ}
    {b : (H.Generator →₀ ℤ[T;T⁻¹]) ⧸ H.minusLattice ℤ}
    (hab : H.signedPlusDifferential ε χ b = H.hatToPlus a)
    (hb : H.plusXSMul b ∈ LinearMap.ker (H.signedPlusDifferential ε χ))
    (ha : a ∈ LinearMap.ker (H.signedHatDifferential ε χ)) :
    H.signedPlusToHat hfin h ((H.signedPlusDifferential ε χ).homologyπ _ ⟨H.plusXSMul b, hb⟩) =
      (H.signedHatDifferential ε χ).homologyπ _ ⟨a, ha⟩ :=
  homologyPlusToHat_homologyπ _ _ _ _ hab hb ha

/-- The integral connecting map `HF⁺ → HF̂` is `TauCeti.HeegaardRegionSystem.homologyPlusToHat` for
the signed differentials, in the form consumed by the generic API outside this module. -/
theorem homologyPlusToHat_eq_signedPlusToHat :
    H.homologyPlusToHat signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
      (mapRange_constantCoeff_signedMinusDifferential hfin) h = H.signedPlusToHat hfin h :=
  (rfl)

/-- **Exactness at the source of `U` on `HF⁺`.** A class of the integral `HF⁺` is killed by `U`
exactly when it comes from `HF̂`. -/
theorem exact_signedHatToPlusHomology_X_smul :
    Function.Exact (H.signedHatToPlusHomology hfin h)
      (fun y : H.signedPlusHomology ε χ h => (X : ℤ[X]) • y) :=
  exact_homologyHatToPlus_X_smul _ _ _ _

/-- **Exactness at the target of `U` on `HF⁺`.** A class of the integral `HF⁺` is divisible by `U`
exactly when its image under the connecting map vanishes. -/
theorem exact_X_smul_signedPlusToHat :
    Function.Exact (fun y : H.signedPlusHomology ε χ h => (X : ℤ[X]) • y)
      (H.signedPlusToHat hfin h) :=
  exact_X_smul_homologyPlusToHat _ _ _ _

/-- **Exactness at `HF̂`.** A class of the integral `HF̂` vanishes in `HF⁺` exactly when it is the
image of the connecting map `HF⁺ → HF̂`. -/
theorem exact_signedPlusToHat_signedHatToPlusHomology :
    Function.Exact (H.signedPlusToHat hfin h) (H.signedHatToPlusHomology hfin h) :=
  exact_homologyPlusToHat_homologyHatToPlus _ _ _ _

/-- **The integral `HF̂` vanishes exactly when `U` acts bijectively on the integral `HF⁺`.** -/
theorem subsingleton_signedHatHomology_iff_bijective_X_smul_signedPlusHomology :
    Subsingleton (H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h)) ↔
      Function.Bijective fun y : H.signedPlusHomology ε χ h => (X : ℤ[X]) • y :=
  subsingleton_homology_iff_bijective_X_smul_plus signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk (mapRange_constantCoeff_signedMinusDifferential hfin) h

end HatPlus

/-! ### `HF⁻ → HF^∞ → HF⁺ → HF⁻` -/

section MinusPlus

/-- **Exactness at `HF^∞`.** A class of the integral `HF^∞` vanishes in `HF⁺` exactly when it comes
from `HF⁻`. -/
theorem exact_signedMinusToInfinity_signedInfinityToPlus :
    Function.Exact (H.signedMinusToInfinity h) (H.signedInfinityToPlus h) :=
  exact_homologyMap_mapRange_homologyMap_mkQ signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk h

variable (H) in
/-- The connecting map `HF⁺ → HF⁻` of `0 → CF⁻ → CF^∞ → CF⁺ → 0` over `ℤ`: the class of the image
of `b` in `CF⁺`, where `∂^∞ b` is a chain `a` with polynomial coefficients, goes to the class of
`a` (`TauCeti.HeegaardRegionSystem.signedPlusToMinus_homologyπ`). -/
noncomputable def signedPlusToMinus :
    H.signedPlusHomology ε χ h →ₗ[ℤ[X]] H.signedMinusHomology ε χ h :=
  H.homologyPlusToMinus signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk h

/-- **The connecting map `HF⁺ → HF⁻` on classes.** If `∂^∞ b` is a cycle `a` of `CF⁻` viewed in
`CF^∞`, the connecting map sends the class of the image of `b` in `CF⁺` to the class of `a`. -/
theorem signedPlusToMinus_homologyπ {a : H.Generator →₀ ℤ[X]}
    {b : H.Generator →₀ ℤ[T;T⁻¹]}
    (hab : H.signedInfinityDifferential ε χ b = Finsupp.mapRange toLaurent (map_zero _) a)
    (hb : Submodule.Quotient.mk b ∈ LinearMap.ker (H.signedPlusDifferential ε χ))
    (ha : a ∈ LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedPlusToMinus h ((H.signedPlusDifferential ε χ).homologyπ _ ⟨Submodule.Quotient.mk b, hb⟩)
      = (H.signedMinusDifferential ε χ).homologyπ h ⟨a, ha⟩ :=
  homologyPlusToMinus_homologyπ _ _ _ hab hb ha

/-- The integral connecting map `HF⁺ → HF⁻` is `TauCeti.HeegaardRegionSystem.homologyPlusToMinus`
for the signed differentials, in the form consumed by the generic API outside this module. -/
theorem homologyPlusToMinus_eq_signedPlusToMinus :
    H.homologyPlusToMinus signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
      h = H.signedPlusToMinus h :=
  (rfl)

/-- **Exactness at `HF⁺`.** A class of the integral `HF⁺` comes from `HF^∞` exactly when its image
in `HF⁻` under the connecting map vanishes. -/
theorem exact_signedInfinityToPlus_signedPlusToMinus :
    Function.Exact (H.signedInfinityToPlus h) (H.signedPlusToMinus h) :=
  exact_homologyMap_mkQ_homologyPlusToMinus _ _ _

/-- **Exactness at `HF⁻`.** A class of the integral `HF⁻` vanishes in `HF^∞` exactly when it is the
image of the connecting map `HF⁺ → HF⁻`. -/
theorem exact_signedPlusToMinus_signedMinusToInfinity :
    Function.Exact (H.signedPlusToMinus h) (H.signedMinusToInfinity h) :=
  exact_homologyPlusToMinus_homologyMap_mapRange _ _ _

/-- **The image of `HF⁺ → HF⁻` is the `U`-power torsion of the integral `HF⁻`**, its reduced part:
by exactness it is the kernel of the localization `HF⁻ → HF^∞`. -/
theorem mem_range_signedPlusToMinus_iff (a : H.signedMinusHomology ε χ h) :
    a ∈ LinearMap.range (H.signedPlusToMinus h) ↔ ∃ k : ℕ, (X : ℤ[X]) ^ k • a = 0 :=
  mem_range_homologyPlusToMinus_iff _ _ h a

end MinusPlus

end HeegaardRegionSystem

end TauCeti
