/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Triangle
public import TauCeti.Algebra.Homology.SquareZero.Bockstein
public import TauCeti.LowDimTopology.Heegaard.Flavor.Homology
public import TauCeti.LowDimTopology.Heegaard.StableInvariant

/-!
# The long exact sequences relating `HF̂`, `HF⁻`, `HF^∞` and `HF⁺`

The three short exact sequences of chain modules relating the combinatorial flavors of a Heegaard
diagram (`TauCeti.LowDimTopology.Heegaard.Flavor.ExactSequence`) give three long exact sequences of
homology. Since the modules are not graded here, each closes up into an exact triangle. With `U = X`
acting on the `(ZMod 2)[X]`-modules `HF⁻`, `HF^∞` and `HF⁺`
(`TauCeti.LowDimTopology.Heegaard.Flavor.Homology`) and `HF̂` the hat homology over `ZMod 2`, they
are:

* `HF⁻ --U--> HF⁻ → HF̂ → HF⁻ --U--> HF⁻`, from `0 → CF⁻ --U--> CF⁻ → CF̂ → 0`. The map
  `TauCeti.HeegaardRegionSystem.minusToHat` sets `U = 0`, and its connecting map is the Bockstein
  map `TauCeti.HeegaardRegionSystem.hatToMinus`, the class of the reduction of `b` modulo `U`, where
  `∂⁻ b = U a`, going to the class of `a`. So `HF⁻ ⧸ U HF⁻` embeds in `HF̂` with cokernel the
  `U`-torsion of `HF⁻`.
* `HF̂ → HF⁺ --U--> HF⁺ → HF̂ → HF⁺`, from `0 → CF̂ → CF⁺ --U--> CF⁺ → 0`. The map
  `TauCeti.HeegaardRegionSystem.hatToPlusHomology` sends the class of `x` to the class of `U⁻¹ x`,
  and the connecting map `TauCeti.HeegaardRegionSystem.plusToHat` sends the class of `U b`, where
  `∂⁺ b` is the class of `U⁻¹ a`, to the class of `a`.
* `HF⁻ → HF^∞ → HF⁺ → HF⁻ → HF^∞`, from `0 → CF⁻ → CF^∞ → CF⁺ → 0`, whose exactness at `HF^∞` is
  `TauCeti.HeegaardRegionSystem.exact_minusToInfinity_infinityToPlus`. The connecting map
  `TauCeti.HeegaardRegionSystem.plusToMinus` sends the class of the image of `b` in `CF⁺`, where
  `∂^∞ b` has polynomial coefficients, to the class of `∂^∞ b` in `HF⁻`. Its image is the `U`-power
  torsion of `HF⁻` (`TauCeti.HeegaardRegionSystem.mem_range_plusToMinus_iff`), the reduced part of
  `HF⁻`.

The connecting maps are the generic ones of `TauCeti.Algebra.Homology.SquareZero.Bockstein`. The
sequence through `HF̂` and `HF⁻` changes the coefficient ring from `(ZMod 2)[X]` to `ZMod 2`, so
`minusToHat` is semilinear along the constant coefficient. In the sequence through `HF̂` and `HF⁺`,
the inclusion of `CF̂` is only `ZMod 2`-linear, so it is taken on `CF⁺` regarded over `ZMod 2`,
whose homology is `HF⁺` again (`LinearMap.homologyRestrictScalarsEquiv`); then `U` is semilinear
from `ZMod 2` to `(ZMod 2)[X]`. As a consequence of either triangle, `HF̂` vanishes exactly when `U`
acts bijectively on `HF⁻`, and exactly when it acts bijectively on `HF⁺`
(`Function.Exact.subsingleton_iff_bijective`).

As throughout `TauCeti.LowDimTopology.Heegaard.MinusDifferential`, these are homologies of counts of
domains. The minus differential squaring to zero is a hypothesis, and the sequences through `HF̂`
also need the counts to be finite, so that the hat differential is the reduction of the minus
differential modulo `U`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.minusToHat`: the map `HF⁻ → HF̂` setting `U = 0`.
* `TauCeti.HeegaardRegionSystem.hatToMinus`: the Bockstein map `HF̂ → HF⁻`.
* `TauCeti.HeegaardRegionSystem.hatToPlusHomology`: the map `HF̂ → HF⁺`.
* `TauCeti.HeegaardRegionSystem.plusToHat`: the connecting map `HF⁺ → HF̂`.
* `TauCeti.HeegaardRegionSystem.plusToMinus`: the connecting map `HF⁺ → HF⁻`.

## Main results

* `TauCeti.HeegaardRegionSystem.exact_X_smul_minusToHat`,
  `TauCeti.HeegaardRegionSystem.exact_minusToHat_hatToMinus` and
  `TauCeti.HeegaardRegionSystem.exact_hatToMinus_X_smul`: the exact triangle of `HF⁻` and `HF̂`.
* `TauCeti.HeegaardRegionSystem.exact_hatToPlusHomology_X_smul`,
  `TauCeti.HeegaardRegionSystem.exact_X_smul_plusToHat` and
  `TauCeti.HeegaardRegionSystem.exact_plusToHat_hatToPlusHomology`: the exact triangle of `HF̂` and
  `HF⁺`.
* `TauCeti.HeegaardRegionSystem.exact_infinityToPlus_plusToMinus` and
  `TauCeti.HeegaardRegionSystem.exact_plusToMinus_minusToInfinity`: exactness of
  `HF⁻ → HF^∞ → HF⁺ → HF⁻` at `HF⁺` and at `HF⁻`.
* `TauCeti.HeegaardRegionSystem.minusToHat_surjective_iff`: `HF⁻ → HF̂` is onto exactly when `HF⁻`
  has no `U`-torsion.
* `TauCeti.HeegaardRegionSystem.subsingleton_hatHomology_iff_bijective_X_smul_minusHomology` and
  `TauCeti.HeegaardRegionSystem.subsingleton_hatHomology_iff_bijective_X_smul_plusHomology`: `HF̂`
  vanishes exactly when `U` is bijective on `HF⁻`, and exactly when it is bijective on `HF⁺`.
* `TauCeti.HeegaardRegionSystem.mem_range_plusToMinus_iff`: the image of `HF⁺ → HF⁻` is the
  `U`-power torsion of `HF⁻`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the long exact sequences relating
  `HF̂`, `HF⁻`, `HF^∞` and `HF⁺`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section ChainMaps

variable (H) in
/-- Setting `U = 0`: the reduction `CF⁻ → CF̂`, semilinear along the constant coefficient. -/
private noncomputable def reduceU :
    (H.Generator →₀ (ZMod 2)[X]) →ₛₗ[(constantCoeff : (ZMod 2)[X] →+* ZMod 2)]
      (H.Generator →₀ ZMod 2) :=
  Finsupp.mapRange.linearMap (constantCoeff : (ZMod 2)[X] →+* ZMod 2).toSemilinearMap

private theorem reduceU_apply (c : H.Generator →₀ (ZMod 2)[X]) :
    H.reduceU c = Finsupp.mapRange constantCoeff (map_zero _) c :=
  rfl

private theorem isSMulRegular_X_minus :
    IsSMulRegular (H.Generator →₀ (ZMod 2)[X]) (X : (ZMod 2)[X]) :=
  isRegular_X.left.isSMulRegular.finsupp

private theorem reduceU_surjective : Function.Surjective H.reduceU := fun a =>
  ⟨Finsupp.mapRange Polynomial.C (map_zero _) a, by ext x; simp [reduceU_apply]⟩

variable (H) in
/-- Multiplication by `U` on `CF⁺`, from its `ZMod 2`-module structure to its
`(ZMod 2)[X]`-module structure. -/
private noncomputable def plusXSMul :
    ((H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice) →ₛₗ[(Polynomial.C : ZMod 2 →+* (ZMod 2)[X])]
      ((H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice) where
  toFun y := (X : (ZMod 2)[X]) • y
  map_add' := smul_add _
  map_smul' a y := by
    rw [← Polynomial.algebraMap_eq, algebraMap_smul, smul_comm]

private theorem plusXSMul_apply (y : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice) :
    H.plusXSMul y = (X : (ZMod 2)[X]) • y :=
  rfl

private theorem exact_mapRange_mkQ :
    Function.Exact
      (Finsupp.mapRange.linearMap (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹]) :
        (H.Generator →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] H.Generator →₀ (ZMod 2)[T;T⁻¹])
      H.minusLattice.mkQ := fun c => by
  simp [Submodule.Quotient.mk_eq_zero, mem_minusLattice_iff_exists,
    coe_algebraLinearMap_eq_toLaurent]

private theorem mapRange_algebraLinearMap_injective :
    Function.Injective (Finsupp.mapRange.linearMap
      (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹]) :
        (H.Generator →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] H.Generator →₀ (ZMod 2)[T;T⁻¹]) :=
  Finsupp.mapRange_injective _ (map_zero _) (by
    rw [coe_algebraLinearMap_eq_toLaurent]
    exact toLaurent_injective)

end ChainMaps

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ} (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
  (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)

/-! ### `HF⁻ --U--> HF⁻ → HF̂ → HF⁻` -/

section MinusHat

include hfin in
private theorem reduceU_comp_minusDifferential :
    H.reduceU ∘ₛₗ H.minusDifferential χ = H.hatDifferential χ ∘ₛₗ H.reduceU :=
  LinearMap.ext fun c => by
    simp only [LinearMap.comp_apply, reduceU_apply, mapRange_constantCoeff_minusDifferential hfin]

include hfin h in
private theorem exact_X_smul_reduceU :
    Function.Exact (fun c : H.Generator →₀ (ZMod 2)[X] => (X : (ZMod 2)[X]) • c) H.reduceU :=
  fun c => by
    simpa [reduceU_apply] using
      (H.isShortExactDifferential_X_smul_mapRange_constantCoeff hfin h).exact c

variable (H) in
/-- The map `HF⁻ → HF̂` induced by setting `U = 0`. It is semilinear along the constant coefficient
`(ZMod 2)[X] → ZMod 2`. -/
noncomputable def minusToHat :
    H.minusHomology χ h →ₛₗ[(constantCoeff : (ZMod 2)[X] →+* ZMod 2)]
      H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h) :=
  LinearMap.homologyMap H.reduceU h _ (reduceU_comp_minusDifferential hfin)

/-- `HF⁻ → HF̂` sends the class of a cycle `c` to the class of its reduction modulo `U`. -/
theorem minusToHat_homologyπ {c : H.Generator →₀ (ZMod 2)[X]}
    (hc : c ∈ LinearMap.ker (H.minusDifferential χ))
    (hc' : Finsupp.mapRange constantCoeff (map_zero _) c ∈ LinearMap.ker (H.hatDifferential χ)) :
    H.minusToHat hfin h ((H.minusDifferential χ).homologyπ h ⟨c, hc⟩) =
      (H.hatDifferential χ).homologyπ _ ⟨Finsupp.mapRange constantCoeff (map_zero _) c, hc'⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ hc

variable (H) in
/-- The **Bockstein map** `HF̂ → HF⁻`, the connecting map of `0 → CF⁻ --U--> CF⁻ → CF̂ → 0`: the
class of the reduction of `b` modulo `U`, where `∂⁻ b = U a`, goes to the class of `a`
(`TauCeti.HeegaardRegionSystem.hatToMinus_homologyπ`). -/
noncomputable def hatToMinus :
    H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h) →ₗ[ZMod 2] H.minusHomology χ h where
  toAddHom := (LinearMap.bockstein h (hatDifferential_comp_self_eq_zero hfin h)
    isSMulRegular_X_minus reduceU_surjective (exact_X_smul_reduceU hfin h)
    (reduceU_comp_minusDifferential hfin)).toAddHom
  map_smul' a x := by
    have hC (y : H.minusHomology χ h) : (Polynomial.C a : (ZMod 2)[X]) • y = a • y := by
      rw [← Polynomial.algebraMap_eq, algebraMap_smul]
    rw [RingHom.id_apply, ← hC]
    simpa using LinearMap.bockstein_smul h (hatDifferential_comp_self_eq_zero hfin h)
      isSMulRegular_X_minus reduceU_surjective (exact_X_smul_reduceU hfin h)
      (reduceU_comp_minusDifferential hfin) (Polynomial.C a) x

/-- **The Bockstein map on classes.** If `∂⁻ b = U a` for a cycle `a`, the Bockstein map sends the
class of the reduction of `b` modulo `U` to the class of `a`. -/
theorem hatToMinus_homologyπ {a b : H.Generator →₀ (ZMod 2)[X]}
    (hab : H.minusDifferential χ b = (X : (ZMod 2)[X]) • a)
    (hb : Finsupp.mapRange constantCoeff (map_zero _) b ∈ LinearMap.ker (H.hatDifferential χ))
    (ha : a ∈ LinearMap.ker (H.minusDifferential χ)) :
    H.hatToMinus hfin h ((H.hatDifferential χ).homologyπ _
        ⟨Finsupp.mapRange constantCoeff (map_zero _) b, hb⟩) =
      (H.minusDifferential χ).homologyπ h ⟨a, ha⟩ :=
  LinearMap.bockstein_homologyπ (π := H.reduceU) _ _ _ _ _ _ hab hb ha

/-- **Exactness at the source of `HF⁻ → HF̂`.** A class of `HF⁻` vanishes in `HF̂` exactly when it
is divisible by `U`. -/
theorem exact_X_smul_minusToHat :
    Function.Exact (fun a : H.minusHomology χ h => (X : (ZMod 2)[X]) • a) (H.minusToHat hfin h) :=
  LinearMap.exact_smul_homologyMap h _ isSMulRegular_X_minus reduceU_surjective
    (exact_X_smul_reduceU hfin h) _

/-- **Exactness at `HF̂`.** A class of `HF̂` comes from `HF⁻` exactly when its Bockstein
vanishes. -/
theorem exact_minusToHat_hatToMinus :
    Function.Exact (H.minusToHat hfin h) (H.hatToMinus hfin h) :=
  LinearMap.exact_homologyMap_bockstein h _ isSMulRegular_X_minus reduceU_surjective
    (exact_X_smul_reduceU hfin h) _

/-- **Exactness at the target of the Bockstein map.** The Bocksteins are exactly the classes of
`HF⁻` killed by `U`. -/
theorem exact_hatToMinus_X_smul :
    Function.Exact (H.hatToMinus hfin h) (fun a : H.minusHomology χ h => (X : (ZMod 2)[X]) • a) :=
  LinearMap.exact_bockstein_smul h _ isSMulRegular_X_minus reduceU_surjective
    (exact_X_smul_reduceU hfin h) _

/-- **`HF̂` vanishes exactly when `U` acts bijectively on `HF⁻`.** -/
theorem subsingleton_hatHomology_iff_bijective_X_smul_minusHomology :
    Subsingleton (H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h)) ↔
      Function.Bijective fun a : H.minusHomology χ h => (X : (ZMod 2)[X]) • a :=
  (exact_X_smul_minusToHat hfin h).subsingleton_iff_bijective (r := DistribSMul.toAddMonoidHom _ X)
    (exact_minusToHat_hatToMinus hfin h) (exact_hatToMinus_X_smul hfin h)

/-- **`HF⁻ → HF̂` is onto exactly when `HF⁻` has no `U`-torsion**: by exactness, the Bockstein map
vanishes exactly when `U` is injective on `HF⁻`. -/
theorem minusToHat_surjective_iff :
    Function.Surjective (H.minusToHat hfin h) ↔
      IsSMulRegular (H.minusHomology χ h) (X : (ZMod 2)[X]) := by
  have h₂ := exact_minusToHat_hatToMinus hfin h
  have h₃ := exact_hatToMinus_X_smul hfin h
  refine ⟨fun hs a b hab => ?_, fun hr x => (h₂ x).mp (hr ?_)⟩
  · rw [← sub_eq_zero]
    obtain ⟨x, hx⟩ := (h₃ (a - b)).mp (by simpa [smul_sub, sub_eq_zero] using hab)
    obtain ⟨c, rfl⟩ := hs x
    rw [← hx, h₂.apply_apply_eq_zero]
  · exact (h₃.apply_apply_eq_zero x).trans (smul_zero _).symm

end MinusHat

/-! ### `HF̂ → HF⁺ --U--> HF⁺ → HF̂` -/

section HatPlus

include h in
private theorem restrictScalars_plusDifferential_comp_self :
    (H.plusDifferential χ).restrictScalars (ZMod 2) ∘ₗ
        (H.plusDifferential χ).restrictScalars (ZMod 2) = 0 := by
  rw [← LinearMap.restrictScalars_comp, plusDifferential_comp_self_eq_zero h,
    LinearMap.restrictScalars_zero]

include hfin in
private theorem hatToPlus_comp_hatDifferential :
    H.hatToPlus ∘ₗ H.hatDifferential χ =
      (H.plusDifferential χ).restrictScalars (ZMod 2) ∘ₗ H.hatToPlus :=
  LinearMap.ext fun c => (plusDifferential_hatToPlus hfin c).symm

private theorem plusXSMul_comp_plusDifferential :
    H.plusXSMul ∘ₛₗ (H.plusDifferential χ).restrictScalars (ZMod 2) =
      H.plusDifferential χ ∘ₛₗ H.plusXSMul :=
  LinearMap.ext fun y => (map_smul (H.plusDifferential χ) _ y).symm

variable (H) in
/-- The map `HF̂ → HF⁺` induced by the inclusion `TauCeti.HeegaardRegionSystem.hatToPlus` of `CF̂`
into `CF⁺` as the kernel of `U`: the class of `x` goes to the class of `U⁻¹ x`. -/
noncomputable def hatToPlusHomology :
    H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h) →ₗ[ZMod 2] H.plusHomology χ h :=
  ((H.plusDifferential χ).homologyRestrictScalarsEquiv (ZMod 2)
      (plusDifferential_comp_self_eq_zero h)).toLinearMap ∘ₗ
    LinearMap.homologyMap H.hatToPlus _ (restrictScalars_plusDifferential_comp_self h)
      (hatToPlus_comp_hatDifferential hfin)

/-- `HF̂ → HF⁺` sends the class of a cycle `c` to the class of `hatToPlus c`. -/
theorem hatToPlusHomology_homologyπ {c : H.Generator →₀ ZMod 2}
    (hc : c ∈ LinearMap.ker (H.hatDifferential χ))
    (hc' : H.hatToPlus c ∈ LinearMap.ker (H.plusDifferential χ)) :
    H.hatToPlusHomology hfin h ((H.hatDifferential χ).homologyπ _ ⟨c, hc⟩) =
      (H.plusDifferential χ).homologyπ (plusDifferential_comp_self_eq_zero h)
        ⟨H.hatToPlus c, hc'⟩ := by
  rw [hatToPlusHomology, LinearMap.comp_apply, LinearMap.homologyMap_homologyπ,
    LinearMap.homologyπ_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.homologyRestrictScalarsEquiv_mk,
    LinearMap.homologyπ_apply]

/-- On the homology of `CF⁺` over `ZMod 2`, the map induced by `U` is `U` acting on `HF⁺`. -/
private theorem homologyMap_plusXSMul
    (x : ((H.plusDifferential χ).restrictScalars (ZMod 2)).homology
      (restrictScalars_plusDifferential_comp_self h)) :
    LinearMap.homologyMap H.plusXSMul _ (plusDifferential_comp_self_eq_zero h)
        plusXSMul_comp_plusDifferential x =
      (X : (ZMod 2)[X]) • (H.plusDifferential χ).homologyRestrictScalarsEquiv (ZMod 2)
        (plusDifferential_comp_self_eq_zero h) x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.homologyMap_mk, LinearMap.homologyRestrictScalarsEquiv_mk,
    ← Submodule.Quotient.mk_smul]
  exact congrArg _ (Subtype.ext (by simp [plusXSMul_apply]))

variable (H) in
/-- The connecting map `HF⁺ → HF̂` of `0 → CF̂ → CF⁺ --U--> CF⁺ → 0`: the class of `U b`, where
`∂⁺ b = hatToPlus a`, goes to the class of `a`
(`TauCeti.HeegaardRegionSystem.plusToHat_homologyπ`). -/
noncomputable def plusToHat :
    H.plusHomology χ h →ₗ[ZMod 2] H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h) where
  toAddHom := (LinearMap.homologyδ (hatDifferential_comp_self_eq_zero hfin h)
    (restrictScalars_plusDifferential_comp_self h) (plusDifferential_comp_self_eq_zero h)
    (hatToPlus_comp_hatDifferential hfin) hatToPlus_injective X_smul_plus_surjective
    exact_hatToPlus_X_smul plusXSMul_comp_plusDifferential).toAddHom
  map_smul' a x := by
    have hC : (Polynomial.C a : (ZMod 2)[X]) • x = a • x := by
      rw [← Polynomial.algebraMap_eq, algebraMap_smul]
    rw [RingHom.id_apply, ← hC]
    simpa using LinearMap.homologyδ_smul (hatDifferential_comp_self_eq_zero hfin h)
      (restrictScalars_plusDifferential_comp_self h) (plusDifferential_comp_self_eq_zero h)
      (hatToPlus_comp_hatDifferential hfin) hatToPlus_injective X_smul_plus_surjective
      exact_hatToPlus_X_smul plusXSMul_comp_plusDifferential a x

/-- **The connecting map `HF⁺ → HF̂` on classes.** If `∂⁺ b = hatToPlus a` for a cycle `a` of `CF̂`,
the connecting map sends the class of `U b` to the class of `a`. -/
theorem plusToHat_homologyπ {a : H.Generator →₀ ZMod 2}
    {b : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice}
    (hab : H.plusDifferential χ b = H.hatToPlus a)
    (hb : (X : (ZMod 2)[X]) • b ∈ LinearMap.ker (H.plusDifferential χ))
    (ha : a ∈ LinearMap.ker (H.hatDifferential χ)) :
    H.plusToHat hfin h ((H.plusDifferential χ).homologyπ _ ⟨(X : (ZMod 2)[X]) • b, hb⟩) =
      (H.hatDifferential χ).homologyπ _ ⟨a, ha⟩ :=
  LinearMap.homologyδ_homologyπ (π := H.plusXSMul) _ _ _ _ _ _ _ _ hab hb ha

/-- **Exactness at the source of `U` on `HF⁺`.** A class of `HF⁺` is killed by `U` exactly when it
comes from `HF̂`. -/
theorem exact_hatToPlusHomology_X_smul :
    Function.Exact (H.hatToPlusHomology hfin h)
      (fun y : H.plusHomology χ h => (X : (ZMod 2)[X]) • y) := by
  set E := (H.plusDifferential χ).homologyRestrictScalarsEquiv (ZMod 2)
    (plusDifferential_comp_self_eq_zero h)
  have hE := LinearMap.exact_homologyMap_homologyMap (hatDifferential_comp_self_eq_zero hfin h)
    (restrictScalars_plusDifferential_comp_self h) (plusDifferential_comp_self_eq_zero h)
    (hatToPlus_comp_hatDifferential hfin) hatToPlus_injective X_smul_plus_surjective
    exact_hatToPlus_X_smul (plusXSMul_comp_plusDifferential (χ := χ))
  intro y
  obtain ⟨y, rfl⟩ := E.surjective y
  dsimp only
  rw [← homologyMap_plusXSMul h, hE y]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, by
    rw [hatToPlusHomology, LinearMap.comp_apply, hc, LinearEquiv.coe_toLinearMap]⟩,
    fun ⟨c, hc⟩ => ⟨c, E.injective hc⟩⟩

/-- **Exactness at the target of `U` on `HF⁺`.** A class of `HF⁺` is divisible by `U` exactly when
its image under the connecting map vanishes. -/
theorem exact_X_smul_plusToHat :
    Function.Exact (fun y : H.plusHomology χ h => (X : (ZMod 2)[X]) • y) (H.plusToHat hfin h) := by
  set E := (H.plusDifferential χ).homologyRestrictScalarsEquiv (ZMod 2)
    (plusDifferential_comp_self_eq_zero h)
  have hδ := LinearMap.exact_homologyMap_homologyδ (hatDifferential_comp_self_eq_zero hfin h)
    (restrictScalars_plusDifferential_comp_self h) (plusDifferential_comp_self_eq_zero h)
    (hatToPlus_comp_hatDifferential hfin) hatToPlus_injective X_smul_plus_surjective
    exact_hatToPlus_X_smul (plusXSMul_comp_plusDifferential (χ := χ))
  intro y
  refine (hδ y).trans ⟨fun ⟨x, hx⟩ => ⟨E x, ?_⟩, fun ⟨x, hx⟩ => ⟨E.symm x, ?_⟩⟩
  · rw [← hx, homologyMap_plusXSMul h]
  · rw [homologyMap_plusXSMul h, LinearEquiv.apply_symm_apply]
    exact hx

/-- **Exactness at `HF̂`.** A class of `HF̂` vanishes in `HF⁺` exactly when it is the image of the
connecting map `HF⁺ → HF̂`. -/
theorem exact_plusToHat_hatToPlusHomology :
    Function.Exact (H.plusToHat hfin h) (H.hatToPlusHomology hfin h) := by
  have hδ := LinearMap.exact_homologyδ_homologyMap (hatDifferential_comp_self_eq_zero hfin h)
    (restrictScalars_plusDifferential_comp_self h) (plusDifferential_comp_self_eq_zero h)
    (hatToPlus_comp_hatDifferential hfin) hatToPlus_injective X_smul_plus_surjective
    exact_hatToPlus_X_smul (plusXSMul_comp_plusDifferential (χ := χ))
  intro x
  rw [hatToPlusHomology, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff]
  exact hδ x

/-- **`HF̂` vanishes exactly when `U` acts bijectively on `HF⁺`.** -/
theorem subsingleton_hatHomology_iff_bijective_X_smul_plusHomology :
    Subsingleton (H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h)) ↔
      Function.Bijective fun y : H.plusHomology χ h => (X : (ZMod 2)[X]) • y :=
  (exact_X_smul_plusToHat hfin h).subsingleton_iff_bijective (r := DistribSMul.toAddMonoidHom _ X)
    (exact_plusToHat_hatToPlusHomology hfin h) (exact_hatToPlusHomology_X_smul hfin h)

end HatPlus

/-! ### `HF⁻ → HF^∞ → HF⁺ → HF⁻` -/

section MinusPlus

/-- The homology map of the quotient `CF^∞ → CF⁺` is `HF^∞ → HF⁺`. -/
private theorem homologyMap_mkQ_eq_infinityToPlus :
    LinearMap.homologyMap H.minusLattice.mkQ _ (plusDifferential_comp_self_eq_zero h)
      (H.mkQ_comp_infinityDifferential χ) = H.infinityToPlus h := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.homologyMap_mk, infinityToPlus_mk]
  simp only [Submodule.mkQ_apply]

/-- The homology map of the inclusion `CF⁻ → CF^∞` is `HF⁻ → HF^∞`. -/
private theorem homologyMap_mapRange_eq_minusToInfinity :
    LinearMap.homologyMap _ h (restrictScalars_infinityDifferential_comp_self_eq_zero h)
      (H.mapRange_linearMap_comp_minusDifferential χ) = H.minusToInfinity h := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.homologyMap_mk, minusToInfinity_mk]

variable (H) in
/-- The connecting map `HF⁺ → HF⁻` of `0 → CF⁻ → CF^∞ → CF⁺ → 0`: the class of the image of `b`
in `CF⁺`, where `∂^∞ b` is a chain `a` with polynomial coefficients, goes to the class of `a`
(`TauCeti.HeegaardRegionSystem.plusToMinus_homologyπ`). -/
noncomputable def plusToMinus : H.plusHomology χ h →ₗ[(ZMod 2)[X]] H.minusHomology χ h where
  toAddHom := (LinearMap.homologyδ h (restrictScalars_infinityDifferential_comp_self_eq_zero h)
    (plusDifferential_comp_self_eq_zero h) (H.mapRange_linearMap_comp_minusDifferential χ)
    mapRange_algebraLinearMap_injective (Submodule.mkQ_surjective _) exact_mapRange_mkQ
    (H.mkQ_comp_infinityDifferential χ)).toAddHom
  map_smul' :=
    LinearMap.homologyδ_smul h (restrictScalars_infinityDifferential_comp_self_eq_zero h)
      (plusDifferential_comp_self_eq_zero h) (H.mapRange_linearMap_comp_minusDifferential χ)
      mapRange_algebraLinearMap_injective (Submodule.mkQ_surjective _) exact_mapRange_mkQ
      (H.mkQ_comp_infinityDifferential χ)

/-- **The connecting map `HF⁺ → HF⁻` on classes.** If `∂^∞ b` is a cycle `a` of `CF⁻` viewed in
`CF^∞`, the connecting map sends the class of the image of `b` in `CF⁺` to the class of `a`. -/
theorem plusToMinus_homologyπ {a : H.Generator →₀ (ZMod 2)[X]}
    {b : H.Generator →₀ (ZMod 2)[T;T⁻¹]}
    (hab : H.infinityDifferential χ b = Finsupp.mapRange toLaurent (map_zero _) a)
    (hb : Submodule.Quotient.mk b ∈ LinearMap.ker (H.plusDifferential χ))
    (ha : a ∈ LinearMap.ker (H.minusDifferential χ)) :
    H.plusToMinus h ((H.plusDifferential χ).homologyπ _ ⟨Submodule.Quotient.mk b, hb⟩) =
      (H.minusDifferential χ).homologyπ h ⟨a, ha⟩ :=
  LinearMap.homologyδ_homologyπ (π := H.minusLattice.mkQ) _ _ _ _ _ _ _ _
    (by simpa [coe_algebraLinearMap_eq_toLaurent] using hab) hb ha

/-- **Exactness at `HF⁺`.** A class of `HF⁺` comes from `HF^∞` exactly when its image in `HF⁻`
under the connecting map vanishes. -/
theorem exact_infinityToPlus_plusToMinus :
    Function.Exact (H.infinityToPlus h) (H.plusToMinus h) := by
  rw [← homologyMap_mkQ_eq_infinityToPlus]
  exact LinearMap.exact_homologyMap_homologyδ _ _ _ _ _ _ _ _

/-- **Exactness at `HF⁻`.** A class of `HF⁻` vanishes in `HF^∞` exactly when it is the image of the
connecting map `HF⁺ → HF⁻`. -/
theorem exact_plusToMinus_minusToInfinity :
    Function.Exact (H.plusToMinus h) (H.minusToInfinity h) := by
  rw [← homologyMap_mapRange_eq_minusToInfinity]
  exact LinearMap.exact_homologyδ_homologyMap _ _ _ _ _ _ _ _

/-- **The image of `HF⁺ → HF⁻` is the `U`-power torsion of `HF⁻`**, the reduced part
`HF⁻_red`: by exactness it is the kernel of the localization `HF⁻ → HF^∞`. -/
theorem mem_range_plusToMinus_iff (a : H.minusHomology χ h) :
    a ∈ LinearMap.range (H.plusToMinus h) ↔ ∃ k : ℕ, (X : (ZMod 2)[X]) ^ k • a = 0 := by
  rw [LinearMap.mem_range, ← minusToInfinity_eq_zero_iff h]
  exact ((exact_plusToMinus_minusToInfinity h) a).symm

end MinusPlus

end HeegaardRegionSystem

end TauCeti
