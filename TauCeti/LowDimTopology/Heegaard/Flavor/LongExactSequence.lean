/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Triangle
public import TauCeti.Algebra.Homology.SquareZero.Bockstein.Basic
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

Like the short exact sequences, the maps and the triangles only use that the differentials are
intertwined by the maps of the sequences. So they are first defined and proved for any coefficient
ring `R` and any linear maps `dm`, `di`, `dp` and `dh` of `CF⁻`, `CF^∞`, `CF⁺` and `CF̂` intertwined
in this way, from the generic connecting maps of
`TauCeti.Algebra.Homology.SquareZero.Bockstein.Basic`;
the mod-two maps and triangles are instances, and so are the integral ones of
`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence`. The sequence through `HF̂` and
`HF⁻` changes the coefficient ring from `R[X]` to `R`, so `minusToHat` is semilinear along the
constant coefficient. In the sequence through `HF̂` and `HF⁺`, the inclusion of `CF̂` is only
`R`-linear, so it is taken on `CF⁺` regarded over `R`, whose homology is `HF⁺` again
(`LinearMap.homologyRestrictScalarsEquiv`); then `U` is semilinear from `R` to `R[X]`. As a
consequence of either triangle, `HF̂` vanishes exactly when `U` acts bijectively on `HF⁻`, and
exactly when it acts bijectively on `HF⁺` (`Function.Exact.subsingleton_iff_bijective_smul`). These
corollaries, and the description of the image of `HF⁺ → HF⁻` as the `U`-power torsion of `HF⁻`,
are also proved once for any coefficients and matrix.

As throughout `TauCeti.LowDimTopology.Heegaard.MinusDifferential`, these are homologies of counts of
domains. The minus differential squaring to zero is a hypothesis, and the sequences through `HF̂`
also need the counts to be finite, so that the hat differential is the reduction of the minus
differential modulo `U`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.homologyHatToMinus`,
  `TauCeti.HeegaardRegionSystem.homologyHatToPlus`,
  `TauCeti.HeegaardRegionSystem.homologyPlusToHat` and
  `TauCeti.HeegaardRegionSystem.homologyPlusToMinus`: the Bockstein map, the map induced by the
  inclusion of `CF̂` into `CF⁺`, and the two other connecting maps, for any coefficients and matrix.
* `TauCeti.HeegaardRegionSystem.minusToHat`: the map `HF⁻ → HF̂` setting `U = 0`.
* `TauCeti.HeegaardRegionSystem.hatToMinus`: the Bockstein map `HF̂ → HF⁻`.
* `TauCeti.HeegaardRegionSystem.hatToPlusHomology`: the map `HF̂ → HF⁺`.
* `TauCeti.HeegaardRegionSystem.plusToHat`: the connecting map `HF⁺ → HF̂`.
* `TauCeti.HeegaardRegionSystem.plusToMinus`: the connecting map `HF⁺ → HF⁻`.

## Main results

* `TauCeti.HeegaardRegionSystem.exact_homologyHatToPlus_X_smul`,
  `TauCeti.HeegaardRegionSystem.exact_X_smul_homologyPlusToHat` and
  `TauCeti.HeegaardRegionSystem.exact_homologyPlusToHat_homologyHatToPlus`: the exact triangle of
  `HF̂` and `HF⁺`, for any coefficients and matrix.
* `TauCeti.HeegaardRegionSystem.homologyMap_reduceU_surjective_iff`,
  `TauCeti.HeegaardRegionSystem.subsingleton_homology_iff_bijective_X_smul_minus`,
  `TauCeti.HeegaardRegionSystem.subsingleton_homology_iff_bijective_X_smul_plus` and
  `TauCeti.HeegaardRegionSystem.mem_range_homologyPlusToMinus_iff`: the corollaries below, for any
  coefficients and matrix.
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

/-! ### Any coefficients and any matrix

The three short exact sequences hold for any coefficient ring `R` and any linear maps `dm` of
`CF⁻`, `di` of `CF^∞`, `dp` of `CF⁺` and `dh` of `CF̂` intertwined by the inclusion of `CF⁻` into
`CF^∞`, the quotient map onto `CF⁺` and setting `U = 0`
(`TauCeti.LowDimTopology.Heegaard.Flavor.ExactSequence`). So the maps of the long exact sequences
are defined here in that generality, and the exactness of the triangle of `HF̂` and `HF⁺`, which has
to be transported along `LinearMap.homologyRestrictScalarsEquiv`, is proved here once, together
with the corollaries of the triangles. The
mod-two flavors below, and the signed flavors over `ℤ`
(`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence`), are instances. -/

section Generic

variable {R : Type*} [CommRing R]
  {dm : (H.Generator →₀ R[X]) →ₗ[R[X]] H.Generator →₀ R[X]}
  {di : (H.Generator →₀ R[T;T⁻¹]) →ₗ[R[T;T⁻¹]] H.Generator →₀ R[T;T⁻¹]}
  {dp : ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) →ₗ[R[X]]
    (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R}
  {dh : (H.Generator →₀ R) →ₗ[R] H.Generator →₀ R}
  (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
    Finsupp.mapRange toLaurent (map_zero _) (dm c))
  (hdp : ∀ c, dp (Submodule.Quotient.mk c) = Submodule.Quotient.mk (di c))
  (hdh : ∀ c, Finsupp.mapRange constantCoeff (map_zero _) (dm c) =
    dh (Finsupp.mapRange constantCoeff (map_zero _) c))
  (h : dm ∘ₗ dm = 0)

variable (H) in
/-- The **Bockstein map** `H(dh) → H(dm)` of `0 → CF⁻ --U--> CF⁻ → CF̂ → 0`, as an `R`-linear
map: the class of the reduction of `b` modulo `U`, where `dm b = U a`, goes to the class of `a`. -/
noncomputable def homologyHatToMinus :
    dh.homology (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h) →ₗ[R] dm.homology h where
  toAddHom := (LinearMap.bockstein h (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)
    isRegular_X.left.isSMulRegular.finsupp reduceU_surjective exact_X_smul_reduceU
    (reduceU_comp hdh)).toAddHom
  map_smul' a x := by
    have hs := LinearMap.bockstein_smul h (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)
      isRegular_X.left.isSMulRegular.finsupp reduceU_surjective exact_X_smul_reduceU
      (reduceU_comp hdh) (Polynomial.C a) x
    rwa [constantCoeff_apply, coeff_C_zero, ← Polynomial.algebraMap_eq, algebraMap_smul] at hs

/-- **The Bockstein map on classes.** If `dm b = U a` for a cycle `a`, the Bockstein map sends the
class of the reduction of `b` modulo `U` to the class of `a`. -/
theorem homologyHatToMinus_homologyπ {a b : H.Generator →₀ R[X]} (hab : dm b = (X : R[X]) • a)
    (hb : H.reduceU b ∈ LinearMap.ker dh) (ha : a ∈ LinearMap.ker dm) :
    H.homologyHatToMinus hdh h (dh.homologyπ _ ⟨H.reduceU b, hb⟩) = dm.homologyπ h ⟨a, ha⟩ :=
  LinearMap.bockstein_homologyπ h (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)
    isRegular_X.left.isSMulRegular.finsupp reduceU_surjective exact_X_smul_reduceU
    (reduceU_comp hdh) hab hb ha

/-- **Exactness at `H(dh)`.** A class of `H(dh)` comes from `H(dm)` exactly when its Bockstein
vanishes. -/
theorem exact_homologyMap_reduceU_homologyHatToMinus :
    Function.Exact (LinearMap.homologyMap H.reduceU h _ (reduceU_comp hdh))
      (H.homologyHatToMinus hdh h) :=
  LinearMap.exact_homologyMap_bockstein h _ isRegular_X.left.isSMulRegular.finsupp
    reduceU_surjective exact_X_smul_reduceU _

/-- **Exactness at the target of the Bockstein map.** The Bocksteins are exactly the classes of
`H(dm)` killed by `U`. -/
theorem exact_homologyHatToMinus_X_smul :
    Function.Exact (H.homologyHatToMinus hdh h) (fun a : dm.homology h => (X : R[X]) • a) :=
  LinearMap.exact_bockstein_smul h _ isRegular_X.left.isSMulRegular.finsupp
    reduceU_surjective exact_X_smul_reduceU _

/-- **Exactness at the source of `H(dm) → H(dh)`.** A class of `H(dm)` vanishes in `H(dh)` exactly
when it is divisible by `U`. -/
theorem exact_X_smul_homologyMap_reduceU :
    Function.Exact (fun a : dm.homology h => (X : R[X]) • a)
      (LinearMap.homologyMap H.reduceU h (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)
        (reduceU_comp hdh)) :=
  LinearMap.exact_smul_homologyMap h _ isRegular_X.left.isSMulRegular.finsupp
    reduceU_surjective exact_X_smul_reduceU _

/-- **`H(dm) → H(dh)` is onto exactly when `H(dm)` has no `U`-torsion**: by exactness, the
Bockstein map vanishes exactly when `U` is injective on `H(dm)`. -/
theorem homologyMap_reduceU_surjective_iff :
    Function.Surjective (LinearMap.homologyMap H.reduceU h
        (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h) (reduceU_comp hdh)) ↔
      IsSMulRegular (dm.homology h) (X : R[X]) :=
  LinearMap.homologyMap_surjective_iff_isSMulRegular h _ isRegular_X.left.isSMulRegular.finsupp
    reduceU_surjective exact_X_smul_reduceU _

/-- **`H(dh)` vanishes exactly when `U` acts bijectively on `H(dm)`**, by the exact triangle of
`H(dm)` and `H(dh)`. -/
theorem subsingleton_homology_iff_bijective_X_smul_minus :
    Subsingleton (dh.homology (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)) ↔
      Function.Bijective fun a : dm.homology h => (X : R[X]) • a :=
  (exact_X_smul_homologyMap_reduceU hdh h).subsingleton_iff_bijective_smul
    (exact_homologyMap_reduceU_homologyHatToMinus hdh h) (exact_homologyHatToMinus_X_smul hdh h)

variable (H) in
/-- The map `H(dh) → H(dp)` induced by the inclusion `TauCeti.HeegaardRegionSystem.hatToPlus` of
`CF̂` into `CF⁺`, through the homology of `dp` regarded over `R`. -/
noncomputable def homologyHatToPlus :
    dh.homology (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h) →ₗ[R]
      dp.homology (comp_self_eq_zero_of_apply_mk hdi hdp h) :=
  (dp.homologyRestrictScalarsEquiv R (comp_self_eq_zero_of_apply_mk hdi hdp h)).toLinearMap ∘ₗ
    LinearMap.homologyMap H.hatToPlus _ (restrictScalars_comp_self_eq_zero_of_apply_mk hdi hdp h)
      (hatToPlus_comp hdi hdp hdh)

/-- `H(dh) → H(dp)` sends the class of a cycle `z` to the class of `hatToPlus z`. -/
@[simp]
theorem homologyHatToPlus_mk (z : LinearMap.ker dh) :
    H.homologyHatToPlus hdi hdp hdh h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.hatToPlus z,
        LinearMap.map_mem_ker_of_comp_eq _ (hatToPlus_comp hdi hdp hdh) z.property⟩ := by
  rw [homologyHatToPlus, LinearMap.comp_apply, LinearMap.homologyMap_mk,
    LinearEquiv.coe_toLinearMap, LinearMap.homologyRestrictScalarsEquiv_mk]

/-- On the homology of `dp` regarded over `R`, the map induced by multiplication by `U` is `U`
acting on the homology of `dp`. -/
theorem homologyMap_plusXSMul
    (x : (dp.restrictScalars R).homology
      (restrictScalars_comp_self_eq_zero_of_apply_mk hdi hdp h)) :
    LinearMap.homologyMap H.plusXSMul _ (comp_self_eq_zero_of_apply_mk hdi hdp h)
        (plusXSMul_comp dp) x =
      (X : R[X]) • dp.homologyRestrictScalarsEquiv R (comp_self_eq_zero_of_apply_mk hdi hdp h)
        x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.homologyMap_mk, LinearMap.homologyRestrictScalarsEquiv_mk,
    ← Submodule.Quotient.mk_smul]
  exact congrArg _ (Subtype.ext (by simp [plusXSMul_apply]))

variable (H) in
/-- The connecting map `H(dp) → H(dh)` of `0 → CF̂ → CF⁺ --U--> CF⁺ → 0`, as an `R`-linear map: the
class of `U b`, where `dp b = hatToPlus a`, goes to the class of `a`. -/
noncomputable def homologyPlusToHat :
    dp.homology (comp_self_eq_zero_of_apply_mk hdi hdp h) →ₗ[R]
      dh.homology (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h) where
  toAddHom := (LinearMap.homologyδ (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)
    (restrictScalars_comp_self_eq_zero_of_apply_mk hdi hdp h)
    (comp_self_eq_zero_of_apply_mk hdi hdp h) (hatToPlus_comp hdi hdp hdh) hatToPlus_injective
    plusXSMul_surjective exact_hatToPlus_plusXSMul (plusXSMul_comp dp)).toAddHom
  map_smul' a y := by
    have hs := LinearMap.homologyδ_smul (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)
      (restrictScalars_comp_self_eq_zero_of_apply_mk hdi hdp h)
      (comp_self_eq_zero_of_apply_mk hdi hdp h) (hatToPlus_comp hdi hdp hdh) hatToPlus_injective
      plusXSMul_surjective exact_hatToPlus_plusXSMul (plusXSMul_comp dp) a y
    have hC : (Polynomial.C a : R[X]) • y = a • y := by
      rw [← Polynomial.algebraMap_eq, algebraMap_smul]
    rwa [hC] at hs

/-- **The connecting map `H(dp) → H(dh)` on classes.** If `dp b = hatToPlus a` for a cycle `a` of
`dh`, the connecting map sends the class of `U b` to the class of `a`. -/
theorem homologyPlusToHat_homologyπ {a : H.Generator →₀ R}
    {b : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R} (hab : dp b = H.hatToPlus a)
    (hb : H.plusXSMul b ∈ LinearMap.ker dp) (ha : a ∈ LinearMap.ker dh) :
    H.homologyPlusToHat hdi hdp hdh h (dp.homologyπ _ ⟨H.plusXSMul b, hb⟩) =
      dh.homologyπ _ ⟨a, ha⟩ :=
  LinearMap.homologyδ_homologyπ (π := H.plusXSMul) _ _ _ _ _ _ _ _ hab hb ha

/-- **Exactness at the source of `U` on `H(dp)`.** A class of `H(dp)` is killed by `U` exactly when
it comes from `H(dh)`. -/
theorem exact_homologyHatToPlus_X_smul :
    Function.Exact (H.homologyHatToPlus hdi hdp hdh h)
      (fun y : dp.homology (comp_self_eq_zero_of_apply_mk hdi hdp h) => (X : R[X]) • y) := by
  set E := dp.homologyRestrictScalarsEquiv R (comp_self_eq_zero_of_apply_mk hdi hdp h)
  have hE := LinearMap.exact_homologyMap_homologyMap
    (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)
    (restrictScalars_comp_self_eq_zero_of_apply_mk hdi hdp h)
    (comp_self_eq_zero_of_apply_mk hdi hdp h) (hatToPlus_comp hdi hdp hdh) hatToPlus_injective
    plusXSMul_surjective exact_hatToPlus_plusXSMul (plusXSMul_comp dp)
  intro y
  obtain ⟨y, rfl⟩ := E.surjective y
  dsimp only
  rw [← homologyMap_plusXSMul hdi hdp h, hE y]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, by
    rw [homologyHatToPlus, LinearMap.comp_apply, hc, LinearEquiv.coe_toLinearMap]⟩,
    fun ⟨c, hc⟩ => ⟨c, E.injective hc⟩⟩

/-- **Exactness at the target of `U` on `H(dp)`.** A class of `H(dp)` is divisible by `U` exactly
when its image under the connecting map vanishes. -/
theorem exact_X_smul_homologyPlusToHat :
    Function.Exact (fun y : dp.homology (comp_self_eq_zero_of_apply_mk hdi hdp h) => (X : R[X]) • y)
      (H.homologyPlusToHat hdi hdp hdh h) := by
  set E := dp.homologyRestrictScalarsEquiv R (comp_self_eq_zero_of_apply_mk hdi hdp h)
  have hδ := LinearMap.exact_homologyMap_homologyδ
    (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)
    (restrictScalars_comp_self_eq_zero_of_apply_mk hdi hdp h)
    (comp_self_eq_zero_of_apply_mk hdi hdp h) (hatToPlus_comp hdi hdp hdh) hatToPlus_injective
    plusXSMul_surjective exact_hatToPlus_plusXSMul (plusXSMul_comp dp)
  intro y
  refine (hδ y).trans ⟨fun ⟨x, hx⟩ => ⟨E x, ?_⟩, fun ⟨x, hx⟩ => ⟨E.symm x, ?_⟩⟩
  · rw [← hx, homologyMap_plusXSMul hdi hdp h]
  · rw [homologyMap_plusXSMul hdi hdp h, LinearEquiv.apply_symm_apply]
    exact hx

/-- **Exactness at `H(dh)`.** A class of `H(dh)` vanishes in `H(dp)` exactly when it is the image
of the connecting map `H(dp) → H(dh)`. -/
theorem exact_homologyPlusToHat_homologyHatToPlus :
    Function.Exact (H.homologyPlusToHat hdi hdp hdh h) (H.homologyHatToPlus hdi hdp hdh h) := by
  have hδ := LinearMap.exact_homologyδ_homologyMap
    (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)
    (restrictScalars_comp_self_eq_zero_of_apply_mk hdi hdp h)
    (comp_self_eq_zero_of_apply_mk hdi hdp h) (hatToPlus_comp hdi hdp hdh) hatToPlus_injective
    plusXSMul_surjective exact_hatToPlus_plusXSMul (plusXSMul_comp dp)
  intro x
  rw [homologyHatToPlus, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff]
  exact hδ x

/-- **`H(dh)` vanishes exactly when `U` acts bijectively on `H(dp)`**, by the exact triangle of
`H(dh)` and `H(dp)`. -/
theorem subsingleton_homology_iff_bijective_X_smul_plus :
    Subsingleton (dh.homology (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)) ↔
      Function.Bijective
        fun y : dp.homology (comp_self_eq_zero_of_apply_mk hdi hdp h) => (X : R[X]) • y :=
  (exact_X_smul_homologyPlusToHat hdi hdp hdh h).subsingleton_iff_bijective_smul
    (exact_homologyPlusToHat_homologyHatToPlus hdi hdp hdh h)
    (exact_homologyHatToPlus_X_smul hdi hdp hdh h)

variable (H) in
/-- The connecting map `H(dp) → H(dm)` of `0 → CF⁻ → CF^∞ → CF⁺ → 0`, as an `R[X]`-linear map: the
class of the image of `b` in `CF⁺`, where `di b` is a chain `a` with polynomial coefficients, goes
to the class of `a`. -/
noncomputable def homologyPlusToMinus :
    dp.homology (comp_self_eq_zero_of_apply_mk hdi hdp h) →ₗ[R[X]] dm.homology h where
  toAddHom := (LinearMap.homologyδ h
    (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)
    (comp_self_eq_zero_of_apply_mk hdi hdp h) (mapRange_linearMap_comp hdi)
    mapRange_algebraLinearMap_injective (Submodule.mkQ_surjective _)
    exact_mapRange_algebraLinearMap_mkQ (mkQ_comp hdp)).toAddHom
  map_smul' :=
    LinearMap.homologyδ_smul h (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)
      (comp_self_eq_zero_of_apply_mk hdi hdp h) (mapRange_linearMap_comp hdi)
      mapRange_algebraLinearMap_injective (Submodule.mkQ_surjective _)
      exact_mapRange_algebraLinearMap_mkQ (mkQ_comp hdp)

/-- **The connecting map `H(dp) → H(dm)` on classes.** If `di b` is a cycle `a` of `dm` viewed in
`CF^∞`, the connecting map sends the class of the image of `b` in `CF⁺` to the class of `a`. -/
theorem homologyPlusToMinus_homologyπ {a : H.Generator →₀ R[X]} {b : H.Generator →₀ R[T;T⁻¹]}
    (hab : di b = Finsupp.mapRange toLaurent (map_zero _) a)
    (hb : Submodule.Quotient.mk b ∈ LinearMap.ker dp) (ha : a ∈ LinearMap.ker dm) :
    H.homologyPlusToMinus hdi hdp h (dp.homologyπ _ ⟨Submodule.Quotient.mk b, hb⟩) =
      dm.homologyπ h ⟨a, ha⟩ :=
  LinearMap.homologyδ_homologyπ (π := (H.minusLattice R).mkQ) _ _ _ _ _ _ _ _
    (by simpa [coe_algebraLinearMap_eq_toLaurent] using hab) hb ha

/-- **Exactness at `H(dp)`.** A class of `H(dp)` comes from `H(di)` exactly when its image in
`H(dm)` under the connecting map vanishes. -/
theorem exact_homologyMap_mkQ_homologyPlusToMinus :
    Function.Exact
      (LinearMap.homologyMap (H.minusLattice R).mkQ
        (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)
        (comp_self_eq_zero_of_apply_mk hdi hdp h) (mkQ_comp hdp))
      (H.homologyPlusToMinus hdi hdp h) :=
  LinearMap.exact_homologyMap_homologyδ _ _ _ _ _ _ _ _

/-- **Exactness at `H(dm)`.** A class of `H(dm)` vanishes in `H(di)` exactly when it is the image
of the connecting map `H(dp) → H(dm)`. -/
theorem exact_homologyPlusToMinus_homologyMap_mapRange :
    Function.Exact (H.homologyPlusToMinus hdi hdp h)
      (LinearMap.homologyMap _ h
        (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)
        (mapRange_linearMap_comp hdi)) :=
  LinearMap.exact_homologyδ_homologyMap _ _ _ _ _ _ _ _

/-- **The image of `H(dp) → H(dm)` is the `U`-power torsion of `H(dm)`**: by exactness it is the
kernel of the localization of `H(dm)` at the powers of `U`. -/
theorem mem_range_homologyPlusToMinus_iff (a : dm.homology h) :
    a ∈ LinearMap.range (H.homologyPlusToMinus hdi hdp h) ↔ ∃ k : ℕ, (X : R[X]) ^ k • a = 0 := by
  rw [LinearMap.mem_range, ← homologyMap_mapRange_eq_zero_iff hdi h]
  exact ((exact_homologyPlusToMinus_homologyMap_mapRange hdi hdp h) a).symm

end Generic

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ} (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
  (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)

/-! ### `HF⁻ --U--> HF⁻ → HF̂ → HF⁻` -/

section MinusHat

variable (H) in
/-- The map `HF⁻ → HF̂` induced by setting `U = 0`. It is semilinear along the constant coefficient
`(ZMod 2)[X] → ZMod 2`. -/
noncomputable def minusToHat :
    H.minusHomology χ h →ₛₗ[(constantCoeff : (ZMod 2)[X] →+* ZMod 2)]
      H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h) :=
  LinearMap.homologyMap H.reduceU h _ (reduceU_comp_minusDifferential hfin)

/-- `HF⁻ → HF̂` sends the class of a cycle `z` to the class of its reduction modulo `U`. -/
@[simp]
theorem minusToHat_mk (z : LinearMap.ker (H.minusDifferential χ)) :
    H.minusToHat hfin h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨H.reduceU z,
          LinearMap.map_mem_ker_of_comp_eq _ (reduceU_comp_minusDifferential hfin) z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- `HF⁻ → HF̂` sends the class of a cycle `c` to the class of its reduction modulo `U`, stated on
`LinearMap.homologyπ`. -/
theorem minusToHat_homologyπ {c : H.Generator →₀ (ZMod 2)[X]}
    (hc : c ∈ LinearMap.ker (H.minusDifferential χ)) :
    H.minusToHat hfin h ((H.minusDifferential χ).homologyπ h ⟨c, hc⟩) =
      (H.hatDifferential χ).homologyπ _ ⟨H.reduceU c,
        LinearMap.map_mem_ker_of_comp_eq _ (reduceU_comp_minusDifferential hfin) hc⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ hc

/-- `HF⁻ → HF̂` is the map induced on homology by setting `U = 0`, in the form consumed by the
generic `LinearMap.homologyMap` API outside this module. -/
theorem homologyMap_reduceU_eq_minusToHat :
    LinearMap.homologyMap H.reduceU h (hatDifferential_comp_self_eq_zero hfin h)
      (reduceU_comp_minusDifferential hfin) = H.minusToHat hfin h :=
  (rfl)

variable (H) in
/-- The **Bockstein map** `HF̂ → HF⁻`, the connecting map of `0 → CF⁻ --U--> CF⁻ → CF̂ → 0`: the
class of the reduction of `b` modulo `U`, where `∂⁻ b = U a`, goes to the class of `a`
(`TauCeti.HeegaardRegionSystem.hatToMinus_homologyπ`). -/
noncomputable def hatToMinus :
    H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h) →ₗ[ZMod 2] H.minusHomology χ h :=
  H.homologyHatToMinus (mapRange_constantCoeff_minusDifferential hfin) h

/-- **The Bockstein map on classes.** If `∂⁻ b = U a` for a cycle `a`, the Bockstein map sends the
class of the reduction of `b` modulo `U` to the class of `a`. -/
theorem hatToMinus_homologyπ {a b : H.Generator →₀ (ZMod 2)[X]}
    (hab : H.minusDifferential χ b = (X : (ZMod 2)[X]) • a)
    (hb : H.reduceU b ∈ LinearMap.ker (H.hatDifferential χ))
    (ha : a ∈ LinearMap.ker (H.minusDifferential χ)) :
    H.hatToMinus hfin h ((H.hatDifferential χ).homologyπ _ ⟨H.reduceU b, hb⟩) =
      (H.minusDifferential χ).homologyπ h ⟨a, ha⟩ :=
  homologyHatToMinus_homologyπ _ _ hab hb ha

/-- `HF̂ → HF⁻` is the Bockstein map `TauCeti.HeegaardRegionSystem.homologyHatToMinus` for the
minus differential, in the form consumed by the generic API outside this module. -/
theorem homologyHatToMinus_eq_hatToMinus :
    H.homologyHatToMinus (mapRange_constantCoeff_minusDifferential hfin) h = H.hatToMinus hfin h :=
  (rfl)

/-- **Exactness at the source of `HF⁻ → HF̂`.** A class of `HF⁻` vanishes in `HF̂` exactly when it
is divisible by `U`. -/
theorem exact_X_smul_minusToHat :
    Function.Exact (fun a : H.minusHomology χ h => (X : (ZMod 2)[X]) • a) (H.minusToHat hfin h) :=
  exact_X_smul_homologyMap_reduceU (mapRange_constantCoeff_minusDifferential hfin) h

/-- **Exactness at `HF̂`.** A class of `HF̂` comes from `HF⁻` exactly when its Bockstein
vanishes. -/
theorem exact_minusToHat_hatToMinus :
    Function.Exact (H.minusToHat hfin h) (H.hatToMinus hfin h) :=
  exact_homologyMap_reduceU_homologyHatToMinus _ _

/-- **Exactness at the target of the Bockstein map.** The Bocksteins are exactly the classes of
`HF⁻` killed by `U`. -/
theorem exact_hatToMinus_X_smul :
    Function.Exact (H.hatToMinus hfin h) (fun a : H.minusHomology χ h => (X : (ZMod 2)[X]) • a) :=
  exact_homologyHatToMinus_X_smul _ _

/-- **`HF̂` vanishes exactly when `U` acts bijectively on `HF⁻`.** -/
theorem subsingleton_hatHomology_iff_bijective_X_smul_minusHomology :
    Subsingleton (H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h)) ↔
      Function.Bijective fun a : H.minusHomology χ h => (X : (ZMod 2)[X]) • a :=
  subsingleton_homology_iff_bijective_X_smul_minus (mapRange_constantCoeff_minusDifferential hfin) h

/-- **`HF⁻ → HF̂` is onto exactly when `HF⁻` has no `U`-torsion**: by exactness, the Bockstein map
vanishes exactly when `U` is injective on `HF⁻`. -/
theorem minusToHat_surjective_iff :
    Function.Surjective (H.minusToHat hfin h) ↔
      IsSMulRegular (H.minusHomology χ h) (X : (ZMod 2)[X]) :=
  homologyMap_reduceU_surjective_iff (mapRange_constantCoeff_minusDifferential hfin) h

end MinusHat

/-! ### `HF̂ → HF⁺ --U--> HF⁺ → HF̂` -/

section HatPlus

variable (H) in
/-- The map `HF̂ → HF⁺` induced by the inclusion `TauCeti.HeegaardRegionSystem.hatToPlus` of `CF̂`
into `CF⁺` as the kernel of `U`: the class of `x` goes to the class of `U⁻¹ x`. -/
noncomputable def hatToPlusHomology :
    H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h) →ₗ[ZMod 2] H.plusHomology χ h :=
  H.homologyHatToPlus infinityDifferential_mapRange_toLaurent plusDifferential_mk
    (mapRange_constantCoeff_minusDifferential hfin) h

/-- `HF̂ → HF⁺` sends the class of a cycle `z` to the class of `hatToPlus z`. -/
@[simp]
theorem hatToPlusHomology_mk (z : LinearMap.ker (H.hatDifferential χ)) :
    H.hatToPlusHomology hfin h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.hatToPlus z,
        LinearMap.map_mem_ker_of_comp_eq _ (hatToPlus_comp_hatDifferential hfin) z.property⟩ :=
  homologyHatToPlus_mk _ _ _ _ z

/-- `HF̂ → HF⁺` sends the class of a cycle `c` to the class of `hatToPlus c`, stated on
`LinearMap.homologyπ`. -/
theorem hatToPlusHomology_homologyπ {c : H.Generator →₀ ZMod 2}
    (hc : c ∈ LinearMap.ker (H.hatDifferential χ)) :
    H.hatToPlusHomology hfin h ((H.hatDifferential χ).homologyπ _ ⟨c, hc⟩) =
      (H.plusDifferential χ).homologyπ (plusDifferential_comp_self_eq_zero h)
        ⟨H.hatToPlus c,
          LinearMap.map_mem_ker_of_comp_eq _ (hatToPlus_comp_hatDifferential hfin) hc⟩ := by
  rw [LinearMap.homologyπ_apply, LinearMap.homologyπ_apply]
  exact hatToPlusHomology_mk hfin h ⟨c, hc⟩

/-- `HF̂ → HF⁺` is the map `TauCeti.HeegaardRegionSystem.homologyHatToPlus` for the mod-two
differentials, in the form consumed by the generic API outside this module. -/
theorem homologyHatToPlus_eq_hatToPlusHomology :
    H.homologyHatToPlus infinityDifferential_mapRange_toLaurent plusDifferential_mk
      (mapRange_constantCoeff_minusDifferential hfin) h = H.hatToPlusHomology hfin h :=
  (rfl)

variable (H) in
/-- The connecting map `HF⁺ → HF̂` of `0 → CF̂ → CF⁺ --U--> CF⁺ → 0`: the class of `U b`, where
`∂⁺ b = hatToPlus a`, goes to the class of `a`
(`TauCeti.HeegaardRegionSystem.plusToHat_homologyπ`). -/
noncomputable def plusToHat :
    H.plusHomology χ h →ₗ[ZMod 2] H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h) :=
  H.homologyPlusToHat infinityDifferential_mapRange_toLaurent plusDifferential_mk
    (mapRange_constantCoeff_minusDifferential hfin) h

/-- **The connecting map `HF⁺ → HF̂` on classes.** If `∂⁺ b = hatToPlus a` for a cycle `a` of `CF̂`,
the connecting map sends the class of `U b` to the class of `a`. -/
theorem plusToHat_homologyπ {a : H.Generator →₀ ZMod 2}
    {b : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice (ZMod 2)}
    (hab : H.plusDifferential χ b = H.hatToPlus a)
    (hb : H.plusXSMul b ∈ LinearMap.ker (H.plusDifferential χ))
    (ha : a ∈ LinearMap.ker (H.hatDifferential χ)) :
    H.plusToHat hfin h ((H.plusDifferential χ).homologyπ _ ⟨H.plusXSMul b, hb⟩) =
      (H.hatDifferential χ).homologyπ _ ⟨a, ha⟩ :=
  homologyPlusToHat_homologyπ _ _ _ _ hab hb ha

/-- `HF⁺ → HF̂` is the connecting map `TauCeti.HeegaardRegionSystem.homologyPlusToHat` for the
mod-two differentials, in the form consumed by the generic API outside this module. -/
theorem homologyPlusToHat_eq_plusToHat :
    H.homologyPlusToHat infinityDifferential_mapRange_toLaurent plusDifferential_mk
      (mapRange_constantCoeff_minusDifferential hfin) h = H.plusToHat hfin h :=
  (rfl)

/-- **Exactness at the source of `U` on `HF⁺`.** A class of `HF⁺` is killed by `U` exactly when it
comes from `HF̂`. -/
theorem exact_hatToPlusHomology_X_smul :
    Function.Exact (H.hatToPlusHomology hfin h)
      (fun y : H.plusHomology χ h => (X : (ZMod 2)[X]) • y) :=
  exact_homologyHatToPlus_X_smul _ _ _ _

/-- **Exactness at the target of `U` on `HF⁺`.** A class of `HF⁺` is divisible by `U` exactly when
its image under the connecting map vanishes. -/
theorem exact_X_smul_plusToHat :
    Function.Exact (fun y : H.plusHomology χ h => (X : (ZMod 2)[X]) • y) (H.plusToHat hfin h) :=
  exact_X_smul_homologyPlusToHat _ _ _ _

/-- **Exactness at `HF̂`.** A class of `HF̂` vanishes in `HF⁺` exactly when it is the image of the
connecting map `HF⁺ → HF̂`. -/
theorem exact_plusToHat_hatToPlusHomology :
    Function.Exact (H.plusToHat hfin h) (H.hatToPlusHomology hfin h) :=
  exact_homologyPlusToHat_homologyHatToPlus _ _ _ _

/-- **`HF̂` vanishes exactly when `U` acts bijectively on `HF⁺`.** -/
theorem subsingleton_hatHomology_iff_bijective_X_smul_plusHomology :
    Subsingleton (H.hatHomology χ (hatDifferential_comp_self_eq_zero hfin h)) ↔
      Function.Bijective fun y : H.plusHomology χ h => (X : (ZMod 2)[X]) • y :=
  subsingleton_homology_iff_bijective_X_smul_plus infinityDifferential_mapRange_toLaurent
    plusDifferential_mk (mapRange_constantCoeff_minusDifferential hfin) h

end HatPlus

/-! ### `HF⁻ → HF^∞ → HF⁺ → HF⁻` -/

section MinusPlus

variable (H) in
/-- The connecting map `HF⁺ → HF⁻` of `0 → CF⁻ → CF^∞ → CF⁺ → 0`: the class of the image of `b`
in `CF⁺`, where `∂^∞ b` is a chain `a` with polynomial coefficients, goes to the class of `a`
(`TauCeti.HeegaardRegionSystem.plusToMinus_homologyπ`). -/
noncomputable def plusToMinus : H.plusHomology χ h →ₗ[(ZMod 2)[X]] H.minusHomology χ h :=
  H.homologyPlusToMinus infinityDifferential_mapRange_toLaurent plusDifferential_mk h

/-- **The connecting map `HF⁺ → HF⁻` on classes.** If `∂^∞ b` is a cycle `a` of `CF⁻` viewed in
`CF^∞`, the connecting map sends the class of the image of `b` in `CF⁺` to the class of `a`. -/
theorem plusToMinus_homologyπ {a : H.Generator →₀ (ZMod 2)[X]}
    {b : H.Generator →₀ (ZMod 2)[T;T⁻¹]}
    (hab : H.infinityDifferential χ b = Finsupp.mapRange toLaurent (map_zero _) a)
    (hb : Submodule.Quotient.mk b ∈ LinearMap.ker (H.plusDifferential χ))
    (ha : a ∈ LinearMap.ker (H.minusDifferential χ)) :
    H.plusToMinus h ((H.plusDifferential χ).homologyπ _ ⟨Submodule.Quotient.mk b, hb⟩) =
      (H.minusDifferential χ).homologyπ h ⟨a, ha⟩ :=
  homologyPlusToMinus_homologyπ _ _ _ hab hb ha

/-- `HF⁺ → HF⁻` is the connecting map `TauCeti.HeegaardRegionSystem.homologyPlusToMinus` for the
mod-two differentials, in the form consumed by the generic API outside this module. -/
theorem homologyPlusToMinus_eq_plusToMinus :
    H.homologyPlusToMinus infinityDifferential_mapRange_toLaurent plusDifferential_mk h =
      H.plusToMinus h :=
  (rfl)

/-- **Exactness at `HF⁺`.** A class of `HF⁺` comes from `HF^∞` exactly when its image in `HF⁻`
under the connecting map vanishes. -/
theorem exact_infinityToPlus_plusToMinus :
    Function.Exact (H.infinityToPlus h) (H.plusToMinus h) := by
  rw [← homologyMap_mkQ_eq_infinityToPlus]
  exact exact_homologyMap_mkQ_homologyPlusToMinus _ _ _

/-- **Exactness at `HF⁻`.** A class of `HF⁻` vanishes in `HF^∞` exactly when it is the image of the
connecting map `HF⁺ → HF⁻`. -/
theorem exact_plusToMinus_minusToInfinity :
    Function.Exact (H.plusToMinus h) (H.minusToInfinity h) := by
  rw [← homologyMap_mapRange_eq_minusToInfinity]
  exact exact_homologyPlusToMinus_homologyMap_mapRange _ _ _

/-- **The image of `HF⁺ → HF⁻` is the `U`-power torsion of `HF⁻`**, the reduced part
`HF⁻_red`: by exactness it is the kernel of the localization `HF⁻ → HF^∞`. -/
theorem mem_range_plusToMinus_iff (a : H.minusHomology χ h) :
    a ∈ LinearMap.range (H.plusToMinus h) ↔ ∃ k : ℕ, (X : (ZMod 2)[X]) ^ k • a = 0 :=
  mem_range_homologyPlusToMinus_iff _ _ h a

end MinusPlus

end HeegaardRegionSystem

end TauCeti
