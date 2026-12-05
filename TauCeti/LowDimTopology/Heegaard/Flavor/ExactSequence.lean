/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.ShortExact
public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
public import TauCeti.LowDimTopology.Heegaard.MinusDifferential
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.LinearAlgebra.Finsupp.BaseChange

/-!
# The short exact sequences relating the flavors of a Heegaard diagram

The combinatorial flavors of a Heegaard diagram
(`TauCeti.LowDimTopology.Heegaard.MinusDifferential`) are related by three short exact sequences
of chain modules, the sources of the long exact sequences relating `HF̂`, `HF⁻`, `HF^∞` and
`HF⁺`. With `U = X` acting on `CF⁻`, on `CF^∞` through
`U = T 1`, and on the quotient `CF⁺ = CF^∞ / CF⁻`, they are:

* `0 → CF⁻ → CF^∞ → CF⁺ → 0`, the inclusion of the chains with polynomial coefficients
  followed by the quotient map
  (`TauCeti.HeegaardRegionSystem.isShortExactDifferential_mapRange_toLaurent_mkQ`);
* `0 → CF⁻ --U--> CF⁻ → CF̂ → 0`, multiplication by `U` followed by setting `U = 0`
  (`TauCeti.HeegaardRegionSystem.isShortExactDifferential_X_smul_mapRange_constantCoeff`);
* `0 → CF̂ → CF⁺ --U--> CF⁺ → 0`, where a generator `x` of `CF̂` goes to the class of `U⁻¹ x`
  (`TauCeti.HeegaardRegionSystem.hatToPlus`), followed by multiplication by `U`
  (`TauCeti.HeegaardRegionSystem.isShortExactDifferential_hatToPlus_X_smul`).

So `CF̂` is both the cokernel of `U` on `CF⁻` and the kernel of `U` on `CF⁺`, on which `U` is onto
(`TauCeti.HeegaardRegionSystem.X_smul_plus_surjective`).

Each sequence is stated as an `AddMonoidHom.IsShortExactDifferential`, the form consumed by the
five lemma `AddMonoidHom.exists_mem_ker_sub_mem_range_of_exact`: the maps are injective, exact and
surjective, and they intertwine the differentials. The inclusion of `CF⁻` into `CF^∞` and the
reduction of `CF⁻` modulo `U` intertwine the differentials by
`TauCeti.HeegaardRegionSystem.infinityDifferential_mapRange_toLaurent` and
`TauCeti.HeegaardRegionSystem.mapRange_constantCoeff_minusDifferential`, and so does the inclusion
of `CF̂` into `CF⁺` (`TauCeti.HeegaardRegionSystem.apply_hatToPlus`), as a consequence of the first
two: a term `U ^ k y` of the infinity differential of `x` survives in `CF⁺` after multiplication by
`U⁻¹` only for `k = 0`, where it is a term of the hat differential. Like the reduction modulo `U`,
this needs the counts to be finite.

The three sequences, and the transfers of `∂ ∘ ∂ = 0` below, use nothing about the differentials
but these intertwinings. So they are proved for any coefficient ring `R` and any `R[X]`-linear map
`dm` of `CF⁻`, `R[T;T⁻¹]`-linear map `di` of `CF^∞` and `R`-linear map `dh` of `CF̂` that are
intertwined in this way, and any linear map `dp` of `CF⁺` induced by `di`; the maps of the
sequences are defined over any `R`. The mod-two flavors are one instance and the signed flavors
over `ℤ` (`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Basic`) another.

The definition of a short exact sequence of differential groups includes that the middle
differential squares to zero. The combinatorial counts satisfy `∂ ∘ ∂ = 0` only for some diagrams,
for instance those in which they agree with the holomorphic counts, and it is not proved here. It is
enough to know it for `CF⁻`: then the infinity differential
(`TauCeti.HeegaardRegionSystem.infinityDifferential_comp_self_eq_zero_iff`), the plus differential
(`TauCeti.HeegaardRegionSystem.plusDifferential_comp_self_eq_zero`) and, for finite counts, the hat
differential (`TauCeti.HeegaardRegionSystem.hatDifferential_comp_self_eq_zero`) square to zero,
instances of `TauCeti.HeegaardRegionSystem.comp_self_eq_zero_iff_of_apply_mapRange_toLaurent`,
`TauCeti.HeegaardRegionSystem.comp_self_eq_zero_of_apply_mk` and
`TauCeti.HeegaardRegionSystem.comp_self_eq_zero_of_mapRange_constantCoeff_apply`.

The maps of the sequences are also given as (semi)linear maps, the form consumed by the
connecting maps of `TauCeti.Algebra.Homology.SquareZero.Bockstein`, together with their exactness
and the fact that they are chain maps.

## Main definitions

* `TauCeti.HeegaardRegionSystem.hatToPlus`: the inclusion of `CF̂` into `CF⁺` as the kernel of
  `U`, sending `x` to the class of `U⁻¹ x`.
* `TauCeti.HeegaardRegionSystem.reduceU`: setting `U = 0`, the reduction `CF⁻ → CF̂`.
* `TauCeti.HeegaardRegionSystem.plusXSMul`: multiplication by `U` on `CF⁺`, from its `R`-module
  structure to its `R[X]`-module structure.

## Main results

* `TauCeti.HeegaardRegionSystem.infinityDifferential_comp_self_eq_zero_iff`,
  `TauCeti.HeegaardRegionSystem.plusDifferential_comp_self_eq_zero` and
  `TauCeti.HeegaardRegionSystem.hatDifferential_comp_self_eq_zero`: `∂ ∘ ∂ = 0` on `CF⁻` gives it on
  the other flavors; for any coefficients and matrix,
  `TauCeti.HeegaardRegionSystem.comp_self_eq_zero_iff_of_apply_mapRange_toLaurent`,
  `TauCeti.HeegaardRegionSystem.comp_self_eq_zero_of_apply_mk` and
  `TauCeti.HeegaardRegionSystem.comp_self_eq_zero_of_mapRange_constantCoeff_apply`.
* `TauCeti.HeegaardRegionSystem.apply_hatToPlus` and
  `TauCeti.HeegaardRegionSystem.plusDifferential_hatToPlus`: the inclusion of `CF̂` into `CF⁺`
  intertwines the differentials, for any coefficients and matrix and for the mod-two flavors.
* `TauCeti.HeegaardRegionSystem.exact_hatToPlus_X_smul` and
  `TauCeti.HeegaardRegionSystem.exact_hatToPlus_plusXSMul`: its image is the kernel of `U`.
* `TauCeti.HeegaardRegionSystem.exact_X_smul_reduceU` and
  `TauCeti.HeegaardRegionSystem.exact_mapRange_algebraLinearMap_mkQ`: `CF̂` is the cokernel of `U`
  on `CF⁻`, and `CF⁻` is the kernel of `CF^∞ → CF⁺`.
* `TauCeti.HeegaardRegionSystem.reduceU_comp`, `TauCeti.HeegaardRegionSystem.hatToPlus_comp`,
  `TauCeti.HeegaardRegionSystem.plusXSMul_comp`,
  `TauCeti.HeegaardRegionSystem.mapRange_linearMap_comp` and
  `TauCeti.HeegaardRegionSystem.mkQ_comp`: the (semi)linear maps of the sequences are chain maps,
  for any coefficients and matrix; for the mod-two flavors,
  `TauCeti.HeegaardRegionSystem.reduceU_comp_minusDifferential`,
  `TauCeti.HeegaardRegionSystem.hatToPlus_comp_hatDifferential` and
  `TauCeti.HeegaardRegionSystem.plusXSMul_comp_plusDifferential`.
* `TauCeti.HeegaardRegionSystem.isShortExactDifferential_mapRange_toLaurent_mkQ`,
  `TauCeti.HeegaardRegionSystem.isShortExactDifferential_X_smul_mapRange_constantCoeff` and
  `TauCeti.HeegaardRegionSystem.isShortExactDifferential_hatToPlus_X_smul`: the three short exact
  sequences, for any coefficients and matrix.
* `TauCeti.HeegaardRegionSystem.exact_homologyMap_mapRange_homologyMap_mkQ`: exactness at the
  homology of `CF^∞` of the maps induced by the first sequence, for any coefficients and matrix.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the short exact sequences
  relating `CF̂`, `CF⁻`, `CF^∞` and `CF⁺`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {R : Type*} [CommRing R]

section Reduction

variable (H) in
/-- Setting `U = 0`: the reduction `CF⁻ → CF̂`, taking the constant coefficient of each coefficient.
It is semilinear along the constant coefficient `R[X] → R`. -/
noncomputable def reduceU :
    (H.Generator →₀ R[X]) →ₛₗ[(constantCoeff : R[X] →+* R)]
      (H.Generator →₀ R) :=
  Finsupp.mapRange.linearMap (constantCoeff : R[X] →+* R).toSemilinearMap

/-- `reduceU` takes the constant coefficient of each coefficient. -/
@[simp]
theorem reduceU_apply (c : H.Generator →₀ R[X]) :
    H.reduceU c = Finsupp.mapRange constantCoeff (map_zero _) c := by
  simp [reduceU]

/-- Setting `U = 0` is onto: a chain of `CF̂` is the reduction of the same chain with constant
coefficients. -/
theorem reduceU_surjective : Function.Surjective (H.reduceU (R := R)) := fun a =>
  ⟨Finsupp.mapRange Polynomial.C (map_zero _) a, by ext x; simp⟩

/-- **`CF̂` is the cokernel of `U` on `CF⁻`.** A chain of `CF⁻` reduces to zero modulo `U` exactly
when it is divisible by `U`. -/
theorem exact_X_smul_reduceU :
    Function.Exact (fun c : H.Generator →₀ R[X] => (X : R[X]) • c) H.reduceU := by
  intro c
  refine ⟨fun hc => ⟨Finsupp.mapRange divX divX_zero c, Finsupp.ext fun x => ?_⟩, ?_⟩
  · have hx := Finsupp.ext_iff.mp hc x
    simp only [reduceU_apply, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply,
      constantCoeff_apply] at hx
    simpa [hx] using X_mul_divX_add (c x)
  · rintro ⟨d, rfl⟩
    ext x
    simp

end Reduction

section MinusToInfinity

/-- The inclusion `CF⁻ → CF^∞` of the chains with polynomial coefficients is injective. -/
theorem mapRange_algebraLinearMap_injective :
    Function.Injective (Finsupp.mapRange.linearMap
      (Algebra.linearMap R[X] R[T;T⁻¹]) :
        (H.Generator →₀ R[X]) →ₗ[R[X]] H.Generator →₀ R[T;T⁻¹]) :=
  Finsupp.mapRange_injective _ (map_zero _) toLaurent_injective

/-- **`CF⁻` is the kernel of `CF^∞ → CF⁺`.** A chain of `CF^∞` vanishes in `CF⁺` exactly when it
has polynomial coefficients. -/
theorem exact_mapRange_algebraLinearMap_mkQ :
    Function.Exact
      (Finsupp.mapRange.linearMap (Algebra.linearMap R[X] R[T;T⁻¹]) :
        (H.Generator →₀ R[X]) →ₗ[R[X]] H.Generator →₀ R[T;T⁻¹])
      (H.minusLattice (R)).mkQ := fun c => by
  simp [Submodule.Quotient.mk_eq_zero, mem_minusLattice_iff_exists,
    coe_algebraLinearMap_eq_toLaurent]

end MinusToInfinity

section HatToPlus

variable (H) in
/-- The inclusion of `CF̂` into `CF⁺ = CF^∞ / CF⁻` as the kernel of `U`: a generator `x` goes to the
class of `U⁻¹ x`. -/
noncomputable def hatToPlus :
    (H.Generator →₀ R) →ₗ[R] (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice (R) :=
  (H.minusLattice (R)).mkQ.restrictScalars (R) ∘ₗ
    Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton (R) _ (T (-1)))

/-- `hatToPlus` sends a chain `∑ aₓ x` to the class of `∑ aₓ U⁻¹ x`. -/
theorem hatToPlus_apply (c : H.Generator →₀ R) :
    H.hatToPlus c = Submodule.Quotient.mk (Finsupp.mapRange
      (fun a => LaurentPolynomial.C a * T (-1)) (by rw [map_zero, zero_mul]) c) := by
  simp only [hatToPlus, LinearMap.coe_comp, Function.comp_apply, Finsupp.mapRange.linearMap_apply,
    LinearMap.coe_restrictScalars, Submodule.mkQ_apply]
  congr 1
  ext x
  simp [LaurentPolynomial.smul_eq_C_mul]

/-- `hatToPlus` sends `a x` to the class of `a U⁻¹ x`. -/
@[simp]
theorem hatToPlus_single (x : H.Generator) (a : R) :
    H.hatToPlus (Finsupp.single x a) =
      Submodule.Quotient.mk (Finsupp.single x (LaurentPolynomial.C a * T (-1))) := by
  rw [hatToPlus_apply, Finsupp.mapRange_single]

/-- The inclusion of `CF̂` into `CF⁺` is injective: no nonzero multiple of `U⁻¹ x` has polynomial
coefficients. -/
theorem hatToPlus_injective : Function.Injective (H.hatToPlus (R := R)) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  rw [hatToPlus_apply, Submodule.Quotient.mk_eq_zero, mem_minusLattice_iff] at hc
  ext x
  obtain ⟨p, hp⟩ := hc x
  rw [Finsupp.mapRange_apply] at hp
  exact ((C_mul_T_eq_toLaurent_iff (by norm_num)).mp hp.symm).1

/-- `U` kills the image of `CF̂` in `CF⁺`: `U · U⁻¹ x = x` has polynomial coefficients. -/
@[simp]
theorem X_smul_hatToPlus (c : H.Generator →₀ R) : (X : R[X]) • H.hatToPlus c = 0 := by
  rw [hatToPlus_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    mem_minusLattice_iff]
  intro x
  rw [Finsupp.smul_apply, X_smul_eq_T_one_mul, Finsupp.mapRange_apply, ← mul_assoc,
    T_mul_mul_T_neg]
  exact ⟨Polynomial.C (c x), toLaurent_C _⟩

/-- **`CF̂` is the kernel of `U` on `CF⁺`.** A class in `CF⁺` is killed by `U` exactly when it lies
in the image of `hatToPlus`. -/
theorem exact_hatToPlus_X_smul :
    Function.Exact H.hatToPlus
      fun y : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice (R) =>
        (X : R[X]) • y := by
  intro y
  refine ⟨fun hy => ?_, fun ⟨c, hc⟩ => hc ▸ X_smul_hatToPlus c⟩
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
  simp only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    mem_minusLattice_iff, Finsupp.smul_apply, X_smul_eq_T_one_mul,
    T_one_mul_mem_range_toLaurent_iff] at hy
  refine ⟨Finsupp.mapRange (fun f => f.coeff (-1))
    (by rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]) c, ?_⟩
  rw [hatToPlus_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_minusLattice_iff]
  intro x
  obtain ⟨p, hp⟩ := hy x
  refine ⟨-p, ?_⟩
  rw [Finsupp.sub_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply, map_neg]
  linear_combination -hp

/-- On `CF⁺`, `U` is onto: the class of `c` is `U` times the class of `U⁻¹ c`. -/
theorem X_smul_plus_surjective :
    Function.Surjective
      fun y : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice (R) =>
        (X : R[X]) • y := by
  intro y
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
  refine ⟨Submodule.Quotient.mk ((T (-1) : R[T;T⁻¹]) • c), ?_⟩
  dsimp only
  rw [← Submodule.Quotient.mk_smul, Submodule.mkQ_apply]
  congr 1
  ext x
  rw [Finsupp.smul_apply, X_smul_eq_T_one_mul, Finsupp.smul_apply, smul_eq_mul,
    ← mul_assoc, ← T_add]
  simp

variable (H) in
/-- Multiplication by `U` on `CF⁺`, from its `R`-module structure to its
`R[X]`-module structure: the map `CF⁺ --U--> CF⁺` of `0 → CF̂ → CF⁺ --U--> CF⁺ → 0`, whose
first map `hatToPlus` is only `R`-linear. -/
noncomputable def plusXSMul :
    ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice (R))
      →ₛₗ[(Polynomial.C : R →+* R[X])]
      ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice (R)) where
  toFun y := (X : R[X]) • y
  map_add' := smul_add _
  map_smul' a y := by
    rw [← Polynomial.algebraMap_eq, algebraMap_smul, smul_comm]

/-- `plusXSMul` is multiplication by `U`. -/
@[simp]
theorem plusXSMul_apply (y : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice (R)) :
    H.plusXSMul y = (X : R[X]) • y := by
  simp [plusXSMul]

/-- `plusXSMul` is onto, since `U` is onto on `CF⁺`. -/
theorem plusXSMul_surjective : Function.Surjective (H.plusXSMul (R := R)) := by
  convert X_smul_plus_surjective (H := H) using 1
  exact funext plusXSMul_apply

/-- **`CF̂` is the kernel of `plusXSMul`**, since it is the kernel of `U` on `CF⁺`. -/
theorem exact_hatToPlus_plusXSMul : Function.Exact (H.hatToPlus (R := R)) H.plusXSMul := by
  convert exact_hatToPlus_X_smul (H := H) using 1
  exact funext plusXSMul_apply

/-- The class in `CF⁺` of `U⁻¹` times a chain `c` of `CF⁻` is the image under `hatToPlus` of the
reduction of `c` modulo `U`: the terms of `c` divisible by `U` become polynomial after
multiplication by `U⁻¹`. -/
theorem hatToPlus_reduceU (c : H.Generator →₀ R[X]) :
    H.hatToPlus (H.reduceU c) =
      Submodule.Quotient.mk ((T (-1) : R[T;T⁻¹]) • Finsupp.mapRange toLaurent (map_zero _) c) := by
  rw [hatToPlus_apply, Submodule.Quotient.eq, mem_minusLattice_iff]
  intro x
  refine ⟨-(c x).divX, ?_⟩
  simp only [reduceU_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply,
    Finsupp.smul_apply, smul_eq_mul, constantCoeff_apply, map_neg]
  linear_combination toLaurent_mul_T_neg_one (c x)

end HatToPlus

section Generic

/-! ### Any coefficients and any matrix

The transfers of `∂ ∘ ∂ = 0` and the three short exact sequences only use that the inclusion
of `CF⁻` into `CF^∞`, and setting `U = 0`, intertwine the differentials. So they are stated here
for any linear maps `dm` of `CF⁻`, `di` of `CF^∞` and `dh` of `CF̂` over any commutative ring `R`
which are intertwined in this way. The mod-two flavors below, and the signed flavors over `ℤ`
(`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Basic`), are instances. -/

variable
  {dm : (H.Generator →₀ R[X]) →ₗ[R[X]] H.Generator →₀ R[X]}
  {di : (H.Generator →₀ R[T;T⁻¹]) →ₗ[R[T;T⁻¹]] H.Generator →₀ R[T;T⁻¹]}
  {dp : ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) →ₗ[R[X]]
    (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R}
  {dh : (H.Generator →₀ R) →ₗ[R] H.Generator →₀ R}

/-- A linear map `di` of `CF^∞` that agrees on `CF⁻` with a linear map `dm` of `CF⁻` squares to
zero exactly when `dm` does: `CF^∞` is `CF⁻` with `U` inverted. -/
theorem comp_self_eq_zero_iff_of_apply_mapRange_toLaurent
    (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (dm c)) :
    di ∘ₗ di = 0 ↔ dm ∘ₗ dm = 0 := by
  have key (c : H.Generator →₀ R[X]) :
      di (di (Finsupp.mapRange toLaurent (map_zero _) c)) =
        Finsupp.mapRange toLaurent (map_zero _) (dm (dm c)) := by
    rw [hdi, hdi]
  constructor
  · intro h
    refine LinearMap.ext fun c => Finsupp.mapRange_injective _ (map_zero _) toLaurent_injective ?_
    simpa [← key] using LinearMap.congr_fun h (Finsupp.mapRange toLaurent (map_zero _) c)
  · intro h
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    have hx : Finsupp.single x (1 : R[T;T⁻¹]) =
        Finsupp.mapRange toLaurent (map_zero _) (Finsupp.single x 1) := by
      rw [Finsupp.mapRange_single, map_one]
    simpa [hx, key, -Finsupp.mapRange_single] using
      congr_arg (Finsupp.mapRange toLaurent (map_zero _))
        (LinearMap.congr_fun h (Finsupp.single x 1))

/-- If a linear map `dm` of `CF⁻` squares to zero, so does a linear map `dp` of
`CF⁺ = CF^∞ / CF⁻` induced by a linear map `di` of `CF^∞` agreeing with `dm` on `CF⁻`. -/
theorem comp_self_eq_zero_of_apply_mk
    (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (dm c))
    (hdp : ∀ c, dp (Submodule.Quotient.mk c) = Submodule.Quotient.mk (di c))
    (h : dm ∘ₗ dm = 0) : dp ∘ₗ dp = 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simpa [hdp] using congr_arg Submodule.Quotient.mk
    (LinearMap.congr_fun ((comp_self_eq_zero_iff_of_apply_mapRange_toLaurent hdi).mpr h) c)

/-- If a linear map `dm` of `CF⁻` squares to zero, so does a linear map `dh` of `CF̂` into which
setting `U = 0` carries it: `dh` is the base change of `dm` along `constantCoeff`. -/
theorem comp_self_eq_zero_of_mapRange_constantCoeff_apply
    (hdh : ∀ c, Finsupp.mapRange constantCoeff (map_zero _) (dm c) =
      dh (Finsupp.mapRange constantCoeff (map_zero _) c))
    (h : dm ∘ₗ dm = 0) : dh ∘ₗ dh = 0 :=
  LinearMap.comp_self_eq_zero_of_comp_mapRange constantCoeff constantCoeff_surjective
    (LinearMap.ext fun c => (hdh c).symm) h

/-- **`0 → CF⁻ → CF^∞ → CF⁺ → 0`.** If a linear map `dm` of `CF⁻` squares to zero and a linear
map `di` of `CF^∞` agrees with it on `CF⁻`, the inclusion of the chains with polynomial
coefficients and the quotient map form a short exact sequence of differential groups, for a
linear map `dp` of `CF⁺ = CF^∞ / CF⁻` induced by `di`. -/
theorem isShortExactDifferential_mapRange_toLaurent_mkQ
    (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (dm c))
    (hdp : ∀ c, dp (Submodule.Quotient.mk c) = Submodule.Quotient.mk (di c))
    (h : dm ∘ₗ dm = 0) :
    AddMonoidHom.IsShortExactDifferential
      (Finsupp.mapRange.addMonoidHom (toLaurent : R[X] →+* R[T;T⁻¹]).toAddMonoidHom)
      (H.minusLattice R).mkQ.toAddMonoidHom dm.toAddMonoidHom di.toAddMonoidHom
      dp.toAddMonoidHom where
  square_zero c :=
    LinearMap.congr_fun ((comp_self_eq_zero_iff_of_apply_mapRange_toLaurent hdi).mpr h) c
  injective := Finsupp.mapRange_injective _ (map_zero _) toLaurent_injective
  exact c := by
    simp only [LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_minusLattice_iff_exists, Set.mem_range, Finsupp.mapRange.addMonoidHom_apply,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  surjective := Submodule.mkQ_surjective _
  comm_left c := hdi c
  comm_right c := (hdp c).symm

/-- **`0 → CF⁻ --U--> CF⁻ → CF̂ → 0`.** If a linear map `dm` of `CF⁻` squares to zero and setting
`U = 0` carries it into a linear map `dh` of `CF̂`, multiplication by `U` and setting `U = 0` form a
short exact sequence of differential groups. -/
theorem isShortExactDifferential_X_smul_mapRange_constantCoeff
    (hdh : ∀ c, Finsupp.mapRange constantCoeff (map_zero _) (dm c) =
      dh (Finsupp.mapRange constantCoeff (map_zero _) c))
    (h : dm ∘ₗ dm = 0) :
    AddMonoidHom.IsShortExactDifferential
      (DistribSMul.toAddMonoidHom _ (X : R[X]))
      (Finsupp.mapRange.addMonoidHom (constantCoeff : R[X] →+* R).toAddMonoidHom)
      dm.toAddMonoidHom dm.toAddMonoidHom dh.toAddMonoidHom where
  square_zero c := LinearMap.congr_fun h c
  injective := isRegular_X.left.isSMulRegular.finsupp
  exact c := by
    refine ⟨fun hc => ⟨Finsupp.mapRange divX divX_zero c, Finsupp.ext fun x => ?_⟩, ?_⟩
    · have hx := Finsupp.ext_iff.mp hc x
      simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Finsupp.coe_zero, Pi.zero_apply,
        constantCoeff_apply] at hx
      simpa [hx] using X_mul_divX_add (c x)
    · rintro ⟨d, rfl⟩
      ext x
      simp
  surjective a := ⟨Finsupp.mapRange Polynomial.C (map_zero _) a, by ext x; simp⟩
  comm_left c := map_smul dm _ c
  comm_right c := hdh c

/-- **The inclusion of `CF̂` into `CF⁺` intertwines the differentials.** If a linear map `di` of
`CF^∞` agrees on `CF⁻` with a linear map `dm` of `CF⁻`, a linear map `dp` of `CF⁺` is induced by
`di`, and setting `U = 0` carries `dm` into a linear map `dh` of `CF̂`, then `dp` of the class of
`U⁻¹ c` is the class of `U⁻¹ dh c`: a term `U ^ k y` of `di` survives in `CF⁺` after
multiplication by `U⁻¹` only for `k = 0`, where it is a term of `dh`. -/
theorem apply_hatToPlus
    (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (dm c))
    (hdp : ∀ c, dp (Submodule.Quotient.mk c) = Submodule.Quotient.mk (di c))
    (hdh : ∀ c, Finsupp.mapRange constantCoeff (map_zero _) (dm c) =
      dh (Finsupp.mapRange constantCoeff (map_zero _) c))
    (c : H.Generator →₀ R) : dp (H.hatToPlus c) = H.hatToPlus (dh c) := by
  obtain ⟨c, rfl⟩ := H.reduceU_surjective c
  have hc : dh (H.reduceU c) = H.reduceU (dm c) := by simpa using (hdh c).symm
  rw [hc, hatToPlus_reduceU, hatToPlus_reduceU, hdp, map_smul, hdi]

/-- **`0 → CF̂ → CF⁺ --U--> CF⁺ → 0`.** If a linear map `dm` of `CF⁻` squares to zero, a linear
map `di` of `CF^∞` agrees with it on `CF⁻`, a linear map `dp` of `CF⁺` is induced by `di`, and
setting `U = 0` carries `dm` into a linear map `dh` of `CF̂`, then the inclusion of `CF̂` into `CF⁺`
as the kernel of `U` and multiplication by `U` form a short exact sequence of differential
groups. -/
theorem isShortExactDifferential_hatToPlus_X_smul
    (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (dm c))
    (hdp : ∀ c, dp (Submodule.Quotient.mk c) = Submodule.Quotient.mk (di c))
    (hdh : ∀ c, Finsupp.mapRange constantCoeff (map_zero _) (dm c) =
      dh (Finsupp.mapRange constantCoeff (map_zero _) c))
    (h : dm ∘ₗ dm = 0) :
    AddMonoidHom.IsShortExactDifferential H.hatToPlus.toAddMonoidHom
      (DistribSMul.toAddMonoidHom _ (X : R[X])) dh.toAddMonoidHom dp.toAddMonoidHom
      dp.toAddMonoidHom where
  square_zero c := LinearMap.congr_fun (comp_self_eq_zero_of_apply_mk hdi hdp h) c
  injective := hatToPlus_injective
  exact := exact_hatToPlus_X_smul
  surjective := X_smul_plus_surjective
  comm_left c := apply_hatToPlus hdi hdp hdh c
  comm_right c := (map_smul dp _ c).symm

/-! The maps of the sequences as chain maps, in the (semi)linear form consumed by
`TauCeti.Algebra.Homology.SquareZero.Bockstein`, and the transfers of `∂ ∘ ∂ = 0` to `CF^∞` and
`CF⁺` regarded over smaller rings. -/

/-- The inclusion `CF⁻ → CF^∞` intertwines a linear map `dm` of `CF⁻` with a linear map `di` of
`CF^∞` agreeing with it on `CF⁻`, as a composition of `R[X]`-linear maps. -/
theorem mapRange_linearMap_comp
    (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (dm c)) :
    Finsupp.mapRange.linearMap (Algebra.linearMap R[X] R[T;T⁻¹]) ∘ₗ dm =
      di.restrictScalars R[X] ∘ₗ Finsupp.mapRange.linearMap (Algebra.linearMap R[X] R[T;T⁻¹]) :=
  LinearMap.ext fun c => by
    simp only [LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply,
      coe_algebraLinearMap_eq_toLaurent, LinearMap.restrictScalars_apply, hdi]

/-- The quotient map `CF^∞ → CF⁺` intertwines a linear map `di` of `CF^∞` with a linear map `dp`
of `CF⁺` induced by it, as a composition of `R[X]`-linear maps. -/
theorem mkQ_comp (hdp : ∀ c, dp (Submodule.Quotient.mk c) = Submodule.Quotient.mk (di c)) :
    (H.minusLattice R).mkQ ∘ₗ di.restrictScalars R[X] = dp ∘ₗ (H.minusLattice R).mkQ :=
  LinearMap.ext fun c => (hdp c).symm

/-- If a linear map `dm` of `CF⁻` squares to zero, so does a linear map `di` of `CF^∞` agreeing
with it on `CF⁻`, viewed as an `R[X]`-linear map. -/
theorem restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent
    (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (dm c))
    (h : dm ∘ₗ dm = 0) : di.restrictScalars R[X] ∘ₗ di.restrictScalars R[X] = 0 := by
  rw [← LinearMap.restrictScalars_comp,
    (comp_self_eq_zero_iff_of_apply_mapRange_toLaurent hdi).mpr h, LinearMap.restrictScalars_zero]

/-- If a linear map `dm` of `CF⁻` squares to zero, so does a linear map `dp` of `CF⁺` induced by a
linear map `di` of `CF^∞` agreeing with `dm` on `CF⁻`, viewed as an `R`-linear map. -/
theorem restrictScalars_comp_self_eq_zero_of_apply_mk
    (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (dm c))
    (hdp : ∀ c, dp (Submodule.Quotient.mk c) = Submodule.Quotient.mk (di c))
    (h : dm ∘ₗ dm = 0) : dp.restrictScalars R ∘ₗ dp.restrictScalars R = 0 := by
  rw [← LinearMap.restrictScalars_comp, comp_self_eq_zero_of_apply_mk hdi hdp h,
    LinearMap.restrictScalars_zero]

/-- The inclusion of `CF̂` into `CF⁺` is a chain map, as a composition of `R`-linear maps, under
the hypotheses of `TauCeti.HeegaardRegionSystem.apply_hatToPlus`. -/
theorem hatToPlus_comp
    (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (dm c))
    (hdp : ∀ c, dp (Submodule.Quotient.mk c) = Submodule.Quotient.mk (di c))
    (hdh : ∀ c, Finsupp.mapRange constantCoeff (map_zero _) (dm c) =
      dh (Finsupp.mapRange constantCoeff (map_zero _) c)) :
    H.hatToPlus ∘ₗ dh = dp.restrictScalars R ∘ₗ H.hatToPlus :=
  LinearMap.ext fun c => (apply_hatToPlus hdi hdp hdh c).symm

/-- Setting `U = 0` is a chain map from a linear map `dm` of `CF⁻` to a linear map `dh` of `CF̂`
into which it carries `dm`, as a composition of semilinear maps. -/
theorem reduceU_comp
    (hdh : ∀ c, Finsupp.mapRange constantCoeff (map_zero _) (dm c) =
      dh (Finsupp.mapRange constantCoeff (map_zero _) c)) :
    H.reduceU ∘ₛₗ dm = dh ∘ₛₗ H.reduceU :=
  LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, reduceU_apply, reduceU_apply]
    exact hdh c

variable (dp) in
/-- Multiplication by `U` on `CF⁺` is a chain map for any `R[X]`-linear map `dp` of `CF⁺`, as a
semilinear map from `CF⁺` over `R`. -/
theorem plusXSMul_comp : H.plusXSMul ∘ₛₗ dp.restrictScalars R = dp ∘ₛₗ H.plusXSMul :=
  LinearMap.ext fun y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, plusXSMul_apply, plusXSMul_apply,
      LinearMap.restrictScalars_apply, map_smul]

/-- **Exactness at `H(di)`.** Under the hypotheses of
`TauCeti.HeegaardRegionSystem.isShortExactDifferential_mapRange_toLaurent_mkQ`, the maps induced on
homology by the inclusion `CF⁻ → CF^∞` and the quotient map `CF^∞ → CF⁺` are exact: a class of
`H(di)` vanishes in `H(dp)` exactly when it comes from `H(dm)`. -/
theorem exact_homologyMap_mapRange_homologyMap_mkQ
    (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (dm c))
    (hdp : ∀ c, dp (Submodule.Quotient.mk c) = Submodule.Quotient.mk (di c))
    (h : dm ∘ₗ dm = 0) :
    Function.Exact
      (LinearMap.homologyMap _ h
        (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)
        (mapRange_linearMap_comp hdi))
      (LinearMap.homologyMap (H.minusLattice R).mkQ
        (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)
        (comp_self_eq_zero_of_apply_mk hdi hdp h) (mkQ_comp hdp)) := by
  -- The additive maps underlying `di` and its restriction of scalars agree.
  have hd : (di.restrictScalars R[X]).toAddMonoidHom = di.toAddMonoidHom :=
    AddMonoidHom.ext fun c => by simp
  refine LinearMap.exact_homologyMap_of_isShortExactDifferential _ _ _ _ _ _ _ ?_
  rw [Finsupp.mapRange.linearMap_toAddMonoidHom, algebraLinearMap_toAddMonoidHom, hd]
  exact isShortExactDifferential_mapRange_toLaurent_mkQ hdi hdp h

end Generic

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ}

section SquareZero

/-- The infinity differential squares to zero exactly when the minus differential does: `CF^∞` is
`CF⁻` with `U` inverted. -/
theorem infinityDifferential_comp_self_eq_zero_iff :
    H.infinityDifferential χ ∘ₗ H.infinityDifferential χ = 0 ↔
      H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0 :=
  comp_self_eq_zero_iff_of_apply_mapRange_toLaurent infinityDifferential_mapRange_toLaurent

/-- If the minus differential squares to zero, so does the plus differential. -/
theorem plusDifferential_comp_self_eq_zero
    (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.plusDifferential χ ∘ₗ H.plusDifferential χ = 0 :=
  comp_self_eq_zero_of_apply_mk infinityDifferential_mapRange_toLaurent plusDifferential_mk h

/-- If the minus differential squares to zero, so does the plus differential viewed as a
`ZMod 2`-linear map. -/
theorem restrictScalars_plusDifferential_comp_self_eq_zero
    (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    (H.plusDifferential χ).restrictScalars (ZMod 2) ∘ₗ
        (H.plusDifferential χ).restrictScalars (ZMod 2) = 0 :=
  restrictScalars_comp_self_eq_zero_of_apply_mk infinityDifferential_mapRange_toLaurent
    plusDifferential_mk h

/-- If the minus differential squares to zero and the counts are finite, the hat differential
squares to zero: it is the reduction of the minus differential modulo `U`. -/
theorem hatDifferential_comp_self_eq_zero (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
    (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0 :=
  comp_self_eq_zero_of_mapRange_constantCoeff_apply (mapRange_constantCoeff_minusDifferential hfin)
    h

end SquareZero

section Intertwining

/-- **The inclusion of `CF̂` into `CF⁺` intertwines the differentials.** When the counts are
finite, the plus differential of the class of `U⁻¹ x` is the class of `U⁻¹` times the hat
differential of `x`: a term `U ^ k y` of the infinity differential of `x` survives in `CF⁺` after
multiplication by `U⁻¹` only for `k = 0`, and the domains with `n_z(D) = 0` are those counted by
the hat differential. -/
theorem plusDifferential_hatToPlus (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
    (c : H.Generator →₀ ZMod 2) :
    H.plusDifferential χ (H.hatToPlus c) = H.hatToPlus (H.hatDifferential χ c) :=
  apply_hatToPlus infinityDifferential_mapRange_toLaurent plusDifferential_mk
    (mapRange_constantCoeff_minusDifferential hfin) c

/-- The inclusion of `CF̂` into `CF⁺` is a chain map, as a composition of linear maps. -/
theorem hatToPlus_comp_hatDifferential (hfin : ∀ x y, (H.minusDomains χ x y).Finite) :
    H.hatToPlus ∘ₗ H.hatDifferential χ =
      (H.plusDifferential χ).restrictScalars (ZMod 2) ∘ₗ H.hatToPlus :=
  hatToPlus_comp infinityDifferential_mapRange_toLaurent plusDifferential_mk
    (mapRange_constantCoeff_minusDifferential hfin)

/-- Setting `U = 0` is a chain map from `CF⁻` to `CF̂` when the counts are finite, as a composition
of semilinear maps. -/
theorem reduceU_comp_minusDifferential (hfin : ∀ x y, (H.minusDomains χ x y).Finite) :
    H.reduceU ∘ₛₗ H.minusDifferential χ = H.hatDifferential χ ∘ₛₗ H.reduceU :=
  reduceU_comp (mapRange_constantCoeff_minusDifferential hfin)

/-- Multiplication by `U` on `CF⁺` is a chain map, as a semilinear map from `CF⁺` over `ZMod 2`. -/
theorem plusXSMul_comp_plusDifferential :
    H.plusXSMul ∘ₛₗ (H.plusDifferential χ).restrictScalars (ZMod 2) =
      H.plusDifferential χ ∘ₛₗ H.plusXSMul :=
  plusXSMul_comp _

end Intertwining

end HeegaardRegionSystem

end TauCeti
