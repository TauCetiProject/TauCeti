/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Bialgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Complex
public import TauCeti.Algebra.Coalgebra.Comodule.Hom
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Hochschild cohomology of a comodule

Let `H` be a bialgebra over a commutative ring `R` and `M` a right `H`-comodule with coaction `ρ`.
The Hochschild complex `TauCeti.Comodule.hochschildComplex R H M` of
`TauCeti/Algebra/Coalgebra/Comodule/Hochschild/Complex.lean` has the cochains
`Cⁿ(H, M) = M ⊗ H^⊗n` in degree `n`, bracketed to the left, and the differential
`TauCeti.Comodule.hochschildDifferential`, the alternating sum `∑ᵢ (-1)ⁱ δᵢ` of the `n + 2` cofaces
`δᵢ : Cⁿ(H, M) → Cⁿ⁺¹(H, M)`:

* `δ₀` applies `ρ` to the coefficient factor;
* for `1 ≤ i ≤ n`, `δᵢ` applies the comultiplication `Δ` to the `i`-th factor of `H`;
* `δₙ₊₁` appends the unit `1` of `H` at the end.

This file defines the cohomology `cohomology R H M n` of this complex, makes the complex
functorial in coefficient morphisms, which act on the first tensor factor (`cochainComplexMap`),
and identifies its cohomology in degree zero with the invariants `Mᴴ = {m | ρ m = m ⊗ 1}`,
naturally in `M` (`cohomologyZeroIso`).

For the coordinate Hopf algebra `H = O(G)` of an affine group scheme, an element of `Cⁿ(H, M)` is
a regular function of `n` points of `G` with values in `M`, and the differential is the
inhomogeneous differential of group cohomology. The Hochschild complex is the invariant complex of
the cofree resolution `M → M ⊗ H → M ⊗ H ⊗ H → ⋯`; when `H` is flat over `R` its cohomology is the
rational cohomology `Hⁿ(G, M)`, the right derived functors of `M ↦ Mᴴ` (Jantzen, I.4.14–4.16).
That comparison, which needs the acyclicity of cofree comodules, is not part of this file.

## Main definitions

* `TauCeti.Comodule.Cohomology.cohomology`: the cohomology of the Hochschild complex.
* `TauCeti.Comodule.Cohomology.cochainsMap`: the map on cochains induced by a comodule morphism.
* `TauCeti.Comodule.Cohomology.cochainComplexMap`: the cochain map induced by a comodule morphism.
* `TauCeti.Comodule.Cohomology.cocyclesMk`: a cochain with zero differential, as a cocycle.
* `TauCeti.Comodule.Cohomology.cohomologyZeroIso`: the degree-zero cohomology is `Mᴴ`.

## Main results

* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_iff`: vanishing is equivalent to every
  positive-degree cocycle being a coboundary.
* `TauCeti.Comodule.Cohomology.exists_homologyπ_cocyclesMk_eq`: every cohomology class is the
  class of a cocycle.
* `TauCeti.Comodule.Cohomology.homologyπ_cocyclesMk_eq_iff`: two cocycles have the same class
  exactly when they differ by a coboundary.

* `TauCeti.Comodule.Cohomology.hochschildDifferential_comp_cochainsMap`: the maps induced on
  cochains by a comodule morphism commute with the differential.
* `TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom`: the identification of
  `H⁰` with `Mᴴ` is natural in `M`.

## Implementation notes

The naturality of the differential in the comodule is proved by recursion on the degree:
`TauCeti.Comodule.hochschildDifferential_succ_tmul` expresses the differential in degree `n + 1`
through the differential in degree `n` and the reduced comultiplication
`h ↦ Δ h - 1 ⊗ h - h ⊗ 1` of the last factor, which is natural in the other factors.

The coefficient universe may be larger than the universe of `H`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§4.14–4.16.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v w

-- Instantiate the recursive cochain API at the carrier universe `max v w`, so that the
-- cohomology functor and the cofree vanishing theorem use the same universe parameters.

variable (R : Type u) [CommRing R]

section HochschildComplex

variable (H : Type v) [Semiring H] [Bialgebra R H]
variable (M : Type (max v w)) [AddCommGroup M] [Module R M] [Comodule R H M]

/-! ### The reduced comultiplication of the last factor -/

section LastFactor

variable {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

variable (X) in
/-- The reduced comultiplication of the last tensor factor of `X ⊗ H`. -/
private noncomputable def lastComul : X ⊗[R] H →ₗ[R] (X ⊗[R] H) ⊗[R] H :=
  cofreeCoact R H X - ((TensorProduct.mk R X H).flip 1).rTensor H -
    (TensorProduct.mk R (X ⊗[R] H) H).flip 1

private theorem lastComul_tmul (x : X) (h : H) :
    lastComul R H X (x ⊗ₜ h) =
      (TensorProduct.assoc R X H H).symm (x ⊗ₜ Coalgebra.comul h) - (x ⊗ₜ 1) ⊗ₜ h -
        (x ⊗ₜ h) ⊗ₜ 1 := by
  simp [lastComul, cofreeCoact_tmul]

/-- The reduced comultiplication of the last factor is natural in the other factors. -/
private theorem lastComul_comp_rTensor (f : X →ₗ[R] Y) :
    lastComul R H Y ∘ₗ f.rTensor H = (f.rTensor H).rTensor H ∘ₗ lastComul R H X := by
  refine TensorProduct.ext' fun x h ↦ ?_
  simp only [LinearMap.comp_apply, lastComul_tmul, LinearMap.rTensor_tmul, map_sub]
  rw [LinearMap.rTensor_def, LinearMap.rTensor_def, TensorProduct.map_map_assoc_symm]
  simp

end LastFactor

/-- The Hochschild differential in degree `n + 1` is the differential in degree `n` tensored
with `H`, plus `(-1)ⁿ⁺¹` times the reduced comultiplication of the last factor. -/
private theorem hochschildDifferential_succ_eq (n : ℕ) :
    hochschildDifferential.{u, v, max v w} R H M (n + 1) = (hochschildDifferential.{u, v, max v w} R
      H M n).rTensor H +
      ((-1 : R) ^ (n + 1)) • lastComul R H (hochschildCochains.{u, v, max v w} R H M n) :=
  TensorProduct.ext' fun x h ↦ by
    rw [hochschildDifferential_succ_tmul]
    simp [lastComul_tmul]

/-! ### The cohomology of the Hochschild complex -/

/-- The `n`-th cohomology `Hⁿ(H, M)` of the Hochschild complex of `M`. -/
noncomputable abbrev cohomology (n : ℕ) : ModuleCat.{max v w} R :=
  (hochschildComplex.{u, v, max v w} R H M).homology n

/-- The kernel of the differential `M → M ⊗ H` of the complex is the module of invariants. The
kernels agree since `(hochschildComplex R H M).d 0 1` is
`ModuleCat.ofHom (hochschildDifferential R H M 0)` (`hochschildComplex_d`). -/
private noncomputable def kernelEquivFixed :
    LinearMap.ker ((hochschildComplex.{u, v, max v w} R H M).d 0 (0 + 1)).hom ≃ₗ[R] fixedSubcomodule
      R H M :=
  LinearEquiv.ofEq _ _ <| by
    -- After `hochschildComplex_d`, the map is
    -- `(ModuleCat.ofHom (hochschildDifferential R H M 0)).hom`, which is
    -- `hochschildDifferential R H M 0` by `ModuleCat.hom_ofHom`.
    -- The source and target are spelled `(hochschildComplex R H M).X n`, so the
    -- lemma cannot be rewritten here; `exact` applies it by unfolding.
    rw [hochschildComplex_d]
    exact ker_hochschildDifferential_zero R H M

/-- The degree-zero cohomology of the Hochschild complex is the module of invariants
`Mᴴ = {m | ρ m = m ⊗ 1}`. -/
noncomputable def cohomologyZeroIso :
    cohomology R H M 0 ≅ ModuleCat.of R (fixedSubcomodule R H M) :=
  (hochschildComplex.{u, v, max v w} R H M).isoHomologyπ₀.symm ≪≫
    Limits.IsLimit.conePointUniqueUpToIso
      ((hochschildComplex.{u, v, max v w} R H M).cyclesIsKernel 0 (0 + 1) (by simp))
      (ModuleCat.kernelIsLimit _) ≪≫
    (kernelEquivFixed R H M).toModuleIso

/-- A degree-zero cocycle, viewed in cohomology, is sent by `cohomologyZeroIso` to itself as an
invariant vector. -/
@[simp]
theorem coe_cohomologyZeroIso_hom_homologyπ (x : (hochschildComplex.{u, v, max v w} R H M).cycles 0)
  :
    ((cohomologyZeroIso R H M).hom.hom (((hochschildComplex.{u, v, max v w} R H M).homologyπ 0).hom
      x) : M) =
      ((hochschildComplex.{u, v, max v w} R H M).iCycles 0).hom x := by
  have h := Limits.IsLimit.conePointUniqueUpToIso_hom_comp
    ((hochschildComplex.{u, v, max v w} R H M).cyclesIsKernel 0 (0 + 1) (by simp))
      (ModuleCat.kernelIsLimit _)
    Limits.WalkingParallelPair.zero
  have hx := congr(ModuleCat.Hom.hom $h x)
  have hπ : (hochschildComplex.{u, v, max v w} R H M).isoHomologyπ₀.inv.hom
      (((hochschildComplex.{u, v, max v w} R H M).homologyπ 0).hom x) = x :=
    (hochschildComplex.{u, v, max v w} R H M).isoHomologyπ₀.hom_inv_id_apply x
  simp only [ModuleCat.kernelCone, Limits.Fork.app_zero_eq_ι, Limits.Fork.ι_ofι,
    ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply] at hx
  simp only [cohomologyZeroIso, Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp,
    LinearMap.comp_apply, hπ]
  -- The remaining step is `(kernelEquivFixed R H M).toModuleIso`, which is `LinearEquiv.ofEq`
  -- and so the identity on elements (`LinearEquiv.coe_ofEq_apply`). That lemma cannot be
  -- rewritten here: the kernel lives in `(hochschildComplex R H M).X 0`, which is
  -- `M` only by unfolding (`hochschildComplex_X`), so `exact` closes the goal with
  -- `hx` up to that identification.
  exact hx

section Cocycles

variable {R H M}

/-- An `n`-cochain whose differential vanishes, as an `n`-cocycle of the Hochschild complex. -/
noncomputable def cocyclesMk {n : ℕ} (x : hochschildCochains.{u, v, max v w} R H M n)
    (hx : hochschildDifferential.{u, v, max v w} R H M n x = 0) : (hochschildComplex.{u, v, max v w}
      R H M).cycles n :=
  (hochschildComplex.{u, v, max v w} R H M).cyclesMk x (n + 1) (by simp) (by
    rw [hochschildComplex_d]
    exact hx)

/-- `cocyclesMk` is Mathlib's cycle constructor `HomologicalComplex.cyclesMk` for the Hochschild
complex. -/
theorem cocyclesMk_eq_cyclesMk {n : ℕ} (x : hochschildCochains.{u, v, max v w} R H M n)
    (hx : hochschildDifferential.{u, v, max v w} R H M n x = 0) :
    cocyclesMk x hx = (hochschildComplex.{u, v, max v w} R H M).cyclesMk x (n + 1) (by simp) (by
      rw [hochschildComplex_d]
      exact hx) :=
  (rfl)

/-- The cocycle `cocyclesMk x hx` is the cochain `x`. -/
@[simp]
theorem iCycles_cocyclesMk {n : ℕ} (x : hochschildCochains.{u, v, max v w} R H M n)
    (hx : hochschildDifferential.{u, v, max v w} R H M n x = 0) :
    ((hochschildComplex.{u, v, max v w} R H M).iCycles n).hom (cocyclesMk x hx) = x :=
  (hochschildComplex.{u, v, max v w} R H M).i_cyclesMk x (n + 1) (by simp) _

/-- Every cohomology class of the Hochschild complex is the class of a cocycle. -/
theorem exists_homologyπ_cocyclesMk_eq {n : ℕ} (z : cohomology.{u, v, w} R H M n) :
    ∃ (x : hochschildCochains.{u, v, max v w} R H M n)
      (hx : hochschildDifferential.{u, v, max v w} R H M n x = 0),
      ((hochschildComplex.{u, v, max v w} R H M).homologyπ n).hom (cocyclesMk x hx) = z := by
  obtain ⟨x, hx, rfl⟩ :=
    (hochschildComplex.{u, v, max v w} R H M).exists_homologyπ_moduleCatCyclesMk_eq (n + 1)
      (by simp) z
  have hx' : hochschildDifferential.{u, v, max v w} R H M n x = 0 := by
    rwa [hochschildComplex_d] at hx
  exact ⟨x, hx', congrArg _ ((hochschildComplex.{u, v, max v w} R H M).moduleCat_iCycles_injective n
    ((iCycles_cocyclesMk x hx').trans
      ((hochschildComplex.{u, v, max v w} R H M).iCycles_moduleCatCyclesMk n x (n + 1) (by simp)
        hx).symm))⟩

/-- **Two cocycles have the same cohomology class exactly when they differ by a coboundary.** -/
theorem homologyπ_cocyclesMk_eq_iff {n : ℕ} (x y : hochschildCochains.{u, v, max v w} R H M (n + 1))
    (hx : hochschildDifferential.{u, v, max v w} R H M (n + 1) x = 0)
    (hy : hochschildDifferential.{u, v, max v w} R H M (n + 1) y = 0) :
    ((hochschildComplex.{u, v, max v w} R H M).homologyπ (n + 1)).hom (cocyclesMk x hx) =
        ((hochschildComplex.{u, v, max v w} R H M).homologyπ (n + 1)).hom (cocyclesMk y hy) ↔
      ∃ a : hochschildCochains.{u, v, max v w} R H M n,
        y = x + hochschildDifferential.{u, v, max v w} R H M n a := by
  refine eq_comm.trans (((hochschildComplex.{u, v, max v w} R H M).moduleCat_homologyπ_eq_iff
    (m := n) (by simp) _ _).trans ?_)
  -- The differential of the complex is the Hochschild differential, and the underlying cochains
  -- of the two cocycles are `y` and `x`.
  have hd (b : hochschildCochains.{u, v, max v w} R H M n) :
      ((hochschildComplex.{u, v, max v w} R H M).d n (n + 1)).hom b =
        hochschildDifferential.{u, v, max v w} R H M n b :=
    ConcreteCategory.congr_hom (hochschildComplex_d R H M n) b
  have hyx := congrArg₂ (· - ·) (iCycles_cocyclesMk y hy) (iCycles_cocyclesMk x hx)
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, eq_add_of_sub_eq' ((hyx.symm.trans hb.symm).trans (hd b))⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (hd a).trans ((eq_sub_iff_add_eq'.mpr ha.symm).trans hyx.symm)⟩

/-- In degree zero, the class of an invariant vector, as a cocycle, is its preimage under
`cohomologyZeroIso`. -/
theorem homologyπ_cocyclesMk_zero (m : fixedSubcomodule R H M) :
    ((hochschildComplex.{u, v, max v w} R H M).homologyπ 0).hom
        (cocyclesMk (n := 0) (m : M)
          (hochschildDifferential_zero_eq_zero_of_mem_fixedSubcomodule m.property)) =
      (cohomologyZeroIso R H M).inv.hom m := by
  have h : (cohomologyZeroIso R H M).hom.hom (((hochschildComplex.{u, v, max v w} R H M).homologyπ
    0).hom
      (cocyclesMk (n := 0) (m : M)
        (hochschildDifferential_zero_eq_zero_of_mem_fixedSubcomodule m.property))) = m :=
    Subtype.ext ((coe_cohomologyZeroIso_hom_homologyπ R H M _).trans (iCycles_cocyclesMk _ _))
  conv_rhs => rw [← h]
  exact ((cohomologyZeroIso R H M).hom_inv_id_apply _).symm

end Cocycles

end HochschildComplex

/-! ### Functoriality in the coefficients -/

section CoefficientMaps

variable {R} {H : Type v} [AddCommMonoid H] [Module R H] [Coalgebra R H]
variable {M : Type (max v w)} [AddCommGroup M] [Module R M] [Comodule R H M]
variable {N P : Type (max v w)} [AddCommGroup N] [Module R N] [Comodule R H N]
  [AddCommGroup P] [Module R P] [Comodule R H P]

/-- The map `f ⊗ id : M ⊗ H^⊗n → N ⊗ H^⊗n` induced on Hochschild cochains by a comodule morphism
`f : M → N`, which acts on the first tensor factor. -/
noncomputable def cochainsMap (f : Hom R H M N) :
    (n : ℕ) → (hochschildCochains.{u, v, max v w} R H M n →ₗ[R] hochschildCochains.{u, v, max v w} R
      H N n)
  | 0 => f.toLinearMap
  | n + 1 => (cochainsMap f n).rTensor H

/-- In degree zero, the induced map on cochains is the comodule morphism itself. -/
theorem cochainsMap_zero (f : Hom R H M N) : cochainsMap f 0 = f.toLinearMap :=
  (rfl)

/-- In degree `n + 1`, the induced map on cochains is the map in degree `n` tensored with the
identity of `H`. -/
theorem cochainsMap_succ (f : Hom R H M N) (n : ℕ) :
    cochainsMap f (n + 1) = (cochainsMap f n).rTensor H :=
  (rfl)

/-- In degree zero, the induced map on cochains is the comodule morphism itself. -/
@[simp]
theorem cochainsMap_zero_apply (f : Hom R H M N) (m : M) : cochainsMap f 0 m = f m :=
  (rfl)

/-- In degree `n + 1`, the induced map on cochains is the map in degree `n` tensored with the
identity of `H`. -/
@[simp]
theorem cochainsMap_succ_tmul (f : Hom R H M N) (n : ℕ) (x : hochschildCochains.{u, v, max v w} R H
  M n) (h : H) :
    cochainsMap f (n + 1) (x ⊗ₜ h) = (cochainsMap f n x ⊗ₜ h : hochschildCochains.{u, v, max v w} R
      H N (n + 1)) :=
  (rfl)

/-- The identity comodule morphism induces the identity on cochains. -/
-- Simplify before `ComoduleCat.ofHom_id` and `ComoduleCat.ofHom_comp` rewrite the bare
-- comodule morphism in categorical form.
@[simp↓]
theorem cochainsMap_id (n : ℕ) : cochainsMap (Hom.id R H M) n = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cochainsMap_succ, ih, LinearMap.rTensor_id]

/-- The map induced on cochains by a composite is the composite of the induced maps. -/
-- Simplify before `ComoduleCat.ofHom_id` and `ComoduleCat.ofHom_comp` rewrite the bare
-- comodule morphism in categorical form.
@[simp↓]
theorem cochainsMap_comp (g : Hom R H N P) (f : Hom R H M N) (n : ℕ) :
    cochainsMap (g.comp f) n = cochainsMap g n ∘ₗ cochainsMap f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cochainsMap_succ, cochainsMap_succ, cochainsMap_succ, ih, LinearMap.rTensor_comp]

/-- The map induced on cochains by a sum of comodule morphisms is the sum of the induced maps. -/
@[simp]
theorem cochainsMap_add (f f' : Hom R H M N) (n : ℕ) :
    cochainsMap (f + f') n = cochainsMap f n + cochainsMap f' n := by
  induction n with
  | zero =>
    rw [cochainsMap_zero, cochainsMap_zero, cochainsMap_zero]
    exact Hom.add_toLinearMap f f'
  | succ n ih =>
    rw [cochainsMap_succ, cochainsMap_succ, cochainsMap_succ, ih, LinearMap.rTensor_add]

/-- The map induced on cochains by a scalar multiple of a comodule morphism is the scalar
multiple of the induced map. -/
@[simp]
theorem cochainsMap_smul (r : R) (f : Hom R H M N) (n : ℕ) :
    cochainsMap (r • f) n = r • cochainsMap f n := by
  induction n with
  | zero =>
    rw [cochainsMap_zero, cochainsMap_zero]
    exact Hom.smul_toLinearMap r f
  | succ n ih => rw [cochainsMap_succ, cochainsMap_succ, ih, LinearMap.rTensor_smul]

end CoefficientMaps

variable (H : Type v) [Semiring H] [Bialgebra R H]
variable (M : Type (max v w)) [AddCommGroup M] [Module R M] [Comodule R H M]

section Functoriality

variable {R H M} {N P : Type (max v w)} [AddCommGroup N] [Module R N] [Comodule R H N]
  [AddCommGroup P] [Module R P] [Comodule R H P]

/-- The map induced by a comodule morphism commutes with the Hochschild differential. -/
theorem hochschildDifferential_comp_cochainsMap (f : Hom R H M N) (n : ℕ) :
    hochschildDifferential.{u, v, max v w} R H N n ∘ₗ cochainsMap f n =
      cochainsMap f (n + 1) ∘ₗ hochschildDifferential.{u, v, max v w} R H M n := by
  induction n with
  | zero =>
    refine LinearMap.ext fun (m : M) ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hochschildDifferential_zero_apply,
      hochschildDifferential_zero_apply, cochainsMap_succ, cochainsMap_zero]
    simp [LinearMap.rTensor_def]
  | succ n ih =>
    have h₁ : (hochschildDifferential.{u, v, max v w} R H N n).rTensor H ∘ₗ cochainsMap f (n + 1) =
        cochainsMap f (n + 2) ∘ₗ (hochschildDifferential.{u, v, max v w} R H M n).rTensor H :=
      by simpa only [cochainsMap_succ, LinearMap.rTensor_comp] using congrArg (·.rTensor H) ih
    have h₂ : lastComul R H (hochschildCochains.{u, v, max v w} R H N n) ∘ₗ cochainsMap f (n + 1) =
        cochainsMap f (n + 2) ∘ₗ lastComul R H (hochschildCochains.{u, v, max v w} R H M n) :=
      lastComul_comp_rTensor R H (cochainsMap f n)
    rw [hochschildDifferential_succ_eq, hochschildDifferential_succ_eq, LinearMap.add_comp,
      LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul, h₁, h₂]

/-- The Hochschild differential commutes with the map on individual cochains. -/
theorem hochschildDifferential_cochainsMap_apply (f : Hom R H M N) (n : ℕ)
    (x : hochschildCochains.{u, v, max v w} R H M n) :
    hochschildDifferential R H N n (cochainsMap f n x) =
      cochainsMap f (n + 1) (hochschildDifferential R H M n x) :=
  LinearMap.congr_fun (hochschildDifferential_comp_cochainsMap f n) x

/-- The cochain map between Hochschild complexes induced by a comodule morphism. -/
noncomputable def cochainComplexMap (f : Hom R H M N) :
    hochschildComplex.{u, v, max v w} R H M ⟶ hochschildComplex.{u, v, max v w} R H N where
  f n := ModuleCat.ofHom (cochainsMap f n)
  comm' n _ h := by
    obtain rfl : n + 1 = _ := h
    rw [hochschildComplex_d, hochschildComplex_d]
    exact ModuleCat.hom_ext (hochschildDifferential_comp_cochainsMap f n)

/-- The components of the cochain map induced by a comodule morphism. -/
@[simp]
theorem cochainComplexMap_f (f : Hom R H M N) (n : ℕ) :
    (cochainComplexMap f).f n = ModuleCat.ofHom (cochainsMap f n) :=
  (rfl)

/-- The identity comodule morphism induces the identity cochain map. -/
-- Simplify before `ComoduleCat.ofHom_id` and `ComoduleCat.ofHom_comp` rewrite the bare
-- comodule morphism in categorical form.
@[simp↓]
theorem cochainComplexMap_id : cochainComplexMap (Hom.id R H M) = 𝟙 _ := by
  ext n : 1
  rw [cochainComplexMap_f, cochainsMap_id, HomologicalComplex.id_f]
  -- The identity on `(hochschildComplex R H M).X n` is the module identity on
  -- `hochschildCochains R H M n` only by unfolding `hochschildComplex_X`.
  -- Thus `exact` closes the goal up to that identification.
  exact ModuleCat.ofHom_id

/-- The cochain map induced by a composite is the composite of the induced cochain maps. -/
-- Simplify before `ComoduleCat.ofHom_id` and `ComoduleCat.ofHom_comp` rewrite the bare
-- comodule morphism in categorical form.
@[simp↓]
theorem cochainComplexMap_comp (g : Hom R H N P) (f : Hom R H M N) :
    cochainComplexMap (g.comp f) = cochainComplexMap f ≫ cochainComplexMap g := by
  ext n : 1
  rw [cochainComplexMap_f, cochainsMap_comp, HomologicalComplex.comp_f, cochainComplexMap_f,
    cochainComplexMap_f]
  -- As in `cochainComplexMap_id`, the objects of the composite are the modules
  -- `ModuleCat.of R (hochschildCochains _ _ _ n)` only by unfolding the complex
  -- (`hochschildComplex_X`).
  exact ModuleCat.ofHom_comp _ _

/-- The cochain map induced by a sum of comodule morphisms is the sum of the induced cochain
maps. -/
@[simp]
theorem cochainComplexMap_add (f f' : Hom R H M N) :
    cochainComplexMap (f + f') = cochainComplexMap f + cochainComplexMap f' := by
  ext n : 1
  rw [cochainComplexMap_f, cochainsMap_add, HomologicalComplex.add_f_apply, cochainComplexMap_f,
    cochainComplexMap_f]
  -- As in `cochainComplexMap_id`, the objects are the modules
  -- `ModuleCat.of R (hochschildCochains _ _ _ n)` only by unfolding the complex
  -- (`hochschildComplex_X`).
  exact ModuleCat.ofHom_add _ _

/-- The cochain map induced by a scalar multiple of a comodule morphism is the scalar multiple of
the induced cochain map. -/
@[simp]
theorem cochainComplexMap_smul (r : R) (f : Hom R H M N) :
    cochainComplexMap (r • f) = r • cochainComplexMap f := by
  ext n : 1
  rw [cochainComplexMap_f, cochainsMap_smul, HomologicalComplex.smul_f_apply, cochainComplexMap_f]
  -- As in `cochainComplexMap_add`, the objects are the modules
  -- `ModuleCat.of R (hochschildCochains _ _ _ n)` only by unfolding the complex.
  exact ModuleCat.hom_ext (ModuleCat.hom_smul r (ModuleCat.ofHom (cochainsMap f n))).symm

/-- The identification of degree-zero cohomology with the invariants is natural in the
coefficients: a comodule morphism acts on invariant vectors by restriction. -/
theorem homologyMap_comp_cohomologyZeroIso_hom (f : Hom R H M N) :
    HomologicalComplex.homologyMap (cochainComplexMap f) 0 ≫ (cohomologyZeroIso R H N).hom =
      (cohomologyZeroIso R H M).hom ≫ ModuleCat.ofHom f.fixedMap := by
  rw [← cancel_epi ((hochschildComplex.{u, v, max v w} R H M).homologyπ 0),
    HomologicalComplex.homologyπ_naturality_assoc]
  ext x
  have hx := congr(ModuleCat.Hom.hom $(HomologicalComplex.cyclesMap_i (cochainComplexMap f) 0) x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hx ⊢
  rw [coe_cohomologyZeroIso_hom_homologyπ, ModuleCat.hom_ofHom, Hom.fixedMap_apply,
    coe_cohomologyZeroIso_hom_homologyπ]
  -- `hx`, with `(cochainComplexMap f).f 0` unfolded to `f` (`cochainComplexMap_f`,
  -- `cochainsMap_zero_apply`) up to the identification of
  -- `(hochschildComplex R H M).X 0` with `M`.
  exact hx

end Functoriality

section Vanishing

variable {R H M}

/-- The cohomology in degree `n + 1` vanishes if and only if each cocycle of degree `n + 1` is a
coboundary. -/
theorem isZero_cohomology_succ_iff (n : ℕ) :
    Limits.IsZero (cohomology.{u, v, w} R H M (n + 1)) ↔
      ∀ z : hochschildCochains.{u, v, max v w} R H M (n + 1),
        hochschildDifferential R H M (n + 1) z = 0 →
          ∃ c : hochschildCochains.{u, v, max v w} R H M n, hochschildDifferential R H M n c = z :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).symm.trans
    (exactAt_hochschildComplex_succ_iff R H M n)

end Vanishing

end TauCeti.Comodule.Cohomology
