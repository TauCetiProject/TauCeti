/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
public import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.NumberTheory.Padics.Complex.FixedPoints

/-!
# Vectors of a Hodge–Tate weight

Let `Γ` be a monoid with a homomorphism `j : Γ → G_{ℚ_p} = Gal(PadicAlgCl p / ℚ_p)`, let `ρ` be a
representation of `Γ` on a `ℚ_p`-vector space `T`, and write `χ` for the cyclotomic character. The
monoid `Γ` acts semilinearly on `ℂ_p ⊗[ℚ_p] T` by `j g ⊗ ρ g`. A vector `y ∈ ℂ_p ⊗[ℚ_p] T` *has
Hodge–Tate weight `u`* if `(j g ⊗ ρ g) y = χ(j g) ^ (-u) • y` for all `g` near `1`, that is, for
`g` with `j g` in some neighbourhood of `1`. These vectors form a `PadicAlgCl p`-subspace
`PadicComplex.hodgeTateVectors j ρ u`, the vector counterpart of the space
`PadicComplex.hodgeTateMaps j ρ γ u` of Hodge–Tate maps: with this convention `ℂ_p(1)` is spanned
by a vector of weight `-1`.

A Hodge–Tate map `f` of weight `w`, extended `ℂ_p`-linearly to `F : ℂ_p ⊗[ℚ_p] T → ℂ_p`
(`LinearMap.liftBaseChangeSemilinear`), kills every vector of weight `u ≠ w` when the image of `j`
is a neighbourhood of `1`: the value `F y` is twisted by `χ ^ (-u)` and by `χ ^ (-w)` at once, so
it vanishes by Tate's theorem (`PadicComplex.eq_zero_of_eventually_twist_mul_smul_eq`).

## Main definitions

* `PadicComplex.hodgeTateVectors j ρ u`: the vectors of `ℂ_p ⊗[ℚ_p] T` of Hodge–Tate weight `u`.

## Main results

* `PadicComplex.mem_hodgeTateVectors`: the defining condition.
* `PadicComplex.baseChange_apply_mem_hodgeTateVectors`: maps commuting with the actions near `1`
  preserve Hodge–Tate weights.
* `PadicComplex.liftBaseChangeSemilinear_apply_eq_zero_of_mem_hodgeTateVectors`: a Hodge–Tate map
  of weight `w` kills the vectors of weight `u ≠ w`.

## Attribution

Adapts the definition `New.HasHodgeTateWeight` (`src/Lib/PadicHodge/Crystalline/Basic.lean`) and the
private lemma `New.Variety.semilinearPairing_eq_zero_of_ne` (`src/Lib/Shimura/Eigenspace.lean`) of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the weight
condition is asked of every `g`; here, as for `PadicComplex.hodgeTateMaps`, only near `1`.
-/

public section

open Filter Topology TensorProduct

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ T : Type*} [Monoid Γ] [AddCommMonoid T] [Module ℚ_[p] T]

variable (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (ρ : Representation ℚ_[p] Γ T)

/-- The *vectors of Hodge–Tate weight `u`*: the `y ∈ ℂ_p ⊗[ℚ_p] T` with
`(j g ⊗ ρ g) y = χ(j g) ^ (-u) • y` for all `g` near `1`, that is, for `g` with `j g` in some
neighbourhood of `1`. They form a subspace over `PadicAlgCl p`, since algebraic elements of `ℂ_p`
are fixed near `1`. -/
noncomputable def hodgeTateVectors (u : ℤ) : Submodule (PadicAlgCl p) (ℂ_[p] ⊗[ℚ_[p]] T) where
  carrier := {y | ∀ᶠ g in comap j (𝓝 1),
    TensorProduct.map (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).toLinearMap (ρ g) y =
      twist (-u) (j g).toRingEquiv • y}
  zero_mem' := by simp
  add_mem' {y z} hy hz := by
    rw [Set.mem_ofPred_eq] at hy hz ⊢
    filter_upwards [hy, hz] with g hy hz
    simp [hy, hz]
  smul_mem' a y hy := by
    rw [Set.mem_ofPred_eq] at hy ⊢
    filter_upwards [hy, (mem_range_coe_iff_eventually_smul_eq.1 ⟨a, rfl⟩).comap j] with g hg ha
    -- `j g ⊗ ρ g` is semilinear over `ℂ_p` along `j g`
    have hσ := LinearMap.coe_baseChangeₛₗ (τ := MulSemiringAction.toRingHom _ ℂ_[p] (j g))
      (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).toLinearMap (fun _ ↦ rfl) (ρ g)
      (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).commutes
    rw [← algebraMap_smul ℂ_[p] a y, ← hσ, map_smulₛₗ, hσ, hg, MulSemiringAction.toRingHom_apply,
      ← coe_eq, ha, smul_comm]

variable {j ρ}

/-- A vector has Hodge–Tate weight `u` if and only if `(j g ⊗ ρ g) y = χ(j g) ^ (-u) • y` for all
`g` near `1`. -/
theorem mem_hodgeTateVectors {u : ℤ} {y : ℂ_[p] ⊗[ℚ_[p]] T} :
    y ∈ hodgeTateVectors j ρ u ↔ ∀ᶠ g in comap j (𝓝 1),
      TensorProduct.map (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).toLinearMap (ρ g) y =
        twist (-u) (j g).toRingEquiv • y :=
  Iff.rfl

/-- A `ℚ_p`-linear map `i : T → T'` commuting with the actions of the `g` near `1` sends vectors of
Hodge–Tate weight `u` to vectors of weight `u`, through its `ℂ_p`-linear extension. -/
theorem baseChange_apply_mem_hodgeTateVectors {T' : Type*} [AddCommMonoid T'] [Module ℚ_[p] T']
    {ρ' : Representation ℚ_[p] Γ T'} (i : T →ₗ[ℚ_[p]] T')
    (hi : ∀ x, ∀ᶠ g in comap j (𝓝 1), i (ρ g x) = ρ' g (i x)) {u : ℤ}
    {y : ℂ_[p] ⊗[ℚ_[p]] T} (hy : y ∈ hodgeTateVectors j ρ u) :
    i.baseChange ℂ_[p] y ∈ hodgeTateVectors j ρ' u := by
  -- `i.baseChange ℂ_[p]` intertwines `j g ⊗ ρ g` with `j g ⊗ ρ' g` for `g` near `1`.
  have hcomm (z : ℂ_[p] ⊗[ℚ_[p]] T) : ∀ᶠ g in comap j (𝓝 1),
      TensorProduct.map (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).toLinearMap (ρ' g)
          (i.baseChange ℂ_[p] z) =
        i.baseChange ℂ_[p] (TensorProduct.map
          (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).toLinearMap (ρ g) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul e x =>
      filter_upwards [hi x] with g hg
      simp [hg]
    | add z z' hz hz' =>
      filter_upwards [hz, hz'] with g hg hg'
      rw [map_add, map_add, hg, hg', map_add, map_add]
  rw [mem_hodgeTateVectors] at hy ⊢
  filter_upwards [hy, hcomm y] with g hg hg'
  rw [hg', hg, map_smul]

/-- If the image of `j` is a neighbourhood of `1`, a Hodge–Tate map `f` of weight `w`, extended
`ℂ_p`-linearly to `ℂ_p ⊗[ℚ_p] T`, kills every vector `y` of Hodge–Tate weight `u ≠ w`. -/
theorem liftBaseChangeSemilinear_apply_eq_zero_of_mem_hodgeTateVectors (hj : Set.range j ∈ 𝓝 1)
    {u w : ℤ} (huw : u ≠ w) {f : T →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] ℂ_[p]}
    (hf : f ∈ hodgeTateMaps j ρ (algebraMap ℚ_[p] ℂ_[p]) w) {y : ℂ_[p] ⊗[ℚ_[p]] T}
    (hy : y ∈ hodgeTateVectors j ρ u) :
    f.liftBaseChangeSemilinear (σ := RingHom.id ℂ_[p]) y = 0 := by
  set f' := f.liftBaseChangeSemilinear (σ := RingHom.id ℂ_[p])
  -- `f'` turns `j g ⊗ ρ g` into the twisted action of weight `w` on `ℂ_p`, for `g` near `1`.
  have hf' (z : ℂ_[p] ⊗[ℚ_[p]] T) : ∀ᶠ g in comap j (𝓝 1),
      f' (TensorProduct.map (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).toLinearMap (ρ g) z) =
        twist (-w) (j g).toRingEquiv * j g • f' z := by
    induction z using TensorProduct.inductionOn with
    | tmul e x =>
      filter_upwards [mem_hodgeTateMaps.mp hf x] with g hg
      simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
        MulSemiringAction.toAlgEquiv_apply, LinearMap.liftBaseChangeSemilinear_tmul,
        RingHom.id_apply, smul_eq_mul, hg, algEquiv_smul_mul, f']
      ring
    | add z z' hz hz' =>
      filter_upwards [hz, hz'] with g hg hg'
      rw [map_add, map_add, hg, hg', map_add, algEquiv_smul_add, mul_add]
  -- So `f' y` is twisted by `χ ^ (-u)` and by `χ ^ (-w)` near `1`, and vanishes by Tate.
  have hrel : ∀ᶠ g in comap j (𝓝 1),
      twist (-w) (j g).toRingEquiv * j g • f' y = twist (-u) (j g).toRingEquiv * f' y := by
    filter_upwards [hy, hf' y] with g hg hg'
    rw [← hg', hg, map_smul, smul_eq_mul]
  refine eq_zero_of_eventually_twist_mul_smul_eq (u := -w) (v := -u) (by omega) ?_
  rw [← map_comap_of_mem hj]
  exact eventually_map.mpr hrel

end PadicComplex
