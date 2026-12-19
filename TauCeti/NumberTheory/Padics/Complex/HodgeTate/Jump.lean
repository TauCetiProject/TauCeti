/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.NumberTheory.Padics.Complex.TateTwist
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.LinearIndependent.Restrict
import TauCeti.NumberTheory.Padics.Complex.FixedPoints

/-!
# Hodge–Tate maps and Hodge–Tate jumps

Let `Γ` be a monoid with a homomorphism `j : Γ → G_{ℚ_p} = Gal(PadicAlgCl p / ℚ_p)`, and let `ρ`
be a representation of `Γ` on a module `T` over a commutative semiring `R`. A property holds for `g`
*near `1`* if it holds for all `g` with `j g` in some neighbourhood of `1`, that is, along the
filter `Filter.comap j (𝓝 1)`. Write `χ` for the cyclotomic character.

For a ring map `γ : R → ℂ_p` and `u ∈ ℤ`, the *Hodge–Tate maps of weight `u` at `γ`* are the
`γ`-semilinear maps `f : T → ℂ_p` such that for every `x ∈ T`,
`f (ρ g x) = χ(j g) ^ (-u) · (j g) (f x)` for `g` near `1` (the neighbourhood may depend on `x`).
They form a `PadicAlgCl p`-subspace `PadicComplex.hodgeTateMaps j ρ γ u`, since algebraic elements
of `ℂ_p` are fixed near `1`. Its dimension is the *Hodge–Tate jump*
`PadicComplex.hodgeTateJump j ρ γ u` (`0` if the dimension is infinite), and a multiset `J` of
integers *is the multiset of jumps* (`PadicComplex.HasHodgeTateJumps`) if each `u` has
multiplicity `hodgeTateJump j ρ γ u` in `J`. With this convention `ℤ_p(1)` has the single jump
`-1`.

The main theorem compares the scalars `ℂ_p` and `PadicAlgCl p`. If the image of `j` is a
neighbourhood of `1` (for a group `Γ`, if it is open), a Hodge–Tate map of weight `u` lying in
the `ℂ_p`-span of Hodge–Tate maps `f i` of weights `k i` lies in the `PadicAlgCl p`-span of those
`f i` with `k i = u`. Writing it in a `ℂ_p`-independent
subfamily, each coefficient `c` satisfies `χ(σ) ^ (-u) σ(c) = χ(σ) ^ (-k i) c` for `σ` near `1`:
the independent family stays independent on finitely many points
(`LinearIndependent.exists_finset_linearIndependent_restrict`), at which a single neighbourhood
of `1` serves. Tate's theorem near `1`
(`PadicComplex.eq_zero_of_eventually_twist_mul_smul_eq`) kills `c` when
`k i ≠ u`, and the Ax–Sen–Tate theorem (`PadicComplex.mem_range_coe_iff_eventually_smul_eq`) makes
`c` algebraic when `k i = u`. Consequently a finite `ℂ_p`-basis of the semilinear maps consisting of
Hodge–Tate maps of weights `k i` computes the jumps: they form the multiset of the `k i`.

## Main definitions

* `PadicComplex.hodgeTateMaps j ρ γ u`: the Hodge–Tate maps of weight `u` at `γ`.
* `PadicComplex.hodgeTateMaps.pull`: pulling back Hodge–Tate maps along a `φ`-semilinear map
  `i : T' →ₛₗ[φ] T` that is eventually equivariant near `1` for compatible scalar maps
  `γ' = γ.comp φ` (`RingHomCompTriple φ γ γ'`).
* `PadicComplex.hodgeTateMaps.equivOfLinearEquiv`: `PadicAlgCl p`-linear equivalence on
  `hodgeTateMaps` induced by an eventually equivariant `R`-linear equivalence `e : T' ≃ₗ[R] T`.
* `PadicComplex.hodgeTateMapsEquivPi`: given a finite `ℂ_p`-basis `b` of `T →ₛₗ[γ] ℂ_p` of
  Hodge–Tate maps of weights `k`, the `PadicAlgCl p`-linear equivalence
  `hodgeTateMaps j ρ γ v ≃ₗ[PadicAlgCl p] ∀ i, twistSpace j (v - k i)`.
* `PadicComplex.hodgeTateJump j ρ γ u`: their dimension over `PadicAlgCl p`.
* `PadicComplex.HasHodgeTateJumps j ρ γ J`: `J` is the multiset of Hodge–Tate jumps at `γ`.

## Main results

* `PadicComplex.mem_span_image_of_mem_hodgeTateMaps`: a Hodge–Tate map of weight `u` in the
  `ℂ_p`-span of Hodge–Tate maps lies in the `PadicAlgCl p`-span of those of weight `u`.
* `PadicComplex.hodgeTateMaps_ne_bot_of_hodgeTateJump_ne_zero`: a nonzero jump implies a
  nontrivial weight space.
* `PadicComplex.hodgeTateJump_eq_zero_iff`: when a weight space is finite-dimensional over
  `PadicAlgCl p`, its jump vanishes iff the weight space is `⊥`.
* `PadicComplex.exists_hasHodgeTateJumps_iff`: a multiset recording `hodgeTateJump` exists iff the
  jump function has finite support.
* `PadicComplex.hodgeTateJump_of_linearEquiv`, `PadicComplex.hasHodgeTateJumps_of_linearEquiv`:
  invariance of `hodgeTateJump` and `HasHodgeTateJumps` under an eventually equivariant `R`-linear
  equivalence.
* `PadicComplex.hodgeTateMaps_comp`, `PadicComplex.hodgeTateJump_comp`: invariance under a change
  of group `ψ : Γ' →* Γ` whose image contains every `g` near `1`, reading `ρ ∘ ψ` along `j ∘ ψ`.
* `PadicComplex.disjoint_hodgeTateMaps`: Hodge–Tate maps of different weights meet only in `0`.
* `PadicComplex.linearIndependent_sigma_of_hodgeTateMaps`: `PadicAlgCl p`-linearly independent
  families in distinct weight spaces remain jointly `ℂ_p`-linearly independent.
* `PadicComplex.linearIndependent_of_hodgeTateMaps`: a `PadicAlgCl p`-linearly independent family
  in a single weight space remains `ℂ_p`-linearly independent.
* `PadicComplex.mem_hodgeTateMaps_of_span`: checking the weight-`u` relation on a spanning set
  suffices whenever every scalar `γ r` is eventually fixed near `1`.
* `PadicComplex.hasHodgeTateJumps_of_basis`: a finite `ℂ_p`-basis of Hodge–Tate maps computes the
  jumps.
* `PadicComplex.mem_hodgeTateMaps_iff_repr`: in a finite `ℂ_p`-basis `b` of Hodge–Tate maps of
  weights `k`, a semilinear map `f` lies in `hodgeTateMaps j ρ γ v` iff each coordinate
  `b.repr f i` lies in `twistSpace j (v - k i)`.
* `PadicComplex.hasHodgeTateJumps_trivial`: when `Set.range j ∈ 𝓝 1` and `T` is a finite free
  `R`-module with eventually fixed scalars `γ r`, the trivial representation has jump `0` with
  multiplicity `Module.finrank R T`.
* `PadicComplex.apply_eq_zero_of_mem_hodgeTateMaps_of_eventually_eq`: when `Set.range j ∈ 𝓝 1`, a
  Hodge–Tate map of nonzero weight `u` vanishes at any vector `y` whose image is eventually fixed
  by `ρ g` near `1`.
* `PadicComplex.hodgeTateMaps_trivial_eq_bot`, `PadicComplex.hodgeTateJump_trivial_eq_zero`: when
  `Set.range j ∈ 𝓝 1`, a trivial representation has no nonzero Hodge–Tate maps (and zero jump) in
  any nonzero weight `u ≠ 0`.
* `PadicComplex.hodgeTateMaps.pull_injective_of_trivial_quotient`,
  `PadicComplex.hodgeTateJump_le_of_trivial_quotient`: when `Set.range j ∈ 𝓝 1`, if
  `i : T₁ →ₗ[R] T₂` is eventually equivariant near `1` and `ρ₂ g y - y` eventually lies in
  `LinearMap.range i`, then pullback along `i` is injective in every nonzero weight `u ≠ 0`,
  bounding `hodgeTateJump j ρ₂ γ u ≤ hodgeTateJump j ρ₁ γ u` whenever `hodgeTateMaps j ρ₁ γ u` is
  finite-dimensional over `PadicAlgCl p`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §2.

The definitions and the argument follow `New.Period.hodgeTateMaps`, `New.Period.jump`,
`New.Period.HasJumps` (`grh/src/Lib/PadicHodge/Crystalline/Basic.lean`),
`New.Period.hodgeTateMaps.mem_span_same_weight`, `New.Period.mem_hodgeTateMaps_of_span`,
`New.Period.hasJumps_of_basis` (`grh/src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean`),
`New.Period.jump_eq_zero_iff`, `New.Period.hodgeTateMaps.pull`, the `hasJumps_of_rows` /
`New.Period.hasJumps_of_cyclotomicGp_zpow` coordinate-form argument
(`grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean`), and `New.Period.jump_extensionRep_le`
(`src/Lib/PadicHodge/BlochKato.lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`) of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
`PadicComplex.hodgeTateMaps_comp` is the change-of-group step of the private
`New.GaloisRep.PadicPlaceEmbedding.jump_decompRep_comap`
(`grh/src/Lib/GaloisRep/Main/LocalConditions.lean`, same commit).
-/

public section

open Topology Filter Module

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (ρ : Representation R Γ T)
  (γ : R →+* ℂ_[p])

/-- The *Hodge–Tate maps of weight `u` at `γ`*: the `γ`-semilinear maps `f : T → ℂ_p` such that for
every `x ∈ T`, `f (ρ g x) = χ(j g) ^ (-u) · (j g) (f x)` for all `g` near `1`, that is, for `g`
with `j g` in a neighbourhood of `1` that may depend on `x`. They form a subspace over
`PadicAlgCl p`, since algebraic elements of `ℂ_p` are fixed near `1`. -/
noncomputable def hodgeTateMaps (u : ℤ) : Submodule (PadicAlgCl p) (T →ₛₗ[γ] ℂ_[p]) where
  carrier := {f | ∀ x, ∀ᶠ g in comap j (𝓝 1), f (ρ g x) = twist (-u) (j g).toRingEquiv * j g • f x}
  zero_mem' _ := by simp
  add_mem' hf hf' x := by
    filter_upwards [hf x, hf' x] with g h h'
    simp [h, h', mul_add, algEquiv_smul_add]
  smul_mem' a f hf x := by
    filter_upwards [hf x, (eventually_smul_comm a (f x)).comap j] with g h ha
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ha, h, mul_smul_comm a]

variable {j ρ γ} in
theorem mem_hodgeTateMaps {u : ℤ} {f : T →ₛₗ[γ] ℂ_[p]} :
    f ∈ hodgeTateMaps j ρ γ u ↔
      ∀ x, ∀ᶠ g in comap j (𝓝 1), f (ρ g x) = twist (-u) (j g).toRingEquiv * j g • f x :=
  Iff.rfl

variable {j ρ γ} in
/-- If every scalar `γ r` is eventually fixed by `j g` near `1` and a `γ`-semilinear map
`f : T →ₛₗ[γ] ℂ_[p]` satisfies the weight-`u` Hodge–Tate equation on a spanning set `s` of `T`,
then `f ∈ hodgeTateMaps j ρ γ u`. -/
theorem mem_hodgeTateMaps_of_span {s : Set T} (hs : Submodule.span R s = ⊤)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r) {u : ℤ} {f : T →ₛₗ[γ] ℂ_[p]}
    (hf : ∀ x ∈ s, ∀ᶠ g in comap j (𝓝 1),
      f (ρ g x) = twist (-u) (j g).toRingEquiv * j g • f x) :
    f ∈ hodgeTateMaps j ρ γ u := by
  refine mem_hodgeTateMaps.mpr fun x ↦ ?_
  have hx : x ∈ Submodule.span R s := hs ▸ Submodule.mem_top
  refine Submodule.span_induction (fun y hy ↦ hf y hy) (by simp) (fun y z _ _ hy hz ↦ ?_)
    (fun r y _ hy ↦ ?_) hx
  · filter_upwards [hy, hz] with g hgy hgz
    simp [hgy, hgz, mul_add, algEquiv_smul_add]
  · filter_upwards [hy, hγ r] with g hgy hgr
    simp only [map_smul, map_smulₛₗ, smul_eq_mul, algEquiv_smul_mul, hgy, hgr]
    ring

section Pull

variable {R' T' : Type*} [CommSemiring R'] [AddCommMonoid T'] [Module R' T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {σ : Representation R' Γ T'}
  {γ : R →+* ℂ_[p]} {γ' : R' →+* ℂ_[p]} {φ : R' →+* R}

/-- Pulling back along a `φ`-semilinear map `i : T' →ₛₗ[φ] T` with compatible coefficient maps
`γ' = γ.comp φ` (witnessed by `[RingHomCompTriple φ γ γ']`) that is eventually equivariant near `1`
at each `x : T'` (`∀ x, ∀ᶠ g in comap j (𝓝 1), i (σ g x) = ρ g (i x)`) induces a
`PadicAlgCl p`-linear map `f ↦ f ∘ₛₗ i` from `hodgeTateMaps j ρ γ u` to
`hodgeTateMaps j σ γ' u`. -/
noncomputable def hodgeTateMaps.pull [RingHomCompTriple φ γ γ'] (u : ℤ) (i : T' →ₛₗ[φ] T)
    (hi : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), i (σ g x) = ρ g (i x)) :
    hodgeTateMaps j ρ γ u →ₗ[PadicAlgCl p] hodgeTateMaps j σ γ' u :=
  (LinearMap.lcompₛₗ (PadicAlgCl p) ℂ_[p] γ i).restrict fun f hf ↦
    mem_hodgeTateMaps.mpr fun x ↦ by
      filter_upwards [hi x, (mem_hodgeTateMaps.mp hf) (i x)] with g heq hw
      simpa [heq] using hw

@[simp]
theorem hodgeTateMaps.pull_apply [RingHomCompTriple φ γ γ'] (u : ℤ) (i : T' →ₛₗ[φ] T)
    (hi : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), i (σ g x) = ρ g (i x))
    (f : hodgeTateMaps j ρ γ u) :
    ((hodgeTateMaps.pull u i hi f : hodgeTateMaps j σ γ' u) : T' →ₛₗ[γ'] ℂ_[p]) =
      f.val.comp i := by
  rfl

theorem hodgeTateMaps.pull_eq_zero_iff [RingHomCompTriple φ γ γ'] (u : ℤ) (i : T' →ₛₗ[φ] T)
    (hi : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), i (σ g x) = ρ g (i x))
    (f : hodgeTateMaps j ρ γ u) :
    hodgeTateMaps.pull u i hi f = 0 ↔ ∀ x : T', f.val (i x) = 0 := by
  simp [Subtype.ext_iff, LinearMap.ext_iff]

@[simp]
theorem hodgeTateMaps.pull_id (u : ℤ) :
    hodgeTateMaps.pull (j := j) (ρ := ρ) (σ := ρ) (γ := γ) (γ' := γ) u LinearMap.id
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl) = LinearMap.id := by
  ext f x
  rfl

theorem hodgeTateMaps.pull_comp {R'' T'' : Type*} [CommSemiring R''] [AddCommMonoid T'']
    [Module R'' T''] {τ : Representation R'' Γ T''} {γ'' : R'' →+* ℂ_[p]}
    {ψ : R'' →+* R'} {χ : R'' →+* R} [RingHomCompTriple φ γ γ'] [RingHomCompTriple ψ γ' γ'']
    [RingHomCompTriple ψ φ χ] [RingHomCompTriple χ γ γ''] (u : ℤ)
    (i : T' →ₛₗ[φ] T) (hi : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), i (σ g x) = ρ g (i x))
    (k : T'' →ₛₗ[ψ] T') (hk : ∀ x : T'', ∀ᶠ g in comap j (𝓝 1), k (τ g x) = σ g (k x)) :
    (hodgeTateMaps.pull (γ := γ') (γ' := γ'') u k hk).comp
        (hodgeTateMaps.pull (γ := γ) (γ' := γ') u i hi) =
      hodgeTateMaps.pull (γ := γ) (γ' := γ'') u (i.comp (σ₁₃ := χ) k) (fun x ↦ by
        filter_upwards [hk x, hi (k x)] with g h1 h2
        simp [h1, h2]) := by
  ext f x
  rfl

end Pull

/-- The *Hodge–Tate jump* of weight `u` at `γ`: the dimension over `PadicAlgCl p` of the space of
Hodge–Tate maps of weight `u` at `γ`, and `0` if it is infinite. -/
noncomputable def hodgeTateJump (u : ℤ) : ℕ :=
  finrank (PadicAlgCl p) (hodgeTateMaps j ρ γ u)

theorem hodgeTateJump_def (u : ℤ) :
    hodgeTateJump j ρ γ u = finrank (PadicAlgCl p) (hodgeTateMaps j ρ γ u) :=
  (rfl)

variable {j ρ γ} in
/-- Whenever the weight-`u` Hodge–Tate space is finite-dimensional over `PadicAlgCl p`,
`hodgeTateJump j ρ γ u = 0` iff the space is trivial. -/
@[simp]
theorem hodgeTateJump_eq_zero_iff (u : ℤ)
    [Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ u)] :
    hodgeTateJump j ρ γ u = 0 ↔ hodgeTateMaps j ρ γ u = ⊥ := by
  rw [hodgeTateJump_def, Submodule.finrank_eq_zero]

variable {j ρ γ} in
/-- A nonzero Hodge–Tate jump implies the corresponding weight space is nontrivial. -/
theorem hodgeTateMaps_ne_bot_of_hodgeTateJump_ne_zero {u : ℤ}
    (h : hodgeTateJump j ρ γ u ≠ 0) : hodgeTateMaps j ρ γ u ≠ ⊥ := by
  intro hbot
  exact h (by rw [hodgeTateJump_def, hbot, finrank_bot])

/-- A multiset `J` of integers *is the multiset of Hodge–Tate jumps at `γ`* if every `u` has
multiplicity `hodgeTateJump j ρ γ u` in `J`. -/
def HasHodgeTateJumps (J : Multiset ℤ) : Prop :=
  ∀ u, hodgeTateJump j ρ γ u = J.count u

theorem hasHodgeTateJumps_iff (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ γ J ↔ ∀ u, hodgeTateJump j ρ γ u = J.count u :=
  (Iff.rfl)

section Equiv

variable {j ρ γ} {T' : Type*} [AddCommMonoid T'] [Module R T'] {ρ' : Representation R Γ T'}

/-- Pullback along an eventually equivariant `R`-linear equivalence `e : T' ≃ₗ[R] T` is a
`PadicAlgCl p`-linear equivalence `hodgeTateMaps j ρ γ u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ' γ u`.
-/
noncomputable def hodgeTateMaps.equivOfLinearEquiv (u : ℤ) (e : T' ≃ₗ[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ g (e x)) :
    hodgeTateMaps j ρ γ u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ' γ u :=
  have he_symm : ∀ y : T, ∀ᶠ g in comap j (𝓝 1),
      e.symm.toLinearMap (ρ g y) = ρ' g (e.symm.toLinearMap y) := fun y ↦ by
    filter_upwards [he (e.symm y)] with g hg
    simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply] using (congrArg e.symm hg).symm
  LinearEquiv.ofLinearMap
    (hodgeTateMaps.pull u e.toLinearMap he)
    (hodgeTateMaps.pull u e.symm.toLinearMap he_symm)
    (by
      ext f x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hodgeTateMaps.pull_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply])
    (by
      ext f x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hodgeTateMaps.pull_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply])

@[simp]
theorem hodgeTateMaps.equivOfLinearEquiv_apply (u : ℤ) (e : T' ≃ₗ[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ g (e x))
    (f : hodgeTateMaps j ρ γ u) (x : T') :
    ((hodgeTateMaps.equivOfLinearEquiv u e he f : hodgeTateMaps j ρ' γ u) : T' →ₛₗ[γ] ℂ_[p]) x =
      f.val (e x) := by
  simp only [hodgeTateMaps.equivOfLinearEquiv, LinearEquiv.coe_ofLinearMap,
    hodgeTateMaps.pull_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

@[simp]
theorem hodgeTateMaps.equivOfLinearEquiv_symm_apply (u : ℤ) (e : T' ≃ₗ[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ g (e x))
    (f : hodgeTateMaps j ρ' γ u) (y : T) :
    (((hodgeTateMaps.equivOfLinearEquiv u e he).symm f : hodgeTateMaps j ρ γ u) :
      T →ₛₗ[γ] ℂ_[p]) y = f.val (e.symm y) := by
  have happly := hodgeTateMaps.equivOfLinearEquiv_apply u e he
    ((hodgeTateMaps.equivOfLinearEquiv u e he).symm f) (e.symm y)
  simpa only [LinearEquiv.apply_symm_apply] using happly.symm

/-- An eventually equivariant `R`-linear equivalence preserves Hodge–Tate jumps. -/
theorem hodgeTateJump_of_linearEquiv (u : ℤ) (e : T' ≃ₗ[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ g (e x)) :
    hodgeTateJump j ρ' γ u = hodgeTateJump j ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.equivOfLinearEquiv u e he).symm.finrank_eq

/-- An eventually equivariant `R`-linear equivalence preserves `HasHodgeTateJumps`. -/
theorem hasHodgeTateJumps_of_linearEquiv (e : T' ≃ₗ[R] T)
    (he : ∀ x : T', ∀ᶠ g in comap j (𝓝 1), e (ρ' g x) = ρ g (e x)) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' γ J ↔ HasHodgeTateJumps j ρ γ J := by
  simp only [hasHodgeTateJumps_iff, hodgeTateJump_of_linearEquiv _ e he]

end Equiv

section Comp

variable {Γ' : Type*} [Monoid Γ'] (ψ : Γ' →* Γ)

/-- **Hodge–Tate maps under a change of group.** If `ψ : Γ' →* Γ` has image containing all `g`
near `1`, then the Hodge–Tate maps of `ρ ∘ ψ`, read along `j ∘ ψ`, are those of `ρ`. -/
theorem hodgeTateMaps_comp (hψ : Set.range ψ ∈ comap j (𝓝 1)) (u : ℤ) :
    hodgeTateMaps (j.comp ψ) (ρ.comp ψ) γ u = hodgeTateMaps j ρ γ u := by
  ext f
  simp only [mem_hodgeTateMaps, MonoidHom.coe_comp, ← comap_comap, Function.comp_apply]
  refine forall_congr' fun x ↦ ?_
  conv_rhs => rw [← map_comap_of_mem hψ]
  exact Iff.rfl

/-- **Hodge–Tate jumps under a change of group.** If `ψ : Γ' →* Γ` has image containing all `g`
near `1`, then `ρ ∘ ψ`, read along `j ∘ ψ`, has the Hodge–Tate jumps of `ρ`. -/
theorem hodgeTateJump_comp (hψ : Set.range ψ ∈ comap j (𝓝 1)) (u : ℤ) :
    hodgeTateJump (j.comp ψ) (ρ.comp ψ) γ u = hodgeTateJump j ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def, hodgeTateMaps_comp j ρ γ ψ hψ]

end Comp

variable {j ρ γ} in
/-- A multiset `J : Multiset ℤ` recording the jump function `hodgeTateJump j ρ γ` exists iff
`Function.support (hodgeTateJump j ρ γ)` is finite. Note that `hodgeTateJump` is defined via
`Module.finrank` and therefore assigns `0` to infinite-dimensional weight spaces; weightwise
finiteness (`hodgeTateJump_eq_zero_iff`) is needed for nonzero jumps to detect all nontrivial
weight spaces. -/
theorem exists_hasHodgeTateJumps_iff :
    (∃ J : Multiset ℤ, HasHodgeTateJumps j ρ γ J) ↔
      (Function.support (hodgeTateJump j ρ γ)).Finite := by
  classical
  refine ⟨fun ⟨J, hJ⟩ ↦ ?_, fun hfin ↦ ?_⟩
  · have hfun : hodgeTateJump j ρ γ = ⇑J.toFinsupp := by
      funext u
      rw [(hasHodgeTateJumps_iff j ρ γ J).mp hJ u, Multiset.toFinsupp_apply]
    rw [hfun]
    exact J.toFinsupp.hasFiniteSupport
  · exact ⟨(Finsupp.ofSupportFinite (hodgeTateJump j ρ γ) hfin).toMultiset,
      (hasHodgeTateJumps_iff j ρ γ _).mpr fun u ↦ by simp⟩

variable {j ρ γ}

/-- The multiset of Hodge–Tate jumps at `γ` is unique when it exists. -/
theorem HasHodgeTateJumps.unique {J J' : Multiset ℤ} (h : HasHodgeTateJumps j ρ γ J)
    (h' : HasHodgeTateJumps j ρ γ J') : J = J' :=
  Multiset.ext.2 fun u ↦ (h u).symm.trans (h' u)

/-- If `f` is a `ℂ_p`-linearly independent finite family of Hodge–Tate maps of weights `k i` and
`∑ i, c i • f i` has weight `u`, then each coefficient `c i` satisfies
`χ(j g) ^ (-u) · (j g) (c i) = χ(j g) ^ (-k i) · c i` near `1`. -/
private theorem eventually_twist_mul_smul_eq_of_linearIndependent
    {ι : Type*} [Fintype ι] {k : ι → ℤ} {f : ι → T →ₛₗ[γ] ℂ_[p]}
    (hli : LinearIndependent ℂ_[p] f) (hf : ∀ i, f i ∈ hodgeTateMaps j ρ γ (k i)) {u : ℤ}
    {c : ι → ℂ_[p]} (hc : ∑ i, c i • f i ∈ hodgeTateMaps j ρ γ u) (i : ι) :
    ∀ᶠ g in comap j (𝓝 1),
      twist (-u) (j g).toRingEquiv * j g • c i = twist (-k i) (j g).toRingEquiv * c i := by
  -- The maps `f i`, as functions on `T`, stay independent on a finite set `s` of points.
  let L : (T →ₛₗ[γ] ℂ_[p]) →ₗ[ℂ_[p]] T → ℂ_[p] :=
    { toFun := (⇑), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨s, hs⟩ := (hli.map' L (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)
    ).exists_finset_linearIndependent_restrict
  -- At the points of `s`, a single neighbourhood of `1` carries all the twisted relations.
  have hev : ∀ᶠ g in comap j (𝓝 1), ∀ x ∈ s,
      (∑ i, c i • f i) (ρ g x) = twist (-u) (j g).toRingEquiv * j g • (∑ i, c i • f i) x ∧
        ∀ i, f i (ρ g x) = twist (-k i) (j g).toRingEquiv * j g • f i x :=
    s.eventually_all.2 fun x _ ↦ (hc x).and (eventually_all.2 fun i ↦ hf i x)
  filter_upwards [hev] with g hg
  set σ := j g
  -- Comparing the two expressions for `(∑ i, c i • f i) (ρ g x)` and applying `σ⁻¹` gives a
  -- relation among the `f i` on `s`, whose coefficients therefore vanish.
  have hrel : ∀ x ∈ s, ∑ i, σ⁻¹ • (twist (-u) σ.toRingEquiv * σ • c i -
      twist (-k i) σ.toRingEquiv * c i) * f i x = 0 := fun x hx ↦ by
    obtain ⟨h₁, h₂⟩ := hg x hx
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, h₂,
      algEquiv_smul_sum, algEquiv_smul_mul] at h₁
    rw [← algEquiv_smul_eq_zero_iff σ, algEquiv_smul_sum]
    simp only [algEquiv_smul_mul, algEquiv_smul_inv_smul]
    calc _ = twist (-u) σ.toRingEquiv * ∑ i, σ • c i * σ • f i x -
          ∑ i, c i * (twist (-k i) σ.toRingEquiv * σ • f i x) := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [h₁]; ring
  have := Fintype.linearIndependent_iff.1 hs _ (funext fun x : s ↦ by
    simpa [L, Finset.sum_apply] using hrel x x.property) i
  rwa [algEquiv_smul_eq_zero_iff, sub_eq_zero] at this

/-- The coefficients of a Hodge–Tate map of weight `u` in a `ℂ_p`-independent finite family of
Hodge–Tate maps of weights `k i`: a nonzero coefficient has `k i = u` and is algebraic. -/
private theorem weight_eq_and_mem_range_of_linearIndependent (hj : Set.range j ∈ 𝓝 1)
    {ι : Type*} [Fintype ι] {k : ι → ℤ} {f : ι → T →ₛₗ[γ] ℂ_[p]}
    (hli : LinearIndependent ℂ_[p] f) (hf : ∀ i, f i ∈ hodgeTateMaps j ρ γ (k i)) {u : ℤ}
    {c : ι → ℂ_[p]} (hc : ∑ i, c i • f i ∈ hodgeTateMaps j ρ γ u) {i : ι} (hci : c i ≠ 0) :
    k i = u ∧ c i ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) := by
  have hkey' : ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      twist (-u) σ.toRingEquiv * σ • c i = twist (-k i) σ.toRingEquiv * c i := by
    rw [← map_comap_of_mem hj]
    exact eventually_twist_mul_smul_eq_of_linearIndependent hli hf hc i
  by_cases hki : k i = u
  · refine ⟨hki, mem_range_coe_iff_eventually_smul_eq.2 ?_⟩
    filter_upwards [hkey'] with σ hσ
    rw [hki] at hσ
    exact mul_left_cancel₀ (twist_ne_zero _ _) hσ
  · exact absurd (eq_zero_of_eventually_twist_mul_smul_eq
      (fun h ↦ hki (neg_inj.1 h).symm) hkey') hci

/-- Let the image of `j` be a neighbourhood of `1`. If a Hodge–Tate map `φ` of weight `u` lies in
the `ℂ_p`-span of Hodge–Tate maps `f i` of weights `k i`, then it lies in the `PadicAlgCl p`-span of
those `f i` with `k i = u`. -/
theorem mem_span_image_of_mem_hodgeTateMaps (hj : Set.range j ∈ 𝓝 1) {ι : Type*} {k : ι → ℤ}
    {f : ι → T →ₛₗ[γ] ℂ_[p]} (hf : ∀ i, f i ∈ hodgeTateMaps j ρ γ (k i)) {u : ℤ}
    {φ : T →ₛₗ[γ] ℂ_[p]} (hφ : φ ∈ hodgeTateMaps j ρ γ u)
    (hspan : φ ∈ Submodule.span ℂ_[p] (Set.range f)) :
    φ ∈ Submodule.span (PadicAlgCl p) (f '' {i | k i = u}) := by
  -- Write `φ` in a `ℂ_p`-independent subfamily `f ∘ a`, over the finite support of `c`.
  obtain ⟨κ, a, -, hspan_eq, hli⟩ := exists_linearIndependent' ℂ_[p] f
  rw [← hspan_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hspan
  obtain ⟨c, rfl⟩ := hspan
  have hsum : (c.sum fun l b ↦ b • (f ∘ a) l) = ∑ l : c.support, c l • f (a l) := by
    rw [Finsupp.sum, ← Finset.sum_coe_sort]
    simp only [Function.comp_apply]
  rw [hsum] at hφ ⊢
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  obtain ⟨hk, d, hd⟩ := weight_eq_and_mem_range_of_linearIndependent hj
    (hli.comp _ Subtype.val_injective) (fun l ↦ hf (a l)) hφ
    (Finsupp.mem_support_iff.1 l.property)
  rw [← hd, coe_eq, algebraMap_smul]
  exact Submodule.smul_mem _ d (Submodule.subset_span ⟨a l, hk, rfl⟩)

/-- Let the image of `j` be a neighbourhood of `1`. Hodge–Tate maps of different weights meet only
in `0`. -/
theorem disjoint_hodgeTateMaps (hj : Set.range j ∈ 𝓝 1) {u v : ℤ} (huv : u ≠ v) :
    Disjoint (hodgeTateMaps j ρ γ u) (hodgeTateMaps j ρ γ v) := by
  refine Submodule.disjoint_def.2 fun φ hu hv ↦ ?_
  have := mem_span_image_of_mem_hodgeTateMaps hj (f := fun _ : Unit ↦ φ) (k := fun _ ↦ v)
    (fun _ ↦ hv) hu (Submodule.subset_span ⟨(), rfl⟩)
  simpa [Ne.symm huv] using this

/-- Let the image of `j` be a neighbourhood of `1`. If for each weight `u : ℤ` the family `f u`
consists of Hodge–Tate maps of weight `u` and is `PadicAlgCl p`-linearly independent, then the
combined family `(u, i) ↦ f u i` across all weights is `ℂ_[p]`-linearly independent. -/
theorem linearIndependent_sigma_of_hodgeTateMaps (hj : Set.range j ∈ 𝓝 1)
    {ι : ℤ → Type*} {f : ∀ u, ι u → T →ₛₗ[γ] ℂ_[p]}
    (hf : ∀ u i, f u i ∈ hodgeTateMaps j ρ γ u)
    (hli : ∀ u, LinearIndependent (PadicAlgCl p) (f u)) :
    LinearIndependent ℂ_[p] (fun x : Σ u, ι u ↦ f x.fst x.snd) := by
  rw [linearIndependent_iff_notMem_span]
  rintro ⟨u, i⟩ hmem
  rw [Set.image_eq_range] at hmem
  have hg : ∀ x : ↥(Set.univ \ ({⟨u, i⟩} : Set (Σ v, ι v))),
      (fun y : Σ v, ι v ↦ f y.fst y.snd) x.val ∈ hodgeTateMaps j ρ γ x.val.fst :=
    fun x ↦ hf x.val.fst x.val.snd
  have hspan := mem_span_image_of_mem_hodgeTateMaps hj hg (hf u i) hmem
  have hsub : (fun x : ↥(Set.univ \ ({⟨u, i⟩} : Set (Σ v, ι v))) ↦ f x.val.fst x.val.snd) ''
      {x | x.val.fst = u} ⊆ f u '' (Set.univ \ {i}) := by
    rintro y ⟨⟨⟨v, k⟩, hne⟩, hv, rfl⟩
    obtain rfl : v = u := hv
    exact ⟨k, by simp_all, rfl⟩
  exact linearIndependent_iff_notMem_span.mp (hli u) i (Submodule.span_mono hsub hspan)

/-- Let the image of `j` be a neighbourhood of `1`. A `PadicAlgCl p`-linearly independent family of
Hodge–Tate maps of weight `u` remains `ℂ_[p]`-linearly independent. -/
theorem linearIndependent_of_hodgeTateMaps (hj : Set.range j ∈ 𝓝 1) {u : ℤ}
    {ι : Type*} {f : ι → T →ₛₗ[γ] ℂ_[p]}
    (hf : ∀ i, f i ∈ hodgeTateMaps j ρ γ u)
    (hli : LinearIndependent (PadicAlgCl p) f) :
    LinearIndependent ℂ_[p] f := by
  have h := linearIndependent_sigma_of_hodgeTateMaps hj
    (ι := fun v ↦ Subtype fun _ : ι ↦ u = v)
    (f := fun _ x ↦ f x.val)
    (by rintro _ ⟨i, rfl⟩; exact hf i)
    (fun _ ↦ hli.comp Subtype.val Subtype.val_injective)
  exact h.comp (fun i ↦ ⟨u, ⟨i, rfl⟩⟩) fun _ _ h ↦ by simpa using h

/-- Let the image of `j` be a neighbourhood of `1`. If a `ℂ_p`-basis `b` of the `γ`-semilinear maps
`T → ℂ_p` consists of Hodge–Tate maps, `b i` of weight `k i`, then the Hodge–Tate maps of weight `u`
are spanned over `PadicAlgCl p` by the `b i` with `k i = u`. -/
theorem hodgeTateMaps_eq_span_of_basis (hj : Set.range j ∈ 𝓝 1) {ι : Type*}
    (b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])) {k : ι → ℤ}
    (hb : ∀ i, b i ∈ hodgeTateMaps j ρ γ (k i)) (u : ℤ) :
    hodgeTateMaps j ρ γ u = Submodule.span (PadicAlgCl p) (b '' {i | k i = u}) := by
  refine le_antisymm (fun φ hφ ↦ mem_span_image_of_mem_hodgeTateMaps hj hb hφ ?_) ?_
  · rw [b.span_eq]
    exact Submodule.mem_top
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hi ▸ hb i

/-- Let the image of `j` be a neighbourhood of `1`. If a finite `ℂ_p`-basis `b` of the
`γ`-semilinear maps `T → ℂ_p` consists of Hodge–Tate maps, `b i` of weight `k i`, then the
Hodge–Tate jump of weight `u` is the number of `i` with `k i = u`. -/
theorem hodgeTateJump_eq_card_of_basis (hj : Set.range j ∈ 𝓝 1) {ι : Type*} [Fintype ι]
    (b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])) {k : ι → ℤ}
    (hb : ∀ i, b i ∈ hodgeTateMaps j ρ γ (k i)) (u : ℤ) :
    hodgeTateJump j ρ γ u = (Finset.univ.filter fun i ↦ k i = u).card := by
  have hli : LinearIndependent (PadicAlgCl p) fun i : {i | k i = u} ↦ b i :=
    (b.linearIndependent.restrict_scalars' (PadicAlgCl p)).comp _ Subtype.val_injective
  rw [hodgeTateJump_def, hodgeTateMaps_eq_span_of_basis hj b hb, Set.image_eq_range,
    finrank_span_eq_card hli]
  simp [Fintype.card_subtype]

/-- Let the image of `j` be a neighbourhood of `1`. If a finite `ℂ_p`-basis `b` of the
`γ`-semilinear maps `T → ℂ_p` consists of Hodge–Tate maps, `b i` of weight `k i`, then the weights
`k i` form the multiset of Hodge–Tate jumps at `γ`. -/
theorem hasHodgeTateJumps_of_basis (hj : Set.range j ∈ 𝓝 1) {ι : Type*} [Fintype ι]
    (b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])) {k : ι → ℤ}
    (hb : ∀ i, b i ∈ hodgeTateMaps j ρ γ (k i)) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) := fun u ↦ by
  rw [hodgeTateJump_eq_card_of_basis hj b hb, Multiset.count_map, Finset.card_def,
    Finset.filter_val]
  simp_rw [eq_comm]

/-- Given a finite `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with `b i ∈ hodgeTateMaps j ρ γ (k i)`,
a semilinear map `f : T →ₛₗ[γ] ℂ_[p]` lies in `hodgeTateMaps j ρ γ v` iff each coordinate
`b.repr f i` lies in `twistSpace j (v - k i)`. -/
theorem mem_hodgeTateMaps_iff_repr {ι : Type*} [Finite ι]
    {b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])} {k : ι → ℤ}
    (hb : ∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) {v : ℤ} {f : T →ₛₗ[γ] ℂ_[p]} :
    f ∈ hodgeTateMaps j ρ γ v ↔ ∀ i : ι, b.repr f i ∈ twistSpace j (v - k i) := by
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hf i
    have hsum : ∑ r, b.repr f r • b r ∈ hodgeTateMaps j ρ γ v := by
      rwa [b.sum_repr f]
    rw [mem_twistSpace]
    filter_upwards [eventually_twist_mul_smul_eq_of_linearIndependent
      b.linearIndependent hb hsum i] with g hg
    rw [sub_eq_add_neg, twist_add]
    linear_combination -(j g • b.repr f i) * twist_mul_twist_neg v (j g).toRingEquiv +
      twist v (j g).toRingEquiv * hg
  · intro hc
    refine mem_hodgeTateMaps.mpr fun x ↦ ?_
    have hfx (y : T) : f y = ∑ i, b.repr f i * b i y := by
      conv_lhs => rw [← b.sum_repr f]
      simp [-Basis.sum_repr]
    filter_upwards [Filter.eventually_all.mpr fun i ↦ (mem_hodgeTateMaps.mp (hb i)) x,
      Filter.eventually_all.mpr fun i ↦ mem_twistSpace.mp (hc i)] with g hbg hcg
    rw [hfx (ρ g x), hfx x, algEquiv_smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbg i, algEquiv_smul_mul, hcg i, sub_eq_add_neg, twist_add]
    linear_combination -(b.repr f i * twist (-k i) (j g).toRingEquiv * j g • b i x) *
      twist_neg_mul_twist v (j g).toRingEquiv

/-- Given a finite `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with `b i ∈ hodgeTateMaps j ρ γ (k i)`,
sending `f` to its `b`-coordinates gives a `PadicAlgCl p`-linear equivalence between
`hodgeTateMaps j ρ γ v` and `∀ i : ι, twistSpace j (v - k i)`. -/
noncomputable def hodgeTateMapsEquivPi {ι : Type*} [Finite ι]
    {b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])} {k : ι → ℤ}
    (hb : ∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) (v : ℤ) :
    hodgeTateMaps j ρ γ v ≃ₗ[PadicAlgCl p] ∀ i : ι, twistSpace j (v - k i) where
  toFun f i := ⟨b.repr f.val i, (mem_hodgeTateMaps_iff_repr hb).mp f.property i⟩
  invFun g := ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (g i).val),
    (mem_hodgeTateMaps_iff_repr hb).mpr fun i ↦ by simp [(g i).property]⟩
  left_inv f := Subtype.ext (by simp)
  right_inv g := by ext i; simp
  map_add' f g := by ext i; simp
  map_smul' a f := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, SetLike.val_smul]
    rw [← algebraMap_smul ℂ_[p] a f.val, map_smul, FunLike.coe_smul, Pi.smul_apply,
      algebraMap_smul]

@[simp]
theorem hodgeTateMapsEquivPi_apply {ι : Type*} [Finite ι]
    {b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])} {k : ι → ℤ}
    (hb : ∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) (v : ℤ)
    (f : hodgeTateMaps j ρ γ v) (i : ι) :
    ((hodgeTateMapsEquivPi hb v f i : twistSpace j (v - k i)) : ℂ_[p]) = b.repr f.val i := by
  rfl

@[simp]
theorem hodgeTateMapsEquivPi_symm_apply {ι : Type*} [Finite ι]
    {b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])} {k : ι → ℤ}
    (hb : ∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) (v : ℤ)
    (g : ∀ i : ι, twistSpace j (v - k i)) :
    ((hodgeTateMapsEquivPi hb v).symm g : T →ₛₗ[γ] ℂ_[p]) =
      b.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (g i : ℂ_[p])) := by
  rfl

/-- Let the image of `j` be a neighbourhood of `1`. If `T` is a finite free `R`-module (with
`StrongRankCondition R`) and every scalar `γ r` is eventually fixed by `j g` near `1`, then the
trivial representation `Representation.trivial R Γ T` has Hodge–Tate jump multiset
`Multiset.replicate (Module.finrank R T) 0`.

Adapted from the weight-zero case of the `hasJumps_of_rows` /
`New.Period.hasJumps_of_cyclotomicGp_zpow` coordinate-form argument in
`grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem hasHodgeTateJumps_trivial [Module.Free R T] [Module.Finite R T] [StrongRankCondition R]
    (hj : Set.range j ∈ 𝓝 1) (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r) :
    HasHodgeTateJumps j (Representation.trivial R Γ T) γ
      (Multiset.replicate (Module.finrank R T) 0) := by
  classical
  let b := Module.Free.chooseBasis R T
  let e : Basis (Module.Free.ChooseBasisIndex R T) ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) :=
    Basis.ofEquivFun (b.semilinearMapEquivFun ℂ_[p] γ)
  have he_mem (i : Module.Free.ChooseBasisIndex R T) :
      e i ∈ hodgeTateMaps j (Representation.trivial R Γ T) γ 0 := by
    refine mem_hodgeTateMaps_of_span b.span_eq hγ ?_
    rintro _ ⟨l, rfl⟩
    refine Filter.Eventually.of_forall fun g ↦ ?_
    have hval : e i (b l) = if i = l then 1 else 0 := by
      simp [e, Pi.single_apply, eq_comm]
    rw [Representation.trivial_apply, hval]
    split_ifs <;> simp
  rw [Module.finrank_eq_card_basis b]
  simpa only [Multiset.map_const', Finset.card_val, Finset.card_univ] using
    hasHodgeTateJumps_of_basis hj e (k := fun _ ↦ 0) he_mem

/-- Let the image of `j` be a neighbourhood of `1`. If `f` is a Hodge–Tate map of nonzero weight
`u` and `f (ρ g y) = f y` for `g` near `1`, then `f y = 0`. -/
theorem apply_eq_zero_of_mem_hodgeTateMaps_of_eventually_eq (hj : Set.range j ∈ 𝓝 1) {u : ℤ}
    (hu : u ≠ 0) {f : T →ₛₗ[γ] ℂ_[p]} (hf : f ∈ hodgeTateMaps j ρ γ u) {y : T}
    (hy : ∀ᶠ g in comap j (𝓝 1), f (ρ g y) = f y) :
    f y = 0 := by
  refine eq_zero_of_eventually_twist_mul_smul_eq (neg_ne_zero.mpr hu) ?_
  rw [← map_comap_of_mem hj, eventually_map]
  filter_upwards [(mem_hodgeTateMaps.mp hf) y, hy] with g hfw hfix
  simpa only [twist_zero, one_mul, hfix] using hfw.symm

/-- When `Set.range j ∈ 𝓝 1`, a trivial representation has no nonzero Hodge–Tate maps of nonzero
weight `u`. -/
theorem hodgeTateMaps_trivial_eq_bot (hj : Set.range j ∈ 𝓝 1) {u : ℤ} (hu : u ≠ 0) :
    hodgeTateMaps j (Representation.trivial R Γ T) γ u = ⊥ :=
  eq_bot_iff.mpr fun _ hf ↦ LinearMap.ext fun _ ↦
    apply_eq_zero_of_mem_hodgeTateMaps_of_eventually_eq hj hu hf
      (Eventually.of_forall fun _ ↦ by simp)

/-- When `Set.range j ∈ 𝓝 1`, every nonzero-weight Hodge–Tate jump of a trivial representation is
zero. -/
theorem hodgeTateJump_trivial_eq_zero (hj : Set.range j ∈ 𝓝 1) {u : ℤ} (hu : u ≠ 0) :
    hodgeTateJump j (Representation.trivial R Γ T) γ u = 0 := by
  rw [hodgeTateJump_def, hodgeTateMaps_trivial_eq_bot hj hu, finrank_bot]

/-- When `Set.range j ∈ 𝓝 1`, if `i : T₁ →ₗ[R] T₂` is eventually equivariant near `1` and `ρ₂`
acts trivially modulo `LinearMap.range i` near `1`, then pulling back Hodge–Tate maps along `i` is
injective in every nonzero weight `u`. -/
theorem hodgeTateMaps.pull_injective_of_trivial_quotient {T₁ T₂ : Type*}
    [AddCommMonoid T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
    {ρ₁ : Representation R Γ T₁} {ρ₂ : Representation R Γ T₂}
    (hj : Set.range j ∈ 𝓝 1) {u : ℤ} (hu : u ≠ 0) {i : T₁ →ₗ[R] T₂}
    (hi : ∀ x : T₁, ∀ᶠ g in comap j (𝓝 1), i (ρ₁ g x) = ρ₂ g (i x))
    (hquot : ∀ y : T₂, ∀ᶠ g in comap j (𝓝 1), ρ₂ g y - y ∈ LinearMap.range i) :
    Function.Injective
      (hodgeTateMaps.pull (j := j) (ρ := ρ₂) (σ := ρ₁) (γ := γ) (γ' := γ) u i hi) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ Subtype.ext <| LinearMap.ext fun y ↦ ?_
  have hvan := (hodgeTateMaps.pull_eq_zero_iff u i hi f).mp hf
  refine apply_eq_zero_of_mem_hodgeTateMaps_of_eventually_eq hj hu f.prop ?_
  filter_upwards [hquot y] with g ⟨t, ht⟩
  exact sub_eq_zero.mp (by rw [← map_sub, ← ht, hvan t])

/-- When `Set.range j ∈ 𝓝 1` and `hodgeTateMaps j ρ₁ γ u` is finite-dimensional over
`PadicAlgCl p`, if `i : T₁ →ₗ[R] T₂` is eventually equivariant near `1` and `ρ₂` acts trivially
modulo `LinearMap.range i` near `1`, then every nonzero-weight Hodge–Tate jump of `ρ₂` is at most
that of `ρ₁`.

Adapted and generalized from `New.Period.jump_extensionRep_le` in
`src/Lib/PadicHodge/BlochKato.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem hodgeTateJump_le_of_trivial_quotient {T₁ T₂ : Type*}
    [AddCommMonoid T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
    {ρ₁ : Representation R Γ T₁} {ρ₂ : Representation R Γ T₂}
    (hj : Set.range j ∈ 𝓝 1) {u : ℤ} (hu : u ≠ 0) {i : T₁ →ₗ[R] T₂}
    (hi : ∀ x : T₁, ∀ᶠ g in comap j (𝓝 1), i (ρ₁ g x) = ρ₂ g (i x))
    (hquot : ∀ y : T₂, ∀ᶠ g in comap j (𝓝 1), ρ₂ g y - y ∈ LinearMap.range i)
    [Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ₁ γ u)] :
    hodgeTateJump j ρ₂ γ u ≤ hodgeTateJump j ρ₁ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact LinearMap.finrank_le_finrank_of_injective
    (hodgeTateMaps.pull_injective_of_trivial_quotient hj hu hi hquot)

end PadicComplex
