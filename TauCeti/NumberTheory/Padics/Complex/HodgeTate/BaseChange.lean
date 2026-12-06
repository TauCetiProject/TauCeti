/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Extension of scalars for Hodge–Tate maps and jumps

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we prove that under the
hypotheses of `hodgeTateMaps.baseChangeEquiv` (a base change `IsBaseChange R' h`, compatible scalar
maps `γ = γ'.comp (algebraMap R R')`, eventually fixed scalars `γ' r`, and pointwise eventual
equivariance near `1`), extension of scalars preserves Hodge–Tate weight spaces
`hodgeTateMaps j ρ γ u` and jumps `hodgeTateJump j ρ γ u`:

* `PadicComplex.hodgeTateMaps.baseChangeEquiv`: if `h : T →ₗ[R] T'` is a base change of `T` to an
  `R`-algebra `R'` (`IsBaseChange R' h`), with compatible scalar maps
  `γ = γ'.comp (algebraMap R R')`
  (witnessed by `[RingHomCompTriple (algebraMap R R') γ' γ]`), eventually fixed scalars `γ' r`, and
  pointwise eventual equivariance `h (ρ g x) = ρ' g (h x)` near `1`, then pullback along `h` is a
  `PadicAlgCl p`-linear equivalence
  `hodgeTateMaps j ρ' γ' u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ γ u`.
* `PadicComplex.hodgeTateMaps.toLinearMap_baseChangeEquiv`, `baseChangeEquiv_apply`,
  `baseChangeEquiv_symm_apply`, and `eq_baseChangeEquiv_symm_iff`: pullback identification, forward
  and inverse evaluation laws, and uniqueness of base-change extensions on generators.
* `PadicComplex.hodgeTateJump_baseChange` and `PadicComplex.hasHodgeTateJumps_baseChange`: under
  the hypotheses of `hodgeTateMaps.baseChangeEquiv`, `hodgeTateJump` is preserved and, for a given
  multiset `J`, `HasHodgeTateJumps j ρ' γ' J ↔ HasHodgeTateJumps j ρ γ J`.
* `PadicComplex.hodgeTateMaps.baseChangeRepEquiv` (`_apply`, `_symm_apply`),
  `PadicComplex.hodgeTateJump_baseChangeRep`, and `PadicComplex.hasHodgeTateJumps_baseChangeRep`:
  specialization to the canonical tensor-product extension `ρ.baseChange R'` on `R' ⊗[R] T`.
* `PadicComplex.hodgeTateMaps.baseChangeEquivOfIsAlgebraic` (`_apply`, `_symm_apply`),
  `PadicComplex.hodgeTateJump_baseChange_of_isAlgebraic`, and
  `PadicComplex.hasHodgeTateJumps_baseChange_of_isAlgebraic`: for an algebraic `ℚ_p`-algebra `R'`
  (such as `PadicAlgCl p`) and `γ' : R' →ₐ[ℚ_p] ℂ_p`, the fixed-scalar hypothesis is discharged
  automatically via `PadicComplex.eventually_comap_smul_algHom_apply`, together with the
  tensor-product specialization `baseChangeRepEquivOfIsAlgebraic` and its jump corollaries.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.
* Adapted and generalized from `grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC):
  `New.Period.jump_baseChange`.
-/

public section

open Topology Filter Module
open scoped TensorProduct

namespace PadicComplex

section BaseChange

variable {p : ℕ} [Fact p.Prime] {Γ R R' T T' : Type*} [Monoid Γ]
  [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [AddCommMonoid T] [Module R T]
  [AddCommMonoid T'] [Module R T'] [Module R' T'] [IsScalarTower R R' T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {ρ' : Representation R' Γ T'}
  {γ : R →+* ℂ_[p]} {γ' : R' →+* ℂ_[p]}

/-- Extension of scalars for Hodge–Tate weight spaces: if `h : T →ₗ[R] T'` is a base change to
`R'` (`IsBaseChange R' h`), with compatible scalar maps `γ = γ'.comp (algebraMap R R')`
(`[RingHomCompTriple (algebraMap R R') γ' γ]`), eventually fixed scalars `γ' r`, and pointwise
eventual equivariance `h (ρ g x) = ρ' g (h x)` near `1`, then pullback along `h` (viewed as an
`algebraMap R R'`-semilinear map) is a `PadicAlgCl p`-linear equivalence from
`hodgeTateMaps j ρ' γ' u` to `hodgeTateMaps j ρ γ u`. -/
noncomputable def hodgeTateMaps.baseChangeEquiv [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateMaps j ρ' γ' u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ γ u :=
  let hₛ : T →ₛₗ[algebraMap R R'] T' :=
    h.toSemilinearMapOfCompHom fun r y ↦ (algebraMap_smul R' r y).symm
  have hhₛ : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), hₛ (ρ g x) = ρ' g (hₛ x) := fun x ↦ by
    simpa only [hₛ, LinearMap.coe_toSemilinearMapOfCompHom] using hh x
  let liftHT (f : hodgeTateMaps j ρ γ u) : hodgeTateMaps j ρ' γ' u :=
    ⟨hbc.liftₛₗ γ' f.val, by
      refine mem_hodgeTateMaps_of_span hbc.span_range_eq_top hγ' ?_
      rintro _ ⟨x, rfl⟩
      filter_upwards [hh x, (mem_hodgeTateMaps.mp f.property) x] with g h_eq hw
      have hFrho : hbc.liftₛₗ γ' f.val (ρ' g (h x)) = f.val (ρ g x) := by
        rw [← h_eq, hbc.liftₛₗ_apply]
      simpa only [hbc.liftₛₗ_apply, hFrho] using hw⟩
  LinearEquiv.ofBijective (hodgeTateMaps.pull u hₛ hhₛ) <|
    Function.bijective_iff_has_inverse.mpr
      ⟨liftHT,
        fun f ↦ Subtype.ext <| ((hbc.eq_liftₛₗ_iff γ' _ f.val).mpr fun x ↦ by
          simpa only [LinearMap.comp_apply, hₛ, LinearMap.coe_toSemilinearMapOfCompHom] using
            (congrArg (fun g : T →ₛₗ[γ] ℂ_[p] ↦ g x) (hodgeTateMaps.pull_apply u hₛ hhₛ f)).symm
          ).symm,
        fun f ↦ Subtype.ext <|
          (hodgeTateMaps.pull_apply u hₛ hhₛ (liftHT f)).trans <| LinearMap.ext fun x ↦ by
            simpa only [LinearMap.comp_apply, hₛ, LinearMap.coe_toSemilinearMapOfCompHom] using
              hbc.liftₛₗ_apply γ' f.val x⟩

/-- The underlying linear map of `hodgeTateMaps.baseChangeEquiv` is `hodgeTateMaps.pull` along
`h` viewed as an `algebraMap R R'`-semilinear map. -/
theorem hodgeTateMaps.toLinearMap_baseChangeEquiv [RingHomCompTriple (algebraMap R R') γ' γ]
    (u : ℤ) (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    (hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).toLinearMap =
      hodgeTateMaps.pull u (h.toSemilinearMapOfCompHom fun r y ↦ (algebraMap_smul R' r y).symm)
        (fun x ↦ by simpa only [LinearMap.coe_toSemilinearMapOfCompHom] using hh x) := by
  ext f x
  simp only [baseChangeEquiv, LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply]

/-- Forward evaluation of `hodgeTateMaps.baseChangeEquiv`: pulling back a Hodge–Tate map `f` on
`T'` evaluates `f` at `h x` for each `x : T`. -/
@[simp]
theorem hodgeTateMaps.baseChangeEquiv_apply [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ' γ' u) (x : T) :
    ((hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh f : hodgeTateMaps j ρ γ u) :
      T →ₛₗ[γ] ℂ_[p]) x = f.val (h x) := by
  rw [← LinearEquiv.coe_toLinearMap, hodgeTateMaps.toLinearMap_baseChangeEquiv]
  simp only [hodgeTateMaps.pull_apply, LinearMap.comp_apply,
    LinearMap.coe_toSemilinearMapOfCompHom]

/-- Inverse restriction law for `hodgeTateMaps.baseChangeEquiv`: extending a Hodge–Tate map `f`
on `T` produces a Hodge–Tate map on `T'` whose value at `h x` is `f.val x`. -/
@[simp]
theorem hodgeTateMaps.baseChangeEquiv_symm_apply [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ γ u) (x : T) :
    (((hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).symm f : hodgeTateMaps j ρ' γ' u) :
      T' →ₛₗ[γ'] ℂ_[p]) (h x) = f.val x := by
  have happly := hodgeTateMaps.baseChangeEquiv_apply u h hbc hγ' hh
    ((hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).symm f) x
  simpa only [LinearEquiv.apply_symm_apply] using happly.symm

/-- A Hodge–Tate map `g` on `T'` equals the base-change extension
`(hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).symm f` if and only if `g` agrees with `f` on the
image of `h`. -/
theorem hodgeTateMaps.eq_baseChangeEquiv_symm_iff [RingHomCompTriple (algebraMap R R') γ' γ]
    (u : ℤ) (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ γ u) (g : hodgeTateMaps j ρ' γ' u) :
    g = (hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).symm f ↔
      ∀ x : T, g.val (h x) = f.val x := by
  rw [LinearEquiv.eq_symm_apply, Subtype.ext_iff, LinearMap.ext_iff]
  simp only [hodgeTateMaps.baseChangeEquiv_apply]

/-- Extension of scalars preserves Hodge–Tate jumps: under the hypotheses of
`hodgeTateMaps.baseChangeEquiv`, `hodgeTateJump j ρ' γ' u = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_baseChange [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateJump j ρ' γ' u = hodgeTateJump j ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).finrank_eq

/-- Under the hypotheses of `hodgeTateMaps.baseChangeEquiv`, a multiset `J` is the multiset of
Hodge–Tate jumps for `(ρ', γ')` if and only if it is for `(ρ, γ)`. -/
theorem hasHodgeTateJumps_baseChange [RingHomCompTriple (algebraMap R R') γ' γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' γ' J ↔ HasHodgeTateJumps j ρ γ J := by
  simp only [hasHodgeTateJumps_iff, hodgeTateJump_baseChange _ h hbc hγ' hh]

end BaseChange

section BaseChangeRep

variable {p : ℕ} [Fact p.Prime] {Γ R R' T : Type*} [Monoid Γ]
  [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [AddCommMonoid T] [Module R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]} {γ' : R' →+* ℂ_[p]}

private theorem eventually_baseChange_mk (x : T) :
    ∀ᶠ g in comap j (𝓝 1),
      TensorProduct.mk R R' T 1 (ρ g x) = ρ.baseChange R' g (TensorProduct.mk R R' T 1 x) :=
  Eventually.of_forall fun g ↦ by
    simp only [Representation.baseChange_apply, TensorProduct.mk_apply, LinearMap.baseChange_tmul]

/-- Extension of scalars of a representation `ρ` to `R' ⊗[R] T` induces a `PadicAlgCl p`-linear
equivalence on Hodge–Tate weight spaces whenever scalars `γ' r` are eventually fixed near `1`. -/
noncomputable def hodgeTateMaps.baseChangeRepEquiv [RingHomCompTriple (algebraMap R R') γ' γ]
    (u : ℤ) (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r) :
    hodgeTateMaps j (ρ.baseChange R') γ' u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ γ u :=
  hodgeTateMaps.baseChangeEquiv u (TensorProduct.mk R R' T 1) (TensorProduct.isBaseChange R T R')
    hγ' eventually_baseChange_mk

@[simp]
theorem hodgeTateMaps.baseChangeRepEquiv_apply [RingHomCompTriple (algebraMap R R') γ' γ]
    (u : ℤ) (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (f : hodgeTateMaps j (ρ.baseChange R') γ' u) (x : T) :
    ((hodgeTateMaps.baseChangeRepEquiv u hγ' f : hodgeTateMaps j ρ γ u) : T →ₛₗ[γ] ℂ_[p]) x =
      f.val (1 ⊗ₜ[R] x) :=
  hodgeTateMaps.baseChangeEquiv_apply u (TensorProduct.mk R R' T 1)
    (TensorProduct.isBaseChange R T R') hγ' eventually_baseChange_mk f x

@[simp]
theorem hodgeTateMaps.baseChangeRepEquiv_symm_apply [RingHomCompTriple (algebraMap R R') γ' γ]
    (u : ℤ) (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (f : hodgeTateMaps j ρ γ u) (x : T) :
    (((hodgeTateMaps.baseChangeRepEquiv u hγ').symm f :
        hodgeTateMaps j (ρ.baseChange R') γ' u) : R' ⊗[R] T →ₛₗ[γ'] ℂ_[p]) (1 ⊗ₜ[R] x) =
      f.val x :=
  hodgeTateMaps.baseChangeEquiv_symm_apply u (TensorProduct.mk R R' T 1)
    (TensorProduct.isBaseChange R T R') hγ' eventually_baseChange_mk f x

/-- Extension of scalars of a representation `ρ` to `R' ⊗[R] T` preserves Hodge–Tate jumps whenever
scalars `γ' r` are eventually fixed near `1`. -/
theorem hodgeTateJump_baseChangeRep [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r) :
    hodgeTateJump j (ρ.baseChange R') γ' u = hodgeTateJump j ρ γ u :=
  hodgeTateJump_baseChange u (TensorProduct.mk R R' T 1) (TensorProduct.isBaseChange R T R')
    hγ' eventually_baseChange_mk

/-- Extension of scalars of a representation `ρ` to `R' ⊗[R] T` preserves `HasHodgeTateJumps`
whenever scalars `γ' r` are eventually fixed near `1`. -/
theorem hasHodgeTateJumps_baseChangeRep [RingHomCompTriple (algebraMap R R') γ' γ]
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r) (J : Multiset ℤ) :
    HasHodgeTateJumps j (ρ.baseChange R') γ' J ↔ HasHodgeTateJumps j ρ γ J :=
  hasHodgeTateJumps_baseChange (TensorProduct.mk R R' T 1) (TensorProduct.isBaseChange R T R')
    hγ' eventually_baseChange_mk J

end BaseChangeRep

section AlgebraicBaseChange

variable {p : ℕ} [Fact p.Prime] {Γ R R' T T' : Type*} [Monoid Γ]
  [CommSemiring R] [CommRing R'] [Algebra R R']
  [Algebra ℚ_[p] R'] [Algebra.IsAlgebraic ℚ_[p] R']
  [AddCommMonoid T] [Module R T]
  [AddCommMonoid T'] [Module R T'] [Module R' T'] [IsScalarTower R R' T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {ρ' : Representation R' Γ T'} {γ : R →+* ℂ_[p]}

/-- Extension of scalars for Hodge–Tate weight spaces to an algebraic `ℚ_p`-algebra `R'` (such as
`PadicAlgCl p`): for any `γ' : R' →ₐ[ℚ_p] ℂ_p`, compatible `γ : R →+* ℂ_p`, and eventually
equivariant base change `h : T →ₗ[R] T'` (`IsBaseChange R' h`), pullback along `h` is a
`PadicAlgCl p`-linear equivalence on `hodgeTateMaps`, with no fixed-scalar hypothesis on `γ'`. -/
noncomputable def hodgeTateMaps.baseChangeEquivOfIsAlgebraic (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateMaps j ρ' (γ' : R' →+* ℂ_[p]) u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ γ u :=
  hodgeTateMaps.baseChangeEquiv u h hbc (eventually_comap_smul_algHom_apply j γ') hh

@[simp]
theorem hodgeTateMaps.baseChangeEquivOfIsAlgebraic_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ' (γ' : R' →+* ℂ_[p]) u) (x : T) :
    ((hodgeTateMaps.baseChangeEquivOfIsAlgebraic u γ' h hbc hh f : hodgeTateMaps j ρ γ u) :
      T →ₛₗ[γ] ℂ_[p]) x = f.val (h x) :=
  hodgeTateMaps.baseChangeEquiv_apply (γ' := (γ' : R' →+* ℂ_[p])) u h hbc
    (eventually_comap_smul_algHom_apply j γ') hh f x

@[simp]
theorem hodgeTateMaps.baseChangeEquivOfIsAlgebraic_symm_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ γ u) (x : T) :
    (((hodgeTateMaps.baseChangeEquivOfIsAlgebraic u γ' h hbc hh).symm f :
        hodgeTateMaps j ρ' (γ' : R' →+* ℂ_[p]) u) :
      T' →ₛₗ[(γ' : R' →+* ℂ_[p])] ℂ_[p]) (h x) = f.val x :=
  hodgeTateMaps.baseChangeEquiv_symm_apply (γ' := (γ' : R' →+* ℂ_[p])) u h hbc
    (eventually_comap_smul_algHom_apply j γ') hh f x

/-- Extension of scalars to an algebraic `ℚ_p`-algebra `R'` preserves Hodge–Tate jumps at every
`γ' : R' →ₐ[ℚ_p] ℂ_p`. -/
theorem hodgeTateJump_baseChange_of_isAlgebraic (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateJump j ρ' (γ' : R' →+* ℂ_[p]) u = hodgeTateJump j ρ γ u :=
  hodgeTateJump_baseChange (γ' := (γ' : R' →+* ℂ_[p])) u h hbc
    (eventually_comap_smul_algHom_apply j γ') hh

/-- Extension of scalars to an algebraic `ℚ_p`-algebra `R'` preserves `HasHodgeTateJumps` at every
`γ' : R' →ₐ[ℚ_p] ℂ_p`. -/
theorem hasHodgeTateJumps_baseChange_of_isAlgebraic (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' (γ' : R' →+* ℂ_[p]) J ↔ HasHodgeTateJumps j ρ γ J :=
  hasHodgeTateJumps_baseChange (γ' := (γ' : R' →+* ℂ_[p])) h hbc
    (eventually_comap_smul_algHom_apply j γ') hh J

/-- Extension of scalars of a representation `ρ` to an algebraic `ℚ_p`-algebra `R'` induces a
`PadicAlgCl p`-linear equivalence on Hodge–Tate weight spaces for every `γ' : R' →ₐ[ℚ_p] ℂ_p`. -/
noncomputable def hodgeTateMaps.baseChangeRepEquivOfIsAlgebraic (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ] :
    hodgeTateMaps j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) u ≃ₗ[PadicAlgCl p]
      hodgeTateMaps j ρ γ u :=
  hodgeTateMaps.baseChangeRepEquiv u (eventually_comap_smul_algHom_apply j γ')

@[simp]
theorem hodgeTateMaps.baseChangeRepEquivOfIsAlgebraic_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (f : hodgeTateMaps j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) u) (x : T) :
    ((hodgeTateMaps.baseChangeRepEquivOfIsAlgebraic u γ' f : hodgeTateMaps j ρ γ u) :
      T →ₛₗ[γ] ℂ_[p]) x = f.val (1 ⊗ₜ[R] x) :=
  hodgeTateMaps.baseChangeRepEquiv_apply (γ' := (γ' : R' →+* ℂ_[p])) u
    (eventually_comap_smul_algHom_apply j γ') f x

@[simp]
theorem hodgeTateMaps.baseChangeRepEquivOfIsAlgebraic_symm_apply (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (f : hodgeTateMaps j ρ γ u) (x : T) :
    (((hodgeTateMaps.baseChangeRepEquivOfIsAlgebraic u γ').symm f :
        hodgeTateMaps j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) u) :
      R' ⊗[R] T →ₛₗ[(γ' : R' →+* ℂ_[p])] ℂ_[p]) (1 ⊗ₜ[R] x) = f.val x :=
  hodgeTateMaps.baseChangeRepEquiv_symm_apply (γ' := (γ' : R' →+* ℂ_[p])) u
    (eventually_comap_smul_algHom_apply j γ') f x

/-- Extension of scalars of a representation `ρ` to an algebraic `ℚ_p`-algebra `R'` preserves
Hodge–Tate jumps at every `γ' : R' →ₐ[ℚ_p] ℂ_p`. -/
theorem hodgeTateJump_baseChangeRep_of_isAlgebraic (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ] :
    hodgeTateJump j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) u = hodgeTateJump j ρ γ u :=
  hodgeTateJump_baseChangeRep (γ' := (γ' : R' →+* ℂ_[p])) u
    (eventually_comap_smul_algHom_apply j γ')

/-- Extension of scalars of a representation `ρ` to an algebraic `ℚ_p`-algebra `R'` preserves
`HasHodgeTateJumps` at every `γ' : R' →ₐ[ℚ_p] ℂ_p`. -/
theorem hasHodgeTateJumps_baseChangeRep_of_isAlgebraic (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ] (J : Multiset ℤ) :
    HasHodgeTateJumps j (ρ.baseChange R') (γ' : R' →+* ℂ_[p]) J ↔ HasHodgeTateJumps j ρ γ J :=
  hasHodgeTateJumps_baseChangeRep (γ' := (γ' : R' →+* ℂ_[p]))
    (eventually_comap_smul_algHom_apply j γ') J

end AlgebraicBaseChange

end PadicComplex
