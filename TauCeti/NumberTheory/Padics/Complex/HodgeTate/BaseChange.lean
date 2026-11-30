/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
public import TauCeti.Algebra.Module.LinearMap.CompHom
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

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.
* Adapted and generalized from `grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC):
  `New.Period.jump_baseChange`.
-/

public section

open Topology Filter Module

namespace PadicComplex

section BaseChange

variable {p : ℕ} [Fact p.Prime] {Γ R R' T T' : Type*} [Monoid Γ]
  [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [AddCommMonoid T] [Module R T]
  [AddCommMonoid T'] [Module R T'] [Module R' T'] [IsScalarTower R R' T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {ρ' : Representation R' Γ T'}
  {γ : R →+* ℂ_[p]} {γ' : R' →+* ℂ_[p]}

private noncomputable def hodgeTateMaps.baseChangeLift (γ' : R' →+* ℂ_[p])
    [RingHomCompTriple (algebraMap R R') γ' γ] (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (f : T →ₛₗ[γ] ℂ_[p]) : T' →ₛₗ[γ'] ℂ_[p] :=
  letI : Module R' ℂ_[p] := Module.compHom ℂ_[p] γ'
  letI : Module R ℂ_[p] := Module.compHom ℂ_[p] (algebraMap R R')
  haveI : IsScalarTower R R' ℂ_[p] := IsScalarTower.of_compHom R R' ℂ_[p]
  have hcompat : ∀ (r : R) (c : ℂ_[p]), r • c = γ r • c := fun r c ↦ by
    rw [MulAction.compHom_smul_def (algebraMap R R').toMonoidHom,
      MulAction.compHom_smul_def γ'.toMonoidHom]
    exact congrArg (· • c)
      (RingHomCompTriple.comp_apply (σ₁₂ := algebraMap R R') (σ₂₃ := γ') (σ₁₃ := γ))
  (hbc.lift (f.toLinearMapOfCompHom hcompat)).toSemilinearMapOfCompHom fun r c ↦
    MulAction.compHom_smul_def γ'.toMonoidHom r c

@[simp]
private theorem hodgeTateMaps.baseChangeLift_apply (γ' : R' →+* ℂ_[p])
    [RingHomCompTriple (algebraMap R R') γ' γ] (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (f : T →ₛₗ[γ] ℂ_[p]) (x : T) :
    hodgeTateMaps.baseChangeLift γ' h hbc f (h x) = f x := by
  let _ : Module R' ℂ_[p] := Module.compHom ℂ_[p] γ'
  let _ : Module R ℂ_[p] := Module.compHom ℂ_[p] (algebraMap R R')
  have _ : IsScalarTower R R' ℂ_[p] := IsScalarTower.of_compHom R R' ℂ_[p]
  have hcompat : ∀ (r : R) (c : ℂ_[p]), r • c = γ r • c := fun r c ↦ by
    rw [MulAction.compHom_smul_def (algebraMap R R').toMonoidHom,
      MulAction.compHom_smul_def γ'.toMonoidHom]
    exact congrArg (· • c)
      (RingHomCompTriple.comp_apply (σ₁₂ := algebraMap R R') (σ₂₃ := γ') (σ₁₃ := γ))
  simpa only [baseChangeLift, LinearMap.coe_toSemilinearMapOfCompHom,
    LinearMap.coe_toLinearMapOfCompHom] using hbc.lift_eq (f.toLinearMapOfCompHom hcompat) x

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
    ⟨hodgeTateMaps.baseChangeLift γ' h hbc f.val, by
      refine mem_hodgeTateMaps_of_span hbc.span_range_eq_top hγ' ?_
      rintro _ ⟨x, rfl⟩
      filter_upwards [hh x, (mem_hodgeTateMaps.mp f.property) x] with g h_eq hw
      have hFrho : hodgeTateMaps.baseChangeLift γ' h hbc f.val (ρ' g (h x)) = f.val (ρ g x) := by
        rw [← h_eq, hodgeTateMaps.baseChangeLift_apply]
      simpa only [hodgeTateMaps.baseChangeLift_apply, hFrho] using hw⟩
  LinearEquiv.ofBijective (hodgeTateMaps.pull u hₛ hhₛ) <|
    Function.bijective_iff_has_inverse.mpr
      ⟨liftHT,
        fun f ↦ Subtype.ext <| LinearMap.ext_on_range hbc.span_range_eq_top fun x ↦ by
          simpa only [LinearMap.comp_apply, hₛ,
            LinearMap.coe_toSemilinearMapOfCompHom] using
            (hodgeTateMaps.baseChangeLift_apply γ' h hbc _ x).trans <|
              congrArg (fun g : T →ₛₗ[γ] ℂ_[p] ↦ g x) (hodgeTateMaps.pull_apply u hₛ hhₛ f),
        fun f ↦ Subtype.ext <|
          (hodgeTateMaps.pull_apply u hₛ hhₛ (liftHT f)).trans <| LinearMap.ext fun x ↦ by
            simpa only [LinearMap.comp_apply, hₛ, LinearMap.coe_toSemilinearMapOfCompHom] using
              hodgeTateMaps.baseChangeLift_apply γ' h hbc f.val x⟩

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

end PadicComplex
