/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Subobject
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist

/-!
# Coboundary injectivity, coboundary torsion, and cyclotomic vanishing

This file defines the linear coboundary map `Representation.coboundary` of a representation and
establishes general reduction lemmas for coboundary injectivity, coboundary torsion, and
cyclotomic-twist vanishing of submodules of `Γ → T` for Hodge–Tate representations without jump `0`.

## Main results

* `Representation.coboundary`: the `R`-linear map `x ↦ (fun g ↦ ρ g x - x)`.
* `PadicComplex.exists_coboundary_eq_smul_of_finrank_eq`: if `ρ.coboundary` is injective and
  `Z ≤ (Γ → T)` is a finite `R`-submodule containing all coboundaries with
  `finrank R Z = finrank R T`, then every `c ∈ Z` is torsion modulo coboundaries.
* `PadicComplex.coboundary_injective_of_hodgeTateJump_zero`: when `hodgeTateJump j ρ γ 0 = 0`,
  `ρ.coboundary` is injective (`T^Γ = 0`).
* `PadicComplex.apply_eq_zero_of_cyclotomic_of_ne_zero`: conditional vanishing for an arbitrary
  full-rank submodule `Z ≤ (Γ → T)` (`finrank R Z = finrank R T`) when `Γ` acts via `χ ^ (-a)` near
  `1` with `a ≠ 0` (in the crystalline-cocycle application, this full-rank equality holds when
  `a > 0`, i.e., when there are no negative Hodge–Tate jumps).

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/BlochKato.lean`
(`New.Period.IsPotentiallyCrystalline.exists_coboundary_eq_smul`,
`New.Period.crysCocycles.apply_eq_zero_of_cyclotomicGp`).
-/

public section

open Filter Module Submodule LinearMap Function
open scoped Topology

/-- The `R`-linear coboundary map `x ↦ (fun g ↦ ρ g x - x)` associated to a representation
`ρ : Representation R Γ T`. -/
def Representation.coboundary {R Γ T : Type*} [Semiring R] [Monoid Γ] [AddCommGroup T]
    [Module R T] (ρ : Representation R Γ T) : T →ₗ[R] Γ → T where
  toFun x g := ρ g x - x
  map_add' x y := funext fun g ↦ by simp; abel
  map_smul' r x := funext fun g ↦ by simp [smul_sub]

@[simp]
theorem Representation.coboundary_apply {R Γ T : Type*} [Semiring R] [Monoid Γ] [AddCommGroup T]
    [Module R T] (ρ : Representation R Γ T) (x : T) (g : Γ) :
    ρ.coboundary x g = ρ g x - x := by rfl

namespace PadicComplex

/-- If `Z ≤ (Γ → T)` is a finite `R`-submodule containing all coboundaries of `ρ`,
`ρ.coboundary` is injective, and `finrank R Z = finrank R T`, then every `c ∈ Z` is torsion modulo
coboundaries: there exist `t ≠ 0` in `R` and `x : T` such that `ρ.coboundary x = t • c`. -/
theorem exists_coboundary_eq_smul_of_finrank_eq {Γ R T : Type*} [Monoid Γ] [CommRing R]
    [IsDomain R] [AddCommGroup T] [Module R T]
    {ρ : Representation R Γ T} (hinj : Injective ρ.coboundary)
    {Z : Submodule R (Γ → T)} [Module.Finite R Z]
    (hcob : ∀ x : T, ρ.coboundary x ∈ Z)
    (hrank : Module.finrank R Z = Module.finrank R T)
    {c : Γ → T} (hc : c ∈ Z) :
    ∃ t ≠ (0 : R), ∃ x : T, ρ.coboundary x = t • c := by
  let d : T →ₗ[R] Z := ρ.coboundary.codRestrict Z hcob
  have hd : Injective d := fun x y hxy ↦ hinj (congrArg Subtype.val hxy)
  have h_quot : Module.finrank R (Z ⧸ d.range) = 0 := by
    have hadd := Submodule.finrank_quotient_add_finrank d.range
    rw [LinearMap.finrank_range_of_inj hd, hrank] at hadd
    omega
  obtain ⟨t, ht, hmem⟩ := Module.finrank_eq_zero_iff.mp h_quot (d.range.mkQ ⟨c, hc⟩)
  rw [← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
  obtain ⟨x, hx⟩ := hmem
  exact ⟨t, ht, x, congrArg Subtype.val hx⟩

section HodgeTateCoboundary

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommRing R]
  [AddCommGroup T] [Module R T] [Module.Free R T] [Module.Finite R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- If `Set.range j ∈ 𝓝 1`, `γ : R →+* ℂ_[p]` is injective with scalars eventually fixed near `1`,
`T →ₛₗ[γ] ℂ_[p]` is spanned by Hodge–Tate maps, and `hodgeTateJump j ρ γ 0 = 0`, then
`ρ.coboundary` is injective (equivalently, `T^Γ = 0`). -/
theorem coboundary_injective_of_hodgeTateJump_zero {m : Type*} (hj : Set.range j ∈ 𝓝 1)
    (hγ : Injective γ) (hγ_fix : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {k : m → ℤ} {b : m → (T →ₛₗ[γ] ℂ_[p])} (hb : ∀ y, b y ∈ hodgeTateMaps j ρ γ (k y))
    (hb_span : ⊤ ≤ Submodule.span ℂ_[p] (Set.range b))
    (h0 : hodgeTateJump j ρ γ 0 = 0) :
    Injective ρ.coboundary := by
  have : IsDomain R := hγ.isDomain
  refine (injective_iff_map_eq_zero ρ.coboundary).mpr fun x hx ↦ ?_
  by_contra hx_ne
  have htriv_jump : hodgeTateJump j (Representation.trivial R Γ R) γ 0 ≠ 0 := by
    have hJ := hasHodgeTateJumps_trivial (j := j) (Γ := Γ) (R := R) (T := R) (γ := γ) hj hγ_fix
    rw [((hasHodgeTateJumps_iff _ _ _ _).mp hJ) 0]
    simp [Module.finrank_self]
  have hjump := exists_hodgeTateJump_ne_zero_of_jointly_injective (ι := Unit)
    (S := fun () ↦ T) (m := fun () ↦ m) (n := fun () ↦ Module.Free.ChooseBasisIndex R T)
    (ρ := Representation.trivial R Γ R) (τ := fun () ↦ ρ)
    (e := Basis.singleton Unit R) (c := fun () ↦ Module.Free.chooseBasis R T)
    (f := fun () ↦ LinearMap.toSpanSingleton R T x)
    (hf := fun () a ↦ Eventually.of_forall fun g ↦ by
      have hx_fix : ρ g x = x := sub_eq_zero.mp (congrFun hx g)
      simp [hx_fix])
    (hinj := fun a ha ↦ (smul_eq_zero.mp (ha ())).resolve_right hx_ne)
    (k := fun () ↦ k) (b := fun () ↦ b) (hb := fun () ↦ hb) (hb_span := fun () ↦ hb_span)
    hj hγ htriv_jump
  exact hjump.elim fun () hne ↦ hne h0

/-- Conditional cyclotomic-twist vanishing (`a ≠ 0`): if `Γ` acts on `T` near `1` through a scalar
`a_char : Γ → R` matching `χ ^ (-a)` near `1` (`a ≠ 0`), and `Z ≤ (Γ → T)` is a finite
`R`-submodule containing all coboundaries with `finrank R Z = finrank R T`, then every `c ∈ Z`
vanishes at every `s : Γ` with `ρ s = 1`. In the crystalline-cocycle application, the full-rank
hypothesis `hrank` holds when there are no negative Hodge–Tate jumps (i.e. `a > 0`). -/
theorem apply_eq_zero_of_cyclotomic_of_ne_zero (hj : Set.range j ∈ 𝓝 1) (hγ : Injective γ)
    (hγ_fix : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (a_char : Γ → R) {a : ℤ} (ha : a ≠ 0)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a_char g) = twist (-a) (j g).toRingEquiv)
    (h_act : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = a_char g • x)
    {Z : Submodule R (Γ → T)} [Module.Finite R Z]
    (hcob : ∀ x : T, ρ.coboundary x ∈ Z)
    (hrank : Module.finrank R Z = Module.finrank R T)
    {c : Γ → T} (hc : c ∈ Z) {s : Γ} (hρs : ρ s = 1) :
    c s = 0 := by
  classical
  have : IsDomain R := hγ.isDomain
  let e := Module.Free.chooseBasis R T
  let b : Basis (Module.Free.ChooseBasisIndex R T) ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) :=
    Basis.ofEquivFun (e.semilinearMapEquivFun ℂ_[p] γ)
  have hb : ∀ i, b i ∈ hodgeTateMaps j ρ γ a := fun i ↦
    mem_hodgeTateMaps_of_span e.span_eq hγ_fix fun _ ⟨l, hl⟩ ↦ hl ▸
      (h_char.and (h_act (e l))).mono fun g ⟨hg, hgl⟩ ↦ by
        have hval : b i (e l) = if i = l then 1 else 0 := by
          simp [b, Pi.single_apply, eq_comm]
        rw [hgl, map_smulₛₗ, hg, hval]
        split_ifs <;> simp
  have h0 : hodgeTateJump j ρ γ 0 = 0 := by
    have hJ := hasHodgeTateJumps_of_cyclotomic (j := j) (ρ := ρ) (γ := γ) hj hγ_fix a_char (-a)
      h_char h_act
    simpa [Multiset.count_replicate, ha] using ((hasHodgeTateJumps_iff _ _ _ _).mp hJ) 0
  have hinj : Injective ρ.coboundary :=
    coboundary_injective_of_hodgeTateJump_zero hj hγ hγ_fix hb b.span_eq.ge h0
  obtain ⟨t, ht, x, hx⟩ := exists_coboundary_eq_smul_of_finrank_eq hinj hcob hrank hc
  have hs : t • c s = 0 := by
    have := congrFun hx s
    simpa [hρs] using this.symm
  exact (smul_eq_zero.mp hs).resolve_left ht

end HodgeTateCoboundary

end PadicComplex
