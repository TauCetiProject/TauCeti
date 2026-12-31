/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Periodicity
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.PeriodicSystem
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Ideal.OneAddLocalisation
import TauCeti.RingTheory.Ideal.Operations

/-!
# Nakayama's lemma for periodic systems of modules

Let `(B, V, O_B, 𝓛)` be an EL datum over a discrete valuation ring `O` with maximal ideal `𝔪`, let
`ϖ` be a uniformizer of `O_B`, and let `Λ ↦ M_Λ` be a periodic system of finitely generated modules
over an `O`-algebra `R`. A power of `ϖ` lies in `𝔪 O_B`, so the transition map `M_{ϖⁿΛ} → M_Λ` has
its image in `𝔪 M_Λ` for some `n`. Hence a subsystem `Λ ↦ N_Λ` which generates the cokernels of
`M_Λ' → M_Λ` for all immediate predecessors `Λ'` of `Λ` is equal to `M_Λ` up to `𝔪 M_Λ`, and by
Nakayama's lemma it contains `r M_Λ` for some `r ∈ 1 + 𝔪 R`. By periodicity it is enough to look at
one period of lattices `Λ`, and one element `r` serves all of them.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.exists_sub_one_mem_forall_smul_mem`: Nakayama's lemma for periodic
  systems.
-/

public section

open IsLocalRing TauCeti.IntegralOrder

universe u w

namespace TauCeti.ELDatum.PeriodicSystem

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V} [IsDomain O]
  [IsDiscreteValuationRing O] [IsFractionRing O K] {R : Type u} [CommRing R] [Algebra O R]
  {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)
  (P : PeriodicSystem.{u, w} D R) (N : ∀ Λ, Submodule R (P.obj Λ))
  (hN : ∀ (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ'), ∀ m ∈ N Λ, P.map b h m ∈ N Λ')
  (Λ₀ : D.Lattice)
  (hgen : ∀ {Λ' Λ : D.Lattice} (h : Λ' ⋖ Λ), Λ ∈ Set.Ioc (ϖ • Λ₀) Λ₀ →
    ∀ m, ∃ n ∈ N Λ, ∃ m', m = n + P.transition h.le m')
include hϖ hN hgen

/-- If the subsystem `N` generates the cokernels of the maps `M_Λ' → M_Λ` for `Λ' ⋖ Λ` with `Λ` in
one period, it generates all of them. -/
private theorem gen_of_covBy {Λ' Λ : D.Lattice} (h : Λ' ⋖ Λ) (m : P.obj Λ) :
    ∃ n ∈ N Λ, ∃ m', m = n + P.transition h.le m' := by
  obtain ⟨k, hk⟩ := Lattice.exists_zpow_smul_mem_Ioc hϖ Λ₀ (Lattice.smul_lt_self_of_lt hϖ h.lt)
  obtain ⟨n, hn, m', hm⟩ := hgen ((Lattice.smul_covBy_smul_iff _).2 h) hk (P.periodicity _ _ m)
  obtain ⟨m', rfl⟩ := (P.periodicity _ _).surjective m'
  refine ⟨(P.periodicity _ _).symm n, ?_, m', (P.periodicity (ϖ ^ k) _).injective ?_⟩
  · rw [P.periodicity_symm_apply]
    exact hN _ _ _ hn
  · rw [hm, map_add, LinearEquiv.apply_symm_apply, P.periodicity_transition]

/-- The subsystem `N` generates the cokernels of all transition maps. -/
private theorem gen_of_le {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) (m : P.obj Λ) :
    ∃ n ∈ N Λ, ∃ m', m = n + P.transition h m' := by
  let S : Set D.Lattice := {M | ∃ (_ : Λ' ≤ M) (h : M ≤ Λ), ∀ m,
    ∃ n ∈ N Λ, ∃ m', m = n + P.transition h m'}
  have hS : S.Finite := (Set.finite_Icc Λ' Λ).subset fun M hM ↦ ⟨hM.1, hM.2.1⟩
  obtain ⟨M, ⟨hM, hMΛ, hgenM⟩, hmin⟩ := hS.exists_minimal
    ⟨Λ, h, le_rfl, fun m ↦ ⟨0, zero_mem _, m, by simp⟩⟩
  rcases hM.eq_or_lt with rfl | hlt
  · exact hgenM m
  obtain ⟨M', hM', hcov⟩ := exists_le_covBy_of_lt hlt
  refine absurd (hmin (y := M') ⟨hM', hcov.le.trans hMΛ, fun m ↦ ?_⟩ hcov.le) hcov.lt.not_ge
  obtain ⟨n, hn, m₁, rfl⟩ := hgenM m
  obtain ⟨n₁, hn₁, m₂, rfl⟩ := P.gen_of_covBy hϖ N hN Λ₀ hgen hcov m₁
  refine ⟨n + P.transition hMΛ n₁, add_mem hn ?_, m₂, by simp [add_assoc]⟩
  rw [P.transition_apply]
  exact hN _ _ _ hn₁

/-- The conclusion of Nakayama's lemma for one lattice `Λ`. -/
private theorem exists_smul_mem [∀ Λ, Module.Finite R (P.obj Λ)] (Λ : D.Lattice) :
    ∃ r : R, r - 1 ∈ (maximalIdeal O).map (algebraMap O R) ∧ ∀ m : P.obj Λ, r • m ∈ N Λ := by
  obtain ⟨n, hn⟩ := hϖ.exists_pow_mem
  have hle : (⊤ : Submodule R (P.obj Λ)) ≤
      N Λ ⊔ (maximalIdeal O).map (algebraMap O R) • (⊤ : Submodule R (P.obj Λ)) := by
    intro m _
    have hmem : (((ϖ ^ n : D.normalizer) : Bˣ) : B) ∈ D.order := by simpa using pow_mem hϖ.mem n
    obtain ⟨x, hx, m', rfl⟩ := P.gen_of_le hϖ N hN Λ₀ hgen (Lattice.smul_le_self hmem Λ) m
    refine add_mem (Submodule.mem_sup_left hx) (Submodule.mem_sup_right ?_)
    obtain ⟨y, rfl⟩ := (P.periodicity _ _).surjective m'
    rw [P.transition_periodicity _ ⟨_, hmem⟩ rfl]
    -- `a ↦ a y` is semilinear over `O → R`, so it maps `𝔪 O_B` into `𝔪 R M_Λ`
    let f : D.order →ₛₗ[algebraMap O R] P.obj Λ :=
      { (LinearMap.applyₗ y).toAddMonoidHom.comp (P.action Λ).toAddMonoidHom with
        map_smul' c a := by simp [Algebra.smul_def] }
    have hf (a : D.order) : f a = P.action Λ a y := by simp [f]
    have hpow : (⟨_, hmem⟩ : D.order) = ⟨_, hϖ.mem⟩ ^ n := Subtype.ext (by simp)
    rw [hpow, ← hf, ← Submodule.mem_comap]
    exact Submodule.smul_top_le_comap_smul_topₛₗ le_rfl f hn
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top) le_top hle
  exact ⟨r, hr, fun m ↦ hr' (Submodule.smul_mem_pointwise_smul m r ⊤ Submodule.mem_top)⟩

/-- **Nakayama's lemma for periodic systems.** Let `Λ ↦ M_Λ` be a periodic system of finitely
generated modules over `R`, and let `N_Λ ⊆ M_Λ` be submodules stable under the maps lying over all
the elements `b`. Suppose that `N_Λ` generates the cokernel of `M_Λ' → M_Λ` whenever `Λ'` is the
immediate predecessor of a lattice `Λ` in the period `ϖ Λ₀ < Λ ≤ Λ₀`. Then there is an element
`r ∈ 1 + 𝔪 R` with `r M_Λ ⊆ N_Λ` for all `Λ`. -/
theorem exists_sub_one_mem_forall_smul_mem [∀ Λ, Module.Finite R (P.obj Λ)] :
    ∃ r : R, r - 1 ∈ (maximalIdeal O).map (algebraMap O R) ∧ ∀ Λ, ∀ m : P.obj Λ, r • m ∈ N Λ := by
  choose r hr hrN using P.exists_smul_mem hϖ N hN Λ₀ hgen
  let s := Finset.Icc (ϖ • Λ₀) Λ₀
  refine ⟨∏ Λ ∈ s, r Λ, ?_, fun Λ m ↦ ?_⟩
  · obtain ⟨a, ha, h⟩ := (Ideal.mem_oneAdd _).1 <| prod_mem (t := s) fun Λ _ ↦
      (Ideal.mem_oneAdd _).2 ⟨_, hr Λ, (add_sub_cancel _ _).symm⟩
    rwa [h, add_sub_cancel_left]
  · obtain ⟨k, hk⟩ := Lattice.exists_zpow_smul_mem_Icc hϖ Λ₀ Λ
    have h1 : ∀ x : P.obj (ϖ ^ k • Λ), (∏ Λ ∈ s, r Λ) • x ∈ N _ := fun x ↦ by
      rw [← Finset.mul_prod_erase s r (Finset.mem_Icc.2 hk), mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ (hrN _ x)
    have h2 := hN _ (inv_smul_smul (ϖ ^ k) Λ).le _ (h1 (P.periodicity _ _ m))
    rwa [← P.periodicity_symm_apply, map_smul, LinearEquiv.symm_apply_apply] at h2

end TauCeti.ELDatum.PeriodicSystem
