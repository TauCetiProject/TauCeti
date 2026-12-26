/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Topology
public import TauCeti.Algebra.Lie.Pi.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Formal currents in a finite product

Mathlib's `TensorProduct.piRight` identifies currents in a finite product with families of
currents. The identification respects the Lie bracket, and the order topology agrees with
the product topology since a finite family admits a common cutoff. This lets one transport
continuous cocycles between the two descriptions.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries Topology
open Filter

namespace TauCeti.CurrentAlgebra

variable {ι : Type*} (R : Type*) [CommRing R] (L : ι → Type*)

/-- Taking a Laurent coefficient commutes with projection to a factor. -/
@[simp]
theorem coeff_piRightHom [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    (n : ℤ) (u : currentAlgebra R (∀ i, L i)) (i : ι) :
    coeff R (L i) n (TensorProduct.piRightHom R R R⸨X⸩ L u i) =
      coeff R (∀ j, L j) n u i := by
  induction u using TensorProduct.inductionOn with
  | tmul f x => simp
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]

variable [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]

-- Match the coefficientwise algebra structure used by the current bracket.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- Each coordinate of the tensor comparison is scalar extension of the Lie projection. -/
theorem piRightHom_apply_eq_map_proj (u : currentAlgebra R (∀ i, L i)) (i : ι) :
    TensorProduct.piRightHom R R R⸨X⸩ L u i =
      LieAlgebra.ExtendScalars.map (AlgHom.id R R⸨X⸩) (LieHom.proj i) u := by
  induction u using TensorProduct.inductionOn with
  | tmul f x => simp
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

variable [Fintype ι] [DecidableEq ι]

/-- Currents in a finite product are the product of the current Lie algebras. -/
def piEquiv : currentAlgebra R (∀ i, L i) ≃ₗ⁅R⁆ (∀ i, currentAlgebra R (L i)) where
  __ := TensorProduct.piRight R R R⸨X⸩ L
  map_lie' {u v} := by
    funext i
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
      TensorProduct.piRight_apply, LieAlgebra.Pi.bracket_apply, piRightHom_apply_eq_map_proj,
      LieHom.map_lie]

theorem piEquiv_apply (u : currentAlgebra R (∀ i, L i)) :
    piEquiv R L u = TensorProduct.piRight R R R⸨X⸩ L u := (rfl)

theorem piEquiv_symm_apply (u : ∀ i, currentAlgebra R (L i)) :
    (piEquiv R L).symm u = (TensorProduct.piRight R R R⸨X⸩ L).symm u := (rfl)

@[simp]
theorem piEquiv_tmul (f : R⸨X⸩) (x : ∀ i, L i) :
    piEquiv R L (f ⊗ₜ[R] x) = fun i ↦ f ⊗ₜ[R] x i := by
  simp [piEquiv_apply]

@[simp]
theorem piEquiv_symm_single_tmul (i : ι) (f : R⸨X⸩) (x : L i) :
    (piEquiv R L).symm (Pi.single i (f ⊗ₜ[R] x)) = f ⊗ₜ[R] Pi.single i x := by
  rw [piEquiv_symm_apply, TensorProduct.piRight_symm_single]

/-- The order filtration of currents in the product is the coordinatewise filtration. -/
theorem mem_orderSubmodule_iff_piEquiv (N : ℤ) (u : currentAlgebra R (∀ i, L i)) :
    u ∈ orderSubmodule R (∀ i, L i) N ↔
      ∀ i, piEquiv R L u i ∈ orderSubmodule R (L i) N := by
  simp only [mem_orderSubmodule_iff, piEquiv_apply, TensorProduct.piRight_apply,
    coeff_piRightHom]
  exact ⟨fun h i n hn ↦ congrFun (h n hn) i, fun h n hn ↦ funext fun i ↦ h i n hn⟩

/-- Convergence of currents in a finite product is equivalent to coordinatewise convergence. -/
theorem tendsto_piEquiv_iff {α : Type*} {l : Filter α}
    {f : α → currentAlgebra R (∀ i, L i)} {u : currentAlgebra R (∀ i, L i)} :
    Tendsto (fun a ↦ piEquiv R L (f a)) l (𝓝 (piEquiv R L u)) ↔ Tendsto f l (𝓝 u) := by
  rw [tendsto_pi_nhds, tendsto_nhds_iff]
  simp only [tendsto_nhds_iff, mem_orderSubmodule_iff_piEquiv R L, map_sub, Pi.sub_apply,
    eventually_all]
  exact forall_comm

/-- Projection to the family of current algebras is continuous. -/
@[fun_prop]
theorem continuous_piEquiv : Continuous (piEquiv R L) :=
  continuous_iff_continuousAt.mpr fun _ ↦ (tendsto_piEquiv_iff R L).mpr tendsto_id

/-- Assembling a finite family of currents into one current is continuous. -/
@[fun_prop]
theorem continuous_piEquiv_symm : Continuous (piEquiv R L).symm := by
  refine continuous_iff_continuousAt.mpr fun u ↦ (tendsto_piEquiv_iff R L).mp ?_
  simp only [LieEquiv.apply_symm_apply]
  exact tendsto_id

end TauCeti.CurrentAlgebra
