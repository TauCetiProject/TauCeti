/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Word.Coordinates
public import TauCeti.Geometry.Lie.Subgroup.Unipotent.Algebraic
import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# Exponential coordinates for a unipotent matrix group

Let `ρ` be a closed embedding of a group into a real general linear group.
If `U` is a connected closed subgroup and each element of `ρ(U)` is unipotent,
`nonempty_expCoordinates` gives global exponential coordinates on `U`.
The exponential and the finite logarithm are continuous inverse maps between
`U` and the linear Lie algebra of `ρ(U)`. These coordinates give a factorization
of words into products of powers.
-/

public section

open Set Topology
open scoped Matrix.Norms.Operator

open Subgroup IsNilpotent

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {U : Subgroup G}

/-- A connected closed unipotent matrix subgroup has exponential coordinates. -/
theorem nonempty_expCoordinates [ConnectedSpace U] (hρ : IsClosedEmbedding ρ)
    (hU : IsClosed (U : Set G)) (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) :
    Nonempty (ExpCoordinates U (Matrix ι ι ℝ)) := by
  let K := U.map ρ
  have hc : IsConnected (U : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  have hcK : ConnectedSpace K :=
    isConnected_iff_connectedSpace.mp (hc.image ρ hρ.continuous.continuousOn)
  have hk : IsClosed (K : Set (Matrix.GeneralLinearGroup ι ℝ)) := hρ.isClosedMap _ hU
  have hn' : ∀ a ∈ K, IsNilpotent (a.val - 1) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hn _ hu
  let A := K.linearLieSubalgebra.toSubmodule
  have hA : ∀ x ∈ A, IsNilpotent x :=
    fun _ hx ↦ isNilpotent_of_mem_linearLieAlgebra hn'
      (Subgroup.mem_linearLieSubalgebra_iff.mp hx)
  let r : U →* Matrix ι ι ℝ := (Units.coeHom _).comp (ρ.comp U.subtype)
  have hru (u : U) : r u = (ρ u.val).val := by
    simp only [r, MonoidHom.comp_apply, Units.coeHom_apply, Subgroup.subtype_apply]
  have hnil (u : U) : IsNilpotent (r u - 1) := by rw [hru]; exact hn _ u.property
  have hr : Function.Injective r :=
    Units.val_injective.comp (hρ.injective.comp Subtype.val_injective)
  have hl (u : U) : IsNilpotent.log (r u) ∈ A := by
    have ha : ρ u.val ∈ K := ⟨_, u.property, rfl⟩
    rw [hru]
    exact ((K.coe_eq_setOf_isNilpotent_and_log_mem hk hn').subset ha).2
  let L : U → A := fun u ↦ ⟨_, hl u⟩
  have he (x : A) : ∃ u : U, ρ u.val = TauCeti.expUnit x.val := by
    obtain ⟨u, hu, he⟩ := expUnit_mem_of_mem_linearLieAlgebra
      (Subgroup.mem_linearLieSubalgebra_iff.mp x.property)
    exact ⟨⟨u, hu⟩, he⟩
  choose E hE using he
  have hre (x : A) : r (E x) = IsNilpotent.exp x.val := by
    rw [hru, hE, TauCeti.expUnit_coe]
    exact (hA x.val x.property).normedSpace_exp_eq_exp
  refine ⟨⟨K.linearLieSubalgebra, hA, ?_, r, hr, E, ?_, hre, L, ?_, ?_⟩⟩
  · cases isEmpty_or_nonempty ι with
    | inl h => rw [Subsingleton.elim (1 : Matrix ι ι ℝ) 0, norm_zero]; norm_num
    | inr h => rw [norm_one]
  · apply continuous_induced_rng.mpr
    apply hρ.isEmbedding.continuous_iff.mpr
    exact (TauCeti.continuous_expUnit.comp continuous_subtypeVal).congr fun x ↦ (hE x).symm
  · have hrc : Continuous r := Units.continuous_val.comp (hρ.continuous.comp continuous_subtypeVal)
    have hlog : Continuous (IsNilpotent.log ∘ r) :=
      (IsNilpotent.continuousOn_log (Fintype.card ι)).comp_continuous hrc
        (fun u ↦ Matrix.pow_card_eq_zero_of_isNilpotent (hnil u))
    exact hlog.subtype_mk hl
  · intro u
    apply hr
    rw [hre]
    simpa only [L] using (hnil u).exp_log

end TauCeti
