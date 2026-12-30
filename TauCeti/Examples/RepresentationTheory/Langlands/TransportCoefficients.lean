/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RepresentationTheory.Langlands.LHom.BaseChange
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.Topology.Algebra.Group.OpenKerHom.Basic

/-!
# Transport of L-homomorphisms from complex to `ℓ`-adic coefficients

Let `ι : ℂ ≃+* PadicAlgCl ℓ` be an isomorphism of fields. It exists by
`TauCeti.Padic.nonempty_ringEquiv_complex`, and it is not continuous, since `ℂ` is connected and
`PadicAlgCl ℓ` is totally disconnected. Nevertheless base change along `ι` applies to
L-homomorphisms with locally constant crossed cocycle, and to complex characters of nonarchimedean
groups.
-/

noncomputable section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

/-- The isomorphism `ι` is not continuous. -/
example : ¬ Continuous ι := fun h ↦
  zero_ne_one <| ι.injective <| (isPreconnected_univ.image ι h.continuousOn).subsingleton
    (Set.mem_image_of_mem ι (Set.mem_univ 0)) (Set.mem_image_of_mem ι (Set.mem_univ 1))

section LHom

variable {A B : _root_.CommHopfAlgCat.{0} ℂ} [Algebra.FiniteType ℂ B] {W : Type*} [Group W]
  [TopologicalSpace W] {σ : W →* Aut A} {τ : W →* Aut B} [Finite τ.range]

/-- An admissible complex L-homomorphism with locally constant crossed cocycle gives an admissible
`ℓ`-adic one, which is unramified at the same elements. -/
example (φ : LHom σ τ) (hφ : φ.IsAdmissible) (hc : IsLocallyConstant φ.cocycle) :
    letI := ι.toRingHom.toAlgebra
    ∃ φ' : LHom (baseChangeAction (PadicAlgCl ℓ) σ) (baseChangeAction (PadicAlgCl ℓ) τ),
      φ'.IsAdmissible ∧ ∀ w, φ'.cocycle w = 1 ↔ φ.cocycle w = 1 := by
  let := ι.toRingHom.toAlgebra
  exact ⟨φ.baseChange (PadicAlgCl ℓ) (φ.continuous_pointsBaseChange_cocycle_of_isLocallyConstant
    _ hc), hφ.baseChange _, fun w ↦ LHom.baseChange_cocycle_apply_eq_one_iff _⟩

end LHom

/-- The continuous complex characters of a nonarchimedean group are the `ℓ`-adic characters with
open kernel. -/
example (G : Type*) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] :
    (G →ₜ* ℂˣ) ≃* openKerHom G (PadicAlgCl ℓ)ˣ :=
  (openKerHom.continuousMonoidHomEquiv fun χ ↦
    χ.isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ)).trans
      (openKerHom.congrRight (Units.mapEquiv ι.toMulEquiv))

end TauCeti.Langlands
