/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.Hamiltonian

/-!
# Spectrum witnesses for abstract quantum-double boundary-word models

This file gives two concrete spectrum witnesses for the commuting Hamiltonian
`TauCeti.QuantumDoubleModel.hamiltonian` in the abstract boundary-word framework (not necessarily
arising from closed surface cellulations):

* `one_mem_spectrum_real_hamiltonian_single_loop`: on a single-vertex, single-loop,
  single-plaquette model for any nontrivial finite group `G`, the excited energy `1` lies in the
  real spectrum.
* `spectrum_real_hamiltonian_empty_eq_singleton_zero`: on any edgeless model for any finite group
  `G`, finite vertex set `V`, and finite face set `F`, the real spectrum is `{0}`, showing that
  energy `1` need not be attained on every abstract boundary-word model.
-/

public section

open Matrix

namespace TauCeti.QuantumDoubleModel

/-- On a single-vertex, single-loop, single-plaquette abstract boundary-word model for any
nontrivial finite group `G`, the excited energy `1` lies in the real spectrum of `hamiltonian`. -/
theorem one_mem_spectrum_real_hamiltonian_single_loop {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Nontrivial G] :
    (1 : ℝ) ∈ spectrum ℝ
      (hamiltonian G (V := Unit) (E := Unit) (F := Unit)
        (fun _ => ()) (fun _ => ()) (fun _ => [((), true)])) := by
  have hclosed : ∀ _ : Unit,
      (SerreGraph.ofEnds (V := Unit) (E := Unit)
        (fun _ => ()) (fun _ => ())).toMultiDigraph.IsClosedWalk [((), true)] :=
    fun _ => MultiDigraph.isClosedWalk_iff.mpr ⟨(), by simp⟩
  rw [spectrum_real_hamiltonian _ _ hclosed]
  refine ⟨∅, {()}, ?_, by simp⟩
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  let z₀ : Unit → G := fun _ => g₀
  let ψ : (Unit → G) → ℂ :=
    vertexProj G (V := Unit) (E := Unit) (fun _ => ()) (fun _ => ()) () *ᵥ Pi.single z₀ 1
  have hfix : sectorProj G (V := Unit) (E := Unit) (F := Unit)
      (fun _ => ()) (fun _ => ()) (fun _ => [((), true)]) ∅ {()} *ᵥ ψ = ψ := by
    rw [sectorProj_mulVec_eq_self_iff]
    refine ⟨fun v => ?_, fun p => ?_⟩
    · cases v
      simp only [Finset.notMem_empty, ↓reduceIte, ψ, mulVec_mulVec,
        (isStarProjection_vertexProj (G := G) (V := Unit) (E := Unit)
          (fun _ => ()) (fun _ => ()) ()).isIdempotentElem.eq]
    · cases p
      simp only [Finset.mem_singleton, ↓reduceIte, ψ, mulVec_mulVec]
      rw [(commute_vertexProj_faceProj (G := G) (V := Unit) (E := Unit)
            (fun _ => ()) (fun _ => ()) () (hclosed ())).symm.eq,
          ← mulVec_mulVec, faceProj_mulVec_single, pathHolonomy_singleton, stepVal_mk_true,
          ite_eq_right (by simp [z₀, hg₀]), mulVec_zero]
  intro hP0
  rw [hP0, zero_mulVec] at hfix
  exact vertexProj_mulVec_single_ne_zero _ _ () z₀ hfix.symm

/-- On any edgeless abstract boundary-word model, every boundary word is empty and the real
spectrum of `hamiltonian` is `{0}`, showing that energy `1` need not be attained on every abstract
boundary-word model. -/
theorem spectrum_real_hamiltonian_empty_eq_singleton_zero
    {V E F G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [IsEmpty E]
    [Fintype F] [Group G] [Fintype G] [DecidableEq G]
    (src tgt : E → V) (bdry : F → List (E × Bool)) :
    spectrum ℝ (hamiltonian G src tgt bdry) = {0} := by
  have hA (v : V) : vertexProj G src tgt v = 1 :=
    vertexProj_eq_one_of_forall src tgt v fun g => by
      ext x y
      have hxy : x = y := funext isEmptyElim
      subst hxy
      have hp : edgePerm (gaugeToEdge src tgt (Pi.mulSingle v g)) x = x := funext isEmptyElim
      rw [vertexOp_def, gaugeOp_apply, edgeOp_apply, hp]
      simp
  have hbdry (p : F) : bdry p = [] := by
    cases h : bdry p with
    | nil => rfl
    | cons d _ => exact isEmptyElim d.1
  have hB (p : F) : faceProj (G := G) (bdry p) = 1 := by
    rw [hbdry p, faceProj_def, faceOp_def]
    simp
  have hH : hamiltonian G src tgt bdry = 0 := by
    rw [hamiltonian_def]
    simp [hA, hB]
  rw [hH]
  exact spectrum.zero_eq

end TauCeti.QuantumDoubleModel
