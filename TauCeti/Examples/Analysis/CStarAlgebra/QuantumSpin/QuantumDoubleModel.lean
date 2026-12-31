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
* `spectrum_real_hamiltonian_empty_eq_singleton_zero`: on any edgeless, faceless model for any
  finite group `G` and finite vertex set `V`, the real spectrum is `{0}`, showing that energy `1`
  need not be attained on every abstract boundary-word model.
-/

public section

open Matrix

namespace TauCeti.QuantumDoubleModel

private theorem vertexProj_mulVec_single_ne_zero {V E G : Type*} [DecidableEq V] [Fintype E]
    [DecidableEq E] [Group G] [Fintype G] [DecidableEq G] (src tgt : E → V) (v : V) (z : E → G) :
    vertexProj G src tgt v *ᵥ Pi.single z 1 ≠ 0 := by
  intro h0
  have hterm (g : G) : 0 ≤ (vertexOp src tgt v g *ᵥ Pi.single z (1 : ℂ) <| z).re := by
    rw [vertexOp_mulVec_single, Pi.single_apply]
    split_ifs <;> simp
  have h1 : (vertexOp src tgt v (1 : G) *ᵥ Pi.single z (1 : ℂ) <| z).re = 1 := by
    rw [vertexOp_one, one_mulVec, Pi.single_eq_same, Complex.one_re]
  have hsum_pos : 0 < ∑ g : G, (vertexOp src tgt v g *ᵥ Pi.single z (1 : ℂ) <| z).re :=
    Finset.sum_pos' (fun g _ => hterm g) ⟨1, Finset.mem_univ 1, by linarith⟩
  have hval : (vertexProj G src tgt v *ᵥ Pi.single z 1 <| z).re =
      (Fintype.card G : ℝ)⁻¹ *
        ∑ g : G, (vertexOp src tgt v g *ᵥ Pi.single z (1 : ℂ) <| z).re := by
    simp only [vertexProj_def, smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul]
  have hre : 0 < (vertexProj G src tgt v *ᵥ Pi.single z 1 <| z).re := by
    rw [hval]
    positivity
  rw [h0] at hre
  simp at hre

/-- On a single-vertex, single-loop, single-plaquette abstract boundary-word model for any
nontrivial finite group `G`, the excited energy `1` lies in the real spectrum of `hamiltonian`. -/
theorem one_mem_spectrum_real_hamiltonian_single_loop {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Nontrivial G] :
    (1 : ℝ) ∈ spectrum ℝ
      (hamiltonian G (V := Unit) (E := Unit) (F := Unit)
        (fun _ => ()) (fun _ => ()) (fun _ => [((), true)])) := by
  have hclosed : ∀ _ : Unit,
      (SerreGraph.ofEnds (V := Unit) (E := Unit) (fun _ => ()) (fun _ => ())).IsClosedWalk
        [((), true)] :=
    fun _ => SerreGraph.IsClosedWalk.of_isWalk _ (SerreGraph.isWalk_iff_cons_map_tgt _ |>.mpr rfl)
  rw [spectrum_real_hamiltonian _ _ hclosed]
  refine ⟨∅, {()}, ?_, by simp⟩
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  let z₀ : Unit → G := fun _ => g₀
  let ψ : (Unit → G) → ℂ :=
    vertexProj G (V := Unit) (E := Unit) (fun _ => ()) (fun _ => ()) () *ᵥ Pi.single z₀ 1
  have hfix : sectorProj G (V := Unit) (E := Unit) (F := Unit)
      (fun _ => ()) (fun _ => ()) (fun _ => [((), true)]) ∅ {()} *ᵥ ψ = ψ := by
    rw [sectorProj_mulVec_eq_self_iff _ _ hclosed]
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

/-- On any edgeless, faceless abstract boundary-word model, the real spectrum of `hamiltonian` is
`{0}`, showing that energy `1` need not be attained on every abstract boundary-word model. -/
theorem spectrum_real_hamiltonian_empty_eq_singleton_zero
    {V E F G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [IsEmpty E]
    [Fintype F] [IsEmpty F] [Group G] [Fintype G] [DecidableEq G]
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
  have hH : hamiltonian G src tgt bdry = 0 := by
    rw [hamiltonian_def]
    simp [hA]
  rw [hH]
  exact spectrum.zero_eq

end TauCeti.QuantumDoubleModel
