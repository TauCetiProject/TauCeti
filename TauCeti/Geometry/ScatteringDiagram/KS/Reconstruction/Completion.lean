/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Completion
public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.PathProduct

/-!
# Completed middle-factor reconstruction

Reconstructing the finite-order projections of a completed BCH element gives a consistent
Kontsevich–Soibelman diagram. At each cutoff the middle factor determines the wall label.
Transport from the positive chamber to the negative chamber recovers the element being
reconstructed.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §3.4,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Reconstruction/Completion.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

open TauCeti.CompletedGroup (projection)

namespace TauCeti.PositiveDegrees

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- The completed diagram obtained by labelling each bounded-degree arrangement by the middle
factors of the corresponding projection of the completed BCH element. -/
def reconstruct (g : d.completedBCHGroup ℒ) : CompletedDiagram s d ℒ where
  complex k := d.arrangementComplex h k
  level k := d.reconstructFinite s ℒ (projection k g)
  compatible k x y x' y' p q hpq := by
    have hx : x.val = x'.val := by
      simpa using congrArg List.head? hpq
    have hy : y.val = y'.val := by
      simpa [List.getLast?_eq_some_getLast p.vertices_ne_nil,
        List.getLast?_eq_some_getLast q.vertices_ne_nil] using congrArg List.getLast? hpq
    rw [KSComplex.pathProduct_truncate,
      d.truncationMap_pathProduct_reconstructFinite s ℒ (Nat.le_succ k)
        (projection (k + 1) g) hx hy q p,
      BCHGroup.truncationMap_projection]

/-- At each cutoff, reconstruction uses the arrangement of the retained degrees. -/
@[simp]
theorem reconstruct_complex (g : d.completedBCHGroup ℒ) (k : ℕ) :
    (d.reconstruct s ℒ g).complex k = d.arrangementComplex h k := (rfl)

/-- At each cutoff, the reconstructed level is the finite reconstruction of the projected
group element. -/
@[simp]
theorem reconstruct_level (g : d.completedBCHGroup ℒ) (k : ℕ) :
    cast (congrArg (fun C => KSComplex s d ℒ C k) (d.reconstruct_complex s ℒ g k))
      ((d.reconstruct s ℒ g).level k) = d.reconstructFinite s ℒ (projection k g) := (rfl)

/-- Level identification without a cast on the reconstructed diagram. -/
theorem reconstruct_level_heq (g : d.completedBCHGroup ℒ) (k : ℕ) :
    HEq ((d.reconstruct s ℒ g).level k) (d.reconstructFinite s ℒ (projection k g)) :=
  (cast_heq _ _).symm.trans (heq_of_eq (d.reconstruct_level s ℒ g k))

/-- The reconstructed diagram is consistent at every order. -/
theorem isConsistent_reconstruct (g : d.completedBCHGroup ℒ) :
    (d.reconstruct s ℒ g).IsConsistent := by
  refine (CompletedDiagram.isConsistent_iff _).mpr fun k => ?_
  exact d.isConsistent_reconstructFinite s ℒ (projection k g)

/-- Transport from an allowed positive chamber point to an allowed negative chamber point
recovers the original element. -/
theorem transport_reconstruct_of_pos_of_neg (g : d.completedBCHGroup ℒ)
    {x y : (d.reconstruct s ℒ g).Point}
    (hx : ∀ n ∈ d.monoid, n ≠ 0 → 0 < s.evaluation x.val n)
    (hy : ∀ n ∈ d.monoid, n ≠ 0 → s.evaluation y.val n < 0) :
    (d.isConsistent_reconstruct s ℒ g).transport x y = g := by
  obtain ⟨p, _⟩ := (d.reconstruct s ℒ g).exists_path_length_eq_two x y
  apply CompletedGroup.ext
  intro k
  rw [(d.isConsistent_reconstruct s ℒ g).projection_transport k
    ((CommonWallComplement.projectPrefunctor k).mapPath p)]
  exact d.pathProduct_reconstructFinite_of_pos_of_neg s ℒ (projection k g) _
    (fun n hn => hx n (d.mem_cutoff.mp hn.1).1 hn.2)
    (fun n hn => hy n (d.mem_cutoff.mp hn.1).1 hn.2)

/-- The two distinguished degree points recover the reconstructed element by transport. -/
@[simp]
theorem transport_reconstruct (g : d.completedBCHGroup ℒ) :
    (d.isConsistent_reconstruct s ℒ g).transport
      (d.reconstruct s ℒ g).degreePoint (d.reconstruct s ℒ g).negDegreePoint = g := by
  apply d.transport_reconstruct_of_pos_of_neg s ℒ g
  · intro n hn hne
    simpa only [CompletedDiagram.degreePoint_val, KSSpace.normal_apply] using
      s.normal_degreePoint_pos d hn hne
  · intro n hn hne
    simpa only [CompletedDiagram.negDegreePoint_val, map_neg, AddMonoidHom.neg_apply, neg_lt_zero,
      KSSpace.normal_apply] using s.normal_degreePoint_pos d hn hne

private theorem label_eq_of_cast_eq {k : ℕ} {C₁ C₂ : FinitePolyhedralComplex h} (hC : C₁ = C₂)
    {D₁ : KSComplex s d ℒ C₁ k} {D₂ : KSComplex s d ℒ C₂ k}
    (hD : cast (congrArg (fun C => KSComplex s d ℒ C k) hC) D₁ = D₂)
    (P : C₁.walls) : D₁.label P = D₂.label ⟨P.val, hC ▸ P.property⟩ := by
  subst hC; cases hD; rfl

/-- The label of a reconstructed level is its finite label after identifying the complexes. -/
@[simp]
theorem reconstruct_level_label (g : d.completedBCHGroup ℒ) (k : ℕ)
    (P : ((d.reconstruct s ℒ g).complex k).walls) :
    ((d.reconstruct s ℒ g).level k).label P =
      (d.reconstructFinite s ℒ (projection k g)).label
        ⟨P.val, d.reconstruct_complex s ℒ g k ▸ P.property⟩ :=
  label_eq_of_cast_eq s d ℒ (d.reconstruct_complex s ℒ g k) (d.reconstruct_level s ℒ g k) P

end TauCeti.PositiveDegrees
