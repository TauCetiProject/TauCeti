/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction.Cancellation
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.Geometry.Convex.PolyhedralCochain.Complex
import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Homotopy
import TauCeti.Geometry.ScatteringDiagram.Path.PolyhedralComplex
import TauCeti.Geometry.ScatteringDiagram.Path.Stokes

/-!
# The central step of directed scattering completion

Let `D` be a directed diagram consistent through order `k`, `C` a complex adapted to `D` at
order `k + 1`, and `T` a chamber trivialization. A family `E` of swept correction walls whose
cochain has the same coboundary as the chamber-defect cochain `A_k` makes `D.sum E.diagram`
consistent at order `k + 1`. Indeed `E.cochain - A_k` is then closed, hence the coboundary of a
`0`-cochain. By endpoint Stokes, its pairing around every loop vanishes, and that pairing computes
the loop obstruction of the corrected diagram. Consistency may be tested on loops avoiding the walls
of `C` and the cells of both presentations
(`DirectedDiagram.isLevelConsistent_iff_levelPathProduct_restrictPrefunctor_eq_one`), so these
loops are admissible for every family involved.

Combined with `ζ_k = d E.cochain = d A_k`, this is the central step of the order-by-order
construction of outgoing completions: if the linear terms of degree `k + 1` come from full
hyperplanes, adjoining finitely many outgoing walls with pure birth logarithms of order `k + 1`
makes the diagram consistent at order `k + 1`.

The consistency argument for a closed corrected cochain follows
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Correction/Consistency.lean`, and the central
step follows `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Correction/Step.lean`, building on
the pairing and exactness arguments of
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Correction/Pairing.lean` and
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Correction/Potential.lean`, in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors.

## Main results

* `DirectedDiagram.JointSweepCorrection.isLevelConsistent_succ_sum`: a swept correction whose
  coboundary matches that of the chamber-defect cochain gives a corrected diagram consistent at
  the next order.
* `DirectedDiagram.IsAdapted.exists_jointSweepCorrection_isLevelConsistent_succ_sum`: on any
  adapted complex, loops at joints and a swept correction family along them whose adjunction is
  consistent at the next order exist.
* `DirectedDiagram.exists_isLevelConsistent_succ_sum`: the central step, stated as the existence
  of a finite family of outgoing walls with pure birth logarithms of order `k + 1` whose
  adjunction is consistent at order `k + 1`.
* `DirectedDiagram.exists_isLevelConsistent_succ_sum_of_hasPureBirthLog`: the same step at a
  correction stage, whose initial walls are full hyperplanes and whose other walls have pure birth
  logarithms of order at most `k`.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), proof of Theorem 2.6.
* M. Gross, P. Hacking, S. Keel, M. Kontsevich, *Canonical bases for cluster algebras*,
  [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2), Appendix C.1.
-/

public section

open Set TauCeti.BCHGroup TauCeti.CompletedGroup

namespace TauCeti

namespace DirectedDiagram

noncomputable section

universe u v

variable {Γ : Type u} {V : Type v} {Λ R ι L : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  {D : DirectedDiagram (d := d) h H ι} {k : ℕ}

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "K" => LieHom.ker (PositiveDegrees.truncationMap d ℒℚ (Nat.le_succ k))

namespace JointSweepCorrection

variable {C : FinitePolyhedralComplex h} {A : D.IsAdapted (k + 1) C}
  {x : C.joints → WallComplement (fun Q : C.walls => (Q : Set V))}
  {p : ∀ j : C.joints, AdmissiblePLPath (x j) (x j)}
  {σ : C.joints → OrientedCell h 2}
  (E : D.JointSweepCorrection (fun j => A.pathPrefunctor.mapPath (p j)) σ)

open PolyhedralCochain in
/-- **Consistency after a swept correction.** For `D` consistent at order `k`, if the swept
correction cochain has the same coboundary as the chamber-defect cochain `A_k`, then adjoining the
swept walls makes the diagram consistent at order `k + 1`. -/
theorem isLevelConsistent_succ_sum (T : ChamberTrivialization A) (hk : D.IsLevelConsistent k)
    (hE : coboundary E.cochain = coboundary (map (K).toSubmodule.subtype T.defectCochain)) :
    (D.sum E.diagram).IsLevelConsistent (k + 1) := by
  classical
  let := h.finiteDimensional
  choose σw hσw using fun Q : C.walls =>
    C.exists_orientedCell_of_mem_cellsOfCodimension Q.property
  -- The corrected cochain `E.cochain - A_k` is closed, hence exact.
  obtain ⟨c₀, hc₀⟩ := (coboundary_eq_zero_iff_exists_coboundary
    (E.cochain - map (K).toSubmodule.subtype T.defectCochain)).mp (by rw [map_sub, hE, sub_self])
  obtain ⟨f, rfl⟩ := ofFinsupp_surjective (R := ℚ) c₀
  let g := E.presentation -
    Finsupp.mapRange.linearMap (K).toSubmodule.subtype (T.defectPresentation σw hσw)
  have heq : ofFinsupp (R := ℚ) g = ofFinsupp (coboundaryPresentation (R := ℚ) f) := by
    rw [← coboundary_ofFinsupp, hc₀, map_sub, ← E.ofFinsupp_presentation,
      T.defectCochain_eq_ofFinsupp σw hσw, map_ofFinsupp]
  -- Test consistency on loops which also avoid the walls of `C` and the cells of both
  -- presentations.
  let S : Finset (OrientedCell h 1) := g.support ∪ f.support.biUnion OrientedCell.boundaryFacets
  let X : C.walls ⊕ S → Set V := Sum.elim (fun Q => (Q : Set V)) fun τ => τ.val.carrier
  have hpoly : ∀ a, IsConvexPolyhedron (X a) := by
    rintro (Q | τ)
    · exact C.isConvexPolyhedron (FinitePolyhedralComplex.mem_cellsOfCodimension.mp Q.property).1
    · exact τ.val.rational.isConvexPolyhedron
  have hdim : ∀ a, Module.finrank ℝ (affineSpan ℝ (X a)).direction + 1 = Module.finrank ℝ V := by
    rintro (Q | τ)
    · exact (FinitePolyhedralComplex.mem_cellsOfCodimension.mp Q.property).2
    · exact τ.val.finrank_direction_add
  refine ((D.sum E.diagram).isLevelConsistent_iff_levelPathProduct_restrictPrefunctor_eq_one X
    hpoly hdim (k + 1)).mpr fun y P => ?_
  let W := Sum.elim ((D.sum E.diagram).levelSupport (k + 1)) X
  -- The loop read in the corrected diagram and in the adapted complex. Restricting `W` along
  -- `Sum.inl` and `Sum.inr ∘ Sum.inl` gives these wall families once `Sum.elim` is reduced.
  let Q : AdmissiblePLPath (W := (D.sum E.diagram).levelSupport (k + 1)) _ _ :=
    (WallComplement.restrictPrefunctor W Sum.inl).mapPath P
  let r : AdmissiblePLPath (W := fun Q : C.walls => (Q : Set V)) _ _ :=
    (WallComplement.restrictPrefunctor W (Sum.inr ∘ Sum.inl)).mapPath P
  have hQ : Q.vertices.map WallComplement.val = P.vertices.map WallComplement.val :=
    WallComplement.vertices_restrictPrefunctor W Sum.inl P
  have hr : r.vertices.map WallComplement.val = P.vertices.map WallComplement.val :=
    WallComplement.vertices_restrictPrefunctor W (Sum.inr ∘ Sum.inl) P
  -- The loop obstruction is the pairing with an exact cochain, which vanishes by Stokes.
  refine ((D.sum E.diagram).loopObstruction_eq_zero_iff (E.isLevelConsistent_sum hk) Q).mp ?_
  apply Subtype.ext
  rw [E.coe_loopObstruction_sum_eq_neg_addWeightOfEPs_sub T hk σw hσw Q r (hQ.trans hr.symm),
    Quiver.Path.addWeightOfEPs_eq_of_map_vertices_eq
      (fun a b => OrientedCell.intersectionPairing (R := ℚ) ![a, b] g) Q P hQ,
    Quiver.Path.addWeightOfEPs_intersectionPairing_eq_sub_of_coboundaryPresentation P heq
      (fun τ hτ => ⟨.inr (.inr ⟨τ, Finset.mem_union_left _ hτ⟩), rfl⟩)
      (fun τ hτ τ' hτ' => ⟨.inr (.inr ⟨τ', Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨τ, hτ, hτ'⟩)⟩), rfl⟩),
    sub_self, neg_zero, ZeroMemClass.coe_zero]

end JointSweepCorrection

namespace IsAdapted

variable {C : FinitePolyhedralComplex h}

/-- **The central step on an adapted complex.** For a diagram consistent through order `k`
whose degree-`k + 1` linear terms come from full hyperplanes, an adapted complex at order `k + 1`
carries base points `x j` off its walls, loops `p j` at them and a swept correction family along
these loops whose adjunction is consistent at order `k + 1`. -/
theorem exists_jointSweepCorrection_isLevelConsistent_succ_sum [Module.Free ℤ Γ]
    (A : D.IsAdapted (k + 1) C) (hk : D.IsLevelConsistent k)
    (σ : C.joints → OrientedCell h 2) (hσ : ∀ j : C.joints, (σ j).carrier = (j : Set V))
    (hfull : ∀ n : Γ, d.degree n = (k + 1 : ℕ) → ∀ j : D.active (k + 1),
      homogeneousComponent (d.truncatedGrading ℒℚ (k + 1)) n
          (BCHGroup.log (CompletedGroup.projection (k + 1) (D.wall j).label)) ≠ 0 →
        ∃ b, D.levelSupport (k + 1) j = {v | D.levelNormal (k + 1) j v = b}) :
    ∃ (x : C.joints → WallComplement (fun Q : C.walls => (Q : Set V)))
      (p : ∀ j : C.joints, AdmissiblePLPath (x j) (x j))
      (E : D.JointSweepCorrection (fun j => A.pathPrefunctor.mapPath (p j)) σ),
      (D.sum E.diagram).IsLevelConsistent (k + 1) := by
  obtain ⟨b⟩ := C.nonempty_wallComplement
  obtain ⟨T, -⟩ := A.exists_chamberTrivialization hk b
  choose q hq using fun j : C.joints =>
    C.intrinsicInterior_nonempty (FinitePolyhedralComplex.mem_cellsOfCodimension.mp j.property).1
  choose U hU using fun j : C.joints =>
    Submodule.exists_isCompl (affineSpan ℝ (j : Set V)).direction
  obtain ⟨-, x, p, E, -, hE, hzeta, -⟩ :=
    T.exists_jointSweepCorrection_coboundary_eq hk σ hσ q hq U hU hfull
  exact ⟨x, p, E, E.isLevelConsistent_succ_sum T hk (hE.trans hzeta)⟩

end IsAdapted

/-- **The central step of scattering completion.** If `D` is consistent through order `k` and
its linear terms of degree `k + 1` come from full hyperplanes, then finitely many outgoing walls
with pure birth logarithms of order `k + 1` can be adjoined to `D` so that the result is
consistent at order `k + 1`. -/
theorem exists_isLevelConsistent_succ_sum [Module.Free ℤ Γ]
    (D : DirectedDiagram (d := d) h H ι) (hk : D.IsLevelConsistent k)
    (hfull : ∀ n : Γ, d.degree n = (k + 1 : ℕ) → ∀ j : D.active (k + 1),
      homogeneousComponent (d.truncatedGrading ℒℚ (k + 1)) n
          (BCHGroup.log (CompletedGroup.projection (k + 1) (D.wall j).label)) ≠ 0 →
        ∃ b, D.levelSupport (k + 1) j = {v | D.levelNormal (k + 1) j v = b}) :
    ∃ (κ : Type (max u v)) (_ : Finite κ) (F : DirectedDiagram (d := d) h H κ),
      (∀ j, (F.wall j).Outgoing) ∧ (∀ j, (F.wall j).HasPureBirthLog (k + 1)) ∧
      (D.sum F).IsLevelConsistent (k + 1) := by
  let C := D.adaptedComplex (k + 1)
  choose σ hσ using fun j : C.joints =>
    C.exists_orientedCell_of_mem_cellsOfCodimension j.property
  obtain ⟨x, p, E, hE⟩ :=
    (D.isAdapted_adaptedComplex (k + 1)).exists_jointSweepCorrection_isLevelConsistent_succ_sum
      hk σ hσ hfull
  exact ⟨_, inferInstance, E.diagram, E.outgoing, E.hasPureBirthLog, hE⟩

/-- **The central step at a correction stage.** Let `D` be consistent through order `k`, with a
set of initial walls supported on full affine hyperplanes, every other wall having a pure birth
logarithm of order at most `k`. Then finitely many outgoing walls with pure birth logarithms of
order `k + 1` can be adjoined to `D` so that the result is consistent at order `k + 1`. -/
theorem exists_isLevelConsistent_succ_sum_of_hasPureBirthLog [Module.Free ℤ Γ]
    (D : DirectedDiagram (d := d) h H ι) (hk : D.IsLevelConsistent k) (initial : Set ι)
    (hfull : ∀ j ∈ initial,
      ∃ b, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (hpure : ∀ j ∉ initial, ∃ b ≤ k, (D.wall j).HasPureBirthLog b) :
    ∃ (κ : Type (max u v)) (_ : Finite κ) (F : DirectedDiagram (d := d) h H κ),
      (∀ j, (F.wall j).Outgoing) ∧ (∀ j, (F.wall j).HasPureBirthLog (k + 1)) ∧
      (D.sum F).IsLevelConsistent (k + 1) :=
  D.exists_isLevelConsistent_succ_sum hk fun n hn _ hj =>
    D.exists_levelSupport_eq_levelSet_of_homogeneousComponent_ne_zero initial hfull
      (fun j hj => by
        obtain ⟨b, hb, hj⟩ := hpure j hj
        obtain ⟨m, -, hm, a, ha, -, he⟩ := (DirectedWall.hasPureBirthLog_iff _ b).mp hj
        exact ⟨m, by omega, a, ha, he⟩) hn hj

end

end DirectedDiagram

end TauCeti
