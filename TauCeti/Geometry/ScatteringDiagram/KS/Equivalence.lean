/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Path
import TauCeti.Geometry.ScatteringDiagram.Path.Perturbation
import TauCeti.Geometry.ScatteringDiagram.Path.PolyhedralComplex

/-!
# Equivalence of finite Kontsevich–Soibelman complexes

Equivalence compares products on the same vertex list, admissible separately for each
complex. At a common cutoff the relation is transitive even when the wall families
differ: perturb the vertices to be admissible for all three complexes while preserving
the original two crossing words. Single admissible segments suffice to test equivalence.
Equivalent complexes remain equivalent after projecting their labels to a common lower
cutoff. Two consistent complexes are equivalent exactly when their transports agree between
points allowed in both.

Adapted from `Mei/Geometry/ScatteringDiagram/Equivalence.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

namespace TauCeti.KSComplex

open WallComplement

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C E F : FinitePolyhedralComplex h} {k l : ℕ}
  {D : KSComplex s d ℒ C k} {D' : KSComplex s d ℒ E k} {D'' : KSComplex s d ℒ F k}

/-- Two complexes are equivalent if their products agree on all common admissible
vertex lists. Each complex tests admissibility in its own wall family. -/
def Equivalent (D : KSComplex s d ℒ C k) (D' : KSComplex s d ℒ E k) : Prop :=
  ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄
    ⦃x' y' : WallComplement (fun P : E.walls => (P : Set V))⦄
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
    p.vertices.map WallComplement.val = q.vertices.map WallComplement.val →
      D.pathProduct p = D'.pathProduct q

/-- Agreement of path products on all common admissible vertex lists gives equivalence. -/
theorem Equivalent.of_pathProduct_eq
    (he : ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄
      ⦃x' y' : WallComplement (fun P : E.walls => (P : Set V))⦄
      (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
      p.vertices.map WallComplement.val = q.vertices.map WallComplement.val →
        D.pathProduct p = D'.pathProduct q) :
    D.Equivalent D' :=
  he

/-- Equivalent complexes give the same product on paths with matching vertices. -/
theorem Equivalent.pathProduct_eq (he : D.Equivalent D')
    {x y : WallComplement (fun P : C.walls => (P : Set V))}
    {x' y' : WallComplement (fun P : E.walls => (P : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    D.pathProduct p = D'.pathProduct q :=
  he p q hpq

/-- A diagram is equivalent to itself. -/
@[refl]
theorem Equivalent.refl (D : KSComplex s d ℒ C k) : D.Equivalent D := by
  intro x y x' y' p q hpq
  obtain ⟨ε, hε, hclose⟩ := D.exists_pos_pathProduct_eq_of_forall₂_dist_lt p
  refine (hclose q ?_).symm
  rw [← hpq]
  exact List.forall₂_same.mpr fun _ _ => by simpa using hε

/-- Equivalence of diagrams is symmetric. -/
@[symm]
theorem Equivalent.symm (he : D.Equivalent D') : D'.Equivalent D :=
  fun {_ _ _ _} p q hpq => (he.pathProduct_eq q p hpq.symm).symm

/-- Equivalence of diagrams is transitive. -/
@[trans]
theorem Equivalent.trans (h₁ : D.Equivalent D') (h₂ : D'.Equivalent D'') :
    D.Equivalent D'' := by
  intro x y x' y' p q hpq
  let := h.finiteDimensional
  let A : Fin 3 → FinitePolyhedralComplex h := ![C, E, F]
  obtain ⟨ε, hε, hp⟩ := D.exists_pos_pathProduct_eq_of_forall₂_dist_lt p
  obtain ⟨η, hη, hq⟩ := D''.exists_pos_pathProduct_eq_of_forall₂_dist_lt q
  obtain ⟨n, v, hv, hr⟩ := WallComplement.exists_admissibleChains_forall₂_dist_lt
    (fun j (P : (A j).walls) => (P : Set V))
    (fun j P => (A j).isConvexPolyhedron
      (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1)
    (fun _ P => (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2)
    (l := p.vertices.map WallComplement.val) (by simpa using p.vertices_ne_nil)
    (lt_min hε hη)
  have hvC : v ∈ admissibleChains (fun P : C.walls => (P : Set V)) n := by
    simpa [A] using hv 0
  have hvE : v ∈ admissibleChains (fun P : E.walls => (P : Set V)) n := by
    simpa [A] using hv 1
  have hvF : v ∈ admissibleChains (fun P : F.walls => (P : Set V)) n := by
    simpa [A] using hv 2
  obtain ⟨_, _, r₀, hv₀⟩ := WallComplement.exists_path_of_mem_admissibleChains hvC
  obtain ⟨_, _, r₁, hv₁⟩ := WallComplement.exists_path_of_mem_admissibleChains hvE
  obtain ⟨_, _, r₂, hv₂⟩ := WallComplement.exists_path_of_mem_admissibleChains hvF
  have hp₀ := hr.imp fun _ _ ht => ht.trans_le (min_le_left ε η)
  have hq₂ := hr.imp fun _ _ ht => ht.trans_le (min_le_right ε η)
  rw [← hv₀] at hp₀
  rw [hpq, ← hv₂] at hq₂
  exact (hp r₀ hp₀).symm.trans <| (h₁.pathProduct_eq r₀ r₁ (hv₀.trans hv₁.symm)).trans <|
    (h₂.pathProduct_eq r₁ r₂ (hv₁.trans hv₂.symm)).trans (hq r₂ hq₂)

/-- Equivalence can be tested on single affine segments admissible for both complexes. -/
theorem equivalent_iff_pathProduct_toPath_eq :
    D.Equivalent D' ↔
      ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄
        ⦃x' y' : WallComplement (fun P : E.walls => (P : Set V))⦄
        (e : x ⟶ y) (f : x' ⟶ y'), x.val = x'.val → y.val = y'.val →
          D.pathProduct e.toPath = D'.pathProduct f.toPath := by
  constructor
  · intro he x y x' y' e f hx hy
    exact he.pathProduct_eq e.toPath f.toPath (by simp [hx, hy])
  · intro hseg x y x' y' p
    induction p generalizing y' with
    | nil =>
      intro q hpq
      cases q with
      | nil => simp
      | cons q f =>
        have hl := congrArg List.length hpq
        simp at hl
    | @cons u v p e ih =>
      intro q hpq
      cases q with
      | nil =>
        have hl := congrArg List.length hpq
        simp at hl
      | @cons u' v' q f =>
        simp only [Quiver.Path.vertices_cons, List.map_concat, List.concat_inj] at hpq
        have hu : u.val = u'.val := by
          have hlast := congrArg List.getLast? hpq.1
          simpa [List.getLast?_eq_some_getLast p.vertices_ne_nil,
            List.getLast?_eq_some_getLast q.vertices_ne_nil] using hlast
        rw [← Quiver.Path.comp_toPath_eq_cons, ← Quiver.Path.comp_toPath_eq_cons,
          pathProduct_comp, pathProduct_comp, hseg e f hu hpq.2, ih q hpq.1]

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  {ℳ : N → Submodule R L'} [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]

/-- Applying the same homomorphism to both label families preserves equivalence. -/
theorem Equivalent.mapLabels {D : KSComplex s d ℒ C l} {D' : KSComplex s d ℒ E l}
    (he : D.Equivalent D')
    (φ : BCHGroup (d.truncatedLie ℒ l) →* BCHGroup (d.truncatedLie ℳ k))
    (hφ : ∀ S, (s.labelSubgroup d ℒ S l).map φ ≤ s.labelSubgroup d ℳ S k) :
    (D.mapLabels φ hφ).Equivalent (D'.mapLabels φ hφ) := by
  intro x y x' y' p q hpq
  rw [pathProduct_mapLabels, pathProduct_mapLabels, he.pathProduct_eq p q hpq]

/-- Projecting labels preserves equivalence of finite complexes. -/
theorem Equivalent.truncate {D : KSComplex s d ℒ C l} {D' : KSComplex s d ℒ E l}
    (he : D.Equivalent D') (hkl : k ≤ l) : (D.truncate hkl).Equivalent (D'.truncate hkl) := by
  rw [truncate_eq_mapLabels, truncate_eq_mapLabels]
  exact he.mapLabels _ _

/-- Two consistent complexes are equivalent exactly when their transports agree between
any two ambient points allowed in both complexes. -/
theorem IsConsistent.equivalent_iff_transport_eq (hD : D.IsConsistent) (hD' : D'.IsConsistent) :
    D.Equivalent D' ↔
      ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄
        ⦃x' y' : WallComplement (fun P : E.walls => (P : Set V))⦄,
        x.val = x'.val → y.val = y'.val → hD.transport x y = hD'.transport x' y' := by
  constructor
  · intro he x y x' y' hx hy
    obtain ⟨p, q, hpq⟩ := C.exists_admissiblePLPath_vertices_map_val_eq E hx hy
    rw [← hD.pathProduct_eq_transport p, ← hD'.pathProduct_eq_transport q,
      he.pathProduct_eq p q hpq]
  · intro he
    rw [equivalent_iff_pathProduct_toPath_eq]
    intro x y x' y' e f hx hy
    rw [hD.pathProduct_eq_transport, hD'.pathProduct_eq_transport, he hx hy]

end TauCeti.KSComplex
