/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Map
public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Equiv

/-!
# Naturality of KS reconstruction under coefficient maps

A degree-preserving graded Lie homomorphism `f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ`
commutes with finite sign factorization (`TauCeti.KSSpace.map_signFactor`), with finite
middle-factor reconstruction (`TauCeti.PositiveDegrees.map_reconstructFinite`), and with
completed reconstruction (`TauCeti.PositiveDegrees.mapDiagram_reconstruct`). Both reconstruction
identities hold as exact equalities of diagrams on the same bounded-degree hyperplane
arrangements, not merely up to equivalence.

On equivalence classes of consistent finite complexes and consistent completed diagrams, the
induced actions `TauCeti.KSComplex.mapClass` and `TauCeti.CompletedDiagram.mapClass` intertwine
the classification bijections `TauCeti.PositiveDegrees.finiteReconstructionEquiv` and
`TauCeti.PositiveDegrees.reconstructionEquiv` with the induced finite and completed BCH group
homomorphisms.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §3.4,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Reconstruction/{Basic,Map,Heisenberg}.lean` and
  `Mei/Algebra/Lie/BCH/Sign/Map.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original authors: Claude, Codex.
-/

public section

noncomputable section

open TauCeti.CompletedGroup (projection)

namespace TauCeti

section Naturality

variable {N V R L L' L'' : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N}
  {ℒ : N → Submodule R L} {ℳ : N → Submodule R L'} {ℋ : N → Submodule R L''}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading d ℳ] [IsPositiveGrading d ℋ]

namespace KSSpace

/-- Applying a degree-preserving graded Lie homomorphism commutes with extracting every finite
sign factor at a point. -/
@[simp]
theorem map_signFactor (s : KSSpace h) (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    {k : ℕ} (g : BCHGroup (d.truncatedLie ℒ k)) (x : V) (t : SignType) :
    BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)
        (s.signFactor d ℒ g x t) =
      s.signFactor d ℳ
        (BCHGroup.map
          ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ) g)
        x t := by
  simp [signFactor_def]

end KSSpace

namespace KSComplex

/-- The action of a degree-preserving coefficient map on equivalence classes of consistent
order-`k` KS complexes. -/
def mapClass {k : ℕ} (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    Quotient (consistentSetoid s d ℒ k) → Quotient (consistentSetoid s d ℳ k) :=
  Quotient.map (fun D => ⟨⟨D.val.fst, D.val.snd.map f⟩, KSComplex.isConsistent_map D.property f⟩)
    fun _ _ he =>
      consistentSetoid_apply.mpr (KSComplex.equivalent_map (consistentSetoid_apply.mp he) f)

/-- On a represented class, `mapClass` maps the representative complex. -/
@[simp]
theorem mapClass_mk {k : ℕ} (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (D : {D : Σ C : FinitePolyhedralComplex h, KSComplex s d ℒ C k //
        D.snd.toFiniteWallDiagram.IsConsistent}) :
    mapClass f (Quotient.mk _ D) =
      Quotient.mk _ ⟨⟨D.val.fst, D.val.snd.map f⟩, KSComplex.isConsistent_map D.property f⟩ := (rfl)

/-- The identity graded Lie homomorphism acts trivially on consistent order-`k` classes. -/
@[simp]
theorem mapClass_id {k : ℕ} (D : Quotient (consistentSetoid s d ℒ k)) :
    mapClass (GradedLieHom.id ℒ) D = D := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [mapClass_mk, map_id]

/-- Successive coefficient changes on consistent order-`k` classes agree with any degree-preserving
graded Lie homomorphism acting as their composite. -/
theorem mapClass_mapClass {k : ℕ}
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
    (fg : GradedLieHom (PositiveDegreeMap.id d) ℒ ℋ) (hfg : ∀ x, fg x = g (f x))
    (D : Quotient (consistentSetoid s d ℒ k)) :
    mapClass g (mapClass f D) = mapClass fg D := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [mapClass_mk, D.val.snd.map_map f g fg hfg]

end KSComplex

namespace CompletedDiagram

/-- The action of a degree-preserving coefficient map on equivalence classes of consistent
completed KS diagrams. -/
def mapClass (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    Quotient (consistentSetoid s d ℒ) → Quotient (consistentSetoid s d ℳ) :=
  Quotient.map (fun D => ⟨D.val.mapDiagram f, D.property.mapDiagram f⟩)
    fun _ _ he => consistentSetoid_apply.mpr ((consistentSetoid_apply.mp he).mapDiagram f)

/-- On a represented class, `mapClass` maps the representative completed diagram. -/
@[simp]
theorem mapClass_mk (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (D : {D : CompletedDiagram s d ℒ // D.IsConsistent}) :
    mapClass f (Quotient.mk _ D) =
      Quotient.mk _ ⟨D.val.mapDiagram f, D.property.mapDiagram f⟩ := (rfl)

/-- The identity graded Lie homomorphism acts trivially on consistent completed classes. -/
@[simp]
theorem mapClass_id (D : Quotient (consistentSetoid s d ℒ)) :
    mapClass (GradedLieHom.id ℒ) D = D := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [mapClass_mk, mapDiagram_id]

/-- Successive coefficient changes on consistent completed classes agree with any degree-preserving
graded Lie homomorphism acting as their composite. -/
theorem mapClass_mapClass
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
    (fg : GradedLieHom (PositiveDegreeMap.id d) ℒ ℋ) (hfg : ∀ x, fg x = g (f x))
    (D : Quotient (consistentSetoid s d ℒ)) :
    mapClass g (mapClass f D) = mapClass fg D := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [mapClass_mk, D.val.mapDiagram_mapDiagram f g fg hfg]

/-- Passing to the order-`k` class commutes with changing coefficients. -/
@[simp]
theorem levelClass_mapClass (k : ℕ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (D : Quotient (consistentSetoid s d ℒ)) :
    levelClass k (mapClass f D) = KSComplex.mapClass f (levelClass k D) := by
  induction D using Quotient.inductionOn with
  | h D =>
    rw [mapClass_mk, levelClass_mk, levelClass_mk, KSComplex.mapClass_mk]
    -- The exposed body of mapDiagram identifies the complex and its dependent level together.
    rfl

end CompletedDiagram

namespace PositiveDegrees

variable (s d)

/-- Finite middle-factor reconstruction commutes with degree-preserving coefficient changes as an
exact equality of KS complexes on the same bounded-degree arrangement. -/
@[simp]
theorem map_reconstructFinite
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) {k : ℕ}
    (g : BCHGroup (d.truncatedLie ℒ k)) :
    (d.reconstructFinite s ℒ g).map f =
      d.reconstructFinite s ℳ
        (BCHGroup.map
          ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ) g) := by
  ext P
  · rw [KSComplex.map_degree, d.reconstructFinite_degree_eq s ℒ ℳ g _]
  · obtain ⟨x, hx⟩ := d.arrangementWall_intrinsicInterior_nonempty P
    rw [KSComplex.map_label, d.reconstructFinite_label s ℒ g P hx,
      d.reconstructFinite_label s ℳ _ P hx, s.map_signFactor]

/-- Completed middle-factor reconstruction commutes with degree-preserving coefficient changes as
an exact equality of completed diagrams on the same arrangements. -/
@[simp]
theorem mapDiagram_reconstruct
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (g : d.completedBCHGroup ℒ) :
    (d.reconstruct s ℒ g).mapDiagram f = d.reconstruct s ℳ (f.completedMap g) := by
  have hcomp : ((d.reconstruct s ℒ g).mapDiagram f).complex =
      (d.reconstruct s ℳ (f.completedMap g)).complex :=
    funext fun k => (d.reconstruct_complex s ℒ g k).trans
      (d.reconstruct_complex s ℳ (f.completedMap g) k).symm
  apply CompletedDiagram.ext hcomp
  refine Function.hfunext rfl fun k₁ k₂ hk => ?_
  subst hk
  have hL := d.reconstruct_level_heq s ℒ g k₁
  have hR := d.reconstruct_level_heq s ℳ (f.completedMap g) k₁
  refine (KSComplex.map_heq_of_heq f (d.reconstruct_complex s ℒ g k₁) hL).trans ?_
  rw [d.map_reconstructFinite s f (projection k₁ g),
    ← f.projection_completedMap_of_le (PositiveDegreeMap.id_modulus k₁).le g]
  exact hR.symm

/-- The finite reconstruction equivalence is natural with respect to coefficient maps. -/
@[simp]
theorem finiteReconstructionEquiv_mapClass (k : ℕ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (D : Quotient (KSComplex.consistentSetoid s d ℒ k)) :
    d.finiteReconstructionEquiv s ℳ k (KSComplex.mapClass f D) =
      BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)
        (d.finiteReconstructionEquiv s ℒ k D) := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [KSComplex.mapClass_mk, finiteReconstructionEquiv_mk, KSComplex.map_degreePoint,
      KSComplex.map_negDegreePoint]
    exact KSComplex.transport_map_of_isConsistent D.property f
      D.val.snd.degreePoint D.val.snd.negDegreePoint

/-- The inverse of the finite reconstruction equivalence is natural with respect to coefficient
maps. -/
theorem mapClass_finiteReconstructionEquiv_symm (k : ℕ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (g : BCHGroup (d.truncatedLie ℒ k)) :
    KSComplex.mapClass f ((d.finiteReconstructionEquiv s ℒ k).symm g) =
      (d.finiteReconstructionEquiv s ℳ k).symm
        (BCHGroup.map
          ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ) g) := by
  simp only [finiteReconstructionEquiv_symm_apply, KSComplex.mapClass_mk,
    d.map_reconstructFinite s f g]

/-- The completed reconstruction equivalence is natural with respect to coefficient maps. -/
@[simp]
theorem reconstructionEquiv_mapClass
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (D : Quotient (CompletedDiagram.consistentSetoid s d ℒ)) :
    d.reconstructionEquiv s ℳ (CompletedDiagram.mapClass f D) =
      f.completedMap (d.reconstructionEquiv s ℒ D) := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [CompletedDiagram.mapClass_mk, reconstructionEquiv_mk,
      CompletedDiagram.mapDiagram_degreePoint, CompletedDiagram.mapDiagram_negDegreePoint]
    exact D.property.transport_mapDiagram f D.val.degreePoint D.val.negDegreePoint

/-- The inverse of the completed reconstruction equivalence is natural with respect to coefficient
maps. -/
theorem mapClass_reconstructionEquiv_symm
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (g : d.completedBCHGroup ℒ) :
    CompletedDiagram.mapClass f ((d.reconstructionEquiv s ℒ).symm g) =
      (d.reconstructionEquiv s ℳ).symm (f.completedMap g) := by
  simp only [reconstructionEquiv_symm_apply, CompletedDiagram.mapClass_mk,
    d.mapDiagram_reconstruct s f g]

end PositiveDegrees

end Naturality

end TauCeti
