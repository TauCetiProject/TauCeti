/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.TruncatedHom
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.AffineTransport
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Completion
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Map
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Truncation
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Refinement
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Uniqueness

/-!
# Classes of outgoing scattering completions

A consistent directed diagram determines a transport class independently of its wall indices.
The order-`k` class remembers just the transports at cutoff `k`. Completing a diagram of full
hyperplanes gives a well-defined class, and coefficient maps and compatible affine coordinate
changes act on these classes.

The quotient uses `DirectedDiagram.TransportEquiv` and the outgoing completion theorems
`DirectedDiagram.exists_outgoingCompletion` and `DirectedDiagram.outgoingCompletion_unique`.
See T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), Theorem 2.6.
-/

public section

namespace TauCeti.DirectedDiagram

noncomputable section

-- The class universe is independent of the ambient lattices and Lie algebra. For `scat` it
-- must contain the initial index type and the correction index supplied by existence.
universe a b c u v

variable {Γ : Type u} {V : Type v} {Λ R L : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

/-- A consistent directed diagram with its wall index type. -/
structure ConsistentPresentation.{w} (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
    (h : Toric.IsIntegralLattice i) (H : DirectedWallSpaces ρ ℒ) where
  /-- Index type of the walls. -/
  Index : Type w
  /-- The indexed family of walls. -/
  diagram : DirectedDiagram (d := d) h H Index
  /-- Endpoint independence at every cutoff. -/
  consistent : diagram.IsConsistent

variable (d h H) in
/-- The order-`k` transport relation on consistent directed presentations. -/
def levelTransportSetoid.{w} (k : ℕ) :
    Setoid (ConsistentPresentation.{_, _, _, _, _, w} d h H) where
  r D E := D.diagram.LevelTransportEquiv E.diagram k
  iseqv := ⟨fun D => (D.diagram.levelTransportEquiv_self_iff k).mpr
    (D.diagram.isConsistent_iff.mp D.consistent k), .symm, .trans⟩

/-- At order `k` the setoid compares order-`k` transport. -/
@[simp]
theorem levelTransportSetoid_apply.{w} (k : ℕ)
    (D E : ConsistentPresentation.{_, _, _, _, _, w} d h H) :
    (levelTransportSetoid d h H k) D E ↔ D.diagram.LevelTransportEquiv E.diagram k := (Iff.rfl)

variable (d h H) in
/-- The all-order transport relation on consistent directed presentations. -/
def transportSetoid.{w} : Setoid (ConsistentPresentation.{_, _, _, _, _, w} d h H) where
  r D E := D.diagram.TransportEquiv E.diagram
  iseqv := ⟨fun D => D.diagram.transportEquiv_self_iff.mpr D.consistent, .symm, .trans⟩

/-- In the all-order setoid the representatives must agree at every cutoff. -/
@[simp]
theorem transportSetoid_apply.{w} (D E : ConsistentPresentation.{_, _, _, _, _, w} d h H) :
    (transportSetoid d h H) D E ↔ D.diagram.TransportEquiv E.diagram := (Iff.rfl)

/-- Order-`k` transport classes of consistent directed diagrams. -/
abbrev LevelTransportClass.{w} (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
    (h : Toric.IsIntegralLattice i) (H : DirectedWallSpaces ρ ℒ) (k : ℕ) :=
  Quotient (levelTransportSetoid.{_, _, _, _, _, w} d h H k)

/-- All-order transport classes of consistent directed diagrams. -/
abbrev TransportClass.{w} (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
    (h : Toric.IsIntegralLattice i) (H : DirectedWallSpaces ρ ℒ) :=
  Quotient (transportSetoid.{_, _, _, _, _, w} d h H)

namespace TransportClass

/-- Restrict a consistent transport class to order `k`. -/
def level.{w} (k : ℕ) :
    TransportClass.{_, _, _, _, _, w} d h H → LevelTransportClass.{_, _, _, _, _, w} d h H k :=
  Quotient.map id fun D E he => (D.diagram.transportEquiv_iff E.diagram).mp he k

/-- On a representative, passage to order `k` keeps the same presentation. -/
@[simp]
theorem level_mk.{w} (k : ℕ) (D : ConsistentPresentation.{_, _, _, _, _, w} d h H) :
    level k (Quotient.mk _ D) =
      (Quotient.mk _ D : LevelTransportClass.{_, _, _, _, _, w} d h H k) := (rfl)

/-- All finite-order classes jointly determine the completed transport class. -/
@[ext]
theorem ext.{w} {D E : TransportClass.{_, _, _, _, _, w} d h H}
    (he : ∀ k, D.level k = E.level k) : D = E := by
  induction D, E using Quotient.inductionOn₂ with
  | _ D E => exact Quotient.sound <| (D.diagram.transportEquiv_iff E.diagram).mpr fun k =>
    Quotient.exact (he k)

end TransportClass

variable {ι : Type a} {κ : Type b}

/-- Reindex a directed diagram along an equivalence of wall indices. -/
def reindex (D : DirectedDiagram (d := d) h H ι) (e : κ ≃ ι) :
    DirectedDiagram (d := d) h H κ where
  wall j := D.wall (e j)
  finite_active k := (D.finite_active k).preimage e.injective.injOn

/-- The new index selects its wall through the index equivalence. -/
@[simp]
theorem reindex_wall (D : DirectedDiagram (d := d) h H ι) (e : κ ≃ ι) (j : κ) :
    (D.reindex e).wall j = D.wall (e j) := (rfl)

/-- Reindexing along the identity preserves the diagram. -/
@[simp]
theorem reindex_refl (D : DirectedDiagram (d := d) h H ι) :
    D.reindex (Equiv.refl ι) = D := by
  apply DirectedDiagram.ext
  funext j
  simp

/-- Two reindexings are the reindexing along the composite equivalence. -/
@[simp]
theorem reindex_reindex {μ : Type*} (D : DirectedDiagram (d := d) h H ι)
    (e : κ ≃ ι) (f : μ ≃ κ) : (D.reindex e).reindex f = D.reindex (f.trans e) := by
  apply DirectedDiagram.ext
  funext j
  simp

/-- Reindexing a consistent directed diagram preserves its transport. -/
theorem IsConsistent.transportEquiv_reindex {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsConsistent) (e : κ ≃ ι) : D.TransportEquiv (D.reindex e) :=
  (Refinement.ofEquiv e (reindex_wall D e)).transportEquiv hD

/-- The transport class of a consistent diagram, with its index type lifted to a larger
universe when needed. -/
def IsConsistent.transportClass.{w} {D : DirectedDiagram (d := d) h H ι} (hD : D.IsConsistent) :
    TransportClass.{_, _, _, _, _, max w a} d h H :=
  Quotient.mk _ ⟨ULift.{max w a} ι, D.reindex Equiv.ulift,
    (transportEquiv_self_iff _).mp
      ((hD.transportEquiv_reindex Equiv.ulift).symm.trans
        (hD.transportEquiv_reindex Equiv.ulift))⟩

/-- Equality of order-`k` classes is precisely equivalence of transport at that order. -/
theorem level_transportClass_eq_iff.{w} {D : DirectedDiagram (d := d) h H ι}
    {E : DirectedDiagram (d := d) h H κ} (hD : D.IsConsistent) (hE : E.IsConsistent) (k : ℕ) :
    (hD.transportClass.{_, _, _, _, _, _, max w b}).level k =
      (hE.transportClass.{_, _, _, _, _, _, max w a}).level k ↔
      D.LevelTransportEquiv E k := by
  have hd := (D.transportEquiv_iff _).mp
    (hD.transportEquiv_reindex (Equiv.ulift : ULift.{max w a b} ι ≃ ι)) k
  have he := (E.transportEquiv_iff _).mp
    (hE.transportEquiv_reindex (Equiv.ulift : ULift.{max w a b} κ ≃ κ)) k
  exact ⟨fun h => hd.trans ((Quotient.exact h).trans he.symm),
    fun h => Quotient.sound (hd.symm.trans (h.trans he))⟩

/-- Equality of the classes represented by two consistent diagrams is transport equivalence. -/
theorem transportClass_eq_iff.{w} {D : DirectedDiagram (d := d) h H ι}
    {E : DirectedDiagram (d := d) h H κ} (hD : D.IsConsistent) (hE : E.IsConsistent) :
    hD.transportClass.{_, _, _, _, _, _, max w b} =
      hE.transportClass.{_, _, _, _, _, _, max w a} ↔ D.TransportEquiv E :=
  (Iff.trans (D.transportEquiv_iff E) <|
    ⟨fun he => TransportClass.ext fun k => (level_transportClass_eq_iff hD hE k).mpr (he k),
      fun he k => (level_transportClass_eq_iff hD hE k).mp
        (congrArg (TransportClass.level k) he)⟩).symm

/-- The transport class of an outgoing completion of a diagram of full affine hyperplanes. -/
def scat.{w} [Module.Free ℤ Γ] (D : DirectedDiagram (d := d) h H ι)
    (hfull : ∀ j, ∃ t, (D.wall j).support = {x | h.realCharacter (D.wall j).normal x = t}) :
    TransportClass.{_, _, _, _, _, max w a u v} d h H :=
  let hex := D.exists_outgoingCompletion hfull
  hex.choose_spec.choose_spec.1.consistent.transportClass.{_, _, _, _, _, _, max w u v}

/-- Any outgoing completion represents the class `scat`. -/
theorem scat_eq_transportClass.{w} [Module.Free ℤ Γ] {D : DirectedDiagram (d := d) h H ι}
    {E : DirectedDiagram (d := d) h H (ι ⊕ κ)}
    (hfull : ∀ j, ∃ t, (D.wall j).support = {x | h.realCharacter (D.wall j).normal x = t})
    (hE : D.IsOutgoingCompletion E) :
    D.scat.{_, _, _, _, _, _, max w b} hfull =
      hE.consistent.transportClass.{_, _, _, _, _, _, max w u v} := by
  let hex := D.exists_outgoingCompletion hfull
  have hF := hex.choose_spec.choose_spec.1
  apply (transportClass_eq_iff.{_, _, _, _, _, _, _, max w u v a b}
    hF.consistent hE.consistent).mpr
  exact hex.choose_spec.choose.outgoingCompletion_unique E
    (fun j => (hF.wall_inl j).trans (hE.wall_inl j).symm)
    hF.consistent hE.consistent (fun _ j _ => hF.outgoing j) (fun _ j _ => hE.outgoing j)

/-- The order-`k` completion classes agree when active initial supports, coorientations and
projected labels match at each index. Indices inactive on both sides impose no condition. -/
theorem level_scat_eq_of_wall_data.{w} [Module.Free ℤ Γ]
    (D E : DirectedDiagram (d := d) h H ι) (k : ℕ)
    (hD : ∀ j, ∃ t, (D.wall j).support = {x | h.realCharacter (D.wall j).normal x = t})
    (hE : ∀ j, ∃ t, (E.wall j).support = {x | h.realCharacter (E.wall j).normal x = t})
    (hdata : ∀ j, j ∈ D.active k ∨ j ∈ E.active k →
      (D.wall j).support = (E.wall j).support ∧
      (∃ r : ℝ, 0 < r ∧ h.realCharacter (E.wall j).normal =
        r • h.realCharacter (D.wall j).normal) ∧
      CompletedGroup.projection k (D.wall j).label = CompletedGroup.projection k (E.wall j).label) :
    (D.scat.{_, _, _, _, _, _, max w u v} hD).level k =
      (E.scat.{_, _, _, _, _, _, max w u v} hE).level k := by
  obtain ⟨κ, C, hC, -⟩ := D.exists_outgoingCompletion hD
  obtain ⟨μ, F, hF, -⟩ := E.exists_outgoingCompletion hE
  rw [scat_eq_transportClass.{_, _, _, _, _, _, _, w} hD hC,
    scat_eq_transportClass.{_, _, _, _, _, _, _, w} hE hF]
  refine (level_transportClass_eq_iff.{_, _, _, _, _, _, _, max w u v a}
    hC.consistent hF.consistent k).mpr
    (C.levelTransportEquiv_of_outgoingCompletion F k ?_ (C.isConsistent_iff.mp hC.consistent k)
      (F.isConsistent_iff.mp hF.consistent k) (fun j _ => hC.outgoing j) (fun j _ => hF.outgoing j))
  intro j hj
  rw [hC.wall_inl, hF.wall_inl]
  apply hdata j
  simpa only [C.mem_active, F.mem_active, D.mem_active, E.mem_active,
    hC.wall_inl, hF.wall_inl] using hj

section Coefficients

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  {ℳ : Γ → Submodule R L'} [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]
  {H' : DirectedWallSpaces ρ ℳ} (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
  (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m)

private def ConsistentPresentation.map.{w} (D : ConsistentPresentation.{_, _, _, _, _, w} d h H) :
    ConsistentPresentation.{_, _, _, _, _, w} d h H' :=
  ⟨D.Index, D.diagram.map f hf, D.consistent.map f hf⟩

/-- A fixed-degree coefficient map acts on all-order transport classes. -/
def TransportClass.map.{w} (D : TransportClass.{_, _, _, _, _, w} d h H) :
    TransportClass.{_, _, _, _, _, w} d h H' :=
  Quotient.map (ConsistentPresentation.map f hf) (fun _ _ he => TransportEquiv.map he f hf) D

/-- A fixed-degree coefficient map acts on transport classes at the same cutoff. -/
def LevelTransportClass.map.{w} {k : ℕ} (D : LevelTransportClass.{_, _, _, _, _, w} d h H k) :
    LevelTransportClass.{_, _, _, _, _, w} d h H' k :=
  Quotient.map (ConsistentPresentation.map f hf) (fun _ _ he => LevelTransportEquiv.map he f hf) D

/-- Taking the order-`k` class commutes with changing coefficients. -/
@[simp]
theorem TransportClass.level_map.{w} (D : TransportClass.{_, _, _, _, _, w} d h H) (k : ℕ) :
    (D.map f hf).level k = (D.level k).map f hf := by
  induction D using Quotient.inductionOn
  rfl

/-- Mapping a class is represented by applying the coefficient map to each wall. -/
@[simp]
theorem IsConsistent.transportClass_map.{w} {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsConsistent) :
    hD.transportClass.{_, _, _, _, _, _, w}.map f hf =
      (hD.map f hf).transportClass.{_, _, _, _, _, _, w} := by
  unfold TransportClass.map IsConsistent.transportClass
  apply Quotient.sound
  exact ((hD.transportEquiv_reindex Equiv.ulift).map f hf).symm.trans
    ((hD.map f hf).transportEquiv_reindex Equiv.ulift)

/-- Completing commutes with fixed-degree coefficient maps, including maps that kill
some wall labels. -/
theorem scat_map.{w} [Module.Free ℤ Γ] (D : DirectedDiagram (d := d) h H ι)
    (hfull : ∀ j, ∃ t, (D.wall j).support = {x | h.realCharacter (D.wall j).normal x = t}) :
    (D.scat.{_, _, _, _, _, _, w} hfull).map f hf = (D.map f hf).scat.{_, _, _, _, _, _, w}
      (fun j => by simpa only [map_wall, DirectedWall.map_support, DirectedWall.map_normal]
        using hfull j) := by
  obtain ⟨κ, E, hE, -⟩ := D.exists_outgoingCompletion hfull
  have hs := scat_eq_transportClass.{_, _, _, _, _, _, _, w} hfull hE
  refine (congrArg (fun q => TransportClass.map f hf q) hs).trans
    ((hE.consistent.transportClass_map f hf).trans ?_)
  symm
  refine scat_eq_transportClass.{_, _, _, _, _, _, _, w} ?_ (hE.map f hf)
  intro j
  simpa only [map_wall, DirectedWall.map_support, DirectedWall.map_normal] using hfull j

end Coefficients

section Truncation

/-- Truncate the coefficients of a directed diagram by the degree ideal at order `k`. -/
def truncate (D : DirectedDiagram (d := d) h H ι) (k : ℕ) :
    DirectedDiagram (d := d) h (H.truncated d k) ι :=
  D.map (d.truncationHom ℒ k) fun _ _ _ hx => by
    simpa only [PositiveDegrees.truncationHom_apply] using H.mkQ_mem_truncated_wall d k hx

/-- The coefficient quotient at order `k` acts on transport classes. -/
def TransportClass.truncate.{w} (D : TransportClass.{_, _, _, _, _, w} d h H) (k : ℕ) :
    TransportClass.{_, _, _, _, _, w} d h (H.truncated d k) :=
  D.map (d.truncationHom ℒ k) fun _ _ _ hx => by
    simpa only [PositiveDegrees.truncationHom_apply] using H.mkQ_mem_truncated_wall d k hx

/-- A completion projected to the quotient by the degree ideal represents the completion of
the truncated input. -/
theorem scat_truncate.{w} [Module.Free ℤ Γ] (D : DirectedDiagram (d := d) h H ι) (k : ℕ)
    (hfull : ∀ j, ∃ t, (D.wall j).support = {x | h.realCharacter (D.wall j).normal x = t}) :
    (D.scat.{_, _, _, _, _, _, w} hfull).truncate k =
      (D.truncate k).scat.{_, _, _, _, _, _, w} (fun j => by
        simpa only [truncate, map_wall, DirectedWall.map_support, DirectedWall.map_normal]
          using hfull j) :=
  scat_map.{_, _, _, _, _, _, _, w} (d.truncationHom ℒ k)
    (fun _ _ _ hx => by simpa only [PositiveDegrees.truncationHom_apply]
      using H.mkQ_mem_truncated_wall d k hx) D hfull

end Truncation

section Affine

variable {Γ' : Type b} {V' : Type c} {Λ' L' : Type*}
  [AddCommGroup Γ'] [DecidableEq Γ'] [AddCommGroup Λ']
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {ρ' : Γ' →+ Λ'} {ℳ : Γ' → Submodule R L'} {d' : PositiveDegrees Γ'}
  [GradedLieAlgebra ℳ] [IsPositiveGrading d' ℳ]
  {i' : Λ' →+ V'} {h' : Toric.IsIntegralLattice i'} {H' : DirectedWallSpaces ρ' ℳ}
  (e : Toric.IntegralAffineEquiv h h') (F : DirectedWallSpaces.CoordinateChange d d' H H')
  (hF : F.tangentEquiv = e.latticeEquiv)

private def ConsistentPresentation.image.{w} (D : ConsistentPresentation.{_, _, _, _, _, w} d h H) :
    ConsistentPresentation.{_, _, _, _, _, w} d' h' H' :=
  ⟨D.Index, D.diagram.image e F hF, D.consistent.image e F hF⟩

/-- A compatible affine coordinate change acts on all-order transport classes. -/
def TransportClass.image.{w} (D : TransportClass.{_, _, _, _, _, w} d h H) :
    TransportClass.{_, _, _, _, _, w} d' h' H' :=
  Quotient.map (ConsistentPresentation.image e F hF)
    (fun _ _ he => TransportEquiv.image e F hF he) D

/-- The order-`k` image class can be computed at any source cutoff covering the modulus. -/
def LevelTransportClass.image.{w} {k l : ℕ} (hkl : F.degreeMap.modulus k ≤ l)
    (D : LevelTransportClass.{_, _, _, _, _, w} d h H l) :
    LevelTransportClass.{_, _, _, _, _, w} d' h' H' k :=
  Quotient.map (ConsistentPresentation.image e F hF)
    (fun _ _ he => LevelTransportEquiv.image e F hF hkl he) D

/-- The finite-order affine map computes the projection of the all-order affine map. -/
theorem TransportClass.level_image.{w} {k l : ℕ} (hkl : F.degreeMap.modulus k ≤ l)
    (D : TransportClass.{_, _, _, _, _, w} d h H) :
    (D.image e F hF).level k = (D.level l).image e F hF hkl := by
  induction D using Quotient.inductionOn
  rfl

/-- The image class is represented by the coordinate change of each wall. -/
@[simp]
theorem IsConsistent.transportClass_image.{w} {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsConsistent) :
    hD.transportClass.{_, _, _, _, _, _, w}.image e F hF =
      (hD.image e F hF).transportClass.{_, _, _, _, _, _, w} := by
  unfold TransportClass.image IsConsistent.transportClass
  apply Quotient.sound
  exact (TransportEquiv.image e F hF (hD.transportEquiv_reindex Equiv.ulift)).symm.trans
    ((hD.image e F hF).transportEquiv_reindex Equiv.ulift)

/-- Completing commutes with affine coordinate changes. The two classes use a common wall-index
universe, and `TransportClass.level_image` computes their finite-order comparison. -/
theorem scat_image.{w} [Module.Free ℤ Γ] [Module.Free ℤ Γ']
    (D : DirectedDiagram (d := d) h H ι)
    (hfull : ∀ j, ∃ t, (D.wall j).support = {x | h.realCharacter (D.wall j).normal x = t}) :
    (D.scat.{_, _, _, _, _, _, max w b c} hfull).image e F hF =
      (D.image e F hF).scat.{_, _, _, _, _, _, max w u v}
      (fun j => by
        obtain ⟨t, ht⟩ := hfull j
        exact ⟨t + h'.realCharacter ((D.image e F hF).wall j).normal (e 0),
          by simpa only [image_wall]
            using (D.wall j).image_support_eq_hyperplane e F hF ht⟩) := by
  obtain ⟨κ, E, hE, -⟩ := D.exists_outgoingCompletion hfull
  have hs := scat_eq_transportClass.{_, _, _, _, _, _, _, max w b c} hfull hE
  refine (congrArg (fun q => TransportClass.image e F hF q) hs).trans
    ((hE.consistent.transportClass_image e F hF).trans ?_)
  symm
  refine scat_eq_transportClass.{_, _, _, _, _, _, _, max w b c} ?_ (hE.image e F hF)
  intro j
  obtain ⟨t, ht⟩ := hfull j
  exact ⟨t + h'.realCharacter ((D.image e F hF).wall j).normal (e 0),
    by simpa only [image_wall] using (D.wall j).image_support_eq_hyperplane e F hF ht⟩

end Affine

end

end TauCeti.DirectedDiagram
