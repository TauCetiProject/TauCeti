/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.AffineTransport
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Completion
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Map
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Refinement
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

/-- The transport class of a consistent diagram, with its index type lifted to a larger
universe when needed. -/
def IsConsistent.transportClass.{w} {D : DirectedDiagram (d := d) h H ι} (hD : D.IsConsistent) :
    TransportClass.{_, _, _, _, _, max w a} d h H :=
  Quotient.mk _ ⟨ULift.{max w a} ι, D.reindex Equiv.ulift,
    (D.isConsistent_reindex_iff Equiv.ulift).mpr hD⟩

/-- The quotient of a presentation equals the transport class of its diagram. -/
theorem ConsistentPresentation.mk_eq_transportClass.{w}
    (P : ConsistentPresentation.{_, _, _, _, _, w} d h H) :
    (Quotient.mk (transportSetoid d h H) P : TransportClass.{_, _, _, _, _, w} d h H) =
      P.consistent.transportClass.{_, _, _, _, _, _, w} := by
  unfold IsConsistent.transportClass
  exact Quotient.sound (P.consistent.transportEquiv_reindex Equiv.ulift)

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

/-- Reindexing a consistent diagram preserves its transport class. -/
theorem IsConsistent.reindex_transportClass.{w} {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsConsistent) (e : κ ≃ ι) :
    ((D.isConsistent_reindex_iff e).mpr hD).transportClass.{_, _, _, _, _, _, max w a} =
      hD.transportClass.{_, _, _, _, _, _, max w b} :=
  (transportClass_eq_iff _ _).mpr (hD.transportEquiv_reindex e).symm

/-- The transport class of an outgoing completion of a diagram of full affine hyperplanes. -/
def scat.{w} [Module.Free ℤ Γ] (D : DirectedDiagram (d := d) h H ι)
    (hfull : D.HasFullHyperplaneWalls) :
    TransportClass.{_, _, _, _, _, max w a u v} d h H :=
  let hex := D.exists_outgoingCompletion hfull
  hex.choose_spec.choose_spec.1.consistent.transportClass.{_, _, _, _, _, _, max w u v}

/-- Any outgoing completion represents the class `scat`. -/
theorem scat_eq_transportClass.{w} [Module.Free ℤ Γ] {D : DirectedDiagram (d := d) h H ι}
    {E : DirectedDiagram (d := d) h H (ι ⊕ κ)}
    (hfull : D.HasFullHyperplaneWalls)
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

/-- Reindexing the initial walls preserves the outgoing completion class. -/
theorem scat_reindex.{w} [Module.Free ℤ Γ] {D : DirectedDiagram (d := d) h H ι}
    (hfull : D.HasFullHyperplaneWalls) (e : κ ≃ ι) :
    (D.reindex e).scat.{_, _, _, _, _, _, max w a} (hfull.reindex e) =
      D.scat.{_, _, _, _, _, _, max w b} hfull := by
  obtain ⟨η, E, hE, -⟩ := D.exists_outgoingCompletion hfull
  let e' := e.sumCongr (Equiv.refl η)
  have hE' : (D.reindex e).IsOutgoingCompletion (E.reindex e') :=
    { wall_inl := fun j => by
        simpa only [reindex_wall, e', Equiv.sumCongr_apply, Sum.map_inl] using hE.wall_inl (e j)
      outgoing := fun j => by
        simpa only [reindex_wall, e', Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply] using
          hE.outgoing j
      consistent := (E.isConsistent_reindex_iff e').mpr hE.consistent }
  exact (scat_eq_transportClass.{_, _, _, _, _, _, _, max w a} (hfull.reindex e) hE').trans
    ((hE.consistent.reindex_transportClass.{_, _, _, _, _, _, _, max w u v} e').trans
      (scat_eq_transportClass.{_, _, _, _, _, _, _, max w b} hfull hE).symm)

/-- The order-`k` completion classes agree when active initial supports, coorientations and
projected labels match at each index. Indices inactive on both sides impose no condition. -/
theorem level_scat_eq_of_wall_data.{w} [Module.Free ℤ Γ]
    (D E : DirectedDiagram (d := d) h H ι) (k : ℕ)
    (hD : D.HasFullHyperplaneWalls)
    (hE : E.HasFullHyperplaneWalls)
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

/-- On a representative, the all-order coefficient map maps each wall. -/
@[simp]
theorem TransportClass.map_mk.{w} (D : ConsistentPresentation.{_, _, _, _, _, w} d h H) :
    TransportClass.map f hf (Quotient.mk (transportSetoid d h H) D) =
      Quotient.mk _ ⟨D.Index, D.diagram.map f hf, D.consistent.map f hf⟩ := (rfl)

/-- A fixed-degree coefficient map acts on transport classes at the same cutoff. -/
def LevelTransportClass.map.{w} {k : ℕ} (D : LevelTransportClass.{_, _, _, _, _, w} d h H k) :
    LevelTransportClass.{_, _, _, _, _, w} d h H' k :=
  Quotient.map (ConsistentPresentation.map f hf) (fun _ _ he => LevelTransportEquiv.map he f hf) D

/-- On a representative, the finite-order coefficient map maps each wall. -/
@[simp]
theorem LevelTransportClass.map_mk.{w} (k : ℕ)
    (D : ConsistentPresentation.{_, _, _, _, _, w} d h H) :
    LevelTransportClass.map f hf (Quotient.mk (levelTransportSetoid d h H k) D) =
      Quotient.mk _ ⟨D.Index, D.diagram.map f hf, D.consistent.map f hf⟩ := (rfl)

/-- The identity on coefficients fixes every all-order transport class. -/
@[simp]
theorem TransportClass.map_id.{w} (D : TransportClass.{_, _, _, _, _, w} d h H) :
    D.map (GradedLieHom.id ℒ) (fun _ _ _ hx => by simpa using hx) = D := by
  induction D using Quotient.inductionOn with
  | _ P =>
    rw [TransportClass.map_mk]
    apply Quotient.sound
    simpa only [transportSetoid_apply, DirectedDiagram.map_id] using
      (P.diagram.transportEquiv_self_iff.mpr P.consistent)

/-- The identity on coefficients fixes every finite-order transport class. -/
@[simp]
theorem LevelTransportClass.map_id.{w} {k : ℕ}
    (D : LevelTransportClass.{_, _, _, _, _, w} d h H k) :
    D.map (GradedLieHom.id ℒ) (fun _ _ _ hx => by simpa using hx) = D := by
  induction D using Quotient.inductionOn with
  | _ P =>
    rw [LevelTransportClass.map_mk]
    apply Quotient.sound
    simpa only [levelTransportSetoid_apply, DirectedDiagram.map_id] using
      (P.diagram.levelTransportEquiv_self_iff k).mpr (P.diagram.isConsistent_iff.mp P.consistent k)

variable {L'' : Type*} [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L'']
  [IsScalarTower ℚ R L''] {ℋ : Γ → Submodule R L''} [GradedLieAlgebra ℋ]
  [IsPositiveGrading d ℋ] {H'' : DirectedWallSpaces ρ ℋ}
  (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
  (hg : ∀ n m, ∀ x ∈ H'.wall n m, g x ∈ H''.wall n m)
  (cmap : GradedLieHom (PositiveDegreeMap.id d) ℒ ℋ) (hcmap : ∀ x, cmap x = g (f x))

/-- Successive coefficient maps on all-order classes act by the composite map. -/
theorem TransportClass.map_map.{w} (D : TransportClass.{_, _, _, _, _, w} d h H) :
    (D.map f hf).map g hg = D.map cmap
      (fun n m x hx => hcmap x ▸ hg n m (f x) (hf n m x hx)) := by
  induction D using Quotient.inductionOn with
  | _ P =>
    simp only [TransportClass.map_mk]
    apply Quotient.sound
    simpa only [transportSetoid_apply, DirectedDiagram.map_map _ f hf g hg cmap hcmap] using
      (P.diagram.transportEquiv_self_iff.mpr P.consistent).map cmap _

/-- Successive coefficient maps on finite-order classes act by the composite map. -/
theorem LevelTransportClass.map_map.{w} {k : ℕ}
    (D : LevelTransportClass.{_, _, _, _, _, w} d h H k) :
    (D.map f hf).map g hg = D.map cmap
      (fun n m x hx => hcmap x ▸ hg n m (f x) (hf n m x hx)) := by
  induction D using Quotient.inductionOn with
  | _ P =>
    simp only [LevelTransportClass.map_mk]
    apply Quotient.sound
    simpa only [levelTransportSetoid_apply, DirectedDiagram.map_map _ f hf g hg cmap hcmap] using
      ((P.diagram.levelTransportEquiv_self_iff k).mpr
        (P.diagram.isConsistent_iff.mp P.consistent k)).map cmap _

/-- Taking the order-`k` class commutes with changing coefficients. -/
@[simp]
theorem TransportClass.level_map.{w} (D : TransportClass.{_, _, _, _, _, w} d h H) (k : ℕ) :
    (D.map f hf).level k = (D.level k).map f hf := by
  induction D using Quotient.inductionOn
  rfl

/-- Mapping a class is represented by applying the coefficient map to each wall. -/
@[simp]
theorem IsConsistent.map_transportClass.{w} {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsConsistent) :
    hD.transportClass.{_, _, _, _, _, _, w}.map f hf =
      (hD.map f hf).transportClass.{_, _, _, _, _, _, w} := by
  unfold IsConsistent.transportClass
  rw [TransportClass.map_mk]
  apply Quotient.sound
  exact ((hD.transportEquiv_reindex Equiv.ulift).map f hf).symm.trans
    ((hD.map f hf).transportEquiv_reindex Equiv.ulift)

/-- The finite-order coefficient map is represented by applying the map to each wall. -/
@[simp]
theorem IsConsistent.level_map_transportClass.{w} {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsConsistent) (k : ℕ) :
    (hD.transportClass.{_, _, _, _, _, _, w}.level k).map f hf =
      ((hD.map f hf).transportClass.{_, _, _, _, _, _, w}).level k := by
  rw [← TransportClass.level_map, IsConsistent.map_transportClass]

/-- Completing commutes with fixed-degree coefficient maps, including maps that kill
some wall labels. -/
theorem map_scat.{w} [Module.Free ℤ Γ] (D : DirectedDiagram (d := d) h H ι)
    (hfull : D.HasFullHyperplaneWalls) :
    (D.scat.{_, _, _, _, _, _, w} hfull).map f hf = (D.map f hf).scat.{_, _, _, _, _, _, w}
      (hfull.map f hf) := by
  obtain ⟨κ, E, hE, -⟩ := D.exists_outgoingCompletion hfull
  have hs := scat_eq_transportClass.{_, _, _, _, _, _, _, w} hfull hE
  refine (congrArg (fun q => TransportClass.map f hf q) hs).trans
    ((hE.consistent.map_transportClass f hf).trans ?_)
  symm
  exact scat_eq_transportClass.{_, _, _, _, _, _, _, w}
    (hfull.map f hf) (hE.map f hf)

end Coefficients

section Truncation

/-- The coefficient quotient at order `k` acts on transport classes. -/
def TransportClass.truncate.{w} (D : TransportClass.{_, _, _, _, _, w} d h H) (k : ℕ) :
    TransportClass.{_, _, _, _, _, w} d h (H.truncated d k) :=
  D.map (GradedLieHom.truncation d ℒ k) (fun _ _ _ => H.truncation_mem_truncated_wall d k)

/-- Truncating a transport class applies the canonical degree quotient to its coefficients. -/
theorem TransportClass.truncate_def.{w} (D : TransportClass.{_, _, _, _, _, w} d h H) (k : ℕ) :
    D.truncate k = D.map (GradedLieHom.truncation d ℒ k)
      (fun _ _ _ => H.truncation_mem_truncated_wall d k) := (rfl)

/-- Truncating a represented transport class truncates its representative diagram. -/
@[simp]
theorem IsConsistent.truncate_transportClass.{w} {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsConsistent) (k : ℕ) :
    hD.transportClass.{_, _, _, _, _, _, w}.truncate k =
      (hD.truncate k).transportClass.{_, _, _, _, _, _, w} := by
  simp only [TransportClass.truncate_def, truncate_def, IsConsistent.map_transportClass]

/-- Equality after truncating coefficients is precisely equality at the retained order. -/
theorem TransportClass.truncate_eq_iff_level_eq.{w}
    (D E : TransportClass.{_, _, _, _, _, w} d h H) (k : ℕ) :
    D.truncate k = E.truncate k ↔ D.level k = E.level k := by
  induction D, E using Quotient.inductionOn₂ with
  | _ P Q =>
    rw [P.mk_eq_transportClass, Q.mk_eq_transportClass,
      IsConsistent.truncate_transportClass, IsConsistent.truncate_transportClass,
      transportClass_eq_iff, level_transportClass_eq_iff]
    exact transportEquiv_truncate_iff P.consistent Q.consistent k

/-- A completion projected to the quotient by the degree ideal represents the completion of
the truncated input. -/
theorem truncate_scat.{w} [Module.Free ℤ Γ] (D : DirectedDiagram (d := d) h H ι) (k : ℕ)
    (hfull : D.HasFullHyperplaneWalls) :
    (D.scat.{_, _, _, _, _, _, w} hfull).truncate k =
      (D.truncate k).scat.{_, _, _, _, _, _, w} (hfull.truncate k) := by
  simpa only [TransportClass.truncate_def, truncate_def] using
    map_scat.{_, _, _, _, _, _, _, w} (GradedLieHom.truncation d ℒ k)
      (fun _ _ _ => H.truncation_mem_truncated_wall d k) D hfull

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

/-- On a representative, the all-order affine map takes the image of each wall. -/
@[simp]
theorem TransportClass.image_mk.{w} (D : ConsistentPresentation.{_, _, _, _, _, w} d h H) :
    TransportClass.image e F hF (Quotient.mk (transportSetoid d h H) D) =
      Quotient.mk _ ⟨D.Index, D.diagram.image e F hF, D.consistent.image e F hF⟩ := (rfl)

/-- The order-`k` image class can be computed at any source cutoff covering the modulus. -/
def LevelTransportClass.image.{w} {k l : ℕ} (hkl : F.degreeMap.modulus k ≤ l)
    (D : LevelTransportClass.{_, _, _, _, _, w} d h H l) :
    LevelTransportClass.{_, _, _, _, _, w} d' h' H' k :=
  Quotient.map (ConsistentPresentation.image e F hF)
    (fun _ _ he => LevelTransportEquiv.image e F hF hkl he) D

/-- On a representative, the finite-order affine map takes the image of each wall. -/
@[simp]
theorem LevelTransportClass.image_mk.{w} {k l : ℕ} (hkl : F.degreeMap.modulus k ≤ l)
    (D : ConsistentPresentation.{_, _, _, _, _, w} d h H) :
    LevelTransportClass.image e F hF hkl (Quotient.mk (levelTransportSetoid d h H l) D) =
      Quotient.mk _ ⟨D.Index, D.diagram.image e F hF, D.consistent.image e F hF⟩ := (rfl)

/-- The identity coordinate change fixes every all-order transport class. -/
@[simp]
theorem TransportClass.image_refl.{w} (D : TransportClass.{_, _, _, _, _, w} d h H) :
    D.image (Toric.IntegralAffineEquiv.refl h) (DirectedWallSpaces.CoordinateChange.refl d H)
      (by simp) = D := by
  induction D using Quotient.inductionOn with
  | _ P =>
    rw [TransportClass.image_mk]
    apply Quotient.sound
    simpa only [transportSetoid_apply, DirectedDiagram.image_refl] using
      (P.diagram.transportEquiv_self_iff.mpr P.consistent)

/-- The identity coordinate change fixes every finite-order transport class. -/
@[simp]
theorem LevelTransportClass.image_refl.{w} {k : ℕ}
    (D : LevelTransportClass.{_, _, _, _, _, w} d h H k) :
    D.image (Toric.IntegralAffineEquiv.refl h) (DirectedWallSpaces.CoordinateChange.refl d H)
      (by simp) (DirectedWallSpaces.CoordinateChange.refl_degreeMap_modulus_le k) = D := by
  induction D using Quotient.inductionOn with
  | _ P =>
    rw [LevelTransportClass.image_mk]
    apply Quotient.sound
    simpa only [levelTransportSetoid_apply, DirectedDiagram.image_refl] using
      (P.diagram.levelTransportEquiv_self_iff k).mpr (P.diagram.isConsistent_iff.mp P.consistent k)

variable {Γ'' Λ'' V'' L'' : Type*} [AddCommGroup Γ''] [DecidableEq Γ''] [AddCommGroup Λ'']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
  [NormedAddCommGroup V''] [NormedSpace ℝ V''] {ρ'' : Γ'' →+ Λ''} {ℋ : Γ'' → Submodule R L''}
  {d'' : PositiveDegrees Γ''} [GradedLieAlgebra ℋ] [IsPositiveGrading d'' ℋ]
  {i'' : Λ'' →+ V''} {h'' : Toric.IsIntegralLattice i''} {H'' : DirectedWallSpaces ρ'' ℋ}
  (e' : Toric.IntegralAffineEquiv h' h'') (G : DirectedWallSpaces.CoordinateChange d' d'' H' H'')
  (hG : G.tangentEquiv = e'.latticeEquiv)

/-- Successive coordinate changes on all-order classes act by their composite. -/
theorem TransportClass.image_image.{w} (D : TransportClass.{_, _, _, _, _, w} d h H) :
    (D.image e F hF).image e' G hG =
      D.image (e.trans e') (F.trans G) (by simp [hF, hG]) := by
  induction D using Quotient.inductionOn with
  | _ P =>
    simp only [TransportClass.image_mk]
    apply Quotient.sound
    simpa only [transportSetoid_apply, DirectedDiagram.image_image] using
      (P.diagram.transportEquiv_self_iff.mpr P.consistent).image _ _ _

/-- Successive coordinate changes on finite-order classes act by their composite whenever
the source and intermediate cutoffs cover the indicated moduli. -/
theorem LevelTransportClass.image_image.{w} {k l m : ℕ}
    (hlm : F.degreeMap.modulus l ≤ m) (hkl : G.degreeMap.modulus k ≤ l)
    (D : LevelTransportClass.{_, _, _, _, _, w} d h H m) :
    (D.image e F hF hlm).image e' G hG hkl =
      D.image (e.trans e') (F.trans G) (by simp [hF, hG])
        (F.trans_degreeMap_modulus_le G hlm hkl) := by
  induction D using Quotient.inductionOn with
  | _ P =>
    simp only [LevelTransportClass.image_mk]
    apply Quotient.sound
    have hkm := F.trans_degreeMap_modulus_le G hlm hkl
    simpa only [levelTransportSetoid_apply, DirectedDiagram.image_image] using
      ((P.diagram.levelTransportEquiv_self_iff m).mpr
        (P.diagram.isConsistent_iff.mp P.consistent m)).image _ _ _ hkm

/-- The finite-order affine map computes the projection of the all-order affine map. -/
theorem TransportClass.level_image.{w} {k l : ℕ} (hkl : F.degreeMap.modulus k ≤ l)
    (D : TransportClass.{_, _, _, _, _, w} d h H) :
    (D.image e F hF).level k = (D.level l).image e F hF hkl := by
  induction D using Quotient.inductionOn
  rfl

/-- The image class is represented by the coordinate change of each wall. -/
@[simp]
theorem IsConsistent.image_transportClass.{w} {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsConsistent) :
    hD.transportClass.{_, _, _, _, _, _, w}.image e F hF =
      (hD.image e F hF).transportClass.{_, _, _, _, _, _, w} := by
  unfold IsConsistent.transportClass
  rw [TransportClass.image_mk]
  apply Quotient.sound
  exact (TransportEquiv.image e F hF (hD.transportEquiv_reindex Equiv.ulift)).symm.trans
    ((hD.image e F hF).transportEquiv_reindex Equiv.ulift)

/-- The finite-order affine map is represented by the coordinate change of each wall. -/
@[simp]
theorem IsConsistent.level_image_transportClass.{w} {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsConsistent) {k l : ℕ} (hkl : F.degreeMap.modulus k ≤ l) :
    (hD.transportClass.{_, _, _, _, _, _, w}.level l).image e F hF hkl =
      ((hD.image e F hF).transportClass.{_, _, _, _, _, _, w}).level k := by
  rw [← TransportClass.level_image e F hF hkl, IsConsistent.image_transportClass]

/-- Completing commutes with affine coordinate changes. The two classes use a common wall-index
universe, and `TransportClass.level_image` computes their finite-order comparison. -/
theorem image_scat.{w} [Module.Free ℤ Γ] [Module.Free ℤ Γ']
    (D : DirectedDiagram (d := d) h H ι)
    (hfull : D.HasFullHyperplaneWalls) :
    (D.scat.{_, _, _, _, _, _, max w b c} hfull).image e F hF =
      (D.image e F hF).scat.{_, _, _, _, _, _, max w u v}
      (hfull.image e F hF) := by
  obtain ⟨κ, E, hE, -⟩ := D.exists_outgoingCompletion hfull
  have hs := scat_eq_transportClass.{_, _, _, _, _, _, _, max w b c} hfull hE
  refine (congrArg (fun q => TransportClass.image e F hF q) hs).trans
    ((hE.consistent.image_transportClass e F hF).trans ?_)
  symm
  exact scat_eq_transportClass.{_, _, _, _, _, _, _, max w b c}
    (hfull.image e F hF) (hE.image e F hF)

end Affine

end

end TauCeti.DirectedDiagram
