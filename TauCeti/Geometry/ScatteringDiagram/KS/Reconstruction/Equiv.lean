/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Completion
public import TauCeti.Geometry.ScatteringDiagram.KS.Transport

/-!
# Consistent KS diagrams are classified by their chamber transport

A consistent Kontsevich–Soibelman diagram is determined up to equivalence by its transport from
the positive chamber to the negative chamber. At a fixed cutoff `k`, two consistent finite
complexes, possibly on different polyhedral complexes, are equivalent exactly when these chamber
transports agree, because the sign factorization of the chamber transport computes every other
transport. The same holds for consistent completed diagrams, order by order.

Together with middle-factor reconstruction this gives bijections

* `TauCeti.PositiveDegrees.finiteReconstructionEquiv`: consistent order-`k` complexes modulo
  equivalence are the order-`k` BCH group;
* `TauCeti.PositiveDegrees.reconstructionEquiv`: consistent completed diagrams modulo
  equivalence are the completed BCH group.

Both send a class to its chamber transport and an element to the class of its reconstruction.
Passing from a completed diagram to its order-`k` complex corresponds to projection to order
`k` (`TauCeti.PositiveDegrees.finiteReconstructionEquiv_levelClass`).

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §3,
  Propositions 3.3 and 3.4, [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
-/

public section

noncomputable section

open TauCeti.CompletedGroup (projection)

namespace TauCeti

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}

namespace KSComplex

variable {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C E : FinitePolyhedralComplex h} {k : ℕ}
  {D : KSComplex s d ℒ C k} {D' : KSComplex s d ℒ E k}

/-- The positive degree point evaluates positively on every retained nonzero degree. -/
theorem evaluation_degreePoint_val_pos (D : KSComplex s d ℒ C k) :
    ∀ n ∈ d.cutoff k \ {0}, 0 < s.evaluation D.degreePoint.val n := fun n hn => by
  simpa only [degreePoint_val, KSSpace.normal_apply] using
    s.normal_degreePoint_pos d (d.mem_cutoff.mp hn.1).1 hn.2

/-- The negative degree point evaluates negatively on every retained nonzero degree. -/
theorem evaluation_negDegreePoint_val_neg (D : KSComplex s d ℒ C k) :
    ∀ n ∈ d.cutoff k \ {0}, s.evaluation D.negDegreePoint.val n < 0 := fun n hn => by
  simpa only [negDegreePoint_val, map_neg, AddMonoidHom.neg_apply, neg_lt_zero,
    KSSpace.normal_apply] using s.normal_degreePoint_pos d (d.mem_cutoff.mp hn.1).1 hn.2

/-- Two consistent complexes at the same cutoff are equivalent exactly when their transports
from the positive to the negative degree point agree. -/
theorem IsConsistent.equivalent_iff_transport_degreePoint_eq (hD : D.IsConsistent)
    (hD' : D'.IsConsistent) :
    D.Equivalent D' ↔ hD.transport D.degreePoint D.negDegreePoint =
      hD'.transport D'.degreePoint D'.negDegreePoint := by
  rw [hD.equivalent_iff_transport_eq hD']
  refine ⟨fun he => he (by simp) (by simp), fun he x y x' y' hx hy => ?_⟩
  rw [hD.transport_eq_negative_sign_factors D.evaluation_degreePoint_val_pos
      D.evaluation_negDegreePoint_val_neg,
    hD'.transport_eq_negative_sign_factors D'.evaluation_degreePoint_val_pos
      D'.evaluation_negDegreePoint_val_neg, he, hx, hy]

end KSComplex

namespace PositiveDegrees

variable (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {k : ℕ}

/-- Transport of a finite reconstruction from the positive to the negative degree point
recovers the element being reconstructed. -/
@[simp]
theorem transport_reconstructFinite (g : BCHGroup (d.truncatedLie ℒ k)) :
    (d.isConsistent_reconstructFinite s ℒ g).transport (d.reconstructFinite s ℒ g).degreePoint
      (d.reconstructFinite s ℒ g).negDegreePoint = g := by
  obtain ⟨x, y, p, hx, hy, hp⟩ := d.exists_pathProduct_reconstructFinite_eq s ℒ g
  obtain rfl : x = (d.reconstructFinite s ℒ g).degreePoint := WallComplement.ext (by simp [hx])
  obtain rfl : y = (d.reconstructFinite s ℒ g).negDegreePoint := WallComplement.ext (by simp [hy])
  rw [← (d.isConsistent_reconstructFinite s ℒ g).pathProduct_eq_transport p, hp]

end PositiveDegrees

namespace KSComplex

variable {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C : FinitePolyhedralComplex h} {k : ℕ} {D : KSComplex s d ℒ C k}

/-- A consistent finite complex is equivalent to the finite reconstruction of its chamber
transport. -/
theorem IsConsistent.equivalent_reconstructFinite (hD : D.IsConsistent) :
    D.Equivalent (d.reconstructFinite s ℒ (hD.transport D.degreePoint D.negDegreePoint)) := by
  rw [hD.equivalent_iff_transport_degreePoint_eq (d.isConsistent_reconstructFinite s ℒ _),
    PositiveDegrees.transport_reconstructFinite]

variable (s d ℒ k) in
/-- Equivalence of consistent order-`k` complexes, each on its own polyhedral complex. -/
def consistentSetoid :
    Setoid {D : Σ C : FinitePolyhedralComplex h, KSComplex s d ℒ C k // D.snd.IsConsistent} where
  r D D' := D.val.snd.Equivalent D'.val.snd
  iseqv := ⟨fun D => .refl D.val.snd, .symm, .trans⟩

/-- Two consistent order-`k` complexes are related exactly when they are equivalent. -/
@[simp]
theorem consistentSetoid_apply
    {D D' : {D : Σ C : FinitePolyhedralComplex h, KSComplex s d ℒ C k // D.snd.IsConsistent}} :
    (consistentSetoid s d ℒ k) D D' ↔ D.val.snd.Equivalent D'.val.snd := Iff.rfl

end KSComplex

namespace CompletedDiagram

variable {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {D E : CompletedDiagram s d ℒ}

/-- Two consistent completed diagrams are equivalent exactly when their transports from the
positive to the negative degree point agree. -/
theorem IsConsistent.equivalent_iff_transport_degreePoint_eq (hD : D.IsConsistent)
    (hE : E.IsConsistent) :
    D.Equivalent E ↔ hD.transport D.degreePoint D.negDegreePoint =
      hE.transport E.degreePoint E.negDegreePoint := by
  rw [hD.chamber_transport_eq_iff hE, equivalent_iff]
  refine forall_congr' fun k => ?_
  rw [(D.isConsistent_iff.mp hD k).equivalent_iff_transport_eq (E.isConsistent_iff.mp hE k)]

/-- A consistent completed diagram is equivalent to the reconstruction of its chamber
transport. -/
theorem IsConsistent.equivalent_reconstruct (hD : D.IsConsistent) :
    D.Equivalent (d.reconstruct s ℒ (hD.transport D.degreePoint D.negDegreePoint)) := by
  rw [hD.equivalent_iff_transport_degreePoint_eq (d.isConsistent_reconstruct s ℒ _),
    PositiveDegrees.transport_reconstruct]

variable (s d ℒ) in
/-- Equivalence of consistent completed diagrams. -/
def consistentSetoid : Setoid {D : CompletedDiagram s d ℒ // D.IsConsistent} where
  r D E := D.val.Equivalent E.val
  iseqv := ⟨fun D => .refl D.val, .symm, .trans⟩

/-- Two consistent completed diagrams are related exactly when they are equivalent. -/
@[simp]
theorem consistentSetoid_apply {D E : {D : CompletedDiagram s d ℒ // D.IsConsistent}} :
    (consistentSetoid s d ℒ) D E ↔ D.val.Equivalent E.val := Iff.rfl

variable (k : ℕ)

/-- The class of the order-`k` complex of a consistent completed diagram. -/
def levelClass :
    Quotient (consistentSetoid s d ℒ) → Quotient (KSComplex.consistentSetoid s d ℒ k) :=
  Quotient.map (fun D => ⟨⟨D.val.complex k, D.val.level k⟩, D.val.isConsistent_iff.mp D.property k⟩)
    fun D E (he : D.val.Equivalent E.val) => (D.val.equivalent_iff.mp he k : _)

/-- The order-`k` class of a consistent completed diagram is the class of its order-`k`
complex. -/
@[simp]
theorem levelClass_mk (D : {D : CompletedDiagram s d ℒ // D.IsConsistent}) :
    levelClass k (Quotient.mk _ D) =
      Quotient.mk _ ⟨⟨D.val.complex k, D.val.level k⟩, D.val.isConsistent_iff.mp D.property k⟩ :=
  (rfl)

end CompletedDiagram

namespace PositiveDegrees

variable (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] (k : ℕ)

/-- Consistent order-`k` complexes modulo equivalence are the order-`k` BCH group. A class goes
to its transport from the positive to the negative degree point, and an element to the class of
its finite middle-factor reconstruction. -/
def finiteReconstructionEquiv :
    Quotient (KSComplex.consistentSetoid s d ℒ k) ≃ BCHGroup (d.truncatedLie ℒ k) where
  toFun := Quotient.lift
    (fun D => D.property.transport D.val.snd.degreePoint D.val.snd.negDegreePoint)
    fun D D' he => (D.property.equivalent_iff_transport_degreePoint_eq D'.property).mp he
  invFun g := Quotient.mk _ ⟨⟨d.arrangementComplex h k, d.reconstructFinite s ℒ g⟩,
    d.isConsistent_reconstructFinite s ℒ g⟩
  left_inv := by
    rintro ⟨D, hD⟩
    exact Quotient.sound hD.equivalent_reconstructFinite.symm
  right_inv := d.transport_reconstructFinite s ℒ

/-- The finite reconstruction equivalence sends the class of a consistent complex to its
transport from the positive to the negative degree point. -/
@[simp]
theorem finiteReconstructionEquiv_mk
    (D : {D : Σ C : FinitePolyhedralComplex h, KSComplex s d ℒ C k // D.snd.IsConsistent}) :
    d.finiteReconstructionEquiv s ℒ k (Quotient.mk _ D) =
      D.property.transport D.val.snd.degreePoint D.val.snd.negDegreePoint :=
  (rfl)

/-- The inverse of the finite reconstruction equivalence is the class of the finite
middle-factor reconstruction. -/
@[simp]
theorem finiteReconstructionEquiv_symm_apply (g : BCHGroup (d.truncatedLie ℒ k)) :
    (d.finiteReconstructionEquiv s ℒ k).symm g =
      Quotient.mk _ ⟨⟨d.arrangementComplex h k, d.reconstructFinite s ℒ g⟩,
        d.isConsistent_reconstructFinite s ℒ g⟩ :=
  (rfl)

/-- Consistent completed diagrams modulo equivalence are the completed BCH group. A class goes
to its transport from the positive to the negative degree point, and an element to the class of
its middle-factor reconstruction. -/
def reconstructionEquiv :
    Quotient (CompletedDiagram.consistentSetoid s d ℒ) ≃ d.completedBCHGroup ℒ where
  toFun := Quotient.lift (fun D => D.property.transport D.val.degreePoint D.val.negDegreePoint)
    fun D E he => (D.property.equivalent_iff_transport_degreePoint_eq E.property).mp he
  invFun g := Quotient.mk _ ⟨d.reconstruct s ℒ g, d.isConsistent_reconstruct s ℒ g⟩
  left_inv := by
    rintro ⟨D, hD⟩
    exact Quotient.sound hD.equivalent_reconstruct.symm
  right_inv := d.transport_reconstruct s ℒ

/-- The reconstruction equivalence sends the class of a consistent completed diagram to its
transport from the positive to the negative degree point. -/
@[simp]
theorem reconstructionEquiv_mk (D : {D : CompletedDiagram s d ℒ // D.IsConsistent}) :
    d.reconstructionEquiv s ℒ (Quotient.mk _ D) =
      D.property.transport D.val.degreePoint D.val.negDegreePoint :=
  (rfl)

/-- The inverse of the reconstruction equivalence is the class of the middle-factor
reconstruction. -/
@[simp]
theorem reconstructionEquiv_symm_apply (g : d.completedBCHGroup ℒ) :
    (d.reconstructionEquiv s ℒ).symm g =
      Quotient.mk _ ⟨d.reconstruct s ℒ g, d.isConsistent_reconstruct s ℒ g⟩ :=
  (rfl)

/-- Reconstruction is compatible with truncation: the order-`k` class of a consistent completed
diagram corresponds to the order-`k` projection of the element it corresponds to. -/
@[simp]
theorem finiteReconstructionEquiv_levelClass
    (D : Quotient (CompletedDiagram.consistentSetoid s d ℒ)) :
    d.finiteReconstructionEquiv s ℒ k (CompletedDiagram.levelClass k D) =
      projection k (d.reconstructionEquiv s ℒ D) := by
  induction D using Quotient.inductionOn with
  | h D =>
    rw [CompletedDiagram.levelClass_mk, finiteReconstructionEquiv_mk, reconstructionEquiv_mk,
      CompletedDiagram.IsConsistent.projection_transport_eq_transport]
    congr 1 <;> exact WallComplement.ext (by simp)

end PositiveDegrees

end TauCeti
