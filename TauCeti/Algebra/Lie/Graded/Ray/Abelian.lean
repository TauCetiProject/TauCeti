/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Ray.Basic
public import TauCeti.Algebra.Lie.Graded.RestrictScalars

/-!
# Gradings with abelian rays

A positive degree datum and a Lie grading have abelian rays if the Lie
subalgebra on each supported primitive ray is abelian. This can be checked on
pairs of homogeneous pieces, and it is inherited by degree truncations.

Adapted from `Mei/Algebra/Lie/Graded/Ray.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.
-/

public section

namespace TauCeti

variable {N R L : Type*} [AddCommGroup N] [CommRing R] [LieRing L] [LieAlgebra R L]
  {d : PositiveDegrees N} {ℒ : N → Submodule R L} [SetLike.GradedBracket ℒ ℒ]

/-- Every Lie subalgebra on a supported ray of the grading is abelian. -/
class IsAbelianRays (d : PositiveDegrees N) (ℒ : N → Submodule R L)
    [SetLike.GradedBracket ℒ ℒ] : Prop where
  /-- The Lie algebra on a single supported ray is abelian. -/
  isLieAbelian (w : SupportedRay d) : IsLieAbelian (rayLieSubalgebra ℒ w)

attribute [instance] IsAbelianRays.isLieAbelian

/-- Abelian rays are characterized by commutation of homogeneous elements on each ray. -/
theorem isAbelianRays_iff :
    IsAbelianRays d ℒ ↔ ∀ (w : SupportedRay d) (n m : N), n ∈ w.rayDegrees → m ∈ w.rayDegrees →
      ∀ x ∈ ℒ n, ∀ y ∈ ℒ m, ⁅x, y⁆ = 0 := by
  constructor
  · intro h w n m hn hm
    exact (isLieAbelian_rayLieSubalgebra_iff ℒ w).mp (h.isLieAbelian w) n hn m hm
  · intro h
    exact ⟨fun w => (isLieAbelian_rayLieSubalgebra_iff ℒ w).mpr (fun n hn m hm => h w n m hn hm)⟩

/-- Every grading of an abelian Lie algebra has abelian rays. -/
instance [IsLieAbelian L] : IsAbelianRays d ℒ :=
  ⟨fun w => Subtype.val_injective.isLieAbelian (f := (rayLieSubalgebra ℒ w).incl) inferInstance⟩

/-- Restricting scalars of an internal grading preserves the abelian-ray condition. -/
instance IsAbelianRays.restrictScalars {S : Type*} [CommRing S] [LieAlgebra S L] [SMul R S]
    [IsScalarTower R S L] [DecidableEq N] {ℳ : N → Submodule S L} [GradedLieAlgebra ℳ]
    [IsAbelianRays d ℳ] : IsAbelianRays d (fun n => (ℳ n).restrictScalars R) :=
  isAbelianRays_iff.mpr fun w n m hn hm x hx y hy =>
    isAbelianRays_iff.mp ‹IsAbelianRays d ℳ› w n m hn hm x hx y hy

end TauCeti

namespace TauCeti.PositiveDegrees

variable {N R L : Type*} [AddCommGroup N] [CommRing R] [LieRing L] [LieAlgebra R L]
  {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [DecidableEq N] [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- The order truncation of an abelian ray Lie algebra is abelian. -/
instance isLieAbelian_rayLieSubalgebra_truncatedGrading (k : ℕ) (w : SupportedRay d)
    [IsLieAbelian (rayLieSubalgebra ℒ w)] :
    IsLieAbelian (rayLieSubalgebra (d.truncatedGrading ℒ k) w) := by
  apply (isLieAbelian_rayLieSubalgebra_iff _ _).mpr
  intro n hn m hm x hx y hy
  obtain ⟨a, ha, rfl⟩ := (d.mem_truncatedGrading_iff ℒ).mp hx
  obtain ⟨b, hb, rfl⟩ := (d.mem_truncatedGrading_iff ℒ).mp hy
  rw [← LieSubmodule.Quotient.mk_bracket,
    (isLieAbelian_rayLieSubalgebra_iff ℒ w).mp inferInstance n hn m hm a ha b hb]
  exact map_zero (d.degreeIdeal ℒ k).mkQ

/-- Order truncations preserve the abelian-ray condition. -/
instance isAbelianRays_truncatedGrading [IsAbelianRays d ℒ] (k : ℕ) :
    IsAbelianRays d (d.truncatedGrading ℒ k) :=
  ⟨fun _ => inferInstance⟩

end TauCeti.PositiveDegrees
