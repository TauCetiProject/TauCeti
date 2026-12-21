/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup.RestrictScalars
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Group

/-!
# Restriction of scalars for directed wall spaces

Directed wall spaces over a ring `S` remain directed wall spaces over any ring `R` acting
compatibly on the Lie algebra, with the homogeneous pieces and wall submodules viewed as
`R`-submodules (`TauCeti.DirectedWallSpaces.restrictScalars`). The normal and bracket laws only
concern the underlying sets, so they are unchanged.

The main use is `R = ℚ`: a Lie algebra over a commutative `ℚ`-algebra is a rational Lie algebra,
and the Baker–Campbell–Hausdorff groups, their completions and the wall groups of
`TauCeti.DirectedWallSpaces.wallGroup` are formed from the rational structure. Membership in the
rational wall group is tested on finite-order logarithms over `S`
(`completedBCHRestrictScalarsEquiv_symm_mem_wallGroup_iff`), and the scalar-tower comparison
identifies iterated and direct rational wall groups. Adapted from
`Mei/Geometry/ScatteringDiagram/WallSpace/RestrictScalars.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0, copyright 2026 Mei contributors,
author: Codex).
-/

public section

namespace TauCeti.DirectedWallSpaces

section Restrict

variable {Γ Λ R S L : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ] [CommRing R] [CommRing S]
  [LieRing L] [LieAlgebra S L] [LieAlgebra R L] [SMul R S] [IsScalarTower R S L]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule S L} (H : DirectedWallSpaces ρ ℒ)

variable (R) in
/-- Directed wall spaces over `S`, viewed over a ring `R` acting compatibly: every homogeneous
piece and every wall submodule is restricted to an `R`-submodule. -/
def restrictScalars : DirectedWallSpaces ρ (fun n => (ℒ n).restrictScalars R) where
  wall n m := (H.wall n m).restrictScalars R
  wall_le_piece n m := Submodule.restrictScalars_mono R (H.wall_le_piece n m)
  zero_normal n := by rw [H.zero_normal, Submodule.restrictScalars_bot]
  nontangent n m hm := by rw [H.nontangent n m hm, Submodule.restrictScalars_bot]
  rescale n m c hc := by rw [H.rescale n m c hc]
  bracket_mem hx hy := H.bracket_mem hx hy

/-- A wall submodule of the restricted wall spaces is the restriction of the original one. -/
@[simp]
theorem restrictScalars_wall (n : Γ) (m : Λ →+ ℤ) :
    (H.restrictScalars R).wall n m = (H.wall n m).restrictScalars R := (rfl)

/-- Restricting scalars commutes with forming supported-ray wall sums. -/
@[simp]
theorem restrictScalars_raySubmodule {Γ : Type*} [AddCommGroup Γ] {ρ : Γ →+ Λ}
    {ℒ : Γ → Submodule S L} (H : DirectedWallSpaces ρ ℒ) {d : PositiveDegrees Γ}
    (w : SupportedRay d) (m : Λ →+ ℤ) :
    (H.restrictScalars R).raySubmodule w m = (H.raySubmodule w m).restrictScalars R := by
  simp only [raySubmodule_def, restrictScalars_wall, Submodule.restrictScalars_iSup]

/-- Restricting scalars along a tower agrees with direct scalar restriction. -/
@[simp]
theorem restrictScalars_restrictScalars {T : Type*} [CommRing T] [LieAlgebra T L]
    [SMul R T] [SMul T S] [IsScalarTower R T L] [IsScalarTower T S L] :
    (H.restrictScalars T).restrictScalars R = H.restrictScalars R :=
  DirectedWallSpaces.ext fun _ _ => rfl

variable (R) in
/-- Restricting scalars commutes with spatial projection of directed wall spaces. -/
@[simp]
theorem restrictScalars_mapTangent {Λ' : Type*} [AddCommMonoid Λ'] (π : Λ →+ Λ') :
    (H.mapTangent π).restrictScalars R = (H.restrictScalars R).mapTangent π := by
  ext n m
  simp only [restrictScalars_wall, mapTangent_wall]

end Restrict

/-- Restricting scalars to the current ring leaves directed wall spaces unchanged. -/
@[simp]
theorem restrictScalars_self {Γ Λ S L : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ]
    [CommRing S] [LieRing L] [LieAlgebra S L] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule S L}
    (H : DirectedWallSpaces ρ ℒ) : H.restrictScalars S = H :=
  DirectedWallSpaces.ext fun n m => Submodule.restrictScalars_self (H.wall n m)

section WallGroup

variable {Γ Λ S L : Type*} [AddCommGroup Γ] [DecidableEq Γ] [AddCommMonoid Λ]
  [CommRing S] [LieRing L] [LieAlgebra S L] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule S L}
  [GradedLieAlgebra ℒ] (H : DirectedWallSpaces ρ ℒ) (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]

/-- The finite truncation comparison identifies the truncated supported-ray wall sums. -/
theorem truncatedRestrictScalarsEquiv_mem_truncated_raySubmodule_iff {R : Type*} [CommRing R]
    [SMul R S] [LieAlgebra R L] [IsScalarTower R S L] (w : SupportedRay d) (m : Λ →+ ℤ) (k : ℕ)
    (x : d.truncatedLie (fun n => (ℒ n).restrictScalars R) k) :
    d.truncatedRestrictScalarsEquiv (R := R) ℒ k x ∈ (H.truncated d k).raySubmodule w m ↔
      x ∈ ((H.restrictScalars R).truncated d k).raySubmodule w m := by
  simp only [truncated_raySubmodule, restrictScalars_raySubmodule, Submodule.mem_map,
    Submodule.restrictScalars_mem, LieHom.coe_toLinearMap, LieIdeal.mkQ_apply]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [← d.truncatedRestrictScalarsEquiv_mk (R := R) ℒ k y, EquivLike.apply_eq_iff_eq]

variable [SMul ℚ S] [LieAlgebra ℚ L] [IsScalarTower ℚ S L]

/-- Membership of the rational restriction of an element of the completed BCH group over `S` in
the rational wall group is checked by testing its finite-order logarithms over `S`. -/
theorem completedBCHRestrictScalarsEquiv_symm_mem_wallGroup_iff
    (w : SupportedRay d) (m : Λ →+ ℤ) (θ : d.completedBCHGroup ℒ) :
    (d.completedBCHRestrictScalarsEquiv (R := ℚ) ℒ).symm θ ∈
        (H.restrictScalars ℚ).wallGroup d w m ↔
      ∀ k, BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k θ) ∈
        (H.truncated d k).raySubmodule w m := by
  rw [mem_wallGroup_iff]
  refine forall_congr' fun k => ?_
  rw [← H.truncatedRestrictScalarsEquiv_mem_truncated_raySubmodule_iff (R := ℚ) d w m k]
  have hlog := (congrArg (BCHGroup.log (L := d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k))
      (d.projection_completedBCHRestrictScalarsEquiv_symm (R := ℚ) ℒ k θ)).trans
    (d.log_truncatedBCHRestrictScalarsEquiv_symm (R := ℚ) ℒ k (CompletedGroup.projection k θ))
  rw [hlog, LieEquiv.apply_symm_apply]

/-- The scalar-tower comparison identifies the rational wall groups of iterated and direct
restricted wall spaces. -/
theorem completedBCHRestrictScalarsTransEquiv_mem_wallGroup_iff
    {T : Type*} [CommRing T] [SMul T S] [SMul ℚ T] [LieAlgebra T L]
    [IsScalarTower T S L] [IsScalarTower ℚ T L] (w : SupportedRay d) (m : Λ →+ ℤ)
    (θ : d.completedBCHGroup (fun n => ((ℒ n).restrictScalars T).restrictScalars ℚ)) :
    d.completedBCHRestrictScalarsTransEquiv (R := ℚ) (T := T) ℒ θ ∈
        (H.restrictScalars ℚ).wallGroup d w m ↔
      θ ∈ ((H.restrictScalars T).restrictScalars ℚ).wallGroup d w m := by
  rw [PositiveDegrees.completedBCHRestrictScalarsTransEquiv_apply,
    H.completedBCHRestrictScalarsEquiv_symm_mem_wallGroup_iff]
  refine (forall_congr' fun k => (congrArg (· ∈ (H.truncated d k).raySubmodule w m)
    (d.log_projection_completedBCHRestrictScalarsEquiv (R := T) ℒ k _)).to_iff.trans
    (H.truncatedRestrictScalarsEquiv_mem_truncated_raySubmodule_iff (R := T) d w m k _)).trans ?_
  simpa only [MulEquiv.symm_apply_apply] using
    ((H.restrictScalars T).completedBCHRestrictScalarsEquiv_symm_mem_wallGroup_iff d w m
      (d.completedBCHRestrictScalarsEquiv (R := ℚ) (fun n => (ℒ n).restrictScalars T) θ)).symm

end WallGroup

end TauCeti.DirectedWallSpaces
