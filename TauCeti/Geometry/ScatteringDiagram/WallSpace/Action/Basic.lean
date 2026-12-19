/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Group
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.RestrictScalars
public import TauCeti.Algebra.Lie.Filtered.BCH

/-!
# Wall actions on tangent coefficients

An action is wall-annihilating (`TauCeti.IsWallAnnihilating`) if a homogeneous wall element kills
a homogeneous coefficient whenever its normal vanishes on that coefficient's geometric degree.
The same holds for the supported-ray wall sum (`TauCeti.DirectedWallSpaces.raySubmodule`).
Consequently, nilpotent wall exponentials and completed wall-group elements fix such coefficients,
including every homogeneous coefficient of zero geometric direction. The Lie action has zero
tangent output components, so exponentiation preserves those components.

The condition is independent of `SetLike.GradedBracket` and applies both to filtered modules
(`PositiveDegrees.completedBCHAction`) and to filtered algebras
(`AlgFiltration.completedBCHAction`). It is preserved by restricting to a Lie submodule
(`IsWallAnnihilating.comap`), relabeling tangent directions (`IsWallAnnihilating.mapTangent`), and
restricting scalars (`IsWallAnnihilating.restrictScalars`).

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  arXiv:1503.06183v5, §2.1 and Definition 2.10, for the tangent-annihilation condition on wall
  actions.

## Attribution

Adapted from `Mei/Geometry/ScatteringDiagram/WallSpace/Action.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

namespace TauCeti

section Monoid

variable {Γ Λ R L M : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}

/-- Homogeneous wall elements annihilate coefficient pieces tangent to their normal.
This condition is independent of the wall-space bracket laws and of `SetLike.GradedBracket`. -/
class IsWallAnnihilating (H : DirectedWallSpaces ρ ℒ) (𝒜 : Γ → Submodule R M) : Prop where
  /-- A wall normal vanishing on the coefficient degree forces the action to vanish. -/
  lie_eq_zero : ∀ {n p : Γ} {m : Λ →+ ℤ} {x : L} {a : M},
    x ∈ H.wall n m → a ∈ 𝒜 p → m (ρ p) = 0 → ⁅x, a⁆ = 0

/-- Restricting a wall-annihilating action to a Lie submodule preserves annihilation for its
inherited ambient homogeneous pieces. -/
instance IsWallAnnihilating.comap (H : DirectedWallSpaces ρ ℒ)
    (𝒜 : Γ → Submodule R M) [IsWallAnnihilating H 𝒜] (S : LieSubmodule R L M) :
    IsWallAnnihilating H (fun p => (𝒜 p).comap S.incl.toLinearMap) where
  lie_eq_zero hx ha hm :=
    Subtype.ext (IsWallAnnihilating.lie_eq_zero (H := H) (𝒜 := 𝒜) hx ha hm)

/-- Relabeling tangent directions along an additive homomorphism preserves wall annihilation. -/
instance IsWallAnnihilating.mapTangent {Λ' : Type*} [AddCommMonoid Λ']
    (H : DirectedWallSpaces ρ ℒ) (𝒜 : Γ → Submodule R M) [IsWallAnnihilating H 𝒜]
    (T : Λ →+ Λ') :
    IsWallAnnihilating (H.mapTangent T) 𝒜 where
  lie_eq_zero hx ha hm := by
    rw [DirectedWallSpaces.mapTangent_wall] at hx
    exact IsWallAnnihilating.lie_eq_zero (H := H) (𝒜 := 𝒜) hx ha hm

/-- Restricting scalars of both the wall spaces and the coefficient grading preserves wall
annihilation. -/
instance IsWallAnnihilating.restrictScalars {S : Type*} [CommRing S] [SMul S R]
    [LieAlgebra S L] [IsScalarTower S R L] [Module S M] [IsScalarTower S R M]
    (H : DirectedWallSpaces ρ ℒ) (𝒜 : Γ → Submodule R M) [IsWallAnnihilating H 𝒜] :
    IsWallAnnihilating (H.restrictScalars S) (fun p => (𝒜 p).restrictScalars S) where
  lie_eq_zero hx ha hm := by
    rw [DirectedWallSpaces.restrictScalars_wall, Submodule.restrictScalars_mem] at hx
    rw [Submodule.restrictScalars_mem] at ha
    exact IsWallAnnihilating.lie_eq_zero (H := H) (𝒜 := 𝒜) hx ha hm

variable (H : DirectedWallSpaces ρ ℒ) (𝒜 : Γ → Submodule R M)
  [IsWallAnnihilating H 𝒜] [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
  [SetLike.GradedBracket ℒ 𝒜]

/-- A homogeneous wall action has no component at a degree tangent to its normal. -/
theorem DirectedWallSpaces.decompose_lie_eq_zero_of_mem_wall_of_normal_eq_zero
    {n q : Γ} {m : Λ →+ ℤ} {x : L} (hx : x ∈ H.wall n m)
    (hq : m (ρ q) = 0) (a : M) : DirectSum.decompose 𝒜 ⁅x, a⁆ q = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hn := H.normal_apply_eq_zero hx hx0
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous p a =>
    by_cases hp : m (ρ p) = 0
    · rw [IsWallAnnihilating.lie_eq_zero (H := H) (𝒜 := 𝒜) hx a.property hp]; simp
    · have hne : n + p ≠ q := fun he =>
        hp (by simpa only [← he, map_add, hn, zero_add] using hq)
      apply Subtype.ext
      simpa only [ZeroMemClass.coe_zero] using
        DirectSum.decompose_of_mem_ne 𝒜
          (SetLike.GradedBracket.bracket_mem (H.wall_le_piece n m hx) a.property) hne
  | add a b ha hb =>
    simp only [lie_add, DirectSum.decompose_add, DirectSum.add_apply, ha, hb, add_zero]

end Monoid

namespace DirectedWallSpaces

variable {Γ Λ R L M : Type*} [AddCommGroup Γ] [AddCommMonoid Λ]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}

variable (H : DirectedWallSpaces ρ ℒ) (𝒜 : Γ → Submodule R M)
  [IsWallAnnihilating H 𝒜] {d : PositiveDegrees Γ}

/-- The full supported-ray wall sum annihilates every coefficient tangent to its normal. -/
theorem lie_eq_zero_of_mem_ray_of_normal_eq_zero {w : SupportedRay d}
    {m : Λ →+ ℤ} {x : L} (hx : x ∈ H.raySubmodule w m)
    {p : Γ} {a : M} (ha : a ∈ 𝒜 p) (hm : m (ρ p) = 0) : ⁅x, a⁆ = 0 := by
  rw [raySubmodule_def] at hx
  refine Submodule.iSup_induction _ (motive := fun x => ⁅x, a⁆ = 0) hx
    (fun _ _ hx => IsWallAnnihilating.lie_eq_zero (H := H) (𝒜 := 𝒜) hx ha hm)
    (zero_lie a) (fun _ _ hx hy => by simp only [add_lie, hx, hy, add_zero])

/-- Every supported-ray wall sum kills homogeneous pieces of zero geometric direction. -/
theorem lie_eq_zero_of_mem_ray_of_direction_eq_zero {w : SupportedRay d}
    {m : Λ →+ ℤ} {x : L} (hx : x ∈ H.raySubmodule w m)
    {p : Γ} {a : M} (ha : a ∈ 𝒜 p) (hp : ρ p = 0) : ⁅x, a⁆ = 0 :=
  H.lie_eq_zero_of_mem_ray_of_normal_eq_zero 𝒜 hx ha (by simp [hp])

/-- A nilpotent wall exponential fixes every homogeneous coefficient tangent to its normal. -/
theorem exp_apply_eq_self_of_mem_ray_of_normal_eq_zero [LieModule R L M] [Module ℚ M]
    {w : SupportedRay d} {m : Λ →+ ℤ} {x : L} (hx : x ∈ H.raySubmodule w m)
    (hnil : IsNilpotent (LieModule.toEnd R L M x))
    {p : Γ} {a : M} (ha : a ∈ 𝒜 p) (hm : m (ρ p) = 0) :
    IsNilpotent.exp (LieModule.toEnd R L M x) a = a :=
  Module.End.exp_apply_of_apply_eq_zero _ hnil
    (H.lie_eq_zero_of_mem_ray_of_normal_eq_zero 𝒜 hx ha hm)

section Components

variable [DecidableEq Γ] [DirectSum.Decomposition 𝒜] [SetLike.GradedBracket ℒ 𝒜]

/-- A supported-ray wall action has no component at a degree tangent to its normal. -/
theorem decompose_lie_eq_zero_of_mem_ray_of_normal_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {x : L} (hx : x ∈ H.raySubmodule w m)
    {q : Γ} (hq : m (ρ q) = 0) (a : M) : DirectSum.decompose 𝒜 ⁅x, a⁆ q = 0 := by
  rw [raySubmodule_def] at hx
  refine Submodule.iSup_induction _
    (motive := fun x => DirectSum.decompose 𝒜 ⁅x, a⁆ q = 0) hx
    (fun _ _ hx => H.decompose_lie_eq_zero_of_mem_wall_of_normal_eq_zero 𝒜 hx hq a)
    (by simp) (fun _ _ hx hy => by
      simp only [add_lie, DirectSum.decompose_add, DirectSum.add_apply, hx, hy, add_zero])

/-- A nilpotent wall exponential preserves every coefficient component tangent to its normal. -/
theorem decompose_exp_eq_of_normal_eq_zero [LieModule R L M] [Module ℚ M]
    {w : SupportedRay d} {m : Λ →+ ℤ} {x : L} (hx : x ∈ H.raySubmodule w m)
    (hnil : IsNilpotent (LieModule.toEnd R L M x)) {q : Γ}
    (hq : m (ρ q) = 0) (a : M) :
    DirectSum.decompose 𝒜 (IsNilpotent.exp (LieModule.toEnd R L M x) a) q =
      DirectSum.decompose 𝒜 a q := by
  let f : M →ₗ[R] M := (𝒜 q).subtype.comp
    ((DirectSum.component R Γ (fun q => 𝒜 q) q).comp
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap)
  have hf_apply (b : M) : f b = (DirectSum.decompose 𝒜 b q : M) := rfl
  have hsem : Function.Semiconj f (LieModule.toEnd R L M x) (0 : Module.End R M) := fun b => by
    rw [hf_apply, LieModule.toEnd_apply_apply,
      H.decompose_lie_eq_zero_of_mem_ray_of_normal_eq_zero 𝒜 hx hq b]
    simp
  apply Subtype.ext
  simpa only [hf_apply, IsNilpotent.exp_zero, one_apply_eq_self] using
    Module.End.map_exp _ hnil IsNilpotent.zero f hsem a

/-- A nilpotent wall exponential has no off-diagonal component into a zero-direction piece. -/
theorem decompose_exp_eq_zero_of_direction_eq_zero [LieModule R L M] [Module ℚ M]
    {w : SupportedRay d} {m : Λ →+ ℤ} {x : L} (hx : x ∈ H.raySubmodule w m)
    (hnil : IsNilpotent (LieModule.toEnd R L M x)) {p q : Γ}
    {a : M} (ha : a ∈ 𝒜 p) (hpq : p ≠ q) (hq : ρ q = 0) :
    DirectSum.decompose 𝒜 (IsNilpotent.exp (LieModule.toEnd R L M x) a) q = 0 := by
  rw [H.decompose_exp_eq_of_normal_eq_zero 𝒜 hx hnil (by simp [hq])]
  exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 ha hpq)

end Components

private theorem log_mem_truncated_raySubmodule [DecidableEq Γ] [GradedLieAlgebra ℒ]
    [IsPositiveGrading d ℒ] [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
    {w : SupportedRay d} {m : Λ →+ ℤ}
    {g : d.completedBCHGroup (fun n => (ℒ n).restrictScalars ℚ)}
    (hg : g ∈ (H.restrictScalars ℚ).wallGroup d w m) (k : ℕ) :
    d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k
        (BCHGroup.log (L := d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k)
          (CompletedGroup.projection k g)) ∈ (H.truncated d k).raySubmodule w m := by
  obtain ⟨y, hy, hylog⟩ := exists_mem_raySubmodule_of_mem_wallGroup hg k
  rw [H.restrictScalars_raySubmodule, Submodule.restrictScalars_mem] at hy
  rw [← hylog, LieIdeal.mkQ_apply, PositiveDegrees.truncatedRestrictScalarsEquiv_mk]
  exact H.mkQ_mem_truncated_raySubmodule d k hy

section FilteredModule

variable [LieModule R L M] [Algebra ℚ R]
  [DecidableEq Γ] [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  (F : ℕ → Submodule R M) (hF : Antitone F) (hF0 : F 0 = ⊤)
  [IsFiltrationRaising d ℒ F]

/-- The coefficient quotient inherits rational scalars from the scalar ring. -/
private local instance quotientRatModule (k : ℕ) : Module ℚ (M ⧸ F (k + 1)) :=
  Module.compHom (M ⧸ F (k + 1)) (algebraMap ℚ R)

/-- Finite wall exponentials fix tangent homogeneous coefficients in every module quotient. -/
theorem truncatedExpLieAction_mk_eq_self_of_normal_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {k : ℕ} {x : d.truncatedLie ℒ k}
    (hx : x ∈ (H.truncated d k).raySubmodule w m)
    {p : Γ} {a : M} (ha : a ∈ 𝒜 p) (hm : m (ρ p) = 0) :
    d.truncatedExpLieAction ℒ F hF hF0 k x (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk a := by
  rw [← LinearEquiv.coe_toLinearMap, d.truncatedExpLieAction_toLinearMap]
  apply Module.End.exp_apply_of_apply_eq_zero _
    ⟨k + 1, d.truncatedLieAction_pow_eq_zero ℒ F hF hF0 k x⟩
  rw [H.truncated_raySubmodule] at hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  rw [LieHom.coe_toLinearMap, LieIdeal.mkQ_apply, PositiveDegrees.truncatedLieAction_mk,
    PositiveDegrees.quotientLieAction_mk,
    H.lie_eq_zero_of_mem_ray_of_normal_eq_zero 𝒜 hy ha hm]
  exact Submodule.Quotient.mk_zero _

variable [LieAlgebra ℚ L] [IsScalarTower ℚ R L]

/-- A completed wall-group element fixes the image of each tangent homogeneous coefficient in the
filtered-module completion. No separatedness assumption on `M` is needed. -/
theorem completedBCHAction_of_eq_self_of_normal_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ}
    {g : d.completedBCHGroup (fun n => (ℒ n).restrictScalars ℚ)}
    (hg : g ∈ (H.restrictScalars ℚ).wallGroup d w m)
    {p : Γ} {a : M} (ha : a ∈ 𝒜 p) (hm : m (ρ p) = 0) :
    d.completedBCHAction ℒ F hF hF0 g
        (ModuleTower.toLimQuotients (fun k => F (k + 1))
          (hF.comp_monotone (monotone_id.add_const 1)) a) =
      ModuleTower.toLimQuotients (fun k => F (k + 1))
        (hF.comp_monotone (monotone_id.add_const 1)) a := by
  let J : ℕ → Submodule R M := fun k => F (k + 1)
  let hJ : Antitone J := hF.comp_monotone (monotone_id.add_const 1)
  refine (ModuleTower.quotients J hJ).lim_ext fun k =>
    (ModuleTower.quotientsObjEquiv J hJ k).injective ?_
  rw [ModuleTower.limπ_apply, ModuleTower.limπ_apply,
    d.quotientsObjEquiv_coe_completedBCHAction, ModuleTower.coe_toLimQuotients_apply,
    ModuleTower.quotientsObjEquiv_quotientsπ]
  let gk : BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) :=
    CompletedGroup.projection k g
  exact (d.truncatedBCHAction_apply ℒ F hF hF0 k gk (Submodule.Quotient.mk a)).trans
    (H.truncatedExpLieAction_mk_eq_self_of_normal_eq_zero 𝒜 F hF hF0
      (H.log_mem_truncated_raySubmodule hg k) ha hm)

/-- Every completed wall-group element fixes the completion images of homogeneous coefficients of
zero geometric direction. -/
theorem completedBCHAction_of_eq_self_of_direction_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ}
    {g : d.completedBCHGroup (fun n => (ℒ n).restrictScalars ℚ)}
    (hg : g ∈ (H.restrictScalars ℚ).wallGroup d w m)
    {p : Γ} {a : M} (ha : a ∈ 𝒜 p) (hp : ρ p = 0) :
    d.completedBCHAction ℒ F hF hF0 g
        (ModuleTower.toLimQuotients (fun k => F (k + 1))
          (hF.comp_monotone (monotone_id.add_const 1)) a) =
      ModuleTower.toLimQuotients (fun k => F (k + 1))
        (hF.comp_monotone (monotone_id.add_const 1)) a :=
  H.completedBCHAction_of_eq_self_of_normal_eq_zero 𝒜 F hF hF0 hg ha (by simp [hp])

end FilteredModule

section FilteredAlgebra

variable {A : Type*} [Ring A] [Algebra R A] [LieRingModule L A] [LieModule R L A]
  (𝒜 : Γ → Submodule R A) [IsWallAnnihilating H 𝒜]
  [DecidableEq Γ] [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  (F : AlgFiltration A) [IsFiltrationRaising d ℒ (F.toSubmodule R)] [IsDerivationAction L A]

/-- Finite wall exponentials fix tangent homogeneous coefficients in every filtered-algebra
quotient, requiring only rational scalars on the coefficient algebra. -/
theorem algFiltration_truncatedExp_mk_eq_self_of_normal_eq_zero [Module ℚ A]
    {w : SupportedRay d} {m : Λ →+ ℤ} {k : ℕ} {x : d.truncatedLie ℒ k}
    (hx : x ∈ (H.truncated d k).raySubmodule w m)
    {p : Γ} {a : A} (ha : a ∈ 𝒜 p) (hm : m (ρ p) = 0) :
    F.truncatedExpLieAction d ℒ k x (Ideal.Quotient.mk (F.ideal (k + 1)) a) =
      Ideal.Quotient.mk (F.ideal (k + 1)) a := by
  rw [AlgFiltration.truncatedExpLieAction_apply]
  apply Module.End.exp_apply_of_apply_eq_zero _ (F.isNilpotent_truncatedLieAction d ℒ k x)
  rw [H.truncated_raySubmodule] at hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  rw [LieHom.coe_toLinearMap, LieIdeal.mkQ_apply, AlgFiltration.truncatedLieAction_mk,
    AlgFiltration.quotientLieAction_mk,
    H.lie_eq_zero_of_mem_ray_of_normal_eq_zero 𝒜 hy ha hm, map_zero]

variable [Algebra ℚ R] [Module ℚ A] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]

/-- A completed wall-group element acting by algebra automorphisms fixes the completion image of
every homogeneous coefficient tangent to its normal. -/
theorem completedBCHAction_toCompletion_eq_self_of_normal_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ}
    {g : d.completedBCHGroup (fun n => (ℒ n).restrictScalars ℚ)}
    (hg : g ∈ (H.restrictScalars ℚ).wallGroup d w m)
    {p : Γ} {a : A} (ha : a ∈ 𝒜 p) (hm : m (ρ p) = 0) :
    F.completedBCHAction d ℒ g (F.toCompletion a) = F.toCompletion a := by
  refine F.completion_ext fun k => ?_
  rw [AlgFiltration.projection_completedBCHAction, AlgFiltration.projection_toCompletion]
  let gk : BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) :=
    CompletedGroup.projection k g
  exact (F.truncatedBCHAction_apply d ℒ k gk (Ideal.Quotient.mk (F.ideal (k + 1)) a)).trans
    (H.algFiltration_truncatedExp_mk_eq_self_of_normal_eq_zero 𝒜 F
      (H.log_mem_truncated_raySubmodule hg k) ha hm)

/-- Every completed wall-group element acting by algebra automorphisms fixes the completion image
of every homogeneous coefficient of zero geometric direction. -/
theorem completedBCHAction_toCompletion_eq_self_of_direction_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ}
    {g : d.completedBCHGroup (fun n => (ℒ n).restrictScalars ℚ)}
    (hg : g ∈ (H.restrictScalars ℚ).wallGroup d w m)
    {p : Γ} {a : A} (ha : a ∈ 𝒜 p) (hp : ρ p = 0) :
    F.completedBCHAction d ℒ g (F.toCompletion a) = F.toCompletion a :=
  H.completedBCHAction_toCompletion_eq_self_of_normal_eq_zero 𝒜 F hg ha (by simp [hp])

end FilteredAlgebra

end DirectedWallSpaces

end TauCeti
