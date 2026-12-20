/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Algebra.Lie.Graded.RestrictScalars

/-!
# Scalar restriction of completed BCH groups

Scalar restriction preserves the completed BCH group of a positively graded Lie algebra.
At every cutoff the comparison sends the BCH exponential of a Lie quotient class to the
exponential of the class of the same representative in the original quotient. These comparisons
form an isomorphism of towers. They identify the degree filtrations and commute with maps
induced by graded Lie homomorphisms, including maps whose source and target cutoffs differ.

The construction uses `TauCeti.PositiveDegrees.truncatedRestrictScalarsEquiv` on the finite
Lie quotients and `TauCeti.CompletedGroup.congr` on the compatible families. It preserves
finite support at every cutoff, commutes with ordered products, and composes along scalar
towers. The original comparison follows `Mei/Algebra/Lie/BCH/RestrictScalars.lean` at
`b8e87a259d4a511370e5f8365cc9bc604614d979`. The finite-support and tower results follow
`Mei/Algebra/Lie/Graded/CompletedBCHGroup/RestrictScalars.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei) at
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
-/

public section

namespace TauCeti.PositiveDegrees

open CompletedGroup (projection)

variable {N R S L : Type*} [AddCommMonoid N] [DecidableEq N]
  [CommRing R] [CommRing S] [SMul R S] [SMul ℚ R] [SMul ℚ S]
  [LieRing L] [LieAlgebra S L] [LieAlgebra R L] [LieAlgebra ℚ L]
  [IsScalarTower R S L] [IsScalarTower ℚ R L] [IsScalarTower ℚ S L]
  (d : PositiveDegrees N) (ℒ : N → Submodule S L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

local notation "ℒᵣ" => (fun n => Submodule.restrictScalars R (ℒ n))

/-- Scalar restriction identifies the BCH groups at each cutoff via the Lie quotient
comparison. -/
noncomputable def truncatedBCHRestrictScalarsEquiv (k : ℕ) :
    BCHGroup (d.truncatedLie ℒᵣ k) ≃* BCHGroup (d.truncatedLie ℒ k) := by
  let e := d.truncatedRestrictScalarsEquiv (R := R) ℒ k
  have h : ⇑e.toLieHom.toRatLieHom = ⇑e.toLieHom := funext e.toLieHom.toRatLieHom_apply
  refine BCHGroup.mapEquiv (LieEquiv.ofBijective e.toLieHom.toRatLieHom ?_)
  rw [h]
  exact e.bijective

/-- The logarithm of the finite comparison is the Lie quotient comparison. -/
@[simp]
theorem log_truncatedBCHRestrictScalarsEquiv (k : ℕ) (x : BCHGroup (d.truncatedLie ℒᵣ k)) :
    BCHGroup.log (d.truncatedBCHRestrictScalarsEquiv ℒ k x) =
      d.truncatedRestrictScalarsEquiv (R := R) ℒ k (BCHGroup.log x) := by
  simp [truncatedBCHRestrictScalarsEquiv, LieEquiv.ofBijective]

/-- The finite comparison preserves exponentials via the Lie quotient comparison. -/
@[simp]
theorem truncatedBCHRestrictScalarsEquiv_exp (k : ℕ) (x : d.truncatedLie ℒᵣ k) :
    d.truncatedBCHRestrictScalarsEquiv ℒ k (BCHGroup.exp x) =
      BCHGroup.exp (d.truncatedRestrictScalarsEquiv (R := R) ℒ k x) := by
  apply BCHGroup.log.injective
  simp

/-- The logarithm of the inverse finite comparison uses the inverse Lie quotient comparison. -/
@[simp]
theorem log_truncatedBCHRestrictScalarsEquiv_symm (k : ℕ) (x : BCHGroup (d.truncatedLie ℒ k)) :
    BCHGroup.log ((d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).symm x) =
      (d.truncatedRestrictScalarsEquiv (R := R) ℒ k).symm (BCHGroup.log x) := by
  apply (d.truncatedRestrictScalarsEquiv (R := R) ℒ k).injective
  simpa only [LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] using
    (d.log_truncatedBCHRestrictScalarsEquiv ℒ k
      ((d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).symm x)).symm

/-- The inverse finite comparison preserves exponentials via the inverse Lie quotient comparison. -/
@[simp]
theorem truncatedBCHRestrictScalarsEquiv_symm_exp (k : ℕ) (x : d.truncatedLie ℒ k) :
    (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).symm (BCHGroup.exp x) =
      BCHGroup.exp ((d.truncatedRestrictScalarsEquiv (R := R) ℒ k).symm x) := by
  apply BCHGroup.log.injective
  simp

/-- Scalar restriction commutes with the transitions between finite BCH groups. -/
theorem truncatedBCHRestrictScalarsEquiv_truncationMap {k l : ℕ} (h : k ≤ l)
    (x : BCHGroup (d.truncatedLie ℒᵣ l)) :
    d.truncatedBCHRestrictScalarsEquiv ℒ k (BCHGroup.truncationMap d ℒᵣ h x) =
      BCHGroup.truncationMap d ℒ h (d.truncatedBCHRestrictScalarsEquiv ℒ l x) := by
  apply BCHGroup.log.injective
  simpa only [log_truncatedBCHRestrictScalarsEquiv, BCHGroup.log_truncationMap,
    LieHom.comp_apply, LieEquiv.coe_toLieHom, LieHom.restrictScalars_apply] using
    LieHom.congr_fun (d.truncatedRestrictScalarsEquiv_comp_truncationMap (R := R) ℒ h)
      (BCHGroup.log x)

/-- Restriction of scalars commutes with the transition maps of the BCH tower. -/
theorem isCompatible_truncatedBCHRestrictScalarsEquiv :
    CompletedGroup.IsCompatible (d.bchTower ℒᵣ) (d.bchTower ℒ) OrderHom.id
      (fun k => (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).toMonoidHom) :=
  isCompatible_bchTower_iff.2 fun _ _ h x =>
    (d.truncatedBCHRestrictScalarsEquiv_truncationMap ℒ h x).symm

/-- Scalar restriction preserves the completed BCH group. -/
noncomputable def completedBCHRestrictScalarsEquiv :
    d.completedBCHGroup ℒᵣ ≃* d.completedBCHGroup ℒ :=
  CompletedGroup.congr (d.truncatedBCHRestrictScalarsEquiv ℒ)
    (d.isCompatible_truncatedBCHRestrictScalarsEquiv ℒ)

/-- The completed comparison acts on each projection by the finite BCH equivalence. -/
@[simp]
theorem projection_completedBCHRestrictScalarsEquiv (k : ℕ) (x : d.completedBCHGroup ℒᵣ) :
    projection k (d.completedBCHRestrictScalarsEquiv ℒ x) =
      d.truncatedBCHRestrictScalarsEquiv ℒ k (projection k x) := by
  exact CompletedGroup.projection_congr _ _ k x

/-- The inverse completed comparison acts on each projection by the inverse finite
BCH equivalence. -/
@[simp]
theorem projection_completedBCHRestrictScalarsEquiv_symm (k : ℕ)
    (x : d.completedBCHGroup ℒ) :
    projection k ((d.completedBCHRestrictScalarsEquiv (R := R) ℒ).symm x) =
      (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).symm (projection k x) := by
  exact CompletedGroup.projection_congr_symm _ _ k x

/-- At each cutoff, the logarithm of the completed comparison is the original Lie quotient
comparison. -/
theorem log_projection_completedBCHRestrictScalarsEquiv (k : ℕ) (x : d.completedBCHGroup ℒᵣ) :
    BCHGroup.log (projection k (d.completedBCHRestrictScalarsEquiv ℒ x)) =
      d.truncatedRestrictScalarsEquiv (R := R) ℒ k (BCHGroup.log (projection k x)) :=
  (congrArg (BCHGroup.log : BCHGroup (d.truncatedLie ℒ k) ≃ _)
    (d.projection_completedBCHRestrictScalarsEquiv ℒ k x)).trans
      (d.log_truncatedBCHRestrictScalarsEquiv ℒ k (projection k x))

/-- The completed comparison preserves and reflects membership in every filtration term. -/
@[simp]
theorem completedBCHRestrictScalarsEquiv_mem_degreeFiltration_iff (a : ℕ)
    (x : d.completedBCHGroup ℒᵣ) :
    d.completedBCHRestrictScalarsEquiv ℒ x ∈ CompletedGroup.degreeFiltration (d.bchTower ℒ) a ↔
      x ∈ CompletedGroup.degreeFiltration (d.bchTower ℒᵣ) a := by
  cases a with
  | zero => simp
  | succ k =>
    rw [CompletedGroup.degreeFiltration_succ, CompletedGroup.degreeFiltration_succ,
      MonoidHom.mem_ker, MonoidHom.mem_ker, projection_completedBCHRestrictScalarsEquiv]
    exact (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).injective.eq_iff' (map_one _)

/-- The completed comparison preserves and reflects triviality at every finite cutoff. -/
@[simp↓]
theorem projection_completedBCHRestrictScalarsEquiv_eq_one_iff (k : ℕ)
    (x : d.completedBCHGroup ℒᵣ) :
    projection k (d.completedBCHRestrictScalarsEquiv ℒ x) = 1 ↔ projection k x = 1 := by
  rw [projection_completedBCHRestrictScalarsEquiv]
  exact (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).injective.eq_iff' (map_one _)

/-- Scalar restriction preserves families with finite support at every cutoff. -/
theorem hasFiniteSupport_completedBCHRestrictScalarsEquiv {ι : Type*}
    (x : ι → d.completedBCHGroup ℒᵣ) (hx : CompletedGroup.HasFiniteSupport x) :
    CompletedGroup.HasFiniteSupport
      (fun i => d.completedBCHRestrictScalarsEquiv (R := R) ℒ (x i)) := by
  -- The completed equivalence is defined by CompletedGroup.congr on the truncations.
  exact hx.congr (G := d.bchTower ℒ) (d.truncatedBCHRestrictScalarsEquiv ℒ)
    (d.isCompatible_truncatedBCHRestrictScalarsEquiv ℒ)

/-- Scalar restriction commutes with ordered products that converge at every cutoff. -/
@[simp]
theorem completedBCHRestrictScalarsEquiv_orderedProd {ι : Type*} [LinearOrder ι]
    (x : ι → d.completedBCHGroup ℒᵣ) (hx : CompletedGroup.HasFiniteSupport x) :
    d.completedBCHRestrictScalarsEquiv (R := R) ℒ (CompletedGroup.orderedProd x hx) =
      CompletedGroup.orderedProd
        (fun i => d.completedBCHRestrictScalarsEquiv (R := R) ℒ (x i))
        (d.hasFiniteSupport_completedBCHRestrictScalarsEquiv ℒ x hx) := by
  -- Unfold the completed equivalence to use naturality of ordered products under congr.
  exact CompletedGroup.congr_orderedProd (F := d.bchTower ℒᵣ) (G := d.bchTower ℒ)
    (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ)
    (d.isCompatible_truncatedBCHRestrictScalarsEquiv (R := R) ℒ) x hx

section Trans

variable {T : Type*} [CommRing T] [SMul R T] [SMul T S] [SMul ℚ T]
  [LieAlgebra T L] [IsScalarTower R T L] [IsScalarTower T S L] [IsScalarTower ℚ T L]

local notation "ℒₜ" => (fun n => Submodule.restrictScalars T (ℒ n))
local notation "ℒₜᵣ" => (fun n => Submodule.restrictScalars R (Submodule.restrictScalars T (ℒ n)))

/-- Scalar restriction along a tower identifies the finite BCH groups of the iterated and direct
restricted gradings. -/
noncomputable def truncatedBCHRestrictScalarsTransEquiv (k : ℕ) :
    BCHGroup (d.truncatedLie ℒₜᵣ k) ≃* BCHGroup (d.truncatedLie ℒᵣ k) :=
  (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒₜ k).trans
    ((d.truncatedBCHRestrictScalarsEquiv (R := T) ℒ k).trans
      (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).symm)

/-- The truncated tower comparison composes iterated and direct scalar restrictions. -/
theorem truncatedBCHRestrictScalarsTransEquiv_apply (k : ℕ)
    (x : BCHGroup (d.truncatedLie ℒₜᵣ k)) :
    d.truncatedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ k x =
      (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).symm
        (d.truncatedBCHRestrictScalarsEquiv (R := T) ℒ k
          (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒₜ k x)) := (rfl)

/-- The inverse truncated tower comparison passes from direct to iterated scalar restriction. -/
theorem truncatedBCHRestrictScalarsTransEquiv_symm_apply (k : ℕ)
    (x : BCHGroup (d.truncatedLie ℒᵣ k)) :
    (d.truncatedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ k).symm x =
      (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒₜ k).symm
        ((d.truncatedBCHRestrictScalarsEquiv (R := T) ℒ k).symm
          (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k x)) := (rfl)

/-- Scalar restriction along a tower identifies the completed BCH groups of the iterated and
direct restricted gradings. -/
noncomputable def completedBCHRestrictScalarsTransEquiv :
    d.completedBCHGroup ℒₜᵣ ≃* d.completedBCHGroup ℒᵣ :=
  CompletedGroup.congr (d.truncatedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ)
    (isCompatible_bchTower_iff.2 fun k l h x => by
      -- Forgetting the equivalence to a monoid homomorphism preserves its action.
      change BCHGroup.truncationMap d ℒᵣ h
          (d.truncatedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ l x) =
        d.truncatedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ k
          (BCHGroup.truncationMap d ℒₜᵣ h x)
      apply (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).injective
      rw [truncatedBCHRestrictScalarsTransEquiv_apply,
        d.truncatedBCHRestrictScalarsTransEquiv_apply (R := R) (T := T) ℒ l x,
        d.truncatedBCHRestrictScalarsEquiv_truncationMap (R := R) ℒ h,
        MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
        d.truncatedBCHRestrictScalarsEquiv_truncationMap (R := R) ℒₜ h x,
        d.truncatedBCHRestrictScalarsEquiv_truncationMap (R := T) ℒ h])

/-- Projecting the completed tower comparison to order `k` gives the truncated tower comparison. -/
@[simp↓]
theorem projection_completedBCHRestrictScalarsTransEquiv (k : ℕ)
    (x : d.completedBCHGroup ℒₜᵣ) :
    projection k (d.completedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ x) =
      d.truncatedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ k (projection k x) := by
  exact CompletedGroup.projection_congr _ _ k x

/-- Projecting the inverse completed tower comparison gives the inverse truncated comparison. -/
@[simp↓]
theorem projection_completedBCHRestrictScalarsTransEquiv_symm (k : ℕ)
    (x : d.completedBCHGroup ℒᵣ) :
    projection k ((d.completedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ).symm x) =
      (d.truncatedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ k).symm (projection k x) := by
  exact CompletedGroup.projection_congr_symm _ _ k x

/-- The completed tower comparison composes iterated and direct scalar restrictions. -/
theorem completedBCHRestrictScalarsTransEquiv_apply (x : d.completedBCHGroup ℒₜᵣ) :
    d.completedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ x =
      (d.completedBCHRestrictScalarsEquiv (R := R) ℒ).symm
        (d.completedBCHRestrictScalarsEquiv (R := T) ℒ
          (d.completedBCHRestrictScalarsEquiv (R := R) ℒₜ x)) := by
  apply CompletedGroup.ext
  intro k
  simp only [projection_completedBCHRestrictScalarsTransEquiv,
    projection_completedBCHRestrictScalarsEquiv_symm,
    projection_completedBCHRestrictScalarsEquiv]
  exact d.truncatedBCHRestrictScalarsTransEquiv_apply (R := R) (T := T) ℒ k (projection k x)

/-- The inverse completed tower comparison passes from direct to iterated scalar restriction. -/
theorem completedBCHRestrictScalarsTransEquiv_symm_apply (x : d.completedBCHGroup ℒᵣ) :
    (d.completedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ).symm x =
      (d.completedBCHRestrictScalarsEquiv (R := R) ℒₜ).symm
        ((d.completedBCHRestrictScalarsEquiv (R := T) ℒ).symm
          (d.completedBCHRestrictScalarsEquiv (R := R) ℒ x)) := by
  apply CompletedGroup.ext
  intro k
  simp only [projection_completedBCHRestrictScalarsTransEquiv_symm,
    projection_completedBCHRestrictScalarsEquiv_symm, projection_completedBCHRestrictScalarsEquiv]
  exact d.truncatedBCHRestrictScalarsTransEquiv_symm_apply (R := R) (T := T) ℒ k (projection k x)

/-- The completed tower comparison preserves and reflects triviality at every finite cutoff. -/
@[simp↓]
theorem projection_completedBCHRestrictScalarsTransEquiv_eq_one_iff (k : ℕ)
    (x : d.completedBCHGroup ℒₜᵣ) :
    projection k (d.completedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ x) = 1 ↔
      projection k x = 1 := by
  rw [projection_completedBCHRestrictScalarsTransEquiv]
  exact (d.truncatedBCHRestrictScalarsTransEquiv (R := R) (T := T) ℒ k).injective.eq_iff'
    (map_one _)

end Trans

end TauCeti.PositiveDegrees

namespace TauCeti.GradedLieHom

open CompletedGroup (projection)

variable {N M R S L L' : Type*} [AddCommMonoid N] [AddCommMonoid M]
  [DecidableEq N] [DecidableEq M] [CommRing R] [CommRing S] [SMul R S] [SMul ℚ R] [SMul ℚ S]
  [LieRing L] [LieAlgebra S L] [LieAlgebra R L] [LieAlgebra ℚ L]
  [IsScalarTower R S L] [IsScalarTower ℚ R L] [IsScalarTower ℚ S L]
  [LieRing L'] [LieAlgebra S L'] [LieAlgebra R L'] [LieAlgebra ℚ L']
  [IsScalarTower R S L'] [IsScalarTower ℚ R L'] [IsScalarTower ℚ S L']
  {d : PositiveDegrees N} {e : PositiveDegrees M} {T : PositiveDegreeMap d e}
  {ℒ : N → Submodule S L} {ℳ : M → Submodule S L'} [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading e ℳ]

/-- The comparison of completed BCH groups commutes with the map of any graded Lie
homomorphism, at its original cutoff modulus. -/
theorem completedMap_restrictScalars (f : GradedLieHom T ℒ ℳ) :
    (e.completedBCHRestrictScalarsEquiv (R := R) ℳ).toMonoidHom.comp
        (f.restrictScalars R).completedMap =
      f.completedMap.comp (d.completedBCHRestrictScalarsEquiv (R := R) ℒ).toMonoidHom := by
  ext x : 1
  apply CompletedGroup.ext
  intro k
  apply BCHGroup.log.injective
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have htarget := (e.log_projection_completedBCHRestrictScalarsEquiv ℳ k
    ((f.restrictScalars R).completedMap x)).trans
      (congrArg (e.truncatedRestrictScalarsEquiv (R := R) ℳ k)
        ((f.restrictScalars R).log_projection_completedMap k x))
  have hsource := (f.log_projection_completedMap k (d.completedBCHRestrictScalarsEquiv ℒ x)).trans
    (congrArg (f.truncatedMap k le_rfl)
      (d.log_projection_completedBCHRestrictScalarsEquiv ℒ (T.modulus k) x))
  have hquot := (LieHom.congr_fun (f.truncatedMap_restrictScalars (R := R) k le_rfl)
    (BCHGroup.log (projection (T.modulus k) x))).trans (LieHom.restrictScalars_apply _ _)
  exact htarget.trans (hquot.trans hsource.symm)

end TauCeti.GradedLieHom
