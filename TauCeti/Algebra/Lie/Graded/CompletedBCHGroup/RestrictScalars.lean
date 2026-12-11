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
Lie quotients and `TauCeti.CompletedGroup.congr` on the compatible families. Adapted from
`Mei/Algebra/Lie/BCH/RestrictScalars.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.PositiveDegrees

open CompletedGroup (projection)

variable {N R S : Type*} {L : Type u} [AddCommMonoid N] [DecidableEq N]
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

/-- Transport a BCH subgroup of the rational scalar restriction whose Lie subalgebra is cut out
by vanishing homogeneous components. Its image consists of the elements whose logarithm has the
same components vanishing in the original truncation. -/
theorem mem_map_bchSubgroup_truncatedBCHRestrictScalarsEquiv_iff (k : ℕ) {P : N → Prop}
    {K : LieSubalgebra ℚ (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k)}
    (hK : ∀ x, x ∈ K ↔ ∀ n, P n →
      (DirectSum.decompose (d.truncatedGrading (fun n => (ℒ n).restrictScalars ℚ) k) x n :
        d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) = 0)
    {a : BCHGroup (d.truncatedLie ℒ k)} :
    a ∈ K.bchSubgroup.map (d.truncatedBCHRestrictScalarsEquiv ℒ k).toMonoidHom ↔
      ∀ n, P n →
        (DirectSum.decompose (d.truncatedGrading ℒ k) (BCHGroup.log a) n : d.truncatedLie ℒ k) =
          0 := by
  let e := d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k
  rw [Subgroup.mem_map_equiv, LieSubalgebra.mem_bchSubgroup,
    log_truncatedBCHRestrictScalarsEquiv_symm, hK]
  refine forall₂_congr fun n _ => ?_
  rw [← map_eq_zero_iff e e.injective, d.truncatedRestrictScalarsEquiv_decompose ℒ k n,
    LieEquiv.apply_symm_apply]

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

/-- Scalar restriction identifies the towers of BCH groups at the same orders. -/
noncomputable def bchTowerRestrictScalarsIso : d.bchTower ℒᵣ ≅ d.bchTower ℒ :=
  NatIso.ofComponents (fun k => (d.truncatedBCHRestrictScalarsEquiv ℒ k.unop).toGrpIso)
    (by
      intro k l f
      apply GrpCat.ext
      intro x
      exact d.truncatedBCHRestrictScalarsEquiv_truncationMap ℒ (leOfHom f.unop) x)

/-- At each object the tower comparison is the canonical finite BCH equivalence. -/
@[simp]
theorem bchTowerRestrictScalarsIso_hom_app (k : ℕᵒᵖ) (x : BCHGroup (d.truncatedLie ℒᵣ k.unop)) :
    (d.bchTowerRestrictScalarsIso (R := R) ℒ).hom.app k x =
      d.truncatedBCHRestrictScalarsEquiv ℒ k.unop x := (rfl)

/-- At each object the inverse tower comparison is the inverse finite BCH equivalence. -/
@[simp]
theorem bchTowerRestrictScalarsIso_inv_app (k : ℕᵒᵖ) (x : BCHGroup (d.truncatedLie ℒ k.unop)) :
    (d.bchTowerRestrictScalarsIso (R := R) ℒ).inv.app k x =
      (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k.unop).symm x := (rfl)

/-- Scalar restriction preserves the completed BCH group. -/
noncomputable def completedBCHRestrictScalarsEquiv :
    d.completedBCHGroup ℒᵣ ≃* d.completedBCHGroup ℒ :=
  CompletedGroup.congr (d.bchTowerRestrictScalarsIso ℒ)

/-- The completed comparison acts on each projection by the finite BCH equivalence. -/
@[simp]
theorem projection_completedBCHRestrictScalarsEquiv (k : ℕ) (x : d.completedBCHGroup ℒᵣ) :
    projection k (d.completedBCHRestrictScalarsEquiv ℒ x) =
      d.truncatedBCHRestrictScalarsEquiv ℒ k (projection k x) := by
  exact (CompletedGroup.projection_congr (d.bchTowerRestrictScalarsIso (R := R) ℒ) k x).trans
    (d.bchTowerRestrictScalarsIso_hom_app ℒ (op k) (projection k x))

/-- The inverse completed comparison acts on each projection by the inverse finite
BCH equivalence. -/
@[simp]
theorem projection_completedBCHRestrictScalarsEquiv_symm (k : ℕ)
    (x : d.completedBCHGroup ℒ) :
    projection k ((d.completedBCHRestrictScalarsEquiv (R := R) ℒ).symm x) =
      (d.truncatedBCHRestrictScalarsEquiv (R := R) ℒ k).symm (projection k x) := by
  exact
    (CompletedGroup.projection_congr_symm (d.bchTowerRestrictScalarsIso (R := R) ℒ) k x).trans
      (d.bchTowerRestrictScalarsIso_inv_app (R := R) ℒ (op k) (projection k x))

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

end TauCeti.PositiveDegrees

namespace TauCeti.GradedLieHom

open CompletedGroup (projection)

variable {N M R S : Type*} {L L' : Type u} [AddCommMonoid N] [AddCommMonoid M]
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
