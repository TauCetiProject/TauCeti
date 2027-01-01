/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.Grading
public import TauCeti.Algebra.Lie.Current.Vacuum.VectorField
public import TauCeti.Algebra.Lie.UniversalEnveloping.Grading
public import TauCeti.LinearAlgebra.Eigenspace.Separation

/-!
# Natural creation-degree grading of affine vacuum modules

The internal negative-current Lie grading induces homogeneous pieces on its universal
enveloping algebra. The native vacuum PBW equivalence transports these pieces to the vacuum
module over a field.
Its degree-zero component is the vacuum line at every level, and its degree-one component consists
of the generating states `x₋₁|0⟩`. This intrinsic construction supplies the grading underlying
Popov's affine-vacuum argument in `VOA/Foundations/AffineLie.lean`, revision
faedf8eb9e3fe275d3ac09e645aac694e496e965. Fedor Popov supplied the formal source; Leonardo Rastelli
supplied informal mathematics.

Each degree piece lies in the eigenspace of the degree operator `L₀ = -t d/dt`
(`TauCeti.CurrentAlgebra.vacuumDegreeOperator`) with the same eigenvalue. In characteristic zero the
degree pieces are exactly these eigenspaces, and `L₀` has no other eigenvalues
(`TauCeti.CurrentAlgebra.vacuumDegreePiece_eq_eigenspace`,
`TauCeti.CurrentAlgebra.eigenspace_vacuumDegreeOperator_eq_bot`). Consequently every mode `xₙ`
maps degree `d` to degree `d - n`, and kills degree `d` when `d < n`.

## Main results

* `TauCeti.CurrentAlgebra.isInternal_vacuumDegreePiece`: the degree pieces decompose the vacuum
  module.
* `TauCeti.CurrentAlgebra.vacuumDegreePiece_zero_eq_span`: degree zero is the vacuum line.
* `TauCeti.CurrentAlgebra.mem_vacuumDegreePiece_one_iff`: degree one consists of the states
  `x₋₁|0⟩`.
* `TauCeti.CurrentAlgebra.vacuumTranslation_mem_vacuumDegreePiece`: the translation raises the
  degree by one.
* `TauCeti.CurrentAlgebra.vacuumCoordinateAction_homothety_of_mem_vacuumDegreePiece`: the coordinate
  change `t ↦ u t` acts on degree `d` by `u⁻ᵈ`.
* `TauCeti.CurrentAlgebra.vacuumDegreePiece_eq_eigenspace`: in characteristic zero, degree `n` is
  the `n`-eigenspace of `L₀`.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §2.4, for the grading of
  the vacuum module of an affine Kac--Moody algebra by `L₀`.
-/

public section
noncomputable section
open scoped LaurentSeries TensorProduct DirectSum
open LieAlgebra LieModule.Cohomology
namespace TauCeti.CurrentAlgebra

section Field

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

/-- Natural creation-degree pieces transported through the native vacuum PBW equivalence. -/
def vacuumDegreePiece (n : ℕ) : Submodule K (VacuumModule Φ hΦ hΦs a) :=
  (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (negativeDegreePiece Φ hΦ hΦs) n).map
    (vacuumPBWEquiv Φ hΦ hΦs a).toLinearMap

/-- The vacuum degree piece is the image of the enveloping-algebra homogeneous submodule. -/
theorem vacuumDegreePiece_def (n : ℕ) :
    vacuumDegreePiece Φ hΦ hΦs a n =
      (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule
        (negativeDegreePiece Φ hΦ hΦs) n).map (vacuumPBWEquiv Φ hΦ hΦs a).toLinearMap := (rfl)

/-- Vacuum membership is homogeneous membership of the inverse PBW image. -/
theorem mem_vacuumDegreePiece_iff (n : ℕ) (v : VacuumModule Φ hΦ hΦs a) :
    v ∈ vacuumDegreePiece Φ hΦ hΦs a n ↔
      (vacuumPBWEquiv Φ hΦ hΦs a).symm v ∈
        TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule
          (negativeDegreePiece Φ hΦ hΦs) n := by
  rw [vacuumDegreePiece_def]
  exact Submodule.mem_map_equiv _

/-- Every vacuum state has a unique finite decomposition by natural creation degree. -/
theorem isInternal_vacuumDegreePiece :
    DirectSum.IsInternal (vacuumDegreePiece Φ hΦ hΦs a) :=
  (TauCeti.UniversalEnvelopingAlgebra.isInternal_homogeneousSubmodule
    (negativeDegreePiece Φ hΦ hΦs)).map_linearEquiv (vacuumPBWEquiv Φ hΦ hΦs a)

/-- Degree zero in the affine vacuum module is precisely the vacuum line, at every level. -/
@[simp]
theorem vacuumDegreePiece_zero_eq_span :
    vacuumDegreePiece Φ hΦ hΦs a 0 = K ∙ vacuum Φ hΦ hΦs a := by
  rw [vacuumDegreePiece_def,
    TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_def,
    TauCeti.GradedAlgebra.wordSpan_zero_eq_span_one _ (fun _ ↦ Nat.zero_le _) (by
      rintro ⟨n, x, hx⟩ hn
      dsimp only at hn
      subst n
      have hx0 : x = 0 := by simpa only [negativeDegreePiece_zero, Submodule.mem_bot] using hx
      simp only [hx0, map_zero, Submodule.zero_mem]),
    Submodule.map_span, Set.image_singleton]
  simp only [LinearEquiv.coe_toLinearMap, vacuumPBWEquiv_one]

/-- A negative creation mode raises the degree of every homogeneous vacuum state. -/
theorem envelopingι_single_smul_mem_vacuumDegreePiece (n d : ℕ) (x : L)
    {v : VacuumModule Φ hΦ hΦs a} (hv : v ∈ vacuumDegreePiece Φ hΦ hΦs a d) :
    ofTwoCocycle.envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
      (HahnSeries.single (-(n : ℤ) - 1) (1 : K) ⊗ₜ[K] x) • v ∈
        vacuumDegreePiece Φ hΦ hΦs a (n + 1 + d) := by
  rw [mem_vacuumDegreePiece_iff] at hv ⊢
  have hx := TauCeti.UniversalEnvelopingAlgebra.ι_mem_homogeneousSubmodule
    (negativeDegreePiece Φ hΦ hΦs) (show negativeMode Φ hΦ hΦs n x ∈
      negativeDegreePiece Φ hΦ hΦs (n + 1) by
      rw [negativeDegreePiece_succ, mem_negativeModePiece_iff]
      exact ⟨x, rfl⟩)
  have hm := SetLike.mul_mem_graded hx hv
  have haction := vacuumPBWEquiv_ι_negativeMode_mul Φ hΦ hΦs a n x
    ((vacuumPBWEquiv Φ hΦ hΦs a).symm v)
  rw [LinearEquiv.apply_symm_apply] at haction
  rw [← haction, LinearEquiv.symm_apply_apply]
  exact hm

/-- Each actual negative-current creation state has its prescribed natural degree. -/
theorem envelopingι_single_smul_vacuum_mem_vacuumDegreePiece (n : ℕ) (x : L) :
    ofTwoCocycle.envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
      (HahnSeries.single (-(n : ℤ) - 1) (1 : K) ⊗ₜ[K] x) • vacuum Φ hΦ hΦs a ∈
        vacuumDegreePiece Φ hΦ hΦs a (n + 1) := by
  have hv : vacuum Φ hΦ hΦs a ∈ vacuumDegreePiece Φ hΦ hΦs a 0 := by
    rw [vacuumDegreePiece_zero_eq_span]
    exact Submodule.mem_span_singleton_self _
  simpa only [add_zero] using
    envelopingι_single_smul_mem_vacuumDegreePiece Φ hΦ hΦs a n 0 x hv

/-- Creation-degree induction: a family of submodules contains every degree piece if it
contains the vacuum and is preserved by each negative creation mode on homogeneous states. -/
theorem vacuumDegreePiece_induction (S : ℕ → Submodule K (VacuumModule Φ hΦ hΦs a))
    (hzero : vacuum Φ hΦ hΦs a ∈ S 0)
    (hstep : ∀ (n d : ℕ) (x : L) (v : VacuumModule Φ hΦ hΦs a),
      v ∈ vacuumDegreePiece Φ hΦ hΦs a d → v ∈ S d →
      ofTwoCocycle.envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
        (HahnSeries.single (-(n : ℤ) - 1) (1 : K) ⊗ₜ[K] x) • v ∈ S (n + 1 + d))
    (d : ℕ) : vacuumDegreePiece Φ hΦ hΦs a d ≤ S d := by
  rw [vacuumDegreePiece_def, Submodule.map_le_iff_le_comap,
    TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff]
  intro l hl
  have hword (l : List (Σ n, negativeDegreePiece Φ hΦ hΦs n)) :
      vacuumPBWEquiv Φ hΦ hΦs a
        ((l.map (fun z ↦ _root_.UniversalEnvelopingAlgebra.ι K
          (z.2 : negativeLieSubalgebra Φ hΦ hΦs))).prod) ∈ S (l.map Sigma.fst).sum := by
    induction l with
    | nil => simpa only [List.map_nil, List.prod_nil, List.sum_nil,
        vacuumPBWEquiv_one] using hzero
    | cons z l ih =>
      rcases z with ⟨k, z⟩
      cases k with
      | zero =>
        have hz : (z : negativeLieSubalgebra Φ hΦ hΦs) = 0 := by
          simpa only [negativeDegreePiece_zero, Submodule.mem_bot] using z.property
        simp only [List.map_cons, List.prod_cons, hz, map_zero, zero_mul]
        exact (S _).zero_mem
      | succ n =>
        have hz : (z : negativeLieSubalgebra Φ hΦ hΦs) ∈
            negativeModePiece Φ hΦ hΦs n :=
          (le_of_eq (negativeDegreePiece_succ Φ hΦ hΦs n)) z.property
        obtain ⟨x, hx⟩ := (mem_negativeModePiece_iff Φ hΦ hΦs n _).mp hz
        have htail : vacuumPBWEquiv Φ hΦ hΦs a
            ((l.map (fun z ↦ _root_.UniversalEnvelopingAlgebra.ι K
              (z.2 : negativeLieSubalgebra Φ hΦ hΦs))).prod) ∈
            vacuumDegreePiece Φ hΦ hΦs a (l.map Sigma.fst).sum := by
          rw [vacuumDegreePiece_def]
          apply Submodule.mem_map_of_mem
          exact TauCeti.UniversalEnvelopingAlgebra.prod_mem_homogeneousSubmodule
            (negativeDegreePiece Φ hΦ hΦs) l
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        rw [← hx, vacuumPBWEquiv_ι_negativeMode_mul]
        exact hstep n _ x _ htail ih
  simpa only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, hl] using hword l

/-- The translation operator raises the degree of every homogeneous vacuum state by one, at every
level and in every characteristic. -/
theorem vacuumTranslation_mem_vacuumDegreePiece {d : ℕ} {v : VacuumModule Φ hΦ hΦs a}
    (hv : v ∈ vacuumDegreePiece Φ hΦ hΦs a d) :
    vacuumTranslation Φ hΦ hΦs a v ∈ vacuumDegreePiece Φ hΦ hΦs a (d + 1) := by
  refine vacuumDegreePiece_induction Φ hΦ hΦs a
    (fun d ↦ (vacuumDegreePiece Φ hΦ hΦs a (d + 1)).comap (vacuumTranslation Φ hΦ hΦs a)) ?_
    (fun n d x v hv ih ↦ ?_) d hv
  · simp
  · have hx (k e : ℕ) {w : VacuumModule Φ hΦ hΦs a} (hw : w ∈ vacuumDegreePiece Φ hΦ hΦs a e) :=
      envelopingι_single_smul_mem_vacuumDegreePiece Φ hΦ hΦs a k e x hw
    have hT := vacuumTranslation_ncoeff_currentField_apply (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
      (a := a) x (-(n : ℤ) - 1) v
    simp only [ncoeff_currentField, envelopingAction_apply] at hT
    rw [Submodule.mem_comap, hT]
    refine sub_mem (add_assoc (n + 1) d 1 ▸ hx n (d + 1) ih) (Submodule.smul_mem _ _ ?_)
    have h := hx (n + 1) d hv
    rwa [show -((n + 1 : ℕ) : ℤ) - 1 = -n - 1 - 1 by push_cast; ring,
      add_right_comm (n + 1) 1 d] at h

/-- **Homotheties on the degree pieces.** The coordinate change `t ↦ u t` multiplies the states of
degree `d` by `u⁻ᵈ`, at every level. -/
theorem vacuumCoordinateAction_homothety_of_mem_vacuumDegreePiece (u : Kˣ) {d : ℕ}
    {v : VacuumModule Φ hΦ hΦs a} (hv : v ∈ vacuumDegreePiece Φ hΦ hΦs a d) :
    vacuumCoordinateAction Φ hΦ hΦs a (FormalCoordinate.homothety u).substAlgEquiv v =
      (u : K) ^ (-d : ℤ) • v := by
  let D := vacuumCoordinateAction Φ hΦ hΦs a (FormalCoordinate.homothety u).substAlgEquiv
  refine Module.End.mem_eigenspace_iff.1 <| vacuumDegreePiece_induction Φ hΦ hΦs a
    (fun d ↦ Module.End.eigenspace D.toLinearMap ((u : K) ^ (-d : ℤ))) ?_ (fun n d x v _ hv ↦ ?_)
    d hv
  · simp [D]
  · rw [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap] at hv ⊢
    rw [vacuumCoordinateAction_smul, hv, coordinateEnvelopingAut_homothety_envelopingι,
      smul_assoc, smul_comm (ofTwoCocycle.envelopingι _ a _), smul_smul, ← zpow_add₀ u.ne_zero]
    congr 2
    push_cast
    ring

/-- Degree one in the affine vacuum module consists of the generating states `x₋₁|0⟩`, at every
level. -/
theorem mem_vacuumDegreePiece_one_iff (v : VacuumModule Φ hΦ hΦs a) :
    v ∈ vacuumDegreePiece Φ hΦ hΦs a 1 ↔
      ∃ x : L, ofTwoCocycle.envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
        (HahnSeries.single (-1) (1 : K) ⊗ₜ[K] x) • vacuum Φ hΦ hΦs a = v := by
  rw [vacuumDegreePiece_def, TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_one_eq_map _
    (negativeDegreePiece_zero Φ hΦ hΦs), ← zero_add 1, negativeDegreePiece_succ]
  have h (x : L) : vacuumPBWEquiv Φ hΦ hΦs a
      (_root_.UniversalEnvelopingAlgebra.ι K (negativeMode Φ hΦ hΦs 0 x)) =
        ofTwoCocycle.envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
          (HahnSeries.single (-1) (1 : K) ⊗ₜ[K] x) • vacuum Φ hΦ hΦs a := by
    rw [vacuumPBWEquiv_apply, negativeMode_apply, negativeEnvelopingHom_ι_negativeSingle]
    simp
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_negativeModePiece_iff Φ hΦ hΦs 0 z).mp hz
    exact ⟨x, (h x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨negativeMode Φ hΦ hΦs 0 x,
      (mem_negativeModePiece_iff Φ hΦ hΦs 0 _).mpr ⟨x, rfl⟩, rfl⟩, h x⟩

local notation "J" => currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

/-- A word of creation modes raises the eigenvalue of `L₀` by its total degree. -/
private theorem negativeEnvelopingHom_prod_smul_mem_eigenspace
    (l : List (Σ i, negativeDegreePiece Φ hΦ hΦs i)) {μ : K} {v : VacuumModule Φ hΦ hΦs a}
    (hv : v ∈ (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace μ) :
    negativeEnvelopingHom Φ hΦ hΦs a
        (l.map fun z ↦ _root_.UniversalEnvelopingAlgebra.ι K (z.2 : _)).prod • v ∈
      (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace (μ + ((l.map Sigma.fst).sum : K)) := by
  induction l with
  | nil => simpa using hv
  | cons z l ih =>
    obtain ⟨i, y, hy⟩ := z
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, mul_smul]
    cases i with
    | zero =>
      have hy0 : y = 0 := by
        simpa only [negativeDegreePiece_zero, Submodule.mem_bot] using hy
      simp only [hy0, map_zero, zero_smul, Submodule.zero_mem]
    | succ n =>
      rw [negativeDegreePiece_succ, mem_negativeModePiece_iff] at hy
      obtain ⟨x, rfl⟩ := hy
      have h := ncoeff_currentField_apply_mem_eigenspace_vacuumDegreeOperator x (-(n : ℤ) - 1) ih
      rw [ncoeff_currentField, envelopingAction_apply] at h
      rw [negativeMode_apply, negativeEnvelopingHom_ι_negativeSingle]
      convert h using 2
      push_cast
      ring

/-- Each degree piece lies in the eigenspace of the degree operator `L₀` with the same eigenvalue,
at every level. -/
theorem vacuumDegreePiece_le_eigenspace (n : ℕ) :
    vacuumDegreePiece Φ hΦ hΦs a n ≤ (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace (n : K) := by
  rw [vacuumDegreePiece_def, Submodule.map_le_iff_le_comap,
    TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff]
  intro l hl
  have h := negativeEnvelopingHom_prod_smul_mem_eigenspace Φ hΦ hΦs a l
    (vacuum_mem_eigenspace_vacuumDegreeOperator (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a))
  rw [zero_add, hl] at h
  simpa using h

/-- An eigenvalue of the degree operator `L₀` on the vacuum module is the image of a natural number,
at every level. -/
theorem eigenspace_vacuumDegreeOperator_eq_bot {μ : K} (hμ : ∀ n : ℕ, (n : K) ≠ μ) :
    (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace μ = ⊥ := by
  refine disjoint_top.mp (((vacuumDegreeOperator Φ hΦ hΦs a).eigenspaces_iSupIndep μ).mono_right ?_)
  rw [← (isInternal_vacuumDegreePiece Φ hΦ hΦs a).submodule_iSup_eq_top]
  exact iSup_le fun n ↦ (vacuumDegreePiece_le_eigenspace Φ hΦ hΦs a n).trans
    (le_iSup₂_of_le (n : K) (hμ n) le_rfl)

variable [CharZero K]

/-- In characteristic zero, the degree `n` piece of the vacuum module is the `n`-eigenspace of the
degree operator `L₀`, at every level. -/
theorem vacuumDegreePiece_eq_eigenspace (n : ℕ) :
    vacuumDegreePiece Φ hΦ hΦs a n = (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace (n : K) :=
  ((vacuumDegreeOperator Φ hΦ hΦs a).genEigenspace_eq_of_iSup_eq_top (n := 1)
    (vacuumDegreePiece_le_eigenspace Φ hΦ hΦs a)
    (isInternal_vacuumDegreePiece Φ hΦ hΦs a).submodule_iSup_eq_top Nat.cast_injective n).symm

/-- In characteristic zero, the degree operator `L₀` has no eigenvectors with negative integer
eigenvalue, at every level. -/
theorem eigenspace_vacuumDegreeOperator_intCast_eq_bot {m : ℤ} (hm : m < 0) :
    (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace (m : K) = ⊥ :=
  eigenspace_vacuumDegreeOperator_eq_bot Φ hΦ hΦs a fun n hn ↦ by
    have := Int.cast_injective (α := K) ((Int.cast_natCast n).trans hn)
    omega

end Field

end TauCeti.CurrentAlgebra
