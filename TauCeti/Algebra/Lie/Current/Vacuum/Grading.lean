/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.Grading
public import TauCeti.Algebra.Lie.Current.Vacuum.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Grading

/-!
# Natural creation-degree grading of affine vacuum modules

The internal negative-current Lie grading induces homogeneous pieces on its universal
enveloping algebra. The native vacuum PBW equivalence transports these pieces to the vacuum
module over a field.
Its degree-zero component is the vacuum line at every level. This intrinsic construction supplies
the grading underlying Popov's affine-vacuum argument in `VOA/Foundations/AffineLie.lean`,
revision faedf8eb9e3fe275d3ac09e645aac694e496e965. Fedor Popov supplied the formal source;
Leonardo Rastelli supplied informal mathematics. No eigenspace-recognition claim is made here.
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
    TauCeti.GradedAlgebra.wordSpan_zero_eq_span_one _ _ _ (by
      rintro ⟨n, x, hx⟩ hn
      dsimp only at hn
      subst n
      have hx0 : x = 0 := by simpa only [negativeDegreePiece_zero, Submodule.mem_bot] using hx
      simp only [hx0, map_zero]),
    Submodule.map_span, Set.image_singleton]
  simp only [LinearEquiv.coe_toLinearMap, vacuumPBWEquiv_one]

/-- PBW left multiplication by a negative mode is the actual enveloping-current action. -/
theorem vacuumPBWEquiv_ι_negativeMode_mul (n : ℕ) (x : L)
    (u : _root_.UniversalEnvelopingAlgebra K (negativeLieSubalgebra Φ hΦ hΦs)) :
    vacuumPBWEquiv Φ hΦ hΦs a
      (_root_.UniversalEnvelopingAlgebra.ι K (negativeMode Φ hΦ hΦs n x) * u) =
      ofTwoCocycle.envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
        (HahnSeries.single (-(n : ℤ) - 1) (1 : K) ⊗ₜ[K] x) •
          vacuumPBWEquiv Φ hΦ hΦs a u := by
  rw [vacuumPBWEquiv_mul]
  simp only [negativeMode_apply, negativeEnvelopingHom_ι_negativeSingle]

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

end Field

end TauCeti.CurrentAlgebra
