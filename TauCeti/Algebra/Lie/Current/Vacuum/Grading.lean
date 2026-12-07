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
  have haction : vacuumPBWEquiv Φ hΦ hΦs a
      (_root_.UniversalEnvelopingAlgebra.ι K (negativeMode Φ hΦ hΦs n x) *
        (vacuumPBWEquiv Φ hΦ hΦs a).symm v) =
      ofTwoCocycle.envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a
        (HahnSeries.single (-(n : ℤ) - 1) (1 : K) ⊗ₜ[K] x) • v := by
    rw [vacuumPBWEquiv_mul, LinearEquiv.apply_symm_apply]
    simp only [negativeMode_apply, negativeEnvelopingHom_ι_negativeSingle]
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

end Field

end TauCeti.CurrentAlgebra
