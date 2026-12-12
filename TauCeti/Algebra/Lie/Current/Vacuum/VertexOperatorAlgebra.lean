/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, The Tau Ceti contributors, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Energy
public import TauCeti.Algebra.Lie.Current.Vacuum.GradedVertexAlgebra
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Field
public import TauCeti.Algebra.Lie.Current.Sugawara.Virasoro

/-!
# The noncritical affine vacuum vertex operator algebra

The same affine vacuum state space carries its intrinsic energy grading and the normalized
quadratic Killing-Casimir conformal state. When the invariant form is c times the Killing
form and 1-2ac is nonzero, its conformal modes are the native Sugawara modes. They satisfy
all integer Virasoro identities, L(-1)=T and L(0)=D. Every weight space is finite and all
negative weights vanish. Finiteness of the Lie algebra follows from its nondegenerate
Killing form, rather than an extra caller hypothesis.

The energy and finite-piece proofs follow Popov's `VOA/Foundations/AffineLie.lean` at
faedf8eb9e3fe275d3ac09e645aac694e496e965. The conformal assembly uses the already native
Sugawara and reconstruction identities; it preserves the general VOA/CFT distinction of
`VOA/Core/VertexOperatorAlgebra.lean`.
-/

public section
noncomputable section
open scoped VertexOperator LaurentSeries
open LieAlgebra LieModule.Cohomology

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

local notation "V" => VacuumModule Φ hΦ hΦs a
local notation "D" => vacuumDegreeOperator Φ hΦ hΦs a
local notation "E" => fun q : ℤ ↦
  Module.End.eigenspace (vacuumDegreeOperator Φ hΦ hΦs a) (q : K)
local notation "A" => vacuumFormalVertexAxioms Φ hΦ hΦs a

/-- The integer eigenspaces of the native degree operator form the complete grading used by the
affine VOA. This bridge is private: the public natural grading is the existing canonical
`vacuumGradedFormalVertexAxioms`. -/
private theorem isInternal_integer_eigenspaces_vacuumDegreeOperator : DirectSum.IsInternal E := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact (Module.End.eigenspaces_iSupIndep D).comp
      (Int.cast_injective : Function.Injective (fun q : ℤ ↦ (q : K)))
  · have hle : (⨆ n : ℕ, vacuumDegreePiece Φ hΦ hΦs a n) ≤ ⨆ q : ℤ, E q := by
      refine iSup_le fun n ↦ (vacuumDegreePiece_le_eigenspace Φ hΦ hΦs a n).trans ?_
      simpa only [Int.cast_natCast] using (le_iSup E (n : ℤ))
    rw [(isInternal_vacuumDegreePiece Φ hΦ hΦs a).submodule_iSup_eq_top] at hle
    exact top_unique hle

/-- Extend the existing natural-piece field-weight theorem to every integer eigenspace. -/
private theorem hasWeight_field_of_mem_integer_eigenspace {d : ℤ} {v : V} (hv : v ∈ E d) :
    VertexOperator.HasWeight E d ((A).field v) := by
  by_cases hd : 0 ≤ d
  · have heq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
    rw [← heq] at hv ⊢
    have hnat : v ∈ vacuumDegreePiece Φ hΦ hΦs a d.toNat := by
      simpa only [Int.cast_natCast, ← vacuumDegreePiece_eq_eigenspace] using hv
    exact hasWeight_vacuumFormalVertexAxioms_field Φ hΦ hΦs a hnat
  · change v ∈ (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace (d : K) at hv
    rw [eigenspace_vacuumDegreeOperator_intCast_eq_bot Φ hΦ hΦs a (lt_of_not_ge hd),
      Submodule.mem_bot] at hv
    subst v
    simpa only [map_zero] using VertexOperator.hasWeight_zero E d

attribute [local instance] TauCeti.finite_of_isKilling
variable [LieAlgebra.IsKilling K L]

local notation "hV" => smoothModules_natCast_vacuumModule Φ hΦ hΦs a
local notation "ω" => fun c : K ↦ (1 - 2 * a * c)⁻¹ • sugawaraVacuum Φ hΦ hΦs a

/-- The normalized quadratic state's modes are precisely the completed Sugawara action. -/
private theorem ncoeff_normalized_sugawaraVacuum (c : K) (n : ℤ) (v : V) :
    (((A).field (ω c))[[n + 1]]) v =
      ModuleTower.limSmul hV (sugawaraVirasoro Φ hΦ hΦs a c n) v := by
  simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply,
    ncoeff_vacuumFormalVertexAxioms_field_sugawaraVacuum_apply_eq_limSmul,
    sugawaraVirasoro_def, ModuleTower.smul_limSmul]

/-- The normalized quadratic field satisfies every integer Virasoro commutator.
The identity is also totalized at the critical value, where all normalized modes vanish. -/
theorem lie_ncoeff_normalized_sugawaraVacuum (c : K) (h : Φ = c • killingForm K L)
    (m n : ℤ) :
    ⁅((A).field (ω c))[[m + 1]], ((A).field (ω c))[[n + 1]]⁆ =
      ((m : K) - n) • ((A).field (ω c))[[m + n + 1]] +
        (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * sugawaraCentralCharge K L a c) •
          (1 : Module.End K V) else 0) := by
  ext v
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.smul_apply]
  simp only [ncoeff_normalized_sugawaraVacuum]
  have hh := congrArg (fun z : CompletedEnveloping Φ hΦ hΦs a ↦
    ModuleTower.limSmul hV z v) (sugawaraVirasoro_mul_sugawaraVirasoro_sub_mul h m n)
  simp only [ModuleTower.sub_limSmul, mul_limSmul, ModuleTower.add_limSmul,
    ModuleTower.smul_limSmul] at hh
  have hscalar (r : K) : ModuleTower.limSmul hV
      (algebraMap K (CompletedEnveloping Φ hΦ hΦs a) r) v = r • v := by
    rw [← (toCompletedEnveloping Φ hΦ hΦs a).commutes,
      limSmul_toCompletedEnveloping, algebraMap_smul]
  split_ifs with hmn
  · simpa only [hmn, ite_true, hscalar, LinearMap.smul_apply, one_apply_eq_self] using hh
  · simpa only [hmn, ite_false, hscalar, zero_smul, add_zero, LinearMap.zero_apply] using hh

/-- The noncritical Killing affine VOA on the original vacuum state space. -/
def vacuumCFTTypeVertexOperatorAxioms (c : K) (h : Φ = c • killingForm K L)
    (hc : 1 - 2 * a * c ≠ 0) : CFTTypeVertexOperatorAxioms K V where
  toFormalVertexAxioms := A
  grading := E
  isInternal_grading := isInternal_integer_eigenspaces_vacuumDegreeOperator Φ hΦ hΦs a
  finiteDimensional_grading := fun d ↦
    finiteDimensional_eigenspace_vacuumDegreeOperator Φ hΦ hΦs a (d : K)
  vacuum_mem_grading_zero := by
    simpa only [Int.cast_zero, vacuumFormalVertexAxioms_vacuum] using
      vacuum_mem_eigenspace_vacuumDegreeOperator (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a)
  hasWeight_field := hasWeight_field_of_mem_integer_eigenspace Φ hΦ hΦs a
  conformalVector := ω c
  conformal_mem_grading_two := by
    simpa only [Int.cast_ofNat] using
      (Module.End.eigenspace (vacuumDegreeOperator Φ hΦ hΦs a) 2).smul_mem (1 - 2 * a * c)⁻¹
        (sugawaraVacuum_mem_eigenspace_vacuumDegreeOperator
          (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a))
  centralCharge := sugawaraCentralCharge K L a c
  virasoro := lie_ncoeff_normalized_sugawaraVacuum Φ hΦ hΦs a c h
  conformal_one_apply := by
    intro d v hv
    have hz := ncoeff_normalized_sugawaraVacuum Φ hΦ hΦs a c 0 v
    simp only [zero_add] at hz
    rw [hz, limSmul_sugawaraVirasoro_zero h hc]
    exact Module.End.mem_eigenspace_iff.mp hv
  field_conformal_zero := by
    intro v
    have ht : (((A).field (ω c))[[0]]) v = vacuumTranslation Φ hΦ hΦs a v :=
      (ncoeff_normalized_sugawaraVacuum Φ hΦ hΦs a c (-1) v).trans
        (limSmul_sugawaraVirasoro_neg_one h hc v)
    rw [ht]
    simpa only [vacuumFormalVertexAxioms_translation] using (A).field_translation v
  grading_zero := by
    simpa only [Int.cast_zero, Nat.cast_zero, vacuumFormalVertexAxioms_vacuum] using
      (vacuumDegreePiece_eq_eigenspace Φ hΦ hΦs a 0).symm.trans
        (vacuumDegreePiece_zero_eq_span Φ hΦ hΦs a)
  grading_negative := fun _ hd ↦ eigenspace_vacuumDegreeOperator_intCast_eq_bot Φ hΦ hΦs a hd

/-- The full VOA retains exactly the canonical reconstructed affine vertex algebra. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAxioms_toFormalVertexAxioms (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAxioms Φ hΦ hΦs a c h hc).toFormalVertexAxioms = A := by
  simp only [vacuumCFTTypeVertexOperatorAxioms]

/-- The full VOA grading consists of the actual integer energy eigenspaces. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAxioms_grading (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) (d : ℤ) :
    (vacuumCFTTypeVertexOperatorAxioms Φ hΦ hΦs a c h hc).grading d = E d := by
  simp only [vacuumCFTTypeVertexOperatorAxioms]

/-- The full VOA has the native Sugawara central charge. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAxioms_centralCharge (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAxioms Φ hΦ hΦs a c h hc).centralCharge =
      sugawaraCentralCharge K L a c := by
  simp only [vacuumCFTTypeVertexOperatorAxioms]

/-- The conformal state is the normalized native quadratic Killing-Casimir state. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAxioms_conformalVector (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAxioms Φ hΦ hΦs a c h hc).conformalVector = ω c := by
  simp only [vacuumCFTTypeVertexOperatorAxioms]

/-- Every VOA Virasoro mode is the actual completed Sugawara action on the vacuum module. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAxioms_L_apply (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) (n : ℤ) (v : V) :
    (vacuumCFTTypeVertexOperatorAxioms Φ hΦ hΦs a c h hc).toVertexOperatorAxioms.L n v =
      ModuleTower.limSmul hV (sugawaraVirasoro Φ hΦ hΦs a c n) v := by
  simpa only [VertexOperatorAxioms.L_def, vacuumCFTTypeVertexOperatorAxioms] using
    ncoeff_normalized_sugawaraVacuum Φ hΦ hΦs a c n v

/-- The affine VOA's zero Virasoro mode is the native degree operator. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAxioms_L_zero (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAxioms Φ hΦ hΦs a c h hc).toVertexOperatorAxioms.L 0 = D := by
  ext v
  rw [vacuumCFTTypeVertexOperatorAxioms_L_apply, limSmul_sugawaraVirasoro_zero h hc]

/-- The affine VOA's minus-one Virasoro mode is the native translation operator. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAxioms_L_neg_one (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAxioms Φ hΦ hΦs a c h hc).toVertexOperatorAxioms.L (-1) =
      vacuumTranslation Φ hΦ hΦs a := by
  ext v
  rw [vacuumCFTTypeVertexOperatorAxioms_L_apply, limSmul_sugawaraVirasoro_neg_one h hc]

/-- The CFT projection agrees with the intrinsic natural grading, which also exists at
critical central values where the CFT constructor is unavailable. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAxioms_toGradedFormalVertexAxioms (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAxioms Φ hΦ hΦs a c h hc).toGradedFormalVertexAxioms =
      vacuumGradedFormalVertexAxioms Φ hΦ hΦs a := by
  apply GradedFormalVertexAxioms.ext
  · simp only [CFTTypeVertexOperatorAxioms.toGradedFormalVertexAxioms_toFormalVertexAxioms,
      vacuumCFTTypeVertexOperatorAxioms_toFormalVertexAxioms,
      vacuumGradedFormalVertexAxioms_toFormalVertexAxioms]
  · funext n
    simp only [CFTTypeVertexOperatorAxioms.toGradedFormalVertexAxioms_grading,
      vacuumCFTTypeVertexOperatorAxioms_grading, vacuumGradedFormalVertexAxioms_grading,
      Int.cast_natCast, vacuumDegreePiece_eq_eigenspace]

end TauCeti.CurrentAlgebra
