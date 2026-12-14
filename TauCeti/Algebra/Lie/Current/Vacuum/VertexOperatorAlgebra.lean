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
local notation "J" => currentField
  (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

attribute [local instance] TauCeti.finite_of_isKilling
variable [LieAlgebra.IsKilling K L]

local notation "hV" => smoothModules_natCast_vacuumModule Φ hΦ hΦs a
local notation "ω" => fun c : K ↦ (1 - 2 * a * c)⁻¹ • sugawaraVacuum Φ hΦ hΦs a

/-- The normalized quadratic state's modes are precisely the completed Sugawara action. -/
private theorem ncoeff_field_normalized_sugawaraVacuum_apply_eq_limSmul (c : K) (n : ℤ) (v : V) :
    (((A).field (ω c))[[n + 1]]) v =
      ModuleTower.limSmul hV (sugawaraVirasoro Φ hΦ hΦs a c n) v := by
  simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply,
    ncoeff_vacuumFormalVertexAxioms_field_sugawaraVacuum_apply_eq_limSmul,
    sugawaraVirasoro_def, ModuleTower.smul_limSmul]

/-- The normalized quadratic field satisfies every integer Virasoro commutator.
The identity is also totalized at the critical value, where all normalized modes vanish. -/
theorem lie_ncoeff_field_normalized_sugawaraVacuum (c : K) (h : Φ = c • killingForm K L)
    (m n : ℤ) :
    ⁅((A).field (ω c))[[m + 1]], ((A).field (ω c))[[n + 1]]⁆ =
      ((m : K) - n) • ((A).field (ω c))[[m + n + 1]] +
        (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * sugawaraCentralCharge K L a c) •
          (1 : Module.End K V) else 0) := by
  ext v
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.smul_apply]
  simp only [ncoeff_field_normalized_sugawaraVacuum_apply_eq_limSmul]
  have hh := congrArg (fun z : CompletedEnveloping Φ hΦ hΦs a ↦
    ModuleTower.limSmul hV z v) (sugawaraVirasoro_mul_sugawaraVirasoro_sub_mul h m n)
  simp only [ModuleTower.sub_limSmul, mul_limSmul, ModuleTower.add_limSmul,
    ModuleTower.smul_limSmul, Algebra.algebraMap_eq_smul_one, one_limSmul] at hh
  split_ifs with hmn
  · simpa only [hmn, ite_true, LinearMap.smul_apply, one_apply_eq_self] using hh
  · simpa only [hmn, ite_false, zero_smul, add_zero, LinearMap.zero_apply] using hh

/-- The noncritical Killing affine VOA on the original vacuum state space. -/
def vacuumCFTTypeVertexOperatorAlgebraAxioms (c : K) (h : Φ = c • killingForm K L)
    (hc : 1 - 2 * a * c ≠ 0) : CFTTypeVertexOperatorAlgebraAxioms K V :=
  CFTTypeVertexOperatorAlgebraAxioms.ofGraded
    (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a) E
    (fun n ↦ by
      rw [vacuumGradedFormalVertexAxioms_grading]
      exact vacuumDegreePiece_eq_eigenspace_intCast Φ hΦ hΦs a n)
    (isInternal_integer_eigenspaces_vacuumDegreeOperator Φ hΦ hΦs a)
    (fun d ↦ finiteDimensional_eigenspace_vacuumDegreeOperator Φ hΦ hΦs a (d : K))
    (fun _ hd ↦ eigenspace_vacuumDegreeOperator_intCast_eq_bot Φ hΦ hΦs a hd)
    (ω c) (sugawaraCentralCharge K L a c)
    (by
      simpa only [vacuumGradedFormalVertexAxioms_toFormalVertexAxioms] using
        lie_ncoeff_field_normalized_sugawaraVacuum Φ hΦ hΦs a c h)
    (by
      intro d v hv
      have hz := ncoeff_field_normalized_sugawaraVacuum_apply_eq_limSmul Φ hΦ hΦs a c 0 v
      simp only [zero_add] at hz
      rw [vacuumGradedFormalVertexAxioms_toFormalVertexAxioms, hz,
        limSmul_sugawaraVirasoro_zero h hc]
      exact Module.End.mem_eigenspace_iff.mp hv)
    (by
      have hz := ncoeff_field_normalized_sugawaraVacuum_apply_eq_limSmul
        Φ hΦ hΦs a c 0 (ω c)
      simp only [zero_add] at hz
      rw [vacuumGradedFormalVertexAxioms_toFormalVertexAxioms, hz,
        limSmul_sugawaraVirasoro_zero h hc]
      exact Module.End.mem_eigenspace_iff.mp <| by
        simpa only [Int.cast_ofNat] using
          (Module.End.eigenspace D 2).smul_mem (1 - 2 * a * c)⁻¹
            (sugawaraVacuum_mem_eigenspace_vacuumDegreeOperator
              (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a)))
    (by
      intro v
      have ht : (((A).field (ω c))[[0]]) v = vacuumTranslation Φ hΦ hΦs a v :=
        (ncoeff_field_normalized_sugawaraVacuum_apply_eq_limSmul Φ hΦ hΦs a c (-1) v).trans
          (limSmul_sugawaraVirasoro_neg_one h hc v)
      rw [vacuumGradedFormalVertexAxioms_toFormalVertexAxioms, ht]
      simpa only [vacuumFormalVertexAxioms_translation] using (A).field_translation v)

/-- The full VOA retains exactly the canonical reconstructed affine vertex algebra. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAlgebraAxioms_toFormalVertexAxioms (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAlgebraAxioms Φ hΦ hΦs a c h hc).toFormalVertexAxioms = A := by
  simp only [vacuumCFTTypeVertexOperatorAlgebraAxioms,
    CFTTypeVertexOperatorAlgebraAxioms.ofGraded_toFormalVertexAxioms,
    vacuumGradedFormalVertexAxioms_toFormalVertexAxioms]

/-- The full VOA grading consists of the actual integer energy eigenspaces. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAlgebraAxioms_grading (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) (d : ℤ) :
    (vacuumCFTTypeVertexOperatorAlgebraAxioms Φ hΦ hΦs a c h hc).grading d = E d := by
  simp only [vacuumCFTTypeVertexOperatorAlgebraAxioms,
    CFTTypeVertexOperatorAlgebraAxioms.ofGraded_grading]

/-- The full VOA has the native Sugawara central charge. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAlgebraAxioms_centralCharge (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAlgebraAxioms Φ hΦ hΦs a c h hc).centralCharge =
      sugawaraCentralCharge K L a c := by
  simp only [vacuumCFTTypeVertexOperatorAlgebraAxioms,
    CFTTypeVertexOperatorAlgebraAxioms.ofGraded_centralCharge]

/-- The conformal state is the normalized native quadratic Killing-Casimir state. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAlgebraAxioms_conformalVector (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAlgebraAxioms Φ hΦ hΦs a c h hc).conformalVector = ω c := by
  simp only [vacuumCFTTypeVertexOperatorAlgebraAxioms,
    CFTTypeVertexOperatorAlgebraAxioms.ofGraded_conformalVector]

/-- Every VOA Virasoro mode is the actual completed Sugawara action on the vacuum module. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAlgebraAxioms_L_apply (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) (n : ℤ) (v : V) :
    ((vacuumCFTTypeVertexOperatorAlgebraAxioms
      Φ hΦ hΦs a c h hc).toVertexOperatorAlgebraAxioms.L n) v =
      ModuleTower.limSmul hV (sugawaraVirasoro Φ hΦ hΦs a c n) v := by
  have hfield :
      (vacuumCFTTypeVertexOperatorAlgebraAxioms Φ hΦ hΦs a c h hc).field = (A).field :=
    congrArg FormalVertexAxioms.field
      (vacuumCFTTypeVertexOperatorAlgebraAxioms_toFormalVertexAxioms Φ hΦ hΦs a c h hc)
  rw [VertexOperatorAlgebraAxioms.L_def, hfield,
    vacuumCFTTypeVertexOperatorAlgebraAxioms_conformalVector]
  exact ncoeff_field_normalized_sugawaraVacuum_apply_eq_limSmul Φ hΦ hΦs a c n v

/-- The affine VOA's zero Virasoro mode is the native degree operator. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAlgebraAxioms_L_zero (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAlgebraAxioms
      Φ hΦ hΦs a c h hc).toVertexOperatorAlgebraAxioms.L 0 = D := by
  ext v
  rw [vacuumCFTTypeVertexOperatorAlgebraAxioms_L_apply, limSmul_sugawaraVirasoro_zero h hc]

/-- The affine VOA's minus-one Virasoro mode is the native translation operator. -/
theorem vacuumCFTTypeVertexOperatorAlgebraAxioms_L_neg_one (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAlgebraAxioms
      Φ hΦ hΦs a c h hc).toVertexOperatorAlgebraAxioms.L (-1) =
      vacuumTranslation Φ hΦ hΦs a := by
  simp only [VertexOperatorAlgebraAxioms.L_neg_one_eq_translation,
    vacuumCFTTypeVertexOperatorAlgebraAxioms_toFormalVertexAxioms,
    vacuumFormalVertexAxioms_translation]

/-- The affine Virasoro modes act on current modes by the A6.2 primary-current commutator. -/
theorem lie_vacuumCFTTypeVertexOperatorAlgebraAxioms_L_ncoeff_currentField (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0)
    (x : L) (m k : ℤ) :
    ⁅(vacuumCFTTypeVertexOperatorAlgebraAxioms Φ hΦ hΦs a c h hc).toVertexOperatorAlgebraAxioms.L m,
      (J x)[[k]]⁆ = (-(k : K)) • (J x)[[m + k]] := by
  ext v
  have hcomm := congrArg (fun z : CompletedEnveloping Φ hΦ hΦs a ↦
    ModuleTower.limSmul hV z v)
    (sugawaraVirasoro_mul_toCompletedEnveloping_sub_mul
      (hΦ := hΦ) (hΦs := hΦs) (a := a) h hc x m k)
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    vacuumCFTTypeVertexOperatorAlgebraAxioms_L_apply, ncoeff_currentField,
    envelopingAction_apply, LinearMap.smul_apply, ModuleTower.sub_limSmul, mul_limSmul,
    limSmul_toCompletedEnveloping, ModuleTower.smul_limSmul] at hcomm ⊢
  exact hcomm

/-- The CFT projection agrees with the intrinsic natural grading, which also exists at
critical central values where the CFT constructor is unavailable. -/
@[simp]
theorem vacuumCFTTypeVertexOperatorAlgebraAxioms_toGradedFormalVertexAxioms (c : K)
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    (vacuumCFTTypeVertexOperatorAlgebraAxioms Φ hΦ hΦs a c h hc).toGradedFormalVertexAxioms =
      vacuumGradedFormalVertexAxioms Φ hΦ hΦs a := by
  apply GradedFormalVertexAxioms.ext
  · simp only [CFTTypeVertexOperatorAlgebraAxioms.toGradedFormalVertexAxioms_toFormalVertexAxioms,
      vacuumCFTTypeVertexOperatorAlgebraAxioms_toFormalVertexAxioms,
      vacuumGradedFormalVertexAxioms_toFormalVertexAxioms]
  · funext n
    simp only [CFTTypeVertexOperatorAlgebraAxioms.toGradedFormalVertexAxioms_grading,
      vacuumCFTTypeVertexOperatorAlgebraAxioms_grading, vacuumGradedFormalVertexAxioms_grading,
      Int.cast_natCast, vacuumDegreePiece_eq_eigenspace]

end TauCeti.CurrentAlgebra
