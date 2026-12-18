/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.RegularSingular
public import TauCeti.Analysis.Meromorphic.Shearing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import TauCeti.Analysis.Analytic.DilationEquation.ConstantReduction.Stalk
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Resonance

/-!
# Constant reduction of regular singular q-difference systems

For `0 < |q| < 1`, every regular singular `q`-difference system over `ℂ({z})` is meromorphically
gauge equivalent to an invertible constant system `C ∈ GLₙ(ℂ)` whose eigenvalues lie in the
half-open fundamental annulus `|q| < |a| ≤ 1`, including when `C` has repeated eigenvalues or
nontrivial Jordan blocks.

The reduction combines two steps:
1. A shearing gauge (`Matrix.GeneralLinearGroup.exists_shear_forall_charpoly_roots_norm_mem_Ioc`)
   places the characteristic roots of the constant term inside `|q| < |a| ≤ 1`.
2. In that annulus the positive-degree operators `X ↦ q^m X C - C X` are bijective, so
   nonresonant convergent constant reduction (`AnalyticAt.exists_comp_mul_mul_eq_mul`) produces a
   holomorphically invertible gauge from `C` to the sheared system, unique once its value at zero
   is prescribed.

Consequently, for `0 < |q| < 1`, a local `q`-difference module over `ℂ({z})` is regular singular
precisely when it is isomorphic to the realization of a constant system.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier **50** (2000), §§1.1.1 and 1.1.3–1.1.4.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003),
  §2.1.
-/

public noncomputable section

open scoped Manifold Topology
open CategoryTheory Filter Matrix

namespace Matrix

open TauCeti TauCeti.holomorphicStructureSheaf

section StalkAnalytic

open scoped Matrix.Norms.Operator

namespace GeneralLinearGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Constant reduction of a holomorphically invertible system**: for `‖q‖ < 1`, every
holomorphically invertible system at zero is meromorphically gauge equivalent to a constant
matrix `C ∈ GL ι ℂ` whose spectrum lies in the fundamental annulus `‖q‖ < ‖a‖ ≤ 1`. -/
theorem exists_gauge_const_of_norm_lt_one
    (A : GL ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) (q : ℂˣ)
    (hq : ‖(q : ℂ)‖ < 1) :
    ∃ (G : GL ι (meromorphicGerms ℂ 0)) (C : GL ι ℂ),
      map (meromorphicGerms.rescale q).toRingEquiv.toRingHom G *
          map (toMeromorphicGerms (0 : ℂ)) A =
        map (algebraMap ℂ (meromorphicGerms ℂ 0)) C * G ∧
          ∀ a ∈ spectrum ℂ C.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1 := by
  obtain ⟨G₁, B, hG₁, hroots⟩ := A.exists_shear_forall_charpoly_roots_norm_mem_Ioc q hq
  let C : GL ι ℂ := map (eval 𝓘(ℂ) ℂ (0 : ℂ)) B
  have hspec : ∀ a ∈ spectrum ℂ C.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1 := by
    intro a ha
    refine hroots a ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr ?_)
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp ha
  obtain ⟨H, -, hH⟩ := exists_holomorphic_gauge_of_nonresonant B q hq
    (fun _ hm ↦ bijective_smul_mul_sub_mul_of_spectrum_norm_mem_Ioc hspec hm)
  have hH_K : map (meromorphicGerms.rescale q).toRingEquiv.toRingHom
        (map (toMeromorphicGerms (0 : ℂ)) H) *
      map (algebraMap ℂ (meromorphicGerms ℂ 0)) C =
      map (toMeromorphicGerms (0 : ℂ)) B * map (toMeromorphicGerms (0 : ℂ)) H := by
    have h1 : map (meromorphicGerms.rescale q).toRingEquiv.toRingHom
          (map (toMeromorphicGerms (0 : ℂ)) H) =
        map (toMeromorphicGerms (0 : ℂ))
          (map (holomorphicStructureSheaf.rescale q).toRingEquiv.toRingHom H) := by
      ext i j
      simp
    have h2 : map (toMeromorphicGerms (0 : ℂ))
          (map (algebraMap ℂ ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) C) =
        map (algebraMap ℂ (meromorphicGerms ℂ 0)) C := by
      ext i j
      simp
    rw [h1, ← h2, ← map_mul, hH, map_mul]
  exact ⟨(map (toMeromorphicGerms (0 : ℂ)) H)⁻¹ * G₁, C,
    map_mul_mul_eq_mul_mul hG₁ (map_inv_mul_eq_mul_inv hH_K), hspec⟩

end GeneralLinearGroup

end StalkAnalytic

end Matrix

namespace TauCeti

open holomorphicStructureSheaf

namespace MatrixDifferenceSystem

/-- For `‖q‖ < 1`, every regular singular matrix system over `ℂ({z})` is meromorphically gauge
equivalent to a constant system whose eigenvalues lie in `‖q‖ < ‖a‖ ≤ 1`. -/
theorem exists_gauge_ofConstant_of_isRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (A : MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom)
    (hA : A.toFrobeniusModule.IsRegularSingular) :
    ∃ (G : GL (Fin A.size) (meromorphicGerms ℂ 0)) (C : GL (Fin A.size) ℂ),
      A.gauge G = ofConstant q C ∧ ∀ a ∈ spectrum ℂ C.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1 := by
  obtain ⟨G₁, B, hB⟩ :=
    (A.hasInvariantLattice_toFrobeniusModule_iff
      (τ := (meromorphicGerms.rescale q).toRingEquiv)
      (ρ := (holomorphicStructureSheaf.rescale q).toRingEquiv)
      (toMeromorphicGerms_rescale q)).mp hA
  obtain ⟨G₂, C, hG₂, hspec⟩ := GeneralLinearGroup.exists_gauge_const_of_norm_lt_one B q hq
  -- `hB` is stated for the coercion of the ring equivalence `(rescale q).toRingEquiv`, so
  -- `gauge_matrix` (stated for `toRingHom`) does not rewrite it; the restatement unfolds the
  -- exposed definition of `gauge`.
  have hB' : GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom G₁ *
      A.matrix * G₁⁻¹ =
      GeneralLinearGroup.map (toMeromorphicGerms (0 : ℂ)) B := hB
  -- `A.gauge G₁` is the holomorphically invertible system `B`, which `G₂` gauges to `C`.
  have hm : ((A.gauge G₁).gauge G₂).matrix =
      GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) C := by
    -- Both gauges keep the size `A.size` by definition, so `change` unfolds the two gauge
    -- matrices over `Fin A.size`, as in `MatrixDifferenceSystem.gauge_gauge`.
    change GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom G₂ *
        (GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom G₁ *
          A.matrix * G₁⁻¹) * G₂⁻¹ = _
    rw [hB', mul_inv_eq_iff_eq_mul, hG₂]
  exact ⟨G₂ * G₁, C, (gauge_gauge A G₁ G₂).symm.trans (MatrixDifferenceSystem.ext rfl
    (heq_of_eq hm)), hspec⟩

end MatrixDifferenceSystem

namespace FrobeniusModuleCat

/-- For `‖q‖ < 1`, every regular singular `q`-difference module over `ℂ({z})` is isomorphic to a
constant system whose eigenvalues lie in the fundamental annulus `‖q‖ < ‖a‖ ≤ 1`. -/
theorem exists_iso_ofConstant_of_isRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom}
    (hM : M.IsRegularSingular) :
    ∃ (n : ℕ) (C : GL (Fin n) ℂ),
      (∀ a ∈ spectrum ℂ C.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1) ∧
        Nonempty (M ≅ (MatrixDifferenceSystem.ofConstant q C).toFrobeniusModule) := by
  have := hM.finiteDimensional
  let b := Module.finBasis (meromorphicGerms ℂ 0) M.carrier
  let A : MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom :=
    ⟨Module.finrank (meromorphicGerms ℂ 0) M.carrier, M.systemMatrix b⟩
  have eA : A.toFrobeniusModule ≅ M := MatrixDifferenceSystem.realizationIso M b
  have hA : A.toFrobeniusModule.IsRegularSingular := (isRegularSingular_iff_of_iso eA).mpr hM
  obtain ⟨G, C, hgauge, hspec⟩ := A.exists_gauge_ofConstant_of_isRegularSingular hq hA
  let eG : A.toFrobeniusModule ≅ (MatrixDifferenceSystem.ofConstant q C).toFrobeniusModule :=
    ((MatrixDifferenceSystem.realization _).mapIso (A.gaugeIso G)).trans
      (eqToIso (congrArg MatrixDifferenceSystem.toFrobeniusModule hgauge))
  exact ⟨A.size, C, hspec, ⟨eA.symm.trans eG⟩⟩

/-- A `q`-difference module over `ℂ({z})` isomorphic to the realization of a constant system is
regular singular. -/
theorem isRegularSingular_of_iso_ofConstant {q : ℂˣ}
    {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom} {n : ℕ}
    {C : GL (Fin n) ℂ} (e : M ≅ (MatrixDifferenceSystem.ofConstant q C).toFrobeniusModule) :
    M.IsRegularSingular :=
  (isRegularSingular_iff_of_iso e).mpr (MatrixDifferenceSystem.isRegularSingular_ofConstant q C)

/-- For `‖q‖ < 1`, a `q`-difference module over `ℂ({z})` is regular singular if and only if it
is isomorphic to a constant system with eigenvalues in `‖q‖ < ‖a‖ ≤ 1`. -/
theorem isRegularSingular_iff_exists_iso_ofConstant_norm_mem_Ioc {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom) :
    M.IsRegularSingular ↔
      ∃ (n : ℕ) (C : GL (Fin n) ℂ),
        (∀ a ∈ spectrum ℂ C.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1) ∧
          Nonempty (M ≅ (MatrixDifferenceSystem.ofConstant q C).toFrobeniusModule) :=
  ⟨exists_iso_ofConstant_of_isRegularSingular hq, fun ⟨_, _, _, ⟨e⟩⟩ ↦
    isRegularSingular_of_iso_ofConstant e⟩

/-- For `‖q‖ < 1`, a `q`-difference module over `ℂ({z})` is regular singular if and only if it
is isomorphic to a constant system. -/
theorem isRegularSingular_iff_exists_iso_ofConstant {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom) :
    M.IsRegularSingular ↔
      ∃ (n : ℕ) (C : GL (Fin n) ℂ),
        Nonempty (M ≅ (MatrixDifferenceSystem.ofConstant q C).toFrobeniusModule) :=
  ⟨fun h ↦ let ⟨n, C, _, e⟩ := exists_iso_ofConstant_of_isRegularSingular hq h; ⟨n, C, e⟩,
    fun ⟨_, _, ⟨e⟩⟩ ↦ isRegularSingular_of_iso_ofConstant e⟩

end FrobeniusModuleCat

end TauCeti
