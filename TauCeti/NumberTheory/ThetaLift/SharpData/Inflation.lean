/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.SharpData.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Topology.Instances.Matrix.LocallyConstant
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Inflation of sharp matrix data

Pull sharp residue data back to integral matrices and extend it by zero to the ambient
matrix space. The inflated support still consists of matrices with an integral left inverse.
A translate can meet the support only when it is itself integral and belongs to the prescribed
residue level. Consequently the twisted integral coefficient is the squared norm times the
indicator of that level, including at nonintegral translates.

This is the split-place support computation in `New.SiegelWeil.IsSharpFn.isSharp` in
[grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/RallisInner/SharpData.lean).
-/

public section

open Matrix Matrix.GeneralLinearGroup
open scoped ComplexConjugate

namespace TauCeti.IsSharpMatrixFn

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Pull sharp data back along a surjective local ring homomorphism. The decoder is any
lift of the residue decoder, and the level is the preimage of the residue level. -/
theorem comap {R S : Type*} [CommRing R] [CommRing S] (q : R →+* S) [IsLocalHom q]
    (hq : Function.Surjective q) {J : Subgroup (GL n S)} {χ : GL n S →* ℂˣ}
    {A : Matrix n m R} {F : Matrix m n S → ℂ} (hF : IsSharpMatrixFn J χ (A.map q) F) :
    IsSharpMatrixFn (J.comap (GeneralLinearGroup.map q)) (χ.comp (GeneralLinearGroup.map q)) A
      (fun x ↦ F (x.map q)) := by
  refine isSharpMatrixFn_iff.mpr ⟨?_, ?_, ?_⟩
  · intro h
    apply hF.ne_zero
    ext x
    obtain ⟨y, rfl⟩ := (Matrix.map_surjective hq :
      Function.Surjective (fun y : Matrix m n R ↦ y.map q)) x
    exact congrFun h y
  · intro g hg x
    have heq : ((GeneralLinearGroup.map q g : GL n S) : Matrix n n S) =
        (g : Matrix n n R).map q := Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply q i j g
    simpa only [MonoidHom.comp_apply, Matrix.map_mul, heq] using
      hF.apply_mul (GeneralLinearGroup.map q g) hg (x.map q)
  · intro x hx
    obtain ⟨g, hg, heq⟩ := hF.exists_decode (x.map q) hx
    have hunit : IsUnit (A * x) := (Matrix.isUnit_map_iff q _).mp (by
      rw [Matrix.map_mul, heq]
      exact g.isUnit)
    obtain ⟨k, hk⟩ := hunit
    have hkg : GeneralLinearGroup.map q k = g := by
      apply Units.ext
      have h := congrArg (fun M : Matrix n n R ↦ M.map q) hk
      rw [Matrix.map_mul, heq] at h
      exact Matrix.ext fun i j ↦ (GeneralLinearGroup.map_apply q i j k).trans (congr_fun₂ h i j)
    exact ⟨k, Subgroup.mem_comap.mpr (hkg ▸ hg), hk.symm⟩

/-- Extension by zero along an injective ring map preserves sharpness at the image level,
provided the ambient character restricts to the given character. -/
theorem extend {R K : Type*} [CommRing R] [CommRing K] (i : R →+* K)
    (hi : Function.Injective i) {J : Subgroup (GL n R)} {χ : GL n K →* ℂˣ}
    {A : Matrix n m R} {F : Matrix m n R → ℂ}
    (hF : IsSharpMatrixFn J (χ.comp (GeneralLinearGroup.map i)) A F) :
    IsSharpMatrixFn (J.map (GeneralLinearGroup.map i)) χ (A.map i)
      (Function.extend (fun x : Matrix m n R ↦ x.map i) F 0) := by
  let e (x : Matrix m n R) := x.map i
  have he : Function.Injective e := Matrix.map_injective hi
  have hcoe (k : GL n R) : ((GeneralLinearGroup.map i k : GL n K) : Matrix n n K) =
      (k : Matrix n n R).map i := Matrix.ext fun a b ↦ GeneralLinearGroup.map_apply i a b k
  have hmul (x : Matrix m n R) (k : GL n R) :
      e (x * (k : Matrix n n R)) = e x * (GeneralLinearGroup.map i k : Matrix n n K) := by
    simp only [e, Matrix.map_mul, hcoe]
  refine isSharpMatrixFn_iff.mpr ⟨?_, ?_, ?_⟩
  · intro h
    apply hF.ne_zero
    ext x
    have hx : Function.extend e F (0 : Matrix m n K → ℂ) (e x) = 0 := congrFun h (e x)
    rwa [he.extend_apply] at hx
  · rintro _ ⟨k, hk, rfl⟩ x
    by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [← hmul, he.extend_apply, he.extend_apply]
      exact hF.apply_mul k hk y
    · have hnot : ¬∃ y, e y = x * (GeneralLinearGroup.map i k : Matrix n n K) := by
        rintro ⟨y, hy⟩
        exact hx ⟨y * (↑k⁻¹ : Matrix n n R), by
          rw [hmul, hy, map_inv, Matrix.mul_assoc]
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]⟩
      rw [Function.extend_apply' F (0 : Matrix m n K → ℂ) _ hnot,
        Function.extend_apply' F (0 : Matrix m n K → ℂ) _ hx]
      simp
  · intro x hx
    have hex : ∃ y, e y = x := by
      by_contra h
      exact hx (Function.extend_apply' F (0 : Matrix m n K → ℂ) x h)
    obtain ⟨y, rfl⟩ := hex
    rw [he.extend_apply] at hx
    obtain ⟨g, hg, hAy⟩ := hF.exists_decode y hx
    exact ⟨GeneralLinearGroup.map i g, Subgroup.mem_map_of_mem _ hg, by
      rw [hcoe, ← hAy, Matrix.map_mul]⟩

/-- The zero extension of the pullback of a sharp residue datum is sharp on the ambient
matrix space. Its level consists exactly of the images of integral invertible matrices whose
reduction belongs to the residue level. -/
theorem inflate {R K S : Type*} [CommRing R] [CommRing K] [CommRing S]
    (i : R →+* K) (hi : Function.Injective i) (q : R →+* S) [IsLocalHom q]
    (hq : Function.Surjective q) {J : Subgroup (GL n S)} {χ : GL n S →* ℂˣ}
    {ψ : GL n K →* ℂˣ} (hχ : χ.comp (GeneralLinearGroup.map q) = ψ.comp (GeneralLinearGroup.map i))
    {A : Matrix n m R} {F : Matrix m n S → ℂ} (hF : IsSharpMatrixFn J χ (A.map q) F) :
    IsSharpMatrixFn ((J.comap (GeneralLinearGroup.map q)).map (GeneralLinearGroup.map i))
      ψ (A.map i) (Function.extend (fun x : Matrix m n R ↦ x.map i) (fun x ↦ F (x.map q)) 0) := by
  have h := hF.comap q hq
  rw [hχ] at h
  exact h.extend i hi

open MeasureTheory in
/-- The diagonal coefficient of sharp data, integrated against any measure on the ambient
matrices. On the level the character cancels the translation; off the level the integrand
vanishes pointwise. -/
theorem inv_char_mul_integral_conj_mul {R : Type*} [Semiring R] [MeasurableSpace (Matrix m n R)]
    {J : Subgroup (GL n R)} {χ : GL n R →* ℂˣ} {A : Matrix n m R} {F : Matrix m n R → ℂ}
    (hF : IsSharpMatrixFn J χ A F) (μ : Measure (Matrix m n R)) (g : GL n R) :
    open Classical in
    (χ g : ℂ)⁻¹ * (∫ x, conj (F x) * F (x * (g : Matrix n n R)) ∂μ) =
      if g ∈ J then ((∫ x, ‖F x‖ ^ 2 ∂μ : ℝ) : ℂ) else 0 := by
  classical
  rw [← integral_const_mul]
  simp_rw [hF.inv_char_mul_conj_mul]
  split_ifs
  · trans ∫ x, ((‖F x‖ ^ 2 : ℝ) : ℂ) ∂μ
    · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        (Complex.ofReal_pow ‖F x‖ 2).symm)
    · exact integral_complex_ofReal
  · exact integral_zero _ _

end TauCeti.IsSharpMatrixFn

namespace TauCeti

open MeasureTheory Topology

/-- Inflating nonzero residue data along a compact open integral slice gives strictly
positive squared mass, in particular for additive Haar measure on local matrices. -/
theorem integral_norm_sq_extend_matrix_map_pos
    {m n R K S : Type*} [Finite m] [Finite n] [TopologicalSpace R] [CompactSpace R]
    [TopologicalSpace K] [T2Space K] [MeasurableSpace (Matrix m n K)]
    [OpensMeasurableSpace (Matrix m n K)] (i : R → K) (hi : IsOpenEmbedding i)
    (q : R → S) (hq : IsLocallyConstant q) (hs : Function.Surjective q)
    {F : Matrix m n S → ℂ} (hF : F ≠ 0)
    (μ : Measure (Matrix m n K)) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ] :
    let Φ := Function.extend (fun x : Matrix m n R ↦ x.map i) (fun x ↦ F (x.map q)) 0
    0 < ∫ x, ‖Φ x‖ ^ 2 ∂μ := by
  intro Φ
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hF
  obtain ⟨x, hx⟩ := (Matrix.map_surjective hs :
    Function.Surjective (fun z : Matrix m n R ↦ z.map q)) y
  obtain ⟨hcont, hcompact⟩ := isLocallyConstant_hasCompactSupport_extend_matrix_map i hi q hq F
  have hC : Continuous (fun z ↦ ‖Φ z‖ ^ 2) := hcont.continuous.norm.pow 2
  have hK : HasCompactSupport (fun z ↦ ‖Φ z‖ ^ 2) := by
    apply hcompact.mono
    intro z hz hzero
    have hz' : Φ z = 0 := hzero
    exact hz (by simp [hz'])
  have hΦ : Φ (x.map i) = F y :=
    ((Matrix.map_injective hi.injective).extend_apply _ _ x).trans (congrArg F hx)
  exact integral_pos_of_integrable_nonneg_ne_zero hC (hC.integrable_of_hasCompactSupport hK)
    (fun _ ↦ sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr (hΦ ▸ hy)))

end TauCeti
