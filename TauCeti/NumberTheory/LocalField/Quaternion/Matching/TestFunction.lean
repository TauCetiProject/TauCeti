/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.CentralSimple
public import TauCeti.Algebra.Quaternion.Matching.OrbitalIntegral
public import TauCeti.NumberTheory.LocalField.EulerPoincare
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import TauCeti.Algebra.Algebra.Units.Hom
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
import TauCeti.GroupTheory.BruhatTits.LatticeClass.LocalField
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Tree
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.LocalField.EllipticCentralizer
import TauCeti.NumberTheory.LocalField.GeneralLinear
import TauCeti.NumberTheory.LocalField.Quaternion.Matching
import TauCeti.NumberTheory.LocalField.Quaternion.Matching.OrbitalIntegral
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Algebra.Algebra.Units
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Units.CompactQuotient
import TauCeti.Topology.Algebra.Quaternion.ModuleTopology
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Matching test functions for a quaternion algebra over a local field

Let `D` be a quaternion division algebra over a nonarchimedean local field `K`, with residue field
of cardinality `q`. This file shows that every locally constant function `f` on `Dˣ` has a partner
`φ` on `GL₂(K)` with matching orbital integrals
(`TauCeti.QuaternionAlgebra.HasMatchingOrbitalIntegrals`): the orbital integral of `φ` at an
elliptic element is the negative of that of `f` at a matching element of `Dˣ`. Such pairs are used
to compare the trace formulas of `D` and of `GL₂` at the places where `D` is ramified.

The function `φ` is a product `ζ Φ`. The factor `ζ` is a negative multiple of the Euler–Poincaré
function of an oriented edge of the tree of `GL₂(K)`, and `Φ` is a function of the characteristic
polynomial which at an element matching `u` is the integral of `f (y⁻¹ u y)` over `y ∈ ϖ^ℤ \ Dˣ`,
with `ϖ` a uniformizer of `K`. Let `T` be the centralizer of `u`, and identify it with the
centralizer of a matching elliptic element `g`.

* The integral over `ϖ^ℤ \ Dˣ` is `vol(ϖ^ℤ \ T)` times the orbital integral of `f` at `u`.
* The orbital integral at `g` of the Euler–Poincaré function is `vol(ϖ^ℤ \ S) / vol(ϖ^ℤ \ T)`, where
  `S` is the stabilizer of the oriented edge.

The volumes of `ϖ^ℤ \ T` on the two sides are equal, since the isomorphism of the two centralizers
takes scalars to scalars (`TauCeti.QuaternionAlgebra.cutoffMeasure_centralizer_map`), and they
cancel. The factor `vol(ϖ^ℤ \ S)` does not depend on `g`.

At a scalar `z` the values of the two functions are related by
`φ(z) = (q - 1) / 2 * vol(ϖ^ℤ \ Dˣ) / vol(ϖ^ℤ \ Kˣ GL₂(𝒪)) * f(z)`. This compares the contributions
of the central elements to the two trace formulas. The constant is the ratio of the formal degrees
of the Steinberg representation of `GL₂(K)` and of the trivial representation of `Dˣ`.

The functions `φ` have compact support modulo the centre, and if `f` transforms under the centre by
a character, so does `φ`. The orbital integral of `φ` vanishes wherever that of the Euler–Poincaré
function does. In the comparison of trace formulas this is used at the hyperbolic elements; that the
orbital integrals of the Euler–Poincaré function vanish there is not proved in this file.

## Main results

* `TauCeti.QuaternionAlgebra.hasMatchingOrbitalIntegrals_const_eulerPoincareFunction`: the constant
  functions on `Dˣ` match the multiples of the Euler–Poincaré function.
* `TauCeti.QuaternionAlgebra.exists_hasMatchingOrbitalIntegrals_of_adj`: existence of matching
  functions, with the value at scalar matrices.
* `TauCeti.QuaternionAlgebra.exists_hasMatchingOrbitalIntegrals`: existence of matching functions
  with compact support modulo the centre for `D = ℍ[K,a,b]`, if `2` is invertible in `K`.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §§15–16.
* R. E. Kottwitz, *Tamagawa numbers*, Annals of Mathematics 127 (1988), 629–646, §2.
-/

public section

open Matrix MeasureTheory Measure Set ValuativeRel
open Matrix.GeneralLinearGroup (scalar)
open TauCeti.LatticeClass
open scoped Pointwise Quaternion ENNReal

open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem isTopologicallyNilpotent_of_isUniformizer {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    IsTopologicallyNilpotent (ϖ : K) :=
  isTopologicallyNilpotent_of_valuation_lt_one (hϖ.valuation_eq.trans_lt uniformizer_lt_one)

section General

variable {c₁ c₂ c₃ : K} [TopologicalSpace ℍ[K,c₁,c₂,c₃]] [IsModuleTopology K ℍ[K,c₁,c₂,c₃]]

/-- The powers of a uniformizer of `K` form a discrete subgroup of `Dˣ`. -/
private theorem discreteTopology_zpowers_uniformizer {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    DiscreteTopology
      (Subgroup.zpowers (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom ϖ)) :=
  Units.discreteTopology_zpowers ((isTopologicallyNilpotent_of_isUniformizer hϖ).map
    (φ := algebraMap K ℍ[K,c₁,c₂,c₃]) (continuous_algebraMap K _))

variable [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]] [MeasurableSpace ℍ[K,c₁,c₂,c₃]ˣ]
  [BorelSpace ℍ[K,c₁,c₂,c₃]ˣ] [MeasurableSpace (GL (Fin 2) K)] [BorelSpace (GL (Fin 2) K)]

variable (μ : Measure ℍ[K,c₁,c₂,c₃]ˣ) [μ.IsHaarMeasure] (μ' : Measure (GL (Fin 2) K))
  [μ'.IsHaarMeasure] {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) {v w : LatticeClass 𝒪[K] K (Fin 2 → K)}
  (hvw : (graph 𝒪[K] K (Fin 2 → K)).Adj v w)

include hϖ hvw

/-- The orbital integral of the Euler–Poincaré function at `g`, times the integral of
`f (y⁻¹ * u * y)` over `y ∈ ϖ^ℤ \ Dˣ`, is the orbital integral of `f` at `u` times a volume which
does not depend on `u` and `g`. -/
private theorem integral_eulerPoincareFunction_smul_integral {u : ℍ[K,c₁,c₂,c₃]ˣ}
    {g : GL (Fin 2) K} (h : IsMatching (u : ℍ[K,c₁,c₂,c₃]) g.val) (hg : Irreducible g.val.charpoly)
    (ν : Measure (Subgroup.centralizer {u})) [ν.IsHaarMeasure]
    (hZ : Subgroup.zpowers (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom ϖ) ≤
      Subgroup.centralizer {u}) (f : ℍ[K,c₁,c₂,c₃]ˣ → E) :
    (∫ x, eulerPoincareFunction (glToGraphIso 𝒪[K] K (Fin 2)) v w x
        ∂μ'.orbitalMeasure (ν.map (h.centralizerContinuousMulEquiv hg)) le_rfl) •
      ∫ x, f x ∂μ.orbitalMeasure (count : Measure (Subgroup.zpowers
        (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom ϖ))) hZ =
    ((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ').real
        {x | glToGraphIso 𝒪[K] K (Fin 2) x v = v ∧ glToGraphIso 𝒪[K] K (Fin 2) x w = w} •
      ∫ x, f x ∂μ.orbitalMeasure ν le_rfl := by
  let e := h.centralizerContinuousMulEquiv hg
  have : IsClosed (Subgroup.centralizer {u} : Set ℍ[K,c₁,c₂,c₃]ˣ) := Set.isClosed_centralizer _
  have := this.locallyCompactSpace
  have hcl : IsClosed (Subgroup.centralizer {g} : Set (GL (Fin 2) K)) := Set.isClosed_centralizer _
  have := hcl.locallyCompactSpace
  have := h.isMulCommutative_centralizer hg
  have : ν.IsMulRightInvariant :=
    ⟨fun x ↦ by simpa only [mul_comm' _ x] using map_mul_left_eq_self ν x⟩
  have : (ν.map e).IsHaarMeasure := e.isHaarMeasure_map _
  have := isFiniteMeasure_cutoffMeasure_centralizer hg hϖ (ν.map e)
  have := discreteTopology_zpowers_uniformizer (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) hϖ
  have := discreteTopology_zpowers_scalar (Fin 2) hϖ
  have := Subgroup.discreteTopology_subgroupOf (Subgroup.zpowers (scalar (Fin 2) ϖ))
    (Subgroup.centralizer {g})
  have h0 := measureReal_univ_ne_zero (μ := ((Subgroup.zpowers (scalar (Fin 2) ϖ)).subgroupOf
    (Subgroup.centralizer {g})).cutoffMeasure (ν.map e))
  rw [integral_orbitalMeasure_eulerPoincareFunction_of_irreducible μ' hg hϖ _ hvw,
    orbitalMeasure_count_eq_smul μ ν le_rfl hZ, integral_smul_measure,
    ← cutoffMeasure_centralizer_map h hg ϖ ν, ← measureReal_def, smul_smul, div_mul_cancel₀ _ h0]

omit [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]]
  [TopologicalSpace ℍ[K,c₁,c₂,c₃]] [IsModuleTopology K ℍ[K,c₁,c₂,c₃]]
  [MeasurableSpace ℍ[K,c₁,c₂,c₃]ˣ] [BorelSpace ℍ[K,c₁,c₂,c₃]ˣ] hvw in
/-- The volume of the stabilizer of an oriented edge modulo the powers of `ϖ` is not zero. -/
private theorem measureReal_stabilizer_ne_zero :
    ((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ').real
      {x | glToGraphIso 𝒪[K] K (Fin 2) x v = v ∧ glToGraphIso 𝒪[K] K (Fin 2) x w = w} ≠ 0 :=
  (ENNReal.toReal_pos (cutoffMeasure_setOf_glToGraphIso_apply_eq_apply_eq_pos μ' hϖ).ne'
    (cutoffMeasure_setOf_glToGraphIso_apply_eq_apply_eq_lt_top μ' hϖ).ne).ne'

/-- The constant in the value at scalars of a matching function. -/
private theorem neg_inv_mul_eulerPoincareFunction_scalar (z : Kˣ) (V : ℝ) :
    -(((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ').real
        {x | glToGraphIso 𝒪[K] K (Fin 2) x v = v ∧ glToGraphIso 𝒪[K] K (Fin 2) x w = w})⁻¹ *
      eulerPoincareFunction (glToGraphIso 𝒪[K] K (Fin 2)) v w (scalar (Fin 2) z) * V =
    (Nat.card 𝓀[K] - 1) / 2 * (V / ((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ').real
      {x | glToGraphIso 𝒪[K] K (Fin 2) x v = v}) := by
  have := discreteTopology_zpowers_scalar (Fin 2) hϖ
  have hS := measureReal_stabilizer_ne_zero μ' (v := v) (w := w) hϖ
  have hq : ((Nat.card 𝓀[K] : ℝ≥0∞) + 1).toReal = (Nat.card 𝓀[K] : ℝ) + 1 := by
    exact_mod_cast ENNReal.toReal_natCast (Nat.card 𝓀[K] + 1)
  have hq0 : (Nat.card 𝓀[K] : ℝ) + 1 ≠ 0 := by positivity
  rw [eulerPoincareFunction_glToGraphIso_scalar hvw.ne,
    measureReal_def (s := {x | glToGraphIso 𝒪[K] K (Fin 2) x v = v}),
    cutoffMeasure_setOf_glToGraphIso_apply_eq μ' ϖ hvw, ENNReal.toReal_mul, ← measureReal_def, hq]
  field_simp
  ring

/-- **The constant functions on `Dˣ` match the multiples of the Euler–Poincaré function of
`GL₂(K)`.** With `HasMatchingOrbitalIntegrals.mul_det`, this gives a function on `GL₂(K)` which
matches `χ ∘ Nrd`, for a character `χ` of `Kˣ`. -/
theorem hasMatchingOrbitalIntegrals_const_eulerPoincareFunction (a : E) :
    HasMatchingOrbitalIntegrals μ μ' (fun _ ↦ a) fun g ↦
      (-(((Subgroup.zpowers (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom ϖ)).cutoffMeasure
            μ).real univ /
          ((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ').real
            {x | glToGraphIso 𝒪[K] K (Fin 2) x v = v ∧ glToGraphIso 𝒪[K] K (Fin 2) x w = w}) *
        eulerPoincareFunction (glToGraphIso 𝒪[K] K (Fin 2)) v w g) • a := by
  refine hasMatchingOrbitalIntegrals_iff.2 fun u g h hg ν _ ↦ ?_
  have hS := measureReal_stabilizer_ne_zero μ' (v := v) (w := w) hϖ
  have key := integral_eulerPoincareFunction_smul_integral μ μ' hϖ hvw h hg ν
    ((Subgroup.zpowers_le.2 (Subgroup.range_unitsMap_algebraMap_le_center K _ ⟨ϖ, rfl⟩)).trans
      (Subgroup.center_le_centralizer {u})) fun _ ↦ a
  by_cases hE : CompleteSpace E
  · rw [integral_const, measureReal_def, orbitalMeasure_apply _ _ _ .univ, preimage_univ,
      ← measureReal_def, smul_smul] at key
    rw [integral_smul_const, integral_const_mul, neg_mul, neg_smul, div_mul_eq_mul_div,
      mul_comm, div_eq_inv_mul, mul_smul, key, inv_smul_smul₀ hS]
  · simp [integral_of_not_completeSpace hE]

/-- **Existence of matching functions.** Let `D` be a central quaternion division algebra over a
nonarchimedean local field `K` such that every elliptic element of `GL₂(K)` matches an element of
`D`, and let `(v, w)` be an oriented edge of the tree of `GL₂(K)`. For every locally constant
function `f` on `Dˣ` there is a locally constant function `φ` on `GL₂(K)`, supported in the support
of the Euler–Poincaré function of `(v, w)`, such that

* `f` and `φ` have matching orbital integrals;
* at a scalar `z`, the value of `φ` is that of `f` times
  `(q - 1) / 2 * vol(ϖ^ℤ \ Dˣ) / vol(ϖ^ℤ \ GL₂(K)_v)`, where `q` is the cardinality of the residue
  field, `ϖ` is a uniformizer and `GL₂(K)_v` is the stabilizer of `v`;
* wherever the orbital integral of the Euler–Poincaré function vanishes, so does the one of `φ`;
* if translation by a scalar `z` multiplies `f` by a constant `c`, then it multiplies `φ` by `c`. -/
theorem exists_hasMatchingOrbitalIntegrals_of_adj (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]
    [CompleteSpace E] [IsDomain ℍ[K,c₁,c₂,c₃]]
    (hD : ∀ g : GL (Fin 2) K, Irreducible (g : Matrix (Fin 2) (Fin 2) K).charpoly →
      ∃ x : ℍ[K,c₁,c₂,c₃], IsMatching x g)
    {f : ℍ[K,c₁,c₂,c₃]ˣ → E} (hf : IsLocallyConstant f) :
    ∃ φ : GL (Fin 2) K → E, IsLocallyConstant φ ∧
      φ.support ⊆ (eulerPoincareFunction (glToGraphIso 𝒪[K] K (Fin 2)) v w).support ∧
      HasMatchingOrbitalIntegrals μ μ' f φ ∧
      (∀ z : Kˣ, φ (scalar (Fin 2) z) = ((Nat.card 𝓀[K] - 1) / 2 *
        (((Subgroup.zpowers (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom ϖ)).cutoffMeasure
            μ).real univ /
          ((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ').real
            {x | glToGraphIso 𝒪[K] K (Fin 2) x v = v}) : ℝ) •
          f (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom z)) ∧
      (∀ (g : GL (Fin 2) K) (κ : Measure (GL (Fin 2) K)) {H : Subgroup (GL (Fin 2) K)}
        (ν : Measure H) (hH : H ≤ Subgroup.centralizer {g}),
          ∫ x, eulerPoincareFunction (glToGraphIso 𝒪[K] K (Fin 2)) v w x
            ∂κ.orbitalMeasure ν hH = 0 → ∫ x, φ x ∂κ.orbitalMeasure ν hH = 0) ∧
      ∀ (z : Kˣ) (c : 𝕜),
        (∀ x, f (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom z * x) = c • f x) →
          ∀ g, φ (scalar (Fin 2) z * g) = c • φ g := by
  let ζ : GL (Fin 2) K → ℝ := eulerPoincareFunction (glToGraphIso 𝒪[K] K (Fin 2)) v w
  let z₀ : ℍ[K,c₁,c₂,c₃]ˣ := Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom ϖ
  have hZ : Subgroup.zpowers z₀ ≤ Subgroup.center _ :=
    Subgroup.zpowers_le.2 (Subgroup.range_unitsMap_algebraMap_le_center K _ ⟨ϖ, rfl⟩)
  have : CompactSpace (ℍ[K,c₁,c₂,c₃]ˣ ⧸ Subgroup.zpowers z₀) :=
    IsModuleTopology.compactSpace_units_quotient_zpowers K _
      (isTopologicallyNilpotent_of_isUniformizer hϖ)
  have : DiscreteTopology (Subgroup.zpowers z₀) := discreteTopology_zpowers_uniformizer hϖ
  have : IsClosed (Subgroup.zpowers z₀ : Set ℍ[K,c₁,c₂,c₃]ˣ) :=
    Subgroup.isClosed_of_discreteTopology
  have : HasOrbitCutoff (count : Measure (Subgroup.zpowers z₀)) ℍ[K,c₁,c₂,c₃]ˣ :=
    hasOrbitCutoff_of_properSMul
  have hζ : IsLocallyConstant ζ :=
    isLocallyConstant_eulerPoincareFunction isLocallyConstant_glToGraphIso_apply v w
  -- the product of `ζ` and the integral of `f` over `ϖ^ℤ \ Dˣ`
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_integral_orbitalMeasure_eq_of_isMatching hD hf hZ μ
    (count : Measure (Subgroup.zpowers z₀)) (ζ := fun g ↦ (ζ g : 𝕜)) (hζ.comp ((↑) : ℝ → 𝕜))
  set S := ((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ').real
    {x | glToGraphIso 𝒪[K] K (Fin 2) x v = v ∧ glToGraphIso 𝒪[K] K (Fin 2) x w = w}
  have hS0 : S ≠ 0 := measureReal_stabilizer_ne_zero μ' hϖ
  have := (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm
  refine ⟨(-S⁻¹) • φ, h1.comp ((-S⁻¹) • ·), fun g hg ↦ ?_,
    hasMatchingOrbitalIntegrals_iff.2 fun u g h hg ν _ ↦ ?_, fun z ↦ ?_, fun g κ H ν hH h ↦ ?_,
    fun z c hc g ↦ ?_⟩
  · simpa using h2 (Function.support_const_smul_subset (-S⁻¹) φ hg)
  · simp only [Pi.smul_apply, integral_smul]
    rw [h3 u g h, integral_ofReal, ← RCLike.real_smul_eq_coe_smul,
      integral_eulerPoincareFunction_smul_integral μ μ' hϖ hvw h hg ν, smul_smul, neg_mul,
      inv_mul_cancel₀ hS0, neg_smul, one_smul]
  · -- integrate over the trivial subgroup, for the Dirac measure
    have hz : IsMatching (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom z : ℍ[K,c₁,c₂,c₃])
        (scalar (Fin 2) z).val := isMatching_coe_scalar (z : K)
    have h6 := h3 _ _ hz (dirac 1) (count : Measure (⊥ : Subgroup (GL (Fin 2) K))) bot_le
    simp only [orbitalMeasure_count_bot, integral_dirac, inv_one, one_mul, mul_one,
      map_dirac' (by fun_prop : Measurable fun x ↦ x⁻¹ * scalar (Fin 2) z * x)] at h6
    rw [Pi.smul_apply, h6, orbitalMeasure_of_mem_center _ _ _
      (Subgroup.range_unitsMap_algebraMap_le_center K _ ⟨z, rfl⟩), integral_smul_measure,
      integral_dirac, ← RCLike.real_smul_eq_coe_smul, smul_smul, smul_smul, ← measureReal_def]
    exact congrArg (· • _) (neg_inv_mul_eulerPoincareFunction_scalar μ' hϖ hvw z _)
  · simp only [Pi.smul_apply, integral_smul]
    rw [h4 g κ ν hH (by rw [integral_ofReal, h, RCLike.ofReal_zero]), smul_zero]
  · rw [Pi.smul_apply, Pi.smul_apply, h5 z 1 c (fun g ↦ by simp [ζ]) hc g, one_mul, smul_comm]

end General

/-- **Existence of matching functions for a quaternion division algebra over a local field.** Let
`D = ℍ[K,a,b]` be a quaternion division algebra over a nonarchimedean local field `K` in which `2`
is invertible. For every locally constant function `f` on `Dˣ` there is a locally constant function
`φ` on `GL₂(K)`, with compact support modulo the centre, such that `f` and `φ` have matching orbital
integrals. If translation by a scalar `z` multiplies `f` by a constant `c`, then it multiplies `φ`
by `c`. -/
theorem exists_hasMatchingOrbitalIntegrals (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]
    [Invertible (2 : K)] {a b : Kˣ}
    [TopologicalSpace ℍ[K,(a : K),(b : K)]] [IsModuleTopology K ℍ[K,(a : K),(b : K)]]
    [IsDomain ℍ[K,(a : K),(b : K)]]
    [MeasurableSpace ℍ[K,(a : K),(b : K)]ˣ] [BorelSpace ℍ[K,(a : K),(b : K)]ˣ]
    [MeasurableSpace (GL (Fin 2) K)] [BorelSpace (GL (Fin 2) K)]
    (μ : Measure ℍ[K,(a : K),(b : K)]ˣ) [μ.IsHaarMeasure] (μ' : Measure (GL (Fin 2) K))
    [μ'.IsHaarMeasure] {f : ℍ[K,(a : K),(b : K)]ˣ → E} (hf : IsLocallyConstant f) :
    ∃ φ : GL (Fin 2) K → E, IsLocallyConstant φ ∧
      (∃ C : Set (GL (Fin 2) K), IsCompact C ∧
        φ.support ⊆ (Subgroup.center (GL (Fin 2) K) : Set (GL (Fin 2) K)) * C) ∧
      HasMatchingOrbitalIntegrals μ μ' f φ ∧
      ∀ (z : Kˣ) (c : 𝕜),
        (∀ x, f (Units.map (algebraMap K ℍ[K,(a : K),(b : K)]).toMonoidHom z * x) = c • f x) →
          ∀ g, φ (scalar (Fin 2) z * g) = c • φ g := by
  by_cases hE : CompleteSpace E; swap
  · exact ⟨0, .const 0, ⟨∅, isCompact_empty, by simp⟩, hasMatchingOrbitalIntegrals_iff.2
      fun _ _ _ _ _ _ ↦ by simp [integral_of_not_completeSpace hE], by simp⟩
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  obtain ⟨v⟩ := (graph_connected (O := 𝒪[K]) (K := K) (V := Fin 2 → K)).nonempty
  obtain ⟨w, hvw⟩ := neighborSet_nonempty (O := 𝒪[K]) (by simp) v
  obtain ⟨φ, hφ, hsupp, hmatch, -, -, hsmul⟩ := exists_hasMatchingOrbitalIntegrals_of_adj μ μ' hϖ
    hvw 𝕜 (fun g hg ↦ exists_isMatching_of_isNonarchimedeanLocalField a b hg) hf
  obtain ⟨C, hC, hsub⟩ := exists_isCompact_support_eulerPoincareFunction_subset hϖ v w
  have hcen : scalar (Fin 2) ϖ ∈ Subgroup.center (GL (Fin 2) K) := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨ϖ, rfl⟩
  exact ⟨φ, hφ, ⟨C, hC, (hsupp.trans hsub).trans
    (Set.mul_subset_mul_right (Subgroup.zpowers_le.2 hcen))⟩, hmatch, hsmul⟩

end TauCeti.QuaternionAlgebra
