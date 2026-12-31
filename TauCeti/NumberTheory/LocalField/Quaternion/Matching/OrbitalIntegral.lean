/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Algebra.Quaternion.Matching.Basic
public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.LocalField.DivisionAlgebra
import TauCeti.NumberTheory.LocalField.Quaternion.Matching
import TauCeti.NumberTheory.LocalField.Quaternion.Matching.ClassFunction
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Quaternion.ModuleTopology
import TauCeti.Topology.Instances.Matrix

/-!
# Reduction of matching functions on `GL₂` to a single function

Let `D` be a quaternion division algebra over a nonarchimedean local field `K` such that every
elliptic element of `GL₂(K)` matches an element of `D`. The global Jacquet–Langlands correspondence
compares the trace formulas of `D` and of `GL₂`. For this one needs at each place where `D` is
ramified, for a test function `f` on `Dˣ`, a test function `φ` on `GL₂(K)` whose orbital integrals
agree with those of `f` at matching elliptic elements, up to a constant, and vanish at the
hyperbolic elements. This file reduces the existence of `φ`, for all `f`, to the existence of a
single function `ζ` on `GL₂(K)` with known orbital integrals. It does not construct such a `ζ`: the
results hold for every locally constant `ζ`, and for `ζ = 0` they only give `φ = 0`.

Let `Z` be a central subgroup of `Dˣ` with compact quotient. The orbital integral

`I(u) = ∫ f (x⁻¹ * u * x) dx`, over `x ∈ Z \ Dˣ`,

is a locally constant class function of `u ∈ Dˣ`, so it extends along matching to a locally constant
function `Φ` on `GL₂(K)` which depends only on the characteristic polynomial
(`TauCeti.QuaternionAlgebra.exists_isLocallyConstant_eq_integral_orbitalMeasure`). The function
`Φ` is constant on conjugacy classes, so the orbital integral of `φ = ζ • Φ` at `g` is `Φ g` times
the one of `ζ`. Hence, at an element `g` matching `u`, the orbital integral of `φ` is the orbital
integral of `ζ` at `g` times `I(u)`, and at an element where the orbital integral of `ζ` vanishes,
so does the one of `φ`
(`TauCeti.QuaternionAlgebra.exists_integral_orbitalMeasure_eq_of_isMatching`).

To get a function `φ` which matches `f`, one takes for `ζ` an Euler–Poincaré function on `GL₂(K)`.
Its orbital integrals vanish at the hyperbolic elements, and at an elliptic element they are, up to
a constant, the inverse of the volume of the centralizer modulo the centre. This is the factor by
which `I(u)` differs from the integral of `f` over the quotient of `Dˣ` by the centralizer of `u`.

## Main results

* `TauCeti.QuaternionAlgebra.exists_isLocallyConstant_eq_integral_orbitalMeasure`: orbital integrals
  on `Dˣ` extend to a locally constant function on `GL₂(K)`.
* `TauCeti.QuaternionAlgebra.exists_integral_orbitalMeasure_eq_of_isMatching`: multiplying `ζ` by
  this function multiplies its orbital integrals by those of `f` at matching elements.
* `TauCeti.QuaternionAlgebra.exists_integral_orbitalMeasure_center_eq_of_isMatching`: the same for
  `D = ℍ[K,a,b]`, if `2` is invertible in `K`, with Haar measures and `Z` the centre of `Dˣ`.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §§15–16.
* R. E. Kottwitz, *Tamagawa numbers*, Annals of Mathematics 127 (1988), 629–646, §2.
-/

public section

open Matrix MeasureTheory Topology
open scoped _root_.Quaternion

open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section General

variable {c₁ c₂ c₃ : K} [TopologicalSpace ℍ[K,c₁,c₂,c₃]] [IsModuleTopology K ℍ[K,c₁,c₂,c₃]]
  [IsDomain ℍ[K,c₁,c₂,c₃]] [MeasurableSpace ℍ[K,c₁,c₂,c₃]ˣ] [BorelSpace ℍ[K,c₁,c₂,c₃]ˣ]
  (hD : ∀ g : GL (Fin 2) K, Irreducible (g : Matrix (Fin 2) (Fin 2) K).charpoly →
    ∃ x : ℍ[K,c₁,c₂,c₃], IsMatching x g)
  {f : ℍ[K,c₁,c₂,c₃]ˣ → E} (hf : IsLocallyConstant f)
  {Z : Subgroup ℍ[K,c₁,c₂,c₃]ˣ} [CompactSpace (ℍ[K,c₁,c₂,c₃]ˣ ⧸ Z)]
  (hZ : Z ≤ Subgroup.center ℍ[K,c₁,c₂,c₃]ˣ)
  (μ : Measure ℍ[K,c₁,c₂,c₃]ˣ) [SFinite μ] [μ.IsMulLeftInvariant]
  (ν : Measure Z) [SFinite ν] [ν.IsInvInvariant] [HasOrbitCutoff ν ℍ[K,c₁,c₂,c₃]ˣ]

include hD hf

/-- **Orbital integrals on `Dˣ` extend to a locally constant function on `GL₂(K)`.** Let `D` be a
quaternion division algebra over a nonarchimedean local field `K` such that every elliptic element
of `GL₂(K)` matches an element of `D`, and let `Z` be a central subgroup of `Dˣ` with compact
quotient. For a locally constant function `f` on `Dˣ` there is a locally constant function `Φ` on
`GL₂(K)`, depending only on the characteristic polynomial, whose value at an element matching
`u ∈ Dˣ` is the integral of `f (x⁻¹ * u * x)` over `x ∈ Z \ Dˣ`. If translation by a scalar `z`
multiplies `f` by a constant `c`, then it multiplies `Φ` by `c`. -/
theorem exists_isLocallyConstant_eq_integral_orbitalMeasure (𝕜 : Type*) [NormedField 𝕜]
    [NormedSpace 𝕜 E] :
    ∃ Φ : GL (Fin 2) K → E, IsLocallyConstant Φ ∧
      (∀ g h : GL (Fin 2) K, (g : Matrix (Fin 2) (Fin 2) K).charpoly =
        (h : Matrix (Fin 2) (Fin 2) K).charpoly → Φ g = Φ h) ∧
      (∀ (u : ℍ[K,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,c₁,c₂,c₃]) g →
        Φ g = ∫ v, f v ∂μ.orbitalMeasure ν (hZ.trans (Subgroup.center_le_centralizer {u}))) ∧
      ∀ (z : Kˣ) (c : 𝕜),
        (∀ v, f (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom z * v) = c • f v) →
          ∀ g, Φ (GeneralLinearGroup.scalar (Fin 2) z * g) = c • Φ g := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_isLocallyConstant_eq_of_isMatching hD
    (μ.isLocallyConstant_integral_orbitalMeasure ν hf hZ) fun u v huv ↦ by
      obtain ⟨y, rfl⟩ := isConj_iff.1 huv
      rw [μ.orbitalMeasure_conj_of_le_center ν (hZ.trans (Subgroup.center_le_centralizer {u})) hZ]
  refine ⟨Φ, h1, h2, h3, fun z c hz g ↦ ?_⟩
  obtain rfl | hc := eq_or_ne c 0
  · -- here `f = 0`, so `Φ` is invariant under multiplication by `2`
    obtain rfl : f = 0 := funext fun v ↦ by
      simpa using hz ((Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom z)⁻¹ * v)
    have hΦ (g : GL (Fin 2) K) : Φ g = 0 := by
      have h := h4 1 ((2 : ℝ) • ·) (smul_zero _) (smul_right_injective E two_ne_zero) (by simp) g
      simpa [two_smul] using h
    rw [hΦ, hΦ, smul_zero]
  have : SMulCommClass ℝ 𝕜 E := ⟨fun r c x ↦ (map_real_smul
    (DistribSMul.toAddMonoidHom E c) (continuous_const_smul c) r x).symm⟩
  refine h4 z (c • ·) (smul_zero c) (smul_right_injective E hc) (fun u ↦ ?_) g
  have hcenter : Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom z ∈ Subgroup.center _ :=
    Subgroup.mem_center_iff.2 fun _ ↦ Units.ext (Algebra.commutes _ _).symm
  rw [μ.orbitalMeasure_mul_of_mem_center ν (hZ.trans (Subgroup.center_le_centralizer {u})) hcenter,
    (measurableEmbedding_mulLeft _).integral_map, ← integral_smul]
  simp only [hz]

/-- **Reduction of matching functions to a single function `ζ` on `GL₂(K)`.** Let `D` be a
quaternion division algebra over a nonarchimedean local field `K` such that every elliptic element
of `GL₂(K)` matches an element of `D`, let `Z` be a central subgroup of `Dˣ` with compact quotient,
and let `ζ` be a locally constant scalar function on `GL₂(K)`. For every locally constant function
`f` on `Dˣ` there is a locally constant function `φ` on `GL₂(K)`, supported in the support of `ζ`,
such that

* at an element `g` matching `u ∈ Dˣ`, the orbital integral of `φ` is the one of `ζ` times the
  integral of `f (x⁻¹ * u * x)` over `x ∈ Z \ Dˣ`;
* wherever the orbital integral of `ζ` vanishes, so does the one of `φ`;
* `φ` transforms under translation by scalars by the product of the factors for `ζ` and `f`.

The function `φ` does not depend on the measures used for the orbital integrals on `GL₂(K)`.

The function `ζ` is arbitrary, and `φ = 0` if `ζ = 0`. For `φ` to match `f` in the sense of the
Jacquet–Langlands correspondence, `ζ` has to be chosen suitably, for instance as an Euler–Poincaré
function, whose orbital integrals vanish at the hyperbolic but not at the elliptic elements. -/
theorem exists_integral_orbitalMeasure_eq_of_isMatching {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [MeasurableSpace (GL (Fin 2) K)] [BorelSpace (GL (Fin 2) K)]
    {ζ : GL (Fin 2) K → 𝕜} (hζ : IsLocallyConstant ζ) :
    ∃ φ : GL (Fin 2) K → E, IsLocallyConstant φ ∧ φ.support ⊆ ζ.support ∧
      (∀ (u : ℍ[K,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,c₁,c₂,c₃]) g →
        ∀ (μ' : Measure (GL (Fin 2) K)) {H : Subgroup (GL (Fin 2) K)} (ν' : Measure H)
          (hH : H ≤ Subgroup.centralizer {g}),
          ∫ h, φ h ∂μ'.orbitalMeasure ν' hH = (∫ h, ζ h ∂μ'.orbitalMeasure ν' hH) •
            ∫ v, f v ∂μ.orbitalMeasure ν (hZ.trans (Subgroup.center_le_centralizer {u}))) ∧
      (∀ (g : GL (Fin 2) K) (μ' : Measure (GL (Fin 2) K)) {H : Subgroup (GL (Fin 2) K)}
        (ν' : Measure H) (hH : H ≤ Subgroup.centralizer {g}),
          ∫ h, ζ h ∂μ'.orbitalMeasure ν' hH = 0 → ∫ h, φ h ∂μ'.orbitalMeasure ν' hH = 0) ∧
      ∀ (z : Kˣ) (c d : 𝕜),
        (∀ g, ζ (GeneralLinearGroup.scalar (Fin 2) z * g) = c • ζ g) →
        (∀ v, f (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom z * v) = d • f v) →
          ∀ g, φ (GeneralLinearGroup.scalar (Fin 2) z * g) = (c * d) • φ g := by
  by_cases hE : CompleteSpace E
  swap
  · -- all the integrals of functions with values in `E` are zero by definition
    exact ⟨0, .const 0, by simp, by simp [integral_of_not_completeSpace hE], by simp, by simp⟩
  obtain ⟨Φ, h1, h2, h3, h4⟩ :=
    exists_isLocallyConstant_eq_integral_orbitalMeasure hD hf hZ μ ν 𝕜
  have key (g : GL (Fin 2) K) (μ' : Measure (GL (Fin 2) K)) {H : Subgroup (GL (Fin 2) K)}
      (ν' : Measure H) (hH : H ≤ Subgroup.centralizer {g}) :
      ∫ h, ζ h • Φ h ∂μ'.orbitalMeasure ν' hH = (∫ h, ζ h ∂μ'.orbitalMeasure ν' hH) • Φ g :=
    μ'.integral_smul_eq_integral_smul_of_forall_conj_eq ν' hH ζ
      (fun x ↦ h2 _ _ (by simp)) (h1.isOpen_fiber (Φ g)).measurableSet
  refine ⟨fun g ↦ ζ g • Φ g, (hζ.prodMk h1).comp fun p ↦ p.1 • p.2,
    Function.support_smul_subset_left ζ Φ, fun u g hu μ' H ν' hH ↦ ?_,
    fun g μ' H ν' hH h ↦ ?_, fun z c d hc hf g ↦ ?_⟩
  · rw [key, h3 u g hu]
  · rw [key, h, zero_smul]
  · simp only [hc, h4 z d hf, smul_smul, smul_eq_mul]
    rw [mul_right_comm]

end General

section Center

variable [Invertible (2 : K)] {a b : Kˣ} [TopologicalSpace ℍ[K,(a : K),(b : K)]]
  [IsModuleTopology K ℍ[K,(a : K),(b : K)]] [IsDomain ℍ[K,(a : K),(b : K)]]
  [MeasurableSpace ℍ[K,(a : K),(b : K)]ˣ] [BorelSpace ℍ[K,(a : K),(b : K)]ˣ]
  [MeasurableSpace (GL (Fin 2) K)] [BorelSpace (GL (Fin 2) K)]

/-- **Reduction of matching functions to a single function `ζ`, for Haar measures.** Let
`D = ℍ[K,a,b]` be a division algebra over a nonarchimedean local field `K` in which `2` is
invertible, and let `ζ` be a locally constant function on `GL₂(K)`. For every locally constant
function `f` on `Dˣ` there is a locally constant function `φ` on `GL₂(K)`, supported in the support
of `ζ`, whose orbital integral at an element matching `u ∈ Dˣ` is the one of `ζ` times the integral
of `f (x⁻¹ * u * x)` over `Dˣ` modulo its centre, and is zero wherever the one of `ζ` is zero.

This is `TauCeti.QuaternionAlgebra.exists_integral_orbitalMeasure_eq_of_isMatching` for Haar
measures and the centre of `Dˣ`. As there, `ζ` is arbitrary, and it has to be chosen suitably, for
instance as an Euler–Poincaré function, for `φ` to match `f` in the sense of the Jacquet–Langlands
correspondence. -/
theorem exists_integral_orbitalMeasure_center_eq_of_isMatching {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E]
    (μ : Measure ℍ[K,(a : K),(b : K)]ˣ) [μ.IsHaarMeasure]
    (ν : Measure (Subgroup.center ℍ[K,(a : K),(b : K)]ˣ)) [ν.IsHaarMeasure]
    {f : ℍ[K,(a : K),(b : K)]ˣ → E} (hf : IsLocallyConstant f)
    {ζ : GL (Fin 2) K → 𝕜} (hζ : IsLocallyConstant ζ) :
    ∃ φ : GL (Fin 2) K → E, IsLocallyConstant φ ∧ φ.support ⊆ ζ.support ∧
      (∀ (u : ℍ[K,(a : K),(b : K)]ˣ) (g : GL (Fin 2) K),
        IsMatching (u : ℍ[K,(a : K),(b : K)]) g →
        ∀ (μ' : Measure (GL (Fin 2) K)) {H : Subgroup (GL (Fin 2) K)} (ν' : Measure H)
          (hH : H ≤ Subgroup.centralizer {g}),
          ∫ h, φ h ∂μ'.orbitalMeasure ν' hH = (∫ h, ζ h ∂μ'.orbitalMeasure ν' hH) •
            ∫ v, f v ∂μ.orbitalMeasure ν (Subgroup.center_le_centralizer {u})) ∧
      (∀ (g : GL (Fin 2) K) (μ' : Measure (GL (Fin 2) K)) {H : Subgroup (GL (Fin 2) K)}
        (ν' : Measure H) (hH : H ≤ Subgroup.centralizer {g}),
          ∫ h, ζ h ∂μ'.orbitalMeasure ν' hH = 0 → ∫ h, φ h ∂μ'.orbitalMeasure ν' hH = 0) ∧
      ∀ (z : Kˣ) (c d : 𝕜),
        (∀ g, ζ (GeneralLinearGroup.scalar (Fin 2) z * g) = c • ζ g) →
        (∀ v, f (Units.map (algebraMap K ℍ[K,(a : K),(b : K)]).toMonoidHom z * v) = d • f v) →
          ∀ g, φ (GeneralLinearGroup.scalar (Fin 2) z * g) = (c * d) • φ g := by
  have := compactSpace_units_quotient_center K ℍ[K,(a : K),(b : K)]
  have : IsClosed (Subgroup.center ℍ[K,(a : K),(b : K)]ˣ : Set ℍ[K,(a : K),(b : K)]ˣ) :=
    Subgroup.isClosed_center
  have := this.locallyCompactSpace
  have : ν.IsMulRightInvariant := ⟨fun z ↦ by simp_rw [mul_comm' _ z, map_mul_left_eq_self]⟩
  have := ν.isInvInvariant_of_isMulRightInvariant
  have := Subgroup.hasOrbitCutoff_of_isClosed ν
  exact exists_integral_orbitalMeasure_eq_of_isMatching
    (fun _ hg ↦ exists_isMatching_of_isNonarchimedeanLocalField a b hg) hf le_rfl μ ν hζ

end Center

end TauCeti.QuaternionAlgebra
