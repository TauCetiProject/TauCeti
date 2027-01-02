/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitalIntegral
public import TauCeti.Topology.Algebra.Quaternion.Centralizer
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.Algebra.Units.Hom
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.MeasureTheory.Group.OrbitCutoff.Conj
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Quaternion.ModuleTopology
import TauCeti.Topology.Instances.Matrix

/-!
# Functions on `Dˣ` and on `GL₂` with matching orbital integrals

Let `D = ℍ[F,c₁,c₂,c₃]` be a central quaternion algebra over a topological field `F`. If `u ∈ Dˣ`
matches an elliptic element `g ∈ GL₂(F)`, the centralizers of `u` and `g` are isomorphic topological
groups (`QuaternionAlgebra.IsMatching.centralizerContinuousMulEquiv`), so a Haar measure `ν` on the
first one has an image `ν'` on the second. Functions `f` on `Dˣ` and `φ` on `GL₂(F)` have
**matching orbital integrals** if

`∫ φ(x⁻¹ g x) dx = - ∫ f(y⁻¹ u y) dy`

for all such `u`, `g` and `ν`, where `x` runs over the quotient of `GL₂(F)` by the centralizer of
`g`, with the measure defined by `ν'`, and `y` over the quotient of `Dˣ` by the centralizer of `u`,
with the measure defined by `ν`. The sign is the one in the local Jacquet–Langlands correspondence,
where the characters of corresponding representations of `GL₂(F)` and `Dˣ` are opposite at matching
elements (`TauCeti.QuaternionAlgebra.HasMatchingCharacter`). By the Weyl integration formula, the
two signs cancel when the traces of corresponding representations are compared.

The condition says nothing about the orbital integrals of `φ` at elements of `GL₂(F)` with an
eigenvalue in `F`. In comparisons of trace formulas one also wants those at the hyperbolic elements
to vanish, which is a separate condition on `φ`.

## Main definitions

* `TauCeti.QuaternionAlgebra.HasMatchingOrbitalIntegrals μ μ' f φ`: the functions `f` on `Dˣ` and
  `φ` on `GL₂(F)` have matching orbital integrals for the measures `μ` and `μ'`.

## Main results

* `TauCeti.QuaternionAlgebra.HasMatchingOrbitalIntegrals.add`,
  `TauCeti.QuaternionAlgebra.HasMatchingOrbitalIntegrals.const_smul`: compatibility with sums of
  functions with convergent orbital integrals and with scalar multiples.
* `TauCeti.QuaternionAlgebra.HasMatchingOrbitalIntegrals.twist`: compatibility with twists.
* `TauCeti.QuaternionAlgebra.HasMatchingOrbitalIntegrals.of_isHaarMeasure`: it is enough to check
  the identity for one Haar measure on each centralizer.
* `TauCeti.QuaternionAlgebra.cutoffMeasure_zpowers_subgroupOf_centralizer_map_univ`: the
  centralizers of matching elliptic elements have the same volume modulo the powers of a scalar.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §§15–16.
-/

public section

open Matrix MeasureTheory Measure
open scoped Quaternion ENNReal

open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {c₁ c₂ c₃ : F} [TopologicalSpace ℍ[F,c₁,c₂,c₃]] [IsModuleTopology F ℍ[F,c₁,c₂,c₃]]
  [Algebra.IsCentral F ℍ[F,c₁,c₂,c₃]]
  [MeasurableSpace ℍ[F,c₁,c₂,c₃]ˣ] [MeasurableSpace (GL (Fin 2) F)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Functions `f` on `Dˣ` and `φ` on `GL₂(F)` **have matching orbital integrals** if the orbital
integral of `φ` at `g` is the negative of that of `f` at `u`, whenever `u` matches `g` and the
characteristic polynomial of `g` is irreducible. The Haar measures on the centralizers of `u` and
`g` correspond to each other under `IsMatching.centralizerContinuousMulEquiv`. There is no condition
at the elements of `GL₂(F)` with an eigenvalue in `F`. -/
def HasMatchingOrbitalIntegrals (μ : Measure ℍ[F,c₁,c₂,c₃]ˣ) (μ' : Measure (GL (Fin 2) F))
    (f : ℍ[F,c₁,c₂,c₃]ˣ → E) (φ : GL (Fin 2) F → E) : Prop :=
  ∀ (u : ℍ[F,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) F) (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val)
    (hg : Irreducible g.val.charpoly) (ν : Measure (Subgroup.centralizer {u})) [ν.IsHaarMeasure],
    ∫ x, φ x ∂μ'.orbitalMeasure (ν.map (h.centralizerContinuousMulEquiv hg)) le_rfl =
      -∫ x, f x ∂μ.orbitalMeasure ν le_rfl

variable {μ : Measure ℍ[F,c₁,c₂,c₃]ˣ} {μ' : Measure (GL (Fin 2) F)}
  {f : ℍ[F,c₁,c₂,c₃]ˣ → E} {φ : GL (Fin 2) F → E}

theorem hasMatchingOrbitalIntegrals_iff :
    HasMatchingOrbitalIntegrals μ μ' f φ ↔
      ∀ (u : ℍ[F,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) F) (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val)
        (hg : Irreducible g.val.charpoly) (ν : Measure (Subgroup.centralizer {u}))
        [ν.IsHaarMeasure],
        ∫ x, φ x ∂μ'.orbitalMeasure (ν.map (h.centralizerContinuousMulEquiv hg)) le_rfl =
          -∫ x, f x ∂μ.orbitalMeasure ν le_rfl :=
  .rfl

namespace HasMatchingOrbitalIntegrals

@[simp]
protected theorem zero :
    HasMatchingOrbitalIntegrals μ μ' (0 : ℍ[F,c₁,c₂,c₃]ˣ → E) (0 : GL (Fin 2) F → E) := by
  simp [hasMatchingOrbitalIntegrals_iff]

/-- Scalar multiples of functions with matching orbital integrals have matching orbital
integrals. -/
protected theorem const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (h : HasMatchingOrbitalIntegrals μ μ' f φ) (c : 𝕜) :
    HasMatchingOrbitalIntegrals μ μ' (c • f) (c • φ) := fun u g hug hg ν _ ↦ by
  simp only [Pi.smul_apply, integral_smul, h u g hug hg ν, smul_neg]

/-- Sums of functions with matching orbital integrals have matching orbital integrals, if the
orbital integrals of the four functions at matching elliptic elements converge. -/
protected theorem add {f' : ℍ[F,c₁,c₂,c₃]ˣ → E} {φ' : GL (Fin 2) F → E}
    (h : HasMatchingOrbitalIntegrals μ μ' f φ) (h' : HasMatchingOrbitalIntegrals μ μ' f' φ')
    (hf : ∀ (u : ℍ[F,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) F), IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val →
      Irreducible g.val.charpoly → ∀ (ν : Measure (Subgroup.centralizer {u})) [ν.IsHaarMeasure],
        Integrable f (μ.orbitalMeasure ν le_rfl) ∧ Integrable f' (μ.orbitalMeasure ν le_rfl))
    (hφ : ∀ (u : ℍ[F,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) F) (hug : IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val)
      (hg : Irreducible g.val.charpoly) (ν : Measure (Subgroup.centralizer {u})) [ν.IsHaarMeasure],
        Integrable φ
            (μ'.orbitalMeasure (ν.map (hug.centralizerContinuousMulEquiv hg)) le_rfl) ∧
          Integrable φ'
            (μ'.orbitalMeasure (ν.map (hug.centralizerContinuousMulEquiv hg)) le_rfl)) :
    HasMatchingOrbitalIntegrals μ μ' (f + f') (φ + φ') := fun u g hug hg ν _ ↦ by
  obtain ⟨h1, h2⟩ := hf u g hug hg ν
  obtain ⟨h3, h4⟩ := hφ u g hug hg ν
  rw [integral_add' h1 h2, integral_add' h3 h4, h u g hug hg ν, h' u g hug hg ν, neg_add]

section Borel

variable [T2Space F] [SecondCountableTopology F] [BorelSpace ℍ[F,c₁,c₂,c₃]ˣ]
  [BorelSpace (GL (Fin 2) F)]

/-- **Matching of orbital integrals is compatible with twists**: if `f` and `φ` have matching
orbital integrals, so do `χ(Nrd) f` and `χ(det) φ`. Here `χ` may be any function on `Fˣ`. -/
theorem twist {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (h : HasMatchingOrbitalIntegrals μ μ' f φ) (χ : Fˣ → 𝕜) :
    HasMatchingOrbitalIntegrals μ μ'
      (fun u ↦ χ (Units.map (normFormMonoidHom c₁ c₂ c₃) u) • f u)
      fun g ↦ χ g.det • φ g := fun u g hug hg ν _ ↦ by
  -- The determinant and the reduced norm are constant on the two conjugacy classes.
  have h1 : ∀ᵐ z ∂μ'.orbitalMeasure (ν.map (hug.centralizerContinuousMulEquiv hg)) le_rfl,
      z.det = g.det :=
    ae_orbitalMeasure _ _ _
      (isClosed_eq GeneralLinearGroup.continuous_det continuous_const).measurableSet (by simp)
  have h2 : ∀ᵐ z ∂μ.orbitalMeasure ν le_rfl,
      Units.map (normFormMonoidHom c₁ c₂ c₃) z = Units.map (normFormMonoidHom c₁ c₂ c₃) u :=
    ae_orbitalMeasure _ _ _
      (isClosed_eq (continuous_units_map_normFormMonoidHom ..) continuous_const).measurableSet
      fun x ↦ by rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  rw [integral_congr_ae (h1.mono fun z hz ↦ congrArg (χ · • φ z) hz),
    integral_congr_ae (h2.mono fun z hz ↦ congrArg (χ · • f z) hz), integral_smul, integral_smul,
    h u g hug hg ν, hug.det_units_eq, smul_neg]

/-- **One Haar measure on each centralizer suffices.** Scaling the measure on the centralizer of `u`
scales the orbital integrals at `u` and at a matching element `g` by the same factor, so it is
enough to compare them for one Haar measure `ν u` on the centralizer of each `u`. -/
theorem of_isHaarMeasure [LocallyCompactSpace F] [SFinite μ] [μ.IsMulLeftInvariant] [SFinite μ']
    [μ'.IsMulLeftInvariant] (ν : ∀ u : ℍ[F,c₁,c₂,c₃]ˣ, Measure (Subgroup.centralizer {u}))
    [∀ u, (ν u).IsHaarMeasure]
    (H : ∀ (u : ℍ[F,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) F) (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val)
      (hg : Irreducible g.val.charpoly),
      ∫ x, φ x ∂μ'.orbitalMeasure ((ν u).map (h.centralizerContinuousMulEquiv hg)) le_rfl =
        -∫ x, f x ∂μ.orbitalMeasure (ν u) le_rfl) :
    HasMatchingOrbitalIntegrals μ μ' f φ := by
  intro u g h hg ν' _
  let e := h.centralizerContinuousMulEquiv hg
  have : IsClosed (Subgroup.centralizer {u} : Set ℍ[F,c₁,c₂,c₃]ˣ) := Set.isClosed_centralizer _
  have := this.locallyCompactSpace
  have : IsClosed (Subgroup.centralizer {g} : Set (GL (Fin 2) F)) := Set.isClosed_centralizer _
  have := h.isMulCommutative_centralizer hg
  have := isMulCommutative_centralizer_of_notMem_range_scalar
    (notMem_range_scalar_of_irreducible_charpoly hg)
  have : ((ν u).map e).IsHaarMeasure := e.isHaarMeasure_map _
  have : (ν u).IsMulRightInvariant := by open scoped IsMulCommutative in infer_instance
  have : ((ν u).map e).IsMulRightInvariant := by open scoped IsMulCommutative in infer_instance
  have he : Measurable (h.centralizerContinuousMulEquiv hg) := e.continuous.measurable
  have hc := (haarScalarFactor_pos_of_isHaarMeasure ν' (ν u)).ne'
  obtain ⟨c, hc'⟩ := ENNReal.isUnit_iff.2 ⟨ENNReal.coe_ne_zero.2 hc, ENNReal.coe_ne_top⟩
  have hν : ν' = (c : ℝ≥0∞) • ν u := by
    rw [hc', ← ENNReal.smul_def]
    exact isMulLeftInvariant_eq_smul ν' (ν u)
  rw [hν, Measure.map_smul _ he.aemeasurable,
    orbitalMeasure_smul_subgroup_of_isClosed, orbitalMeasure_smul_subgroup_of_isClosed,
    integral_smul_measure, integral_smul_measure, H u g h hg, smul_neg]

end Borel

end HasMatchingOrbitalIntegrals

/-- **The centralizers of matching elements have the same volume modulo the powers of a scalar.**
Let `u ∈ Dˣ` match the elliptic element `g` of `GL₂(F)`, let `ν` be a Haar measure on the
centralizer of `u`, and take the corresponding measure on the centralizer of `g`. If the powers of
`ϖ ∈ Fˣ` form a discrete subgroup of `Dˣ`, the two centralizers have the same volume modulo these
powers. -/
theorem cutoffMeasure_zpowers_subgroupOf_centralizer_map_univ [T2Space F]
    [SecondCountableTopology F] [LocallyCompactSpace F] [BorelSpace ℍ[F,c₁,c₂,c₃]ˣ]
    [BorelSpace (GL (Fin 2) F)] {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val) (hg : Irreducible g.val.charpoly) (ϖ : Fˣ)
    [DiscreteTopology (Subgroup.zpowers
      (Units.map (algebraMap F ℍ[F,c₁,c₂,c₃] : F →* ℍ[F,c₁,c₂,c₃]) ϖ))]
    (ν : Measure (Subgroup.centralizer {u})) [ν.IsHaarMeasure] :
    ((Subgroup.zpowers (GeneralLinearGroup.scalar (Fin 2) ϖ)).subgroupOf
        (Subgroup.centralizer {g})).cutoffMeasure
        (ν.map (h.centralizerContinuousMulEquiv hg)) Set.univ =
      ((Subgroup.zpowers (Units.map (algebraMap F ℍ[F,c₁,c₂,c₃] : F →* ℍ[F,c₁,c₂,c₃]) ϖ)).subgroupOf
        (Subgroup.centralizer {u})).cutoffMeasure ν Set.univ := by
  let e := h.centralizerContinuousMulEquiv hg
  let z : Subgroup.centralizer {u} :=
    ⟨Units.map (algebraMap F ℍ[F,c₁,c₂,c₃] : F →* ℍ[F,c₁,c₂,c₃]) ϖ, Subgroup.center_le_centralizer _
      (Subgroup.range_unitsMap_algebraMap_le_center F _ ⟨ϖ, rfl⟩)⟩
  have hez : (e z : GL (Fin 2) F) = GeneralLinearGroup.scalar (Fin 2) ϖ :=
    (congrArg Subtype.val (h.centralizerContinuousMulEquiv_apply hg z)).trans
      (h.coe_centralizerMulEquiv_algebraMap hg ϖ z.property)
  have : IsClosed (Subgroup.centralizer {u} : Set ℍ[F,c₁,c₂,c₃]ˣ) := Set.isClosed_centralizer _
  have := this.locallyCompactSpace
  have : DiscreteTopology (Subgroup.zpowers z) := by
    rw [Subgroup.zpowers_eq_subgroupOf]
    exact Subgroup.discreteTopology_subgroupOf _ _
  have : IsClosed (Subgroup.zpowers z : Set (Subgroup.centralizer {u})) :=
    Subgroup.isClosed_of_discreteTopology
  have := (Subgroup.zpowers z).countable_of_discreteTopology
  have : HasOrbitCutoff (count : Measure (Subgroup.zpowers z)) (Subgroup.centralizer {u}) :=
    hasOrbitCutoff_of_properSMul
  have key := (Subgroup.zpowers z).cutoffMeasure_map_univ (μ := ν) e.toMulEquiv
    e.continuous.measurable e.symm.continuous.measurable
  have hmap : (Subgroup.zpowers z).map e.toMulEquiv.toMonoidHom = Subgroup.zpowers (e z) :=
    MonoidHom.map_zpowers _ _
  rwa [hmap, Subgroup.zpowers_eq_subgroupOf, Subgroup.zpowers_eq_subgroupOf, hez] at key

end TauCeti.QuaternionAlgebra
