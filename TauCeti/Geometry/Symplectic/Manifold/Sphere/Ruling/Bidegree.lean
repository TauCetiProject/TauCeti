/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Continuous
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Moduli
import TauCeti.Analysis.Complex.RiemannSurface.MappingDegree.Continuous
import TauCeti.Geometry.Manifold.Degree.Continuous.LocallyConstant

/-!
# The bidegree of an unparametrized sphere in `S² × S²`

Let `S² = OnePoint ℂ` be the Riemann sphere. A continuous sphere `u : S² → S² × S²` has a bidegree
`(m, n)`, the mapping degrees of its components `pr₁ ∘ u` and `pr₂ ∘ u`, and lies in the homology
class `m A + n B` for the ruling classes `A = [S² × pt]` and `B = [pt × S²]`. A Möbius
transformation has degree one, so the bidegree does not change under reparametrization, and it is a
function `TauCeti.markedSphereBidegree` on the space of one-marked unparametrized spheres `[u, z]`.
It takes the value `(m, n)` on the moduli space `TauCeti.bidegreeMarkedSphereModuli J m n` of any
almost complex structure `J` (`TauCeti.markedSphereBidegree_eq_of_mem`).

The mapping degree is locally constant on the space of continuous maps
(`TauCeti.isLocallyConstant_continuousDegree`), so the bidegree is locally constant on the space of
one-marked unparametrized spheres (`TauCeti.isLocallyConstant_markedSphereBidegree`). A limit of
unparametrized spheres of one class therefore lies in the same class.

## Main definitions

* `TauCeti.markedSphereBidegree`: the bidegree of a one-marked unparametrized sphere in `S² × S²`.

## Main results

* `TauCeti.markedSphereBidegree_mk_of_contMDiff`: for a smooth sphere the bidegree is the pair of
  smooth mapping degrees of the components.
* `TauCeti.isLocallyConstant_markedSphereBidegree`: the bidegree is locally constant.
* `TauCeti.eventually_mk_mem_bidegreeMarkedSphereModuli`: smooth pseudoholomorphic spheres near a
  sphere of bidegree `(m, n)` have bidegree `(m, n)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.4 (the ruling classes of `S² × S²`).
-/

public section

noncomputable section

open Function Matrix TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold MatrixGroups Topology TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

/-- **The bidegree of a one-marked unparametrized sphere in `S² × S²`**: the mapping degrees of the
two components `pr₁ ∘ u` and `pr₂ ∘ u` of any representative `(u, z)`, for the complex orientation
of the Riemann sphere. A Möbius reparametrization has degree one, so they do not depend on the
representative. -/
def markedSphereBidegree :
    MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) → ℤ × ℤ :=
  Quotient.lift (fun p ↦
    (continuousDegree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (ContinuousMap.fst.comp p.1.toContinuousMap),
      continuousDegree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (ContinuousMap.snd.comp p.1.toContinuousMap))) <| by
    rintro _ ⟨u, z⟩ ⟨g, rfl⟩
    exact Prod.ext
      (ProjectiveSpecialLinearGroup.continuousDegree_reindex_complexManifoldOrientation_comp_smul
        _ (ContinuousMap.fst.comp u.toContinuousMap) g⁻¹)
      (ProjectiveSpecialLinearGroup.continuousDegree_reindex_complexManifoldOrientation_comp_smul
        _ (ContinuousMap.snd.comp u.toContinuousMap) g⁻¹)

/-- The bidegree of the class of `(u, z)` is the pair of mapping degrees of the components of the
continuous map `u`. -/
@[simp]
theorem markedSphereBidegree_mk (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ))
    (z : OnePoint ℂ) :
    markedSphereBidegree (Quotient.mk _ (u, z)) =
      (continuousDegree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (ContinuousMap.fst.comp u.toContinuousMap),
      continuousDegree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (ContinuousMap.snd.comp u.toContinuousMap)) :=
  (rfl)

/-- For a smooth sphere `u`, the bidegree of the class of `(u, z)` is the pair of smooth mapping
degrees of its components. -/
theorem markedSphereBidegree_mk_of_contMDiff
    {u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u) (z : OnePoint ℂ) :
    markedSphereBidegree (Quotient.mk _ (u, z)) =
      (degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (Prod.fst ∘ u),
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (Prod.snd ∘ u)) := by
  rw [markedSphereBidegree_mk]
  exact Prod.ext (continuousDegree_eq_degree
      (f := ContinuousMap.fst.comp u.toContinuousMap) _ _ (contMDiff_fst.comp hu))
    (continuousDegree_eq_degree
      (f := ContinuousMap.snd.comp u.toContinuousMap) _ _ (contMDiff_snd.comp hu))

/-- **The bidegree is locally constant** on the space of one-marked unparametrized spheres in
`S² × S²`, with the quotient of the compact-open topology. -/
theorem isLocallyConstant_markedSphereBidegree : IsLocallyConstant markedSphereBidegree := by
  rw [IsLocallyConstant.iff_continuous, isQuotientMap_quotient_mk'.continuous_iff]
  have hu : Continuous fun p : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) × OnePoint ℂ ↦
      p.1.toContinuousMap := NonconstantMap.continuous_toContinuousMap.comp continuous_fst
  exact ((isLocallyConstant_continuousDegree _ _).continuous.comp
      ((ContinuousMap.continuous_postcomp _).comp hu)).prodMk
    ((isLocallyConstant_continuousDegree _ _).continuous.comp
      ((ContinuousMap.continuous_postcomp _).comp hu))

/-- The spheres of the moduli space of bidegree `(m, n)` have bidegree `(m, n)`. -/
theorem markedSphereBidegree_eq_of_mem
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)} {m n : ℤ}
    {x : MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)}
    (hx : x ∈ bidegreeMarkedSphereModuli J m n) : markedSphereBidegree x = (m, n) := by
  induction x using Quotient.inductionOn with | h x =>
  obtain ⟨u, z⟩ := x
  obtain ⟨hu, -, hm, hn⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hx
  rw [markedSphereBidegree_mk_of_contMDiff hu, hm, hn]

/-- **Pseudoholomorphic spheres near a ruling sphere have its bidegree.** If `(u, z)` represents a
point of the moduli space of `J`-holomorphic spheres of bidegree `(m, n)`, then every smooth
`J`-holomorphic sphere `v` near `u` gives a point `[v, z]` of the same moduli space, since the
bidegree is locally constant. -/
theorem eventually_mk_mem_bidegreeMarkedSphereModuli
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)} {m n : ℤ}
    {u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z : OnePoint ℂ}
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) :
    ∀ᶠ v : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) in 𝓝 u,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ v →
        IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J v →
          Quotient.mk _ (v, z) ∈ bidegreeMarkedSphereModuli J m n := by
  have hc : Continuous fun v : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) ↦
      (Quotient.mk _ (v, z) :
        MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) :=
    continuous_quotient_mk'.comp (.prodMk_left z)
  filter_upwards [hc.tendsto u ((isLocallyConstant_markedSphereBidegree.isOpen_fiber
    (m, n)).mem_nhds (markedSphereBidegree_eq_of_mem hu))] with v hvd hvs hvh
  have hd := (markedSphereBidegree_mk_of_contMDiff hvs z).symm.trans hvd
  exact mk_mem_bidegreeMarkedSphereModuli_iff.2
    ⟨hvs, hvh, congrArg Prod.fst hd, congrArg Prod.snd hd⟩

end TauCeti
