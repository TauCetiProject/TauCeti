/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Symplectic.Complex.CoordinateSpace
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Shriek
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import TauCeti.Topology.VectorBundle.Smul

/-!
# Example: a codisc tube in `T*S³` missing the zero section

The cotangent criterion of Barraud, Damian, Humilière and Oancea (their Proposition 5.9) asks of
a domain `U ⊆ T*Q` that the kernel of the direct map `i_{Q*}` not be contained in the kernel of
the shriek map `π_{U!}`. Nothing requires `U` to contain the zero section. This file realizes
their example on the round three-sphere `S³ ⊂ ℝ⁴`: a thin tube around the graph of a one-form
without zeros misses the zero section, and its map `π_{U!}` is bijective, so `ker π_{U!} = 0`.
Unqualified names below are in `TauCeti.Examples.ThreeSphereTube`.

* **`S³` carries a continuous one-form without zeros** (`exists_continuous_forall_ne_zero`): the
  standard contact form of the unit sphere of a symplectic vector space
  (`TauCeti.SymplecticForm.sphereContactForm`), a contact form for every linear symplectic form on
  `ℝ⁴` (`TauCeti.SymplecticForm.isContactForm_sphereContactForm`), so it vanishes nowhere. Here
  the symplectic form is the standard form of `ℂ²` transported along a linear isomorphism
  `ℂ² ≃ ℝ⁴`.
* **`S³` is orientable** (`nonempty_homologicalOrientation`), being simply connected.
* **The tube** (`exists_forall_snd_centeredCodiscMap_ne_zero_and_bijective`): after scaling a
  one-form without zeros (`TauCeti.CotangentBundle.exists_pos_forall_norm_smul_add_le_one_and_lt`),
  a codisc bundle `Ū = {‖p - σ‖ ≤ c}` around its graph lies in the unit codisc bundle `D*S³` and
  misses the zero section (`TauCeti.CotangentBundle.snd_centeredCodiscMap_ne_zero`), and its map
  `π_{U!}` is bijective
  (`TauCeti.CotangentBundle.bijective_subdomainShriek_shriekIntoRel_centeredCodiscMap`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.9, Proposition 5.13 and the
  remark that their theorems cover every domain containing the graph of a one-form.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Example 2.1.7 (the standard contact form on `S²ⁿ⁺¹`).
-/

public section

noncomputable section

open Bundle Metric Module TauCeti TauCeti.CotangentBundle
open scoped Manifold

namespace TauCeti.Examples.ThreeSphereTube

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

-- Charts of `T*S³` with values in `ℝ³ × (ℝ³)*`, through which the interior of `D*S³` carries
-- homological orientations.
attribute [local instance] chartedSpaceTotalSpaceProd

/-- **The three-sphere carries a continuous one-form without zeros.** The contact form of the unit
sphere `S³ ⊂ ℝ⁴` for a linear symplectic form on `ℝ⁴`, transported from the standard form of
`ℂ²`, is a continuous section of the cotangent bundle that vanishes nowhere. -/
theorem exists_continuous_forall_ne_zero :
    ∃ σ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x →L[ℝ] ℝ,
      (Continuous fun x ↦ (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (σ x) :
        CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) ∧ ∀ x, σ x ≠ 0 := by
  let e : (Fin 2 → ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_pi_fintype])
  let α := ((stdComplexPiSymplecticForm (Fin 2)).transport e).sphereContactForm 3
  refine ⟨SmoothForm.degreeOneEquiv α, (SmoothForm.degreeOneEquiv α).contMDiff.continuous,
    fun x h ↦ ?_⟩
  -- A contact form vanishes nowhere, and the section reads the form off at each point.
  obtain ⟨v, hv⟩ :=
    (SymplecticForm.isContactForm_sphereContactForm (n := 3) _).exists_ne_zero x
  exact hv (by rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, h, zero_apply])

/-- **The three-sphere is orientable**: being simply connected, it carries a homological
orientation. -/
theorem nonempty_homologicalOrientation :
    Nonempty (HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)) 3) :=
  have := simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by norm_num)
  HomologicalOrientation.nonempty_of_simplyConnectedSpace finrank_euclideanSpace_fin

/-- **A codisc tube in `T*S³` missing the zero section has bijective `π_{U!}`.** On the round
three-sphere there are a continuous one-form `σ` and a radius `c > 0` such that the codisc bundle
`Ū = {‖p - σ‖ ≤ c}` lies in `D*S³` and misses the zero section, and for every orientation of `S³`
and of the interior of `D*S³` the map `π_{U!} = j_{U!} ∘ π_!` is bijective. -/
theorem exists_forall_snd_centeredCodiscMap_ne_zero_and_bijective :
    ∃ (σ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x →L[ℝ] ℝ)
      (hσ : Continuous fun x ↦ (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (σ x) :
        CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      (c : ℝ) (hc : 0 < c) (hσc : ∀ x, ‖σ x‖ + c ≤ 1),
      (∀ z, (centeredCodiscMap hσ hc hσc z :
        CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).snd ≠ 0) ∧
      ∀ {d : ℕ}
        (oM : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (EuclideanSpace ℝ (Fin 3)) 3)
        (hd : finrank ℝ (EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) = d + 1)
        (o : HomologicalOrientation
          (openCodiscBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) (d + 1))
        (L : ModuleCat.{0} ℤ) {p q q' : ℕ} (hq : p + q = 3) (hq' : p + q' = d + 1),
        Function.Bijective fun y ↦
          subdomainShriek L
            ((centeredCodiscMap hσ hc hσc).continuous.isClosedEmbedding
              (injective_centeredCodiscMap hσ hc hσc))
            isOpenEmbedding_inclusion_openCodiscBundle isCollared_inclusion_cosphereBundle
            range_inclusion_openCodiscBundle
            (isOpenEmbedding_centeredCodiscMap_comp_inclusion hσ hc hσc)
            (range_centeredCodiscMap_comp_inclusion_subset hσ hc hσc) q'
            (o.shriekIntoRel hd isOpenEmbedding_inclusion_openCodiscBundle
              range_inclusion_openCodiscBundle isCollared_inclusion_cosphereBundle oM
              finrank_euclideanSpace_fin L
              (codiscBundleProjHomotopyEquiv (𝓡 3)
                (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).toFun hq hq' y) := by
  -- Scale a one-form without zeros so that a thin codisc bundle around it fits in `D*S³` and
  -- misses the zero section.
  obtain ⟨σ, hσ, hσ0⟩ := exists_continuous_forall_ne_zero
  obtain ⟨r, c, -, hc, h⟩ := exists_pos_forall_norm_smul_add_le_one_and_lt hσ hσ0
  have hrσ := continuous_const (y := r).smul_totalSpace hσ
  exact ⟨fun x ↦ r • σ x, hrσ, c, hc, fun x ↦ (h x).1,
    snd_centeredCodiscMap_ne_zero hrσ hc _ fun x ↦ (h x).2,
    fun oM hd o L _ _ _ hq hq' ↦ bijective_subdomainShriek_shriekIntoRel_centeredCodiscMap hrσ hc
      _ oM finrank_euclideanSpace_fin hd o L hq hq'⟩

end TauCeti.Examples.ThreeSphereTube
