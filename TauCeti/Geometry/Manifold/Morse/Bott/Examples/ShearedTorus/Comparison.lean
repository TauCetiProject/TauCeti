/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.ShearedTorus.SpectralSequence
public import TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Naturality

/-!
# The sheared and the symmetric torus have isomorphic critical-value spectral sequences

The Bott model `TauCeti.BottChainData.shearedTorus` of `cos θ` on the torus has the minimum circle
`C₀` at level `0` and the maximum circle `C₁` at level `1`, and its Bott differential is
`D_F (x, y) = (∂ x + F y, -∂ y)` for the trajectory correspondence `F` from `C₁` to `C₀`. For a map
`P` raising the degree by one with `∂ P + P ∂ = F - G`, the shear `Φ (x, y) = (x + P y, y)` is an
isomorphism of Bott complexes from `D_F` to `D_G`
(`TauCeti.BottChainData.shearedTorusComplexIso`). The sheared metric has `F = (R_A)_* - id` and the
symmetric metric `G = 0`, and `P` is the prism of the rotation, so this compares the two metrics.

This file shows that `Φ` is a filtered comparison map. Both `Φ` and its inverse `(x - P y, y)` only
add to the lower circle `C₀` a multiple of the chain on the upper circle `C₁`, so they carry every
sublevel into itself (`TauCeti.BottChainData.mapsSublevel_shearedTorusComplexIso_hom`,
`TauCeti.BottChainData.mapsSublevel_shearedTorusComplexIso_inv`). Hence they induce mutually
inverse isomorphisms of the critical-value spectral sequences of the two models
(`TauCeti.BottChainData.shearedTorusSpectralSequenceIso`), for the cut values `q - 1` of
`TauCeti.BottChainData.shearedTorusSpectralSequence`.

Each band `Ioc (q - 1) q` contains at most one of the two circles, and on a single circle `Φ` is the
identity: it is `(x, 0) ↦ (x, 0)` on `C₀`, and on `C₁` the part on `C₁` of `Φ (0, y) = (P y, y)`
is `y`. So on the Bott complex of every band the chain map induced by `Φ` is the identity on
underlying chains (`TauCeti.BottChainData.bandMap_shearedTorusComplexIso_hom_f_apply_coe`). By the
general naturality results, on the first page the isomorphism of spectral sequences is then the map
in homology of this chain map
(`TauCeti.BottChainData.spectralSequenceFirstPageXIso_hom_naturality`), and on the abutment it is
the map in homology of `Φ`
(`TauCeti.BottChainData.filtrationAbutmentIso_hom_naturality`); this file does not restate these
identifications for the shear.

So the symmetric and the sheared metric have isomorphic spectral sequences, through an isomorphism
induced by an actual filtered chain map, although the trajectory correspondence `F` vanishes on
chains for the first and not for the second.

## Main results

* `TauCeti.BottChainData.mapsSublevel_shearedTorusComplexIso_hom`,
  `TauCeti.BottChainData.mapsSublevel_shearedTorusComplexIso_inv`: the shear and its inverse carry
  every sublevel into itself.
* `TauCeti.BottChainData.shearedTorusSpectralSequenceIso`: the isomorphism of critical-value
  spectral sequences induced by the shear.
* `TauCeti.BottChainData.bandMap_shearedTorusComplexIso_hom_f_apply_coe`: on each band the shear
  induces the identity on chains.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.5 (invariance of the Morse–Bott complex) and §6.4 (the
  filtrations of the Morse–Bott complex and their spectral sequences).
-/

public section

open CategoryTheory HomologicalComplex Set

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] {N : Type*} [AddCommGroup N] [Module R N]
  (boundary : N →ₗ[R] N) (hboundary : boundary ∘ₗ boundary = 0) (F G : N →ₗ[R] N)
  (hF : boundary ∘ₗ F = F ∘ₗ boundary) (hG : boundary ∘ₗ G = G ∘ₗ boundary)
  (S : ℤ → Submodule R N) (hboundaryS : ∀ j, ∀ x ∈ S j, boundary x ∈ S (j - 1))
  (hFS : ∀ j, ∀ x ∈ S j, F x ∈ S j) (hGS : ∀ j, ∀ x ∈ S j, G x ∈ S j) {P : N →ₗ[R] N}
  (hPS : ∀ j, ∀ x ∈ S j, P x ∈ S (j + 1)) (hP : boundary ∘ₗ P + P ∘ₗ boundary = F - G)

/-- If a chain vanishes on the circles of level above `b`, so do its images under the shear and its
inverse: on `C₁` both keep the chain, and on `C₀` they add to it a multiple of the chain on `C₁`,
which vanishes as soon as `C₀` lies above `b`, since `C₁` lies higher. -/
private theorem shear_eq_zero_of_lt {b : ℝ} {x : Fin 2 → N}
    (hx : ∀ C : Fin 2, b < (((C : ℕ) : ℤ) : ℝ) → x C = 0) (D : Fin 2)
    (hD : b < (((D : ℕ) : ℤ) : ℝ)) :
    shearedTorusShear P x D = 0 ∧ (shearedTorusShear P).symm x D = 0 := by
  have h₁ : b < 0 → x 0 = 0 ∧ x 1 = 0 := fun hb ↦
    ⟨hx 0 (by simpa using hb), hx 1 (by simp only [Fin.val_one]; push_cast; linarith)⟩
  fin_cases D
  · obtain ⟨h₀, h₁⟩ := h₁ (by simpa using hD)
    simp [h₀, h₁]
  · have h₁ := hx 1 hD
    simp [h₁]

/-- **The shear carries every sublevel into itself.** A chain supported on the circles of level at
most `b` is sent by `Φ (x, y) = (x + P y, y)` to a chain supported on the same circles. -/
theorem mapsSublevel_shearedTorusComplexIso_hom (b : ℝ) :
    MapsSublevel (fun C : Fin 2 ↦ (((C : ℕ) : ℤ) : ℝ)) (fun C : Fin 2 ↦ (((C : ℕ) : ℤ) : ℝ))
      (shearedTorusComplexIso boundary hboundary F G hF hG S hboundaryS hFS hGS hPS hP).hom b b :=
  (mapsSublevel_iff _ _).2 fun k x hx D hD ↦ (shearedTorusComplexIso_hom_f_apply boundary
    hboundary F G hF hG S hboundaryS hFS hGS hPS hP k x ▸ shear_eq_zero_of_lt hx D hD).1

/-- **The inverse shear carries every sublevel into itself.** A chain supported on the circles of
level at most `b` is sent by `Φ⁻¹ (x, y) = (x - P y, y)` to a chain supported on the same
circles. -/
theorem mapsSublevel_shearedTorusComplexIso_inv (b : ℝ) :
    MapsSublevel (fun C : Fin 2 ↦ (((C : ℕ) : ℤ) : ℝ)) (fun C : Fin 2 ↦ (((C : ℕ) : ℤ) : ℝ))
      (shearedTorusComplexIso boundary hboundary F G hF hG S hboundaryS hFS hGS hPS hP).inv b b :=
  (mapsSublevel_iff _ _).2 fun k x hx D hD ↦ (shearedTorusComplexIso_inv_f_apply boundary
    hboundary F G hF hG S hboundaryS hFS hGS hPS hP k x ▸ shear_eq_zero_of_lt hx D hD).2

/-- **The shear induces an isomorphism of critical-value spectral sequences.** If
`∂ P + P ∂ = F - G` for a map `P` raising the degree by one, the shear `Φ (x, y) = (x + P y, y)` and
its inverse induce mutually inverse isomorphisms between the critical-value spectral sequences of
the torus models with correspondences `F` and `G`. For the sheared metric, `F = (R_A)_* - id` and
`P` is the rotation prism, and for the symmetric metric `G = 0`. -/
noncomputable def shearedTorusSpectralSequenceIso :
    shearedTorusSpectralSequence boundary hboundary F hF S hboundaryS hFS ≅
      shearedTorusSpectralSequence boundary hboundary G hG S hboundaryS hGS :=
  spectralSequenceIso _ _ _ _
    (shearedTorusComplexIso boundary hboundary F G hF hG S hboundaryS hFS hGS hPS hP)
    (fun _ ↦ mapsSublevel_shearedTorusComplexIso_hom boundary hboundary F G hF hG S hboundaryS hFS
      hGS hPS hP _)
    (fun _ ↦ mapsSublevel_shearedTorusComplexIso_inv boundary hboundary F G hF hG S hboundaryS hFS
      hGS hPS hP _)

/-- The isomorphism of spectral sequences induced by the shear is the morphism of critical-value
spectral sequences induced by the shear. -/
@[simp]
theorem shearedTorusSpectralSequenceIso_hom :
    (shearedTorusSpectralSequenceIso boundary hboundary F G hF hG S hboundaryS hFS hGS hPS
        hP).hom =
      spectralSequenceMap _ _
        (shearedTorusComplexIso boundary hboundary F G hF hG S hboundaryS hFS hGS hPS hP).hom
        (monotone_intCast_sub 1) (monotone_intCast_sub 1)
        (fun _ ↦ mapsSublevel_shearedTorusComplexIso_hom boundary hboundary F G hF hG S
          hboundaryS hFS hGS hPS hP _) :=
  spectralSequenceIso_hom ..

/-- The inverse of the isomorphism of spectral sequences induced by the shear is the morphism of
critical-value spectral sequences induced by the inverse shear. -/
@[simp]
theorem shearedTorusSpectralSequenceIso_inv :
    (shearedTorusSpectralSequenceIso boundary hboundary F G hF hG S hboundaryS hFS hGS hPS
        hP).inv =
      spectralSequenceMap _ _
        (shearedTorusComplexIso boundary hboundary F G hF hG S hboundaryS hFS hGS hPS hP).inv
        (monotone_intCast_sub 1) (monotone_intCast_sub 1)
        (fun _ ↦ mapsSublevel_shearedTorusComplexIso_inv boundary hboundary F G hF hG S
          hboundaryS hFS hGS hPS hP _) :=
  spectralSequenceIso_inv ..

/-- **On each band the shear is the identity.** The band `Ioc (q - 1) q` contains at most one of
the two circles, and on a single circle the shear `Φ (x, y) = (x + P y, y)` followed by the
restriction to that circle is the identity, so the chain map of bands induced by `Φ` sends every
chain of the band to itself. -/
@[simp]
theorem bandMap_shearedTorusComplexIso_hom_f_apply_coe (q k : ℤ)
    (x : ((shearedTorus boundary hboundary F hF).restrict
      (fun C ↦ (((C : ℕ) : ℤ) : ℝ) ∈ Ioc ((q : ℝ) - 1) (((q + 1 : ℤ) : ℝ) - 1))
      ((shearedTorus boundary hboundary F hF).pushforward_comp_pushforward_eq_zero_of_ordConnected
        _ (shearedTorus_pushforward_eq_zero_of_intCast_le boundary hboundary F hF) _)).totalDegree
          (restrictGrading
            (fun C ↦ (((C : ℕ) : ℤ) : ℝ) ∈ Ioc ((q : ℝ) - 1) (((q + 1 : ℤ) : ℝ) - 1))
            fun _ ↦ S) k) :
    (((bandMap (shearedTorus_pushforward_eq_zero_of_intCast_le boundary hboundary F hF)
        (shearedTorus_pushforward_eq_zero_of_intCast_le boundary hboundary G hG)
        (shearedTorusComplexIso boundary hboundary F G hF hG S hboundaryS hFS hGS hPS hP).hom
        (monotone_intCast_sub 1 (Int.le_add_one le_rfl))
        (monotone_intCast_sub 1 (Int.le_add_one le_rfl))
        (mapsSublevel_shearedTorusComplexIso_hom boundary hboundary F G hF hG S hboundaryS hFS
          hGS hPS hP _)
        (mapsSublevel_shearedTorusComplexIso_hom boundary hboundary F G hF hG S hboundaryS hFS
          hGS hPS hP _)).f k).hom x :
        ((shearedTorus boundary hboundary G hG).restrict
          (fun C ↦ (((C : ℕ) : ℤ) : ℝ) ∈ Ioc ((q : ℝ) - 1) (((q + 1 : ℤ) : ℝ) - 1))
          (pushforward_comp_pushforward_eq_zero_of_ordConnected (shearedTorus boundary hboundary G
            hG) _ (shearedTorus_pushforward_eq_zero_of_intCast_le boundary hboundary G hG)
              _)).totalDegree
          (restrictGrading
            (fun C ↦ (((C : ℕ) : ℤ) : ℝ) ∈ Ioc ((q : ℝ) - 1) (((q + 1 : ℤ) : ℝ) - 1))
            fun _ ↦ S) k).val = x.val := by
  -- The chain `x` is an element of a term of `complexOn`, which is the total-degree piece only up
  -- to unfolding, so the band map is rewritten through `Eq.trans`.
  refine (bandMap_f_apply_coe _ _ _ _ _ _ _ k x).trans ?_
  refine (congrArg (restrictProj R _) (shearedTorusComplexIso_hom_f_apply boundary hboundary F G hF
    hG S hboundaryS hFS hGS hPS hP k (Submodule.inclusion _ x))).trans ?_
  have hx := fun C hC ↦
    (shearedTorus boundary hboundary F hF).apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property
      (C := C) hC
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp only [restrictProj_apply, Submodule.coe_inclusion]
  · -- on `C₀`, the band contains `C₀` exactly for `q = 0`, and then not `C₁`
    split_ifs with h₀
    · rw [shearedTorusShear_apply_zero, hx 1 fun h₁ ↦ ?_, map_zero, add_zero]
      rw [intCast_mem_Ioc_sub_one_add_one_sub_one_iff] at h₀ h₁
      omega
    · exact (hx 0 h₀).symm
  · split_ifs with h₁
    · exact shearedTorusShear_apply_one P _
    · exact (hx 1 h₁).symm

end BottChainData

end TauCeti
