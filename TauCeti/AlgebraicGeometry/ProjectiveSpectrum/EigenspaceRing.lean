/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.RingTheory.GradedAlgebra.EigenspaceRing.Away

/-!
# The standard charts of `Proj` of the graded ring of eigenspaces

Let `B` be a commutative `E`-algebra with an endomorphism `φ`, let `π : E`, and let
`P = ⨁ₙ B^{φ = πⁿ}` be the graded ring `AlgHom.eigenspaceRing φ π`. For `f ∈ B^{φ = πᵈ}` with
`d > 0`, the standard open `D₊(f Xᵈ)` of `Proj P` is the spectrum of the ring `B[1/f]^{φ = 1}`.
For the ring `B` of analytic functions on the punctured disc `𝒴` with its Frobenius, `Proj P` is
the schematic Fargues–Fontaine curve, and these are its affine charts.

## Main definitions

* `TauCeti.eigenspaceRingChart`: the open immersion `Spec B[1/f]^{φ = 1} ⟶ Proj P`.

## Main results

* `TauCeti.eigenspaceRingChart_def`: the chart in terms of `AlgebraicGeometry.Proj.awayι`.
* `TauCeti.opensRange_eigenspaceRingChart`: its image is `D₊(f Xᵈ)`.
* `TauCeti.SpecMap_eigenspaceRingChart`: compatibility of the charts of `f` and of a product `f * g`
  with the restriction map `B[1/f]^{φ = 1} → B[1/fg]^{φ = 1}`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition II.2.7 and its proof.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018).
-/

public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial

universe u

namespace TauCeti

variable {E : Type*} {B L : Type u} [CommRing E] [CommRing B] [CommRing L] [Algebra E B]
  [Algebra B L] [Algebra E L] [IsScalarTower E B L] {φ : B →ₐ[E] B} {φ' : L →ₐ[E] L} {π : E}
  {d : ℕ} {f : φ.eigenspaceRing π} [IsLocalization.Away ((f : B[X]).coeff d) L]

/-- **The affine charts of `Proj` of `⨁ₙ B^{φ = πⁿ}`.** For `f ∈ B^{φ = πᵈ}` with `d > 0` and
`L = B[1/f]`, the open immersion `Spec B[1/f]^{φ = 1} ⟶ Proj (⨁ₙ B^{φ = πⁿ})` onto `D₊(f Xᵈ)`. -/
noncomputable def eigenspaceRingChart
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hd : 0 < d) :
    Spec (.of (AlgHom.equalizer φ' (AlgHom.id E L))) ⟶ Proj (φ.eigenspaceRingGrade π) :=
  Spec.map (eigenspaceRingAwayEquiv hφ' hf).toRingEquiv.toCommRingCatIso.hom ≫
    Proj.awayι (φ.eigenspaceRingGrade π) f hf hd

/-- The chart is the isomorphism `Spec B[1/f]^{φ = 1} ≅ Spec P_(f Xᵈ)` given by
`TauCeti.eigenspaceRingAwayEquiv`, followed by `AlgebraicGeometry.Proj.awayι`. -/
theorem eigenspaceRingChart_def
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hd : 0 < d) :
    eigenspaceRingChart hφ' hf hd =
      Spec.map (eigenspaceRingAwayEquiv hφ' hf).toRingEquiv.toCommRingCatIso.hom ≫
        Proj.awayι (φ.eigenspaceRingGrade π) f hf hd :=
  (rfl)

instance (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hd : 0 < d) :
    IsOpenImmersion (eigenspaceRingChart hφ' hf hd) := by
  rw [eigenspaceRingChart_def]
  infer_instance

/-- The image of the chart is the standard open `D₊(f Xᵈ)`. -/
@[simp]
theorem opensRange_eigenspaceRingChart
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hd : 0 < d) :
    (eigenspaceRingChart hφ' hf hd).opensRange =
      Proj.basicOpen (φ.eigenspaceRingGrade π) f := by
  simp only [eigenspaceRingChart_def, Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

/-- **The overlaps of the charts.** Let `L = B[1/f]` and `L' = B[1/x]` for a product `x = f * g`
of homogeneous elements, where `x` is homogeneous of degree `m > 0`. The chart of `x` is the
composite of the chart of `f` with the morphism of spectra induced by a homomorphism
`θ : L^{φ = 1} → L'^{φ = 1}` that restricts a homomorphism `ψ : L → L'` of `B`-algebras. As `m` is
not required to be written as `d + e`, the same chart of `x` serves for both factors `f` and `g`. -/
theorem SpecMap_eigenspaceRingChart {L' : Type u} [CommRing L'] [Algebra B L'] [Algebra E L']
    [IsScalarTower E B L'] {φ'' : L' →ₐ[E] L'} {e m : ℕ} {g x : φ.eigenspaceRing π}
    [IsLocalization.Away ((x : B[X]).coeff m) L']
    (hφ' : ∀ b, φ' (algebraMap B L b) = algebraMap B L (φ b))
    (hφ'' : ∀ b, φ'' (algebraMap B L' b) = algebraMap B L' (φ b)) (ψ : L →ₐ[B] L')
    (θ : AlgHom.equalizer φ' (AlgHom.id E L) →+* AlgHom.equalizer φ'' (AlgHom.id E L'))
    (hθ : ∀ y, (θ y : L') = ψ y)
    (hf : f ∈ φ.eigenspaceRingGrade π d) (hd : 0 < d) (hg : g ∈ φ.eigenspaceRingGrade π e)
    (hxm : x ∈ φ.eigenspaceRingGrade π m) (hm : 0 < m) (hx : x = f * g) :
    Spec.map (CommRingCat.ofHom θ) ≫ eigenspaceRingChart hφ' hf hd =
      eigenspaceRingChart hφ'' hxm hm := by
  -- the inclusion of `D₊(x)` does not depend on whether `x` is regarded as an element of degree
  -- `m` or of degree `d + e`
  have hxde : x ∈ φ.eigenspaceRingGrade π (d + e) := hx ▸ SetLike.mul_mem_graded hf hg
  have hι : Proj.awayι (φ.eigenspaceRingGrade π) x hxm hm =
      Proj.awayι (φ.eigenspaceRingGrade π) x hxde (Nat.add_pos_left hd e) := by
    rw [Proj.awayι, Proj.awayι, Iso.inv_comp_eq, Proj.basicOpenIsoSpec_hom,
      ← Proj.basicOpenIsoSpec_hom _ x hxde (Nat.add_pos_left hd e), Iso.hom_inv_id_assoc]
  rw [eigenspaceRingChart_def, eigenspaceRingChart_def, hι,
    ← Proj.SpecMap_awayMap_awayι (φ.eigenspaceRingGrade π) hf hd hg hx, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc]
  -- it remains to compare two ring homomorphisms `P_(f) → L'^{φ = 1}`
  refine congrArg (Spec.map · ≫ _) (CommRingCat.hom_ext (RingHom.ext fun z ↦ Subtype.ext ?_))
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingEquiv.toCommRingCatIso_hom,
    RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, eigenspaceRingAwayEquiv_apply,
    hθ]
  exact (eigenspaceRingAwayLift_awayMap hφ' hφ'' ψ hf hg hxm hx _ _ z).symm

end TauCeti
