/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Shriek.Lefschetz
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Thom
public import TauCeti.Topology.FiberBundle.Separation
public import TauCeti.Geometry.Symplectic.Manifold.Orientation

/-!
# The shriek map of the unit codisc bundle

Let `M` be a compact Riemannian manifold without boundary, modelled on a finite-dimensional real
normed space `E`, with unit codisc bundle `D*M = {‖p‖ ≤ 1}` and unit cosphere bundle
`S*M = {‖p‖ = 1}` (`TauCeti.CotangentBundle.codiscBundle`,
`TauCeti.CotangentBundle.cosphereBundle`). This file shows that `D*M` is a compact oriented
manifold with collared boundary `S*M`, in the sense in which shriek maps through Lefschetz duality
are defined (`TauCeti.HomologicalOrientation.shriekIntoRel`), and that for an orientation of `M`
the shriek map of the projection `π : D*M → M`,

`π_! = D_{D*M} ∘ π^* ∘ D_M⁻¹ : H_q(M; L) → H_{q + n}(D*M, S*M; L)`,  `n = dim M`,

is an isomorphism (`TauCeti.CotangentBundle.bijective_shriekIntoRel_codiscBundle`). This is the
Thom isomorphism of the cotangent criterion of Barraud, Damian, Humilière and Oancea (their
Proposition 5.9): there, for a domain `U ⊆ D*M`, the shriek map `π_{U!}` is `π_!` followed by the
codimension-zero shriek map `j_{U!}` of `U ⊆ D*M`, and
`TauCeti.HomologicalOrientation.subdomainShriek_shriekIntoRel` identifies the composite with the
shriek map of the projection of `U`.

The three inputs are the following.

* **The interior is oriented.** The open unit codisc bundle `{‖p‖ < 1}`
  (`TauCeti.CotangentBundle.openCodiscBundle`) is open in `T*M`, and `T*M` is oriented by its
  canonical symplectic form (`TauCeti.SmoothTwoForm.IsNondegenerate.orientation`), read in the
  charts of `T*M` with values in `E × E*` (`TauCeti.CotangentBundle.chartedSpaceProd`). Restricting
  gives the orientation `TauCeti.CotangentBundle.openCodiscOrientation` of the interior of `D*M`.
* **The boundary is collared.** The cosphere bundle is the sphere bundle of the fibre gauge
  `z ↦ ‖z.2‖` (`TauCeti.CotangentBundle.isFiberGauge_norm_snd`), so it is collared in the codisc
  bundle by shrinking along the rays (`TauCeti.IsFiberGauge.isCollared_inclusion_gaugeSphereBundle`,
  `TauCeti.CotangentBundle.isCollared_inclusion_cosphereBundle`), and its complement there is the
  open unit codisc bundle (`TauCeti.CotangentBundle.range_inclusion_openCodiscBundle`). It is a
  manifold of one dimension less (`TauCeti.CotangentBundle.instIsManifoldCosphereBundle`), as
  Lefschetz duality requires.
* **The projection is a homotopy equivalence**, with homotopy inverse the zero section
  (`TauCeti.CotangentBundle.codiscBundleProjHomotopyEquiv`), so it induces isomorphisms on
  cohomology.

With these, `π_!` is the composite of the inverse of Poincaré duality of `M`, the isomorphism
`π^*` and Lefschetz duality of `D*M` (`TauCeti.HomologicalOrientation.bijective_shriekIntoRel`).

## Main definitions

* `TauCeti.CotangentBundle.chartedSpaceProd`: the charts of `T*M` with values in `E × E*`.
* `TauCeti.CotangentBundle.openCodiscOrientation`: the symplectic orientation of the open unit
  codisc bundle.

## Main results

* `TauCeti.CotangentBundle.bijective_shriekIntoRel_codiscBundle`: the shriek map of the
  projection `D*M → M` is bijective.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.9 and its proof.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.43 (Lefschetz duality), and Section 4.D (the Thom isomorphism).
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

/-! ### The orientation of the interior and the shriek map -/

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The charts of the cotangent bundle of a manifold modelled on `E`, with values in `E × E*`
rather than in Mathlib's type synonym `ModelProd E E*`. Through them `T*M` and its open subsets
carry homological orientations (`TauCeti.HomologicalOrientation`) modelled on the normed space
`E × E*`. -/
abbrev chartedSpaceProd : ChartedSpace (E × (E →L[ℝ] ℝ)) (CotangentBundle 𝓘(ℝ, E) M) :=
  inferInstanceAs (ChartedSpace (ModelProd E (E →L[ℝ] ℝ)) _)

attribute [local instance] chartedSpaceProd

section Orientation

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The symplectic orientation of the open unit codisc bundle**: the homological orientation of
`{‖p‖ < 1}` restricted from the orientation of `T*M` by its canonical symplectic form
(`TauCeti.SmoothTwoForm.IsNondegenerate.orientation`), for `dim T*M = d + 1`. -/
def openCodiscOrientation {d : ℕ} (hd : finrank ℝ (E × (E →L[ℝ] ℝ)) = d + 1) :
    HomologicalOrientation (openCodiscBundle 𝓘(ℝ, E) M) (E × (E →L[ℝ] ℝ)) (d + 1) :=
  (((isSymplectic_symplecticForm (I := 𝓘(ℝ, E)) (M := M)).isNondegenerate.orientation
    hd).toHomologicalOrientation hd).comap (openCodiscBundle 𝓘(ℝ, E) M).isOpenEmbedding'

/-- The symplectic orientation of the open unit codisc bundle is the orientation of `T*M` by its
canonical symplectic form, restricted along the inclusion of `{‖p‖ < 1}`. -/
theorem openCodiscOrientation_eq_comap {d : ℕ} (hd : finrank ℝ (E × (E →L[ℝ] ℝ)) = d + 1) :
    openCodiscOrientation (M := M) hd =
      (((isSymplectic_symplecticForm (I := 𝓘(ℝ, E)) (M := M)).isNondegenerate.orientation
        hd).toHomologicalOrientation hd).comap (openCodiscBundle 𝓘(ℝ, E) M).isOpenEmbedding' :=
  (rfl)

end Orientation

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The shriek map of the unit codisc bundle is an isomorphism.** For a compact Riemannian
manifold `M` without boundary of dimension `n`, with a homological orientation, the shriek map of
the projection `π : D*M → M`,
`π_! = D_{D*M} ∘ π^* ∘ D_M⁻¹ : H_q(M; L) → H_{q'}(D*M, S*M; L)` for `p + q = n` and
`p + q' = dim T*M`, is bijective, for every abelian group `L`. Here `D*M` is oriented on its
interior by the canonical symplectic form (`TauCeti.CotangentBundle.openCodiscOrientation`) and
its boundary `S*M` is collared (`TauCeti.CotangentBundle.isCollared_inclusion_cosphereBundle`).
This is the Thom isomorphism through which Barraud, Damian, Humilière and Oancea read the shriek
maps of domains of `T*M` in their cotangent criterion. -/
theorem bijective_shriekIntoRel_codiscBundle [CompactSpace M] {n d : ℕ}
    (oM : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (hd : finrank ℝ (E × (E →L[ℝ] ℝ)) = d + 1) (L : ModuleCat.{0} ℤ) {p q q' : ℕ}
    (hq : p + q = n) (hq' : p + q' = d + 1) :
    Function.Bijective ((openCodiscOrientation hd).shriekIntoRel hd
      isOpenEmbedding_inclusion_openCodiscBundle range_inclusion_openCodiscBundle
      isCollared_inclusion_cosphereBundle oM hn L (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).toFun
      hq hq') := by
  -- `S*M` is a manifold of dimension `d`, one less than `T*M`; its manifold structure
  -- (`TauCeti.CotangentBundle.instIsManifoldCosphereBundle`) needs a smooth metric.
  refine (openCodiscOrientation hd).bijective_shriekIntoRel hd
    isOpenEmbedding_inclusion_openCodiscBundle range_inclusion_openCodiscBundle
    isCollared_inclusion_cosphereBundle oM hn L
    (G := Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
    (by rw [finrank_fin_fun, hd, Nat.add_sub_cancel])
    _ hq hq' ?_
  have := (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).isIso_singularCohomologyMap
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p
  exact ConcreteCategory.bijective_of_isIso _

end CotangentBundle

end TauCeti
