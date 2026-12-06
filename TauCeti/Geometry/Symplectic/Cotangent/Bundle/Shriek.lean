/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Shriek.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Shriek.Sublevel
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.FiberBundle.ChartedSpaceProd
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
  charts of `T*M` with values in `E × E*` (`TauCeti.chartedSpaceTotalSpaceProd`). Restricting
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
`π^*` and Lefschetz duality of `D*M` (`TauCeti.HomologicalOrientation.bijective_shriekIntoRel`),
for any orientation of the interior of `D*M`.

For a continuous one-form `σ` and `0 < c` with `‖σ‖ + c ≤ 1`, let `Ū = {‖p - σ‖ ≤ c} ⊆ D*M` be
the codisc bundle of radius `c` centred at `σ` (`TauCeti.CotangentBundle.centeredCodiscMap`). Its
map `π_{U!} = j_{U!} ∘ π_!` in the cotangent criterion is bijective
(`TauCeti.CotangentBundle.bijective_subdomainShriek_shriekIntoRel_centeredCodiscMap`): it is the
shriek map of the projection `Ū → M`
(`TauCeti.HomologicalOrientation.subdomainShriek_shriekIntoRel`), and `Ū` is a copy of `D*M` over
`M`. So `ker π_{U!} = 0`. This holds also when `c < ‖σ‖`
everywhere, so that `Ū` misses the zero section
(`TauCeti.CotangentBundle.snd_centeredCodiscMap_ne_zero`), for instance for a suitably scaled
one-form without zeros, which exists on `S³`: the criterion's shriek condition is not confined to
domains containing the zero section (Barraud, Damian, Humilière and Oancea, Proposition 5.13).

For a smooth `F : T*M → ℝ` with regular value `c` and compact sublevel `Ū = {F ≤ c}`, the closure
of the domain `U = {F < c}` bounded by the hypersurface `F⁻¹(c)`, the shriek map
`π_{U!} : H_q(M; L) → H_{q'}(Ū, F⁻¹(c); L)` of the projection `Ū → M` is defined through Lefschetz
duality of `Ū`, with `U` oriented by the symplectic form. If `φ : S → T*M` maps a closed oriented
manifold of dimension `dim M` into `Ū` and `(π ∘ φ)_*[S] = k • [M]`, then its kernel is `k`-torsion
(`TauCeti.CotangentBundle.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero`), Proposition 5.13 of
Barraud, Damian, Humilière and Oancea for the domains of their Theorem 5.10.

## Main definitions

* `TauCeti.CotangentBundle.openCodiscOrientation`: the symplectic orientation of the open unit
  codisc bundle.

## Main results

* `TauCeti.CotangentBundle.bijective_shriekIntoRel_codiscBundle`: the shriek map of the
  projection `D*M → M` is bijective.
* `TauCeti.CotangentBundle.bijective_subdomainShriek_shriekIntoRel_centeredCodiscMap`: the map
  `π_{U!}` of a codisc bundle centred at a one-form is bijective.
* `TauCeti.CotangentBundle.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero`: the kernel of the map
  `π_{U!}` of a domain bounded by a regular level is annihilated by the degree `k` of `π ∘ φ`, so it
  is torsion when `k ≠ 0`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.9 and its proof,
  Proposition 5.13, and Theorem 5.10.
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

-- Charts of `T*M` with values in `E × E*`, through which `T*M` and its open subsets carry
-- homological orientations modelled on the normed space `E × E*`.
attribute [local instance] chartedSpaceTotalSpaceProd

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
`p + q' = dim T*M`, is bijective, for every abelian group `L` and every homological orientation
`o` of the interior of `D*M`, such as its orientation by the canonical symplectic form
(`TauCeti.CotangentBundle.openCodiscOrientation`). Here the boundary `S*M` of `D*M` is collared
(`TauCeti.CotangentBundle.isCollared_inclusion_cosphereBundle`). This is the Thom isomorphism
through which Barraud, Damian, Humilière and Oancea read the shriek maps of domains of `T*M` in
their cotangent criterion. -/
theorem bijective_shriekIntoRel_codiscBundle [CompactSpace M] {n d : ℕ}
    (oM : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (hd : finrank ℝ (E × (E →L[ℝ] ℝ)) = d + 1)
    (o : HomologicalOrientation (openCodiscBundle 𝓘(ℝ, E) M) (E × (E →L[ℝ] ℝ)) (d + 1))
    (L : ModuleCat.{0} ℤ) {p q q' : ℕ} (hq : p + q = n) (hq' : p + q' = d + 1) :
    Function.Bijective (o.shriekIntoRel hd
      isOpenEmbedding_inclusion_openCodiscBundle range_inclusion_openCodiscBundle
      isCollared_inclusion_cosphereBundle oM hn L (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).toFun
      hq hq') := by
  -- `S*M` is a manifold of dimension `d`, one less than `T*M`; its manifold structure
  -- (`TauCeti.CotangentBundle.instIsManifoldCosphereBundle`) needs a smooth metric.
  refine o.bijective_shriekIntoRel hd
    isOpenEmbedding_inclusion_openCodiscBundle range_inclusion_openCodiscBundle
    isCollared_inclusion_cosphereBundle oM hn L
    (G := Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
    (by rw [finrank_fin_fun, hd, Nat.add_sub_cancel])
    _ hq hq' ?_
  have := (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).isIso_singularCohomologyMap
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p
  exact ConcreteCategory.bijective_of_isIso _

/-! ### The shriek map of a codisc bundle centred at a one-form -/

section Centered

variable {σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ}
  (hσ : Continuous fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (σ x) : CotangentBundle 𝓘(ℝ, E) M))
  {c : ℝ} (hc : 0 < c) (hσc : ∀ x, ‖σ x‖ + c ≤ 1)

/-- **The shriek map `π_{U!}` of a codisc bundle centred at a one-form is an isomorphism.** Let
`M` be a compact oriented Riemannian manifold without boundary of dimension `n`, `σ` a continuous
one-form and `0 < c` with `‖σ‖ + c ≤ 1`, and let `Ū = {‖p - σ‖ ≤ c} ⊆ D*M` be the codisc bundle of
radius `c` centred at `σ`, embedded by `TauCeti.CotangentBundle.centeredCodiscMap`. For any
orientation `o` of the interior of `D*M`, such as `TauCeti.CotangentBundle.openCodiscOrientation`,
the Thom isomorphism `π_! : H_q(M; L) → H_{q'}(D*M, S*M; L)`
followed by the codimension-zero shriek map `j_{U!} : H_{q'}(D*M, S*M; L) → H_{q'}(Ū, ∂U; L)`
(`TauCeti.subdomainShriek`) is bijective, for every abelian group `L`: it is the shriek map of the
projection `Ū → M`, a homotopy equivalence. So its kernel vanishes, also when `Ū` misses the zero
section (`TauCeti.CotangentBundle.snd_centeredCodiscMap_ne_zero`); compare Barraud, Damian,
Humilière and Oancea, Proposition 5.13. -/
theorem bijective_subdomainShriek_shriekIntoRel_centeredCodiscMap [CompactSpace M] {n d : ℕ}
    (oM : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (hd : finrank ℝ (E × (E →L[ℝ] ℝ)) = d + 1)
    (o : HomologicalOrientation (openCodiscBundle 𝓘(ℝ, E) M) (E × (E →L[ℝ] ℝ)) (d + 1))
    (L : ModuleCat.{0} ℤ) {p q q' : ℕ} (hq : p + q = n) (hq' : p + q' = d + 1) :
    Function.Bijective fun y ↦
      subdomainShriek L ((centeredCodiscMap hσ hc hσc).continuous.isClosedEmbedding
          (injective_centeredCodiscMap hσ hc hσc))
        isOpenEmbedding_inclusion_openCodiscBundle isCollared_inclusion_cosphereBundle
        range_inclusion_openCodiscBundle
        (isOpenEmbedding_centeredCodiscMap_comp_inclusion hσ hc hσc)
        (range_centeredCodiscMap_comp_inclusion_subset hσ hc hσc) q'
        (o.shriekIntoRel hd isOpenEmbedding_inclusion_openCodiscBundle
          range_inclusion_openCodiscBundle isCollared_inclusion_cosphereBundle oM hn L
          (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).toFun hq hq' y) := by
  -- `j_{U!} ∘ π_!` is the shriek map of `π ∘ g`, and `π ∘ g` is the projection of `D*M`.
  have hcomp : (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).toFun.comp (centeredCodiscMap hσ hc hσc) =
      (codiscBundleProjHomotopyEquiv 𝓘(ℝ, E) M).toFun := by
    ext z
    rw [ContinuousMap.comp_apply]
    exact (codiscBundleProjHomotopyEquiv_apply _).trans
      ((proj_centeredCodiscMap hσ hc hσc z).trans (codiscBundleProjHomotopyEquiv_apply z).symm)
  -- The interior of `Ū` is named as an open subset, whose charts come from those of `T*M`.
  simp_rw [o.subdomainShriek_shriekIntoRel
    (V := openCodiscBundle 𝓘(ℝ, E) M) hd
    isOpenEmbedding_inclusion_openCodiscBundle range_inclusion_openCodiscBundle
    isCollared_inclusion_cosphereBundle (injective_centeredCodiscMap hσ hc hσc)
    isOpenEmbedding_inclusion_openCodiscBundle range_inclusion_openCodiscBundle
    isCollared_inclusion_cosphereBundle (isOpenEmbedding_centeredOpenCodiscMap hσ hc hσc)
    (inclusion_comp_centeredOpenCodiscMap hσ hc hσc) L oM hn _ hq hq', hcomp]
  exact bijective_shriekIntoRel_codiscBundle oM hn hd
    (o.comap (isOpenEmbedding_centeredOpenCodiscMap hσ hc hσc)) L hq hq'

end Centered

/-! ### The shriek map of a regular sublevel -/

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The kernel of `π_{U!}` for a domain bounded by a regular level is `k`-torsion**
(Barraud–Damian–Humilière–Oancea, Proposition 5.13). Let `M` be a closed oriented manifold of
dimension `n` and `F : T*M → ℝ` smooth, with regular value `c` and compact sublevel
`Ū = {F ≤ c}`, the closure of the domain `U = {F < c}` bounded by the hypersurface `F⁻¹(c)`.
Orient `U` by the canonical symplectic form of `T*M`. Let `φ : S → T*M` be a continuous map from a
closed oriented `n`-manifold with `F ≤ c` on `φ(S)` and `(π ∘ φ)_*[S] = k • [M]`, for the
projection `π : T*M → M`. Then every class `y ∈ H_q(M; L)` killed by the shriek map
`π_{U!} : H_q(M; L) → H_{q'}(Ū, F⁻¹(c); L)` of the projection `Ū → M` satisfies `k • y = 0`. -/
theorem zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero [CompactSpace M] {n d : ℕ}
    (oM : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (hd : finrank ℝ (E × (E →L[ℝ] ℝ)) = d + 1) {F : CotangentBundle 𝓘(ℝ, E) M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F) {c : ℝ}
    [CompactSpace {z | F z ≤ c}] (hc : IsRegularValue (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) F c)
    {U : TopologicalSpace.Opens (CotangentBundle 𝓘(ℝ, E) M)} (hU : ∀ z, z ∈ U ↔ F z < c)
    {S H : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [ChartedSpace H S]
    (oS : HomologicalOrientation S H n) (hl : finrank ℝ H = n) (L : ModuleCat.{0} ℤ)
    {p q q' : ℕ} (φ : C(S, CotangentBundle 𝓘(ℝ, E) M)) (hφ : ∀ s, F (φ s) ≤ c)
    (hq : p + q = n) (hq' : p + q' = d + 1) {k : ℤ}
    (hk : oS.mapFundamentalClass hl
        ((⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
          C(CotangentBundle 𝓘(ℝ, E) M, M)).comp φ) = k • oM.fundamentalClass hn)
    {y : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj
      (TopCat.of M)}
    (hy : ((((isSymplectic_symplecticForm (I := 𝓘(ℝ, E)) (M := M)).isNondegenerate.orientation
        hd).toHomologicalOrientation hd).comap U.isOpenEmbedding').shriekIntoRel hd
      (.inclusion (fun z hz ↦ ((hU z).1 hz).le) (U.isOpen.preimage continuous_subtypeVal))
      (range_inclusion_eq_compl_range_levelInclusion hU _)
      (isCollared_levelInclusion_of_compactSpace hF hc) oM hn L
      ((⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
        C(CotangentBundle 𝓘(ℝ, E) M, M)).restrict {z | F z ≤ c}) hq hq' y = 0) :
    k • y = 0 :=
  HomologicalOrientation.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero hF hc hU _ hd hd oM hn
    oS hl L _ φ hφ hq hq' hk hy

end CotangentBundle

end TauCeti
