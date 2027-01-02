/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Commutative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.SecondCohomology.Basic

/-!
# The second cohomology of the deformation complex for a commutative structure group

Let `P → B` be a smooth principal `G`-bundle whose structure group `G` is commutative, with Lie
algebra `𝔤`, and let `A` be a connection form on `P`. The tensorial forms are the `𝔤`-valued
forms on the base (`TauCeti.PrincipalBundle.adTensorialFormsEquiv`), and the covariant exterior
derivative `d_A` is the exterior derivative of `𝔤`-valued forms
(`TauCeti.PrincipalBundle.adTensorialFormsEquiv_adCovariantExtDeriv`), so a tensorial two-form is
`d_A b` exactly when its `𝔤`-valued form is exact
(`TauCeti.PrincipalBundle.mem_range_adCovariantExtDeriv_iff_of_isMulCommutative`). So the second
cohomology `H²_A(B; ad P) = Ω²(B; ad P) / im d_A` (`TauCeti.PrincipalBundle.adCohomologyTwo`) is
the space of `𝔤`-valued two-forms on `B` modulo the exact ones. Over a base of dimension at most
two every two-form is closed, and in a basis of `𝔤` indexed by `ι` this is

`H²_A(B; ad P) ≃ H²_dR(B)^ι`

(`TauCeti.PrincipalBundle.adCohomologyTwoEquivPi`), for every connection form `A`, flat or not.

On a closed connected oriented surface `H²_dR(B)` is a line
(`TauCeti.finrank_deRhamCohomology_top`), so `dim H²_A = dim 𝔤`
(`TauCeti.PrincipalBundle.finrank_adCohomologyTwo_eq_finrank_of_isMulCommutative`), which is also
the dimension of the space `H⁰_A` of parallel sections of `ad P`
(`TauCeti.PrincipalBundle.finrank_ker_adCovariantDeriv_of_isMulCommutative`): `dim H² = dim H⁰`,
as Poincaré duality for the trivial flat bundle `ad P = B × 𝔤` predicts. Over a surface of genus
`g` the Euler characteristic of the deformation complex is
`dim H⁰_A - dim H¹_A + dim H²_A = (2 - 2g) dim 𝔤 = χ(B) dim 𝔤`
(`finrank_ker_sub_finrank_adCohomologyOne_add_finrank_adCohomologyTwo_of_isMulCommutative`, in the
namespace `TauCeti.PrincipalBundle`). For `G = U(1)`, `H⁰_A` and `H²_A` are lines
(`TauCeti.PrincipalBundle.finrank_ker_adCovariantDeriv_circle`,
`TauCeti.PrincipalBundle.finrank_adCohomologyTwo_circle`), for every principal `U(1)`-bundle over
a closed connected oriented surface, of any degree. So the full second cohomology of the
deformation complex does not vanish, even at the flat connections of the degree-zero bundles; it
is dual to the Lie algebra `H⁰_A` of the constant gauge transformations, which act trivially on
the connections
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_bijective_of_isMulCommutative` in
`TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology.Duality`).

## Main definitions

* `TauCeti.PrincipalBundle.adCohomologyTwoEquivPi`: `H²_A(B; ad P) ≃ H²_dR(B)^ι` for a basis of
  `𝔤` indexed by `ι`, over a base of dimension at most two.

## Main results

* `TauCeti.PrincipalBundle.finrank_adCohomologyTwo_of_isMulCommutative`:
  `dim H²_A = dim 𝔤 · dim H²_dR(B)` over a base of dimension at most two.
* `TauCeti.PrincipalBundle.finrank_adCohomologyTwo_eq_finrank_of_isMulCommutative`:
  `dim H²_A = dim 𝔤` over a closed connected oriented surface.
* `finrank_adCohomologyTwo_eq_finrank_ker_adCovariantDeriv_of_isMulCommutative`, in the namespace
  `TauCeti.PrincipalBundle`: `dim H²_A = dim H⁰_A` over a closed connected oriented surface.
* `finrank_ker_sub_finrank_adCohomologyOne_add_finrank_adCohomologyTwo_of_isMulCommutative`, in
  the namespace `TauCeti.PrincipalBundle`: the Euler characteristic
  `dim H⁰_A - dim H¹_A + dim H²_A = (2 - 2g) dim 𝔤` over a closed surface of genus `g`.
* `TauCeti.PrincipalBundle.finrank_adCohomologyTwo_circle`: `H²_A = ℝ`, like `H⁰_A`
  (`TauCeti.PrincipalBundle.finrank_ker_adCovariantDeriv_circle`), for every connection on a
  principal `U(1)`-bundle over a closed connected oriented surface.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (the abelian case).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, (1.2.3) (the duality
  `H²_A ≅ (H⁰_A)*` of the cohomology `H^*_A(Σ; ad P)`).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section General

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG] [IsMulCommutative G]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

variable [FiniteDimensional ℝ EB] {ι : Type*} [Fintype ι] (b : Basis ι ℝ EG)

/-- The de Rham classes of the components of the `𝔤`-valued two-form on the base corresponding to
a tensorial two-form, over a base of dimension at most two. -/
private def adComponentsTwo (hB : finrank ℝ EB ≤ 2) :
    adTensorialForms G P IB IG 2 →ₗ[ℝ] (ι → deRhamCohomology IB B 2) :=
  (deRhamCohomology.mkComponents IB b 2).comp
    (LinearMap.codRestrict _ (adTensorialFormsEquiv G P IB IG 2).toLinearMap fun _ ↦
      mem_ker_mextDerivₗ_of_finrank_le hB _)

private theorem adComponentsTwo_surjective (hB : finrank ℝ EB ≤ 2) :
    Surjective (adComponentsTwo (G := G) (P := P) (IB := IB) (IG := IG) b hB) := by
  refine (deRhamCohomology.mkComponents_surjective b 2).comp fun a ↦
    ⟨(adTensorialFormsEquiv G P IB IG 2).symm a, Subtype.ext ?_⟩
  exact LinearEquiv.apply_symm_apply _ _

private theorem ker_adComponentsTwo (hB : finrank ℝ EB ≤ 2) (hA : IsConnectionForm A) :
    LinearMap.ker (adComponentsTwo (G := G) (P := P) (IB := IB) (IG := IG) b hB) =
      LinearMap.range (adCovariantExtDeriv (k := 1) hβ hA) := by
  ext c
  rw [LinearMap.mem_ker, mem_range_adCovariantExtDeriv_iff_of_isMulCommutative hβ hA]
  exact deRhamCohomology.mkComponents_eq_zero_iff (k := 1) b
    ⟨_, mem_ker_mextDerivₗ_of_finrank_le hB (adTensorialFormsEquiv G P IB IG 2 c)⟩

/-- **The second cohomology of a connection with commutative structure group is
`H²_dR(B)^(dim 𝔤)`.** Over a base of dimension at most two, for a basis `b` of `𝔤` indexed by
`ι`, the de Rham classes of the components of the corresponding `𝔤`-valued two-forms on the base
identify `H²_A(B; ad P)` with `ι → H²_dR(B)`, for every connection form `A`. -/
def adCohomologyTwoEquivPi (hB : finrank ℝ EB ≤ 2) (hA : IsConnectionForm A) :
    adCohomologyTwo hβ hA ≃ₗ[ℝ] (ι → deRhamCohomology IB B 2) :=
  (Submodule.quotEquivOfEq _ _ (ker_adComponentsTwo hβ b hB hA).symm).trans
    ((adComponentsTwo b hB).quotKerEquivOfSurjective (adComponentsTwo_surjective b hB))

/-- The class of a tensorial two-form `c` has as `i`-th coordinate the de Rham class of the `i`-th
component of the corresponding `𝔤`-valued two-form on the base. -/
@[simp]
theorem adCohomologyTwoEquivPi_mk (hB : finrank ℝ EB ≤ 2) (hA : IsConnectionForm A)
    (c : adTensorialForms G P IB IG 2) (i : ι) :
    adCohomologyTwoEquivPi hβ b hB hA (adCohomologyTwo.mk hβ hA c) i =
      deRhamCohomology.mk IB 2
        ⟨SmoothForm.componentsEquiv b (adTensorialFormsEquiv G P IB IG 2 c) i,
          mem_closedForms_of_finrank_le IB hB _⟩ := by
  -- `rw`, not `simp`: the quotient lemmas match the instances of `adCohomologyTwo` only up to
  -- unfolding.
  rw [adCohomologyTwoEquivPi, LinearEquiv.trans_apply, adCohomologyTwo.mk_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  simp [adComponentsTwo]

/-- **The dimension of the second cohomology**: `dim H²_A(B; ad P) = dim 𝔤 · dim H²_dR(B)` for a
connection form `A` with commutative structure group, over a base of dimension at most two. -/
theorem finrank_adCohomologyTwo_of_isMulCommutative (hB : finrank ℝ EB ≤ 2)
    (hA : IsConnectionForm A) :
    finrank ℝ (adCohomologyTwo hβ hA) = finrank ℝ EG * finrank ℝ (deRhamCohomology IB B 2) := by
  rw [(adCohomologyTwoEquivPi hβ (Module.finBasis ℝ EG) hB hA).finrank_eq, Module.finrank,
    rank_fun_eq_lift_mul, Cardinal.toNat_mul, Cardinal.toNat_natCast, Cardinal.toNat_lift,
    Fintype.card_fin, ← Module.finrank]

end General

/-! ### Closed surfaces -/

section Surface

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG] [IsMulCommutative G]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- Over a closed connected oriented surface, the second cohomology of a connection form with
commutative structure group is finite-dimensional. -/
theorem finiteDimensional_adCohomologyTwo_of_isMulCommutative
    (o : Manifold.Orientation IB B (Fin 2)) (hA : IsConnectionForm A) :
    FiniteDimensional ℝ (adCohomologyTwo hβ hA) :=
  have := finiteDimensional_deRhamCohomology_top o
  (adCohomologyTwoEquivPi hβ (Module.finBasis ℝ EG)
    (o.card_eq.symm.trans_le (by rw [Fintype.card_fin])) hA).symm.finiteDimensional

/-- **The second cohomology over a closed surface has dimension `dim 𝔤`**: for a connection form
`A` on a principal bundle with commutative structure group over a closed connected oriented
surface, `dim H²_A(B; ad P) = dim 𝔤`. -/
theorem finrank_adCohomologyTwo_eq_finrank_of_isMulCommutative
    (o : Manifold.Orientation IB B (Fin 2)) (hA : IsConnectionForm A) :
    finrank ℝ (adCohomologyTwo hβ hA) = finrank ℝ EG := by
  rw [finrank_adCohomologyTwo_of_isMulCommutative hβ
    (o.card_eq.symm.trans_le (by rw [Fintype.card_fin])) hA, finrank_deRhamCohomology_top o,
    mul_one]

/-- **`dim H²_A = dim H⁰_A` for a commutative structure group**: over a closed connected oriented
surface, the second cohomology of the deformation complex of a connection form `A` has the
dimension of the space of parallel sections of `ad P`, as Poincaré duality for the trivial flat
bundle `ad P = B × 𝔤` predicts. -/
theorem finrank_adCohomologyTwo_eq_finrank_ker_adCovariantDeriv_of_isMulCommutative
    (o : Manifold.Orientation IB B (Fin 2)) (hA : IsConnectionForm A) :
    finrank ℝ (adCohomologyTwo hβ hA) = finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) := by
  have := IG.t2Space_of_lieGroup (G := G) ∞
  rw [finrank_adCohomologyTwo_eq_finrank_of_isMulCommutative hβ o hA,
    finrank_ker_adCovariantDeriv_of_isMulCommutative hβ hA]

end Surface

/-! ### The Euler characteristic over a closed surface of genus `g` -/

section Genus

variable {B : Type} {G : Type*} {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [TopologicalSpace B] [ChartedSpace EB B] [T2Space B] [CompactSpace B]
  [ConnectedSpace B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold 𝓘(ℝ, EB) ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, EB) IG]
  [PrincipalBundle G P] [IG.Boundaryless] [FiniteDimensional ℝ EG] [IsMulCommutative G]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (𝓘(ℝ, EB).prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The Euler characteristic of the deformation complex**: for a connection form `A` on a
principal bundle with commutative structure group over a closed connected oriented surface `B` of
genus `g`, `dim H⁰_A - dim H¹_A + dim H²_A = χ(B) dim 𝔤 = (2 - 2g) dim 𝔤`. -/
theorem finrank_ker_sub_finrank_adCohomologyOne_add_finrank_adCohomologyTwo_of_isMulCommutative
    (o : Manifold.Orientation 𝓘(ℝ, EB) B (Fin 2)) (hn : finrank ℝ EB = 2)
    (hA : IsConnectionForm A) :
    haveI := FiniteCWType.of_isManifold B 𝓘(ℝ, EB)
    (finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) : ℤ) -
        finrank ℝ (adCohomologyOne hβ hA) + finrank ℝ (adCohomologyTwo hβ hA) =
      (2 - 2 * RiemannSurface.genus B) * finrank ℝ EG := by
  have := IG.t2Space_of_lieGroup (G := G) ∞
  rw [finrank_adCohomologyOne_eq_two_mul_genus_mul_of_isMulCommutative hβ o hn hA,
    finrank_adCohomologyTwo_eq_finrank_of_isMulCommutative hβ o hA,
    finrank_ker_adCovariantDeriv_of_isMulCommutative hβ hA]
  push_cast
  ring

end Genus

/-! ### Principal `U(1)`-bundles -/

section Circle

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [ConnectedSpace B] [IsManifold IB ∞ B] [IB.Boundaryless]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] [PrincipalBundle Circle P]
  {β : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
  (hβ : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}

/-- **`H²_A = ℝ` for a `U(1)`-bundle**: for every connection form `A` on a principal
`U(1)`-bundle over a closed connected oriented surface, of any degree, the second cohomology of
the deformation complex is a line. In particular it does not vanish. -/
theorem finrank_adCohomologyTwo_circle [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B]
    (o : Manifold.Orientation IB B (Fin 2)) (hA : IsConnectionForm A) :
    finrank ℝ (adCohomologyTwo hβ hA) = 1 := by
  rw [finrank_adCohomologyTwo_eq_finrank_of_isMulCommutative hβ o hA, finrank_euclideanSpace_fin]

end Circle

end TauCeti.PrincipalBundle
