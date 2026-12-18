/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Components
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Betti
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.DeRham.FiniteDimensional

/-!
# The deformation complex of a connection with commutative structure group

Let `P → B` be a smooth principal `G`-bundle whose structure group `G` is commutative, such as a
torus, with Lie algebra `𝔤`, and let `A` be a connection form on `P`. The adjoint action of `G` is
trivial, so the adjoint bundle `ad P` is the trivial bundle `B × 𝔤`: the tensorial forms are the
pullbacks of the `𝔤`-valued forms on the base
(`TauCeti.PrincipalBundle.adTensorialFormsEquiv`). The Lie bracket of `𝔤` vanishes, so the
covariant derivatives `d_A ξ = dξ + [A, ξ]` and `d_A b = db + [A ∧ b]` of the deformation complex
are the exterior derivative of `𝔤`-valued forms on the base, for every connection `A`
(`TauCeti.PrincipalBundle.adTensorialFormsEquiv_adCovariantDeriv`,
`TauCeti.PrincipalBundle.adTensorialFormsEquiv_adCovariantExtDeriv`). So the deformation
sequence is a complex (`d_A ∘ d_A = 0`) for every connection form, flat or not, and its cohomology
is de Rham cohomology with coefficients in `𝔤`. Written in a basis `b` of `𝔤` it is `dim 𝔤` copies
of real de Rham cohomology:

* `H⁰_A(B; ad P) ≃ H⁰_dR(B)^(dim 𝔤)`
  (`TauCeti.PrincipalBundle.kerAdCovariantDerivEquivPi`), so on a connected base the parallel
  sections of `ad P` are the constants and `dim H⁰_A = dim 𝔤`
  (`TauCeti.PrincipalBundle.finrank_ker_adCovariantDeriv_of_isMulCommutative`);
* `H¹_A(B; ad P) ≃ H¹_dR(B)^(dim 𝔤)` (`TauCeti.PrincipalBundle.adCohomologyOneEquivPi`), so
  `dim H¹_A = dim 𝔤 · dim H¹_dR(B)`
  (`TauCeti.PrincipalBundle.finrank_adCohomologyOne_of_isMulCommutative`);
* `H²_A(B; ad P) ≃ H²_dR(B)^(dim 𝔤)` over a base of dimension at most two, where every two-form is
  closed (`TauCeti.PrincipalBundle.adCohomologyTwoEquivPi`), so
  `dim H²_A = dim 𝔤 · dim H²_dR(B)`
  (`TauCeti.PrincipalBundle.finrank_adCohomologyTwo_of_isMulCommutative`).

On a closed connected oriented surface of genus `g`, where `dim H¹_dR = 2g`, this gives
`dim H¹_A = 2g dim 𝔤`
(`TauCeti.PrincipalBundle.finrank_adCohomologyOne_eq_two_mul_genus_mul_of_isMulCommutative`),
which is the Euler formula `dim H¹_A = (2g - 2) dim 𝔤 + 2 dim H⁰_A` of the deformation complex
(`finrank_adCohomologyOne_eq_two_mul_genus_sub_two_mul_add_of_isMulCommutative`, in the namespace
`TauCeti.PrincipalBundle`). There `H²_dR` is a line, so `dim H²_A = dim 𝔤 = dim H⁰_A`
(`finrank_adCohomologyTwo_eq_finrank_ker_adCovariantDeriv_of_isMulCommutative`, in the namespace
`TauCeti.PrincipalBundle`), and the Euler characteristic of the deformation complex is
`dim H⁰_A - dim H¹_A + dim H²_A = (2 - 2g) dim 𝔤 = χ(B) dim 𝔤`
(`finrank_ker_adCovariantDeriv_sub_finrank_adCohomologyOne_add_finrank_adCohomologyTwo`, in the
namespace `TauCeti.PrincipalBundle`). For `G = U(1)`, `H¹_A` is the `2g`-dimensional tangent
space `H¹(Σ; ℝ)` of the moduli torus of flat `U(1)`-connections. None of this depends on the
topology of `P`: it holds equally for the principal circle bundles of nonzero degree, which carry
no flat connections.

## Main definitions

* `TauCeti.PrincipalBundle.kerAdCovariantDerivEquivPi`: `H⁰_A(B; ad P) ≃ H⁰_dR(B)^ι` for a basis
  of `𝔤` indexed by `ι`.
* `TauCeti.PrincipalBundle.adCohomologyOneEquivPi`: `H¹_A(B; ad P) ≃ H¹_dR(B)^ι`.
* `TauCeti.PrincipalBundle.adCohomologyTwoEquivPi`: `H²_A(B; ad P) ≃ H²_dR(B)^ι` over a base of
  dimension at most two.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (the abelian case).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), §1.2 (the cohomology `H^*_A(Σ; ad P)` and its Euler characteristic).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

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
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG] [T2Space G] [IsMulCommutative G]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

include hβ in
/-- The Lie bracket of a commutative Lie group vanishes. -/
private theorem eq_zero_of_isMulCommutative : β = 0 := by
  ext a b
  exact (hβ a b).trans
    (trivial_lie_zero (GroupLieAlgebra IG G) (GroupLieAlgebra IG G) a b)

/-! ### The covariant derivatives are exterior derivatives on the base -/

/-- **For a commutative structure group the covariant derivative of a section of `ad P` is its
exterior derivative**: under the identification of tensorial forms with `𝔤`-valued forms on the
base, `d_A ξ = dξ` for every connection form `A`. -/
theorem adTensorialFormsEquiv_adCovariantDeriv (hA : IsConnectionForm A)
    (ξ : adTensorialForms G P IB IG 0) :
    adTensorialFormsEquiv G P IB IG 1 (adCovariantDeriv hβ hA ξ) =
      mextDerivₗ IB 0 (adTensorialFormsEquiv G P IB IG 0 ξ) := by
  refine (eq_adTensorialFormsEquiv_iff.2 ?_).symm
  rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_proj_adTensorialFormsEquiv,
    coe_adCovariantDeriv, eq_zero_of_isMulCommutative hβ, gaugeCovariantDeriv_zero_bracket]

/-- **For a commutative structure group the covariant exterior derivative of a tensorial one-form
is its exterior derivative**: under the identification of tensorial forms with `𝔤`-valued forms
on the base, `d_A b = db` for every connection form `A`. -/
theorem adTensorialFormsEquiv_adCovariantExtDeriv (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) :
    adTensorialFormsEquiv G P IB IG 2 (adCovariantExtDeriv hβ hA b) =
      mextDerivₗ IB 1 (adTensorialFormsEquiv G P IB IG 1 b) := by
  refine (eq_adTensorialFormsEquiv_iff.2 ?_).symm
  rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_proj_adTensorialFormsEquiv,
    coe_adCovariantExtDeriv, eq_zero_of_isMulCommutative hβ,
    gaugeCovariantExtDeriv_zero_bracket]

/-- A section of `ad P` is parallel exactly when the corresponding `𝔤`-valued function on the
base is closed. -/
theorem mem_ker_adCovariantDeriv_iff_of_isMulCommutative (hA : IsConnectionForm A)
    {ξ : adTensorialForms G P IB IG 0} :
    ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA) ↔
      adTensorialFormsEquiv G P IB IG 0 ξ ∈ LinearMap.ker (mextDerivₗ IB 0) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← adTensorialFormsEquiv_adCovariantDeriv hβ hA,
    LinearEquiv.map_eq_zero_iff]

/-- A tensorial one-form `b` satisfies `d_A b = 0` exactly when the corresponding `𝔤`-valued
one-form on the base is closed. -/
theorem mem_ker_adCovariantExtDeriv_iff_of_isMulCommutative (hA : IsConnectionForm A)
    {b : adTensorialForms G P IB IG 1} :
    b ∈ LinearMap.ker (adCovariantExtDeriv hβ hA) ↔
      adTensorialFormsEquiv G P IB IG 1 b ∈ LinearMap.ker (mextDerivₗ IB 1) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← adTensorialFormsEquiv_adCovariantExtDeriv hβ hA,
    LinearEquiv.map_eq_zero_iff]

/-- A tensorial one-form is a covariant derivative `d_A ξ` exactly when the corresponding
`𝔤`-valued one-form on the base is exact. -/
theorem mem_range_adCovariantDeriv_iff_of_isMulCommutative (hA : IsConnectionForm A)
    {b : adTensorialForms G P IB IG 1} :
    b ∈ LinearMap.range (adCovariantDeriv hβ hA) ↔
      adTensorialFormsEquiv G P IB IG 1 b ∈ LinearMap.range (mextDerivₗ IB 0) := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨_, by rw [← hξ, adTensorialFormsEquiv_adCovariantDeriv hβ hA]⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨(adTensorialFormsEquiv G P IB IG 0).symm ψ, ?_⟩⟩
  apply (adTensorialFormsEquiv G P IB IG 1).injective
  rw [adTensorialFormsEquiv_adCovariantDeriv hβ hA, LinearEquiv.apply_symm_apply, hψ]

/-- A tensorial two-form is a covariant exterior derivative `d_A b` exactly when the corresponding
`𝔤`-valued two-form on the base is exact. -/
theorem mem_range_adCovariantExtDeriv_iff_of_isMulCommutative (hA : IsConnectionForm A)
    {c : adTensorialForms G P IB IG 2} :
    c ∈ LinearMap.range (adCovariantExtDeriv hβ hA) ↔
      adTensorialFormsEquiv G P IB IG 2 c ∈ LinearMap.range (mextDerivₗ IB 1) := by
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨_, by rw [← hb, adTensorialFormsEquiv_adCovariantExtDeriv hβ hA]⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨(adTensorialFormsEquiv G P IB IG 1).symm ψ, ?_⟩⟩
  apply (adTensorialFormsEquiv G P IB IG 2).injective
  rw [adTensorialFormsEquiv_adCovariantExtDeriv hβ hA, LinearEquiv.apply_symm_apply, hψ]

/-! ### The cohomology of the deformation complex -/

variable {ι : Type*} [Fintype ι] (b : Basis ι ℝ EG)

/-- The closed tensorial one-forms, as closed `𝔤`-valued one-forms on the base. -/
private def kerAdCovariantExtDerivMap (hA : IsConnectionForm A) :
    LinearMap.ker (adCovariantExtDeriv hβ hA) →ₗ[ℝ]
      LinearMap.ker (mextDerivₗ IB 1 : SmoothForm IB B EG 1 →ₗ[ℝ] _) :=
  (adTensorialFormsEquiv G P IB IG 1).toLinearMap.restrict fun _ hx ↦
    (mem_ker_adCovariantExtDeriv_iff_of_isMulCommutative hβ hA).1 hx

/-- The de Rham classes of the components of the `𝔤`-valued one-form on the base corresponding
to a closed tensorial one-form. -/
private def adComponents (hA : IsConnectionForm A) :
    LinearMap.ker (adCovariantExtDeriv hβ hA) →ₗ[ℝ] (ι → deRhamCohomology IB B 1) :=
  (deRhamCohomology.mkComponents IB b 1).comp (kerAdCovariantExtDerivMap hβ hA)

private theorem adComponents_surjective (hA : IsConnectionForm A) :
    Surjective (adComponents hβ b hA) := by
  refine (deRhamCohomology.mkComponents_surjective b 1).comp fun a ↦ ?_
  refine ⟨⟨(adTensorialFormsEquiv G P IB IG 1).symm a, ?_⟩, Subtype.ext ?_⟩
  · rw [mem_ker_adCovariantExtDeriv_iff_of_isMulCommutative hβ hA,
      LinearEquiv.apply_symm_apply]
    exact a.property
  · exact LinearEquiv.apply_symm_apply _ _

private theorem ker_adComponents (hA : IsConnectionForm A) :
    LinearMap.ker (adComponents hβ b hA) =
      (LinearMap.range (adCovariantDeriv hβ hA)).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
    mem_range_adCovariantDeriv_iff_of_isMulCommutative hβ hA, adComponents, LinearMap.comp_apply,
    deRhamCohomology.mkComponents_eq_zero_iff, kerAdCovariantExtDerivMap,
    LinearMap.coe_restrict_apply, LinearEquiv.coe_toLinearMap]

/-- **The first cohomology of a connection with commutative structure group is
`H¹_dR(B)^(dim 𝔤)`.** For a basis `b` of `𝔤` indexed by `ι`, the de Rham classes of the components
of the corresponding `𝔤`-valued one-forms on the base identify `H¹_A(B; ad P)` with
`ι → H¹_dR(B)`, for every connection form `A`. -/
def adCohomologyOneEquivPi (hA : IsConnectionForm A) :
    adCohomologyOne hβ hA ≃ₗ[ℝ] (ι → deRhamCohomology IB B 1) :=
  (Submodule.quotEquivOfEq _ _ (ker_adComponents hβ b hA).symm).trans
    ((adComponents hβ b hA).quotKerEquivOfSurjective (adComponents_surjective hβ b hA))

/-- The class of a closed tensorial one-form `a` has as `i`-th coordinate the de Rham class of the
`i`-th component of the corresponding `𝔤`-valued one-form on the base. -/
@[simp]
theorem adCohomologyOneEquivPi_mk (hA : IsConnectionForm A)
    (a : LinearMap.ker (adCovariantExtDeriv hβ hA)) (i : ι) :
    adCohomologyOneEquivPi hβ b hA (adCohomologyOne.mk hβ hA a) i =
      deRhamCohomology.mk IB 1
        ⟨SmoothForm.componentsEquiv b (adTensorialFormsEquiv G P IB IG 1 a) i,
          SmoothForm.componentsEquiv_mem_closedForms b
            ⟨_, (mem_ker_adCovariantExtDeriv_iff_of_isMulCommutative hβ hA).1 a.property⟩ i⟩ := by
  -- `rw`, not `simp`: the quotient lemmas match the instances of `adCohomologyOne` only up to
  -- unfolding.
  rw [adCohomologyOneEquivPi, LinearEquiv.trans_apply, adCohomologyOne.mk_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  simp [adComponents, kerAdCovariantExtDerivMap]

/-- **The parallel sections of `ad P` for a commutative structure group are `H⁰_dR(B)^(dim 𝔤)`.**
For a basis `b` of `𝔤` indexed by `ι`, the de Rham classes of the components of the corresponding
`𝔤`-valued functions on the base identify the parallel sections `H⁰_A(B; ad P)` with
`ι → H⁰_dR(B)`, for every connection form `A`. -/
def kerAdCovariantDerivEquivPi (hA : IsConnectionForm A) :
    LinearMap.ker (adCovariantDeriv hβ hA) ≃ₗ[ℝ] (ι → deRhamCohomology IB B 0) :=
  ((adTensorialFormsEquiv G P IB IG 0).ofSubmodules _ _ (by
      ext a
      rw [Submodule.mem_map_equiv, mem_ker_adCovariantDeriv_iff_of_isMulCommutative hβ hA,
        LinearEquiv.apply_symm_apply])).trans
    (LinearEquiv.ofBijective (deRhamCohomology.mkComponents IB b 0)
      ⟨deRhamCohomology.mkComponents_zero_injective b,
        deRhamCohomology.mkComponents_surjective b 0⟩)

/-- A parallel section `ξ` of `ad P` has as `i`-th coordinate the de Rham class of the `i`-th
component of the corresponding `𝔤`-valued function on the base. -/
@[simp]
theorem kerAdCovariantDerivEquivPi_apply (hA : IsConnectionForm A)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) (i : ι) :
    kerAdCovariantDerivEquivPi hβ b hA ξ i =
      deRhamCohomology.mk IB 0
        ⟨SmoothForm.componentsEquiv b (adTensorialFormsEquiv G P IB IG 0 ξ) i,
          SmoothForm.componentsEquiv_mem_closedForms b
            ⟨_, (mem_ker_adCovariantDeriv_iff_of_isMulCommutative hβ hA).1 ξ.property⟩ i⟩ := by
  rw [kerAdCovariantDerivEquivPi, LinearEquiv.trans_apply]
  refine (congrFun (LinearEquiv.ofBijective_apply _ _) i).trans ?_
  simp only [deRhamCohomology.mkComponents_apply, LinearEquiv.ofSubmodules_apply]

/-- **The dimension of the first cohomology**: `dim H¹_A(B; ad P) = dim 𝔤 · dim H¹_dR(B)` for a
connection form `A` with commutative structure group. -/
theorem finrank_adCohomologyOne_of_isMulCommutative (hA : IsConnectionForm A)
    [FiniteDimensional ℝ (deRhamCohomology IB B 1)] :
    finrank ℝ (adCohomologyOne hβ hA) = finrank ℝ EG * finrank ℝ (deRhamCohomology IB B 1) := by
  rw [(adCohomologyOneEquivPi hβ (Module.finBasis ℝ EG) hA).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **The parallel sections of `ad P` are the constants**: on a connected base,
`dim H⁰_A(B; ad P) = dim 𝔤` for a connection form `A` with commutative structure group. -/
theorem finrank_ker_adCovariantDeriv_of_isMulCommutative [ConnectedSpace B]
    (hA : IsConnectionForm A) :
    finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) = finrank ℝ EG := by
  have h₀ := finrank_deRhamCohomology_zero IB B
  have : FiniteDimensional ℝ (deRhamCohomology IB B 0) := Module.finite_of_finrank_eq_succ h₀
  rw [(kerAdCovariantDerivEquivPi hβ (Module.finBasis ℝ EG) hA).finrank_eq,
    Module.finrank_pi_fintype, h₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

section SecondCohomology

variable [FiniteDimensional ℝ EB] (hn : finrank ℝ EB ≤ 2)

/-- The tensorial two-forms, as closed `𝔤`-valued two-forms on a base of dimension at most two:
the derivative of a two-form there is a three-form, hence zero. -/
private def adTwoFormsToKer :
    adTensorialForms G P IB IG 2 →ₗ[ℝ]
      LinearMap.ker (mextDerivₗ IB 2 : SmoothForm IB B EG 2 →ₗ[ℝ] _) :=
  LinearMap.codRestrict _ (adTensorialFormsEquiv G P IB IG 2).toLinearMap fun _ ↦
    LinearMap.mem_ker.2 (SmoothForm.eq_zero_of_finrank_lt (by omega) _)

/-- The de Rham classes of the components of the `𝔤`-valued two-form on the base corresponding
to a tensorial two-form. -/
private def adComponentsTwo :
    adTensorialForms G P IB IG 2 →ₗ[ℝ] (ι → deRhamCohomology IB B 2) :=
  (deRhamCohomology.mkComponents IB b 2).comp
    (adTwoFormsToKer (G := G) (P := P) (IB := IB) (IG := IG) hn)

omit [T2Space G] in
private theorem adComponentsTwo_surjective :
    Surjective (adComponentsTwo (G := G) (P := P) (IB := IB) (IG := IG) b hn) := by
  refine (deRhamCohomology.mkComponents_surjective (I := IB) (M := B) b 2).comp fun a ↦ ?_
  exact ⟨(adTensorialFormsEquiv G P IB IG 2).symm a,
    Subtype.ext (LinearEquiv.apply_symm_apply _ _)⟩

private theorem ker_adComponentsTwo (hA : IsConnectionForm A) :
    LinearMap.ker (adComponentsTwo (G := G) (P := P) (IB := IB) (IG := IG) b hn) =
      LinearMap.range (adCovariantExtDeriv hβ hA) := by
  refine Submodule.ext fun c ↦ ?_
  rw [LinearMap.mem_ker, mem_range_adCovariantExtDeriv_iff_of_isMulCommutative hβ hA]
  exact deRhamCohomology.mkComponents_eq_zero_iff (k := 1) b _

/-- **The second cohomology of a connection with commutative structure group is
`H²_dR(B)^(dim 𝔤)`** over a base of dimension at most two. For a basis `b` of `𝔤` indexed by `ι`,
the de Rham classes of the components of the corresponding `𝔤`-valued two-forms on the base
identify `H²_A(B; ad P)` with `ι → H²_dR(B)`, for every connection form `A`. -/
def adCohomologyTwoEquivPi (hA : IsConnectionForm A) :
    adCohomologyTwo hβ hA ≃ₗ[ℝ] (ι → deRhamCohomology IB B 2) :=
  (Submodule.quotEquivOfEq _ _ (ker_adComponentsTwo hβ b hn hA).symm).trans
    ((adComponentsTwo b hn).quotKerEquivOfSurjective (adComponentsTwo_surjective b hn))

/-- The class of a tensorial two-form `c` has as `i`-th coordinate the de Rham class of the `i`-th
component of the corresponding `𝔤`-valued two-form on the base, closed since the base has
dimension at most two. -/
@[simp]
theorem adCohomologyTwoEquivPi_mk (hA : IsConnectionForm A) (c : adTensorialForms G P IB IG 2)
    (i : ι) :
    adCohomologyTwoEquivPi hβ b hn hA (adCohomologyTwo.mk hβ hA c) i =
      deRhamCohomology.mk IB 2
        ⟨SmoothForm.componentsEquiv b (adTensorialFormsEquiv G P IB IG 2 c) i,
          SmoothForm.componentsEquiv_mem_closedForms b
            ⟨_, LinearMap.mem_ker.2 (SmoothForm.eq_zero_of_finrank_lt (by omega) _)⟩ i⟩ := by
  rw [adCohomologyTwoEquivPi, LinearEquiv.trans_apply, adCohomologyTwo.mk_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  simp [adComponentsTwo, adTwoFormsToKer]

include hn in
/-- **The dimension of the second cohomology**: `dim H²_A(B; ad P) = dim 𝔤 · dim H²_dR(B)` for a
connection form `A` with commutative structure group over a base of dimension at most two. -/
theorem finrank_adCohomologyTwo_of_isMulCommutative (hA : IsConnectionForm A)
    [FiniteDimensional ℝ (deRhamCohomology IB B 2)] :
    finrank ℝ (adCohomologyTwo hβ hA) = finrank ℝ EG * finrank ℝ (deRhamCohomology IB B 2) := by
  rw [(adCohomologyTwoEquivPi hβ (Module.finBasis ℝ EG) hn hA).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end SecondCohomology

/-! ### Closed surfaces -/

section ClosedSurface

variable [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [ConnectedSpace B]
  (o : Manifold.Orientation IB B (Fin 2)) (hn : finrank ℝ EB = 2)

include o hn in
/-- **The second cohomology over a closed surface is finite-dimensional**, for a connection form
`A` with commutative structure group over a closed connected oriented surface: it is
`H²_dR(B)^(dim 𝔤)` and `H²_dR(B)` is a line. -/
theorem finiteDimensional_adCohomologyTwo_of_isMulCommutative (hA : IsConnectionForm A) :
    FiniteDimensional ℝ (adCohomologyTwo hβ hA) :=
  have := finiteDimensional_deRhamCohomology_top o
  (adCohomologyTwoEquivPi hβ (Module.finBasis ℝ EG) hn.le hA).symm.finiteDimensional

include o hn in
/-- **The second cohomology over a closed surface has dimension `dim 𝔤`**: for a connection form
`A` on a principal bundle with commutative structure group over a closed connected oriented
surface, `dim H²_A(B; ad P) = dim 𝔤`, since `H²_dR(B)` is a line. -/
theorem finrank_adCohomologyTwo_eq_of_isMulCommutative (hA : IsConnectionForm A) :
    finrank ℝ (adCohomologyTwo hβ hA) = finrank ℝ EG := by
  have := finiteDimensional_deRhamCohomology_top o
  rw [finrank_adCohomologyTwo_of_isMulCommutative hβ hn.le hA, finrank_deRhamCohomology_top o,
    mul_one]

include o hn in
/-- **Over a closed surface `H²_A` and `H⁰_A` have the same dimension**, for a connection form `A`
with commutative structure group: both are `dim 𝔤`. -/
theorem finrank_adCohomologyTwo_eq_finrank_ker_adCovariantDeriv_of_isMulCommutative
    (hA : IsConnectionForm A) :
    finrank ℝ (adCohomologyTwo hβ hA) = finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) := by
  rw [finrank_adCohomologyTwo_eq_of_isMulCommutative hβ o hn hA,
    finrank_ker_adCovariantDeriv_of_isMulCommutative hβ hA]

end ClosedSurface

end General

/-! ### Surfaces -/

section Surface

variable {B : Type} {G : Type*} {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [TopologicalSpace B] [ChartedSpace EB B] [T2Space B] [CompactSpace B]
  [ConnectedSpace B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold 𝓘(ℝ, EB) ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, EB) IG]
  [PrincipalBundle G P] [IG.Boundaryless] [FiniteDimensional ℝ EG] [T2Space G]
  [IsMulCommutative G]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (𝓘(ℝ, EB).prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The first cohomology over a closed surface of genus `g` has dimension `2g dim 𝔤`**: for a
connection form `A` on a principal bundle with commutative structure group over a closed connected
oriented surface `B` of genus `g`, `dim H¹_A(B; ad P) = 2g dim 𝔤`. -/
theorem finrank_adCohomologyOne_eq_two_mul_genus_mul_of_isMulCommutative
    (o : Manifold.Orientation 𝓘(ℝ, EB) B (Fin 2)) (hn : finrank ℝ EB = 2)
    (hA : IsConnectionForm A) :
    haveI := FiniteCWType.of_isManifold B 𝓘(ℝ, EB)
    finrank ℝ (adCohomologyOne hβ hA) = 2 * RiemannSurface.genus B * finrank ℝ EG := by
  rw [finrank_adCohomologyOne_of_isMulCommutative hβ hA,
    o.finrank_deRhamCohomology_one_eq_two_mul_genus hn, mul_comm]

/-- **The Euler formula of the deformation complex**: for a connection form `A` on a principal
bundle with commutative structure group over a closed connected oriented surface of genus `g`,
`dim H¹_A = (2g - 2) dim 𝔤 + 2 dim H⁰_A`, where `H⁰_A` is the space of parallel sections of
`ad P`. -/
theorem finrank_adCohomologyOne_eq_two_mul_genus_sub_two_mul_add_of_isMulCommutative
    (o : Manifold.Orientation 𝓘(ℝ, EB) B (Fin 2)) (hn : finrank ℝ EB = 2)
    (hA : IsConnectionForm A) :
    haveI := FiniteCWType.of_isManifold B 𝓘(ℝ, EB)
    (finrank ℝ (adCohomologyOne hβ hA) : ℤ) =
      (2 * RiemannSurface.genus B - 2) * finrank ℝ EG +
        2 * finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) := by
  rw [finrank_adCohomologyOne_eq_two_mul_genus_mul_of_isMulCommutative hβ o hn hA,
    finrank_ker_adCovariantDeriv_of_isMulCommutative hβ hA]
  push_cast
  ring

/-- **The Euler characteristic of the deformation complex**: for a connection form `A` on a
principal bundle with commutative structure group over a closed connected oriented surface `B` of
genus `g`, `dim H⁰_A - dim H¹_A + dim H²_A = χ(B) dim 𝔤 = (2 - 2g) dim 𝔤`. -/
theorem finrank_ker_adCovariantDeriv_sub_finrank_adCohomologyOne_add_finrank_adCohomologyTwo
    (o : Manifold.Orientation 𝓘(ℝ, EB) B (Fin 2)) (hn : finrank ℝ EB = 2)
    (hA : IsConnectionForm A) :
    haveI := FiniteCWType.of_isManifold B 𝓘(ℝ, EB)
    (finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) : ℤ) -
        finrank ℝ (adCohomologyOne hβ hA) + finrank ℝ (adCohomologyTwo hβ hA) =
      (2 - 2 * RiemannSurface.genus B) * finrank ℝ EG := by
  rw [finrank_adCohomologyOne_eq_two_mul_genus_mul_of_isMulCommutative hβ o hn hA,
    finrank_adCohomologyTwo_eq_of_isMulCommutative hβ o hn hA,
    finrank_ker_adCovariantDeriv_of_isMulCommutative hβ hA]
  push_cast
  ring

end Surface

end TauCeti.PrincipalBundle
