/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# The framed deformation space of a connection with central curvature

Assume both models are boundaryless and the group model is finite-dimensional. For the
coboundary and dimension formulas we also assume the base is finite-dimensional and Hausdorff.

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤`, whose
curvature is central: every bracket `[F_A(v, w), z]` vanishes, as it does for a flat connection. Fix
a point `x₀` of the total space. The *based* (or framed) gauge group consists of the gauge
transformations equal to `1` at `x₀`; its Lie algebra is the space of sections `ξ` of the adjoint
bundle with `ξ(x₀) = 0`, the kernel of the evaluation map
`TauCeti.PrincipalBundle.evalAdTensorialForms x₀ : Ω⁰(B; ad P) → 𝔤`, `ξ ↦ ξ(x₀)`. The first-order
deformations of `A` among the connections with the same curvature, modulo the infinitesimal based
gauge action, form the **framed deformation space**

`T_fr = ker (d_A : Ω¹ → Ω²) / d_A {ξ ∈ Ω⁰ | ξ(x₀) = 0}`

(`TauCeti.PrincipalBundle.adFramedDeformationSpace`). It differs from the first cohomology
`H¹_A(B; ad P)` (`TauCeti.PrincipalBundle.adCohomologyOne`) by the infinitesimal gauge directions
that the based gauge group does not see, which are parametrized by their value at `x₀`:

* Every class of `H¹_A` lifts: the projection `T_fr → H¹_A`
  (`TauCeti.PrincipalBundle.adFramedDeformationSpace.toCohomologyOne`) is surjective.
* The **coboundary** `𝔤 → T_fr`, `v ↦ [d_A ξ]` for any section `ξ` with `ξ(x₀) = v`
  (`TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundary`), is well defined because two such
  sections differ by a based section, and is defined on all of `𝔤` because sections of `ad P` take
  every value at `x₀` (`TauCeti.PrincipalBundle.exists_adTensorialForms_zero_apply_eq`).
* The sequence `𝔤 → T_fr → H¹_A → 0` is exact
  (`TauCeti.PrincipalBundle.adFramedDeformationSpace.exact_coboundary_toCohomologyOne`), and the
  kernel of the coboundary consists of the values at `x₀` of the parallel sections, the elements of
  `H⁰_A(B; ad P) = ker (d_A : Ω⁰ → Ω¹)`
  (`TauCeti.PrincipalBundle.adFramedDeformationSpace.ker_coboundary`). So the coboundary induces
  an injective map from `𝔤` modulo these values
  (`TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundaryQuot`), and
  `0 → 𝔤 / ev(H⁰_A) → T_fr → H¹_A → 0` is a short exact sequence.
* When `H¹_A` is finite-dimensional, so is `T_fr`, and
  `dim T_fr + dim ev(H⁰_A) = dim H¹_A + dim 𝔤`
  (`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_map_eq`).

The sequence is the de Rham side of the exact sequence `0 → 𝔤 / H⁰_A → Z¹ → H¹_A → 0` of the
framed moduli of flat connections over a surface, in which the framed deformation space is compared
with the group cocycles `Z¹(π₁Σ; 𝔤_(Ad ρ))` of the holonomy representation `ρ`. Over a preconnected
base a parallel section is determined by its value at `x₀`, being constant along horizontal paths,
so `ev(H⁰_A)` is a copy of `H⁰_A`, and the dimension count reads
`dim T_fr = dim H¹_A + dim 𝔤 - dim H⁰_A`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_ker_adCovariantDeriv_eq`).

## Main definitions

* `TauCeti.PrincipalBundle.adFramedDeformationSpace hβ hA x₀`: the framed deformation space.
* `TauCeti.PrincipalBundle.adFramedDeformationSpace.toCohomologyOne`: its projection onto
  `H¹_A(B; ad P)`.
* `TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundary`: the coboundary `𝔤 → T_fr`.

## Main results

* `TauCeti.PrincipalBundle.adFramedDeformationSpace.exact_coboundary_toCohomologyOne`,
  `TauCeti.PrincipalBundle.adFramedDeformationSpace.toCohomologyOne_surjective`: exactness of
  `𝔤 → T_fr → H¹_A → 0`.
* `TauCeti.PrincipalBundle.adFramedDeformationSpace.ker_coboundary`: the kernel of the coboundary
  is the set of values at `x₀` of the parallel sections.
* `TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundaryQuot_injective`: the induced map
  from `𝔤` modulo these values is injective.
* `TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_map_eq`: the dimension
  count.
* `TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_ker_adCovariantDeriv_eq`:
  the dimension count `dim T_fr + dim H⁰_A = dim H¹_A + dim 𝔤` over a connected base.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the deformation complex of a flat connection).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), 737–756, §2 (the based gauge group and the framed moduli space).
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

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

/-! ### The framed deformation space -/

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- The **framed deformation space** of a connection form `A` at a point `x₀` of the total space:
the tensorial one-forms `b` with `d_A b = 0` modulo the covariant derivatives `d_A ξ` of the
sections `ξ` of the adjoint bundle with `ξ(x₀) = 0`. For a connection with central curvature, it is
the space of first-order deformations of `A` among the connections with the same curvature modulo
the infinitesimal action of the gauge transformations equal to `1` at `x₀`. -/
abbrev adFramedDeformationSpace (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    Type _ :=
  LinearMap.ker (adCovariantExtDeriv hβ hA) ⧸
    ((LinearMap.ker (evalAdTensorialForms IB IG x₀)).map (adCovariantDeriv hβ hA)).comap
      (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype

/-- The additive group structure of the framed deformation space, the one of a quotient module.
Recorded as an instance because finding it through the quotient of the kernel exhausts the
typeclass budget. -/
instance (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    AddCommGroup (adFramedDeformationSpace hβ hA x₀) :=
  Submodule.Quotient.addCommGroup _

/-- The real vector space structure of the framed deformation space, the one of a quotient
module. -/
instance (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    Module ℝ (adFramedDeformationSpace hβ hA x₀) :=
  Submodule.Quotient.module _

namespace adFramedDeformationSpace

variable (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P)

/-- The **class** in the framed deformation space of a tensorial one-form `b` with `d_A b = 0`. -/
def mk :
    LinearMap.ker (adCovariantExtDeriv hβ hA) →ₗ[ℝ] adFramedDeformationSpace hβ hA x₀ :=
  Submodule.mkQ _

theorem mk_apply (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA x₀ b = Submodule.Quotient.mk b :=
  (rfl)

/-- Every element of the framed deformation space is the class of a closed tensorial one-form. -/
theorem mk_surjective : Surjective (mk hβ hA x₀) :=
  Submodule.mkQ_surjective _

/-- A closed tensorial one-form has zero class in the framed deformation space exactly when it is
the covariant derivative `d_A ξ` of a section `ξ` of the adjoint bundle with `ξ(x₀) = 0`. -/
@[simp]
theorem mk_eq_zero_iff (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA x₀ b = 0 ↔
      ∃ ξ, evalAdTensorialForms IB IG x₀ ξ = 0 ∧ adCovariantDeriv hβ hA ξ = b := by
  rw [mk_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.mem_map]
  simp only [LinearMap.mem_ker]

/-- Two closed tensorial one-forms have the same class in the framed deformation space exactly when
they differ by the covariant derivative `d_A ξ` of a section `ξ` of the adjoint bundle with
`ξ(x₀) = 0`. -/
theorem mk_eq_mk_iff (a b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA x₀ a = mk hβ hA x₀ b ↔
      ∃ ξ, evalAdTensorialForms IB IG x₀ ξ = 0 ∧
        adCovariantDeriv hβ hA ξ = (a : adTensorialForms G P IB IG 1) - b := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

/-- The based exact one-forms are among the exact ones: the submodule quotiented out by the framed
deformation space lies in the one quotiented out by `H¹_A(B; ad P)`. -/
private theorem comap_map_le_comap_range :
    ((LinearMap.ker (evalAdTensorialForms IB IG x₀)).map (adCovariantDeriv hβ hA)).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype ≤
      (LinearMap.range (adCovariantDeriv hβ hA)).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype :=
  Submodule.comap_mono (LinearMap.map_le_range)

/-- The **projection of the framed deformation space onto the first cohomology**
`H¹_A(B; ad P)`, induced by the identity on closed tensorial one-forms. -/
def toCohomologyOne : adFramedDeformationSpace hβ hA x₀ →ₗ[ℝ] adCohomologyOne hβ hA :=
  Submodule.factor (comap_map_le_comap_range hβ hA x₀)

@[simp]
theorem toCohomologyOne_mk (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    toCohomologyOne hβ hA x₀ (mk hβ hA x₀ b) = adCohomologyOne.mk hβ hA b := by
  rw [mk_apply, adCohomologyOne.mk_apply]
  exact Submodule.factor_mk (comap_map_le_comap_range hβ hA x₀) b

/-- **Every class of `H¹_A(B; ad P)` lifts to the framed deformation space.** -/
theorem toCohomologyOne_surjective : Surjective (toCohomologyOne hβ hA x₀) :=
  Submodule.factor_surjective (comap_map_le_comap_range hβ hA x₀)

/-! ### The coboundary -/

section Coboundary

variable (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0)

/-- The classes `[d_A ξ]` of the covariant derivatives of the sections of the adjoint bundle, for a
connection with central curvature. They vanish on the sections with `ξ(x₀) = 0`, so they factor
through the evaluation at `x₀`, which gives the coboundary. -/
private def mkAdCovariantDeriv :
    adTensorialForms G P IB IG 0 →ₗ[ℝ] adFramedDeformationSpace hβ hA x₀ :=
  mk hβ hA x₀ ∘ₗ (adCovariantDeriv hβ hA).codRestrict _
    (adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA hF)

private theorem mkAdCovariantDeriv_apply (ξ : adTensorialForms G P IB IG 0) :
    mkAdCovariantDeriv hβ hA x₀ hF ξ =
      mk hβ hA x₀ ⟨adCovariantDeriv hβ hA ξ,
        adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA hF ξ⟩ :=
  (rfl)

/-- The class `[d_A ξ]` vanishes for a section `ξ` with `ξ(x₀) = 0`. -/
private theorem ker_evalAdTensorialForms_le_ker_mkAdCovariantDeriv :
    LinearMap.ker (evalAdTensorialForms IB IG x₀) ≤
      LinearMap.ker (mkAdCovariantDeriv hβ hA x₀ hF) := fun ξ hξ ↦ by
  rw [LinearMap.mem_ker, mkAdCovariantDeriv_apply, mk_eq_zero_iff]
  exact ⟨ξ, hξ, rfl⟩

variable [FiniteDimensional ℝ EB] [T2Space B]

/-- The **coboundary** `𝔤 → T_fr` of a connection with central curvature, in particular of a flat
one, into its framed deformation space: it sends `v ∈ 𝔤` to the class `[d_A ξ]` of the covariant
derivative of any section `ξ` of the adjoint bundle with `ξ(x₀) = v`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundary_eval`). These are the infinitesimal
gauge directions which the based gauge group does not see. -/
def coboundary : EG →ₗ[ℝ] adFramedDeformationSpace hβ hA x₀ :=
  (LinearMap.ker (evalAdTensorialForms IB IG x₀)).liftQ (mkAdCovariantDeriv hβ hA x₀ hF)
      (ker_evalAdTensorialForms_le_ker_mkAdCovariantDeriv hβ hA x₀ hF) ∘ₗ
    ((evalAdTensorialForms IB IG x₀).quotKerEquivOfSurjective
      (evalAdTensorialForms_surjective x₀)).symm.toLinearMap

/-- The coboundary of the value `ξ(x₀)` of a section of the adjoint bundle is the class of its
covariant derivative `d_A ξ`. -/
theorem coboundary_eval (ξ : adTensorialForms G P IB IG 0) :
    coboundary hβ hA x₀ hF ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ 0) =
      mk hβ hA x₀ ⟨adCovariantDeriv hβ hA ξ,
        adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA hF ξ⟩ := by
  rw [← evalAdTensorialForms_apply, coboundary, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.liftQ_apply, mkAdCovariantDeriv_apply]

/-- **The coboundary lands in the kernel of the projection to `H¹_A`**: the class of `d_A ξ` in
`H¹_A(B; ad P)` vanishes. -/
@[simp]
theorem toCohomologyOne_coboundary (v : EG) :
    toCohomologyOne hβ hA x₀ (coboundary hβ hA x₀ hF v) = 0 := by
  obtain ⟨ξ, rfl⟩ := evalAdTensorialForms_surjective (IB := IB) (IG := IG) x₀ v
  rw [evalAdTensorialForms_apply, coboundary_eval, toCohomologyOne_mk]
  exact adCohomologyOne.mk_adCovariantDeriv hβ hA hF ξ

/-- **Exactness of `𝔤 → T_fr → H¹_A`.** An element of the framed deformation space projects to
zero in `H¹_A(B; ad P)` exactly when it is the coboundary of an element of `𝔤`. -/
theorem exact_coboundary_toCohomologyOne :
    Exact (coboundary hβ hA x₀ hF) (toCohomologyOne hβ hA x₀) := by
  refine LinearMap.exact_of_comp_of_mem_range
    (LinearMap.ext (toCohomologyOne_coboundary hβ hA x₀ hF)) fun c hc ↦ ?_
  obtain ⟨b, rfl⟩ := mk_surjective hβ hA x₀ c
  rw [toCohomologyOne_mk, adCohomologyOne.mk_eq_zero_iff] at hc
  obtain ⟨ξ, hξ⟩ := hc
  refine ⟨(ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ 0, ?_⟩
  rw [coboundary_eval]
  exact congrArg _ (Subtype.ext hξ)

/-- The coboundary has the same range as the kernel of the projection to `H¹_A(B; ad P)`. -/
theorem range_coboundary :
    LinearMap.range (coboundary hβ hA x₀ hF) = LinearMap.ker (toCohomologyOne hβ hA x₀) :=
  ((LinearMap.exact_iff).1 (exact_coboundary_toCohomologyOne hβ hA x₀ hF)).symm

/-- **The kernel of the coboundary consists of the values of the parallel sections.** An element
`v ∈ 𝔤` has zero coboundary exactly when `v = ξ(x₀)` for a section `ξ` of the adjoint bundle with
`d_A ξ = 0`, that is, for an element of `H⁰_A(B; ad P)`. -/
theorem ker_coboundary :
    LinearMap.ker (coboundary hβ hA x₀ hF) =
      (LinearMap.ker (adCovariantDeriv hβ hA)).map (evalAdTensorialForms IB IG x₀) := by
  ext v
  obtain ⟨η, rfl⟩ := evalAdTensorialForms_surjective (IB := IB) (IG := IG) x₀ v
  rw [LinearMap.mem_ker, evalAdTensorialForms_apply, coboundary_eval, mk_eq_zero_iff,
    Submodule.mem_map]
  constructor
  · rintro ⟨ζ, hζ, hdζ⟩
    refine ⟨η - ζ, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hdζ.symm
    · rw [map_sub, hζ, sub_zero, evalAdTensorialForms_apply]
  · rintro ⟨ξ, hξ, hξη⟩
    refine ⟨η - ξ, by rw [map_sub, hξη, evalAdTensorialForms_apply, sub_self], ?_⟩
    rw [map_sub, LinearMap.mem_ker.1 hξ, sub_zero]

/-- The map induced by the coboundary on `𝔤` modulo the values at `x₀` of the parallel sections of
the adjoint bundle. It is injective
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundaryQuot_injective`), so with
`TauCeti.PrincipalBundle.adFramedDeformationSpace.toCohomologyOne` it forms the short exact
sequence `0 → 𝔤 / ev(H⁰_A) → T_fr → H¹_A → 0`. -/
def coboundaryQuot :
    EG ⧸ (LinearMap.ker (adCovariantDeriv hβ hA)).map (evalAdTensorialForms IB IG x₀) →ₗ[ℝ]
      adFramedDeformationSpace hβ hA x₀ :=
  Submodule.liftQ _ (coboundary hβ hA x₀ hF) (ker_coboundary hβ hA x₀ hF).ge

@[simp]
theorem coboundaryQuot_mk (v : EG) :
    coboundaryQuot hβ hA x₀ hF (Submodule.Quotient.mk v) = coboundary hβ hA x₀ hF v :=
  (rfl)

/-- The map induced by the coboundary on `𝔤` modulo the values of the parallel sections is
injective. -/
theorem coboundaryQuot_injective : Injective (coboundaryQuot hβ hA x₀ hF) :=
  LinearMap.ker_eq_bot.1 <|
    Submodule.ker_liftQ_eq_bot _ _ _ (ker_coboundary hβ hA x₀ hF).le

/-- **Exactness of `0 → 𝔤 / ev(H⁰_A) → T_fr → H¹_A`** in the middle. -/
theorem exact_coboundaryQuot_toCohomologyOne :
    Exact (coboundaryQuot hβ hA x₀ hF) (toCohomologyOne hβ hA x₀) := by
  rw [LinearMap.exact_iff, coboundaryQuot, Submodule.range_liftQ, range_coboundary]

/-! ### The dimension count -/

include hF in
/-- **The framed deformation space of a connection with central curvature is finite-dimensional when
`H¹_A(B; ad P)` is**: it is an extension of `H¹_A` by the image of the finite-dimensional Lie
algebra under the coboundary. -/
theorem finiteDimensional [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    FiniteDimensional ℝ (adFramedDeformationSpace hβ hA x₀) :=
  Module.Finite.of_exact (exact_coboundary_toCohomologyOne hβ hA x₀ hF)
    (toCohomologyOne_surjective hβ hA x₀)

include hF in
/-- **The dimension of the framed deformation space.** For a connection with central curvature and
finite-dimensional `H¹_A(B; ad P)`, `dim T_fr + dim ev(H⁰_A) = dim H¹_A + dim 𝔤`, where `ev(H⁰_A)`
is the space of values at `x₀` of the parallel sections of the adjoint bundle. -/
theorem finrank_add_finrank_map_eq [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    Module.finrank ℝ (adFramedDeformationSpace hβ hA x₀) +
        Module.finrank ℝ ((LinearMap.ker (adCovariantDeriv hβ hA)).map
          (evalAdTensorialForms IB IG x₀)) =
      Module.finrank ℝ (adCohomologyOne hβ hA) + Module.finrank ℝ EG := by
  have := finiteDimensional hβ hA x₀ hF
  -- Rank–nullity for the surjective projection and for the coboundary.
  have hπ := LinearMap.finrank_range_add_finrank_ker (toCohomologyOne hβ hA x₀)
  have hδ := LinearMap.finrank_range_add_finrank_ker (coboundary hβ hA x₀ hF)
  rw [LinearMap.range_eq_top.2 (toCohomologyOne_surjective hβ hA x₀), finrank_top,
    ← range_coboundary hβ hA x₀ hF] at hπ
  rw [ker_coboundary] at hδ
  omega

include hF in
/-- **The dimension of the framed deformation space of a connection with central curvature**, over a
connected base and for finite-dimensional `H¹_A(B; ad P)`: `dim T_fr + dim H⁰_A = dim H¹_A + dim 𝔤`,
where `H⁰_A` is the space of parallel sections of the adjoint bundle. So
`dim T_fr = dim H¹_A + dim 𝔤 - dim H⁰_A`. -/
theorem finrank_add_finrank_ker_adCovariantDeriv_eq [PreconnectedSpace B]
    [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    Module.finrank ℝ (adFramedDeformationSpace hβ hA x₀) +
        Module.finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) =
      Module.finrank ℝ (adCohomologyOne hβ hA) + Module.finrank ℝ EG := by
  have h := finrank_add_finrank_map_eq hβ hA x₀ hF
  rw [hA.map_evalAdTensorialForms_ker_adCovariantDeriv hβ x₀] at h
  rwa [hA.finrank_ker_adCovariantDeriv_eq hβ x₀]

end Coboundary

end adFramedDeformationSpace

end TauCeti.PrincipalBundle
