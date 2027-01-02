/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.ClassicalComponents.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.ClosedOrbit
import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Height
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Reductive
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Classical components of automorphic forms on reductive groups over `ℚ`

Let `G` be a reductive group over `ℚ`. This file proves that the classical and the adelic conditions
for automorphic forms on `G` are equivalent, without further hypotheses: a smooth function on
`G(ℚ)\G(𝔸)` of some level is an automorphic form exactly when its finitely many components, which
are functions on the quotients of `G(ℝ)` by arithmetic groups, are classical automorphic forms.

The comparison of
`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.ClassicalComponents.Basic`
needs a finite class set and polynomial reduction (`TauCeti.HasPolynomialReduction`): every adelic
point has a translate by `G(ℚ)` over one of the representatives whose height is bounded by a power
of the height of the point. Embed `G` in `GLₙ`. By the reduction theory of Borel and Harish-Chandra,
every point of `G(𝔸)` has a translate by `G(ℚ)` in finitely many translates of a Siegel domain of
`GLₙ`. Such a point has the least height in its orbit under `GLₙ(ℚ)`, up to a bounded factor, so
polynomial reduction holds, with exponent `1` for the height given by the embedding.

The results are stated for linearly reductive groups, that is, those whose representations are
completely reducible. Over `ℚ` these are the groups whose geometric identity component is reductive
(`TauCeti.linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent`), so they need not
be connected.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.reductiveClassicalAutomorphicEquiv`: automorphic forms of
  open level `U` on a reductive group over `ℚ` are families of classical automorphic forms.

## Main results

* `TauCeti.AdelicPoints.exists_isCompact_forall_exists_height_diagonal_mul_le`: reduction theory for
  a reductive group over `ℚ`, with a bound for the height.
* `TauCeti.AdelicPoints.AutomorphicData.hasPolynomialReduction_of_isLinearlyReductive`: polynomial
  reduction for reductive groups over `ℚ`.
* `TauCeti.AdelicPoints.AutomorphicData.mem_automorphicForms_iff_of_isLinearlyReductive`: a function
  of level `U` on `G(ℚ)\G(𝔸)` is an automorphic form exactly when its components are classical
  automorphic forms. Here `U` can be any subgroup.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 4.5, p. 17.
-/

public section

noncomputable section

open IsDedekindDomain Matrix NumberField Set
open TauCeti.RealSiegel
open scoped NumberField ContDiff Manifold Pointwise
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology

variable {H : Type} [CommRing H] [HopfAlgebra ℚ H]

/-- The real component of the matrix of an adelic point depends only on the infinite component of
the point, and not on the ring of integers. -/
private theorem map_ratRealComponent_onPoints_congr {R R' : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] [CommRing R'] [IsDedekindDomain R'] [Algebra R' ℚ]
    [IsFractionRing R' ℚ] (e : GeneralLinear.ClosedImmersion ℚ H) {x : AdelicPoints R ℚ H}
    {y : AdelicPoints R' ℚ H} (h : infiniteProjection R ℚ H x = infiniteProjection R' ℚ H y) :
    GeneralLinearGroup.map AdeleRing.ratRealComponent (e.onPoints (AdeleRing R ℚ) x) =
      GeneralLinearGroup.map AdeleRing.ratRealComponent (e.onPoints (AdeleRing R' ℚ) y) := by
  ext i j
  rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, e.onPoints_apply,
    e.onPoints_apply, AdeleRing.ratRealComponent_apply, AdeleRing.ratRealComponent_apply,
    ← infiniteProjection_apply_apply, ← infiniteProjection_apply_apply, h]

/-- **Reduction theory for reductive groups over `ℚ`, with a bound for the height.** Let `G` be a
linearly reductive group over `ℚ`, for instance a connected reductive group, with a closed immersion
into `GLₙ`. There are a compact set `S` in `G(𝔸_f)` and a constant `C` such that every `x` in `G(𝔸)`
has a translate `γ x` by some `γ` in `G(ℚ)` with finite component in `S` and height at most `C`
times that of `x`. -/
theorem exists_isCompact_forall_exists_height_diagonal_mul_le
    (e : GeneralLinear.ClosedImmersion ℚ H) (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} ℚ H) :
    ∃ (S : Set (FiniteAdelicPoints (𝓞 ℚ) ℚ H)) (C : ℝ), IsCompact S ∧
      ∀ x : AdelicPoints (𝓞 ℚ) ℚ H, ∃ γ : WithConv (H →ₐ[ℚ] ℚ),
        finiteProjection (𝓞 ℚ) ℚ H (diagonal (𝓞 ℚ) ℚ H γ * x) ∈ S ∧
          height e.coord (diagonal (𝓞 ℚ) ℚ H γ * x) ≤ C * height e.coord x := by
  obtain ⟨a, ha⟩ := e.exists_forall_star_mem_map_conj_range_onPoints hH
  have ht : (0 : ℝ) < (√2)⁻¹ := by positivity
  obtain ⟨F, hF, hΩ, -, hT⟩ :=
    exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ_of_isLinearlyReductive hH ha
      le_rfl ht le_rfl
  set T := closure (finiteProjection ℤ ℚ H '' _)
  let E := finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ H (𝓞 ℚ)
  have hS : IsCompact (E '' T) := hT.image E.continuous
  obtain ⟨C, -, hC⟩ := exists_forall_dualAugmentedHeight_le_map_mul (1 / 2) ht a hF
    (hS.image (e.isEmbedding_onPoints (FiniteAdeleRing (𝓞 ℚ) ℚ)).continuous)
  refine ⟨E '' T, C, hS, fun x ↦ ?_⟩
  -- Form the finite adeles with `ℤ`, and move the point `y` given by `x` into `Ω`.
  let y : AdelicPoints ℤ ℚ H := (prodContinuousMulEquiv ℤ ℚ H).symm
    (infiniteProjection (𝓞 ℚ) ℚ H x, E.symm (finiteProjection (𝓞 ℚ) ℚ H x))
  obtain ⟨hy₁, hy₂⟩ : infiniteProjection ℤ ℚ H y = infiniteProjection (𝓞 ℚ) ℚ H x ∧
      finiteProjection ℤ ℚ H y = E.symm (finiteProjection (𝓞 ℚ) ℚ H x) := by
    rw [← Prod.mk_inj, ← prodContinuousMulEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
  obtain ⟨_, ⟨δ, rfl⟩, z, hz, hδz⟩ := mem_mul.1 (hΩ.ge (mem_univ y))
  obtain rfl : z = diagonal ℤ ℚ H δ⁻¹ * y := by rw [← hδz, map_inv, inv_mul_cancel_left]
  have hfin : finiteProjection (𝓞 ℚ) ℚ H (diagonal (𝓞 ℚ) ℚ H δ⁻¹ * x) ∈ E '' T := by
    refine ⟨_, subset_closure (mem_image_of_mem _ hz), ?_⟩
    rw [map_mul, map_mul, map_mul, finiteProjection_diagonal, finiteProjection_diagonal,
      finiteAdelicPointsExtensionContinuousMulEquiv_finiteDiagonal, hy₂,
      ContinuousMulEquiv.apply_symm_apply]
  refine ⟨δ⁻¹, hfin, ?_⟩
  have hreal := map_ratRealComponent_onPoints_congr e
    (x := diagonal (𝓞 ℚ) ℚ H δ⁻¹ * x) (y := diagonal ℤ ℚ H δ⁻¹ * y) (by
      rw [map_mul, map_mul, infiniteProjection_diagonal, infiniteProjection_diagonal,
        hy₁])
  obtain ⟨c, hc, hz⟩ := mem_iUnion₂.1 hz
  rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, ← map_inv,
    map_algebraMap_mul_mem_adelicDomain_iff, ← hreal, map_inv] at hz
  have h := hC (e.onPoints _ (diagonal (𝓞 ℚ) ℚ H δ⁻¹ * x))
    ⟨c, hc, mem_smul_set_iff_inv_smul_mem.2 hz.1⟩
    (by rw [map_snd_onPoints]; exact mem_image_of_mem _ hfin) (e.onPoints ℚ δ)
  have hx : GeneralLinearGroup.map (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ)) (e.onPoints ℚ δ) *
      e.onPoints _ (diagonal (𝓞 ℚ) ℚ H δ⁻¹ * x) = e.onPoints _ x := by
    rw [← Algebra.toRingHom_ofId, ← e.onPoints_mapValue, ← diagonal_def, ← map_mul, map_inv,
      mul_inv_cancel_left]
  rwa [hx, e.onPoints_eq, e.onPoints_eq, ← height_def, ← height_def] at h

namespace AutomorphicData

-- For `K = ℚ` this instance is found before the algebra structure of a completion of `K`, which
-- occurs in the types of the points at infinity.
attribute [-instance] DivisionRing.toRatAlgebra

variable (d : AutomorphicData ℚ H) (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} ℚ H)
  {ι : Type*} {U : Subgroup (FiniteAdelicPoints (𝓞 ℚ) ℚ H)} {t : ι → FiniteAdelicPoints (𝓞 ℚ) ℚ H}

include hH

/-- **Polynomial reduction for reductive groups over `ℚ`.** Let `G` be a linearly reductive group
over `ℚ`, for instance a connected reductive group. For every open level and every family that meets
all classes of the class set, each adelic point of `G` has a rational translate over one of the
representatives whose height is bounded by a power of the height of the point. -/
theorem hasPolynomialReduction_of_isLinearlyReductive
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 ℚ) ℚ H)))
    (ht : ∀ x, ∃ i, ∃ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 ℚ) ℚ H, ∃ u ∈ U,
      γ.2 * t i * u = x) :
    HasPolynomialReduction d.groupHeight (rationalSubgroupOfInfinitePlacesFinite (𝓞 ℚ) ℚ H) U
      t := by
  obtain ⟨S, C, hS, h⟩ := exists_isCompact_forall_exists_height_diagonal_mul_le d.embedding hH
  let e := infinitePlacesFiniteContinuousMulEquiv (𝓞 ℚ) ℚ H
  refine .of_isCompact hS (C := C) (M := 1) (fun p ↦ ?_) hU ht
  obtain ⟨x, rfl⟩ := e.surjective p
  obtain ⟨γ, hγ, hle⟩ := h x
  refine ⟨e (diagonal (𝓞 ℚ) ℚ H γ), infinitePlacesFiniteContinuousMulEquiv_diagonal_mem γ, ?_, ?_⟩
  · rwa [← map_mul, infinitePlacesFiniteContinuousMulEquiv_apply_snd]
  · rwa [← map_mul, coe_groupHeight, height_infinitePlacesFiniteContinuousMulEquiv,
      height_infinitePlacesFiniteContinuousMulEquiv, Real.rpow_one]

variable [Algebra.Smooth ℚ H]

/-- **Classical and adelic automorphic forms on reductive groups over `ℚ`.** Let `G` be a linearly
reductive group over `ℚ`, for instance a connected reductive group. A smooth function on
`G(ℚ)\G(𝔸)` that is right invariant under a subgroup `U` of `G(𝔸_f)` is an automorphic form exactly
when its component at each `t i` is a classical automorphic form for the arithmetic group of `t i`.
Here the family `t` meets every class of `G(ℚ)\G(𝔸_f)/U`. The subgroup `U` need not be open, since
the function also has some open level. -/
theorem mem_automorphicForms_iff_of_isLinearlyReductive
    (ht : ∀ x, ∃ i, ∃ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 ℚ) ℚ H, ∃ u ∈ U,
      γ.2 * t i * u = x)
    {f : smoothFunctions ℚ H}
    (hf : f ∈ adelicSmoothFunctions.leftInvariantLevel (infinitePointsModel ℚ H)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 ℚ) ℚ H) U) :
    f ∈ d.automorphicForms ↔ ∀ i,
      IsClassicalAutomorphicForm
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 ℚ) ℚ H) U (t i))
        d.compactSubgroupAtInfinity d.groupHeight.restrictFst
        (adelicSmoothFunctions.slice _ _ (t i) f) := by
  obtain ⟨V⟩ := (inferInstance : Nonempty (CompactOpenSubgroup (FiniteAdelicPoints (𝓞 ℚ) ℚ H)))
  let J : Subgroup (FiniteAdelicPoints (𝓞 ℚ) ℚ H) := V.toSubgroup
  have := finite_classSet_of_isLinearlyReductive hH (U := J) V.isOpen
  exact d.mem_automorphicForms_iff_forall_slice (ι := ClassSet J) V.isCompact
    (d.hasPolynomialReduction_of_isLinearlyReductive hH V.isOpen
      (isComponentSystem_classSet_out J).exists_mul_mul_eq) ht hf

omit hH in
/-- **Automorphic forms of open level `U` on a reductive group over `ℚ` are families of classical
automorphic forms**, indexed by the class set `G(ℚ)\G(𝔸_f)/U`. For explicit representatives use
`TauCeti.AdelicPoints.AutomorphicData.classicalAutomorphicEquiv` with
`TauCeti.AdelicPoints.AutomorphicData.hasPolynomialReduction_of_isLinearlyReductive`. -/
def reductiveClassicalAutomorphicEquiv (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} ℚ H)
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 ℚ) ℚ H))) :
    ↥(d.automorphicForms ⊓ adelicSmoothFunctions.leftInvariantLevel (infinitePointsModel ℚ H)
        (rationalSubgroupOfInfinitePlacesFinite (𝓞 ℚ) ℚ H) U) ≃ₗ[ℂ]
      ((c : ClassSet U) → classicalAutomorphicForms (infinitePointsModel ℚ H)
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 ℚ) ℚ H) U c.out)
        d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le) :=
  have := finite_classSet_of_isLinearlyReductive hH hU
  have ht := isComponentSystem_classSet_out U
  d.classicalAutomorphicEquiv hU ht
    (d.hasPolynomialReduction_of_isLinearlyReductive hH hU ht.exists_mul_mul_eq)

@[simp]
theorem coe_reductiveClassicalAutomorphicEquiv_apply
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 ℚ) ℚ H)))
    (f : ↥(d.automorphicForms ⊓ adelicSmoothFunctions.leftInvariantLevel (infinitePointsModel ℚ H)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 ℚ) ℚ H) U)) (c : ClassSet U) :
    (d.reductiveClassicalAutomorphicEquiv hH hU f c).val =
      adelicSmoothFunctions.slice _ _ c.out f :=
  have := finite_classSet_of_isLinearlyReductive hH hU
  d.coe_classicalAutomorphicEquiv_apply (ι := ClassSet U) hU (isComponentSystem_classSet_out U) _ f
    c

/-- The component over the class `c` of the form glued from `m` is `m c`. -/
@[simp]
theorem slice_reductiveClassicalAutomorphicEquiv_symm
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 ℚ) ℚ H)))
    (m : (c : ClassSet U) → classicalAutomorphicForms (infinitePointsModel ℚ H)
      (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 ℚ) ℚ H) U c.out)
      d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le) (c : ClassSet U) :
    adelicSmoothFunctions.slice _ _ c.out
        ((d.reductiveClassicalAutomorphicEquiv hH hU).symm m).val = (m c).val := by
  rw [← d.coe_reductiveClassicalAutomorphicEquiv_apply hH hU, LinearEquiv.apply_symm_apply]

end AutomorphicData

end TauCeti.AdelicPoints
