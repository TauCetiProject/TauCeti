/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.InvariantDistribution
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.CosetSlice
public import TauCeti.Topology.Algebra.Group.LocallyConstant.Quotient
public import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Extension

/-!
# Integration along cosets and Weil's formula

Let `H` be a closed subgroup of a Hausdorff topological group `G`, let `ν` be a left Haar measure on
`H` with values in a commutative semiring `A`, and let `M` be an `A`-module. For a locally constant
function `f : G → M` with compact support, the function

`g H ↦ ∫_H f(g h) dν(h)`

on `G ⧸ H` is again locally constant with compact support. If `H` is normal and `μ` is an `A`-valued
Haar measure on the group `G ⧸ H`, then integrating this function against `μ` is integration against
a Haar measure on `G`. This is Weil's formula

`∫_G f = ∫_{G ⧸ H} ∫_H f(g h) dν(h) dμ(g H)`.

Here it defines the Haar measure on the left, so no compatibility of chosen measures is assumed.
For measures in the sense of measure theory and continuous functions, the counterpart in Mathlib is
`TopologicalGroup.IsSES.inducedMeasure`.

If `G` is nonarchimedean and `ν` gives some compact open subgroup of `H` a unit volume, then
integration along cosets is surjective: a function on `G ⧸ H` is the integral along the cosets of
its pullback to `G`, multiplied by a test function on `G` whose integral is `1` over each coset in
the support of the given function. So the measure on `G ⧸ H` is determined by `ν` and the measure on
`G`. Conversely, the integral of a test function over `G` depends only on its integrals along the
cosets of `H`, so every Haar measure on `G` comes from a Haar measure on `G ⧸ H`.

## Main definitions

* `TauCeti.HaarMeasureWithValues.cosetIntegral`: integration along the cosets of `H`, a linear map
  `C_c^∞(G, M) → C_c^∞(G ⧸ H, M)`.
* `TauCeti.HaarMeasureWithValues.extension`: the Haar measure on `G` attached to Haar measures on a
  closed normal subgroup and on the quotient by it, bilinear in the two measures.

## Main results

* `TauCeti.HaarMeasureWithValues.integral_extension`: **Weil's formula**, for functions with values
  in any `A`-module.
* `TauCeti.HaarMeasureWithValues.eq_extension_iff`: Weil's formula characterises the Haar measure of
  the extension.
* `TauCeti.HaarMeasureWithValues.extension_apply_toCompactOpens`: the volume of a compact open
  subgroup `U` of `G` is `ν(H ∩ U)` times the volume of the image of `U` in `G ⧸ H`.
* `TauCeti.HaarMeasureWithValues.exists_forall_cosetIntegral_eq_one`: for nonarchimedean locally
  compact `G`, if `ν` gives some compact open subgroup of `H` a unit volume, a test function on `G`
  with integral `1` over every coset in a given compact subset of `G ⧸ H`.
* `TauCeti.HaarMeasureWithValues.cosetIntegral_surjective`: for nonarchimedean `G`, integration
  along cosets is surjective if `ν` gives some compact open subgroup of `H` a unit volume.
* `TauCeti.HaarMeasureWithValues.integral_eq_of_cosetIntegral_eq`: under the same hypotheses and for
  normal `H`, test functions with the same integrals along the cosets of `H` have the same integral
  for every Haar measure on `G`.
* `TauCeti.HaarMeasureWithValues.extension_injective`,
  `TauCeti.HaarMeasureWithValues.extension_surjective`: under the same hypotheses the measure on
  `G ⧸ H` is determined by the measure on `G`, and every Haar measure on `G` arises.
* `TauCeti.HaarMeasureWithValues.exists_bijective_extension`: if `G` is nonarchimedean and `H` has a
  compact open subgroup of pro-order invertible in `A`, there is a `ν` for which the Haar measures
  on `G ⧸ H` and on `G` correspond. By
  `TauCeti.HaarMeasureWithValues.exists_bijective_extension_of_hasCofinalUnitProOrder` this holds if
  `G` has arbitrarily small compact open subgroups of pro-order invertible in `A`.

## References

* A. Weil, *L'intégration dans les groupes topologiques et ses applications*, Actualités
  Scientifiques et Industrielles 869, Hermann, 1940, §9.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.4.
-/

public section

open Function Set TopologicalSpace TauCeti
open LocallyConstant (compactlySupported mem_compactlySupported compactOpenIndicator
  compactOpenIndicator_of_mem compactOpenIndicator_of_notMem
  compactOpenIndicator_mem_compactlySupported compactlySupportedRightInvariant
  compactlySupportedRightInvariantEquiv compactlySupportedRightInvariant_le_compactlySupported
  exists_isCompact_openSubgroup_of_ne_zero exists_openSubgroup_forall_mul_eq
  hasCompactSupport_iff_isCompact_support hasCompactSupport_liftQuotient_iff isClopen_support
  liftQuotient_mk mem_compactlySupportedRightInvariant)
open scoped Pointwise Topology

open LocallyConstant.compactlySupported

namespace TauCeti

namespace HaarMeasureWithValues

variable {A G M : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommMonoid M] [Module A M] {H : Subgroup G} [hH : IsClosed (H : Set G)]

/-! ### Integration along cosets -/

section CosetIntegral

variable (M) in
/-- **Integration along the cosets** of a closed subgroup `H`: the linear map
`C_c^∞(G, M) → C_c^∞(G ⧸ H, M)` with `f ↦ (g H ↦ ∫_H f(g h) dν(h))`. -/
noncomputable def cosetIntegral (ν : HaarMeasureWithValues A H) :
    compactlySupported A G M →ₗ[A] compactlySupported A (G ⧸ H) M where
  toFun f :=
    let F : LocallyConstant G M :=
      ⟨fun g ↦ ν.integral (cosetSlice A M H g f),
        (isLocallyConstant_cosetSlice f).comp ν.integral⟩
    have hF : ∀ g, ∀ h ∈ H, F (g * h) = F g := fun g h hh ↦ by
      simp only [F, LocallyConstant.coe_mk]
      rw [cosetSlice_mul_coe g ⟨h, hh⟩, integral_compactlySupportedRep]
    ⟨F.liftQuotient hF, mem_compactlySupported.2 <| hasCompactSupport_iff_isCompact_support.2 <|
      ((hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 f.property)).image
        QuotientGroup.continuous_mk).of_isClosed_subset (isClopen_support _).isClosed <| by
          rw [LocallyConstant.support_liftQuotient]
          rintro _ ⟨g, hg, rfl⟩
          by_contra h
          exact hg ((congrArg ν.integral (cosetSlice_eq_zero h)).trans (map_zero _))⟩
  map_add' f f' := by
    ext q
    induction q using QuotientGroup.induction_on
    simp
  map_smul' c f := by
    ext q
    induction q using QuotientGroup.induction_on
    simp

@[simp]
theorem cosetIntegral_apply_mk (ν : HaarMeasureWithValues A H) (f : compactlySupported A G M)
    (g : G) : (cosetIntegral M ν f : LocallyConstant (G ⧸ H) M) g =
      ν.integral (cosetSlice A M H g f) :=
  liftQuotient_mk ..

/-- Integration along cosets is additive in the Haar measure. -/
@[simp]
theorem cosetIntegral_add_measure (ν ν' : HaarMeasureWithValues A H) :
    cosetIntegral M (ν + ν') = cosetIntegral M ν + cosetIntegral M ν' := by
  ext f q
  induction q using QuotientGroup.induction_on
  simp [CompactOpensAddContent.integral_add_measure]

/-- Integration along cosets is homogeneous in the Haar measure. -/
@[simp]
theorem cosetIntegral_smul_measure (c : A) (ν : HaarMeasureWithValues A H) :
    cosetIntegral M (c • ν) = c • cosetIntegral M ν := by
  ext f q
  induction q using QuotientGroup.induction_on
  simp [CompactOpensAddContent.integral_smul_measure]

/-- Integration along the cosets `g H` commutes with left translation by `G`. -/
@[simp]
theorem cosetIntegral_compactlySupportedRep (ν : HaarMeasureWithValues A H) (x : G)
    (f : compactlySupported A G M) :
    cosetIntegral M ν (compactlySupportedRep A G G M x f) =
      compactlySupportedRep A G (G ⧸ H) M x (cosetIntegral M ν f) := by
  ext q
  induction q using QuotientGroup.induction_on
  simp [cosetSlice_compactlySupportedRep]

/-- Integration along cosets commutes with linear maps of the coefficients. -/
@[simp]
theorem cosetIntegral_map {N : Type*} [AddCommMonoid N] [Module A N] (ν : HaarMeasureWithValues A H)
    (φ : M →ₗ[A] N) (f : compactlySupported A G M) :
    cosetIntegral N ν (compactlySupported.map φ f) =
      compactlySupported.map φ (cosetIntegral M ν f) := by
  ext q
  induction q using QuotientGroup.induction_on
  rw [cosetIntegral_apply_mk, compactlySupported.map_apply, cosetIntegral_apply_mk,
    ← CompactOpensAddContent.integral_comp_comm]
  congr 1
  ext
  simp

/-- **Projection formula.** Functions pulled back from `G ⧸ H` come out of the integral along the
cosets of `H`. -/
theorem cosetIntegral_smulLocallyConstant_comap (ν : HaarMeasureWithValues A H)
    (f : compactlySupported A G A) (F : LocallyConstant (G ⧸ H) M) :
    cosetIntegral M ν
        (smulLocallyConstant f (F.comap ⟨(↑), QuotientGroup.continuous_mk⟩)) =
      smulLocallyConstant (cosetIntegral A ν f) F := by
  ext q
  induction q using QuotientGroup.induction_on with | H g =>
  rw [cosetIntegral_apply_mk, smulLocallyConstant_apply, cosetIntegral_apply_mk,
    ← LinearMap.toSpanSingleton_apply A M (F g), ← CompactOpensAddContent.integral_comp_comm]
  congr 1
  ext h
  simp

/-- The integral of the indicator of `x U` along a coset that it meets is the volume of `H ∩ U`, for
a compact open subgroup `U` of `G`. -/
theorem cosetIntegral_compactOpenIndicator_smul_apply (ν : HaarMeasureWithValues A H)
    {U : OpenSubgroup G} (hU : IsCompact (U : Set G)) {x y : G} (hxy : x⁻¹ * y ∈ U) :
    (cosetIntegral A ν ⟨compactOpenIndicator (x • U.toCompactOpens hU) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩ : LocallyConstant (G ⧸ H) A) y =
      ν ((U.comap H.subtype continuous_subtypeVal).toCompactOpens
        (OpenSubgroup.isCompact_comap_subtype hU hH)) := by
  classical
  rw [cosetIntegral_apply_mk, ← mul_one (ν _), ← smul_eq_mul,
    ← CompactOpensAddContent.integral_compactOpenIndicator]
  congr 1
  ext h
  have hiff : x⁻¹ * (y * h) ∈ U ↔ (h : G) ∈ U := by
    rw [← mul_assoc]
    exact U.mul_mem_cancel_left hxy
  have hcomap : h ∈ U.comap H.subtype continuous_subtypeVal ↔ (h : G) ∈ U :=
    OpenSubgroup.mem_comap
  simp [Set.indicator_apply, Set.mem_smul_set_iff_inv_smul_mem, hiff, hcomap]

end CosetIntegral

/-! ### Weil's formula -/

section Extension

variable [H.Normal]

/-- The iterated integral over `H` and `G ⧸ H` is invariant under left translation by `G`. -/
private theorem integral_cosetIntegral_compactlySupportedRep (ν : HaarMeasureWithValues A H)
    (μ : HaarMeasureWithValues A (G ⧸ H)) (x : G) (f : compactlySupported A G M) :
    μ.integral (cosetIntegral M ν (compactlySupportedRep A G G M x f)) =
      μ.integral (cosetIntegral M ν f) := by
  rw [cosetIntegral_compactlySupportedRep, ← compactlySupportedRep_quotientGroup_mk,
    integral_compactlySupportedRep]

/-- **The Haar measure of an extension.** Haar measures `ν` on a closed normal subgroup `H` and `μ`
on `G ⧸ H` give a Haar measure on `G`, for which the volume of a compact open set `K` is
`∫_{G ⧸ H} ν {h | g h ∈ K} dμ(g H)`. It is `A`-bilinear in `ν` and `μ`. -/
noncomputable def extension : HaarMeasureWithValues A H →ₗ[A]
    HaarMeasureWithValues A (G ⧸ H) →ₗ[A] HaarMeasureWithValues A G :=
  LinearMap.mk₂ A
    (fun ν μ ↦ ofInvariant (μ.integral ∘ₗ cosetIntegral A ν)
      (integral_cosetIntegral_compactlySupportedRep ν μ))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)

variable (ν : HaarMeasureWithValues A H) (μ : HaarMeasureWithValues A (G ⧸ H))

/-- The volume of a compact open set for the Haar measure of an extension. -/
@[simp]
theorem extension_apply (K : CompactOpens G) :
    extension ν μ K = μ.integral (cosetIntegral A ν
      ⟨compactOpenIndicator K 1, compactOpenIndicator_mem_compactlySupported K 1⟩) := by
  rw [extension, LinearMap.mk₂_apply, ofInvariant_apply, LinearMap.comp_apply]

/-- **Weil's formula**: `∫_G f = ∫_{G ⧸ H} ∫_H f(g h) dν(h) dμ(g H)` for the Haar measure on `G`
attached to `ν` and `μ`. -/
@[simp]
theorem integral_extension (f : compactlySupported A G M) :
    (extension ν μ).integral f = μ.integral (cosetIntegral M ν f) := by
  refine (LinearMap.congr_fun ((extension ν μ).eq_integral_of_apply_compactOpenIndicator
    (μ.integral ∘ₗ cosetIntegral M ν) fun K m ↦ ?_) f).symm
  have h : (⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ :
      compactlySupported A G M) = compactlySupported.map (LinearMap.toSpanSingleton A M m)
        ⟨compactOpenIndicator K 1, compactOpenIndicator_mem_compactlySupported K 1⟩ := by
    simp
  rw [LinearMap.comp_apply, h, cosetIntegral_map, CompactOpensAddContent.integral_comp_comm,
    LinearMap.toSpanSingleton_apply, extension_apply]

/-- **Weil's formula characterises the extension**: a Haar measure `κ` on `G` is the one attached to
`ν` and `μ` if and only if `∫_G f dκ = ∫_{G ⧸ H} ∫_H f(g h) dν(h) dμ(g H)` for all `A`-valued test
functions `f`. -/
theorem eq_extension_iff {κ : HaarMeasureWithValues A G} :
    κ = extension ν μ ↔
      ∀ f : compactlySupported A G A, κ.integral f = μ.integral (cosetIntegral A ν f) :=
  ⟨fun h f ↦ h ▸ integral_extension ν μ f, fun h ↦ integral_injective A G <|
    LinearMap.ext fun f ↦ (h f).trans (integral_extension ν μ f).symm⟩

/-- **The volume of a compact open subgroup** `U` of `G` is the volume of `H ∩ U` times the volume
of the image of `U` in `G ⧸ H`. -/
theorem extension_apply_toCompactOpens {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    {V : OpenSubgroup (G ⧸ H)} (hV : IsCompact (V : Set (G ⧸ H)))
    (hUV : (U : Subgroup G).map (QuotientGroup.mk' H) = V) :
    extension ν μ (U.toCompactOpens hU) =
      ν ((U.comap H.subtype continuous_subtypeVal).toCompactOpens
        (OpenSubgroup.isCompact_comap_subtype hU hH)) * μ (V.toCompactOpens hV) := by
  rw [extension_apply, mul_comm, ← smul_eq_mul,
    ← CompactOpensAddContent.integral_compactOpenIndicator]
  congr 1
  ext q
  by_cases hq : q ∈ V
  · rw [compactOpenIndicator_of_mem (by simpa using hq)]
    obtain ⟨y, hy, rfl⟩ : q ∈ (U : Subgroup G).map (QuotientGroup.mk' H) := by
      rwa [hUV, OpenSubgroup.mem_toSubgroup]
    have h := cosetIntegral_compactOpenIndicator_smul_apply ν hU (x := 1) (y := y)
      (by simpa using hy)
    simpa only [one_smul, QuotientGroup.mk'_apply] using h
  · induction q using QuotientGroup.induction_on with | H y =>
    rw [compactOpenIndicator_of_notMem (by simpa using hq), cosetIntegral_apply_mk,
      cosetSlice_eq_zero, map_zero]
    rintro ⟨x, hx, hxy⟩
    have hxU : x ∈ U := by
      by_contra hxU
      exact hx (compactOpenIndicator_of_notMem (by simpa using hxU) 1)
    refine hq ?_
    rw [← hxy, ← QuotientGroup.mk'_apply, ← OpenSubgroup.mem_toSubgroup, ← hUV]
    exact Subgroup.mem_map_of_mem _ hxU

/-- At the level of a compact open subgroup `U` of `G`, integration along cosets is `ν(H ∩ U)` times
summation along the fibres of `G ⧸ U → G ⧸ U H`. -/
private theorem cosetIntegral_rightInvariantEquiv_symm_apply_mk {U : OpenSubgroup G}
    (hU : IsCompact (U : Set G)) (φ : G ⧸ (U : Subgroup G) →₀ M) (x : G) :
    (cosetIntegral M ν (Submodule.inclusion
        (compactlySupportedRightInvariant_le_compactlySupported (R := A) (U : Subgroup G))
        ((compactlySupportedRightInvariantEquiv U hU).symm φ)) : LocallyConstant (G ⧸ H) M) x =
      ν ((U.comap H.subtype continuous_subtypeVal).toCompactOpens
        (OpenSubgroup.isCompact_comap_subtype hU hH)) •
        φ.mapDomain (Subgroup.quotientMapOfLE
          (le_sup_left : (U : Subgroup G) ≤ (U : Subgroup G) ⊔ H)) x := by
  classical
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ ψ hφ hψ =>
    simp only [map_add, Submodule.coe_add, add_apply, hφ, hψ, Finsupp.mapDomain_add, smul_add]
  | single q m =>
    induction q using QuotientGroup.induction_on with | H g =>
    have hf : Submodule.inclusion
        (compactlySupportedRightInvariant_le_compactlySupported (R := A) (U : Subgroup G))
        ((compactlySupportedRightInvariantEquiv U hU).symm (Finsupp.single (g : G ⧸ _) m)) =
        compactlySupported.map (LinearMap.toSpanSingleton A M m)
          ⟨compactOpenIndicator (g • U.toCompactOpens hU) 1,
            compactOpenIndicator_mem_compactlySupported _ 1⟩ := by
      ext y
      simp [Finsupp.single_apply, Set.indicator_apply, Set.mem_smul_set_iff_inv_smul_mem,
        eq_comm (a := (y : G ⧸ (U : Subgroup G))), QuotientGroup.eq]
    rw [hf, cosetIntegral_map, compactlySupported.map_apply, LinearMap.toSpanSingleton_apply,
      Finsupp.mapDomain_single, Subgroup.quotientMapOfLE_apply_mk, Finsupp.single_apply]
    split_ifs with hgx
    · obtain ⟨u, hu, h, hh, hx⟩ := Subgroup.mem_sup_of_normal_right.1 (QuotientGroup.eq.1 hgx.symm)
      rw [show x = g * u * h by rw [mul_assoc, hx, mul_inv_cancel_left],
        QuotientGroup.mk_mul_of_mem _ hh, cosetIntegral_compactOpenIndicator_smul_apply ν hU
          (by simpa using hu)]
    · rw [cosetIntegral_apply_mk, cosetSlice_eq_zero, map_zero, zero_smul, smul_zero]
      rintro ⟨y, hy, hyx⟩
      have hyU : g⁻¹ * y ∈ U := by
        by_contra hyU
        exact hy (compactOpenIndicator_of_notMem
          (by simpa [CompactOpens.mem_smul_iff_inv_smul_mem] using hyU) 1)
      exact hgx (QuotientGroup.eq.2 (Subgroup.mem_sup_of_normal_right.2
        ⟨g⁻¹ * y, hyU, y⁻¹ * x, QuotientGroup.eq.1 hyx, by group⟩)).symm

end Extension

end HaarMeasureWithValues

/-! ### Surjectivity -/

namespace HaarMeasureWithValues

variable {A G M : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [AddCommMonoid M] [Module A M] {H : Subgroup G} [hH : IsClosed (H : Set G)]
  {ν : HaarMeasureWithValues A H} {U₀ : OpenSubgroup H} {hU₀ : IsCompact (U₀ : Set H)}

/-- If some compact open subgroup of `H` has unit volume, then every open subgroup of `G` contains a
compact open subgroup `U` of `G` for which `H ∩ U` has unit volume. -/
private theorem exists_isUnit_apply_comap [WeaklyLocallyCompactSpace G]
    (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀))) (W : OpenSubgroup G) :
    ∃ (U : OpenSubgroup G) (hU : IsCompact (U : Set G)), U ≤ W ∧
      IsUnit (ν ((U.comap H.subtype continuous_subtypeVal).toCompactOpens
        (OpenSubgroup.isCompact_comap_subtype hU hH))) := by
  obtain ⟨V, hV⟩ := (U₀ : Subgroup H).exists_compactOpenSubgroup_comap_eq hU₀ U₀.isOpen
    (f := H.subtype) .subtypeVal
  have hU : IsCompact ((V.toOpenSubgroup ⊓ W : OpenSubgroup G) : Set G) :=
    V.isCompact.inter_right W.isClosed
  have hle : (V.toOpenSubgroup ⊓ W).comap H.subtype continuous_subtypeVal ≤ U₀ := fun h hh ↦ by
    rw [← OpenSubgroup.mem_toSubgroup, ← hV]
    exact (OpenSubgroup.mem_comap.1 hh).1
  exact ⟨_, hU, inf_le_right, ν.isUnit_apply_toCompactOpens_of_hasUnitProOrder hU₀ h₀ _
    ((ν.hasUnitProOrder_of_isUnit U₀ hU₀ h₀).mono_openSubgroup hU₀ hle)⟩

variable [T2Space G]

/-- **A cutoff function for the cosets of `H`.** Let `G` be nonarchimedean and locally compact. If
`ν` gives some compact open subgroup of `H` a unit volume, then for every compact subset `S` of
`G ⧸ H` there is a test function on `G` with integral `1` over each coset in `S`. -/
theorem exists_forall_cosetIntegral_eq_one [WeaklyLocallyCompactSpace G]
    (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀))) {S : Set (G ⧸ H)} (hS : IsCompact S) :
    ∃ f : compactlySupported A G A,
      ∀ q ∈ S, (cosetIntegral A ν f : LocallyConstant (G ⧸ H) A) q = 1 := by
  classical
  obtain ⟨U, hU, -, u, hu⟩ := exists_isUnit_apply_comap h₀ ⊤
  refine hS.induction_on ⟨0, by simp⟩ (fun S T hST ⟨f, hf⟩ ↦ ⟨f, fun q hq ↦ hf q (hST hq)⟩)
    (fun S T ⟨f, hf⟩ ⟨f', hf'⟩ ↦ ?_) fun q _ ↦ ?_
  · -- Use `f` over the clopen set where its integral is `1`, and `f'` over the complement.
    let C : Set (G ⧸ H) := (cosetIntegral A ν f : LocallyConstant (G ⧸ H) A) ⁻¹' {1}
    have hC : IsClopen C := (cosetIntegral A ν f).val.isLocallyConstant.isClopen_fiber 1
    refine ⟨smulLocallyConstant f ((LocallyConstant.charFn A hC).comap
        ⟨(↑), QuotientGroup.continuous_mk⟩) +
      smulLocallyConstant f' ((LocallyConstant.charFn A hC.compl).comap
        ⟨(↑), QuotientGroup.continuous_mk⟩), fun q hq ↦ ?_⟩
    rw [map_add, cosetIntegral_smulLocallyConstant_comap, cosetIntegral_smulLocallyConstant_comap]
    by_cases hqC : q ∈ C
    · have h1 : (cosetIntegral A ν f : LocallyConstant (G ⧸ H) A) q = 1 := hqC
      simp [LocallyConstant.coe_charFn, hqC, h1]
    · have h1 := hf' q (hq.resolve_left fun h ↦ hqC (hf q h))
      simp [LocallyConstant.coe_charFn, hqC, h1]
  · induction q using QuotientGroup.induction_on with | H x =>
    refine ⟨((↑) : G → G ⧸ H) '' (x • (U : Set G)), mem_nhdsWithin_of_mem_nhds <|
      (QuotientGroup.isOpenMap_coe _ (U.isOpen.smul x)).mem_nhds
        ⟨x, ⟨1, U.one_mem, by simp⟩, rfl⟩,
      (↑u⁻¹ : A) • ⟨compactOpenIndicator (x • U.toCompactOpens hU) 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [map_smul, Submodule.coe_smul, smul_apply,
      cosetIntegral_compactOpenIndicator_smul_apply ν hU
        (by simpa using Set.mem_smul_set_iff_inv_smul_mem.1 hy), ← hu, smul_eq_mul, Units.inv_mul]

/-- **A cutoff function over a compact open set.** Let `G` be nonarchimedean. If `ν` gives some
compact open subgroup of `H` a unit volume, then for every compact open subset `S` of `G ⧸ H` there
is a test function on `G` with integral `1` over each coset in `S`. Here `G` need not be assumed
locally compact. -/
theorem exists_forall_cosetIntegral_eq_one_of_isOpen (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀)))
    {S : Set (G ⧸ H)} (hS : IsCompact S) (hSo : IsOpen S) :
    ∃ f : compactlySupported A G A,
      ∀ q ∈ S, (cosetIntegral A ν f : LocallyConstant (G ⧸ H) A) q = 1 := by
  obtain rfl | ⟨q, hq⟩ := S.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  -- A nonempty compact open `S` makes `G ⧸ H`, and hence `G`, locally compact.
  have : LocallyCompactSpace H :=
    hU₀.locallyCompactSpace_of_mem_nhds_of_group (U₀.isOpen.mem_nhds U₀.one_mem)
  have : LocallyCompactSpace G :=
    QuotientGroup.locallyCompactSpace_of_isCompact_of_mem_nhds hS (hSo.mem_nhds hq)
  exact exists_forall_cosetIntegral_eq_one h₀ hS

/-- **Integration along cosets is surjective** if `G` is nonarchimedean and `ν` gives some compact
open subgroup of `H` a unit volume. -/
theorem cosetIntegral_surjective (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀))) :
    Surjective (cosetIntegral M ν) := fun F ↦ by
  obtain ⟨f, hf⟩ := exists_forall_cosetIntegral_eq_one_of_isOpen h₀
    (hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 F.property))
    (isClopen_support _).isOpen
  refine ⟨smulLocallyConstant f (F.val.comap ⟨(↑), QuotientGroup.continuous_mk⟩), ?_⟩
  rw [cosetIntegral_smulLocallyConstant_comap]
  ext q
  by_cases hq : F.val q = 0
  · simp [hq]
  · simp [hf q hq]

section Extension

variable [H.Normal]

/-- The Haar measure on `G ⧸ H` is determined by the Haar measure of the extension, if `G` is
nonarchimedean and `ν` gives some compact open subgroup of `H` a unit volume. -/
theorem extension_injective (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀))) :
    Injective (extension ν) := fun μ μ' h ↦ by
  refine integral_injective A _ (LinearMap.ext fun F ↦ ?_)
  obtain ⟨f, rfl⟩ := cosetIntegral_surjective h₀ F
  simp only [← integral_extension, h]

/-- **The integral over `G` depends only on the integrals along the cosets** of `H`, for every Haar
measure on `G`, if `G` is nonarchimedean and `ν` gives some compact open subgroup of `H` a unit
volume. -/
theorem integral_eq_of_cosetIntegral_eq (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀)))
    (κ : HaarMeasureWithValues A G) {f f' : compactlySupported A G M}
    (h : cosetIntegral M ν f = cosetIntegral M ν f') : κ.integral f = κ.integral f' := by
  by_cases h0 : f = 0 ∧ f' = 0
  · rw [h0.1, h0.2]
  have : WeaklyLocallyCompactSpace G := by
    obtain ⟨K, hK⟩ : ∃ K : OpenSubgroup G, IsCompact (K : Set G) :=
      (not_and_or.1 h0).elim exists_isCompact_openSubgroup_of_ne_zero
        exists_isCompact_openSubgroup_of_ne_zero
    have := hK.locallyCompactSpace_of_mem_nhds_of_group K.mem_nhds_one
    infer_instance
  -- Both functions are invariant under a compact open `U` for which `ν(H ∩ U)` is a unit.
  obtain ⟨W, hW⟩ := exists_openSubgroup_forall_mul_eq (mem_compactlySupported.1 f.property)
  obtain ⟨W', hW'⟩ := exists_openSubgroup_forall_mul_eq (mem_compactlySupported.1 f'.property)
  obtain ⟨U, hU, hUW, hν⟩ := exists_isUnit_apply_comap h₀ (W ⊓ W')
  let e := compactlySupportedRightInvariantEquiv (R := A) (M := M) U hU
  let F : compactlySupportedRightInvariant A M (U : Subgroup G) :=
    ⟨f, mem_compactlySupportedRightInvariant.2
      ⟨mem_compactlySupported.1 f.property, fun u hu x ↦ (hW u (hUW hu).1 x).2⟩⟩
  let F' : compactlySupportedRightInvariant A M (U : Subgroup G) :=
    ⟨f', mem_compactlySupportedRightInvariant.2
      ⟨mem_compactlySupported.1 f'.property, fun u hu x ↦ (hW' u (hUW hu).2 x).2⟩⟩
  let π := Subgroup.quotientMapOfLE (le_sup_left : (U : Subgroup G) ≤ (U : Subgroup G) ⊔ H)
  have hπ : (e F).mapDomain π = (e F').mapDomain π := by
    ext q
    induction q using QuotientGroup.induction_on with | H x =>
    refine hν.smul_left_cancel.1 ?_
    rw [← cosetIntegral_rightInvariantEquiv_symm_apply_mk ν hU,
      ← cosetIntegral_rightInvariantEquiv_symm_apply_mk ν hU, e.symm_apply_apply,
      e.symm_apply_apply]
    exact congrArg (fun k : compactlySupported A (G ⧸ H) M ↦ k.val x) h
  have hsum : (e F).sum (fun _ m ↦ m) = (e F').sum fun _ m ↦ m := by
    rw [← Finsupp.sum_mapDomain_index (f := π) (h := fun _ m ↦ m) (fun _ ↦ rfl) fun _ _ _ ↦ rfl,
      hπ, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) fun _ _ _ ↦ rfl]
  exact (κ.integral_eq_smul_sum U hU F).trans <| (congrArg _ hsum).trans
    (κ.integral_eq_smul_sum U hU F').symm

/-- **Every Haar measure on `G` is the Haar measure of an extension**, for the given `ν`, if `G` is
nonarchimedean and `ν` gives some compact open subgroup of `H` a unit volume. -/
theorem extension_surjective (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀))) :
    Surjective (extension ν) := fun κ ↦ by
  -- The integral against `κ` descends along the surjection `cosetIntegral A ν`.
  let s := surjInv (cosetIntegral_surjective (M := A) h₀)
  have hs (F) : cosetIntegral A ν (s F) = F := surjInv_eq _ F
  let L : compactlySupported A (G ⧸ H) A →ₗ[A] A :=
    { toFun F := κ.integral (s F)
      map_add' F F' := by
        rw [← map_add]
        exact integral_eq_of_cosetIntegral_eq h₀ κ (by simp only [map_add, hs])
      map_smul' c F := by
        rw [RingHom.id_apply, ← map_smul]
        exact integral_eq_of_cosetIntegral_eq h₀ κ (by simp only [map_smul, hs]) }
  have hL (f) : L (cosetIntegral A ν f) = κ.integral f :=
    integral_eq_of_cosetIntegral_eq h₀ κ (hs _)
  refine ⟨ofInvariant L fun q F ↦ ?_, ((eq_extension_iff ν _).2 fun f ↦ ?_).symm⟩
  · induction q using QuotientGroup.induction_on with | H x =>
    obtain ⟨f, rfl⟩ := cosetIntegral_surjective h₀ F
    rw [compactlySupportedRep_quotientGroup_mk, ← cosetIntegral_compactlySupportedRep, hL, hL,
      integral_compactlySupportedRep]
  · rw [integral_ofInvariant, hL]

/-- If `G` is nonarchimedean and `H` has a compact open subgroup of pro-order invertible in `A`,
then there is a Haar measure `ν` on `H` for which `μ ↦ extension ν μ` is a bijection between the
Haar measures on `G ⧸ H` and those on `G`. -/
theorem exists_bijective_extension {K : OpenSubgroup H} (hK : IsCompact (K : Set H))
    (hKA : HasUnitProOrder A K) :
    ∃ ν : HaarMeasureWithValues A H, Bijective (extension ν) :=
  have h₀ : IsUnit (normalized A K hK hKA (K.toCompactOpens hK)) := by simp
  ⟨_, extension_injective h₀, extension_surjective h₀⟩

/-- If `G` has arbitrarily small compact open subgroups of pro-order invertible in `A`, then there
is a Haar measure `ν` on `H` for which `μ ↦ extension ν μ` is a bijection between the Haar measures
on `G ⧸ H` and those on `G`. -/
theorem exists_bijective_extension_of_hasCofinalUnitProOrder {A G : Type*} [CommSemiring A]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {H : Subgroup G}
    [hH : IsClosed (H : Set G)] [H.Normal] (hG : HasCofinalUnitProOrder A G) :
    ∃ ν : HaarMeasureWithValues A H, Bijective (extension ν) := by
  have := hG.nonarchimedeanGroup
  obtain ⟨K, hK, hKA, -⟩ :=
    (hG.comap (f := H.subtype) hH.isClosedEmbedding_subtypeVal).exists_openSubgroup_subset
      Filter.univ_mem
  exact exists_bijective_extension hK hKA

end Extension

end HaarMeasureWithValues

end TauCeti
