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
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Map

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
`G`. If in addition `G` has a compact open subgroup of invertible pro-order, then every Haar measure
on `G` comes from a Haar measure on `G ⧸ H`.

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
* `TauCeti.HaarMeasureWithValues.extension_injective`,
  `TauCeti.HaarMeasureWithValues.extension_surjective`: under the same hypotheses the measure on
  `G ⧸ H` is determined by the measure on `G`, and every Haar measure on `G` arises if `G` has a
  compact open subgroup of invertible pro-order.
* `TauCeti.HaarMeasureWithValues.exists_bijective_extension`: if `G` has arbitrarily small compact
  open subgroups of pro-order invertible in `A`, there is a `ν` for which the Haar measures on
  `G ⧸ H` and on `G` correspond.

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
  compactOpenIndicator_mem_compactlySupported hasCompactSupport_iff_isCompact_support
  hasCompactSupport_liftQuotient_iff isClopen_support liftQuotient_mk)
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
  have h (F : compactlySupported A (G ⧸ H) M) : compactlySupportedRep A G (G ⧸ H) M x F =
      compactlySupportedRep A (G ⧸ H) (G ⧸ H) M (x : G ⧸ H) F := by
    ext q
    induction q using QuotientGroup.induction_on
    simp
  rw [cosetIntegral_compactlySupportedRep, h, integral_compactlySupportedRep]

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

end Extension

end HaarMeasureWithValues

/-! ### Surjectivity -/

namespace HaarMeasureWithValues

variable {A G M : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [AddCommMonoid M] [Module A M] {H : Subgroup G} [hH : IsClosed (H : Set G)]
  {ν : HaarMeasureWithValues A H} {U₀ : OpenSubgroup H} {hU₀ : IsCompact (U₀ : Set H)}

/-- If some compact open subgroup of `H` has unit volume, then `G` has a compact open subgroup `U`
for which `H ∩ U` has unit volume. -/
private theorem exists_isUnit_apply_comap [WeaklyLocallyCompactSpace G]
    (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀))) :
    ∃ (U : OpenSubgroup G) (hU : IsCompact (U : Set G)),
      IsUnit (ν ((U.comap H.subtype continuous_subtypeVal).toCompactOpens
        (OpenSubgroup.isCompact_comap_subtype hU hH))) := by
  obtain ⟨V, hV⟩ := (U₀ : Subgroup H).exists_compactOpenSubgroup_comap_eq hU₀ U₀.isOpen
    (f := H.subtype) .subtypeVal
  have hVU : V.toOpenSubgroup.comap H.subtype continuous_subtypeVal = U₀ :=
    OpenSubgroup.toSubgroup_injective hV
  exact ⟨V.toOpenSubgroup, V.isCompact, by simpa only [hVU] using h₀⟩

variable [T2Space G]

/-- **A cutoff function for the cosets of `H`.** Let `G` be nonarchimedean and locally compact. If
`ν` gives some compact open subgroup of `H` a unit volume, then for every compact subset `S` of
`G ⧸ H` there is a test function on `G` with integral `1` over each coset in `S`. -/
theorem exists_forall_cosetIntegral_eq_one [WeaklyLocallyCompactSpace G]
    (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀))) {S : Set (G ⧸ H)} (hS : IsCompact S) :
    ∃ f : compactlySupported A G A,
      ∀ q ∈ S, (cosetIntegral A ν f : LocallyConstant (G ⧸ H) A) q = 1 := by
  classical
  obtain ⟨U, hU, u, hu⟩ := exists_isUnit_apply_comap h₀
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

/-- **Every Haar measure on `G` is the Haar measure of an extension**, for the given `ν`, if `G` is
nonarchimedean and has a compact open subgroup of pro-order invertible in `A`, and `ν` gives some
compact open subgroup of `H` a unit volume. -/
theorem extension_surjective (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀))) {U : OpenSubgroup G}
    (hU : IsCompact (U : Set G)) (hUA : HasUnitProOrder A U) :
    Surjective (extension ν) := fun κ ↦ by
  have : NonarchimedeanGroup U := inferInstanceAs (NonarchimedeanGroup (U : Subgroup G))
  obtain ⟨u, hu⟩ := ν.isUnit_apply_toCompactOpens_of_hasUnitProOrder hU₀ h₀
    (OpenSubgroup.isCompact_comap_subtype hU hH) (hUA.comap hU (f := H.subtype) .subtypeVal)
  have hπ : IsOpenMap (QuotientGroup.mk' H) := QuotientGroup.isOpenMap_coe
  have hV : IsCompact (U.map _ hπ : Set (G ⧸ H)) := by
    rw [OpenSubgroup.coe_map]
    exact hU.image QuotientGroup.continuous_mk
  have hVA : HasUnitProOrder A (U.map _ hπ : Subgroup (G ⧸ H)) := by
    rw [OpenSubgroup.toSubgroup_map]
    exact hUA.map_subgroup QuotientGroup.continuous_mk
  -- Both measures give `U` the same volume, so they agree.
  refine ⟨(↑u⁻¹ * κ (U.toCompactOpens hU)) • normalized A (U.map _ hπ) hV hVA,
    ext_of_apply_toCompactOpens_eq hU hUA ?_⟩
  rw [extension_apply_toCompactOpens ν _ hU hV (OpenSubgroup.toSubgroup_map ..).symm, ← hu]
  simp

/-- If `G` has arbitrarily small compact open subgroups of pro-order invertible in `A`, then there
is a Haar measure `ν` on `H` for which `μ ↦ extension ν μ` is a bijection between the Haar measures
on `G ⧸ H` and those on `G`. -/
theorem exists_bijective_extension {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {H : Subgroup G} [hH : IsClosed (H : Set G)] [H.Normal]
    (hG : HasCofinalUnitProOrder A G) :
    ∃ ν : HaarMeasureWithValues A H, Bijective (extension ν) := by
  have := hG.nonarchimedeanGroup
  obtain ⟨K, hK, hKA, -⟩ :=
    (hG.comap (f := H.subtype) hH.isClosedEmbedding_subtypeVal).exists_openSubgroup_subset
      Filter.univ_mem
  obtain ⟨U, hU, hUA, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
  have h₀ : IsUnit (normalized A K hK hKA (K.toCompactOpens hK)) := by simp
  exact ⟨_, extension_injective h₀, extension_surjective h₀ hU hUA⟩

end Extension

end HaarMeasureWithValues

end TauCeti
