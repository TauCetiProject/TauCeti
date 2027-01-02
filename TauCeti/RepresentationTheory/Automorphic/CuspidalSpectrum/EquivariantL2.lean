/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.Twist
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.LocallyIntegrable
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.Character
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The cuspidal subspace of `L²(H \ 𝒢, ω)`

Let `𝒢` be a second countable locally compact Hausdorff group, `H` a closed subgroup with a unitary
character `ω`, and `ρ` a nonzero right invariant measure on `H \ 𝒢`, finite on compact sets. Let `N`
be a family of subgroups of `𝒢` such that `H ∩ N i` is discrete and cocompact in `N i` and `ω` is
trivial on it. A function `f` on `𝒢` with `f (h x) = ω h • f x` is then left invariant under
`H ∩ N i`, and has a constant term

`f_{N i}(g) = ∫ f (n g) dn`, over `(H ∩ N i) \ N i`.

A class in `L²(H \ 𝒢, ω; ρ)` is *cuspidal* if the constant terms of a function that represents it
vanish for every `i` and almost every `g`. The main case is that of the adelic points `𝒢` of a
reductive group over a number field, the product `H` of its rational points and the adelic points of
its centre, a character `ω` of the centre, and the unipotent radicals of the proper rational
parabolic subgroups: this is the space of square integrable cusp forms with central character `ω`.

Constant terms of functions in `L²(H \ 𝒢, ω; ρ)` are bounded in `L¹` over compact sets by the `L²`
norm. So for a compact set `K` the constant term defines a continuous linear map to `L¹(K)`, and the
cuspidal subspace is the common kernel of these maps. It is therefore closed. It is stable under
right translation, so `𝒢` acts on it. For the trivial character it is the space
`Subgroup.cuspidalLp`.

## Main definitions

* `TauCeti.EquivariantL2.cuspidalSubspace E ρ hN`: the cuspidal subspace.
* `TauCeti.EquivariantL2.cuspidalRightTranslation E ρ hN`: the representation of `𝒢` on it by right
  translation.

## Main results

* `TauCeti.EquivariantL2.toEquivariantL2_mem_cuspidalSubspace_iff`: the class of `f` is cuspidal
  exactly when the constant terms of `f` vanish almost everywhere.
* `TauCeti.EquivariantL2.toEquivariantL2_mem_cuspidalSubspace_iff_of_continuous`: if `f` is
  continuous, they then vanish identically.
* `TauCeti.EquivariantL2.isClosed_cuspidalSubspace`: the cuspidal subspace is closed.
* `TauCeti.EquivariantL2.isUnitary_cuspidalRightTranslation`,
  `TauCeti.EquivariantL2.continuous_cuspidalRightTranslation_apply`: right translation on the
  cuspidal subspace is unitary and strongly continuous.
* `TauCeti.EquivariantL2.equivLp_mem_cuspidalLp_iff`: the comparison with `Subgroup.cuspidalLp` for
  the trivial character.
* `TauCeti.EquivariantL2.cuspidalSubspace_le_of_conj`: the cuspidal subspace depends only on the
  conjugacy classes of the subgroups `N i` under `H`.
* `TauCeti.EquivariantL2.twist_mem_cuspidalSubspace_iff`,
  `TauCeti.EquivariantL2.finrank_contIntertwiningMap_charTwist_cuspidalRightTranslation`: twisting
  by a unitary character `χ` of `𝒢` that is trivial on every `N i` takes the cuspidal subspace for
  `ω` to that for `χ ω`, and a representation `σ` has the same multiplicity in the first as its
  twist by `χ` has in the second.
* `TauCeti.EquivariantL2.toEquivariantL2_character_mem_orthogonal_cuspidalSubspace`: a unitary
  character of `𝒢` in `L²(H \ 𝒢, ω; ρ)` that is trivial on some `N i` is orthogonal to the cuspidal
  subspace.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §4.4.
* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §10.
-/

public noncomputable section

open MeasureTheory Measure MulAction Set TopologicalSpace
open scoped ContRepresentation ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace EquivariantL2

variable {𝕜 𝒢 E ι : Type*} [RCLike 𝕜] [Group 𝒢] [MeasurableSpace 𝒢] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] {H : Subgroup 𝒢} {ω : H →* unitary 𝕜}
  {ρ : Measure (orbitRel.Quotient H 𝒢)} {f : 𝒢 → E}

/-- A function that transforms under `ω` is left invariant under `H ∩ N`, if `ω` is trivial
there. -/
private theorem apply_mul_of_mem_inf {N : Subgroup 𝒢} (hN : ∀ h : H, (h : 𝒢) ∈ N → ω h = 1)
    (hf : IsEquivariantL2 ω ρ f) : ∀ γ ∈ H ⊓ N, ∀ x, f (γ * x) = f x := fun γ hγ x ↦ by
  simpa [Subgroup.smul_def, hN ⟨γ, hγ.1⟩ hγ.2] using hf.map_smul ⟨γ, hγ.1⟩ x

variable [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [LocallyCompactSpace 𝒢]
  [SecondCountableTopology 𝒢] [T2Space 𝒢] [BorelSpace 𝒢] [IsClosed (H : Set 𝒢)]
  [NormedSpace ℝ E] [IsFiniteMeasureOnCompacts ρ] [NeZero ρ]
  [SMulInvariantMeasure 𝒢ᵐᵒᵖ (orbitRel.Quotient H 𝒢) ρ]

/-! ### Constant terms in `L¹` over compact sets -/

section ConstantTerm

variable {N : Subgroup 𝒢} [LocallyCompactSpace N] [DiscreteTopology (H.subgroupOf N)]
  [CompactSpace (N ⧸ H.subgroupOf N)]

/-- The integral of the norm of the constant term over a compact subset of `𝒢` is bounded by a
multiple of the `L²` norm. -/
private theorem exists_setLIntegral_constantTerm_le (hN : ∀ h : H, (h : 𝒢) ∈ N → ω h = 1)
    {K : Set 𝒢} (hK : IsCompact K) :
    ∃ c : ℝ≥0, ∀ {f : 𝒢 → E} (hf : IsEquivariantL2 ω ρ f),
      ∫⁻ g in K, ‖H.constantTerm N f g‖ₑ ∂haar ≤ c * ‖hf.toEquivariantL2‖ₑ := by
  obtain ⟨K', hK', h⟩ :=
    H.exists_isCompact_setLIntegral_eNorm_constantTerm_le (V := E) N haar hK
  obtain ⟨c, hc⟩ := exists_setLIntegral_eNorm_le (E := E) ω ρ haar hK'
  exact ⟨c, fun hf ↦ (h hf.stronglyMeasurable (apply_mul_of_mem_inf hN hf)).trans (hc hf)⟩

/-- The constant term is integrable over compact sets. -/
private theorem memLp_constantTerm (hN : ∀ h : H, (h : 𝒢) ∈ N → ω h = 1) (K : Compacts 𝒢)
    (hf : IsEquivariantL2 ω ρ f) :
    MemLp (H.constantTerm N f) 1 (haar.restrict (K : Set 𝒢)) := by
  obtain ⟨c, hc⟩ := exists_setLIntegral_constantTerm_le (E := E) (ρ := ρ) hN K.isCompact
  have hm := (H.stronglyMeasurable_constantTerm N hf.stronglyMeasurable).aestronglyMeasurable
    (μ := haar.restrict (K : Set 𝒢))
  rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero, eLpNorm_one_eq_lintegral_eNorm hm]
  exact (hc hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)

/-- The constant term along `N`, restricted to a compact set `K`, as a continuous linear map from
`L²(H \ 𝒢, ω; ρ)` to `L¹(K)`. -/
private def constantTermCLM (hN : ∀ h : H, (h : 𝒢) ∈ N → ω h = 1) (K : Compacts 𝒢) :
    EquivariantL2 ω ρ E →L[𝕜] Lp E 1 (haar.restrict (K : Set 𝒢)) :=
  have h := exists_setLIntegral_constantTerm_le (E := E) (ρ := ρ) hN K.isCompact
  liftCLM (fun _ hf ↦ (memLp_constantTerm hN K hf).toLp)
    (fun f g hf hg ↦ by
      have hint {f : 𝒢 → E} (hf : IsEquivariantL2 ω ρ f) : LocallyIntegrable f haar := by
        refine locallyIntegrable_iff.2 fun L hL ↦ ⟨hf.stronglyMeasurable.aestronglyMeasurable, ?_⟩
        obtain ⟨c, hc⟩ := exists_setLIntegral_eNorm_le (E := E) ω ρ haar hL
        exact (hc hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)
      rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
      exact ae_restrict_of_ae (H.constantTerm_add_ae N hf.stronglyMeasurable
        (apply_mul_of_mem_inf hN hf) (hint hf) hg.stronglyMeasurable
        (apply_mul_of_mem_inf hN hg) (hint hg)))
    (fun c f hf ↦ by
      have : SMulCommClass ℝ 𝕜 E := (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm
      rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff, Subgroup.constantTerm_smul])
    h.choose fun f hf ↦ by
      have hm := memLp_constantTerm hN K hf
      have hle := h.choose_spec hf
      rw [← eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable, ← Lp.eNorm_toLp hm,
        ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

private theorem constantTermCLM_toEquivariantL2_eq_zero_iff
    (hN : ∀ h : H, (h : 𝒢) ∈ N → ω h = 1) (K : Compacts 𝒢) (hf : IsEquivariantL2 ω ρ f) :
    constantTermCLM hN K hf.toEquivariantL2 = 0 ↔
      H.constantTerm N f =ᵐ[haar.restrict (K : Set 𝒢)] 0 := by
  rw [constantTermCLM, liftCLM_toEquivariantL2, Lp.eq_zero_iff_ae_eq_zero]
  exact (memLp_constantTerm hN K hf).coeFn_toLp.congr_left

end ConstantTerm

/-! ### The cuspidal subspace -/

variable {N : ι → Subgroup 𝒢} [∀ i, LocallyCompactSpace (N i)]
  [∀ i, DiscreteTopology (H.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ H.subgroupOf (N i))]

variable (E ρ) in
/-- The **cuspidal subspace** of `L²(H \ 𝒢, ω; ρ)` for a family `N` of subgroups with `ω` trivial on
`H ∩ N i`: the classes of the functions `f` for which `∫ f (n * g) dn`, over `(H ∩ N i) \ N i`,
vanishes for every `i` and almost every `g` in `𝒢`. -/
def cuspidalSubspace (hN : ∀ i, ∀ h : H, (h : 𝒢) ∈ N i → ω h = 1) :
    Submodule 𝕜 (EquivariantL2 ω ρ E) :=
  ⨅ (i) (K : Compacts 𝒢), (constantTermCLM (hN i) K).ker

variable {hN : ∀ i, ∀ h : H, (h : 𝒢) ∈ N i → ω h = 1}

/-- **Cuspidality of the class of `f`** means that the constant terms of `f` vanish almost
everywhere, for any Haar measure on `𝒢`. -/
theorem toEquivariantL2_mem_cuspidalSubspace_iff (μ : Measure 𝒢) [μ.IsHaarMeasure]
    (hf : IsEquivariantL2 ω ρ f) :
    hf.toEquivariantL2 ∈ cuspidalSubspace E ρ hN ↔ ∀ i, H.constantTerm (N i) f =ᵐ[μ] 0 := by
  simp only [cuspidalSubspace, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    constantTermCLM_toEquivariantL2_eq_zero_iff]
  refine forall_congr' fun i ↦ ⟨fun h ↦ (absolutelyContinuous_isHaarMeasure μ haar).ae_eq ?_,
    fun h K ↦ ae_restrict_of_ae ((absolutelyContinuous_isHaarMeasure haar μ).ae_eq h)⟩
  rw [Filter.EventuallyEq, ← Measure.restrict_univ (μ := haar), ← iUnion_compactCovering 𝒢,
    ae_restrict_iUnion_iff]
  exact fun k ↦ h ⟨_, isCompact_compactCovering 𝒢 k⟩

/-- The class of a continuous function `f` is cuspidal exactly when the constant terms of `f` vanish
identically. -/
theorem toEquivariantL2_mem_cuspidalSubspace_iff_of_continuous (hf : IsEquivariantL2 ω ρ f)
    (hfc : Continuous f) :
    hf.toEquivariantL2 ∈ cuspidalSubspace E ρ hN ↔ ∀ i, H.constantTerm (N i) f = 0 := by
  rw [toEquivariantL2_mem_cuspidalSubspace_iff haar]
  refine forall_congr' fun i ↦ ?_
  have : SecondCountableTopology (N i) := TopologicalSpace.Subtype.secondCountableTopology _
  exact (H.continuous_constantTerm (N i) hfc (apply_mul_of_mem_inf (hN i) hf)).ae_eq_iff_eq haar
    continuous_zero

variable (E ρ hN) in
/-- The cuspidal subspace is closed. -/
theorem isClosed_cuspidalSubspace :
    IsClosed (cuspidalSubspace E ρ hN : Set (EquivariantL2 ω ρ E)) := by
  simp only [cuspidalSubspace, Submodule.coe_iInf]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun K ↦ (constantTermCLM (hN i) K).isClosed_ker

/-- The cuspidal subspace is complete if the values are taken in a complete space. -/
instance [CompleteSpace E] : CompleteSpace (cuspidalSubspace E ρ hN) :=
  (isClosed_cuspidalSubspace E ρ hN).completeSpace_coe

/-- The cuspidal subspace is stable under right translation. -/
theorem rightTranslation_mem_cuspidalSubspace {u : EquivariantL2 ω ρ E}
    (hu : u ∈ cuspidalSubspace E ρ hN) (y : 𝒢) :
    rightTranslation 𝒢 E ω ρ y u ∈ cuspidalSubspace E ρ hN := by
  induction u using induction_on with | h f hf => ?_
  rw [rightTranslation_toEquivariantL2, toEquivariantL2_mem_cuspidalSubspace_iff haar]
  intro i
  simp only [op_smul_eq_mul, Subgroup.constantTerm_comp_mul_right]
  exact (quasiMeasurePreserving_mul_right haar y).ae_eq_comp
    ((toEquivariantL2_mem_cuspidalSubspace_iff haar hf).1 hu i)

variable (E ρ hN) in
/-- The representation of `𝒢` by right translation on the cuspidal subspace of
`L²(H \ 𝒢, ω; ρ)`. -/
def cuspidalRightTranslation : ContRepresentation 𝕜 𝒢 (cuspidalSubspace E ρ hN) :=
  (rightTranslation 𝒢 E ω ρ).subrepresentation (cuspidalSubspace E ρ hN) fun y _ hu ↦
    rightTranslation_mem_cuspidalSubspace hu y

/-- The representation on the cuspidal subspace is a subrepresentation of right translation. -/
theorem cuspidalRightTranslation_eq_subrepresentation :
    cuspidalRightTranslation E ρ hN = (rightTranslation 𝒢 E ω ρ).subrepresentation
      (cuspidalSubspace E ρ hN) fun y _ hu ↦ rightTranslation_mem_cuspidalSubspace hu y :=
  (rfl)

/-- The action on the cuspidal subspace is the restriction of right translation. -/
@[simp]
theorem coe_cuspidalRightTranslation_apply (y : 𝒢) (u : cuspidalSubspace E ρ hN) :
    (cuspidalRightTranslation E ρ hN y u : EquivariantL2 ω ρ E) = rightTranslation 𝒢 E ω ρ y u :=
  ContRepresentation.coe_subrepresentation_apply y u

/-- Right translation on the cuspidal subspace is strongly continuous. -/
theorem continuous_cuspidalRightTranslation_apply (u : cuspidalSubspace E ρ hN) :
    Continuous fun y ↦ cuspidalRightTranslation E ρ hN y u :=
  continuous_induced_rng.2 <| (continuous_rightTranslation_apply_of_isClosed
    (u : EquivariantL2 ω ρ E)).congr fun y ↦ (coe_cuspidalRightTranslation_apply y u).symm

/-- Right translation on the cuspidal subspace is unitary. -/
theorem isUnitary_cuspidalRightTranslation : (cuspidalRightTranslation E ρ hN).IsUnitary :=
  isUnitary_rightTranslation.subrepresentation _

/-- An element `z` of `H` that is central in `𝒢` acts on the cuspidal subspace by the scalar
`ω z`. -/
theorem cuspidalRightTranslation_apply_of_mem_center (z : H)
    (hz : (z : 𝒢) ∈ Subgroup.center 𝒢) (u : cuspidalSubspace E ρ hN) :
    cuspidalRightTranslation E ρ hN z u = (ω z : 𝕜) • u :=
  Subtype.ext <| by
    rw [coe_cuspidalRightTranslation_apply, rightTranslation_apply_of_mem_center z hz,
      Submodule.coe_smul]

/-! ### Change of the family of subgroups -/

/-- Passing to a subfamily, or repeating members of the family, weakens the cuspidality
condition. -/
theorem cuspidalSubspace_le_comp {κ : Type*} (j : κ → ι) :
    cuspidalSubspace E ρ hN ≤ cuspidalSubspace E ρ (N := fun k ↦ N (j k)) fun k ↦ hN (j k) :=
  fun u hu ↦ by
    induction u using induction_on with | h f hf => ?_
    rw [toEquivariantL2_mem_cuspidalSubspace_iff haar] at hu ⊢
    exact fun k ↦ hu (j k)

/-- For the empty family every class is cuspidal. -/
@[simp]
theorem cuspidalSubspace_eq_top_of_isEmpty [IsEmpty ι] : cuspidalSubspace E ρ hN = ⊤ := by
  simp [cuspidalSubspace]

/-- **Cuspidality depends only on conjugacy classes.** If every member of the family `N'` is
conjugate under `H` to a member of `N`, then classes cuspidal for `N` are cuspidal for `N'`. -/
theorem cuspidalSubspace_le_of_conj {κ : Type*} {N' : κ → Subgroup 𝒢}
    [∀ k, LocallyCompactSpace (N' k)] [∀ k, DiscreteTopology (H.subgroupOf (N' k))]
    [∀ k, CompactSpace (N' k ⧸ H.subgroupOf (N' k))]
    {hN' : ∀ k, ∀ h : H, (h : 𝒢) ∈ N' k → ω h = 1}
    (h : ∀ k, ∃ i, ∃ γ : H, (N i).map (MulAut.conj (γ : 𝒢)) = N' k) :
    cuspidalSubspace E ρ hN ≤ cuspidalSubspace E ρ hN' := by
  borelize 𝒢 E
  refine fun u hu ↦ ?_
  induction u using induction_on with | h f hf => ?_
  rw [toEquivariantL2_mem_cuspidalSubspace_iff haar] at hu ⊢
  intro k
  obtain ⟨i, γ, hNγ⟩ := h k
  have : SecondCountableTopology (N i) := TopologicalSpace.Subtype.secondCountableTopology _
  filter_upwards [(measurePreserving_mul_left haar (γ : 𝒢)⁻¹).quasiMeasurePreserving.ae (hu i)]
    with g hg
  have : SMulCommClass ℝ 𝕜 E := (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm
  have hfγ : (fun x ↦ f (γ * x)) = (ω γ : 𝕜) • f := funext (hf.map_smul γ)
  have hfg := H.constantTerm_mul_left_eq_constantTerm_comp_mul_left (N i) γ.property hNγ
    hf.stronglyMeasurable.measurable (apply_mul_of_mem_inf (hN' k) hf) ((γ : 𝒢)⁻¹ * g)
  rw [mul_inv_cancel_left, hfγ, Subgroup.constantTerm_smul, Pi.smul_apply, hg] at hfg
  simpa using hfg

/-! ### The trivial character -/

/-- **The trivial character**: the identification of `L²(H \ 𝒢, 1; ρ)` with `L²(H \ 𝒢, ρ)` matches
the cuspidal subspaces. -/
@[simp]
theorem equivLp_mem_cuspidalLp_iff {u : EquivariantL2 (1 : H →* unitary 𝕜) ρ E} :
    equivLp ρ u ∈ H.cuspidalLp E 2 ρ N 𝕜 ↔
      u ∈ cuspidalSubspace E ρ (N := N) fun _ _ _ ↦ one_apply _ := by
  induction u using induction_on with | h f hf => ?_
  rw [equivLp_toEquivariantL2, toEquivariantL2_mem_cuspidalSubspace_iff haar,
    H.mem_cuspidalLp_iff_of_ae_eq haar (f := f)]
  exact H.comp_mk_ae_eq_of_ae_eq_out haar
    (fun h g ↦ by simpa [Subgroup.smul_def] using hf.map_smul h g) hf.memLp_out.coeFn_toLp

/-! ### Twists by a character -/

section Twist

variable {ω' : H →* unitary 𝕜} {χ : 𝒢 →* unitary 𝕜} (hχ : Measurable fun g ↦ (χ g : 𝕜))
  (hω : ∀ k : H, ω' k = χ k * ω k) (hχN : ∀ i, ∀ n ∈ N i, χ n = 1)
  {hN' : ∀ i, ∀ h : H, (h : 𝒢) ∈ N i → ω' h = 1}

include hχN in
/-- **Twists of cuspidal classes are cuspidal.** Multiplication by a unitary character `χ` of `𝒢`
that is trivial on every member of the family `N` maps exactly the cuspidal classes to cuspidal
classes. -/
theorem twist_mem_cuspidalSubspace_iff {u : EquivariantL2 ω ρ E} :
    twist hχ hω u ∈ cuspidalSubspace E ρ hN' ↔ u ∈ cuspidalSubspace E ρ hN := by
  induction u using induction_on with | h f hf => ?_
  rw [twist_toEquivariantL2, toEquivariantL2_mem_cuspidalSubspace_iff haar,
    toEquivariantL2_mem_cuspidalSubspace_iff haar]
  refine forall_congr' fun i ↦ Filter.eventually_congr (.of_forall fun g ↦ ?_)
  rw [H.constantTerm_smul_of_mul_left (N i) fun n hn x ↦ by rw [map_mul, hχN i n hn, one_mul]]
  exact smul_eq_zero_iff_right (norm_ne_zero_iff.1 (by simp))

include hχ hω hχN in
/-- **Twists of the cuspidal spectrum**: for a unitary character `χ` of `𝒢` that is trivial on every
member of the family `N`, the twist by `χ` of the representation on the cuspidal subspace for `ω` is
unitarily equivalent to the representation on the cuspidal subspace for `ω' = χ ω`. -/
theorem unitarilyEquivalent_charTwist_cuspidalRightTranslation :
    (ContRepresentation.charTwist (Unitary.toUnits.comp χ)
      (cuspidalRightTranslation E ρ hN)).UnitarilyEquivalent
      (cuspidalRightTranslation E ρ hN') := by
  let e : EquivariantL2 ω ρ E ≃ₗᵢ[𝕜] EquivariantL2 ω' ρ E := twist hχ hω
  have hmap : (cuspidalSubspace E ρ hN).map (e.toLinearEquiv : _ →ₗ[𝕜] _) =
      cuspidalSubspace E ρ hN' := by
    ext u
    obtain ⟨u, rfl⟩ := e.surjective u
    exact (Submodule.mem_map_equiv ..).trans <| (iff_of_eq <|
      congrArg (· ∈ cuspidalSubspace E ρ hN) (e.symm_apply_apply u)).trans
        (twist_mem_cuspidalSubspace_iff hχ hω hχN).symm
  refine ContRepresentation.unitarilyEquivalent_iff.2
    ⟨⟨e.toLinearEquiv.ofSubmodules _ _ hmap, fun u ↦ e.norm_map u⟩, fun g u ↦ Subtype.ext ?_⟩
  rw [coe_cuspidalRightTranslation_apply, ContRepresentation.charTwist_apply_apply]
  -- The equivalence of the subspaces is the restriction of `e`.
  change e ((χ g : 𝕜) • (cuspidalRightTranslation E ρ hN g u : EquivariantL2 ω ρ E)) =
    rightTranslation 𝒢 E ω' ρ g (e u)
  rw [map_smul, coe_cuspidalRightTranslation_apply, rightTranslation_twist]

include hχ hω hχN in
/-- **Twisting preserves cuspidal multiplicities**: a representation `σ` of `𝒢` has the same
multiplicity in the cuspidal subspace for `ω` as its twist by `χ` has in the cuspidal subspace for
`ω' = χ ω`. -/
theorem finrank_contIntertwiningMap_charTwist_cuspidalRightTranslation {V : Type*} [AddCommGroup V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V] [ContinuousConstSMul 𝕜 V]
    (σ : ContRepresentation 𝕜 𝒢 V) :
    Module.finrank 𝕜 (ContRepresentation.charTwist (Unitary.toUnits.comp χ) σ →ⁱL
        cuspidalRightTranslation E ρ hN') =
      Module.finrank 𝕜 (σ →ⁱL cuspidalRightTranslation E ρ hN) :=
  ((unitarilyEquivalent_charTwist_cuspidalRightTranslation hχ hω
    hχN).finrank_contIntertwiningMap_eq _).symm.trans
      (ContIntertwiningMap.charTwistLinearEquiv _).finrank_eq.symm

end Twist

/-! ### Characters are orthogonal to cusp forms -/

/-- **One-dimensional representations are not cuspidal.** Let `χ` be a unitary character of `𝒢` that
lies in `L²(H \ 𝒢, ω; ρ)` and is trivial on some member of the family `N`. Then `χ` is orthogonal to
the cuspidal subspace. -/
theorem toEquivariantL2_character_mem_orthogonal_cuspidalSubspace {χ : 𝒢 →* unitary 𝕜}
    (hχ : IsEquivariantL2 ω ρ fun g ↦ (χ g : 𝕜)) {i : ι} (hi : ∀ n ∈ N i, χ n = 1) :
    hχ.toEquivariantL2 ∈ (cuspidalSubspace 𝕜 ρ hN)ᗮ := by
  let W := cuspidalSubspace 𝕜 ρ hN
  -- The projection of `χ` to the cuspidal subspace is a multiple `c χ` of `χ`.
  have hP : W.starProjection hχ.toEquivariantL2 ∈ Submodule.span 𝕜 {hχ.toEquivariantL2} :=
    (mem_span_character_iff hχ).2 fun g ↦ by
      rw [← isUnitary_rightTranslation.starProjection_apply_comm
        (fun g _ hv ↦ rightTranslation_mem_cuspidalSubspace hv g), rightTranslation_character,
        map_smul]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hP
  rw [← Submodule.starProjection_apply_eq_zero_iff, ← hc]
  by_contra h
  have hmem : hχ.toEquivariantL2 ∈ W :=
    (W.smul_mem_iff fun h0 ↦ h (by rw [h0, zero_smul])).1 (hc ▸ W.starProjection_apply_mem _)
  -- But `χ` is its own constant term along `N i`, and it vanishes nowhere.
  have : SecondCountableTopology (N i) := TopologicalSpace.Subtype.secondCountableTopology _
  have h0 := (toEquivariantL2_mem_cuspidalSubspace_iff haar hχ).1 hmem i
  rw [Subgroup.constantTerm_eq_self fun n hn x ↦ by rw [map_mul, hi n hn, one_mul]] at h0
  obtain ⟨g, hg⟩ := h0.exists
  simpa using congrArg norm hg

end EquivariantL2

end TauCeti
