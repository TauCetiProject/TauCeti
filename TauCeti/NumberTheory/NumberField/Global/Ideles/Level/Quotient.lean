/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.HyperplaneLog
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalPowers
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Units.Log.FiniteIndex

/-!
# The arithmetic quotients of `GL₁` and their connected components

Let `K` be a number field and `U` an open subgroup of the everywhere-integral finite ideles
`Ô_Kˣ`. Write `K_∞ U` for the group of ideles whose finite component lies in `U`, whose component
at every real place is `1` and whose component at every complex place has absolute value `1`
(`TauCeti.AdelicExamples.GL1.levelSubgroup`), and `A_∞⁰ ≅ ℝ_{>0}` for the positive real numbers
embedded diagonally at the infinite places (`TauCeti.GlobalNumberFields.positiveRealIdele`). The
arithmetic quotient of `GL₁` at level `U` is

`X_U = Kˣ \ 𝕀_K / K_∞ U A_∞⁰`

(`TauCeti.AdelicExamples.GL1.NormalizedLevelQuotient`). This file proves that every connected
component of `X_U` is a compact torus of dimension `r₁ + r₂ - 1 = NumberField.Units.rank K`.

The proof identifies the identity component with a torus through the archimedean logarithm
`ℓ : 𝕀_K → W` to the sum-zero hyperplane `W ⊆ ℝ^{InfinitePlace K}`
(`TauCeti.GlobalNumberFields.ideleHyperplaneLog`) and its continuous section
(`TauCeti.GlobalNumberFields.ideleHyperplaneExp`).

* `K_∞ U A_∞⁰` consists of the ideles `z` with `ℓ(z) = 0`, finite component in `U` and positive
  components at the real places. So the ideles with finite component in `U` and positive real
  components, an open set, map into the image of the section: the image of `W` in `X_U` is an open
  connected subgroup, hence the identity component.
* A vector `y ∈ W` maps to the identity of `X_U` exactly when it is the logarithm of a totally
  positive unit at level `U`: the map `W → X_U` has kernel the logarithmic lattice `Λ_U` of
  `Γ_U⁺ = Kˣ₊ ∩ U`, a full lattice because `Γ_U⁺` has finite index in the units.
* `X_U` is Hausdorff, because `K_∞ U` is compact and the idele norm splits off `A_∞⁰`. So the
  continuous injection of the compact torus `W / Λ_U` into `X_U` is a homeomorphism onto the
  identity component, and the other components are its translates.

For a finite set `Q` of finite places and natural numbers `p` and `n` with `p ^ n ≠ 0` (in [CG],
`p` is prime, `n ≥ 1` and `N(v) ≡ 1 mod p ^ n` for `v ∈ Q`; these are not needed here), the level
of Calegari–Geraghty is `U_Q = K_∞ ∏_v U_{Q,v}` (`TauCeti.AdelicExamples.GL1.levelQ`), where
`∏_v U_{Q,v}` is the group of everywhere-integral finite ideles which are `p ^ n`-th powers at the
places of `Q` (`TauCeti.AdelicExamples.GL1.finiteLevelQ`). Its quotient is `X_Q`
(`TauCeti.AdelicExamples.GL1.XQ`).

## Main declarations

* `TauCeti.AdelicExamples.GL1.levelSubgroup`, `TauCeti.AdelicExamples.GL1.NormalizedLevelQuotient`:
  the level `K_∞ U` and the quotient `X_U`.
* `TauCeti.AdelicExamples.GL1.isCompact_levelSubgroup`: `K_∞ U` is compact.
* `TauCeti.AdelicExamples.GL1.mem_levelSubgroup_sup_range_positiveRealIdele_iff`: the description of
  `K_∞ U A_∞⁰` above.
* `TauCeti.AdelicExamples.GL1.t2Space_normalizedLevelQuotient`: `X_U` is Hausdorff.
* `TauCeti.AdelicExamples.GL1.NormalizedLevelQuotient.identityComponentHomeomorph`: the identity
  component of `X_U` is homeomorphic to `W / Λ_U`, with values
  `NormalizedLevelQuotient.coe_identityComponentHomeomorph_mk` and
  `NormalizedLevelQuotient.identityComponentHomeomorph_symm_mk`.
* `TauCeti.AdelicExamples.GL1.NormalizedLevelQuotient.mk_mem_connectedComponent_one_iff`: the
  classes in the identity component of `X_U` are those of the ideles with, up to `Kˣ`, finite
  component in `U` and positive components at the real places.
* `TauCeti.AdelicExamples.GL1.NormalizedLevelQuotient.nonempty_connectedComponent_homeomorph`:
  every connected component of `X_U` is homeomorphic to `(ℝ / ℤ) ^ (r₁ + r₂ - 1)`.
* `TauCeti.AdelicExamples.GL1.nonempty_connectedComponent_homeomorph`: the same for `X_Q`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), pp. 297–433; arXiv:1207.4224v2, §8.2, pp. 78–79.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace Module TauCeti.GlobalNumberFields
open scoped NNReal Pointwise

namespace TauCeti.AdelicExamples.GL1

variable (K : Type*) [Field K] [NumberField K]

/-- **The level `K_∞ U`** defined by a subgroup `U` of the finite ideles: the ideles whose finite
component lies in `U`, whose component at every real place is `1` and whose component at every
complex place has absolute value `1`. -/
def levelSubgroup (U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ) : Subgroup (IdeleGroup (𝓞 K) K) where
  carrier := {x | IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ U ∧ ∀ w : InfinitePlace K,
    ‖(w.ideleInfiniteCoord x : w.Completion)‖ = 1 ∧ (w.IsReal → w.ideleInfiniteCoord x = 1)}
  mul_mem' {x y} hx hy := ⟨by rw [map_mul]; exact mul_mem hx.1 hy.1, fun w ↦
    ⟨by rw [map_mul, Units.val_mul, norm_mul, (hx.2 w).1, (hy.2 w).1, one_mul],
      fun hw ↦ by rw [map_mul, (hx.2 w).2 hw, (hy.2 w).2 hw, one_mul]⟩⟩
  one_mem' := ⟨by rw [map_one]; exact one_mem U, fun w ↦ ⟨by simp, fun _ ↦ map_one _⟩⟩
  inv_mem' {x} hx := ⟨by rw [map_inv]; exact inv_mem hx.1, fun w ↦
    ⟨by rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, (hx.2 w).1, inv_one],
      fun hw ↦ by rw [map_inv, (hx.2 w).2 hw, inv_one]⟩⟩

variable {K} {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}

/-- Membership in the level `K_∞ U`. -/
@[simp]
theorem mem_levelSubgroup {x : IdeleGroup (𝓞 K) K} :
    x ∈ levelSubgroup K U ↔ IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ U ∧ ∀ w : InfinitePlace K,
      ‖(w.ideleInfiniteCoord x : w.Completion)‖ = 1 ∧ (w.IsReal → w.ideleInfiniteCoord x = 1) :=
  Iff.rfl

/-- The level `K_∞ U` is monotone in `U`. -/
@[gcongr]
theorem levelSubgroup_mono {U' : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ} (h : U' ≤ U) :
    levelSubgroup K U' ≤ levelSubgroup K U :=
  fun _ hx ↦ ⟨h hx.1, hx.2⟩

/-- The level `K_∞ U` of a closed subgroup `U` is closed. -/
theorem isClosed_levelSubgroup (hU : IsClosed (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    IsClosed (levelSubgroup K U : Set (IdeleGroup (𝓞 K) K)) := by
  have hset : (levelSubgroup K U : Set (IdeleGroup (𝓞 K) K)) =
      IdeleGroup.toFiniteIdele (𝓞 K) K ⁻¹' U ∩ ⋂ w : InfinitePlace K,
        ({x | ‖(w.ideleInfiniteCoord x : w.Completion)‖ = 1} ∩
          {x | w.IsReal → w.ideleInfiniteCoord x = 1}) := by
    ext x
    simp only [SetLike.mem_coe, mem_levelSubgroup, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, Set.mem_ofPred_eq]
  have hcoord (w : InfinitePlace K) :
      Continuous fun x : IdeleGroup (𝓞 K) K ↦ w.ideleInfiniteCoord x :=
    continuous_ideleInfiniteCoord w
  rw [hset]
  refine (hU.preimage (IdeleGroup.continuous_toFiniteIdele _ _)).inter
    (isClosed_iInter fun w ↦ (isClosed_eq ?_ continuous_const).inter ?_)
  · exact continuous_norm.comp (Units.continuous_val.comp (hcoord w))
  · by_cases hw : w.IsReal
    · simpa only [hw, true_imp_iff] using isClosed_eq (hcoord w) continuous_const
    · simp only [hw, false_imp_iff, Set.ofPred_true, isClosed_univ]

/-- An element of the level `K_∞ U` has everywhere-integral finite and infinite adele components
when `U` consists of everywhere-integral finite ideles. -/
private theorem val_mem_of_mem_levelSubgroup (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K)
    {x : IdeleGroup (𝓞 K) K} (hx : x ∈ levelSubgroup K U) :
    (x : AdeleRing (𝓞 K) K) ∈ (Set.univ.pi fun w : InfinitePlace K ↦
      Metric.closedBall (0 : w.Completion) 1 : Set (InfiniteAdeleRing K)) ×ˢ
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) := by
  refine ⟨fun w _ ↦ ?_, FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, ← coe_ideleInfiniteCoord, (hx.2 w).1]
  · have h := (FiniteAdeleRing.mem_integralUnits_iff_forall_mem_adicCompletionIntegers.mp
      (hUint hx.1) v).1
    rwa [IdeleGroup.coe_toFiniteIdele] at h

/-- **The level `K_∞ U` is compact** for a closed subgroup `U` of the everywhere-integral finite
ideles. -/
theorem isCompact_levelSubgroup (hU : IsClosed (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    IsCompact (levelSubgroup K U : Set (IdeleGroup (𝓞 K) K)) := by
  -- An idele with both itself and its inverse in a compact set of adeles ranges in a compact set.
  have hC := (TauCeti.isCompact_univ_pi_closedBall K 1).prod
    (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 K) (K := K))
  refine IsCompact.of_isClosed_subset (Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hC.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hC)))
    (isClosed_levelSubgroup hU) fun x hx ↦ ⟨?_, ?_⟩
  · exact val_mem_of_mem_levelSubgroup hUint hx
  · exact val_mem_of_mem_levelSubgroup hUint (inv_mem hx)

/-- The ideles of the level `K_∞ U` have idele norm `1` when `U` consists of everywhere-integral
finite ideles. -/
theorem ideleNorm_eq_one_of_mem_levelSubgroup (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K)
    {x : IdeleGroup (𝓞 K) K} (hx : x ∈ levelSubgroup K U) : ideleNorm x = 1 := by
  refine Units.ext (NNReal.coe_injective ?_)
  rw [← mixedEmbedding_norm_eq_ideleNorm (hUint hx.1), InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
    InfiniteAdeleRing.mixedEmbedding_norm_ringEquiv_mixedSpace, InfiniteAdeleRing.norm_def,
    Units.val_one, NNReal.coe_one]
  exact Finset.prod_eq_one fun w _ ↦ by rw [← coe_ideleInfiniteCoord, (hx.2 w).1, one_pow]

/-- The archimedean logarithm vanishes on the level `K_∞ U`. -/
theorem ideleHyperplaneLog_eq_zero_of_mem_levelSubgroup {x : IdeleGroup (𝓞 K) K}
    (hx : x ∈ levelSubgroup K U) :
    ideleHyperplaneLog (Additive.ofMul x) = 0 :=
  (ideleHyperplaneLog_eq_zero_iff x).mpr ⟨1, fun w ↦ (hx.2 w).1⟩

/-- **The ideles of `K_∞ U A_∞⁰`.** An idele lies in the group generated by the level `K_∞ U` and
the positive real ideles exactly when its archimedean logarithm vanishes, its finite component lies
in `U` and its components at the real places are positive. -/
theorem mem_levelSubgroup_sup_range_positiveRealIdele_iff {z : IdeleGroup (𝓞 K) K} :
    z ∈ levelSubgroup K U ⊔ (positiveRealIdele K).range ↔
      ideleHyperplaneLog (Additive.ofMul z) = 0 ∧ IdeleGroup.toFiniteIdele (𝓞 K) K z ∈ U ∧
        ∀ (w : InfinitePlace K) (hw : w.IsReal),
          0 < Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord z) := by
  constructor
  · rintro hz
    obtain ⟨l, hl, a, ⟨t, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hz
    refine ⟨?_, ?_, fun w hw ↦ ?_⟩
    · rw [ofMul_mul, map_add, ideleHyperplaneLog_eq_zero_of_mem_levelSubgroup hl,
        ideleHyperplaneLog_positiveRealIdele, add_zero]
    · rw [map_mul, toFiniteIdele_positiveRealIdele, mul_one]
      exact hl.1
    · rw [map_mul, (hl.2 w).2 hw, one_mul, coe_ideleInfiniteCoord, coe_positiveRealIdele_fst,
        Completion.extensionEmbeddingOfIsReal_ofReal, NNReal.coe_pos]
      exact pos_iff_ne_zero.mpr t.ne_zero
  · rintro ⟨hz, hzf, hpos⟩
    obtain ⟨c, hc⟩ := (ideleHyperplaneLog_eq_zero_iff z).mp hz
    obtain ⟨w₁⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have hc0 : 0 < c := hc w₁ ▸ norm_pos_iff.mpr (w₁.ideleInfiniteCoord z).ne_zero
    set t : ℝ≥0ˣ := Units.mk0 ⟨c, hc0.le⟩ fun h ↦ hc0.ne' (congrArg NNReal.toReal h)
    have ht (w : InfinitePlace K) :
        (w.ideleInfiniteCoord (positiveRealIdele K t) : w.Completion) = Completion.ofReal w c := by
      rw [coe_ideleInfiniteCoord, coe_positiveRealIdele_fst]
      -- The underlying real number of `t` is `c` by the definition of `t`.
      rfl
    refine Subgroup.mem_sup.mpr ⟨z * (positiveRealIdele K t)⁻¹, ⟨?_, fun w ↦ ⟨?_, fun hw ↦ ?_⟩⟩,
      positiveRealIdele K t, ⟨t, rfl⟩, inv_mul_cancel_right _ _⟩
    · rw [map_mul, map_inv, toFiniteIdele_positiveRealIdele, inv_one, mul_one]
      exact hzf
    · rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, ht,
        Completion.norm_ofReal, hc w, abs_of_pos hc0, mul_inv_cancel₀ hc0.ne']
    · -- At a real place the component of `z` is the positive real number of absolute value `c`.
      have hzw : (w.ideleInfiniteCoord z : w.Completion) = Completion.ofReal w c := by
        rw [← hc w, ← Completion.abs_extensionEmbeddingOfIsReal hw, abs_of_pos (hpos w hw),
          Completion.ofReal_extensionEmbeddingOfIsReal]
      refine Units.ext ?_
      rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, hzw, ht,
        mul_inv_cancel₀ ((Completion.ofReal w).injective.ne_iff' (map_zero _) |>.mpr hc0.ne'),
        Units.val_one]

variable (K) in
/-- **The arithmetic quotient `X_U = Kˣ \ 𝕀_K / K_∞ U A_∞⁰` of `GL₁`** at level `U`, the quotient of
the idele group by the principal ideles, the level `K_∞ U` and the positive real ideles, with the
quotient topology. Unlike `TauCeti.AdelicPoints.LevelQuotient`, it also divides by `A_∞⁰`. -/
abbrev NormalizedLevelQuotient (U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ) : Type _ :=
  IdeleGroup (𝓞 K) K ⧸
    (IdeleGroup.principalSubgroup (𝓞 K) K ⊔ levelSubgroup K U ⊔ (positiveRealIdele K).range)

/-- `K_∞ U A_∞⁰` lies in the subgroup defining `X_U`. -/
private theorem levelSubgroup_sup_range_le :
    levelSubgroup K U ⊔ (positiveRealIdele K).range ≤
      IdeleGroup.principalSubgroup (𝓞 K) K ⊔ levelSubgroup K U ⊔ (positiveRealIdele K).range :=
  sup_le (le_sup_right.trans le_sup_left) le_sup_right

/-- **The ideles of `Kˣ K_∞ U A_∞⁰`.** An idele lies in the subgroup defining `X_U` exactly when,
after multiplication by a principal idele, it lies in `K_∞ U A_∞⁰`. -/
theorem mem_principalSubgroup_sup_levelSubgroup_sup_range_positiveRealIdele_iff
    {z : IdeleGroup (𝓞 K) K} :
    z ∈ IdeleGroup.principalSubgroup (𝓞 K) K ⊔ levelSubgroup K U ⊔ (positiveRealIdele K).range ↔
      ∃ γ : Kˣ, IdeleGroup.unitEmbedding (𝓞 K) K γ * z ∈
        levelSubgroup K U ⊔ (positiveRealIdele K).range := by
  refine ⟨fun h ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
  · obtain ⟨pl, hpl, a, ha, rfl⟩ := Subgroup.mem_sup.mp h
    obtain ⟨p, ⟨γ, rfl⟩, l, hl, rfl⟩ := Subgroup.mem_sup.mp hpl
    refine ⟨γ⁻¹, ?_⟩
    rw [map_inv, mul_assoc, inv_mul_cancel_left]
    exact mul_mem (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right ha)
  · rw [← inv_mul_cancel_left (IdeleGroup.unitEmbedding (𝓞 K) K γ) z]
    exact mul_mem (inv_mem (Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨γ, rfl⟩)))
      (levelSubgroup_sup_range_le hγ)

/-! ### `X_U` is Hausdorff -/

/-- The retraction `x ↦ x · positiveRealIdeleNormSection ‖x‖⁻¹` onto the ideles of norm one, a
homomorphism that is trivial on the positive real ideles. -/
private def normOneRetraction : IdeleGroup (𝓞 K) K →* IdeleGroup (𝓞 K) K :=
  MonoidHom.id _ / ((positiveRealIdeleNormSection K).comp ideleNorm)

private theorem normOneRetraction_apply (x : IdeleGroup (𝓞 K) K) :
    normOneRetraction x = x / positiveRealIdeleNormSection K (ideleNorm x) :=
  (rfl)

/-- The subgroup defining `X_U` is the preimage of `Kˣ K_∞ U` under the retraction onto the ideles
of norm one. -/
private theorem principalSubgroup_sup_levelSubgroup_sup_range_positiveRealIdele_eq_comap
    (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    IdeleGroup.principalSubgroup (𝓞 K) K ⊔ levelSubgroup K U ⊔ (positiveRealIdele K).range =
      (IdeleGroup.principalSubgroup (𝓞 K) K ⊔ levelSubgroup K U).comap normOneRetraction := by
  have hρ {x : IdeleGroup (𝓞 K) K} (hx : ideleNorm x = 1) : normOneRetraction x = x := by
    rw [normOneRetraction_apply, hx, map_one, div_one]
  refine le_antisymm (sup_le (sup_le (fun p hp ↦ ?_) fun l hl ↦ ?_) ?_) fun x hx ↦ ?_
  · obtain ⟨γ, rfl⟩ := hp
    rw [Subgroup.mem_comap, hρ (ideleNorm_unitEmbedding γ)]
    exact Subgroup.mem_sup_left ⟨γ, rfl⟩
  · rw [Subgroup.mem_comap, hρ (ideleNorm_eq_one_of_mem_levelSubgroup hUint hl)]
    exact Subgroup.mem_sup_right hl
  · rintro _ ⟨s, rfl⟩
    rw [Subgroup.mem_comap, normOneRetraction_apply,
      positiveRealIdeleNormSection_ideleNorm_positiveRealIdele, div_self']
    exact one_mem _
  · rw [← div_mul_cancel x (positiveRealIdeleNormSection K (ideleNorm x))]
    exact mul_mem (Subgroup.mem_sup_left hx)
      (Subgroup.mem_sup_right ⟨_, (positiveRealIdeleNormSection_apply K (ideleNorm x)).symm⟩)

/-- **The subgroup `Kˣ K_∞ U A_∞⁰` is closed** for a closed subgroup `U` of the everywhere-integral
finite ideles. -/
theorem isClosed_principalSubgroup_sup_levelSubgroup_sup_range_positiveRealIdele
    (hU : IsClosed (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    IsClosed ((IdeleGroup.principalSubgroup (𝓞 K) K ⊔ levelSubgroup K U ⊔
      (positiveRealIdele K).range : Subgroup (IdeleGroup (𝓞 K) K)) : Set (IdeleGroup (𝓞 K) K)) := by
  have hρ : Continuous (normOneRetraction (K := K)) :=
    (continuous_id.div'
      ((continuous_positiveRealIdeleNormSection K).comp continuous_ideleNorm)).congr
        fun x ↦ (normOneRetraction_apply x).symm
  rw [principalSubgroup_sup_levelSubgroup_sup_range_positiveRealIdele_eq_comap hUint,
    Subgroup.coe_comap, sup_comm, Subgroup.normal_mul]
  exact (IdeleGroup.isClosed_principalSubgroup (K := K)).mul_left_of_isCompact
    (isCompact_levelSubgroup hU hUint) |>.preimage hρ

/-- **`X_U` is Hausdorff** for a closed subgroup `U` of the everywhere-integral finite ideles. -/
theorem t2Space_normalizedLevelQuotient (hU : IsClosed (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K) : T2Space (NormalizedLevelQuotient K U) :=
  have := isClosed_principalSubgroup_sup_levelSubgroup_sup_range_positiveRealIdele hU hUint
  inferInstance

/-! ### The identity component -/

/-- The map from the sum-zero hyperplane to `X_U` through the section of the archimedean
logarithm. -/
private def torusMap (U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ) :
    Multiplicative (singleParityCheckCode ℝ (InfinitePlace K)) →* NormalizedLevelQuotient K U :=
  (QuotientGroup.mk' _).comp ideleHyperplaneExp.toMonoidHom

private theorem torusMap_apply (y : Multiplicative (singleParityCheckCode ℝ (InfinitePlace K))) :
    torusMap U y = (ideleHyperplaneExp y : NormalizedLevelQuotient K U) :=
  (rfl)

private theorem continuous_torusMap : Continuous (torusMap (K := K) U) :=
  QuotientGroup.continuous_mk.comp ideleHyperplaneExp.continuous

/-- An idele with finite component in `U` and positive components at the real places has the same
class in `X_U` as the section `ideleHyperplaneExp` of its archimedean logarithm. -/
theorem NormalizedLevelQuotient.mk_eq_mk_ideleHyperplaneExp {x : IdeleGroup (𝓞 K) K}
    (hxf : IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ U)
    (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      0 < Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord x)) :
    (x : NormalizedLevelQuotient K U) =
      (ideleHyperplaneExp (.ofAdd (ideleHyperplaneLog (Additive.ofMul x))) :
        NormalizedLevelQuotient K U) := by
  rw [eq_comm, QuotientGroup.eq]
  refine levelSubgroup_sup_range_le
    (mem_levelSubgroup_sup_range_positiveRealIdele_iff.mpr ⟨?_, ?_, fun w hw ↦ ?_⟩)
  · rw [ofMul_mul, map_add, ofMul_inv, map_neg, ideleHyperplaneLog_ideleHyperplaneExp, toAdd_ofAdd,
      neg_add_cancel]
  · rw [map_mul, map_inv, toFiniteIdele_ideleHyperplaneExp, inv_one, one_mul]
    exact hxf
  · rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    exact mul_pos (inv_pos.mpr
      (extensionEmbeddingOfIsReal_ideleInfiniteCoord_ideleHyperplaneExp_pos _ hw)) (hpos w hw)

/-- The image of the connected sum-zero hyperplane lies in the identity component of `X_U`. -/
private theorem torusMap_mem_connectedComponent_one
    (y : Multiplicative (singleParityCheckCode ℝ (InfinitePlace K))) :
    torusMap U y ∈ connectedComponent 1 := by
  have hc : Continuous fun v : singleParityCheckCode ℝ (InfinitePlace K) ↦
      torusMap U (.ofAdd v) := continuous_torusMap.comp continuous_ofAdd
  exact (isPreconnected_range hc).subset_connectedComponent ⟨0, map_one _⟩ ⟨y.toAdd, rfl⟩

/-- **The identity component of `X_U` is the image of the sum-zero hyperplane.** -/
private theorem range_torusMap (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    (torusMap (K := K) U).range =
      Subgroup.connectedComponentOfOne (NormalizedLevelQuotient K U) := by
  refine le_antisymm ?_ (Subgroup.connectedComponentOfOne_le_of_isOpen
    (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_))
  · rintro _ ⟨y, rfl⟩
    exact torusMap_mem_connectedComponent_one y
  · -- The image contains the image of an open neighbourhood of `1` in the ideles.
    have hO : IsOpen (IdeleGroup.toFiniteIdele (𝓞 K) K ⁻¹' U ∩
        ideleCongruenceSubgroup (narrowModulus K)) :=
      (hU.preimage (IdeleGroup.continuous_toFiniteIdele _ _)).inter
        (isOpen_ideleCongruenceSubgroup _)
    refine Filter.mem_of_superset ((QuotientGroup.isOpenMap_coe _ hO).mem_nhds
      ⟨1, ⟨by rw [Set.mem_preimage, map_one]; exact one_mem U, one_mem _⟩, rfl⟩) ?_
    rintro _ ⟨x, ⟨hxf, hx⟩, rfl⟩
    exact ⟨_, (torusMap_apply _).trans
      (NormalizedLevelQuotient.mk_eq_mk_ideleHyperplaneExp hxf fun w hw ↦
        ideleCongruenceSubgroup.extensionEmbeddingOfIsReal_pos hx (w := ⟨w, hw⟩)
          (mem_narrowModulus_infinitePart _)).symm⟩

/-- A totally positive unit at level `U` has logarithm in the kernel of the map from the hyperplane
to `X_U`. -/
private theorem torusMap_unitLogEmbedding {ε : (𝓞 K)ˣ}
    (hε : ε ∈ U.levelUnits ⊓ totallyPositiveIntegerUnits) :
    torusMap U (.ofAdd (unitLogEmbedding K (Additive.ofMul ε))) = 1 := by
  set g := IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) ε)
  have hg : (g : NormalizedLevelQuotient K U) = 1 :=
    (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨_, rfl⟩))
  have hgf : IdeleGroup.toFiniteIdele (𝓞 K) K g ∈ U := by
    rw [IdeleGroup.toFiniteIdele_unitEmbedding]
    exact U.mem_levelUnits.mp hε.1
  have hgpos (w : InfinitePlace K) (hw : w.IsReal) :
      0 < Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord g) := by
    simp only [g, ideleInfiniteCoord_unitEmbedding, Units.coe_map, MonoidHom.coe_ofClass,
      RingHom.toMonoidHom_eq_coe, Completion.extensionEmbeddingOfIsReal_algebraMap]
    exact isTotallyPositive_iff.mp (mem_totallyPositiveIntegerUnits.mp hε.2) w hw
  rw [← ideleHyperplaneLog_unitEmbedding, torusMap_apply,
    ← NormalizedLevelQuotient.mk_eq_mk_ideleHyperplaneExp hgf hgpos, hg]

/-- **The kernel of the map from the hyperplane to `X_U`** is the logarithmic lattice of the totally
positive units at level `U`. -/
private theorem torusMap_eq_one_iff (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K)
    (y : singleParityCheckCode ℝ (InfinitePlace K)) :
    torusMap U (.ofAdd y) = 1 ↔
      y ∈ (U.levelUnits ⊓ totallyPositiveIntegerUnits).unitLogLattice := by
  rw [Subgroup.mem_unitLogLattice]
  refine ⟨fun h ↦ ?_, fun ⟨ε, hε, hy⟩ ↦ hy ▸ torusMap_unitLogEmbedding hε⟩
  rw [torusMap_apply, QuotientGroup.eq_one_iff,
    mem_principalSubgroup_sup_levelSubgroup_sup_range_positiveRealIdele_iff] at h
  obtain ⟨γ, hz⟩ := h
  have hγ : IdeleGroup.unitEmbedding (𝓞 K) K γ⁻¹ = ideleHyperplaneExp (.ofAdd y) *
      (IdeleGroup.unitEmbedding (𝓞 K) K γ * ideleHyperplaneExp (.ofAdd y))⁻¹ := by
    rw [mul_inv_rev, mul_inv_cancel_left, map_inv]
  generalize IdeleGroup.unitEmbedding (𝓞 K) K γ * ideleHyperplaneExp (.ofAdd y) = z at hz hγ
  obtain ⟨hz0, hzf, hzpos⟩ := mem_levelSubgroup_sup_range_positiveRealIdele_iff.mp hz
  -- The finite component: `γ⁻¹` is a unit at level `U`.
  have hγU : γ⁻¹ ∈ U.comap (FiniteAdeleRing.unitEmbedding (𝓞 K) K) := by
    rw [Subgroup.mem_comap, ← IdeleGroup.toFiniteIdele_unitEmbedding, hγ, map_mul, map_inv,
      toFiniteIdele_ideleHyperplaneExp, one_mul]
    exact inv_mem hzf
  rw [← U.map_levelUnits_eq_comap_unitEmbedding hUint] at hγU
  obtain ⟨ε, hε, hεγ⟩ := hγU
  rw [← hεγ] at hγ
  refine ⟨ε, ⟨hε, mem_totallyPositiveIntegerUnits.mpr (isTotallyPositive_iff.mpr fun w hw ↦ ?_)⟩,
    ?_⟩
  · -- The real components: `γ⁻¹` is totally positive.
    have h := congrArg (fun x ↦ Completion.extensionEmbeddingOfIsReal hw
      (w.ideleInfiniteCoord x : w.Completion)) hγ
    simp only [ideleInfiniteCoord_unitEmbedding, Units.coe_map, MonoidHom.coe_ofClass,
      RingHom.toMonoidHom_eq_coe, Completion.extensionEmbeddingOfIsReal_algebraMap, map_mul,
      map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_inv₀] at h
    rw [h]
    exact mul_pos (extensionEmbeddingOfIsReal_ideleInfiniteCoord_ideleHyperplaneExp_pos _ hw)
      (inv_pos.mpr (by simpa only [map_mul, Units.val_mul] using hzpos w hw))
  · -- The logarithm.
    have h := congrArg (fun x ↦ ideleHyperplaneLog (Additive.ofMul x)) hγ
    simp only [ideleHyperplaneLog_unitEmbedding, ofMul_mul, ofMul_inv, map_add, map_neg,
      ideleHyperplaneLog_ideleHyperplaneExp, hz0, neg_zero, add_zero, toAdd_ofAdd] at h
    exact h

/-- **Ideles with finite component in `U` and positive real components lie in the identity
component of `X_U`.** In particular so does every idele of `(K ⊗ ℝ)^{×,0}`. -/
theorem NormalizedLevelQuotient.mk_mem_connectedComponent_one {x : IdeleGroup (𝓞 K) K}
    (hxf : IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ U)
    (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      0 < Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord x)) :
    (x : NormalizedLevelQuotient K U) ∈ connectedComponent 1 := by
  rw [mk_eq_mk_ideleHyperplaneExp hxf hpos, ← torusMap_apply]
  exact torusMap_mem_connectedComponent_one _

/-- **The identity component of `X_U`.** For an open subgroup `U`, the class of an idele `x` lies
in the identity component of `X_U` exactly when `x` has, up to a principal idele, finite component
in `U` and positive components at the real places. -/
theorem NormalizedLevelQuotient.mk_mem_connectedComponent_one_iff
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) {x : IdeleGroup (𝓞 K) K} :
    (x : NormalizedLevelQuotient K U) ∈ connectedComponent 1 ↔
      ∃ γ : Kˣ, IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.unitEmbedding (𝓞 K) K γ * x) ∈ U ∧
        ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < Completion.extensionEmbeddingOfIsReal hw
          (w.ideleInfiniteCoord (IdeleGroup.unitEmbedding (𝓞 K) K γ * x)) := by
  refine ⟨fun h ↦ ?_, fun ⟨γ, hγf, hγpos⟩ ↦ ?_⟩
  · rw [← Subgroup.coe_connectedComponentOfOne, SetLike.mem_coe, ← range_torusMap hU] at h
    obtain ⟨y, hy⟩ := h
    rw [torusMap_apply, QuotientGroup.eq,
      mem_principalSubgroup_sup_levelSubgroup_sup_range_positiveRealIdele_iff] at hy
    obtain ⟨γ, hz⟩ := hy
    obtain ⟨-, hzf, hzpos⟩ := mem_levelSubgroup_sup_range_positiveRealIdele_iff.mp hz
    -- Up to the principal idele `γ`, `x` is the section of `y` times an element of `K_∞ U A_∞⁰`.
    have hx : IdeleGroup.unitEmbedding (𝓞 K) K γ * x = ideleHyperplaneExp y *
        (IdeleGroup.unitEmbedding (𝓞 K) K γ * ((ideleHyperplaneExp y)⁻¹ * x)) := by
      rw [mul_left_comm, mul_inv_cancel_left]
    refine ⟨γ, ?_, fun w hw ↦ ?_⟩
    · rw [hx, map_mul, toFiniteIdele_ideleHyperplaneExp, one_mul]
      exact hzf
    · rw [hx, map_mul, Units.val_mul, map_mul]
      exact mul_pos (extensionEmbeddingOfIsReal_ideleInfiniteCoord_ideleHyperplaneExp_pos _ hw)
        (hzpos w hw)
  · have hγ : ((IdeleGroup.unitEmbedding (𝓞 K) K γ * x : IdeleGroup (𝓞 K) K) :
        NormalizedLevelQuotient K U) = x := by
      rw [QuotientGroup.eq, mul_inv_rev, mul_comm x⁻¹, inv_mul_cancel_right]
      exact inv_mem (Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨γ, rfl⟩))
    exact hγ ▸ mk_mem_connectedComponent_one hγf hγpos

/-! ### The connected components are tori -/

/-- The map `W / Λ_U → X_U` induced by the section of the archimedean logarithm. -/
private def torusQuotientMap (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    singleParityCheckCode ℝ (InfinitePlace K) ⧸
        (U.levelUnits ⊓ totallyPositiveIntegerUnits).unitLogLattice.toAddSubgroup →+
      Additive (NormalizedLevelQuotient K U) :=
  QuotientAddGroup.lift (M := Additive (NormalizedLevelQuotient K U))
    (U.levelUnits ⊓ totallyPositiveIntegerUnits).unitLogLattice.toAddSubgroup
    (MonoidHom.toAdditiveRight (torusMap U)) fun y hy ↦ by
    rw [AddMonoidHom.mem_ker, MonoidHom.coe_toAdditiveRight, Function.comp_apply,
      Function.comp_apply, ofMul_eq_zero, torusMap_eq_one_iff hUint]
    exact hy

private theorem toMul_torusQuotientMap_mk (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K)
    (y : singleParityCheckCode ℝ (InfinitePlace K)) :
    (torusQuotientMap hUint (y : _ ⧸ _)).toMul = torusMap U (.ofAdd y) :=
  (rfl)

private theorem injective_torusQuotientMap (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    Function.Injective (torusQuotientMap hUint) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
  induction q using QuotientAddGroup.induction_on with | H y => ?_
  rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, ← torusMap_eq_one_iff hUint,
    ← toMul_torusQuotientMap_mk hUint, hq, toMul_zero]

private theorem continuous_torusQuotientMap (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    Continuous (torusQuotientMap hUint) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <|
    continuous_ofMul.comp (continuous_torusMap.comp continuous_ofAdd)

private theorem range_torusQuotientMap (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K)
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    Set.range (fun q ↦ (torusQuotientMap hUint q).toMul) =
      connectedComponent (1 : NormalizedLevelQuotient K U) := by
  rw [← QuotientAddGroup.mk_surjective.range_comp, ← Subgroup.coe_connectedComponentOfOne,
    ← range_torusMap hU, MonoidHom.coe_range, ← Multiplicative.ofAdd.surjective.range_comp]
  simp only [Function.comp_def, toMul_torusQuotientMap_mk]

/-- **The identity component of `X_U` is a compact torus.** For an open subgroup `U` of the
everywhere-integral finite ideles, the section of the archimedean logarithm induces a homeomorphism
from `W / Λ_U` onto the connected component of `1` in `X_U`, where `W` is the sum-zero hyperplane
and `Λ_U` is the logarithmic lattice of the totally positive units at level `U`. -/
def NormalizedLevelQuotient.identityComponentHomeomorph
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    singleParityCheckCode ℝ (InfinitePlace K) ⧸
        (U.levelUnits ⊓ totallyPositiveIntegerUnits).unitLogLattice.toAddSubgroup ≃ₜ
      connectedComponent (1 : NormalizedLevelQuotient K U) :=
  have := U.finiteIndex_levelUnits hU
  have := t2Space_normalizedLevelQuotient (U.isClosed_of_isOpen hU) hUint
  have hemb : Topology.IsEmbedding fun q ↦ (torusQuotientMap hUint q).toMul :=
    (continuous_toMul.comp (continuous_torusQuotientMap hUint)).isClosedEmbedding
      (Additive.toMul.injective.comp (injective_torusQuotientMap hUint)) |>.isEmbedding
  hemb.toHomeomorph.trans (Homeomorph.setCongr (range_torusQuotientMap hUint hU))

/-- The homeomorphism `W / Λ_U ≃ₜ X_U⁰` sends the class of `y` to the class of the section
`ideleHyperplaneExp y`. -/
@[simp]
theorem NormalizedLevelQuotient.coe_identityComponentHomeomorph_mk
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K)
    (y : singleParityCheckCode ℝ (InfinitePlace K)) :
    (identityComponentHomeomorph hU hUint (y : _ ⧸ _) : NormalizedLevelQuotient K U) =
      (ideleHyperplaneExp (.ofAdd y) : NormalizedLevelQuotient K U) :=
  (rfl)

/-- The inverse of the homeomorphism `W / Λ_U ≃ₜ X_U⁰` sends the class of an idele `x` with finite
component in `U` and positive components at the real places to the class of its archimedean
logarithm. -/
theorem NormalizedLevelQuotient.identityComponentHomeomorph_symm_mk
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K) {x : IdeleGroup (𝓞 K) K}
    (hxf : IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ U)
    (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      0 < Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord x)) :
    (identityComponentHomeomorph hU hUint).symm
        ⟨(x : NormalizedLevelQuotient K U), mk_mem_connectedComponent_one hxf hpos⟩ =
      (ideleHyperplaneLog (Additive.ofMul x) : _ ⧸ _) := by
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext ((mk_eq_mk_ideleHyperplaneExp hxf hpos).trans
    (coe_identityComponentHomeomorph_mk hU hUint _).symm)

/-- **Every connected component of `X_U` is a compact torus of dimension `r₁ + r₂ - 1`**, for an
open subgroup `U` of the everywhere-integral finite ideles. -/
theorem NormalizedLevelQuotient.nonempty_connectedComponent_homeomorph
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hUint : U ≤ FiniteAdeleRing.integralUnits (𝓞 K) K) (x : NormalizedLevelQuotient K U) :
    Nonempty (connectedComponent x ≃ₜ UnitAddTorus (Fin (NumberField.Units.rank K))) := by
  have := U.finiteIndex_levelUnits hU
  -- `toIntSubmodule` of `toAddSubgroup` is definitionally the lattice itself.
  have : IsZLattice ℝ
      (U.levelUnits ⊓ totallyPositiveIntegerUnits).unitLogLattice.toAddSubgroup.toIntSubmodule :=
    inferInstanceAs (IsZLattice ℝ (U.levelUnits ⊓ totallyPositiveIntegerUnits).unitLogLattice)
  let b : Basis (Fin (NumberField.Units.rank K)) ℤ
      (U.levelUnits ⊓ totallyPositiveIntegerUnits).unitLogLattice.toAddSubgroup.toIntSubmodule :=
    Module.finBasisOfFinrankEq ℤ _ (Subgroup.finrank_unitLogLattice _)
  -- Left translation by `x` carries the identity component onto the component of `x`.
  have hx : Homeomorph.mulLeft x '' connectedComponent 1 = connectedComponent x := by
    rw [← Subgroup.smul_connectedComponentOfOne x, Subgroup.coe_connectedComponentOfOne,
      Homeomorph.coe_mulLeft, ← Set.image_smul]
    simp only [smul_eq_mul]
  exact ⟨(Homeomorph.setCongr hx).symm.trans <| ((Homeomorph.mulLeft x).image _).symm.trans <|
    (identityComponentHomeomorph hU hUint).symm.trans b.quotientLatticeEquiv.toHomeomorph⟩

/-! ### The level `U_Q` -/

variable (K) in
/-- The finite part `∏_v U_{Q,v}` of the level `U_Q` of Calegari–Geraghty: the everywhere-integral
finite ideles which are `p ^ n`-th powers at the places of `Q`. When `N(v) ≡ 1 mod p ^ n` for
`v ∈ Q`, the factor at `v ∈ Q` is the subgroup of index `p ^ n` of `𝒪_vˣ`. -/
def finiteLevelQ (Q : Finset (HeightOneSpectrum (𝓞 K))) (p n : ℕ) :
    Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ :=
  FiniteAdeleRing.integralUnits (𝓞 K) K ⊓
    FiniteAdeleRing.localPowerSubgroup K (Q : Set (HeightOneSpectrum (𝓞 K))) (p ^ n)

/-- Membership in `∏_v U_{Q,v}`: an everywhere-integral finite idele which is a `p ^ n`-th power
at the places of `Q`. -/
@[simp]
theorem mem_finiteLevelQ {Q : Finset (HeightOneSpectrum (𝓞 K))} {p n : ℕ}
    {x : (FiniteAdeleRing (𝓞 K) K)ˣ} :
    x ∈ finiteLevelQ K Q p n ↔ x ∈ FiniteAdeleRing.integralUnits (𝓞 K) K ∧
      x ∈ FiniteAdeleRing.localPowerSubgroup K (Q : Set (HeightOneSpectrum (𝓞 K))) (p ^ n) :=
  Subgroup.mem_inf

/-- The finite ideles in `∏_v U_{Q,v}` are everywhere integral. -/
theorem finiteLevelQ_le_integralUnits (Q : Finset (HeightOneSpectrum (𝓞 K))) (p n : ℕ) :
    finiteLevelQ K Q p n ≤ FiniteAdeleRing.integralUnits (𝓞 K) K :=
  inf_le_left

/-- For `p ^ n ≠ 0`, `∏_v U_{Q,v}` is an open subgroup of the finite ideles. -/
theorem isOpen_finiteLevelQ (Q : Finset (HeightOneSpectrum (𝓞 K))) {p n : ℕ} (hpn : p ^ n ≠ 0) :
    IsOpen (finiteLevelQ K Q p n : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
  (isOpen_integralUnits (𝓞 K) K).inter
    (FiniteAdeleRing.isOpen_localPowerSubgroup Q.finite_toSet hpn)

/-- With no auxiliary places, `∏_v U_{∅,v}` is the group of everywhere-integral finite ideles, for
every `p` and `n`. -/
@[simp]
theorem finiteLevelQ_empty (p n : ℕ) :
    finiteLevelQ K ∅ p n = FiniteAdeleRing.integralUnits (𝓞 K) K :=
  SetLike.ext fun x ↦ by simp

variable (K) in
/-- **The level `U_Q = K_∞ ∏_v U_{Q,v}` of Calegari–Geraghty.** -/
abbrev levelQ (Q : Finset (HeightOneSpectrum (𝓞 K))) (p n : ℕ) : Subgroup (IdeleGroup (𝓞 K) K) :=
  levelSubgroup K (finiteLevelQ K Q p n)

variable (K) in
/-- **The arithmetic quotient `X_Q = Kˣ \ 𝕀_K / U_Q A_∞⁰` of `GL₁`** of Calegari–Geraghty. -/
abbrev XQ (Q : Finset (HeightOneSpectrum (𝓞 K))) (p n : ℕ) : Type _ :=
  NormalizedLevelQuotient K (finiteLevelQ K Q p n)

/-- **Every connected component of `X_Q` is a compact torus of dimension `r₁ + r₂ - 1`**
([CG], §8.2). -/
theorem nonempty_connectedComponent_homeomorph {Q : Finset (HeightOneSpectrum (𝓞 K))} {p n : ℕ}
    (hpn : p ^ n ≠ 0) (x : XQ K Q p n) :
    Nonempty (connectedComponent x ≃ₜ UnitAddTorus (Fin (NumberField.Units.rank K))) :=
  NormalizedLevelQuotient.nonempty_connectedComponent_homeomorph (isOpen_finiteLevelQ Q hpn)
    (finiteLevelQ_le_integralUnits Q p n) x

end TauCeti.AdelicExamples.GL1
