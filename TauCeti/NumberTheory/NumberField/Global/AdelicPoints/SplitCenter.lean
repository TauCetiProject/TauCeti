/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Central
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Center
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HarishChandra
public import TauCeti.NumberTheory.NumberField.Global.Ideles.PositiveReal
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Log.ExpHom
import TauCeti.Algebra.AlgebraicGroup.Reductive.SplitCenter
import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

/-!
# The split component of an adelic group and the decomposition `G(𝔸) = G(𝔸)^1 × A_G(ℝ)^0`

Let `G = Spec H` be an affine group of finite type over a number field `K`, and let `S` be its split
centre, the largest central split torus over `K`. The **split component** of `G(𝔸_K)` is the group
of adelic points of `S` at which every character of `S` takes one positive real value `t` at all
infinite places and the value `1` at all finite places (`TauCeti.AdelicPoints.splitComponent`). It
is the identity component `A_G(ℝ)^0` of the real points of the largest `ℚ`-split torus `A_G` in the
centre of `Res_{K/ℚ} G`: the largest `ℚ`-split torus of `Res_{K/ℚ} S` has as real points the points
of `S` over `K ⊗ ℝ` with real scalar character values. The definition here uses `S` directly;
the comparison with the restriction of scalars is not part of this file.

For a connected reductive group `G`, restriction identifies the rational characters of `G` with a
subgroup of finite index of the characters of `S`. It follows that the Harish-Chandra map
`H_G : G(𝔸_K) → a_G` restricts to an isomorphism of topological groups `A_G(ℝ)^0 ≃ a_G`. As
`A_G(ℝ)^0` is central and `G(𝔸_K)^1` is the kernel of `H_G`, multiplication is an isomorphism of
topological groups `G(𝔸_K)^1 × A_G(ℝ)^0 ≃ G(𝔸_K)`.

## Main declarations

* `TauCeti.AdelicPoints.splitComponent`: the subgroup `A_G(ℝ)^0` of `G(𝔸_K)`.
* `TauCeti.AdelicPoints.splitComponent_le_center` and
  `TauCeti.AdelicPoints.finiteProjection_eq_one_of_mem_splitComponent`: it is central, and supported
  at the infinite places.
* `TauCeti.AdelicPoints.mem_splitComponent_iff_of_splitTorus`: the split component of a split torus.
* `TauCeti.AdelicPoints.mem_splitComponent_laurentPolynomial_iff`: the split component of `𝔾ₘ` is
  the group of positive real ideles.
* `TauCeti.AdelicPoints.splitComponentSection`: the continuous section of `H_G` with image
  `A_G(ℝ)^0`.
* `TauCeti.AdelicPoints.harishChandra_surjective`: the Harish-Chandra map is surjective.
* `TauCeti.AdelicPoints.splitComponentEquiv`: the isomorphism `A_G(ℝ)^0 ≃ₜ* a_G`.
* `TauCeti.AdelicPoints.normOneProdSplitComponentEquiv`: the decomposition
  `G(𝔸_K)^1 × A_G(ℝ)^0 ≃ₜ* G(𝔸_K)`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, pp. 15-16, and
  (5.1), p. 24.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.5, Proposition, p. 8.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat
open scoped NNReal

universe u

namespace TauCeti.AdelicPoints

open GlobalNumberFields

variable {K : Type u} [Field K] [NumberField K] (H : FiniteTypeCommHopfAlgCat.{u, u} K)

/-- The **split component** `A_G(ℝ)^0` of the adelic points of `G = Spec H`. Let `S` be the split
centre of `G`, the largest central split torus over `K`. The split component consists of the adelic
points of `S` at which the value of every character of `S` is the idele with component `t` at every
infinite place and `1` at every finite place, for some positive real number `t`. -/
def splitComponent : Subgroup (AdelicPoints (𝓞 K) K H) :=
  Subgroup.map (G := AdelicPoints (𝓞 K) K
      (H ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal))
    (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom _))
    (⨅ χ : GroupLike K (H ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal),
      (positiveRealIdele K).range.comap (χ.characterValue (AdeleRing (𝓞 K) K)))

variable {H}

/-- A point lies in the split component exactly when it is a point `s` of the split centre at which
every character takes a positive real value. -/
theorem mem_splitComponent_iff {x : AdelicPoints (𝓞 K) K H} :
    x ∈ splitComponent H ↔ ∃ s : AdelicPoints (𝓞 K) K
        (H ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal),
      (∀ χ : GroupLike K _, χ.characterValue (AdeleRing (𝓞 K) K) s ∈
        (positiveRealIdele K).range) ∧
          BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := K) _) s = x := by
  simp only [splitComponent, Subgroup.mem_map, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- At a point of the split component every rational character of `G` takes a positive real
value. -/
theorem characterValue_mem_range_of_mem_splitComponent {x : AdelicPoints (𝓞 K) K H}
    (hx : x ∈ splitComponent H) (χ : GroupLike K H) :
    χ.characterValue (AdeleRing (𝓞 K) K) x ∈ (positiveRealIdele K).range := by
  obtain ⟨s, hs, rfl⟩ := mem_splitComponent_iff.1 hx
  rw [GroupLike.characterValue_mapDomain]
  exact hs _

/-- The split component lies in the adelic points of the centre. -/
theorem splitComponent_le_centerPoints : splitComponent H ≤ centerPoints (𝓞 K) K H.obj := by
  intro x hx
  obtain ⟨s, -, rfl⟩ := mem_splitComponent_iff.1 hx
  refine (mem_quotientPointsSubgroup_iff H.obj _ _ _).2 fun h hh ↦ ?_
  have h0 : Bialgebra.Quotient.mkBialgHom (R := K)
      (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal h = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 <|
      FiniteTypeCommHopfAlgCat.centerDefiningIdeal_le_splitCenterDefiningIdeal hh
  rw [BialgHom.mapDomain_apply_apply, h0, map_zero]

variable (H) in
/-- **The split component is central.** -/
theorem splitComponent_le_center :
    splitComponent H ≤ Subgroup.center (AdelicPoints (𝓞 K) K H) :=
  splitComponent_le_centerPoints.trans (centerPoints_le_center (𝓞 K) K H.obj)

/-- **The split component is supported at the infinite places.** -/
theorem finiteProjection_eq_one_of_mem_splitComponent {x : AdelicPoints (𝓞 K) K H}
    (hx : x ∈ splitComponent H) : finiteProjection (𝓞 K) K H x = 1 := by
  obtain ⟨s, hs, rfl⟩ := mem_splitComponent_iff.1 hx
  have h1 : finiteProjection (𝓞 K) K _ s = 1 := by
    refine WithConv.ofConv_injective <| AlgHom.ext_of_span_groupLike
      (FiniteTypeCommHopfAlgCat.isCentralSplitTorus_splitCenterDefiningIdeal
        H).span_groupLike_eq_top fun χ ↦ ?_
    obtain ⟨t, ht⟩ := hs χ
    have h2 := congr(($ht : AdeleRing (𝓞 K) K).2)
    rw [coe_positiveRealIdele_snd, GroupLike.val_characterValue] at h2
    refine (finiteProjection_apply_apply s χ.val).trans (h2.symm.trans ?_)
    rw [← GroupLike.val_characterValue, map_one, Units.val_one]
  rw [finiteProjection_def, ← BialgHom.mapDomain_mapValue_apply, ← finiteProjection_def, h1,
    map_one]

/-- **The split component of a split torus** consists of the points at which every character takes a
positive real value. -/
theorem mem_splitComponent_iff_of_splitTorus (hH : splitTorusCommHopfAlgProperty K H)
    {x : AdelicPoints (𝓞 K) K H} :
    x ∈ splitComponent H ↔ ∀ χ : GroupLike K H,
      χ.characterValue (AdeleRing (𝓞 K) K) x ∈ (positiveRealIdele K).range := by
  refine ⟨characterValue_mem_range_of_mem_splitComponent, fun h ↦ mem_splitComponent_iff.2 ?_⟩
  have hbot := FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal_eq_bot_iff.2 hH
  let f : H →ₐc[K] H ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal :=
    Bialgebra.Quotient.mkBialgHom _
  have hf : Function.Bijective f :=
    ⟨(injective_iff_map_eq_zero f).2 fun y hy ↦ by
      have : y ∈ FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H :=
        Ideal.Quotient.eq_zero_iff_mem.1 hy
      rwa [hbot, HopfIdeal.mem_bot] at this,
      Bialgebra.Quotient.mkBialgHom_surjective _⟩
  let e := BialgEquiv.ofBijective f hf
  refine ⟨BialgHom.mapDomain (BialgHom.ofClass e.symm) x, fun χ ↦ ?_, ?_⟩
  · rw [GroupLike.characterValue_mapDomain]
    exact h _
  · refine WithConv.ofConv_injective (AlgHom.ext fun y ↦ ?_)
    rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply]
    exact congrArg x.ofConv (e.symm_apply_apply y)

open scoped LaurentPolynomial in
/-- **The split component of `𝔾ₘ`** is the group of positive real ideles: the positive real numbers
embedded diagonally at the infinite places. -/
theorem mem_splitComponent_laurentPolynomial_iff {x : AdelicPoints (𝓞 K) K K[T;T⁻¹]} :
    x ∈ splitComponent (K := K) ⟨_root_.CommHopfAlgCat.of K K[T;T⁻¹],
        (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩ ↔
      MultiplicativeGroup.pointsMulEquiv x ∈ (positiveRealIdele K).range := by
  refine (mem_splitComponent_iff_of_splitTorus
    (splitTorusCommHopfAlgProperty_laurentPolynomial K)).trans ⟨fun h ↦ ?_, fun h χ ↦ ?_⟩
  · rw [← MultiplicativeGroup.characterValue_groupLikeT]
    exact h _
  · obtain ⟨n, rfl⟩ := MultiplicativeGroup.exists_eq_groupLikeT_zpow χ
    rw [← MultiplicativeGroup.characterValue_groupLikeT] at h
    rw [GroupLike.characterValue_zpow]
    exact zpow_mem h n

/-! ### The section of the Harish-Chandra map -/

variable (H) in
/-- The parametrization of the split component by the real vector space `a_S` of the split centre
`S`. -/
private def splitCenterExp : Multiplicative (RealCharacterSpace K
    (H ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal)) →*
      AdelicPoints (𝓞 K) K H :=
  (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom _)).comp <|
    RealCharacterSpace.expHom (FiniteTypeCommHopfAlgCat.isCentralSplitTorus_splitCenterDefiningIdeal
      H).span_groupLike_eq_top (positiveRealIdele K)

private theorem range_splitCenterExp : (splitCenterExp H).range = splitComponent H := by
  ext x
  rw [mem_splitComponent_iff, splitCenterExp, MonoidHom.range_comp, Subgroup.mem_map]
  simp only [RealCharacterSpace.mem_range_expHom_iff _ (positiveRealIdele_injective K)]

private theorem harishChandra_splitCenterExp (a : Multiplicative (RealCharacterSpace K
    (H ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal))) :
    harishChandra K H (splitCenterExp H a) = .ofAdd (RealCharacterSpace.map
      (Bialgebra.Quotient.mkBialgHom _) ((Module.finrank ℚ K : ℝ) • a.toAdd)) := by
  rw [splitCenterExp, MonoidHom.comp_apply, harishChandra_mapDomain, harishChandra_eq_logHom,
    RealCharacterSpace.logHom_expHom (d := Module.finrank ℚ K), toAdd_ofAdd]
  intro t
  rw [coe_ideleNorm_positiveRealIdele, Real.log_pow]

private theorem continuous_splitCenterExp : Continuous (splitCenterExp H) :=
  (BialgHom.continuous_mapDomain _).comp <|
    RealCharacterSpace.continuous_expHom _ (continuous_positiveRealIdele K)

/-- The scaled isomorphism `a_G ≃ a_S` which makes `splitCenterExp` a section of `H_G`. -/
private def splitComponentScale (hH : reductiveCommHopfAlgProperty K H) :
    RealCharacterSpace K H ≃ₗ[ℝ] RealCharacterSpace K
      (H ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal) :=
  hH.splitCenterRealCharacterSpaceEquiv.symm.trans <| .smulOfNeZero ℝ _ (Module.finrank ℚ K : ℝ)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne'))

variable (hH : reductiveCommHopfAlgProperty K H)

/-- The continuous section of the Harish-Chandra map `H_G : G(𝔸_K) → a_G` of a connected reductive
group with values in the split component `A_G(ℝ)^0`. -/
def splitComponentSection :
    Multiplicative (RealCharacterSpace K H) →ₜ* AdelicPoints (𝓞 K) K H where
  toMonoidHom := (splitCenterExp H).comp
    (AddMonoidHom.toMultiplicative (splitComponentScale hH).toLinearMap.toAddMonoidHom)
  continuous_toFun := continuous_splitCenterExp.comp <| continuous_ofAdd.comp <|
    (IsModuleTopology.continuous_of_linearMap (splitComponentScale hH).toLinearMap).comp
      continuous_toAdd

private theorem splitComponentSection_apply (a : Multiplicative (RealCharacterSpace K H)) :
    splitComponentSection hH a = splitCenterExp H (.ofAdd (splitComponentScale hH a.toAdd)) :=
  (rfl)

/-- The section `a_G → A_G(ℝ)^0` is right inverse to the Harish-Chandra map. -/
@[simp]
theorem harishChandra_splitComponentSection (a : Multiplicative (RealCharacterSpace K H)) :
    harishChandra K H (splitComponentSection hH a) = a := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [splitComponentSection_apply, harishChandra_splitCenterExp, toAdd_ofAdd]
  refine Multiplicative.toAdd.injective ?_
  have h : (Module.finrank ℚ K : ℝ) • splitComponentScale hH a.toAdd =
      hH.splitCenterRealCharacterSpaceEquiv.symm a.toAdd := smul_inv_smul₀ hd _
  rw [h, toAdd_ofAdd]
  ext χ
  rw [RealCharacterSpace.map_apply, ← hH.splitCenterRealCharacterSpaceEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- The image of the section is the split component. -/
@[simp]
theorem range_splitComponentSection :
    (splitComponentSection hH :
      Multiplicative (RealCharacterSpace K H) →* AdelicPoints (𝓞 K) K H).range =
        splitComponent H := by
  rw [← range_splitCenterExp]
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨b, rfl⟩
  refine ⟨.ofAdd ((splitComponentScale hH).symm b.toAdd), ?_⟩
  refine (splitComponentSection_apply hH _).trans ?_
  rw [toAdd_ofAdd, LinearEquiv.apply_symm_apply, ofAdd_toAdd]

/-- The values of the section lie in the split component. -/
theorem splitComponentSection_mem (a : Multiplicative (RealCharacterSpace K H)) :
    splitComponentSection hH a ∈ splitComponent H :=
  range_splitComponentSection hH ▸ ⟨a, rfl⟩

/-- On the split component the section inverts the Harish-Chandra map. -/
theorem splitComponentSection_harishChandra {x : AdelicPoints (𝓞 K) K H}
    (hx : x ∈ splitComponent H) : splitComponentSection hH (harishChandra K H x) = x := by
  rw [← range_splitComponentSection hH] at hx
  obtain ⟨a, rfl⟩ := hx
  exact congrArg _ (harishChandra_splitComponentSection hH a)

include hH in
/-- **The Harish-Chandra map of a connected reductive group is surjective.** -/
theorem harishChandra_surjective : Function.Surjective (harishChandra K H) :=
  fun a ↦ ⟨_, harishChandra_splitComponentSection hH a⟩

include hH in
/-- **The split component meets the norm-one subgroup trivially**: `A_G(ℝ)^0 ∩ G(𝔸_K)^1 = 1`. -/
theorem splitComponent_inf_normOne : splitComponent H ⊓ normOne K H = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ Subgroup.mem_bot.2 ?_
  have h : harishChandra K H x = 1 := by
    rw [← MonoidHom.mem_ker, ker_harishChandra]
    exact hx.2
  rw [← splitComponentSection_harishChandra hH hx.1, h, map_one]

/-- **The Harish-Chandra map on the split component.** For a connected reductive group `G`, the
restriction of `H_G` is an isomorphism of topological groups from `A_G(ℝ)^0` to `a_G`. -/
def splitComponentEquiv : splitComponent H ≃ₜ* Multiplicative (RealCharacterSpace K H) where
  toFun x := harishChandra K H x
  invFun a := ⟨splitComponentSection hH a, splitComponentSection_mem hH a⟩
  left_inv x := Subtype.ext (splitComponentSection_harishChandra hH x.property)
  right_inv a := harishChandra_splitComponentSection hH a
  map_mul' x y := map_mul (harishChandra K H) x.val y.val
  continuous_toFun := (continuous_harishChandra K H).comp continuous_subtypeVal
  continuous_invFun := (splitComponentSection hH).continuous.subtype_mk _

/-- The isomorphism `A_G(ℝ)^0 ≃ₜ* a_G` is the restriction of the Harish-Chandra map. -/
@[simp]
theorem splitComponentEquiv_apply (x : splitComponent H) :
    splitComponentEquiv hH x = harishChandra K H x :=
  (rfl)

/-- The inverse of the isomorphism `A_G(ℝ)^0 ≃ₜ* a_G` is the section of the Harish-Chandra map. -/
@[simp]
theorem coe_splitComponentEquiv_symm_apply (a : Multiplicative (RealCharacterSpace K H)) :
    ((splitComponentEquiv hH).symm a : AdelicPoints (𝓞 K) K H) = splitComponentSection hH a :=
  (rfl)

/-! ### The decomposition of the adelic points -/

/-- **The decomposition `G(𝔸_K) = G(𝔸_K)^1 × A_G(ℝ)^0`.** For a connected reductive group `G` over a
number field, multiplication is an isomorphism of topological groups from the product of the
norm-one subgroup and the split component to `G(𝔸_K)`. -/
def normOneProdSplitComponentEquiv :
    normOne K H × splitComponent H ≃ₜ* AdelicPoints (𝓞 K) K H :=
  let p : AdelicPoints (𝓞 K) K H →ₜ* splitComponent H :=
    { toMonoidHom := (splitComponentEquiv hH).symm.toMonoidHom.comp (harishChandra K H)
      continuous_toFun :=
        (splitComponentEquiv hH).symm.continuous.comp (continuous_harishChandra K H) }
  let i : splitComponent H →ₜ* AdelicPoints (𝓞 K) K H :=
    { toMonoidHom := (splitComponent H).subtype
      continuous_toFun := continuous_subtypeVal }
  (ContinuousMulEquiv.kerProdOfRightInverseOfCentral p i
    (fun x ↦ (splitComponentEquiv hH).symm_apply_apply x)
    (fun x ↦ splitComponent_le_center H x.property)
    fun x ↦ by
      rw [← ker_harishChandra, MonoidHom.mem_ker]
      exact (map_eq_one_iff (splitComponentEquiv hH).symm
        (splitComponentEquiv hH).symm.injective).symm).symm

/-- The decomposition `G(𝔸_K)^1 × A_G(ℝ)^0 ≃ₜ* G(𝔸_K)` is multiplication. -/
@[simp]
theorem normOneProdSplitComponentEquiv_apply (x : normOne K H × splitComponent H) :
    normOneProdSplitComponentEquiv hH x = x.1 * x.2 :=
  ContinuousMulEquiv.kerProdOfRightInverseOfCentral_symm_apply _ _ _ _ _ x

/-- The component of `x` in the split component is the value of the section at `H_G(x)`. -/
@[simp]
theorem coe_normOneProdSplitComponentEquiv_symm_apply_snd (x : AdelicPoints (𝓞 K) K H) :
    (((normOneProdSplitComponentEquiv hH).symm x).2 : AdelicPoints (𝓞 K) K H) =
      splitComponentSection hH (harishChandra K H x) :=
  congrArg Subtype.val (ContinuousMulEquiv.kerProdOfRightInverseOfCentral_apply_snd _ _ _ _ _ x)

/-- The norm-one component of `x` is `x` times the inverse of the value of the section at
`H_G(x)`. -/
@[simp]
theorem coe_normOneProdSplitComponentEquiv_symm_apply_fst (x : AdelicPoints (𝓞 K) K H) :
    (((normOneProdSplitComponentEquiv hH).symm x).1 : AdelicPoints (𝓞 K) K H) =
      x * (splitComponentSection hH (harishChandra K H x))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverseOfCentral_apply_fst _ _ _ _ _ x

include hH in
/-- **A connected reductive group without rational characters has trivial split component.** -/
theorem splitComponent_eq_bot [Subsingleton (GroupLike K H)] : splitComponent H = ⊥ := by
  simpa only [normOne_eq_top, inf_top_eq] using splitComponent_inf_normOne hH

end TauCeti.AdelicPoints
