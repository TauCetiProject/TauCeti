/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Central
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Center
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HarishChandra
public import TauCeti.NumberTheory.NumberField.Global.Ideles.PositiveReal
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SplitCenter
import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Log.ExpHom
import TauCeti.Algebra.AlgebraicGroup.Reductive.SplitCenter
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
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
* `TauCeti.AdelicPoints.isConnected_splitComponent`: it is connected.
* `TauCeti.AdelicPoints.isClosedEmbedding_harishChandra_splitComponent`: the Harish-Chandra map
  embeds it as a closed subgroup of `a_G`, for every affine group `G` of finite type. So it is
  closed (`TauCeti.AdelicPoints.isClosed_splitComponent`). The image is a vector subspace
  (`TauCeti.AdelicPoints.mem_map_harishChandra_splitComponent_iff`).
* `TauCeti.AdelicPoints.splitComponent_inf_normOne`: it meets `G(𝔸_K)^1` trivially.
* `TauCeti.AdelicPoints.mem_splitComponent_iff_of_splitTorus`: the split component of a split torus.
* `TauCeti.AdelicPoints.mem_splitComponent_laurentPolynomial_iff`: the split component of `𝔾ₘ` is
  the group of positive real ideles.
* `TauCeti.AdelicPoints.mem_splitComponent_generalLinear_iff`: the split component of `GLₙ` is the
  group of positive real scalar matrices.
* `TauCeti.AdelicPoints.splitComponentSection`: the continuous section of `H_G` with image
  `A_G(ℝ)^0`.
* `TauCeti.AdelicPoints.harishChandra_surjective`: the Harish-Chandra map is surjective.
* `TauCeti.AdelicPoints.splitComponentEquiv`: the isomorphism `A_G(ℝ)^0 ≃ₜ* a_G`.
* `TauCeti.AdelicPoints.splitComponentProj`: the continuous projection `G(𝔸_K) → A_G(ℝ)^0` with
  kernel `G(𝔸_K)^1`.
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

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat Topology
open scoped NNReal LaurentPolynomial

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
      (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal h = 0 := by
    rw [Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem, HopfIdeal.mem_toIdeal]
    exact FiniteTypeCommHopfAlgCat.centerDefiningIdeal_le_splitCenterDefiningIdeal hh
  rw [BialgHom.mapDomain_apply_apply, h0, map_zero]

variable (H) in
/-- **The split component is central.** -/
theorem splitComponent_le_center :
    splitComponent H ≤ Subgroup.center (AdelicPoints (𝓞 K) K H) :=
  splitComponent_le_centerPoints.trans (centerPoints_le_center (𝓞 K) K H.obj)

variable (H) in
/-- The split component is normal, as it is central. -/
instance normal_splitComponent : (splitComponent H).Normal :=
  Subgroup.normal_of_le_center (splitComponent_le_center H)

/-- **The split component is supported at the infinite places.** -/
theorem finiteProjection_eq_one_of_mem_splitComponent {x : AdelicPoints (𝓞 K) K H}
    (hx : x ∈ splitComponent H) : finiteProjection (𝓞 K) K H x = 1 := by
  obtain ⟨s, hs, rfl⟩ := mem_splitComponent_iff.1 hx
  have h1 : finiteProjection (𝓞 K) K _ s = 1 := by
    refine WithConv.ofConv_injective <| AlgHom.ext_of_span_groupLike
      (FiniteTypeCommHopfAlgCat.isCentralSplitTorus_splitCenterDefiningIdeal
        H).splitTorus.span_groupLike_eq_top fun χ ↦ ?_
    obtain ⟨t, ht⟩ := hs χ
    have h2 := congr(($ht : AdeleRing (𝓞 K) K).2)
    rw [coe_positiveRealIdele_snd, GroupLike.val_characterValue] at h2
    rw [finiteProjection_apply_apply, ← h2, ← GroupLike.val_characterValue, map_one, Units.val_one]
  rw [finiteProjection_def, ← BialgHom.mapDomain_mapValue_apply, ← finiteProjection_def, h1,
    map_one]

/-- **The split component read off from a presentation of the split centre.** Let `f : H → T` be the
surjective coordinate map of a closed subgroup `Spec T` of `G` which is the split centre of `G`. The
split component consists of the images of the adelic points of `Spec T` at which every character
takes a positive real value. -/
theorem mem_splitComponent_iff_of_surjective {T : Type*} [CommRing T] [HopfAlgebra K T]
    (f : H →ₐc[K] T) (hf : Function.Surjective f)
    (hker : HopfIdeal.ker f = FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H)
    {x : AdelicPoints (𝓞 K) K H} :
    x ∈ splitComponent H ↔ ∃ s : AdelicPoints (𝓞 K) K T,
      (∀ χ : GroupLike K T, χ.characterValue (AdeleRing (𝓞 K) K) s ∈
        (positiveRealIdele K).range) ∧ BialgHom.mapDomain f s = x := by
  have hker' : HopfIdeal.kerOfSurjective f hf =
      FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H :=
    (HopfIdeal.kerOfSurjective_eq_ker f hf).trans hker
  rw [mem_splitComponent_iff, ← hker']
  let e := HopfIdeal.kerLiftBialgEquiv f hf
  have he : (BialgHom.ofClass e.symm).comp f =
      Bialgebra.Quotient.mkBialgHom (HopfIdeal.kerOfSurjective f hf).toIdeal :=
    BialgHom.ext fun x ↦ by
      rw [BialgHom.comp_apply, BialgHom.coe_ofClass, HopfIdeal.kerLiftBialgEquiv_symm_apply,
        Bialgebra.Quotient.mkBialgHom_apply]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨BialgHom.mapDomain (BialgHom.ofClass e.symm) s, fun χ ↦ ?_, ?_⟩
    · rw [GroupLike.characterValue_mapDomain]
      exact hs _
    · rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, he]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨BialgHom.mapDomain (HopfIdeal.kerLiftBialgHom f hf) s, fun χ ↦ ?_, ?_⟩
    · rw [GroupLike.characterValue_mapDomain]
      exact hs _
    · rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
        HopfIdeal.kerLiftBialgHom_comp_mkBialgHom]

/-- **The split component of a split torus** consists of the points at which every character takes a
positive real value. -/
theorem mem_splitComponent_iff_of_splitTorus (hH : splitTorusCommHopfAlgProperty K H)
    {x : AdelicPoints (𝓞 K) K H} :
    x ∈ splitComponent H ↔ ∀ χ : GroupLike K H,
      χ.characterValue (AdeleRing (𝓞 K) K) x ∈ (positiveRealIdele K).range := by
  have hker : HopfIdeal.ker (BialgHom.id K H) =
      FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H := by
    rw [FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal_eq_bot_iff.2 hH]
    rw [HopfIdeal.ker_eq_bot_iff, BialgHom.coe_id]
    exact Function.injective_id
  rw [mem_splitComponent_iff_of_surjective (BialgHom.id K H)
    (by rw [BialgHom.coe_id]; exact Function.surjective_id) hker]
  simp

/-- **The split component of `𝔾ₘ`** is the group of positive real ideles: the positive real numbers
embedded diagonally at the infinite places. -/
theorem mem_splitComponent_laurentPolynomial_iff {x : AdelicPoints (𝓞 K) K K[T;T⁻¹]} :
    x ∈ splitComponent (FiniteTypeCommHopfAlgCat.of K K[T;T⁻¹]) ↔
      MultiplicativeGroup.pointsMulEquiv x ∈ (positiveRealIdele K).range :=
  (mem_splitComponent_iff_of_splitTorus
    (splitTorusCommHopfAlgProperty_laurentPolynomial K)).trans
      MultiplicativeGroup.forall_characterValue_mem_iff

open GeneralLinear in
/-- **The split component of `GLₙ`** is the group of positive real scalar matrices: the scalar
matrices whose entry is a positive real number embedded diagonally at the infinite places. For
`n = 0` both groups are trivial. -/
theorem mem_splitComponent_generalLinear_iff {n : ℕ}
    {x : AdelicPoints (𝓞 K) K (coordinateHopfAlgebra K n)} :
    x ∈ splitComponent (FiniteTypeCommHopfAlgCat.of K (coordinateHopfAlgebra K n)) ↔
      ∃ t : ℝ≥0ˣ, pointsMulEquiv n x =
        Matrix.GeneralLinearGroup.scalar (Fin n) (positiveRealIdele K t) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · have hx : x = 1 := (pointsMulEquiv 0).injective (Subsingleton.elim _ _)
    subst hx
    exact iff_of_true (one_mem _) ⟨1, Subsingleton.elim _ _⟩
  rw [mem_splitComponent_iff_of_surjective _ (weightCocharacter_const_one_surjective hn)
    (ker_weightCocharacter_const_one_eq_splitCenterDefiningIdeal K n)]
  have key (s : AdelicPoints (𝓞 K) K K[T;T⁻¹]) :
      pointsMulEquiv n (BialgHom.mapDomain (weightCocharacter (N := n) fun _ ↦ 1) s) =
        Matrix.GeneralLinearGroup.scalar (Fin n) (MultiplicativeGroup.pointsMulEquiv s) := by
    rw [mapDomain_weightCocharacter, weightCocharacterPoints_const_one,
      pointsMulEquiv_scalarTorusPoints]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := MultiplicativeGroup.forall_characterValue_mem_iff.1 hs
    exact ⟨t, by rw [key, ht]⟩
  · rintro ⟨t, ht⟩
    refine ⟨MultiplicativeGroup.pointsMulEquiv.symm (positiveRealIdele K t),
      MultiplicativeGroup.forall_characterValue_mem_iff.2 ⟨t, (MulEquiv.apply_symm_apply _ _).symm⟩,
      (pointsMulEquiv n).injective ?_⟩
    rw [key, MulEquiv.apply_symm_apply, ht]

/-! ### The section of the Harish-Chandra map -/

variable (H) in
/-- The parametrization of the split component by the real vector space `a_S` of the split centre
`S`. -/
private def splitCenterExp : Multiplicative (RealCharacterSpace K
    (H ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal)) →*
      AdelicPoints (𝓞 K) K H :=
  (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom _)).comp <|
    RealCharacterSpace.expHom (FiniteTypeCommHopfAlgCat.isCentralSplitTorus_splitCenterDefiningIdeal
      H).splitTorus.span_groupLike_eq_top (positiveRealIdele K)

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

private theorem continuous_splitCenterExp : Continuous (splitCenterExp H) := by
  rw [splitCenterExp, MonoidHom.coe_comp]
  exact (BialgHom.continuous_mapDomain _).comp <|
    RealCharacterSpace.continuous_expHom _ (continuous_positiveRealIdele K)

variable (H) in
/-- **The split component is connected.** -/
theorem isConnected_splitComponent :
    IsConnected (splitComponent H : Set (AdelicPoints (𝓞 K) K H)) := by
  let V := RealCharacterSpace K (H ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal)
  have : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V
  have : PathConnectedSpace V := IsTopologicalAddGroup.pathConnectedSpace
  rw [← range_splitCenterExp, MonoidHom.coe_range, ← Multiplicative.ofAdd.surjective.range_comp]
  exact isConnected_range (continuous_splitCenterExp.comp continuous_ofAdd)

/-- **The image of the split component under the Harish-Chandra map** is a real vector subspace of
`a_G`: the image of `a_S → a_G` for the split centre `S` of `G`. -/
theorem mem_map_harishChandra_splitComponent_iff {a : Multiplicative (RealCharacterSpace K H)} :
    a ∈ (splitComponent H).map (harishChandra K H) ↔
      a.toAdd ∈ LinearMap.range (RealCharacterSpace.map (Bialgebra.Quotient.mkBialgHom
        (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal)) := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [← range_splitCenterExp, ← MonoidHom.range_comp]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨_, (congrArg Multiplicative.toAdd (harishChandra_splitCenterExp b)).symm⟩
  · rintro ⟨b, hb⟩
    exact ⟨.ofAdd ((Module.finrank ℚ K : ℝ)⁻¹ • b), by
      rw [MonoidHom.comp_apply, harishChandra_splitCenterExp, toAdd_ofAdd, smul_inv_smul₀ hd, hb,
        ofAdd_toAdd]⟩

variable (H) in
/-- **The Harish-Chandra map embeds the split component as a closed subgroup of `a_G`.** This holds
for every affine group `G` of finite type over `K`, as the map `a_S → a_G` of real vector spaces for
the split centre `S` of `G` is injective. If `G` is connected reductive, the image is `a_G`
(`TauCeti.AdelicPoints.splitComponentEquiv`). -/
theorem isClosedEmbedding_harishChandra_splitComponent :
    IsClosedEmbedding fun a : splitComponent H ↦ harishChandra K H a := by
  let V := RealCharacterSpace K (H ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal)
  have : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V
  have : ContinuousSMul ℝ (RealCharacterSpace K H) := IsModuleTopology.toContinuousSMul ℝ _
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  -- In the parametrization by `a_S`, the restriction is an injective linear map.
  let L : V →ₗ[ℝ] RealCharacterSpace K H :=
    (Module.finrank ℚ K : ℝ) • RealCharacterSpace.map (Bialgebra.Quotient.mkBialgHom _)
  have hLi : Function.Injective L := (smul_right_injective (RealCharacterSpace K H) hd).comp <|
    RealCharacterSpace.map_injective_of_forall_exists_pow
      (FiniteTypeCommHopfAlgCat.isCentralSplitTorus_splitCenterDefiningIdeal
        H).exists_mapGroupLike_eq_pow
  have : T2Space (RealCharacterSpace K H) := .of_injective_continuous
    (f := fun a (χ : GroupLike K H) ↦ a χ) DFunLike.coe_injective
      (continuous_pi RealCharacterSpace.continuous_apply)
  have : T2Space V := .of_injective_continuous hLi (IsModuleTopology.continuous_of_linearMap L)
  let p : V → splitComponent H := fun a ↦
    ⟨splitCenterExp H (.ofAdd a), range_splitCenterExp.le ⟨_, rfl⟩⟩
  have hp : Continuous p := (continuous_splitCenterExp.comp continuous_ofAdd).subtype_mk _
  have hps : Function.Surjective p := fun ⟨x, hx⟩ ↦ by
    obtain ⟨a, rfl⟩ := range_splitCenterExp.ge hx
    exact ⟨a.toAdd, rfl⟩
  have hLp : (fun a : splitComponent H ↦ harishChandra K H a) ∘ p = Homeomorph.ofAdd ∘ L := by
    funext a
    simp only [Function.comp_apply, p, L, harishChandra_splitCenterExp, toAdd_ofAdd, map_smul,
      LinearMap.smul_apply, Homeomorph.ofAdd_apply]
  have h : IsClosedEmbedding ((fun a : splitComponent H ↦ harishChandra K H a) ∘ p) :=
    hLp ▸ (Homeomorph.ofAdd).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hLi))
  exact .of_continuous_injective_isClosedMap
    ((continuous_harishChandra K H).comp continuous_subtypeVal)
    (h.injective.of_comp_right hps) (h.isClosedMap.of_comp_surjective hps hp)

variable (H) in
/-- **The split component is closed in `G(𝔸_K)`**, for every affine group `G` of finite type over
`K`; it need not be reductive. -/
instance isClosed_splitComponent :
    IsClosed (splitComponent H : Set (AdelicPoints (𝓞 K) K H)) := by
  have h := (isProperMap_of_comp_of_t2 (f := ((↑) : splitComponent H → AdelicPoints (𝓞 K) K H))
    continuous_subtypeVal (continuous_harishChandra K H)
    (isClosedEmbedding_harishChandra_splitComponent H).isProperMap).isClosedMap.isClosed_range
  rwa [Subtype.range_coe] at h

variable (H) in
/-- **The split component meets the norm-one subgroup trivially**: `A_G(ℝ)^0 ∩ G(𝔸_K)^1 = 1`.
This holds for every affine group `G` of finite type. -/
theorem splitComponent_inf_normOne : splitComponent H ⊓ normOne K H = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ Subgroup.mem_bot.2 ?_
  have h : harishChandra K H x = harishChandra K H (1 : splitComponent H) := by
    rw [OneMemClass.coe_one, map_one, ← MonoidHom.mem_ker, ker_harishChandra]
    exact hx.2
  exact congrArg Subtype.val
    ((isClosedEmbedding_harishChandra_splitComponent H).injective (a₁ := ⟨x, hx.1⟩) h)

variable (H) in
/-- **A group without rational characters has trivial split component.** -/
theorem splitComponent_eq_bot [Subsingleton (GroupLike K H)] : splitComponent H = ⊥ := by
  simpa only [normOne_eq_top, inf_top_eq] using splitComponent_inf_normOne H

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
  -- `splitComponentScale` is by definition the inverse isomorphism divided by the degree of `K`.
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
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact ⟨_, (splitComponentSection_apply hH a).symm⟩) ?_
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
  rw [MonoidHom.coe_ofClass, harishChandra_splitComponentSection]

include hH in
/-- **The Harish-Chandra map of a connected reductive group is surjective.** -/
theorem harishChandra_surjective : Function.Surjective (harishChandra K H) :=
  fun a ↦ ⟨_, harishChandra_splitComponentSection hH a⟩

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

/-- For a connected reductive group `G`, the **projection `G(𝔸_K) → A_G(ℝ)^0`** along `G(𝔸_K)^1`. It
sends `x` to the element of the split component at which the Harish-Chandra map takes the value
`H_G(x)`. -/
def splitComponentProj : AdelicPoints (𝓞 K) K H →ₜ* splitComponent H where
  toMonoidHom := (splitComponentEquiv hH).symm.toMonoidHom.comp (harishChandra K H)
  continuous_toFun := (splitComponentEquiv hH).symm.continuous.comp (continuous_harishChandra K H)

/-- The projection of `x` to the split component is the value of the section of the Harish-Chandra
map at `H_G(x)`. -/
@[simp]
theorem coe_splitComponentProj_apply (x : AdelicPoints (𝓞 K) K H) :
    (splitComponentProj hH x : AdelicPoints (𝓞 K) K H) =
      splitComponentSection hH (harishChandra K H x) :=
  coe_splitComponentEquiv_symm_apply hH _

/-- The projection to the split component is the identity on the split component. -/
@[simp]
theorem splitComponentProj_coe (a : splitComponent H) : splitComponentProj hH a = a :=
  Subtype.ext <| (coe_splitComponentProj_apply hH _).trans <|
    splitComponentSection_harishChandra hH a.property

/-- The kernel of the projection to the split component is `G(𝔸_K)^1`. -/
@[simp]
theorem splitComponentProj_eq_one_iff {x : AdelicPoints (𝓞 K) K H} :
    splitComponentProj hH x = 1 ↔ x ∈ normOne K H := by
  rw [← OneMemClass.coe_eq_one, coe_splitComponentProj_apply,
    map_eq_one_iff _ (Function.LeftInverse.injective (harishChandra_splitComponentSection hH)),
    ← ker_harishChandra, MonoidHom.mem_ker]

/-- The kernel of the projection to the split component is `G(𝔸_K)^1`. -/
@[simp]
theorem ker_splitComponentProj :
    (splitComponentProj hH : AdelicPoints (𝓞 K) K H →* splitComponent H).ker = normOne K H :=
  Subgroup.ext fun _ ↦ splitComponentProj_eq_one_iff hH

/-- **The decomposition `G(𝔸_K) = G(𝔸_K)^1 × A_G(ℝ)^0`.** For a connected reductive group `G` over a
number field, multiplication is an isomorphism of topological groups from the product of the
norm-one subgroup and the split component to `G(𝔸_K)`. -/
def normOneProdSplitComponentEquiv :
    normOne K H × splitComponent H ≃ₜ* AdelicPoints (𝓞 K) K H :=
  (ContinuousMulEquiv.kerProdOfRightInverseOfCommute (splitComponentProj hH)
    (ContinuousMonoidHom.subgroupSubtype (splitComponent H))
    (fun a ↦ by rw [ContinuousMonoidHom.subgroupSubtype_apply, splitComponentProj_coe])
    (fun x y ↦ by
      rw [ContinuousMonoidHom.subgroupSubtype_apply]
      exact (Subgroup.mem_center_iff.1 (splitComponent_le_center H y.property) x).symm)
    fun _ ↦ (splitComponentProj_eq_one_iff hH).symm).symm

/-- The decomposition `G(𝔸_K)^1 × A_G(ℝ)^0 ≃ₜ* G(𝔸_K)` is multiplication. -/
@[simp]
theorem normOneProdSplitComponentEquiv_apply (x : normOne K H × splitComponent H) :
    normOneProdSplitComponentEquiv hH x = x.1 * x.2 := by
  rw [normOneProdSplitComponentEquiv, ContinuousMulEquiv.kerProdOfRightInverseOfCommute_symm_apply,
    ContinuousMonoidHom.subgroupSubtype_apply]

/-- The component of `x` in the split component is the value of the section at `H_G(x)`. -/
@[simp]
theorem coe_normOneProdSplitComponentEquiv_symm_apply_snd (x : AdelicPoints (𝓞 K) K H) :
    (((normOneProdSplitComponentEquiv hH).symm x).2 : AdelicPoints (𝓞 K) K H) =
      splitComponentSection hH (harishChandra K H x) := by
  rw [normOneProdSplitComponentEquiv, ContinuousMulEquiv.symm_symm,
    ContinuousMulEquiv.kerProdOfRightInverseOfCommute_apply_snd, coe_splitComponentProj_apply]

/-- The norm-one component of `x` is `x` times the inverse of the value of the section at
`H_G(x)`. -/
@[simp]
theorem coe_normOneProdSplitComponentEquiv_symm_apply_fst (x : AdelicPoints (𝓞 K) K H) :
    (((normOneProdSplitComponentEquiv hH).symm x).1 : AdelicPoints (𝓞 K) K H) =
      x * (splitComponentSection hH (harishChandra K H x))⁻¹ := by
  rw [normOneProdSplitComponentEquiv, ContinuousMulEquiv.symm_symm,
    ContinuousMulEquiv.coe_kerProdOfRightInverseOfCommute_apply_fst,
    ContinuousMonoidHom.subgroupSubtype_apply, coe_splitComponentProj_apply]

end TauCeti.AdelicPoints
