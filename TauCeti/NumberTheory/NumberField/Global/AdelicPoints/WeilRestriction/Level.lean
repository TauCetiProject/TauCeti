/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct.Independence
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Integral points and product levels under restriction of scalars

Let `E / F` be an extension of number fields and let `G = Spec H` be an affine group scheme over
`E`. At a finite place `v` of `F` the `F_v`-points of the Weil restriction `Res_{E/F} G` are the
product `∏_{w ∣ v} G(E_w)`, by `TauCeti.Algebra.WeilRestriction.localPointsContinuousMulEquiv`. A
family of subgroups `U_w ≤ G(E_w)`, indexed by the finite places of `E`, therefore gives the family
of subgroups `∏_{w ∣ v} U_w` of `(Res_{E/F} G)(F_v)`, indexed by the finite places of `F`. This file
defines that family, `TauCeti.Algebra.WeilRestriction.localLevel`, and compares it with the integral
points of models.

The main theorem says that if `𝓗` is a model of `Res_{E/F} G` over `𝒪_{F,S}` and `𝓖` is a model of
`G` over `𝒪_{E,T}`, with `S` and `T` finite, then `𝓗(𝒪_v) = ∏_{w ∣ v} 𝓖(𝒪_w)` for all but finitely
many `v`. The two models are arbitrary: `𝓗` is not assumed to be a Weil restriction of `𝓖`. The
proof is topological. Under `(Res_{E/F} G)(𝔸_F^f) ≃ₜ* G(𝔸_E^f)` the subgroup `∏_w 𝓖(𝒪_w)`
corresponds to `∏_v ∏_{w ∣ v} 𝓖(𝒪_w)`, which is thus compact and open, and two compact open
products of local subgroups have the same factors at all but finitely many places.

## Main definitions

* `TauCeti.Algebra.WeilRestriction.localLevel`: the subgroup `∏_{w ∣ v} U_w` of
  `(Res_{E/F} G)(F_v)`.

## Main results

* `TauCeti.Algebra.WeilRestriction.eventually_level_eq_localLevel`: at all but finitely many `v`,
  the integral points of a model of `Res_{E/F} G` are the products over `w ∣ v` of the integral
  points of a model of `G`.
* `TauCeti.Algebra.WeilRestriction.comap_productLevel`: the comparison of finite adelic points
  carries `∏_v ∏_{w ∣ v} U_w` to `∏_w U_w`.
* `TauCeti.Algebra.WeilRestriction.maximal_isCompact_localLevel`: if each `U_w` with `w ∣ v` is a
  maximal compact subgroup, then so is `∏_{w ∣ v} U_w`.
* `TauCeti.Algebra.WeilRestriction.localLevel_comap_mapDomain` and
  `TauCeti.Algebra.WeilRestriction.comap_compBialgEquiv_localLevel`: `localLevel` is natural in `G`
  and transitive in towers of number fields.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Examples 2.4 and 4.2, pp. 3, 9–10.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.4, p. 8.
-/

public noncomputable section

open IsDedekindDomain NumberField WithConv TauCeti.GlobalNumberFields Filter
open TauCeti.AdelicPoints TauCeti.IntegralModel
open scoped TensorProduct TauCeti.PointTopology

namespace TauCeti.Algebra.WeilRestriction

section Local

variable {F E H : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CommRing H] [HopfAlgebra E H]
  {U V : ∀ w, Subgroup (LocalPoints (𝓞 E) E H w)} {v : HeightOneSpectrum (𝓞 F)}

variable (F U v) in
/-- The subgroup `∏_{w ∣ v} U_w` of `(Res_{E/F} G)(F_v) = ∏_{w ∣ v} G(E_w)`, for a family of
subgroups `U_w ≤ G(E_w)` indexed by the finite places of `E`. -/
def localLevel : Subgroup (LocalPoints (𝓞 F) F (WeilRestriction F E H) v) :=
  (Subgroup.pi Set.univ fun w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal} ↦
    U w.val).comap (localPointsContinuousMulEquiv F E H v).toMulEquiv.toMonoidHom

/-- A point of `(Res_{E/F} G)(F_v)` is in `localLevel F U v` when its component at every `w ∣ v` is
in `U w`. -/
@[simp]
theorem mem_localLevel {x : LocalPoints (𝓞 F) F (WeilRestriction F E H) v} :
    x ∈ localLevel F U v ↔ ∀ w, localPointsContinuousMulEquiv F E H v x w ∈ U w.val := by
  simp [localLevel, Subgroup.mem_pi]

/-- The image of `localLevel F U v` in `∏_{w ∣ v} G(E_w)` is `∏_{w ∣ v} U w`. -/
theorem map_localLevel :
    (localLevel F U v).map (localPointsContinuousMulEquiv F E H v).toMulEquiv.toMonoidHom =
      Subgroup.pi Set.univ fun w ↦ U w.val :=
  Subgroup.map_comap_eq_self_of_surjective (localPointsContinuousMulEquiv F E H v).surjective _

/-- One has `∏_{w ∣ v} U_w ≤ ∏_{w ∣ v} V_w` exactly when `U_w ≤ V_w` for every `w ∣ v`. -/
theorem localLevel_le_iff :
    localLevel F U v ≤ localLevel F V v ↔
      ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal → U w ≤ V w := by
  classical
  refine ⟨fun h w hw g hg ↦ ?_, fun h x hx ↦ mem_localLevel.2 fun w ↦
    h w.val w.property (mem_localLevel.1 hx w)⟩
  -- Use the point whose component at `w` is `g` and whose other components are trivial.
  let x := (localPointsContinuousMulEquiv F E H v).symm (Function.update 1 ⟨w, hw⟩ g)
  have hx : x ∈ localLevel F U v := mem_localLevel.2 fun u ↦ by
    obtain rfl | hu := eq_or_ne u ⟨w, hw⟩
    · simpa [x] using hg
    · simp [x, hu, one_mem]
  simpa [x] using mem_localLevel.1 (h hx) ⟨w, hw⟩

/-- `localLevel F U v` determines, and depends only on, the subgroups `U w` with `w ∣ v`. -/
theorem localLevel_eq_iff :
    localLevel F U v = localLevel F V v ↔
      ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal → U w = V w := by
  simp only [le_antisymm_iff, localLevel_le_iff, forall_and]

/-- `localLevel F U v` is monotone in the family `U`. -/
@[gcongr]
theorem localLevel_mono (h : ∀ w, U w ≤ V w) : localLevel F U v ≤ localLevel F V v :=
  localLevel_le_iff.2 fun w _ ↦ h w

/-- If `U_w` is open for every `w ∣ v`, then `∏_{w ∣ v} U_w` is open. -/
theorem isOpen_localLevel (hU : ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal →
    IsOpen (U w : Set (LocalPoints (𝓞 E) E H w))) :
    IsOpen (localLevel F U v : Set (LocalPoints (𝓞 F) F (WeilRestriction F E H) v)) := by
  rw [localLevel, Subgroup.coe_comap, Subgroup.coe_pi]
  exact (isOpen_set_pi Set.finite_univ fun w _ ↦ hU w.val w.property).preimage
    (localPointsContinuousMulEquiv F E H v).continuous

/-- If `U_w` is compact for every `w ∣ v`, then `∏_{w ∣ v} U_w` is compact. -/
theorem isCompact_localLevel (hU : ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal →
    IsCompact (U w : Set (LocalPoints (𝓞 E) E H w))) :
    IsCompact (localLevel F U v : Set (LocalPoints (𝓞 F) F (WeilRestriction F E H) v)) := by
  rw [localLevel, Subgroup.coe_comap, Subgroup.coe_pi]
  exact (localPointsContinuousMulEquiv F E H v).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun w ↦ hU w.val w.property)

/-- If `U_w` is a maximal compact subgroup of `G(E_w)` for every `w ∣ v`, then `∏_{w ∣ v} U_w` is a
maximal compact subgroup of `(Res_{E/F} G)(F_v)`. -/
theorem maximal_isCompact_localLevel
    (hU : ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal →
      Maximal (fun K : Subgroup (LocalPoints (𝓞 E) E H w) ↦
        IsCompact (K : Set (LocalPoints (𝓞 E) E H w))) (U w)) :
    Maximal (fun K : Subgroup (LocalPoints (𝓞 F) F (WeilRestriction F E H) v) ↦
      IsCompact (K : Set (LocalPoints (𝓞 F) F (WeilRestriction F E H) v))) (localLevel F U v) :=
  Subgroup.maximal_isCompact_comap_of_isEmbedding
    (localPointsContinuousMulEquiv F E H v).toHomeomorph.isEmbedding
    (localPointsContinuousMulEquiv F E H v).surjective
    (Subgroup.maximal_isCompact_pi fun w ↦ hU w.val w.property)

/-- **Naturality of `localLevel`.** Let `φ : H →ₐc[E] H'` correspond to `f : G' → G`. The family of
preimages of the `U_w` under `f` gives the preimage of `∏_{w ∣ v} U_w` under `Res_{E/F} f`. -/
theorem localLevel_comap_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra E H']
    (φ : H →ₐc[E] H') :
    localLevel F (fun w ↦ (U w).comap
        (BialgHom.mapDomain φ : LocalPoints (𝓞 E) E H' w →* LocalPoints (𝓞 E) E H w)) v =
      (localLevel F U v).comap (BialgHom.mapDomain (mapBialgHom F E φ)) := by
  ext x
  simp only [mem_localLevel, Subgroup.mem_comap,
    localPointsContinuousMulEquiv_mapDomain_mapBialgHom]

/-- **Transitivity of `localLevel`** in a tower `F ⊆ E ⊆ L` of number fields: under
`Res_{L/F} G = Res_{E/F} (Res_{L/E} G)`, the product of the `U_u` over the places `u ∣ v` of `L` is
the product over the places `w ∣ v` of `E` of the products over `u ∣ w`. -/
theorem comap_compBialgEquiv_localLevel {L A : Type*} [Field L] [NumberField L] [Algebra E L]
    [Algebra F L] [IsScalarTower F E L] [CommRing A] [HopfAlgebra L A]
    (U : ∀ u, Subgroup (LocalPoints (𝓞 L) L A u)) :
    (localLevel F (localLevel E U) v).comap
        (BialgHom.mapDomain (compBialgEquiv F E L A).toBialgHom) = localLevel F U v := by
  ext x
  simp only [Subgroup.mem_comap, mem_localLevel,
    localPointsContinuousMulEquiv_mapDomain_compBialgEquiv]
  refine ⟨fun h u ↦ ?_, fun h w u ↦ h ⟨u.val, _⟩⟩
  have := u.property
  exact h ⟨u.val.under (𝓞 E), .tower_bot u.val.asIdeal _ v.asIdeal⟩ ⟨u.val, inferInstance⟩

/-- If `U_w = V_w` for all but finitely many `w`, then `∏_{w ∣ v} U_w = ∏_{w ∣ v} V_w` for all but
finitely many `v`. -/
theorem eventually_localLevel_eq (h : ∀ᶠ w in cofinite, U w = V w) :
    ∀ᶠ v in cofinite, localLevel F U v = localLevel F V v := by
  filter_upwards [((eventually_cofinite.1 h).image
    (HeightOneSpectrum.under (𝓞 F))).compl_mem_cofinite] with v hv
  exact localLevel_eq_iff.2 fun w hw ↦ by_contra fun hne ↦
    hv ⟨w, hne, HeightOneSpectrum.under_eq_iff_liesOver.2 hw⟩

end Local

section Global

universe u

variable {F E H : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CommRing H] [HopfAlgebra E H]

variable (F) in
/-- **Product levels under restriction of scalars.** The isomorphism
`(Res_{E/F} G)(𝔸_F^f) ≃ₜ* G(𝔸_E^f)` identifies `∏_v ∏_{w ∣ v} U_w` with `∏_w U_w`. -/
theorem comap_productLevel (U : ∀ w, Subgroup (LocalPoints (𝓞 E) E H w)) :
    (productLevel U).comap (finiteAdelicPointsContinuousMulEquiv F E H).toMulEquiv.toMonoidHom =
      productLevel (localLevel F U) := by
  ext x
  simp only [Subgroup.mem_comap, mem_productLevel, mem_localLevel,
    localPointsContinuousMulEquiv_finiteLocalProjection]
  exact ⟨fun h v w ↦ h w.val, fun h w ↦ h (w.under (𝓞 F)) ⟨w, inferInstance⟩⟩

variable {U : ∀ w, Subgroup (LocalPoints (𝓞 E) E H w)}

/-- `∏_v ∏_{w ∣ v} U_w` is open in `(Res_{E/F} G)(𝔸_F^f)` exactly when `∏_w U_w` is open in
`G(𝔸_E^f)`. -/
theorem isOpen_productLevel_localLevel_iff :
    IsOpen (productLevel (localLevel F U) :
        Set (FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H))) ↔
      IsOpen (productLevel U : Set (FiniteAdelicPoints (𝓞 E) E H)) := by
  rw [← comap_productLevel, Subgroup.coe_comap]
  exact (finiteAdelicPointsContinuousMulEquiv F E H).toHomeomorph.isOpen_preimage

/-- `∏_v ∏_{w ∣ v} U_w` is compact exactly when `∏_w U_w` is compact. -/
theorem isCompact_productLevel_localLevel_iff :
    IsCompact (productLevel (localLevel F U) :
        Set (FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H))) ↔
      IsCompact (productLevel U : Set (FiniteAdelicPoints (𝓞 E) E H)) := by
  rw [← comap_productLevel, Subgroup.coe_comap]
  exact (finiteAdelicPointsContinuousMulEquiv F E H).toHomeomorph.isCompact_preimage

/-- **Integral points under restriction of scalars.** Let `M` be a model of `Res_{E/F} G` over the
`S`-integers of `F` and `N` a model of `G` over the `T`-integers of `E`, with `S` and `T` finite.
For all but finitely many finite places `v` of `F`, the `𝒪_v`-points of `M` are the product over the
places `w ∣ v` of the `𝒪_w`-points of `N`, inside `(Res_{E/F} G)(F_v) = ∏_{w ∣ v} G(E_w)`.

The levels `M.level v` and `N.level w` are the groups of integral points when `v ∉ S` and `w ∉ T`,
which excludes only finitely many `v`. -/
theorem eventually_level_eq_localLevel {S : Set (HeightOneSpectrum (𝓞 F))}
    {T : Set (HeightOneSpectrum (𝓞 E))} (M : SIntegerModel (𝓞 F) F (WeilRestriction F E H) S)
    (N : SIntegerModel (𝓞 E) E H T) (hS : S.Finite) (hT : T.Finite) :
    ∀ᶠ v in cofinite, M.level v = localLevel F N.level v := by
  have : Algebra.FiniteType E H := N.finiteType
  -- Replacing `M` and `N` by other models changes each side at only finitely many places. Hence it
  -- suffices to treat models over the rings of integers, whose levels are compact at every place.
  obtain ⟨M₀⟩ := SIntegerModel.nonempty (R := 𝓞 F) (K := F) (H := WeilRestriction F E H) ∅
  obtain ⟨N₀⟩ := SIntegerModel.nonempty (R := 𝓞 E) (K := E) (H := H) ∅
  have h₀ : ∀ᶠ v in cofinite, M₀.level v = localLevel F N₀.level v :=
    eventually_eq_of_productLevel
      (M₀.isOpen_productLevel M₀.isOpen_level (.of_forall fun _ ↦ le_rfl))
      (M₀.isCompact_productLevel Set.finite_empty (fun v ↦ M₀.isCompact_level v (by simp))
        (.of_forall fun _ ↦ le_rfl))
      (isOpen_productLevel_localLevel_iff.2 <|
        N₀.isOpen_productLevel N₀.isOpen_level (.of_forall fun _ ↦ le_rfl))
      (isCompact_productLevel_localLevel_iff.2 <|
        N₀.isCompact_productLevel Set.finite_empty (fun w ↦ N₀.isCompact_level w (by simp))
          (.of_forall fun _ ↦ le_rfl))
  filter_upwards [M.eventually_level_eq M₀ hS Set.finite_empty, h₀,
    eventually_localLevel_eq (N.eventually_level_eq N₀ hT Set.finite_empty)] with v h₁ h₂ h₃
  rw [h₁, h₂, h₃]

end Global

end TauCeti.Algebra.WeilRestriction
