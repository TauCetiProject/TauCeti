/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePlacesFinite
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction
import TauCeti.NumberTheory.NumberField.InfinitePlace.Tower
import TauCeti.Topology.Algebra.Group.Subgroup.MaximalCompact

/-!
# Restriction of scalars at the infinite places

Let `E / F` be an extension of number fields and let `G = Spec H` be an affine group scheme over
`E`. At an infinite place `v` of `F` the `F_v`-points of `Res_{E/F} G` are the product
`∏_{w ∣ v} G(E_w)`, by `TauCeti.Algebra.WeilRestriction.infiniteLocalPointsContinuousMulEquiv`.
This file takes all the infinite places together, in the form
`∏_{v ∣ ∞} (Res_{E/F} G)(F_v) ≃ₜ* ∏_{w ∣ ∞} G(E_w)`, and compares it with the isomorphism
`(Res_{E/F} G)(𝔸_F) ≃ₜ* G(𝔸_E)` in the coordinates `∏_{w ∣ ∞} G(E_w) × G(𝔸_E^f)`, in which
automorphic forms are written. The rational points correspond.

A family of subgroups `U_w ≤ G(E_w)`, indexed by the infinite places of `E`, gives the family of
subgroups `∏_{w ∣ v} U_w` of `(Res_{E/F} G)(F_v)`. Maximal compact subgroups give maximal compact
subgroups, and every family of maximal compact subgroups for `Res_{E/F} G` arises in this way.

## Main definitions

* `TauCeti.Algebra.WeilRestriction.infinitePlacesContinuousMulEquiv`: the isomorphism
  `∏_{v ∣ ∞} (Res_{E/F} G)(F_v) ≃ₜ* ∏_{w ∣ ∞} G(E_w)`.
* `TauCeti.Algebra.WeilRestriction.infiniteLocalLevel`: the subgroup `∏_{w ∣ v} U_w` of
  `(Res_{E/F} G)(F_v)`, the counterpart of `TauCeti.Algebra.WeilRestriction.localLevel`.

## Main results

* `TauCeti.Algebra.WeilRestriction.mem_rationalSubgroupOfInfinitePlacesFinite_weilRestriction_iff`:
  the rational points correspond.
* `TauCeti.Algebra.WeilRestriction.maximal_isCompact_infiniteLocalLevel_iff`: the subgroup
  `∏_{w ∣ v} U_w` is a maximal compact subgroup exactly when every `U_w` is one.
* `TauCeti.Algebra.WeilRestriction.infiniteLocalLevel_injective`: the subgroups `∏_{w ∣ v} U_w`, for
  all `v`, determine the `U_w`.
* `TauCeti.Algebra.WeilRestriction.exists_eq_infiniteLocalLevel`: every family of maximal compact
  subgroups for `Res_{E/F} G` comes from one for `G`.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Example 2.4, p. 3.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.1, p. 194.
-/

public noncomputable section

open IsDedekindDomain NumberField TauCeti.AdelicPoints
open scoped TauCeti.PointTopology

namespace TauCeti.Algebra.WeilRestriction

section Points

variable (F E H : Type*) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CommRing H] [Bialgebra E H]

/-- **Restriction of scalars at the infinite places**: the isomorphism of topological monoids
`∏_{v ∣ ∞} (Res_{E/F} G)(F_v) ≃ₜ* ∏_{w ∣ ∞} G(E_w)`, for a commutative `E`-bialgebra `H` and
`G = Spec H`. It is an isomorphism of topological groups when `H` is a Hopf algebra. -/
def infinitePlacesContinuousMulEquiv :
    (∀ v, InfiniteLocalPoints F (WeilRestriction F E H) v) ≃ₜ* ∀ w, InfiniteLocalPoints E H w :=
  (AdelicPoints.infinitePointsContinuousMulEquiv F (WeilRestriction F E H)).symm.trans <|
    (infinitePointsContinuousMulEquiv F E H).trans
      (AdelicPoints.infinitePointsContinuousMulEquiv E H)

variable {F E H}

/-- At `w ∣ v` the component of `infinitePlacesContinuousMulEquiv` is that of the local
decomposition `(Res_{E/F} G)(F_v) ≃ₜ* ∏_{w ∣ v} G(E_w)`. -/
theorem infinitePlacesContinuousMulEquiv_apply_of_liesOver
    (x : ∀ v, InfiniteLocalPoints F (WeilRestriction F E H) v) (v : InfinitePlace F)
    (w : {w : InfinitePlace E // w.LiesOver v}) :
    infinitePlacesContinuousMulEquiv F E H x w.val =
      infiniteLocalPointsContinuousMulEquiv F E H v (x v) w := by
  rw [infinitePlacesContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.trans_apply, AdelicPoints.infinitePointsContinuousMulEquiv_apply,
    ← infiniteLocalPointsContinuousMulEquiv_infiniteLocalProjection,
    infiniteLocalProjection_infinitePointsContinuousMulEquiv_symm]

/-- The component of `infinitePlacesContinuousMulEquiv` at a place `w` of `E` is that of the local
decomposition at the place of `F` below `w`. -/
@[simp]
theorem infinitePlacesContinuousMulEquiv_apply
    (x : ∀ v, InfiniteLocalPoints F (WeilRestriction F E H) v) (w : InfinitePlace E) :
    infinitePlacesContinuousMulEquiv F E H x w =
      infiniteLocalPointsContinuousMulEquiv F E H (w.comap (algebraMap F E)) (x _)
        ⟨w, inferInstance⟩ :=
  infinitePlacesContinuousMulEquiv_apply_of_liesOver x _ ⟨w, inferInstance⟩

/-- The component at `v` of the inverse of `infinitePlacesContinuousMulEquiv` assembles the
components at the places `w ∣ v`. -/
@[simp]
theorem infinitePlacesContinuousMulEquiv_symm_apply
    (y : ∀ w, InfiniteLocalPoints E H w) (v : InfinitePlace F) :
    (infinitePlacesContinuousMulEquiv F E H).symm y v =
      (infiniteLocalPointsContinuousMulEquiv F E H v).symm fun w ↦ y w.val := by
  rw [ContinuousMulEquiv.eq_symm_apply]
  funext w
  rw [← infinitePlacesContinuousMulEquiv_apply_of_liesOver, ContinuousMulEquiv.apply_symm_apply]

/-- **Naturality in morphisms of coordinate bialgebras** `φ : H₁ →ₐc[E] H₂`. -/
theorem infinitePlacesContinuousMulEquiv_mapDomain_mapBialgHom {H₁ H₂ : Type*} [CommRing H₁]
    [CommRing H₂] [Bialgebra E H₁] [Bialgebra E H₂] (φ : H₁ →ₐc[E] H₂)
    (x : ∀ v, InfiniteLocalPoints F (WeilRestriction F E H₂) v) (w : InfinitePlace E) :
    infinitePlacesContinuousMulEquiv F E H₁
        (fun v ↦ BialgHom.mapDomain (mapBialgHom F E φ) (x v)) w =
      BialgHom.mapDomain φ (infinitePlacesContinuousMulEquiv F E H₂ x w) := by
  rw [infinitePlacesContinuousMulEquiv_apply, infinitePlacesContinuousMulEquiv_apply,
    infiniteLocalPointsContinuousMulEquiv_mapDomain_mapBialgHom]

/-- **The adelic isomorphism in product coordinates.** In the coordinates
`∏_{w ∣ ∞} G(E_w) × G(𝔸_E^f)`, the isomorphism `(Res_{E/F} G)(𝔸_F) ≃ₜ* G(𝔸_E)` is the product of
`infinitePlacesContinuousMulEquiv` and `finiteAdelicPointsContinuousMulEquiv`. -/
theorem infinitePlacesFiniteContinuousMulEquiv_adelicPointsContinuousMulEquiv
    (x : AdelicPoints (𝓞 F) F (WeilRestriction F E H)) :
    infinitePlacesFiniteContinuousMulEquiv (𝓞 E) E H (adelicPointsContinuousMulEquiv F E H x) =
      (infinitePlacesContinuousMulEquiv F E H
          (infinitePlacesFiniteContinuousMulEquiv (𝓞 F) F (WeilRestriction F E H) x).1,
        finiteAdelicPointsContinuousMulEquiv F E H
          (infinitePlacesFiniteContinuousMulEquiv (𝓞 F) F (WeilRestriction F E H) x).2) := by
  refine Prod.ext (funext fun w ↦ ?_) ?_
  · dsimp only
    rw [infinitePlacesContinuousMulEquiv_apply, infinitePlacesFiniteContinuousMulEquiv_apply_fst,
      infinitePlacesFiniteContinuousMulEquiv_apply_fst,
      infiniteLocalPointsContinuousMulEquiv_infinitePlaceProjection]
  · rw [infinitePlacesFiniteContinuousMulEquiv_apply_snd,
      infinitePlacesFiniteContinuousMulEquiv_apply_snd,
      finiteAdelicPointsContinuousMulEquiv_finiteProjection]

end Points

variable {F E H : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [CommRing H] [HopfAlgebra E H]

/-- **The rational points correspond.** A point of `Res_{E/F} G` in product coordinates is rational
over `F` if and only if the corresponding point of `G` is rational over `E`. -/
theorem mem_rationalSubgroupOfInfinitePlacesFinite_weilRestriction_iff
    {g : (∀ v, InfiniteLocalPoints F (WeilRestriction F E H) v) ×
      FiniteAdelicPoints (𝓞 F) F (WeilRestriction F E H)} :
    (infinitePlacesContinuousMulEquiv F E H g.1, finiteAdelicPointsContinuousMulEquiv F E H g.2) ∈
        rationalSubgroupOfInfinitePlacesFinite (𝓞 E) E H ↔
      g ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 F) F (WeilRestriction F E H) := by
  obtain ⟨x, rfl⟩ := (infinitePlacesFiniteContinuousMulEquiv (𝓞 F) F _).surjective g
  rw [← infinitePlacesFiniteContinuousMulEquiv_adelicPointsContinuousMulEquiv]
  simp only [← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite,
    (EquivLike.injective _).mem_set_image, Set.mem_range,
    (basePointsMulEquiv F E H).surjective.exists, ← adelicPointsContinuousMulEquiv_diagonal,
    EmbeddingLike.apply_eq_iff_eq]

/-! ### Subgroups at the infinite places -/

variable {U V : ∀ w, Subgroup (InfiniteLocalPoints E H w)} {v : InfinitePlace F}

variable (F U v) in
/-- The subgroup `∏_{w ∣ v} U_w` of `(Res_{E/F} G)(F_v) = ∏_{w ∣ v} G(E_w)`, for a family of
subgroups `U_w ≤ G(E_w)` indexed by the infinite places of `E`. -/
def infiniteLocalLevel : Subgroup (InfiniteLocalPoints F (WeilRestriction F E H) v) :=
  (Subgroup.pi Set.univ fun w : {w : InfinitePlace E // w.LiesOver v} ↦ U w.val).comap
    (infiniteLocalPointsContinuousMulEquiv F E H v).toMulEquiv.toMonoidHom

/-- A point of `(Res_{E/F} G)(F_v)` is in `infiniteLocalLevel F U v` when its component at every
`w ∣ v` is in `U w`. -/
@[simp]
theorem mem_infiniteLocalLevel {x : InfiniteLocalPoints F (WeilRestriction F E H) v} :
    x ∈ infiniteLocalLevel F U v ↔
      ∀ w, infiniteLocalPointsContinuousMulEquiv F E H v x w ∈ U w.val := by
  simp [infiniteLocalLevel, Subgroup.mem_pi]

/-- The image of `infiniteLocalLevel F U v` in `∏_{w ∣ v} G(E_w)` is `∏_{w ∣ v} U w`. -/
theorem map_infiniteLocalLevel :
    (infiniteLocalLevel F U v).map
        (infiniteLocalPointsContinuousMulEquiv F E H v).toMulEquiv.toMonoidHom =
      Subgroup.pi Set.univ fun w ↦ U w.val :=
  Subgroup.map_comap_eq_self_of_surjective
    (infiniteLocalPointsContinuousMulEquiv F E H v).surjective _

/-- One has `∏_{w ∣ v} U_w ≤ ∏_{w ∣ v} V_w` exactly when `U_w ≤ V_w` for every `w ∣ v`. -/
theorem infiniteLocalLevel_le_iff :
    infiniteLocalLevel F U v ≤ infiniteLocalLevel F V v ↔
      ∀ w : InfinitePlace E, w.LiesOver v → U w ≤ V w := by
  classical
  refine ⟨fun h w hw x hx ↦ ?_, fun h x hx ↦ mem_infiniteLocalLevel.2 fun w ↦
    h w.val w.property (mem_infiniteLocalLevel.1 hx w)⟩
  -- test the inclusion on the point with component `x` at `w` and `1` at the other places
  let y := (infiniteLocalPointsContinuousMulEquiv F E H v).symm (Pi.mulSingle ⟨w, hw⟩ x)
  have hy : y ∈ infiniteLocalLevel F U v := by
    rw [infiniteLocalLevel, Subgroup.mem_comap]
    simpa [y] using hx
  simpa [y] using mem_infiniteLocalLevel.1 (h hy) ⟨w, hw⟩

/-- `infiniteLocalLevel F U v` determines, and depends only on, the subgroups `U w` with
`w ∣ v`. -/
theorem infiniteLocalLevel_eq_iff :
    infiniteLocalLevel F U v = infiniteLocalLevel F V v ↔
      ∀ w : InfinitePlace E, w.LiesOver v → U w = V w := by
  simp only [le_antisymm_iff, infiniteLocalLevel_le_iff, forall_and]

/-- `infiniteLocalLevel F U v` is monotone in the family `U`. -/
@[gcongr]
theorem infiniteLocalLevel_mono (h : ∀ w, U w ≤ V w) :
    infiniteLocalLevel F U v ≤ infiniteLocalLevel F V v :=
  infiniteLocalLevel_le_iff.2 fun w _ ↦ h w

variable (F E H) in
/-- The subgroups `∏_{w ∣ v} U_w`, for all infinite places `v` of `F` together, determine the
family `U`. In particular the family in `exists_eq_infiniteLocalLevel` is unique. -/
theorem infiniteLocalLevel_injective :
    Function.Injective (infiniteLocalLevel F : (∀ w, Subgroup (InfiniteLocalPoints E H w)) →
      ∀ v, Subgroup (InfiniteLocalPoints F (WeilRestriction F E H) v)) :=
  fun _ _ h ↦ funext fun w ↦
    infiniteLocalLevel_eq_iff.1 (congrFun h (w.comap (algebraMap F E))) w inferInstance

/-- **Naturality of `infiniteLocalLevel`.** Let `φ : H →ₐc[E] H'` correspond to `f : G' → G`. The
family of the preimages of the `U_w` under `f` gives the preimage of `∏_{w ∣ v} U_w` under
`Res_{E/F} f`. -/
theorem infiniteLocalLevel_comap_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra E H']
    (φ : H →ₐc[E] H') :
    infiniteLocalLevel F (fun w ↦ (U w).comap
        (BialgHom.mapDomain φ : InfiniteLocalPoints E H' w →* InfiniteLocalPoints E H w)) v =
      (infiniteLocalLevel F U v).comap (BialgHom.mapDomain (mapBialgHom F E φ)) := by
  ext x
  simp only [mem_infiniteLocalLevel, Subgroup.mem_comap,
    infiniteLocalPointsContinuousMulEquiv_mapDomain_mapBialgHom]

/-- **Transitivity of `infiniteLocalLevel`** in a tower `F ⊆ E ⊆ L` of number fields: under
`Res_{L/F} G = Res_{E/F} (Res_{L/E} G)`, the product of the `U_u` over the places `u ∣ v` of `L` is
the product over the places `w ∣ v` of `E` of the products over `u ∣ w`. -/
theorem comap_compBialgEquiv_infiniteLocalLevel {L A : Type*} [Field L] [NumberField L]
    [Algebra E L] [Algebra F L] [IsScalarTower F E L] [CommRing A] [HopfAlgebra L A]
    (U : ∀ u, Subgroup (InfiniteLocalPoints L A u)) :
    (infiniteLocalLevel F (infiniteLocalLevel E U) v).comap
        (BialgHom.mapDomain (compBialgEquiv F E L A).toBialgHom) = infiniteLocalLevel F U v := by
  ext x
  simp only [Subgroup.mem_comap, mem_infiniteLocalLevel,
    infiniteLocalPointsContinuousMulEquiv_mapDomain_compBialgEquiv]
  refine ⟨fun h u ↦ ?_, fun h w u ↦ h ⟨u.val, _⟩⟩
  obtain ⟨⟨w, u⟩, rfl⟩ := (InfinitePlace.liesOverTowerEquiv (L := E) v).surjective u
  rw [Subtype.ext (a2 := ⟨u.val, _⟩) (InfinitePlace.liesOverTowerEquiv_apply v ⟨w, u⟩)]
  exact h w u

/-- The isomorphism `∏_{v ∣ ∞} (Res_{E/F} G)(F_v) ≃ₜ* ∏_{w ∣ ∞} G(E_w)` identifies
`∏_v ∏_{w ∣ v} U_w` with `∏_w U_w`. -/
theorem forall_mem_infiniteLocalLevel_iff
    {x : ∀ v, InfiniteLocalPoints F (WeilRestriction F E H) v} :
    (∀ v, x v ∈ infiniteLocalLevel F U v) ↔
      ∀ w, infinitePlacesContinuousMulEquiv F E H x w ∈ U w := by
  simp only [mem_infiniteLocalLevel, ← infinitePlacesContinuousMulEquiv_apply_of_liesOver]
  exact ⟨fun h w ↦ h (w.comap (algebraMap F E)) ⟨w, inferInstance⟩, fun h v w ↦ h w.val⟩

/-- The subgroup `∏_{w ∣ v} U_w` is a maximal compact subgroup of `(Res_{E/F} G)(F_v)` if and only
if `U_w` is a maximal compact subgroup of `G(E_w)` for every `w ∣ v`. -/
theorem maximal_isCompact_infiniteLocalLevel_iff :
    Maximal (fun K : Subgroup (InfiniteLocalPoints F (WeilRestriction F E H) v) ↦
        IsCompact (K : Set (InfiniteLocalPoints F (WeilRestriction F E H) v)))
        (infiniteLocalLevel F U v) ↔
      ∀ w : InfinitePlace E, w.LiesOver v →
        Maximal (fun K : Subgroup (InfiniteLocalPoints E H w) ↦
          IsCompact (K : Set (InfiniteLocalPoints E H w))) (U w) := by
  refine (Subgroup.maximal_isCompact_comap_iff
    (infiniteLocalPointsContinuousMulEquiv F E H v)).trans ?_
  rw [Subgroup.maximal_isCompact_pi_iff, Subtype.forall]

/-- **Every family of maximal compact subgroups for `Res_{E/F} G` comes from `G`**: a maximal
compact subgroup of `(Res_{E/F} G)(F_v)` is the product over `w ∣ v` of maximal compact subgroups of
`G(E_w)`. -/
theorem exists_eq_infiniteLocalLevel
    {K : ∀ v, Subgroup (InfiniteLocalPoints F (WeilRestriction F E H) v)}
    (hK : ∀ v, Maximal (fun K : Subgroup (InfiniteLocalPoints F (WeilRestriction F E H) v) ↦
      IsCompact (K : Set (InfiniteLocalPoints F (WeilRestriction F E H) v))) (K v)) :
    ∃ U : ∀ w, Subgroup (InfiniteLocalPoints E H w),
      (∀ w, Maximal (fun K : Subgroup (InfiniteLocalPoints E H w) ↦
        IsCompact (K : Set (InfiniteLocalPoints E H w))) (U w)) ∧ infiniteLocalLevel F U = K := by
  have h (v : InfinitePlace F) : ∃ P : ∀ w : {w : InfinitePlace E // w.LiesOver v},
      Subgroup (InfiniteLocalPoints E H w.val), (∀ w, Maximal (fun K : Subgroup
        (InfiniteLocalPoints E H w.val) ↦ IsCompact (K : Set (InfiniteLocalPoints E H w.val)))
          (P w)) ∧ ∀ x, x ∈ K v ↔ ∀ w, infiniteLocalPointsContinuousMulEquiv F E H v x w ∈ P w := by
    let e := infiniteLocalPointsContinuousMulEquiv F E H v
    obtain ⟨P, hP, hKP⟩ := Subgroup.maximal_isCompact_iff_exists_eq_pi.1
      ((Subgroup.maximal_isCompact_comap_iff e.symm).2 (hK v))
    refine ⟨P, hP, fun x ↦ ?_⟩
    have hx : e x ∈ (K v).comap (e.symm : _ →* _) ↔ x ∈ K v := by simp
    rw [← hx, hKP]
    simp [Subgroup.mem_pi, e]
  choose P hP hKP using h
  refine ⟨fun w ↦ P (w.comap (algebraMap F E)) ⟨w, inferInstance⟩, fun w ↦ hP _ _, ?_⟩
  ext v x
  rw [mem_infiniteLocalLevel, hKP]
  refine forall_congr' fun ⟨w, hw⟩ ↦ ?_
  -- once `v` is replaced by the place below `w`, the two sides are the same membership
  obtain rfl : w.comap (algebraMap F E) = v := InfinitePlace.LiesOver.comap_eq w v
  rfl

end TauCeti.Algebra.WeilRestriction
