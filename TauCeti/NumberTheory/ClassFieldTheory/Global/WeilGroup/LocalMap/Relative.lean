/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IntermediateField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ShafarevichWeil.Class
import TauCeti.GroupTheory.Coset.Transport
import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
import TauCeti.RingTheory.Norm.Equiv
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# The local Weil maps from the Weil group of a completion

Let `L/K` be a finite Galois extension of number fields, `v` a finite place of `K`, `w` a place of
`L` above `v`, and `κ : L_w → (K_v)ˢ` an embedding over `K_v`. The theorem of Shafarevich and Weil
identifies `W_{K_v} / closure [W_{L_w}, W_{L_w}]` with the relative Weil group `W_{L_w/K_v}`. The
composite of `W_{K_v} → W_{L_w/K_v}` with a local Weil map `W_{L_w/K_v} → W_{L/K}` is a homomorphism
`φ : W_{K_v} → W_{L/K}`. This file characterizes these homomorphisms and studies how they depend on
`L`, `w` and `κ`.

The predicate `IsLocalWeilMap κ φ` says that `φ` sends an element of `W_{L_w}` that represents the
Artin symbol of `x ∈ L_wˣ` to the class in `C_L` of the idele with component `x` at `w` and `1`
elsewhere. Such a `φ` exists, it is unique up to conjugation by `C_L`, it is continuous, and it lies
over the restriction `W_{K_v} → Gal(L_w/K_v) → Gal(L/K)`. The Artin maps are normalized
arithmetically: uniformizers correspond to arithmetic Frobenius lifts.

## The compatibility with class field theory and with the transition maps

If `g ∈ W_{K_v}` represents the Artin symbol of `x ∈ K_vˣ`, then the image of `φ g` under
`W_{L/K} → C_K` is the class of the idele with component `x` at `v` and `1` elsewhere
(`IsLocalWeilMap.relativeGlobalWeilToIdeleClass_apply`). For the proof compare transfers. The
transfer of `g` to `L_wˣ` is `x`, and the transfer of `φ g` to `C_L` is the product of the
conjugates of the class of `x` at `w` by representatives of `Gal(L/K)` modulo the decomposition
group.

For a tower `K ⊆ L ⊆ M` the composite of a local Weil map to `W_{M/K}` with the transition map
`W_{M/K} → W_{L/K}` is a local Weil map (`IsLocalWeilMap.transition`). Here one has to know its
values on `W_{L_w}`, and not only on the smaller group `W_{M_u}`. The restriction to `W_{L_w}` is a
local Weil map to `W_{M/L}`, on which the transition map is the reciprocity map `W_{M/L} → C_L`, so
the first compatibility for the extension `M/L` gives these values.

## Frobenius elements

The images in `W_{L/K}` of the elements of degree one of `W_{K_v}`, under the local Weil maps at all
places of `L` above `v`, are the *Frobenius elements at `v`*. They form a set that is stable under
conjugation. The degree is normalized arithmetically, so the image in `Gal(L/K)` of a Frobenius
element that comes from `w` is an arithmetic Frobenius at `w`.

For an intermediate field `E` we describe the elements `r` of `W_{L/E}` whose image in `W_{L/K}` is
`φ g` for some `g ∈ W_{K_v}`. If `u` is the place of `E` below `w`, then the image of `r` in `C_E`
is the class of an idele concentrated at `u`, and the degree of `g` is the residue degree of `u`
times the valuation of its component. This holds without any assumption on ramification.

## Main definitions

* `TauCeti.ClassFieldTheory.IsLocalWeilMap κ φ`: the homomorphism `φ : W_{K_v} → W_{L/K}` is a local
  Weil map for the embedding `κ`.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilFrobeniusSet K L v`: the Frobenius elements at `v`.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`, except for those of `AlgHom`, such as
`AlgHom.exists_isLocalWeilMap`:

* `isLocalWeilMap_iff_exists`: the local Weil maps are the homomorphisms that factor through a
  homomorphism of extensions on `W_{K_v} / closure [W_{L_w}, W_{L_w}]`.
* `AlgHom.exists_isLocalWeilMap`, `IsLocalWeilMap.exists_eq_conj`: existence, and uniqueness up to
  conjugation by `C_L`.
* `IsLocalWeilMap.of_forall_algebraMap_eq`: only the restriction of `κ` to `L` matters.
* `IsLocalWeilMap.rightHom_apply`, `IsLocalWeilMap.continuous`, `IsLocalWeilMap.ker_eq`: the image
  in `Gal(L/K)`, continuity, and the kernel.
* `IsLocalWeilMap.relativeGlobalWeilToIdeleClass_apply`: compatibility with the map to `C_K`.
* `IsLocalWeilMap.transition`, `IsLocalWeilMap.algHom_transition`: compatibility with the transition
  maps.
* `IsLocalWeilMap.conj`: conjugation by `e ∈ W_{L/K}` changes the place `w` and the embedding `κ` by
  the image of `e` in `Gal(L/K)`.
* `IsLocalWeilMap.isArithFrobAt_rightHom`: the images of Frobenius elements in `Gal(L/K)`.
* `AlgHom.relativeGlobalWeilTransition_mem_relativeGlobalWeilFrobeniusSet`: the transition maps send
  Frobenius elements to Frobenius elements.
* `IsLocalWeilMap.exists_relativeGlobalWeilToIdeleClass_eq`: the idele classes of the elements of
  `W_{L/E}` whose image in `W_{L/K}` comes from `W_{K_v}`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields TauCeti.GroupExtension
open scoped AdicCompletionExtension AdeleGaloisAction Pointwise

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
  [w.asIdeal.LiesOver v.asIdeal]
  {κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)}

/-! ### Definition, existence and uniqueness -/

/-- Let `w` be a place of `L` above the finite place `v` of `K`, and let `κ` be an embedding of
`L_w` in the separable closure of `K_v`. A homomorphism `φ : W_{K_v} → W_{L/K}` is a **local Weil
map** for `κ` if it sends every element of `W_{L_w}` that represents the Artin symbol of `x ∈ L_wˣ`
to the class in `C_L` of the idele with component `x` at `w` and `1` elsewhere. -/
def IsLocalWeilMap
    (κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K))
    (φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L) : Prop :=
  ∀ (t : WeilGroup (w.adicCompletion L)) (x : (w.adicCompletion L)ˣ),
    (t : TopologicalAbelianization (WeilGroup (w.adicCompletion L))) =
        weilArtinMap (w.adicCompletion L) x →
      φ (weilTransfer (v.adicCompletion K) (w.adicCompletion L) κ t) =
        (relativeGlobalWeilExtension K L).inl (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w x)

/-- The defining property of `IsLocalWeilMap`. -/
theorem isLocalWeilMap_iff {φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L} :
    IsLocalWeilMap κ φ ↔ ∀ (t : WeilGroup (w.adicCompletion L)) (x : (w.adicCompletion L)ˣ),
      (t : TopologicalAbelianization (WeilGroup (w.adicCompletion L))) =
          weilArtinMap (w.adicCompletion L) x →
        φ (weilTransfer (v.adicCompletion K) (w.adicCompletion L) κ t) =
          (relativeGlobalWeilExtension K L).inl (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w x) :=
  Iff.rfl

/-- The local Weil maps for `κ` are the homomorphisms that factor through
`W_{K_v} / closure [W_{L_w}, W_{L_w}]`, by a homomorphism that is `L_wˣ → C_L` on the kernels of the
two extensions. -/
theorem isLocalWeilMap_iff_exists
    {φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L} :
    IsLocalWeilMap κ φ ↔
      ∃ ψ : WeilQuotient (v.adicCompletion K) (w.adicCompletion L) κ →* RelativeGlobalWeilGroup K L,
        (∀ g : WeilGroup (v.adicCompletion K), ψ g = φ g) ∧
          ∀ x, ψ ((weilQuotientExtension _ _ κ).inl x) =
            (relativeGlobalWeilExtension K L).inl
              (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w x) := by
  constructor
  · intro h
    have hker : weilCommutatorSubgroup (v.adicCompletion K) (w.adicCompletion L) κ ≤ φ.ker := by
      rw [← map_weilTransfer_topologicalClosure_commutator, Subgroup.map_le_iff_le_comap]
      intro t ht
      rw [Subgroup.mem_comap, MonoidHom.mem_ker,
        h t 1 (((QuotientGroup.eq_one_iff t).2 ht).trans (map_one _).symm), map_one, map_one]
    refine ⟨QuotientGroup.lift _ φ hker, fun g ↦ QuotientGroup.lift_mk _ _ _, fun x ↦ ?_⟩
    obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (weilArtinMap (w.adicCompletion L) x)
    rw [weilQuotientExtension_inl_eq_mk κ ht, QuotientGroup.lift_mk, h t x ht]
  · rintro ⟨ψ, hψ, hinl⟩ t x ht
    rw [← hψ, ← weilQuotientExtension_inl_eq_mk κ ht, hinl]

variable (κ) in
/-- **Existence of local Weil maps**, for every embedding `κ`. -/
theorem _root_.AlgHom.exists_isLocalWeilMap :
    ∃ φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L, IsLocalWeilMap κ φ := by
  obtain ⟨e⟩ := nonempty_equiv_weilQuotientExtension_relativeLocalWeilExtension κ
  let ψ : WeilQuotient _ _ κ →* RelativeGlobalWeilGroup K L :=
    (relativeLocalWeilMap K L v w).comp (e : _ →* _)
  refine ⟨ψ.comp (QuotientGroup.mk' _), isLocalWeilMap_iff_exists.2 ⟨ψ, fun g ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [MonoidHom.comp_apply ψ, QuotientGroup.mk'_apply]
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, e.map_inl, relativeLocalWeilMap_inl]

namespace IsLocalWeilMap

variable {φ φ' : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L}

/-- Up to conjugation by `C_L`, a local Weil map is the composite of `W_{K_v} → W_{L_w/K_v}` with
the local Weil map `relativeLocalWeilMap K L v w`. The first map depends on the choice of an
equivalence `e` of extensions. -/
theorem exists_eq_conj_relativeLocalWeilMap (h : IsLocalWeilMap κ φ)
    (e : (weilQuotientExtension (v.adicCompletion K) (w.adicCompletion L) κ).Equiv
      (relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L))) :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ g : WeilGroup (v.adicCompletion K), φ g =
      (relativeGlobalWeilExtension K L).inl c * relativeLocalWeilMap K L v w (e g) *
        ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  obtain ⟨ψ, hψ, hinl⟩ := isLocalWeilMap_iff_exists.1 h
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 <|
    isKerConj_relativeLocalWeilMap_of_forall_apply_inl_eq K L v w
      (ψ.comp (e : _ ≃* _).symm.toMonoidHom) fun b ↦ by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.coe_symm, e.symm.coe_toMulEquiv,
          e.symm.map_inl, hinl]
  refine ⟨c, fun g ↦ ?_⟩
  rw [← hc, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← e.coe_toMulEquiv,
    MulEquiv.symm_apply_apply, hψ]

/-- **A local Weil map lies over the restriction of Galois groups**: the image of `φ g` in
`Gal(L/K)` is the restriction to `L` of the image of `g` in `Gal(L_w/K_v)`. -/
theorem rightHom_apply (h : IsLocalWeilMap κ φ) (g : WeilGroup (v.adicCompletion K)) :
    (relativeGlobalWeilExtension K L).rightHom (φ g) =
      (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
        (weilRestrict (v.adicCompletion K) (w.adicCompletion L) κ g) := by
  obtain ⟨e⟩ := nonempty_equiv_weilQuotientExtension_relativeLocalWeilExtension κ
  obtain ⟨c, hc⟩ := h.exists_eq_conj_relativeLocalWeilMap e
  rw [hc, map_mul, map_mul, map_inv, GroupExtension.rightHom_inl, one_mul, inv_one, mul_one,
    rightHom_relativeLocalWeilMap, e.rightHom_map, weilQuotientExtension_rightHom_mk]

/-- In the separable closure of `K_v`, the image of `φ g` in `Gal(L/K)` acts on `L` as `g`. -/
private theorem apply_algebraMap_rightHom (h : IsLocalWeilMap κ φ)
    (g : WeilGroup (v.adicCompletion K)) (x : L) :
    κ (algebraMap L _ ((relativeGlobalWeilExtension K L).rightHom (φ g) x)) =
      absoluteGaloisGroupRestrictEquiv _ (weilToAbsolute _ g) (κ (algebraMap L _ x)) := by
  rw [h.rightHom_apply, MonoidHom.comp_apply, AlgEquiv.restrictScalarsHom_apply,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_commutes,
    AlgEquiv.restrictScalars_apply, weilRestrict_commutes]

/-- **Local Weil maps are unique up to conjugation by `C_L`.** -/
theorem exists_eq_conj (h : IsLocalWeilMap κ φ) (h' : IsLocalWeilMap κ φ') :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ g, φ' g =
      (relativeGlobalWeilExtension K L).inl c * φ g *
        ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  obtain ⟨e⟩ := nonempty_equiv_weilQuotientExtension_relativeLocalWeilExtension κ
  obtain ⟨c, hc⟩ := h.exists_eq_conj_relativeLocalWeilMap e
  obtain ⟨c', hc'⟩ := h'.exists_eq_conj_relativeLocalWeilMap e
  refine ⟨c' * c⁻¹, fun g ↦ ?_⟩
  rw [hc, hc', map_mul, map_inv]
  group

/-- A homomorphism that is conjugate to a local Weil map by an element of `C_L` is a local Weil map
for the same embedding. For the conjugation by other elements of `W_{L/K}` see
`IsLocalWeilMap.conj`. -/
theorem of_eq_conj (h : IsLocalWeilMap κ φ) {c : IdeleClassGroup (𝓞 L) L}
    (hc : ∀ g, φ' g = (relativeGlobalWeilExtension K L).inl c * φ g *
      ((relativeGlobalWeilExtension K L).inl c)⁻¹) :
    IsLocalWeilMap κ φ' := fun t x ht ↦ by
  rw [hc, h t x ht, ← map_mul, ← map_inv, ← map_mul]
  exact congrArg _ (mul_inv_cancel_comm (G := IdeleClassGroup (𝓞 L) L) c _)

/-- A local Weil map depends on the place `w` and the embedding `κ` only through the restriction of
`κ` to `L`: it is a local Weil map for every embedding of a completion that agrees with `κ` on
`L`. -/
theorem of_forall_algebraMap_eq (h : IsLocalWeilMap κ φ) {w' : HeightOneSpectrum (𝓞 L)}
    [w'.asIdeal.LiesOver v.asIdeal]
    {κ' : w'.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)}
    (hκ : ∀ x : L, κ (algebraMap L _ x) = κ' (algebraMap L _ x)) : IsLocalWeilMap κ' φ := by
  obtain ⟨rfl, hκ'⟩ := exists_eq_of_forall_algHom_adicCompletion_algebraMap_eq hκ
  obtain rfl : κ = κ' := AlgHom.ext hκ'
  exact h

/-- **Local Weil maps are continuous.** -/
theorem continuous (h : IsLocalWeilMap κ φ) : Continuous φ := by
  obtain ⟨ψ, hψ, hinl⟩ := isLocalWeilMap_iff_exists.1 h
  -- `L_wˣ` is an open subgroup of the quotient of `W_{K_v}`, and `L_wˣ → C_L` is continuous.
  have : Continuous ψ := by
    refine (ψ.continuous_iff_continuous_comp_of_isOpenEmbedding
      (isOpenEmbedding_weilQuotientExtension_inl κ)).2 ?_
    exact ((isOpenEmbedding_inl_relativeGlobalWeilExtension K L).continuous.comp
      (IdeleClassGroup.continuous_ofAdicCompletion (𝓞 L) L w)).congr fun x ↦ (hinl x).symm
  exact (this.comp QuotientGroup.continuous_mk).congr hψ

/-- The kernel of a local Weil map `W_{K_v} → W_{L/K}` is the closed commutator subgroup of
`W_{L_w}`. -/
theorem ker_eq (h : IsLocalWeilMap κ φ) :
    φ.ker = weilCommutatorSubgroup (v.adicCompletion K) (w.adicCompletion L) κ := by
  obtain ⟨e⟩ := nonempty_equiv_weilQuotientExtension_relativeLocalWeilExtension κ
  obtain ⟨c, hc⟩ := h.exists_eq_conj_relativeLocalWeilMap e
  ext g
  rw [MonoidHom.mem_ker, hc, conj_eq_one_iff,
    map_eq_one_iff _ (relativeLocalWeilMap_injective K L v w), ← QuotientGroup.eq_one_iff]
  exact map_eq_one_iff e (EquivLike.injective e)

/-! ### Compatibility with the map to the idele class group -/

/-- **Local-global compatibility of the reciprocity maps.** If `g ∈ W_{K_v}` represents the Artin
symbol of `x ∈ K_vˣ`, then the image of `φ g` under `W_{L/K} → C_K` is the class of the idele with
component `x` at `v` and `1` elsewhere. -/
theorem relativeGlobalWeilToIdeleClass_apply (h : IsLocalWeilMap κ φ)
    {g : WeilGroup (v.adicCompletion K)} {x : (v.adicCompletion K)ˣ}
    (hg : (g : TopologicalAbelianization (WeilGroup (v.adicCompletion K))) = weilArtinMap _ x) :
    relativeGlobalWeilToIdeleClass K L (φ g) = IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x := by
  obtain ⟨ψ, hψ, hinl⟩ := isLocalWeilMap_iff_exists.1 h
  let p : Gal(w.adicCompletion L/v.adicCompletion K) →* Gal(L/K) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
  let H := MulAction.stabilizer Gal(L/K) w.asIdeal
  have := Fintype.ofFinite (Gal(L/K) ⧸ H)
  have hq : Function.Bijective fun q : Gal(L/K) ⧸ H ↦ (q.out : Gal(L/K) ⧸ H) := by simp
  -- Both sides are determined by their images in `C_L`, and these are products over the cosets of
  -- the decomposition group: on the left by the formula for the transfer in `W_{L/K}`.
  apply ideleClassExtension_injective K L
  rw [ideleClassExtension_relativeGlobalWeilToIdeleClass, ← hψ,
    ideleClassExtension_ofAdicCompletion_eq_prod_smul v w hq]
  refine (GroupExtension.InducesAction.transfer_apply_eq_prod_smul (M := IdeleClassGroup (𝓞 L) L)
    (inducesAction_relativeGlobalWeilExtension K L) (S₁ := weilQuotientExtension _ _ κ) (p := p)
    (l := IdeleClassGroup.ofAdicCompletion (𝓞 L) L w)
    (MonoidHom.ext hinl) (MonoidHom.ext fun y ↦ ?_) ((MonoidHom.bijective_mul_iff_bijective_mk
      (HeightOneSpectrum.restrictNormalHom_comp_restrictScalarsHom_injective v w)
      (HeightOneSpectrum.range_restrictNormalHom_comp_restrictScalarsHom v w)).2 hq) _).trans ?_
  · obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective y
    rw [MonoidHom.comp_apply, hψ, h.rightHom_apply, MonoidHom.comp_apply p,
      weilQuotientExtension_rightHom_mk]
  · rw [transfer_weilQuotientExtension_mk κ hg,
      HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra, RingHom.toMonoidHom_eq_coe]

end IsLocalWeilMap

/-! ### Compatibility with the transition maps -/

section Tower

variable {M : Type} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
  {u : HeightOneSpectrum (𝓞 M)} [u.asIdeal.LiesOver v.asIdeal]
  {κ : u.adicCompletion M →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)}
  {φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K M}

namespace IsLocalWeilMap

omit [IsGalois K L] in
/-- A local Weil map `W_{K_v} → W_{M/K}` sends `W_{L_w}` to elements with image in `Gal(M/L)`. -/
private theorem rightHom_apply_weilTransfer_mem_range [Algebra L M] [IsScalarTower K L M]
    [u.asIdeal.LiesOver w.asIdeal] (h : IsLocalWeilMap κ φ) (t : WeilGroup (w.adicCompletion L)) :
    (relativeGlobalWeilExtension K M).rightHom (φ (weilTransfer _ _
      (κ.comp (IsScalarTower.toAlgHom _ (w.adicCompletion L) _)) t)) ∈
        (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)).range := by
  rw [range_restrictScalarsHom_eq_embeddingSubgroup, mem_embeddingSubgroup_iff]
  refine fun x ↦ (algebraMap M (u.adicCompletion M)).injective (κ.injective ?_)
  -- In the separable closure of `K_v`, the image of `t` fixes the image of `L_w`.
  have ht := (mem_range_absoluteGaloisGroupExtend_iff _ _ _).1
    ⟨_, (weilToAbsolute_weilTransfer (κ.comp (IsScalarTower.toAlgHom _ (w.adicCompletion L) _))
      t).symm⟩
  have hx := (mem_galoisSubgroup_iff _ _ _).1 ht (algebraMap L _ x)
  rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    HeightOneSpectrum.algebraMap_adicCompletionExtension_algebraMap] at hx
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h.apply_algebraMap_rightHom, hx]

omit [IsGalois K L] in
/-- **Restriction of a local Weil map to the Weil group of an intermediate completion.** Let
`K ⊆ L ⊆ M` and `u ∣ w ∣ v`, where `L/K` need not be normal. The restriction to `W_{L_w}` of a local
Weil map `W_{K_v} → W_{M/K}` has its image in `W_{M/L}`, and it is a local Weil map to `W_{M/L}` for
a suitable embedding of `M_u` in the separable closure of `L_w`. -/
theorem exists_relativeGlobalWeilInclusion_eq [Algebra L M] [IsScalarTower K L M]
    [u.asIdeal.LiesOver w.asIdeal] [IsGalois L M] (h : IsLocalWeilMap κ φ) :
    ∃ (j : u.adicCompletion M →ₐ[w.adicCompletion L] SeparableClosure (w.adicCompletion L))
      (φ' : WeilGroup (w.adicCompletion L) →* RelativeGlobalWeilGroup L M), IsLocalWeilMap j φ' ∧
      ∀ t, relativeGlobalWeilInclusion K L M (φ' t) =
        φ (weilTransfer _ _ (κ.comp (IsScalarTower.toAlgHom _ (w.adicCompletion L) _)) t) := by
  obtain ⟨j, e, he, hj⟩ := exists_forall_weilTransfer_eq_weilTransfer_weilTransfer
    (L := w.adicCompletion L) κ
  obtain ⟨φ', hφ', -⟩ := existsUnique_relativeGlobalWeilInclusion_comp_eq K L M
    (φ.comp (weilTransfer _ _ (κ.comp (IsScalarTower.toAlgHom _ (w.adicCompletion L) _))))
    h.rightHom_apply_weilTransfer_mem_range
  refine ⟨j, φ', fun s x hs ↦ relativeGlobalWeilInclusion_injective K L M ?_,
    DFunLike.congr_fun hφ'⟩
  refine (DFunLike.congr_fun hφ' _).trans ?_
  rw [MonoidHom.comp_apply, ← hj, h _ x ((he s).trans hs), relativeGlobalWeilInclusion_inl]

/-- **Local Weil maps are compatible with the transition maps.** For `K ⊆ L ⊆ M`, let `φ` be a local
Weil map `W_{K_v} → W_{M/K}` for the embedding `κ` of a completion of `M`, and let `κ'` be an
embedding of a completion of `L` that agrees with `κ` on `L`. The composite of `φ` with the
transition map `W_{M/K} → W_{L/K}` is a local Weil map for `κ'`. -/
theorem transition [Algebra L M] [IsScalarTower K L M]
    {κ' : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)}
    (h : IsLocalWeilMap κ φ)
    (hκ : ∀ x : L, κ' (algebraMap L _ x) = κ (algebraMap M _ (algebraMap L M x))) :
    IsLocalWeilMap κ' ((relativeGlobalWeilTransition K L M : _ →* _).comp φ) := by
  -- We may assume that `w` is the place `w₀` below `u`, and that `κ'` is the restriction of `κ` to
  -- `L_{w₀}`.
  let w₀ := u.under (𝓞 L)
  have : u.asIdeal.LiesOver w₀.asIdeal := inferInstance
  have : w₀.asIdeal.LiesOver v.asIdeal := .tower_bot u.asIdeal w₀.asIdeal v.asIdeal
  refine of_forall_algebraMap_eq
    (κ := κ.comp (IsScalarTower.toAlgHom _ (w₀.adicCompletion L) _)) ?_ fun x ↦ by
      rw [hκ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        HeightOneSpectrum.algebraMap_adicCompletionExtension_algebraMap]
  have : IsGalois L M := .tower_top_of_isGalois K L M
  -- On `W_{L_{w₀}}` the composite is the reciprocity map of `W_{M/L}` after a local Weil map.
  obtain ⟨j, φ', hφ', hincl⟩ := h.exists_relativeGlobalWeilInclusion_eq (w := w₀)
  intro t x ht
  rw [MonoidHom.comp_apply, ← hincl, ← hφ'.relativeGlobalWeilToIdeleClass_apply ht]
  exact relativeGlobalWeilTransition_relativeGlobalWeilInclusion M (φ' t)

/-- **Local Weil maps are compatible with the transition maps**, for a `K`-embedding `j : L → M`.
This is `IsLocalWeilMap.transition` without an algebra structure on `M` over `L`. -/
theorem algHom_transition
    {κ' : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)}
    (h : IsLocalWeilMap κ φ) (j : L →ₐ[K] M)
    (hκ : ∀ x : L, κ' (algebraMap L _ x) = κ (algebraMap M _ (j x))) :
    IsLocalWeilMap κ' ((j.relativeGlobalWeilTransition : _ →* _).comp φ) := by
  let := j.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algHom j
  -- The algebra map of this structure is `j` by definition.
  have hj : IsScalarTower.toAlgHom K L M = j := AlgHom.ext fun _ ↦ rfl
  rw [← hj, AlgHom.relativeGlobalWeilTransition_toAlgHom]
  exact h.transition hκ

end IsLocalWeilMap

end Tower

/-! ### Change of the place -/

/-- **Conjugation of local Weil maps by `W_{L/K}`.** Let `φ` be a local Weil map for an embedding
`κ` of `L_w`, and let `e ∈ W_{L/K}` have the image `σ` in `Gal(L/K)`. The conjugate of `φ` by `e` is
a local Weil map for every embedding `κ'` of a completion `L_{w'}` with `κ' ∘ σ = κ` on `L`. -/
theorem IsLocalWeilMap.conj {w' : HeightOneSpectrum (𝓞 L)} [w'.asIdeal.LiesOver v.asIdeal]
    {κ' : w'.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)}
    {φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L} (h : IsLocalWeilMap κ φ)
    (e : RelativeGlobalWeilGroup K L)
    (hκ : ∀ x : L, κ' (algebraMap L _ ((relativeGlobalWeilExtension K L).rightHom e x)) =
      κ (algebraMap L _ x)) :
    IsLocalWeilMap κ' ((MulAut.conj e).toMonoidHom.comp φ) := by
  set σ := (relativeGlobalWeilExtension K L).rightHom e with hσ
  have hw₁ : (σ • w).asIdeal = σ • w.asIdeal := HeightOneSpectrum.asIdeal_smul σ w
  have : (σ • w).asIdeal.LiesOver v.asIdeal := hw₁ ▸ inferInstance
  let f := HeightOneSpectrum.completionCongr v σ hw₁
  -- We may assume that `w' = σ • w`, and that `κ'` is `κ` after the inverse of the isomorphism
  -- `L_w ≃ L_{σ w}` that extends `σ`.
  refine IsLocalWeilMap.of_forall_algebraMap_eq (κ := κ.comp f.symm.toAlgHom) ?_ fun x ↦ by
    obtain ⟨x, rfl⟩ := σ.surjective x
    rw [hκ, AlgHom.comp_apply, ← HeightOneSpectrum.completionCongr_algebraMap (v := v) σ hw₁ x]
    simp [f]
  -- Regard `L_{σ w}` as an extension of degree one of `L_w` along `f`.
  let := f.toRingHom.toAlgebra
  have hf (y : w.adicCompletion L) : algebraMap _ ((σ • w).adicCompletion L) y = f y :=
    DFunLike.congr_fun (RingHom.algebraMap_toAlgebra f.toRingHom) y
  have : IsScalarTower (v.adicCompletion K) (w.adicCompletion L) ((σ • w).adicCompletion L) :=
    .of_algHom f.toAlgHom
  intro t x ht
  obtain ⟨s, hs, hs'⟩ := exists_weilTransfer_eq_and_mk_eq_weilArtinMap_normUnits
    (L := w.adicCompletion L) (κ.comp f.symm.toAlgHom) ht
  have hκf : (κ.comp f.symm.toAlgHom).comp (IsScalarTower.toAlgHom (v.adicCompletion K)
      (w.adicCompletion L) ((σ • w).adicCompletion L)) = κ :=
    AlgHom.ext fun y ↦ by simp [hf]
  -- The norm along the isomorphism `f` is its inverse.
  have hN (z : (σ • w).adicCompletion L) : f (Algebra.norm (w.adicCompletion L) z) = z := by
    let g : w.adicCompletion L ≃ₐ[w.adicCompletion L] (σ • w).adicCompletion L :=
      .ofCommutes f.toRingEquiv hf
    have hg (y : w.adicCompletion L) : f y = g y :=
      (AlgEquiv.ofCommutes_apply f.toRingEquiv hf y).symm
    rw [hg, g.symm.norm_eq_apply, g.apply_symm_apply]
  rw [hκf] at hs
  rw [MonoidHom.comp_apply, ← hs, h s _ hs', MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    ← GroupExtension.inl_conjAct_comm,
    GroupExtension.inducesAction_iff.1 (inducesAction_relativeGlobalWeilExtension K L), ← hσ,
    IdeleClassGroup.smul_ofAdicCompletion σ
      (HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul σ hw₁)]
  refine congrArg _ (congrArg _ (Units.ext (Eq.trans ?_ (hN x))))
  rw [HeightOneSpectrum.completionCongr_apply_eq_adicCompletionCongr, ← Algebra.coe_normUnits]
  simp

/-- **Conjugates of a local Weil map.** Let `φ` be a local Weil map for an embedding of `L_w`, and
let `w'` be the image of the place `w` under the image of `e ∈ W_{L/K}` in `Gal(L/K)`. The conjugate
of `φ` by `e` is a local Weil map for some embedding of `L_{w'}`. -/
theorem IsLocalWeilMap.exists_conj {w' : HeightOneSpectrum (𝓞 L)} [w'.asIdeal.LiesOver v.asIdeal]
    (h : IsLocalWeilMap κ φ) (e : RelativeGlobalWeilGroup K L)
    (hw' : w'.asIdeal = (relativeGlobalWeilExtension K L).rightHom e • w.asIdeal) :
    ∃ κ' : w'.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K),
      IsLocalWeilMap κ' ((MulAut.conj e).toMonoidHom.comp φ) :=
  ⟨κ.comp (HeightOneSpectrum.completionCongr v _ hw').symm.toAlgHom, h.conj e fun x ↦ by
    rw [AlgHom.comp_apply, ← HeightOneSpectrum.completionCongr_algebraMap (v := v) _ hw' x]
    simp⟩

/-! ### Frobenius elements -/

section Frobenius

variable {φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L}

/-- **Elements of degree one map to arithmetic Frobenius elements.** A local Weil map for an
embedding of `L_w` sends an element of degree one of `W_{K_v}` to an element of `W_{L/K}` whose
image in `Gal(L/K)` is an arithmetic Frobenius at `w`. The place `w` may be ramified over `K`. -/
theorem IsLocalWeilMap.isArithFrobAt_rightHom (h : IsLocalWeilMap κ φ)
    {g : WeilGroup (v.adicCompletion K)} (hg : weilDegree (v.adicCompletion K) g = .ofAdd 1) :
    IsArithFrobAt (𝓞 K) ((relativeGlobalWeilExtension K L).rightHom (φ g)) w.asIdeal := by
  obtain ⟨σ, hσ⟩ := HeightOneSpectrum.decompositionHom_surjective v w (weilRestrict _ _ κ g)
  rw [h.rightHom_apply, ← hσ,
    HeightOneSpectrum.restrictNormalHom_restrictScalarsHom_decompositionHom,
    HeightOneSpectrum.isArithFrobAt_iff_decompositionHom_smul_residueField_eq_pow v w, hσ]
  exact weilRestrict_smul_residueField_eq_pow κ hg

variable (K L v) in
/-- **The Frobenius elements at `v` of the relative Weil group `W_{L/K}`**: the images of the
elements of degree one of the Weil group of `K_v` under the local Weil maps, for all places `w` of
`L` above `v` and all embeddings of `L_w` in the separable closure of `K_v`. -/
def relativeGlobalWeilFrobeniusSet : Set (RelativeGlobalWeilGroup K L) :=
  {r | ∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver v.asIdeal)
    (κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K))
    (φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L)
    (g : WeilGroup (v.adicCompletion K)),
      IsLocalWeilMap κ φ ∧ weilDegree (v.adicCompletion K) g = .ofAdd 1 ∧ φ g = r}

/-- The definition of the Frobenius elements at `v`. -/
theorem mem_relativeGlobalWeilFrobeniusSet_iff {r : RelativeGlobalWeilGroup K L} :
    r ∈ relativeGlobalWeilFrobeniusSet K L v ↔
      ∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver v.asIdeal)
        (κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K))
        (φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L)
        (g : WeilGroup (v.adicCompletion K)),
          IsLocalWeilMap κ φ ∧ weilDegree (v.adicCompletion K) g = .ofAdd 1 ∧ φ g = r :=
  .rfl

/-- A local Weil map sends the elements of degree one to Frobenius elements. -/
theorem IsLocalWeilMap.apply_mem_relativeGlobalWeilFrobeniusSet (h : IsLocalWeilMap κ φ)
    {g : WeilGroup (v.adicCompletion K)} (hg : weilDegree (v.adicCompletion K) g = .ofAdd 1) :
    φ g ∈ relativeGlobalWeilFrobeniusSet K L v :=
  ⟨w, inferInstance, κ, φ, g, h, hg, rfl⟩

/-- The image in `Gal(L/K)` of a Frobenius element at `v` is an arithmetic Frobenius at some place of
`L` above `v`. -/
theorem exists_isArithFrobAt_rightHom_of_mem_relativeGlobalWeilFrobeniusSet
    {r : RelativeGlobalWeilGroup K L} (hr : r ∈ relativeGlobalWeilFrobeniusSet K L v) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal ∧
      IsArithFrobAt (𝓞 K) ((relativeGlobalWeilExtension K L).rightHom r) w.asIdeal := by
  obtain ⟨w, hw, κ, φ, g, h, hg, rfl⟩ := hr
  exact ⟨w, hw, h.isArithFrobAt_rightHom hg⟩

/-- The transition map `W_{M/K} → W_{L/K}` of a `K`-embedding `j : L → M` sends Frobenius elements
at `v` to Frobenius elements at `v`. -/
theorem _root_.AlgHom.relativeGlobalWeilTransition_mem_relativeGlobalWeilFrobeniusSet {M : Type}
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (j : L →ₐ[K] M)
    {r : RelativeGlobalWeilGroup K M} (hr : r ∈ relativeGlobalWeilFrobeniusSet K M v) :
    j.relativeGlobalWeilTransition r ∈ relativeGlobalWeilFrobeniusSet K L v := by
  obtain ⟨u, _, κ, φ, g, h, hg, rfl⟩ := hr
  obtain ⟨w, _, κ', hκ'⟩ := exists_algHom_adicCompletion_eq L v
    (((κ.restrictScalars K).comp (IsScalarTower.toAlgHom K M _)).comp j)
  exact (h.algHom_transition j fun x ↦ (hκ' x).symm).apply_mem_relativeGlobalWeilFrobeniusSet hg

variable (K L v) in
/-- There are Frobenius elements at every finite place. -/
theorem nonempty_relativeGlobalWeilFrobeniusSet :
    (relativeGlobalWeilFrobeniusSet K L v).Nonempty := by
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  have : w.asIdeal.LiesOver v.asIdeal := hw ▸ inferInstance
  let κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K) :=
    have := finite_of_valuativeExtension (v.adicCompletion K) (w.adicCompletion L)
    IsSepClosed.lift
  obtain ⟨φ, hφ⟩ := κ.exists_isLocalWeilMap
  obtain ⟨g, hg⟩ := surjective_weilDegree (v.adicCompletion K) (.ofAdd 1)
  exact ⟨φ g, hφ.apply_mem_relativeGlobalWeilFrobeniusSet hg⟩

/-- The conjugates of a Frobenius element at `v` are Frobenius elements at `v`. -/
theorem conj_mem_relativeGlobalWeilFrobeniusSet {r : RelativeGlobalWeilGroup K L}
    (hr : r ∈ relativeGlobalWeilFrobeniusSet K L v) (e : RelativeGlobalWeilGroup K L) :
    e * r * e⁻¹ ∈ relativeGlobalWeilFrobeniusSet K L v := by
  obtain ⟨w, _, κ, φ, g, h, hg, rfl⟩ := hr
  have hw := HeightOneSpectrum.asIdeal_smul ((relativeGlobalWeilExtension K L).rightHom e) w
  have : ((relativeGlobalWeilExtension K L).rightHom e • w).asIdeal.LiesOver v.asIdeal :=
    hw ▸ inferInstance
  obtain ⟨κ', h'⟩ := h.exists_conj e hw
  generalize (relativeGlobalWeilExtension K L).rightHom e • w = w' at *
  exact ⟨w', this, κ', _, g, h', hg, rfl⟩

variable {E : Type} [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
  [IsGalois E L]

/-- **The idele classes of the elements of `W_{L/E}` in the image of `W_{K_v}`.** Let `w ∣ u ∣ v` be
places of `L`, `E` and `K`, and let `φ` be a local Weil map for an embedding of `L_w`. If `φ g` is
the image of `r ∈ W_{L/E}`, then the image of `r` in `C_E` is the class of the idele with some
component `x` at `u` and `1` elsewhere, and the degree of `g` is the valuation of `x` times the
residue degree of `u` over `K`. In the multiplicative notation for the degree this product is a
power. -/
theorem IsLocalWeilMap.exists_relativeGlobalWeilToIdeleClass_eq {u : HeightOneSpectrum (𝓞 E)}
    [w.asIdeal.LiesOver u.asIdeal] (h : IsLocalWeilMap κ φ) {g : WeilGroup (v.adicCompletion K)}
    {r : RelativeGlobalWeilGroup E L} (hr : relativeGlobalWeilInclusion K E L r = φ g) :
    ∃ x : (u.adicCompletion E)ˣ,
      relativeGlobalWeilToIdeleClass E L r = IdeleClassGroup.ofAdicCompletion (𝓞 E) E u x ∧
        normalizedValuation (u.adicCompletion E) x ^ u.asIdeal.inertiaDeg (𝓞 K) =
          weilDegree (v.adicCompletion K) g := by
  have : u.asIdeal.LiesOver v.asIdeal := .tower_bot w.asIdeal u.asIdeal v.asIdeal
  obtain ⟨j, φ', hφ', hincl⟩ := h.exists_relativeGlobalWeilInclusion_eq (w := u)
  set ι := κ.comp (IsScalarTower.toAlgHom _ (u.adicCompletion E) _)
  -- `g` fixes the image of `E`, and so that of `E_u`.
  obtain ⟨t, rfl⟩ : g ∈ (weilTransfer _ _ ι).range := by
    rw [range_weilTransfer, Subgroup.mem_comap, mem_range_absoluteGaloisGroupExtend_iff,
      mem_galoisSubgroup_iff]
    set τ := absoluteGaloisGroupRestrictEquiv _ (weilToAbsolute (v.adicCompletion K) g)
    have hE (y : E) : ((τ : _ →ₐ[v.adicCompletion K] _).comp ι) (algebraMap E _ y) =
        ι (algebraMap E _ y) := by
      -- The image of `g` in `Gal(L/K)` is that of `r`, which fixes `E`.
      have hy := h.apply_algebraMap_rightHom g (algebraMap E L y)
      rw [← hr, rightHom_relativeGlobalWeilInclusion, AlgEquiv.restrictScalars_apply,
        AlgEquiv.commutes] at hy
      simp only [ι, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        HeightOneSpectrum.algebraMap_adicCompletionExtension_algebraMap]
      exact hy.symm
    obtain ⟨_, h⟩ := exists_eq_of_forall_algHom_adicCompletion_algebraMap_eq hE
    simpa using h
  obtain ⟨x, hx⟩ := surjective_weilArtinMap (u.adicCompletion E) t
  refine ⟨x, ?_, ?_⟩
  · rw [← hφ'.relativeGlobalWeilToIdeleClass_apply hx.symm]
    exact congrArg _ (relativeGlobalWeilInclusion_injective K E L (hr.trans (hincl t).symm))
  · rw [weilDegree_weilTransfer, ← weilDegreeAbelianization_weilArtinMap, hx,
      weilDegreeAbelianization_mk, inertiaDegree_def,
      HeightOneSpectrum.finrank_residueField_adicCompletion]

end Frobenius

end TauCeti.ClassFieldTheory
