/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ArtinMap
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.OpenKerHom
public import Mathlib.Analysis.Normed.Ring.Lemmas

import TauCeti.NumberTheory.GaloisRepresentation.Unramified.Character.Restriction
import TauCeti.Topology.Algebra.Group.DenseExtension
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow.Extension

/-!
# Smooth characters of the Weil group and of the multiplicative group

Let `K` be a nonarchimedean local field and `A` a commutative group. A homomorphism
`ψ : W_K → A` with open kernel factors through `W_K^ab`, so the local Artin map
`TauCeti.ClassFieldTheory.weilArtinMap K : Kˣ → W_K^ab` pulls it back to a smooth character of
`Kˣ`, that is a homomorphism `Kˣ → A` with open kernel. This is the local Langlands correspondence
for `GL₁`, as a homomorphism `TauCeti.ClassFieldTheory.comapWeilArtinMap`.

Because the Artin map is surjective, the correspondence is injective, and its image consists of the
smooth characters which are trivial on the kernel of the Artin map
(`TauCeti.ClassFieldTheory.mem_range_comapWeilArtinMap_iff`). As the Artin map is injective
(`TauCeti.ClassFieldTheory.injective_weilArtinMap`), every smooth character of `Kˣ` occurs.

The normalization is that of `weilArtinMap`, for which a uniformizer corresponds to an element of
degree `1`, an arithmetic Frobenius lift. For the normalization by geometric Frobenius lifts,
replace `ψ` by `ψ⁻¹`.

Let `R` be a commutative normed ring whose norm is homogeneous under integer multiples, for instance
`ℂ`. A continuous character `χ : G_K → Rˣ` of the absolute Galois group has open kernel, so it
restricts to a smooth character of `W_K` of finite order, and `χ` is determined by this restriction
since `W_K` is dense in `G_K`. Conversely every smooth character `ψ : W_K → Rˣ` of finite order
extends to `G_K` (`TauCeti.ClassFieldTheory.mem_range_compWeilToAbsolute_iff`): it is trivial on
`U ∩ I_K` for some open normal subgroup `U` of `G_K`, hence on the elements of `W_K ∩ U` whose
degree is divisible by the order of `ψ` times the index of `U`, and these form the intersection of
`W_K` with an open normal subgroup of `G_K`. The attached character of `Kˣ` evaluates `χ` on Artin
symbols.

## Main definitions

* `TauCeti.ClassFieldTheory.comapWeilArtinMap`: the smooth character of `Kˣ` attached to a smooth
  character of `W_K`.
* `TauCeti.ClassFieldTheory.compWeilToAbsolute`: the restriction to `W_K` of a continuous character
  `G_K → Rˣ`, as a smooth character.

## Main results

* `TauCeti.ClassFieldTheory.comapWeilArtinMap_apply_of_mk_eq`: `comapWeilArtinMap ψ x = ψ w` if `w`
  represents the Artin symbol of `x`.
* `TauCeti.ClassFieldTheory.injective_comapWeilArtinMap`,
  `TauCeti.ClassFieldTheory.mem_range_comapWeilArtinMap_iff`: `ψ` is determined by its character of
  `Kˣ`, and which characters occur.
* `TauCeti.ClassFieldTheory.isOfFinOrder_comapWeilArtinMap_apply`: the values on units of `𝒪[K]`
  have finite order.
* `TauCeti.ClassFieldTheory.injective_compWeilToAbsolute`,
  `TauCeti.ClassFieldTheory.mem_range_compWeilToAbsolute_iff`: a continuous character `G_K → Rˣ` is
  determined by its restriction to `W_K`, and the restrictions are the smooth characters `W_K → Rˣ`
  of finite order.
* `TauCeti.ClassFieldTheory.exists_mem_openKerHom_comp_weilToAbsolute_eq`: a smooth character of
  `W_K` of finite order, with values in any commutative group, extends to `G_K`.
* `TauCeti.ClassFieldTheory.comapWeilArtinMap_compWeilToAbsolute_apply`: the character of `Kˣ`
  attached to the restriction of `χ` evaluates `χ` on the local Artin symbol.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4 and §2.2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {A : Type*} [CommGroup A]

/-- **The smooth character of `Kˣ` attached to a smooth character of `W_K`**: the composite of the
local Artin map `Kˣ → W_K^ab` with the factorization of `ψ` through `W_K^ab`. -/
def comapWeilArtinMap : openKerHom (WeilGroup K) A →* openKerHom Kˣ A where
  toFun ψ := ⟨(openKerHom.lift ψ).comp (weilArtinMap K), mem_openKerHom.mpr <|
    (openKerHom.isOpen_ker_lift ψ).preimage (continuous_weilArtinMap K)⟩
  map_one' := by ext; simp
  map_mul' ψ ψ' := by ext; simp

theorem comapWeilArtinMap_apply (ψ : openKerHom (WeilGroup K) A) (x : Kˣ) :
    (comapWeilArtinMap ψ).val x = openKerHom.lift ψ (weilArtinMap K x) :=
  (rfl)

/-- The character `comapWeilArtinMap ψ` takes at `x` the value of `ψ` at any element of the Weil
group representing the Artin symbol of `x`. -/
theorem comapWeilArtinMap_apply_of_mk_eq (ψ : openKerHom (WeilGroup K) A) {x : Kˣ} {w : WeilGroup K}
    (h : (w : TopologicalAbelianization (WeilGroup K)) = weilArtinMap K x) :
    (comapWeilArtinMap ψ).val x = ψ.val w := by
  rw [comapWeilArtinMap_apply, ← h, openKerHom.lift_mk]

/-- Every value `comapWeilArtinMap ψ x` is the value of `ψ` at an element of the Weil group whose
degree is the normalized valuation of `x`. -/
theorem exists_weilDegree_eq_and_comapWeilArtinMap_apply_eq (ψ : openKerHom (WeilGroup K) A)
    (x : Kˣ) :
    ∃ w : WeilGroup K, weilDegree K w = normalizedValuation K x ∧
      (comapWeilArtinMap ψ).val x = ψ.val w := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap K x)
  refine ⟨w, ?_, comapWeilArtinMap_apply_of_mk_eq ψ hw⟩
  rw [← weilDegreeAbelianization_mk, hw, weilDegreeAbelianization_weilArtinMap]

/-- A smooth character of the Weil group is determined by the attached character of `Kˣ`, because
the Artin map onto `W_K^ab` is surjective. -/
theorem injective_comapWeilArtinMap :
    Function.Injective (comapWeilArtinMap : openKerHom (WeilGroup K) A →* openKerHom Kˣ A) := by
  intro ψ ψ' h
  ext w
  obtain ⟨x, hx⟩ := surjective_weilArtinMap K w
  rw [← comapWeilArtinMap_apply_of_mk_eq ψ hx.symm, h, comapWeilArtinMap_apply_of_mk_eq ψ' hx.symm]

/-- A smooth character of `Kˣ` comes from a smooth character of the Weil group exactly when it is
trivial on the kernel of the Artin map. -/
theorem mem_range_comapWeilArtinMap_iff {χ : openKerHom Kˣ A} :
    χ ∈ (comapWeilArtinMap (K := K) (A := A)).range ↔ (weilArtinMap K).ker ≤ χ.val.ker := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [comapWeilArtinMap_apply, hx, map_one]
  · let χ' : TopologicalAbelianization (WeilGroup K) →* A :=
      (weilArtinMap K).liftOfSurjective (surjective_weilArtinMap K) ⟨χ.val, h⟩
    have hχ' : χ'.comp (weilArtinMap K) = χ.val :=
      (weilArtinMap K).liftOfRightInverse_comp _ _ ⟨χ.val, h⟩
    -- The kernel of `χ'` is the image of that of `χ`, and the Artin map is open.
    have hopen : IsOpen (χ'.ker : Set (TopologicalAbelianization (WeilGroup K))) := by
      rw [← Subgroup.map_comap_eq_self_of_surjective (surjective_weilArtinMap K) χ'.ker,
        MonoidHom.comap_ker, hχ', Subgroup.coe_map]
      exact isOpenMap_weilArtinMap K _ (mem_openKerHom.mp χ.property)
    refine ⟨⟨χ'.comp (QuotientGroup.mk' _),
      mem_openKerHom.mpr (hopen.preimage continuous_quot_mk)⟩, ?_⟩
    ext x
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap K x)
    rw [comapWeilArtinMap_apply_of_mk_eq _ hw, ← hχ', MonoidHom.comp_apply, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply, hw]

/-- A smooth character of `Kˣ` attached to a character of the Weil group takes values of finite
order on the units of the ring of integers. -/
theorem isOfFinOrder_comapWeilArtinMap_apply (ψ : openKerHom (WeilGroup K) A) {u : Kˣ}
    (hu : normalizedValuation K u = 1) : IsOfFinOrder ((comapWeilArtinMap ψ).val u) := by
  obtain ⟨w, hw, h⟩ := exists_weilDegree_eq_and_comapWeilArtinMap_apply_eq ψ u
  exact h ▸ isOfFinOrder_apply_of_weilDegree_eq_one (mem_openKerHom.mp ψ.property) (hw.trans hu)

/-! ### Characters of the absolute Galois group -/

variable {R : Type*} [NormedCommRing R] [NormSMulClass ℤ R]

variable (K) in
/-- **Restriction of Galois characters to the Weil group.** Let `R` be a commutative
normed ring whose norm is homogeneous under integer multiples, for instance `ℂ`. A continuous
character `G_K → Rˣ` has open kernel, so its composite with the inclusion `W_K → G_K` is a smooth
character of `W_K`. -/
def compWeilToAbsolute :
    (Field.absoluteGaloisGroup K →ₜ* Rˣ) →* openKerHom (WeilGroup K) Rˣ where
  toFun χ := ⟨(χ : Field.absoluteGaloisGroup K →* Rˣ).comp (weilToAbsolute K),
    mem_openKerHom.mpr <| χ.isOpen_ker_of_compactSpace_of_totallyDisconnectedSpace.preimage
      (continuous_weilToAbsolute K)⟩
  map_one' := by ext; simp
  map_mul' χ χ' := by ext; simp

/-- The restriction of `χ` to the Weil group evaluates `χ` on the image in the absolute Galois
group. -/
@[simp]
theorem compWeilToAbsolute_apply (χ : Field.absoluteGaloisGroup K →ₜ* Rˣ) (w : WeilGroup K) :
    (compWeilToAbsolute K χ).val w = χ (weilToAbsolute K w) :=
  (rfl)

variable (K) in
/-- A continuous character `G_K → Rˣ` is determined by its restriction to the Weil group, because
`W_K` is dense in `G_K`. -/
theorem injective_compWeilToAbsolute : Function.Injective (compWeilToAbsolute K (R := R)) :=
  fun χ χ' h ↦ ContinuousMonoidHom.toMonoidHom_injective <|
    (denseRange_weilToAbsolute K).monoidHom_eq_of_comp_eq
      χ.isOpen_ker_of_compactSpace_of_totallyDisconnectedSpace
      χ'.isOpen_ker_of_compactSpace_of_totallyDisconnectedSpace (congrArg Subtype.val h)

/-- **The restriction of a continuous character `G_K → Rˣ` to the Weil group has finite order.**
By contrast, unramified characters of `W_K` can have infinite order. -/
theorem isOfFinOrder_compWeilToAbsolute (χ : Field.absoluteGaloisGroup K →ₜ* Rˣ) :
    IsOfFinOrder (compWeilToAbsolute K χ) := by
  have hχ : IsOfFinOrder χ := χ.isOfFinOrder_coe.mp <| MonoidHom.isOfFinOrder_of_isOpen_ker _
    χ.isOpen_ker_of_compactSpace_of_totallyDisconnectedSpace
  exact (compWeilToAbsolute K (R := R)).isOfFinOrder hχ

variable (K) in
/-- For every `N ≠ 0`, some open normal subgroup of `G_K` meets `W_K` in elements of degree
divisible by `N`, for instance the kernel of an unramified character of order `N`. -/
private theorem exists_openNormalSubgroup_forall_dvd_weilDegree (N : ℕ) [NeZero N] :
    ∃ V : OpenNormalSubgroup (Field.absoluteGaloisGroup K), ∀ w : WeilGroup K,
      weilToAbsolute K w ∈ V → (N : ℤ) ∣ (weilDegree K w).toAdd := by
  let : TopologicalSpace (Multiplicative (ZMod N)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod N)) := ⟨rfl⟩
  let α : Multiplicative (ZMod N) := .ofAdd 1
  have hα := zHat.exists_hom_gen_of_isOfFinOrder (isOfFinOrder_of_finite α)
  let η := GaloisRep.unramifiedCharacter K α hα
  have hη : IsOpen (η.ker : Set (Field.absoluteGaloisGroup K)) :=
    (isOpen_discrete {1}).preimage η.continuous
  refine ⟨⟨⟨_, hη⟩, inferInstance⟩, fun w hw ↦ ?_⟩
  have hdeg : α ^ (weilDegree K w).toAdd = 1 := by
    rw [← GaloisRep.unramifiedCharacter_apply_weilToAbsolute α hα]
    exact hw
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [α, ← ofAdd_zsmul] using hdeg

/-- A smooth character of `W_K` of finite order is trivial on the elements of `W_K` lying in some
open normal subgroup of `G_K`. -/
private theorem exists_openNormalSubgroup_comap_weilToAbsolute_le_ker
    {ψ : openKerHom (WeilGroup K) A} (hψ : IsOfFinOrder ψ) :
    ∃ V : OpenNormalSubgroup (Field.absoluteGaloisGroup K),
      V.toSubgroup.comap (weilToAbsolute K) ≤ ψ.val.ker := by
  -- `ψ` is trivial on the elements of inertia lying in some open normal subgroup `U` of `G_K`.
  obtain ⟨O, hO, hOψ⟩ := isOpen_induced_iff.mp <|
    (mem_openKerHom.mp ψ.property).preimage (isOpenEmbedding_inertiaToWeil K).continuous
  have hinertia (σ : inertiaSubgroup K) : (σ : Field.absoluteGaloisGroup K) ∈ O ↔
      ψ.val (inertiaToWeil K σ) = 1 := by
    simpa using Set.ext_iff.mp hOψ σ
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO
    ((hinertia 1).mpr (by simp))
  -- Let `N` be the product of the order of `ψ` and the index of `U`.
  have hUi : U.toSubgroup.index ≠ 0 :=
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    Subgroup.index_ne_zero_of_finite
  let N := orderOf ψ * U.toSubgroup.index
  have : NeZero N := ⟨mul_ne_zero hψ.orderOf_pos.ne' hUi⟩
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_forall_dvd_weilDegree K N
  refine ⟨U ⊓ V, fun w hw ↦ ?_⟩
  -- The degree of `w` is a multiple of `N`, so `w` is the product of an element of inertia lying in
  -- `U` and of the `N * k`-th power of an element `φ` of degree one, on which `ψ` is trivial.
  obtain ⟨hwU, hwV⟩ := hw
  obtain ⟨k, hk⟩ := hV w hwV
  obtain ⟨φ, hφ⟩ := surjective_weilDegree K (.ofAdd 1)
  obtain ⟨σ, hσ⟩ := exists_eq_inertiaToWeil_mul_zpow hφ w
  rw [hk] at hσ
  have hφψ : ψ.val φ ^ orderOf ψ = 1 :=
    DFunLike.congr_fun (congrArg Subtype.val (pow_orderOf_eq_one ψ)) φ
  have hφU : weilToAbsolute K φ ^ (N * k : ℤ) ∈ U := by
    rw [zpow_mul, zpow_natCast, pow_mul']
    exact zpow_mem (pow_mem (U.toSubgroup.pow_index_mem _) _) _
  have hσU : (σ : Field.absoluteGaloisGroup K) ∈ U := by
    rw [hσ, map_mul, map_zpow, weilToAbsolute_inertiaToWeil] at hwU
    exact (mul_mem_cancel_right hφU).mp hwU
  rw [hσ, MonoidHom.mem_ker, map_mul, (hinertia σ).mp (hU hσU), map_zpow, one_mul]
  simp [N, zpow_mul, hφψ]

/-- **Extension of characters of finite order to the absolute Galois group.** A smooth character of
`W_K` of finite order, with values in any commutative group, is the restriction of a character of
`G_K` with open kernel. -/
theorem exists_mem_openKerHom_comp_weilToAbsolute_eq {ψ : openKerHom (WeilGroup K) A}
    (hψ : IsOfFinOrder ψ) :
    ∃ χ ∈ openKerHom (Field.absoluteGaloisGroup K) A, χ.comp (weilToAbsolute K) = ψ.val :=
  let ⟨V, hV⟩ := exists_openNormalSubgroup_comap_weilToAbsolute_le_ker hψ
  let ⟨χ, hχ, hχψ⟩ := (denseRange_weilToAbsolute K).exists_isOpen_ker_comp_eq ψ.val
    (V.isOpen'.mem_nhds V.one_mem) fun _ hw ↦ hV hw
  ⟨χ, mem_openKerHom.mpr hχ, hχψ⟩

/-- **The characters of the Weil group which extend to the absolute Galois group.** A smooth
character `W_K → Rˣ` is the restriction of a continuous character of `G_K` exactly when it has
finite order. -/
theorem mem_range_compWeilToAbsolute_iff {ψ : openKerHom (WeilGroup K) Rˣ} :
    ψ ∈ (compWeilToAbsolute K (R := R)).range ↔ IsOfFinOrder ψ := by
  refine ⟨?_, fun hψ ↦ ?_⟩
  · rintro ⟨χ, rfl⟩
    exact isOfFinOrder_compWeilToAbsolute χ
  · obtain ⟨χ, hχ, hχψ⟩ := exists_mem_openKerHom_comp_weilToAbsolute_eq hψ
    exact ⟨⟨χ, χ.continuous_of_isOpen_ker (mem_openKerHom.mp hχ)⟩,
      Subtype.ext (MonoidHom.ext fun w ↦ DFunLike.congr_fun hχψ w)⟩

/-- The character of `Kˣ` attached to the restriction of `χ` to the Weil group evaluates `χ` on the
local Artin symbol. -/
theorem comapWeilArtinMap_compWeilToAbsolute_apply (χ : Field.absoluteGaloisGroup K →ₜ* Rˣ)
    (x : Kˣ) :
    (comapWeilArtinMap (compWeilToAbsolute K χ)).val x =
      TopologicalAbelianization.lift χ (artinMap K x) := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap K x)
  rw [comapWeilArtinMap_apply_of_mk_eq _ hw, compWeilToAbsolute_apply,
    ← weilToAbsoluteAbelianization_weilArtinMap, ← hw, weilToAbsoluteAbelianization_mk,
    TopologicalAbelianization.lift_mk]

end TauCeti.ClassFieldTheory
