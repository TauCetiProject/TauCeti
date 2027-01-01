/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.GroupAction.Quotient.Hom

/-!
# Maps between double-coset quotients

Enlarging either subgroup coarsens the double-coset relation.  This file packages the resulting
surjections, records their values on representatives, and proves their identity and composition
laws.  It also maps double-coset spaces along a group homomorphism (`DoubleCoset.quotientMap`,
with its identity and composition laws, criteria for injectivity and surjectivity, and the maps
above as the case of the identity homomorphism), transports them along an isomorphism, identifies
the quotients by conjugate right subgroups by right translation, identifies `H \ G / K` with `G ⧸ K`
when `H` lies in the normal core of `K` (`DoubleCoset.quotientEquivOfLENormalCore`), and carries
a single double coset along a multiplicative map: `DoubleCoset.image_doubleCoset` computes the
image, `DoubleCoset.map_mem_doubleCoset` transports membership when the left and right factors
map into target sets,
`DoubleCoset.mem_doubleCoset_image_iff` transports membership along an injective multiplicative
map, `DoubleCoset.map_mem_doubleCoset_map_iff` does so along a homomorphism whose kernel lies in the
left subgroup, `DoubleCoset.map_mem_doubleCoset_map_iff_exists_mem_ker` describes the preimage of a
double coset along any homomorphism, and `DoubleCoset.image_doubleCoset_subgroupOf` and
`DoubleCoset.mem_doubleCoset_subgroupOf_iff` specialize these to double cosets
of restricted subgroups `H.subgroupOf E` and `K.subgroupOf E`. The equivalence
`DoubleCoset.leftCosetsEquivOfComap` transports the space of left cosets inside a double coset
when the right subgroup is a full preimage.
`DoubleCoset.mem_doubleCoset_comap_iff_of_surjective` reflects double-coset membership for
preimage subgroups along a surjective homomorphism, and `DoubleCoset.quotientEquivOfSurjective`
identifies double-coset spaces when the left subgroup is a preimage and the right
subgroup maps onto the target right subgroup.
`Subgroup.mem_doubleCoset_subgroupOf_iff` compares double cosets in a subgroup `P` with
double cosets in the ambient group.

For a surjection `f : G →* D` with kernel `K`, `DoubleCoset.quotientEquivRightRelOfKer`
identifies `H \ G / K` with the right cosets of `H.map f` in `D`.

These are the double-coset analogues of `Subgroup.quotientMapOfLE`, `QuotientGroup.map` and
`QuotientGroup.congr` for ordinary coset spaces.
-/

public section

namespace DoubleCoset

variable {G : Type*} [Group G]

/-- The map `H \ G / K → H' \ G / K` induced by an inclusion `H ≤ H'`. -/
def quotientMapOfLELeft {H H' : Subgroup G} (h : H ≤ H') (K : Subgroup G) :
    Quotient (H : Set G) K → Quotient (H' : Set G) K :=
  Quotient.map' id fun _ _ hab ↦ by
    rw [rel_iff] at hab ⊢
    obtain ⟨a, ha, b, hb, hab⟩ := hab
    exact ⟨a, h ha, b, hb, hab⟩

/-- The map induced by `H ≤ H'` sends the double coset of `g` to the double coset of `g`. -/
@[simp]
theorem quotientMapOfLELeft_apply_mk {H H' : Subgroup G} (h : H ≤ H')
    (K : Subgroup G) (g : G) :
    quotientMapOfLELeft h K (mk H K g) = mk H' K g :=
  (rfl)

/-- The double-coset quotient map induced by reflexivity is the identity. -/
@[simp]
theorem quotientMapOfLELeft_refl (H K : Subgroup G) :
    quotientMapOfLELeft (le_refl H) K = id :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- Double-coset quotient maps compose along inclusions of left subgroups. -/
theorem quotientMapOfLELeft_trans {H H' H'' : Subgroup G} (h : H ≤ H') (h' : H' ≤ H'')
    (K : Subgroup G) :
    quotientMapOfLELeft (h.trans h') K =
      quotientMapOfLELeft h' K ∘ quotientMapOfLELeft h K :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- Enlarging the left subgroup gives a surjection on double-coset quotients. -/
theorem quotientMapOfLELeft_surjective {H H' : Subgroup G} (h : H ≤ H') (K : Subgroup G) :
    Function.Surjective (quotientMapOfLELeft h K) :=
  fun q ↦ q.inductionOn fun g ↦ ⟨mk H K g, rfl⟩

/-- The map `H \ G / K → H \ G / K'` induced by an inclusion `K ≤ K'`. -/
def quotientMapOfLERight (H : Subgroup G) {K K' : Subgroup G} (h : K ≤ K') :
    Quotient (H : Set G) K → Quotient (H : Set G) K' :=
  Quotient.map' id fun _ _ hab ↦ by
    rw [rel_iff] at hab ⊢
    obtain ⟨a, ha, b, hb, hab⟩ := hab
    exact ⟨a, ha, b, h hb, hab⟩

/-- The map induced by `K ≤ K'` sends the double coset of `g` to the double coset of `g`. -/
@[simp]
theorem quotientMapOfLERight_apply_mk (H : Subgroup G) {K K' : Subgroup G} (h : K ≤ K')
    (g : G) : quotientMapOfLERight H h (mk H K g) = mk H K' g :=
  (rfl)

/-- The right double-coset quotient map induced by reflexivity is the identity. -/
@[simp]
theorem quotientMapOfLERight_refl (H K : Subgroup G) :
    quotientMapOfLERight H (le_refl K) = id :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- Double-coset quotient maps compose along inclusions of right subgroups. -/
theorem quotientMapOfLERight_trans {K K' K'' : Subgroup G} (H : Subgroup G)
    (h : K ≤ K') (h' : K' ≤ K'') :
    quotientMapOfLERight H (h.trans h') =
      quotientMapOfLERight H h' ∘ quotientMapOfLERight H h :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- Enlarging the right subgroup gives a surjection on double-coset quotients. -/
theorem quotientMapOfLERight_surjective (H : Subgroup G) {K K' : Subgroup G} (h : K ≤ K') :
    Function.Surjective (quotientMapOfLERight H h) :=
  fun q ↦ q.inductionOn fun g ↦ ⟨mk H K g, rfl⟩

/-- Right translation by `g` identifies quotients by `K` and by the conjugate `g⁻¹Kg`. -/
def quotientConjRight (H K : Subgroup G) (g : G) :
    Quotient (H : Set G) K ≃
      Quotient (H : Set G)
        (↑(K.map ((MulAut.conj g).symm : G →* G)) : Set G) :=
  Quotient.congr (Equiv.mulRight g) fun x y ↦ by
    rw [rel_iff, rel_iff]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨a, ha, (MulAut.conj g).symm b, Subgroup.mem_map_of_mem _ hb, ?_⟩
      simp only [Equiv.coe_mulRight, MulAut.conj_symm_apply]
      group
    · rintro ⟨a, ha, b, hb, hxy⟩
      obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.mp hb
      refine ⟨a, ha, c, hc, ?_⟩
      simp only [Equiv.coe_mulRight, MonoidHom.coe_ofClass, MulAut.conj_symm_apply] at hxy
      rw [← mul_left_inj g, hxy]
      group

/-- Right translation sends the double coset of `x` to the double coset of `x * g`.

Not a `simp` lemma: the codomain contains a coerced mapped subgroup, which `simp` rewrites to a
set image in the dependent type. -/
theorem quotientConjRight_apply_mk (H K : Subgroup G) (g x : G) :
    quotientConjRight H K g (mk H K x) =
      mk H (K.map (MulAut.conj g).symm) (x * g) :=
  (rfl)

/-- The inverse conjugation equivalence sends the double coset of `y` to that of `y * g⁻¹`.

Not a `simp` lemma, for the same dependent-type reason as `quotientConjRight_apply_mk`. -/
theorem quotientConjRight_symm_apply_mk (H K : Subgroup G) (g y : G) :
    (quotientConjRight H K g).symm
        (mk H (K.map (MulAut.conj g).symm) y) = mk H K (y * g⁻¹) :=
  (rfl)

/-- If `H` lies in the normal core of `K`, the double cosets `H g K` are the left cosets `g K`,
so `H \ G / K` is `G ⧸ K`. -/
def quotientEquivOfLENormalCore {H K : Subgroup G} (hH : H ≤ K.normalCore) :
    Quotient (H : Set G) K ≃ G ⧸ K :=
  Quotient.congrRight fun a b ↦ by
    rw [rel_iff, QuotientGroup.leftRel_apply]
    constructor
    · rintro ⟨c, hc, d, hd, rfl⟩
      simpa [mul_assoc] using K.mul_mem (hH hc a⁻¹) hd
    · exact fun hab ↦ ⟨1, H.one_mem, a⁻¹ * b, hab, by group⟩

/-- The double coset of `g` corresponds to the left coset `g K`. -/
@[simp]
theorem quotientEquivOfLENormalCore_apply_mk {H K : Subgroup G} (hH : H ≤ K.normalCore)
    (g : G) : quotientEquivOfLENormalCore hH (mk H K g) = (g : G ⧸ K) :=
  (rfl)

/-- The left coset `g K` corresponds to the double coset of `g`. -/
@[simp]
theorem quotientEquivOfLENormalCore_symm_apply_mk {H K : Subgroup G} (hH : H ≤ K.normalCore)
    (g : G) : (quotientEquivOfLENormalCore hH).symm (g : G ⧸ K) = mk H K g :=
  (rfl)

section Reduction

open QuotientGroup

variable {D : Type*} [Group D]
variable (H : Subgroup G) {K : Subgroup G} {f : G →* D}

/-- Equality of double cosets modulo a kernel is detected by the image of the left subgroup. -/
theorem mk_eq_mk_iff_mul_inv_mem_map (hk : f.ker = K) {a b : G} :
    mk H K a = mk H K b ↔ f b * (f a)⁻¹ ∈ H.map f := by
  rw [← exists_inv_mul_mul_mem_iff, ← hk, Subgroup.mem_map]
  simp only [mul_assoc, ← f.eq_iff, map_mul, eq_mul_inv_iff_mul_eq]

variable (hf : Function.Surjective f) (hk : f.ker = K)

/-- Reduction identifies `H \ G / ker f` with the right cosets of `f(H)` in the target. -/
noncomputable def quotientEquivRightRelOfKer (hf : Function.Surjective f) (hk : f.ker = K) :
    Quotient (H : Set G) K ≃ _root_.Quotient (rightRel (H.map f)) := by
  refine (Quotient.congrRight fun a b ↦ ?_).trans
    (Setoid.quotientKerEquivOfSurjective (Quotient.mk (rightRel (H.map f)) ∘ f)
      (Quotient.mk_surjective.comp hf))
  rw [← eq'', mk_eq_mk_iff_mul_inv_mem_map H hk, Setoid.ker_def, Function.comp_apply,
    Function.comp_apply, Quotient.eq, rightRel_apply]

@[simp↓]
theorem quotientEquivRightRelOfKer_apply_mk (g : G) :
    quotientEquivRightRelOfKer H hf hk (mk H K g) = Quotient.mk'' (f g) :=
  (rfl)

@[simp↓]
theorem quotientEquivRightRelOfKer_symm_apply_mk (g : G) :
    (quotientEquivRightRelOfKer H hf hk).symm (Quotient.mk'' (f g)) = mk H K g := by
  rw [Equiv.symm_apply_eq, quotientEquivRightRelOfKer_apply_mk]

/-- The inverse reduction map on the usual quotient group coercion. -/
@[simp↓]
theorem quotientEquivRightRelOfKer_symm_apply_coe [K.Normal] (g : G) :
    (quotientEquivRightRelOfKer H (mk'_surjective K) (ker_mk' K)).symm
      (Quotient.mk'' (g : G ⧸ K)) = mk H K g :=
  quotientEquivRightRelOfKer_symm_apply_mk H (mk'_surjective K) (ker_mk' K) g

end Reduction

variable {G' : Type*} [Group G']

/-- Transport of a double-coset space along a group isomorphism `e : G ≃* G'`: the equivalence
`H \ G / K ≃ H' \ G' / K'` when `H'` and `K'` are the images of `H` and `K` under `e`. -/
def quotientCongr (H K : Subgroup G) {H' K' : Subgroup G'} (e : G ≃* G')
    (hH : H.map e = H') (hK : K.map e = K') :
    Quotient (H : Set G) K ≃ Quotient (H' : Set G') K' :=
  Quotient.congr e.toEquiv fun a b ↦ by
    subst hH hK
    rw [rel_iff, rel_iff]
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨e h, Subgroup.mem_map_of_mem _ hh, e k, Subgroup.mem_map_of_mem _ hk, by simp⟩
    · rintro ⟨h', hh', k', hk', hb⟩
      obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hh'
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hk'
      exact ⟨h, hh, k, hk, e.injective (by simpa using hb)⟩

/-- The transported double-coset space sends the double coset of `g` to that of `e g`. -/
@[simp]
theorem quotientCongr_apply_mk (H K : Subgroup G) {H' K' : Subgroup G'} (e : G ≃* G')
    (hH : H.map e = H') (hK : K.map e = K') (g : G) :
    quotientCongr H K e hH hK (mk H K g) = mk H' K' (e g) :=
  (rfl)

/-- The inverse of the transported double-coset space sends the double coset of `g` to that of
`e.symm g`. -/
@[simp]
theorem quotientCongr_symm_apply_mk (H K : Subgroup G) {H' K' : Subgroup G'} (e : G ≃* G')
    (hH : H.map e = H') (hK : K.map e = K') (g : G') :
    (quotientCongr H K e hH hK).symm (mk H' K' g) = mk H K (e.symm g) :=
  (rfl)

section QuotientMap

variable {H K : Subgroup G} {H' K' : Subgroup G'} {φ : G →* G'}

/-- The map `H \ G / K → H' \ G' / K'` induced by a homomorphism `φ : G →* G'` that carries `H`
into `H'` and `K` into `K'`. -/
def quotientMap (φ : G →* G') (hH : H ≤ H'.comap φ) (hK : K ≤ K'.comap φ) :
    Quotient (H : Set G) K → Quotient (H' : Set G') K' :=
  Quotient.map' φ fun _ _ hab ↦ by
    rw [rel_iff] at hab ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hab
    exact ⟨φ a, hH ha, φ b, hK hb, by simp⟩

/-- The map induced by `φ` sends the double coset of `g` to the double coset of `φ g`. -/
@[simp]
theorem quotientMap_apply_mk (hH : H ≤ H'.comap φ) (hK : K ≤ K'.comap φ) (g : G) :
    quotientMap φ hH hK (mk H K g) = mk H' K' (φ g) :=
  (rfl)

variable (H K) in
/-- The map induced by the identity homomorphism is the identity. -/
@[simp]
theorem quotientMap_id (hH : H ≤ H.comap (MonoidHom.id G) := (Subgroup.comap_id H).ge)
    (hK : K ≤ K.comap (MonoidHom.id G) := (Subgroup.comap_id K).ge) :
    quotientMap (MonoidHom.id G) hH hK = id :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- The map induced by `ψ.comp φ` is the map induced by `φ` followed by the one induced by `ψ`. -/
theorem quotientMap_comp {G'' : Type*} [Group G''] {H'' K'' : Subgroup G''} {ψ : G' →* G''}
    (hH : H ≤ H'.comap φ) (hK : K ≤ K'.comap φ) (hH' : H' ≤ H''.comap ψ)
    (hK' : K' ≤ K''.comap ψ)
    (hH'' : H ≤ H''.comap (ψ.comp φ) :=
      hH.trans ((Subgroup.comap_mono hH').trans_eq (Subgroup.comap_comap _ _ _)))
    (hK'' : K ≤ K''.comap (ψ.comp φ) :=
      hK.trans ((Subgroup.comap_mono hK').trans_eq (Subgroup.comap_comap _ _ _))) :
    quotientMap (ψ.comp φ) hH'' hK'' = quotientMap ψ hH' hK' ∘ quotientMap φ hH hK :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- The map induced by `φ` is injective when `H` is the preimage of `H'` and `K'` is the image of
`K`. -/
theorem quotientMap_injective (hH : H'.comap φ = H) (hK : K.map φ = K') :
    Function.Injective (quotientMap φ hH.ge (Subgroup.map_le_iff_le_comap.1 hK.le)) := fun p q ↦
  p.inductionOn₂ q fun x y h ↦ by
    subst hH hK
    obtain ⟨a, ha, b', hb', hy⟩ := DoubleCoset.eq.1 h
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.1 hb'
    refine DoubleCoset.eq.2 ⟨y * b⁻¹ * x⁻¹, ?_, b, hb, by group⟩
    rw [Subgroup.mem_comap, map_mul, map_mul, hy]
    simpa [mul_assoc] using ha

/-- The map induced by `φ` is injective when `φ` has a left inverse `ψ` that carries `H'` into `H`
and `K'` into `K`. -/
theorem quotientMap_injective_of_leftInverse {ψ : G' →* G} (hψφ : Function.LeftInverse ψ φ)
    (hH : H ≤ H'.comap φ) (hK : K ≤ K'.comap φ) (hH' : H' ≤ H.comap ψ) (hK' : K' ≤ K.comap ψ) :
    Function.Injective (quotientMap φ hH hK) := by
  have hid : ψ.comp φ = MonoidHom.id G := MonoidHom.ext hψφ
  refine Function.LeftInverse.injective (g := quotientMap ψ hH' hK') fun q ↦ ?_
  have h := congrFun (quotientMap_comp hH hK hH' hK') q
  simpa only [hid, quotientMap_id, id_eq, Function.comp_apply] using h.symm

variable (H K) in
/-- The preimage under `φ` of the double coset of `φ a` for the images of `H` and `K` is the union
of the double cosets `H (z * a) K` over `z` in the kernel of `φ`. -/
theorem map_mem_doubleCoset_map_iff_exists_mem_ker {a x : G} :
    φ x ∈ doubleCoset (φ a) (H.map φ : Set G') (K.map φ) ↔
      ∃ z ∈ φ.ker, x ∈ doubleCoset (z * a) (H : Set G) K := by
  simp only [mem_doubleCoset]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨k, hk, rfl⟩, hx⟩
    exact ⟨h⁻¹ * x * k⁻¹ * a⁻¹, by simp [MonoidHom.mem_ker, hx, mul_assoc], h, hh, k, hk, by group⟩
  · rintro ⟨z, hz, h, hh, k, hk, rfl⟩
    exact ⟨_, ⟨h, hh, rfl⟩, _, ⟨k, hk, rfl⟩, by simp [MonoidHom.mem_ker.1 hz]⟩

/-- A homomorphism whose kernel lies in `H` reflects membership in double cosets: `φ x` lies in the
double coset of `φ a` for the images of `H` and `K` exactly when `x` lies in `HaK`. -/
theorem map_mem_doubleCoset_map_iff (hφ : φ.ker ≤ H) {a x : G} :
    φ x ∈ doubleCoset (φ a) (H.map φ : Set G') (K.map φ) ↔ x ∈ doubleCoset a (H : Set G) K := by
  simpa only [quotientMap_apply_mk, DoubleCoset.eq, mem_doubleCoset, SetLike.mem_coe] using
    (quotientMap_injective (Subgroup.comap_map_eq_self hφ) (K := K) rfl).eq_iff
      (a := DoubleCoset.mk H K a) (b := DoubleCoset.mk H K x)

open scoped Pointwise in
/-- The map induced by `φ` is surjective exactly when `G' = H' φ(G) K'`. -/
theorem quotientMap_surjective_iff (hH : H ≤ H'.comap φ) (hK : K ≤ K'.comap φ) :
    Function.Surjective (quotientMap φ hH hK) ↔
      (H' : Set G') * (φ.range : Set G') * (K' : Set G') = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun g ↦ ?_, fun h q ↦ q.inductionOn fun g ↦ ?_⟩
  · obtain ⟨p, hp⟩ := h (mk H' K' g)
    induction p using Quotient.inductionOn with | _ x
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.eq.1 hp
    exact Set.mul_mem_mul (Set.mul_mem_mul ha ⟨x, rfl⟩) hb
  · obtain ⟨_, ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩, b, hb, rfl⟩ := Set.eq_univ_iff_forall.1 h g
    exact ⟨mk H K x, DoubleCoset.eq.2 ⟨a, ha, b, hb, rfl⟩⟩

/-- A surjective group homomorphism reflects membership in double cosets of preimage
subgroups: `x` lies in the double coset of `a` for the preimages of `H'` and `K'` exactly
when `φ x` lies in the double coset of `φ a` for `H'` and `K'`. -/
theorem mem_doubleCoset_comap_iff_of_surjective (hφ : Function.Surjective φ) {a x : G} :
    x ∈ doubleCoset a (H'.comap φ : Set G) (K'.comap φ) ↔
      φ x ∈ doubleCoset (φ a) (H' : Set G') K' := by
  have h := map_mem_doubleCoset_map_iff (H := H'.comap φ) (K := K'.comap φ) (a := a) (x := x)
    (Subgroup.ker_le_comap φ H')
  rw [Subgroup.map_comap_eq_self_of_surjective hφ,
    Subgroup.map_comap_eq_self_of_surjective hφ] at h
  exact h.symm

open scoped Pointwise in
/-- A surjective group homomorphism induces a bijection on double cosets when the left
subgroup is the preimage of the target left subgroup and the right subgroup maps onto the
target right subgroup. -/
noncomputable def quotientEquivOfSurjective (hφ : Function.Surjective φ)
    (hH : H'.comap φ = H) (hK : K.map φ = K') :
    Quotient (H : Set G) K ≃ Quotient (H' : Set G') K' := by
  have hK' : K ≤ K'.comap φ := Subgroup.map_le_iff_le_comap.1 hK.le
  refine Equiv.ofBijective (quotientMap φ hH.ge hK') ⟨quotientMap_injective hH hK, ?_⟩
  apply (quotientMap_surjective_iff hH.ge hK').2
  rw [MonoidHom.coe_range, Set.range_eq_univ.mpr hφ, Set.mul_univ_of_one_mem H'.one_mem,
    Set.univ_mul_of_one_mem K'.one_mem]

/-- The equivalence for a surjective group homomorphism with the prescribed left preimage
and right image sends the double coset of an element to the double coset of its image. -/
@[simp]
theorem quotientEquivOfSurjective_apply_mk (hφ : Function.Surjective φ)
    (hH : H'.comap φ = H) (hK : K.map φ = K') (g : G) :
    quotientEquivOfSurjective hφ hH hK (mk H K g) = mk H' K' (φ g) := by
  -- The forward function of `Equiv.ofBijective` is the underlying quotient map.
  change quotientMap φ hH.ge (Subgroup.map_le_iff_le_comap.1 hK.le) (mk H K g) = _
  rw [quotientMap_apply_mk]

/-- For a surjective group homomorphism with the prescribed left preimage and right
image, the inverse equivalence sends the double coset of `φ g` to the double coset of `g`. -/
@[simp]
theorem quotientEquivOfSurjective_symm_apply_mk (hφ : Function.Surjective φ)
    (hH : H'.comap φ = H) (hK : K.map φ = K') (g : G) :
    (quotientEquivOfSurjective hφ hH hK).symm (mk H' K' (φ g)) = mk H K g :=
  (Equiv.symm_apply_eq _).2 (quotientEquivOfSurjective_apply_mk hφ hH hK g).symm

end QuotientMap

/-- The map induced by an inclusion `H ≤ H'` of left subgroups is the map induced by the identity
homomorphism. -/
theorem quotientMapOfLELeft_eq_quotientMap {H H' : Subgroup G} (h : H ≤ H') (K : Subgroup G)
    (hH : H ≤ H'.comap (MonoidHom.id G) := h.trans (Subgroup.comap_id H').ge)
    (hK : K ≤ K.comap (MonoidHom.id G) := (Subgroup.comap_id K).ge) :
    quotientMapOfLELeft h K = quotientMap (MonoidHom.id G) hH hK :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- The map induced by an inclusion `K ≤ K'` of right subgroups is the map induced by the identity
homomorphism. -/
theorem quotientMapOfLERight_eq_quotientMap (H : Subgroup G) {K K' : Subgroup G} (h : K ≤ K')
    (hH : H ≤ H.comap (MonoidHom.id G) := (Subgroup.comap_id H).ge)
    (hK : K ≤ K'.comap (MonoidHom.id G) := h.trans (Subgroup.comap_id K').ge) :
    quotientMapOfLERight H h = quotientMap (MonoidHom.id G) hH hK :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

variable {α β F : Type*} [Mul α] [Mul β] [FunLike F α β] [MulHomClass F α β]

/-- A multiplicative map sends the double coset of `a` by `s` and `t` onto the double coset of
`f a` by the images of `s` and `t`. -/
theorem image_doubleCoset (f : F) (a : α) (s t : Set α) :
    f '' doubleCoset a s t = doubleCoset (f a) (f '' s) (f '' t) := by
  simp only [doubleCoset, Set.image_mul, Set.image_singleton]

/-- A homomorphism identifies the left `K`-cosets in `H a K` with the left `K'`-cosets in
`H' a' K'` when `K` is the full preimage of `K'`. The target consists of the left `K'`-cosets
that meet the image of `H a K`. -/
noncomputable def leftCosetsEquivOfComap {D : Type*} [Group D] (f : G →* D)
    {H K : Subgroup G} {H' K' : Subgroup D} (hH : H.map f = H') (hK : K'.comap f = K)
    {a : G} {a' : D} (ha : f a = a') :
    (QuotientGroup.mk : G → G ⧸ K) '' doubleCoset a H K ≃
      (QuotientGroup.mk : D → D ⧸ K') '' doubleCoset a' H' K' := by
  refine (Equiv.Set.image (K'.quotientMapₑ f hK.ge) _
    (Subgroup.quotientMapₑ_injective hK.ge hK.le)).trans (Set.equivOfEq ?_)
  simp_rw [doubleCoset, ← QuotientGroup.preimage_image_mk_eq_mul,
    Set.image_preimage_eq _ QuotientGroup.mk_surjective]
  rw [Set.image_image]
  simp_rw [Subgroup.quotientMapₑ_mk]
  rw [← Set.image_image, Set.image_mul, Set.image_singleton, ← Subgroup.coe_map, hH, ha]

/-- The equivalence on the left cosets of a double coset applies the homomorphism to a
representative. -/
@[simp]
theorem coe_leftCosetsEquivOfComap_mk {D : Type*} [Group D] (f : G →* D)
    {H K : Subgroup G} {H' K' : Subgroup D} (hH : H.map f = H') (hK : K'.comap f = K)
    {a : G} {a' : D} (ha : f a = a') {g : G} (hg : g ∈ doubleCoset a H K) :
    (leftCosetsEquivOfComap f hH hK ha
      ⟨QuotientGroup.mk g, Set.mem_image_of_mem _ hg⟩ : D ⧸ K') = QuotientGroup.mk (f g) := by
  simp [leftCosetsEquivOfComap, Subgroup.quotientMapₑ_mk]

/-- A multiplicative map sending `s` into `s'` and `t` into `t'` maps the double coset `s a t`
into `s' (f a) t'`. -/
theorem map_mem_doubleCoset (f : F) {s t : Set α} {s' t' : Set β} {a b : α}
    (hs : ∀ x ∈ s, f x ∈ s') (ht : ∀ y ∈ t, f y ∈ t') (hb : b ∈ doubleCoset a s t) :
    f b ∈ doubleCoset (f a) s' t' := by
  have hmem : f b ∈ doubleCoset (f a) (f '' s) (f '' t) :=
    image_doubleCoset f a s t ▸ Set.mem_image_of_mem f hb
  exact Set.mul_subset_mul (Set.mul_subset_mul (Set.image_subset_iff.mpr hs) le_rfl)
    (Set.image_subset_iff.mpr ht) hmem

/-- An injective multiplicative map transports membership in a double coset. -/
theorem mem_doubleCoset_image_iff {f : F} (hf : Function.Injective f) (a : α) (s t : Set α)
    (x : α) :
    f x ∈ doubleCoset (f a) (f '' s) (f '' t) ↔ x ∈ doubleCoset a s t := by
  rw [← image_doubleCoset, hf.mem_set_image]

/-- Pushing a double coset of restricted subgroups `H.subgroupOf E` and `K.subgroupOf E` forward
along `Subtype.val : E → G` recovers the ambient double coset of `H ⊓ E` and `K ⊓ E`. -/
theorem image_doubleCoset_subgroupOf {E H K : Subgroup G} (x : E) :
    Subtype.val '' doubleCoset x (H.subgroupOf E : Set E) (K.subgroupOf E : Set E) =
      doubleCoset (x : G) ((H ⊓ E : Subgroup G) : Set G) ((K ⊓ E : Subgroup G) : Set G) := by
  have himg (L : Subgroup G) :
      Subtype.val '' (L.subgroupOf E : Set E) = ((L ⊓ E : Subgroup G) : Set G) := by
    rw [← Subgroup.coe_subtype, ← Subgroup.coe_map, Subgroup.subgroupOf_map_subtype]
  simpa only [Subgroup.coe_subtype, himg] using
    image_doubleCoset E.subtype x (H.subgroupOf E : Set E) (K.subgroupOf E : Set E)

/-- Membership in a double coset of restricted subgroups `H.subgroupOf E` and `K.subgroupOf E`
is equivalent to ambient membership in the double coset of `H ⊓ E` and `K ⊓ E`. -/
theorem mem_doubleCoset_subgroupOf_iff {E H K : Subgroup G} (a x : E) :
    x ∈ doubleCoset a (H.subgroupOf E : Set E) (K.subgroupOf E : Set E) ↔
      (x : G) ∈ doubleCoset (a : G) ((H ⊓ E : Subgroup G) : Set G)
        ((K ⊓ E : Subgroup G) : Set G) := by
  rw [← E.subtype_injective.mem_set_image, Subgroup.coe_subtype, image_doubleCoset_subgroupOf]

end DoubleCoset

namespace Subgroup

variable {G : Type*} [Group G]

/-- For `T ≤ P` and `x, y ∈ P`, the double coset `T x Q` of `G` contains `y` exactly when the
double coset `(T ∩ P) x (Q ∩ P)` of `P` does. -/
theorem mem_doubleCoset_subgroupOf_iff {T Q P : Subgroup G} (hTP : T ≤ P) {x y : P} :
    y ∈ DoubleCoset.doubleCoset x (T.subgroupOf P) (Q.subgroupOf P) ↔
      (y : G) ∈ DoubleCoset.doubleCoset (x : G) T Q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, ht, k, hk, he⟩ := DoubleCoset.mem_doubleCoset.1 h
    exact DoubleCoset.mem_doubleCoset.2 ⟨t, ht, k, hk, congrArg Subtype.val he⟩
  · obtain ⟨t, ht, k, hk, he⟩ := DoubleCoset.mem_doubleCoset.1 h
    have hkP : k ∈ P := by
      rw [show k = (x : G)⁻¹ * t⁻¹ * y by rw [he]; group]
      exact P.mul_mem (P.mul_mem (P.inv_mem x.property) (P.inv_mem (hTP ht))) y.property
    exact DoubleCoset.mem_doubleCoset.2 ⟨⟨t, hTP ht⟩, by simpa [mem_subgroupOf] using ht,
      ⟨k, hkP⟩, by simpa [mem_subgroupOf] using hk, Subtype.ext he⟩

end Subgroup
