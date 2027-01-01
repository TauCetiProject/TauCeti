/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.NumberTheory.HeckeStacks.ADLV.Framing

/-!
# Affine Deligne–Lusztig sets and group homomorphisms

Let `φ : H → H'` be a homomorphism of groups with endomorphisms `σ` and `σ'` such that
`φ ∘ σ = σ' ∘ φ`, and let `I` be a subgroup of `H`. The map `g I ↦ φ(g) φ(I)` carries the affine
Deligne–Lusztig set `X_w(b)` of `H` at level `I` into the set `X_{φ(w)}(φ(b))` of `H'` at level
`φ(I)`. This file compares the two sets. The example to keep in mind is the projection of the loop
group of a reductive group to that of its adjoint group, with `I` an Iwahori subgroup.

The preimage of `X_{φ(w)}(φ(b))` is the union of the sets `X_{z w}(b)` over the `z` in the kernel of
`φ`. To separate these sets one uses a second homomorphism `κ : H → A`, in the example the integral
Kottwitz homomorphism, whose values label the connected components of the affine flag variety.
Suppose that `κ` is trivial on `I`, that `κ ∘ σ = τ ∘ κ`, and that `I` contains the intersection of
the kernels of `φ` and `κ`. Then `X_w(b)` meets only the components whose label `a` satisfies
`a⁻¹ κ(b) τ(a) = κ(w)`, and it is the preimage of `X_{φ(w)}(φ(b))` in each of them. If `φ` is
surjective and the components of `H' ⧸ φ(I)` are labelled by the quotient of `A` by `κ(ker φ)`, then
`φ` induces a bijection of each component of `H ⧸ I` with a component of `H' ⧸ φ(I)`. So the two
affine Deligne–Lusztig sets agree component by component, although `H ⧸ I → H' ⧸ φ(I)` is in general
not injective.

## Main definitions

* `TauCeti.ADLV.flagComponent κ I a`: the set of cosets `g I` with `κ g = a`.

## Main results

* `TauCeti.ADLV.mapsTo_quotientMapₑ_affineDeligneLusztigPoints`: functoriality of affine
  Deligne–Lusztig sets.
* `TauCeti.ADLV.iUnion_flagComponent`, `TauCeti.ADLV.pairwise_disjoint_flagComponent`: the
  components partition `H ⧸ I`, if `κ` is trivial on `I`.
* `TauCeti.ADLV.smul_flagComponent`: translation by `g` multiplies the label by `κ g`.
* `TauCeti.ADLV.preimage_quotientMapₑ_affineDeligneLusztigPoints`: the preimage of
  `X_{φ(w)}(φ(b))` is the union of the `X_{z w}(b)`.
* `TauCeti.ADLV.bijOn_quotientMapₑ_affineDeligneLusztigPoints_inter_flagComponent`: the comparison
  of one component.
* `affineDeligneLusztigPoints_nonempty_iff_exists_twistedConjugate_eq_and_nonempty_map`, in the
  namespace `TauCeti.ADLV`: suppose that `φ` is surjective, that `A` is commutative and that the
  `τ`-coinvariants of `κ(ker φ)` embed into those of `A`, for instance because `τ` is the identity.
  Then `X_w(b)` is nonempty if and only if `X_{φ(w)}(φ(b))` is nonempty and the labels of `b` and
  `w` are `τ`-conjugate.

## References

* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, Corollary 2.2.2.
* U. Görtz, X. He and S. Nie, *Erratum: P-alcoves and nonemptiness of affine Deligne–Lusztig
  varieties*, [author's version](https://www.esaga.uni-due.de/f/ulrich.goertz/pdf/Erratum-GHN.pdf),
  Proposition 0.0.1. It corrects Proposition 2.2.1 of the paper, on which the corollary rests: the
  projection to the adjoint group is an isomorphism on each component of the affine flag variety,
  but in general not injective.
* P. Hamacher, *The dimension of affine Deligne–Lusztig varieties in the affine Grassmannian*,
  Int. Math. Res. Not. 2015, 12804–12839, §2.
-/

public section

open MonoidHom

namespace TauCeti.ADLV

variable {H H' A A' : Type*} [Group H] [Group H'] {σ : H →* H} {σ' : H' →* H'} {φ : H →* H'}
  {I : Subgroup H} {b w : H}

/-! ### Functoriality -/

/-- A homomorphism `φ` which intertwines `σ` with `σ'` and maps `I` into `I'` maps the affine
Deligne–Lusztig set of `b` and `w` into that of `φ b` and `φ w`. -/
theorem mapsTo_quotientMapₑ_affineDeligneLusztigPoints (hφ : φ.comp σ = σ'.comp φ)
    {I' : Subgroup H'} (hI : I ≤ I'.comap φ) :
    Set.MapsTo (I'.quotientMapₑ φ hI) (affineDeligneLusztigPoints σ I b w)
      (affineDeligneLusztigPoints σ' I' (φ b) (φ w)) := by
  intro q hq
  obtain ⟨g, hg, rfl⟩ := mem_affineDeligneLusztigPoints_iff.1 hq
  refine mem_affineDeligneLusztigPoints_iff.2 ⟨φ g, ?_, (Subgroup.quotientMapₑ_mk φ hI g).symm⟩
  rw [← map_twistedConjugate φ hφ]
  exact DoubleCoset.map_mem_doubleCoset φ (fun _ hx ↦ hI hx) (fun _ hx ↦ hI hx) hg

/-- The coset of `φ g` lies in the affine Deligne–Lusztig set of `φ b` and `φ w` at level `φ(I)` if
and only if the coset of `g` lies in that of `b` and `z * w` for some `z` in the kernel of `φ`. -/
theorem mk_map_mem_affineDeligneLusztigPoints_iff (hφ : φ.comp σ = σ'.comp φ) {g : H} :
    (φ g : H' ⧸ I.map φ) ∈ affineDeligneLusztigPoints σ' (I.map φ) (φ b) (φ w) ↔
      ∃ z ∈ φ.ker, (g : H ⧸ I) ∈ affineDeligneLusztigPoints σ I b (z * w) := by
  constructor
  · intro h
    obtain ⟨g', hg', he⟩ := mem_affineDeligneLusztigPoints_iff.1 h
    obtain ⟨i, hi, hi'⟩ := QuotientGroup.eq.1 he.symm
    obtain rfl : g' = φ (g * i) := by rw [map_mul, hi', mul_inv_cancel_left]
    rw [← map_twistedConjugate φ hφ,
      DoubleCoset.map_mem_doubleCoset_map_iff_exists_mem_ker] at hg'
    obtain ⟨z, hz, hg'⟩ := hg'
    exact ⟨z, hz, mem_affineDeligneLusztigPoints_iff.2
      ⟨g * i, hg', QuotientGroup.mk_mul_of_mem g hi⟩⟩
  · rintro ⟨z, hz, h⟩
    have h := mapsTo_quotientMapₑ_affineDeligneLusztigPoints hφ (Subgroup.le_comap_map φ I) h
    rwa [Subgroup.quotientMapₑ_mk, map_mul, mem_ker.1 hz, one_mul] at h

/-- The preimage of the affine Deligne–Lusztig set of `φ b` and `φ w` at level `φ(I)` is the union
of the sets of `b` and `z * w` over the `z` in the kernel of `φ`. -/
theorem preimage_quotientMapₑ_affineDeligneLusztigPoints (hφ : φ.comp σ = σ'.comp φ) :
    (I.map φ).quotientMapₑ φ (Subgroup.le_comap_map φ I) ⁻¹'
        affineDeligneLusztigPoints σ' (I.map φ) (φ b) (φ w) =
      ⋃ z ∈ φ.ker, affineDeligneLusztigPoints σ I b (z * w) := by
  ext q
  induction q using QuotientGroup.induction_on with | _ g
  rw [Set.mem_preimage, Subgroup.quotientMapₑ_mk, mk_map_mem_affineDeligneLusztigPoints_iff hφ]
  simp only [Set.mem_iUnion, exists_prop]

/-- For surjective `φ`, the affine Deligne–Lusztig set of `φ b` and `φ w` at level `φ(I)` is
nonempty if and only if that of `b` and `z * w` is nonempty for some `z` in the kernel of `φ`. -/
theorem affineDeligneLusztigPoints_map_nonempty_iff (hφ : φ.comp σ = σ'.comp φ)
    (hs : Function.Surjective φ) :
    (affineDeligneLusztigPoints σ' (I.map φ) (φ b) (φ w)).Nonempty ↔
      ∃ z ∈ φ.ker, (affineDeligneLusztigPoints σ I b (z * w)).Nonempty := by
  rw [← (Subgroup.quotientMapₑ_surjective (Subgroup.le_comap_map φ I)
      ((QuotientGroup.mk_surjective).comp hs)).nonempty_preimage,
    preimage_quotientMapₑ_affineDeligneLusztigPoints hφ]
  simp only [Set.nonempty_iUnion, exists_prop]

/-! ### The components of a coset space -/

section Component

section MulOneClass

variable [MulOneClass A] {κ : H →* A} {a : A}

/-- The component of `H ⧸ I` with the label `a`, for a homomorphism `κ` on `H`: the set of cosets
with a representative `g` such that `κ g = a`. If `H` is the loop group of a reductive group, `I` is
an Iwahori subgroup and `κ` is the Kottwitz homomorphism, these are the sets of points of the
connected components of the affine flag variety. -/
def flagComponent (κ : H →* A) (I : Subgroup H) (a : A) : Set (H ⧸ I) :=
  QuotientGroup.mk '' (κ ⁻¹' {a})

/-- A coset lies in the component with the label `a` exactly when it has a representative `g` with
`κ g = a`. -/
theorem mem_flagComponent_iff {q : H ⧸ I} :
    q ∈ flagComponent κ I a ↔ ∃ g, κ g = a ∧ (g : H ⧸ I) = q :=
  Iff.rfl

/-- If `κ` is trivial on `I`, the label of the component of a coset can be computed on any
representative. -/
@[simp]
theorem mk_mem_flagComponent_iff (hI : I ≤ κ.ker) {g : H} :
    (g : H ⧸ I) ∈ flagComponent κ I a ↔ κ g = a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨g, h, rfl⟩⟩
  obtain ⟨g', rfl, he⟩ := mem_flagComponent_iff.1 h
  exact (eq_iff κ).2 (hI (QuotientGroup.eq.1 he))

/-- Every coset lies in a component. -/
theorem iUnion_flagComponent (κ : H →* A) (I : Subgroup H) : ⋃ a, flagComponent κ I a = .univ := by
  ext q
  induction q using QuotientGroup.induction_on with | _ g
  simpa using ⟨κ g, g, rfl, rfl⟩

/-- If `κ` is trivial on `I`, components with different labels are disjoint. -/
theorem pairwise_disjoint_flagComponent (hI : I ≤ κ.ker) :
    Pairwise (Function.onFun Disjoint (flagComponent κ I)) := fun a a' ha ↦ by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨g, rfl, rfl⟩ h
  exact ha ((mk_mem_flagComponent_iff hI).1 h)

end MulOneClass

variable [Group A] [MulOneClass A'] {κ : H →* A} {κ' : H' →* A'} {ψ : A →* A'} {τ : A →* A} {a : A}

/-- Left multiplication by `g` maps the component with the label `a` to that with the label
`κ g * a`. -/
@[simp]
theorem smul_mem_flagComponent_iff {g : H} {q : H ⧸ I} :
    g • q ∈ flagComponent κ I (κ g * a) ↔ q ∈ flagComponent κ I a := by
  simp only [mem_flagComponent_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨g⁻¹ * x, by simp [hx], by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, h, inv_smul_smul]⟩
  · rintro ⟨x, rfl, rfl⟩
    exact ⟨g * x, map_mul κ g x, rfl⟩

open scoped Pointwise in
/-- The left translate by `g` of the component with the label `a` is the component with the label
`κ g * a`. -/
theorem smul_flagComponent (κ : H →* A) (I : Subgroup H) (g : H) (a : A) :
    g • flagComponent κ I a = flagComponent κ I (κ g * a) := by
  ext q
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← smul_mem_flagComponent_iff (g := g), smul_inv_smul]

/-- **Comparison of components.** Let `φ` be surjective and let `κ' ∘ φ = ψ ∘ κ`. If `κ` is trivial
on `I`, if `I` contains the intersection of the kernels of `φ` and `κ`, and if the kernel of `ψ`
consists of the labels of elements of the kernel of `φ`, then `φ` induces a bijection of the
component of `H ⧸ I` with the label `a` and the component of `H' ⧸ φ(I)` with the label `ψ a`. -/
theorem bijOn_quotientMapₑ_flagComponent (hs : Function.Surjective φ)
    (hκ : κ'.comp φ = ψ.comp κ) (hI : I ≤ κ.ker) (hker : φ.ker ⊓ κ.ker ≤ I)
    (hψ : ψ.ker ≤ φ.ker.map κ) (a : A) :
    Set.BijOn ((I.map φ).quotientMapₑ φ (Subgroup.le_comap_map φ I))
      (flagComponent κ I a) (flagComponent κ' (I.map φ) (ψ a)) := by
  have hκ (g : H) : κ' (φ g) = ψ (κ g) := DFunLike.congr_fun hκ g
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨g, rfl, rfl⟩
    rw [Subgroup.quotientMapₑ_mk]
    exact ⟨φ g, hκ g, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ h
    rw [Subgroup.quotientMapₑ_mk, Subgroup.quotientMapₑ_mk, QuotientGroup.eq] at h
    obtain ⟨i, hi, h⟩ := h
    have hz : g⁻¹ * g' * i⁻¹ ∈ φ.ker ⊓ κ.ker := by
      refine ⟨by simp [h], ?_⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hg hg'
      simp [hg, hg', mem_ker.1 (hI hi)]
    exact QuotientGroup.eq.2 (by simpa using mul_mem (hker hz) hi)
  · rintro _ ⟨g', hg', rfl⟩
    obtain ⟨g, rfl⟩ := hs g'
    rw [Set.mem_preimage, Set.mem_singleton_iff, hκ, eq_iff] at hg'
    obtain ⟨z, hz, hza⟩ := hψ hg'
    refine ⟨(g * z⁻¹ : H), ⟨g * z⁻¹, ?_, rfl⟩, ?_⟩
    · simp [hza]
    · rw [Subgroup.quotientMapₑ_mk, map_mul, map_inv, mem_ker.1 hz, inv_one, mul_one]

/-! ### Comparison of affine Deligne–Lusztig sets -/

/-- The affine Deligne–Lusztig set of `b` and `w` does not meet the component with the label `a`
unless `a⁻¹ * κ b * τ a = κ w`. -/
theorem affineDeligneLusztigPoints_inter_flagComponent_eq_empty (hκσ : κ.comp σ = τ.comp κ)
    (hI : I ≤ κ.ker) (ha : τ.twistedConjugate (κ b) a ≠ κ w) :
    affineDeligneLusztigPoints σ I b w ∩ flagComponent κ I a = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨hg, g, rfl, rfl⟩
  exact ha (twistedConjugate_eq_of_mk_mem_affineDeligneLusztigPoints hκσ hI hg)

/-- **Comparison of affine Deligne–Lusztig sets on one component.** Let `κ` be trivial on `I`, and
let `I` contain the intersection of the kernels of `φ` and `κ`. If the label `a = κ g` satisfies
`a⁻¹ * κ b * τ a = κ w`, then the coset of `φ g` lies in the affine Deligne–Lusztig set of `φ b` and
`φ w` at level `φ(I)` if and only if the coset of `g` lies in that of `b` and `w` at level `I`. -/
theorem mk_map_mem_affineDeligneLusztigPoints_iff_of_twistedConjugate_eq
    (hφ : φ.comp σ = σ'.comp φ) (hκσ : κ.comp σ = τ.comp κ) (hI : I ≤ κ.ker)
    (hker : φ.ker ⊓ κ.ker ≤ I) {g : H} (hg : τ.twistedConjugate (κ b) (κ g) = κ w) :
    (φ g : H' ⧸ I.map φ) ∈ affineDeligneLusztigPoints σ' (I.map φ) (φ b) (φ w) ↔
      (g : H ⧸ I) ∈ affineDeligneLusztigPoints σ I b w := by
  rw [mk_map_mem_affineDeligneLusztigPoints_iff hφ]
  refine ⟨fun ⟨z, hz, h⟩ ↦ ?_, fun h ↦ ⟨1, one_mem _, by rwa [one_mul]⟩⟩
  have hκz : κ z = 1 := by
    have := twistedConjugate_eq_of_mk_mem_affineDeligneLusztigPoints hκσ hI h
    rwa [hg, map_mul, right_eq_mul] at this
  rwa [affineDeligneLusztigPoints_mul_left_of_mem σ b (hker ⟨hz, hκz⟩)] at h

/-- **Componentwise comparison of affine Deligne–Lusztig sets.** In the situation of
`TauCeti.ADLV.bijOn_quotientMapₑ_flagComponent`, let `φ` intertwine `σ` with `σ'` and let `κ`
intertwine `σ` with `τ`. For every label `a` with `a⁻¹ * κ b * τ a = κ w`, the homomorphism `φ`
induces a bijection of the part of the affine Deligne–Lusztig set of `b` and `w` in the component
with the label `a` and the part of that of `φ b` and `φ w` in the component with the label `ψ a`.
For all other labels the first part is empty
(`TauCeti.ADLV.affineDeligneLusztigPoints_inter_flagComponent_eq_empty`). -/
theorem bijOn_quotientMapₑ_affineDeligneLusztigPoints_inter_flagComponent
    (hφ : φ.comp σ = σ'.comp φ) (hs : Function.Surjective φ) (hκσ : κ.comp σ = τ.comp κ)
    (hκ : κ'.comp φ = ψ.comp κ) (hI : I ≤ κ.ker) (hker : φ.ker ⊓ κ.ker ≤ I)
    (hψ : ψ.ker ≤ φ.ker.map κ) (ha : τ.twistedConjugate (κ b) a = κ w) :
    Set.BijOn ((I.map φ).quotientMapₑ φ (Subgroup.le_comap_map φ I))
      (affineDeligneLusztigPoints σ I b w ∩ flagComponent κ I a)
      (affineDeligneLusztigPoints σ' (I.map φ) (φ b) (φ w) ∩
        flagComponent κ' (I.map φ) (ψ a)) := by
  have hbij := bijOn_quotientMapₑ_flagComponent hs hκ hI hker hψ a
  refine ⟨(mapsTo_quotientMapₑ_affineDeligneLusztigPoints hφ _).inter_inter hbij.mapsTo,
    hbij.injOn.mono Set.inter_subset_right, ?_⟩
  rintro q ⟨hq, hqa⟩
  obtain ⟨_, ⟨g, rfl, rfl⟩, rfl⟩ := hbij.surjOn hqa
  rw [Subgroup.quotientMapₑ_mk,
    mk_map_mem_affineDeligneLusztigPoints_iff_of_twistedConjugate_eq hφ hκσ hI hker ha] at hq
  exact ⟨_, ⟨hq, g, rfl, rfl⟩, rfl⟩

end Component

/-- **Transfer of nonemptiness.** Let `φ` be surjective, let `κ` be a homomorphism to a commutative
group which is trivial on `I` and intertwines `σ` with `τ`, and let `I` contain the intersection of
the kernels of `φ` and `κ`. Suppose that every label of the form `a⁻¹ * τ a` of an element of
`ker φ` is of this form for the label `a` of an element of `ker φ`; in other words, the
`τ`-coinvariants of `κ(ker φ)` embed into those of the group of all labels. This holds if `τ` is the
identity. Then the affine Deligne–Lusztig set of `b` and `w` at level `I` is nonempty if and only if
`κ b` and `κ w` are `τ`-conjugate and the set of `φ b` and `φ w` at level `φ(I)` is nonempty. -/
theorem affineDeligneLusztigPoints_nonempty_iff_exists_twistedConjugate_eq_and_nonempty_map
    [CommGroup A] {κ : H →* A} {τ : A →* A} (hφ : φ.comp σ = σ'.comp φ) (hs : Function.Surjective φ)
    (hκσ : κ.comp σ = τ.comp κ) (hI : I ≤ κ.ker) (hker : φ.ker ⊓ κ.ker ≤ I)
    (hτ : ∀ z ∈ φ.ker, ∀ a, κ z = a⁻¹ * τ a → ∃ z' ∈ φ.ker, κ z = (κ z')⁻¹ * τ (κ z')) :
    (affineDeligneLusztigPoints σ I b w).Nonempty ↔
      (∃ a, τ.twistedConjugate (κ b) a = κ w) ∧
        (affineDeligneLusztigPoints σ' (I.map φ) (φ b) (φ w)).Nonempty := by
  refine ⟨fun h ↦ ⟨exists_twistedConjugate_eq_of_nonempty hκσ hI h,
    (mapsTo_quotientMapₑ_affineDeligneLusztigPoints hφ (I.le_comap_map φ)).nonempty h⟩, ?_⟩
  rintro ⟨⟨a, ha⟩, h⟩
  obtain ⟨z, hz, q, hq⟩ := (affineDeligneLusztigPoints_map_nonempty_iff hφ hs).1 h
  induction q using QuotientGroup.induction_on with | _ g
  have hg := twistedConjugate_eq_of_mk_mem_affineDeligneLusztigPoints hκσ hI hq
  have hmul (x c : A) :
      τ.twistedConjugate (κ b) (x * c) = c⁻¹ * τ c * τ.twistedConjugate (κ b) x := by
    rw [twistedConjugate_mul, mul_right_comm]
  have hz_eq : κ z = (a⁻¹ * κ g)⁻¹ * τ (a⁻¹ * κ g) := mul_right_cancel (b := κ w) <| calc
    κ z * κ w = τ.twistedConjugate (κ b) (a * (a⁻¹ * κ g)) := by
      rw [mul_inv_cancel_left, hg, map_mul]
    _ = (a⁻¹ * κ g)⁻¹ * τ (a⁻¹ * κ g) * κ w := by rw [hmul, ha]
  obtain ⟨z', hz', hzz'⟩ := hτ z hz _ hz_eq
  have hg' : τ.twistedConjugate (κ b) (κ (g * z'⁻¹)) = κ w := mul_left_cancel (a := κ z) <| calc
    κ z * τ.twistedConjugate (κ b) (κ (g * z'⁻¹)) =
        τ.twistedConjugate (κ b) (κ (g * z'⁻¹) * κ z') := by rw [hmul, hzz']
    _ = κ z * κ w := by rw [← map_mul κ, inv_mul_cancel_right, hg, map_mul]
  have hφg : φ (g * z'⁻¹) = φ g := by simp [mem_ker.1 hz']
  refine ⟨(g * z'⁻¹ : H),
    (mk_map_mem_affineDeligneLusztigPoints_iff_of_twistedConjugate_eq hφ hκσ hI hker hg').1 ?_⟩
  rw [hφg, mk_map_mem_affineDeligneLusztigPoints_iff hφ]
  exact ⟨z, hz, hq⟩

end TauCeti.ADLV
