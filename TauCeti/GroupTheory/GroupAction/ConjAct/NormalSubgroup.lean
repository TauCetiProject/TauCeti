/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.IndexNormal

/-!
# Conjugacy classes of homomorphisms into a normal subgroup

Let `N` be a normal subgroup of a group `K`, and let `G` be a monoid. A `K`-conjugacy class of
homomorphisms `G → K` with image in `N` can split into several classes under conjugation by `N`.
The group `K` acts on the `N`-conjugacy classes through `MulAut.conjNormal`, and the classes into
which a `K`-class splits form one orbit of `K`. An `N`-class is fixed by `k : K` when some element
of `k N` centralizes the image of a representative.

If `N` has index two, a `K`-class therefore splits into one or two `N`-classes, and it does not
split exactly when an element outside `N` centralizes the image. No class splits if `N` and the
centre of `K` generate `K`. The first statement applies to the special orthogonal group in the
orthogonal group of an even-dimensional space, the second to an odd-dimensional space.

## Main results

* `MonoidHom.ConjugacyClass.postcomp_subtype_eq_iff`: two `N`-classes become equal in `K` if and
  only if they are conjugate by an element of `K`.
* `MonoidHom.ConjugacyClass.postcomp_conjNormal_eq_self_iff`: the stabilizer of an `N`-class.
* `MonoidHom.conjugacyClass_eq_iff_of_sup_center_eq_top`: if `N ⊔ center K = ⊤`, then
  `K`-conjugate homomorphisms to `K` are `N`-conjugate.
* `MonoidHom.ConjugacyClass.postcomp_subtype_injective_of_sup_center_eq_top`: no class splits if
  `N ⊔ center K = ⊤`.
* `Subgroup.isConj_coe_iff_of_sup_center_eq_top`: the same for conjugacy classes of elements.
* `MonoidHom.ConjugacyClass.preimage_postcomp_subtype_of_index_eq_two`: for `N` of index two, the
  `N`-classes in the `K`-class of `c` are `c` and its conjugate by an element outside `N`.
* `MonoidHom.ConjugacyClass.ncard_preimage_postcomp_subtype_eq_one_iff` and
  `MonoidHom.ConjugacyClass.ncard_preimage_postcomp_subtype_eq_two_iff`: the number of these
  classes in terms of the centralizer of the image.
-/

public section

/-- If a subgroup `N` and the centre of `K` generate `K`, then two homomorphisms to `K` that
are conjugate are conjugate by an element of `N`. -/
theorem MonoidHom.conjugacyClass_eq_iff_of_sup_center_eq_top {G K : Type*} [Monoid G] [Group K]
    {N : Subgroup K} (h : N ⊔ Subgroup.center K = ⊤) {φ ψ : G →* K} :
    φ.conjugacyClass = ψ.conjugacyClass ↔
      ∃ n : N, φ = (MulAut.conj (n : K)).toMonoidHom.comp ψ := by
  refine conjugacyClass_eq_iff.trans ⟨?_, fun ⟨n, hn⟩ ↦ ⟨n, hn⟩⟩
  rintro ⟨k, rfl⟩
  obtain ⟨n, hn, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (h.ge (Subgroup.mem_top k))
  refine ⟨⟨n, hn⟩, MonoidHom.ext fun g ↦ ?_⟩
  simp [mul_assoc, ← Subgroup.mem_center_iff.mp hz (ψ g)]

/-- If a subgroup `N` and the centre of `K` generate `K`, then two elements of `N` are conjugate in
`K` exactly when they are conjugate in `N`. -/
theorem Subgroup.isConj_coe_iff_of_sup_center_eq_top {K : Type*} [Group K] {N : Subgroup K}
    (h : N ⊔ center K = ⊤) {x y : N} : IsConj (x : K) y ↔ IsConj x y := by
  refine ⟨fun hxy ↦ ?_, N.subtype.map_isConj⟩
  obtain ⟨k, hk⟩ := isConj_iff.mp hxy
  obtain ⟨n, hn, z, hz, rfl⟩ := mem_sup_of_normal_right.mp (h.ge (mem_top k))
  refine isConj_iff.mpr ⟨⟨n, hn⟩, Subtype.ext ?_⟩
  simpa [mul_assoc, ← mem_center_iff.mp hz (x : K)] using hk

namespace MonoidHom.ConjugacyClass

variable {G K : Type*} [Monoid G] [Group K] {N : Subgroup K}

/-- If `N` and the centre of `K` generate `K`, then two homomorphisms into `N` that are conjugate
in `K` are already conjugate in `N`. -/
theorem postcomp_subtype_injective_of_sup_center_eq_top (h : N ⊔ Subgroup.center K = ⊤) :
    Function.Injective (postcomp N.subtype : ConjugacyClass G N → ConjugacyClass G K) := by
  refine fun c d ↦ c.induction_on fun φ ↦ d.induction_on fun ψ hφψ ↦ ?_
  rw [postcomp_conjugacyClass, postcomp_conjugacyClass,
    conjugacyClass_eq_iff_of_sup_center_eq_top h] at hφψ
  obtain ⟨n, hn⟩ := hφψ
  exact conjugacyClass_eq_iff.mpr ⟨n, MonoidHom.ext fun g ↦ Subtype.ext <| by
    simpa using DFunLike.congr_fun hn g⟩

section Normal

variable [N.Normal]

/-- Conjugating an `N`-class by an element of `K` does not change the `K`-class it generates. -/
@[simp]
theorem postcomp_subtype_postcomp_conjNormal (k : K) (c : ConjugacyClass G N) :
    postcomp N.subtype (postcomp ((MulAut.conjNormal k : MulAut N) : N →* N) c) =
      postcomp N.subtype c := by
  refine c.induction_on fun φ ↦ ?_
  simp only [postcomp_conjugacyClass]
  exact conjugacyClass_eq_iff.mpr ⟨k, by ext; simp⟩

/-- Conjugation by a product is successive conjugation. -/
theorem postcomp_conjNormal_mul (k l : K) (c : ConjugacyClass G N) :
    postcomp ((MulAut.conjNormal (k * l) : MulAut N) : N →* N) c =
      postcomp ((MulAut.conjNormal k : MulAut N) : N →* N)
        (postcomp ((MulAut.conjNormal l : MulAut N) : N →* N) c) := by
  rw [← postcomp_comp, map_mul]
  exact congrArg (postcomp · c) (by ext; simp)

/-- Two `N`-conjugacy classes of homomorphisms generate the same `K`-conjugacy class if and only if
they are conjugate by an element of `K`. -/
theorem postcomp_subtype_eq_iff {c d : ConjugacyClass G N} :
    postcomp N.subtype c = postcomp N.subtype d ↔
      ∃ k : K, c = postcomp ((MulAut.conjNormal k : MulAut N) : N →* N) d := by
  refine ⟨?_, ?_⟩
  · refine c.induction_on fun φ ↦ d.induction_on fun ψ h ↦ ?_
    simp only [postcomp_conjugacyClass] at h ⊢
    obtain ⟨k, hk⟩ := conjugacyClass_eq_iff.mp h
    refine ⟨k, congrArg _ (MonoidHom.ext fun g ↦ Subtype.ext ?_)⟩
    simpa using DFunLike.congr_fun hk g
  · rintro ⟨k, rfl⟩
    exact postcomp_subtype_postcomp_conjNormal k d

/-- An element `k` of `K` fixes the `N`-conjugacy class of `φ` if and only if an element of `k N`
centralizes the image of `φ`. -/
theorem postcomp_conjNormal_eq_self_iff {φ : G →* N} {k : K} :
    postcomp ((MulAut.conjNormal k : MulAut N) : N →* N) φ.conjugacyClass = φ.conjugacyClass ↔
      ∃ z ∈ Subgroup.centralizer (Set.range (N.subtype.comp φ)), k⁻¹ * z ∈ N := by
  have hconj (n : N) : ((MulAut.conjNormal k : MulAut N) : N →* N).comp φ =
      (MulAut.conj n).toMonoidHom.comp φ ↔ ∀ g, k * φ g * k⁻¹ = n * φ g * (n : K)⁻¹ := by
    simp [MonoidHom.ext_iff, Subtype.ext_iff]
  simp only [postcomp_conjugacyClass, conjugacyClass_eq_iff, hconj, Subgroup.mem_centralizer_iff,
    Set.forall_mem_range, MonoidHom.comp_apply, Subgroup.subtype_apply]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(n : K)⁻¹ * k, fun g ↦ ?_, ?_⟩
    · rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← hn,
        inv_mul_cancel_right]
    · rw [← mul_assoc]
      exact ‹N.Normal›.conj_mem' _ (inv_mem n.property) k
  · rintro ⟨z, hz, hzN⟩
    refine ⟨⟨k * z⁻¹, ?_⟩, fun g ↦ ?_⟩
    · simpa [mul_assoc] using ‹N.Normal›.conj_mem _ (inv_mem hzN) k
    · calc k * φ g * k⁻¹ = k * (z⁻¹ * (z * φ g)) * k⁻¹ := by rw [inv_mul_cancel_left]
        _ = k * z⁻¹ * φ g * (k * z⁻¹)⁻¹ := by
          rw [← hz g]
          simp only [mul_assoc, mul_inv_rev, inv_inv]

/-- Elements of `N` fix every `N`-conjugacy class. -/
@[simp]
theorem postcomp_conjNormal_of_mem {n : K} (hn : n ∈ N) (c : ConjugacyClass G N) :
    postcomp ((MulAut.conjNormal n : MulAut N) : N →* N) c = c :=
  c.induction_on fun _ ↦ postcomp_conjNormal_eq_self_iff.mpr
    ⟨1, one_mem _, by simpa using inv_mem hn⟩

end Normal

section IndexTwo

/-- If `N` has index two and `r` is not in `N`, then the `N`-classes that generate the same
`K`-class as `c` are `c` and its conjugate by `r`. -/
theorem preimage_postcomp_subtype_of_index_eq_two [N.Normal] (hN : N.index = 2) {r : K}
    (hr : r ∉ N) (c : ConjugacyClass G N) :
    postcomp N.subtype ⁻¹' {postcomp N.subtype c} =
      {c, postcomp ((MulAut.conjNormal r : MulAut N) : N →* N) c} := by
  ext d
  rw [Set.mem_preimage, Set.mem_singleton_iff, postcomp_subtype_eq_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    by_cases hk : k ∈ N
    · exact .inl (postcomp_conjNormal_of_mem hk c)
    · right
      have hrk : r⁻¹ * k ∈ N := by simpa [Subgroup.mul_mem_iff_of_index_two hN, hr] using hk
      rw [← mul_inv_cancel_left r k, postcomp_conjNormal_mul, postcomp_conjNormal_of_mem hrk]
  · rintro (rfl | rfl)
    exacts [⟨1, (postcomp_conjNormal_of_mem (one_mem N) d).symm⟩, ⟨r, rfl⟩]

/-- If `N` has index two and `r` is not in `N`, then `r` fixes the `N`-class of `φ` if and only if
an element outside `N` centralizes the image of `φ`. -/
theorem postcomp_conjNormal_eq_self_iff_of_index_eq_two [N.Normal] (hN : N.index = 2) {r : K}
    (hr : r ∉ N) {φ : G →* N} :
    postcomp ((MulAut.conjNormal r : MulAut N) : N →* N) φ.conjugacyClass = φ.conjugacyClass ↔
      ¬ Subgroup.centralizer (Set.range (N.subtype.comp φ)) ≤ N := by
  simp only [postcomp_conjNormal_eq_self_iff, not_le_iff_exists_mem_notMem,
    Subgroup.mul_mem_iff_of_index_two hN, inv_mem_iff, hr, false_iff]

/-- If `N` has index two, then every `K`-class of homomorphisms with image in `N` consists of one or
two `N`-classes. -/
theorem ncard_preimage_postcomp_subtype_eq_one_or_two (hN : N.index = 2) (c : ConjugacyClass G N) :
    (postcomp N.subtype ⁻¹' {postcomp N.subtype c}).ncard = 1 ∨
      (postcomp N.subtype ⁻¹' {postcomp N.subtype c}).ncard = 2 := by
  have := Subgroup.normal_of_index_eq_two hN
  obtain ⟨r, hr⟩ := SetLike.exists_notMem_of_ne_top N (by rintro rfl; simp at hN)
  rw [preimage_postcomp_subtype_of_index_eq_two hN hr]
  rcases eq_or_ne c (postcomp ((MulAut.conjNormal r : MulAut N) : N →* N) c) with h | h
  · rw [← h, Set.pair_eq_singleton, Set.ncard_singleton]
    exact .inl rfl
  · exact .inr (Set.ncard_pair h)

/-- If `N` has index two, then the `K`-class of `φ` is a single `N`-class if and only if an element
outside `N` centralizes the image of `φ`. -/
theorem ncard_preimage_postcomp_subtype_eq_one_iff (hN : N.index = 2) {φ : G →* N} :
    (postcomp N.subtype ⁻¹' {postcomp N.subtype φ.conjugacyClass}).ncard = 1 ↔
      ¬ Subgroup.centralizer (Set.range (N.subtype.comp φ)) ≤ N := by
  have := Subgroup.normal_of_index_eq_two hN
  obtain ⟨r, hr⟩ := SetLike.exists_notMem_of_ne_top N (by rintro rfl; simp at hN)
  rw [preimage_postcomp_subtype_of_index_eq_two hN hr,
    ← postcomp_conjNormal_eq_self_iff_of_index_eq_two hN hr]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Set.pair_eq_singleton, Set.ncard_singleton]⟩
  by_contra hne
  rw [Set.ncard_pair (Ne.symm hne)] at h
  omega

/-- If `N` has index two, then the `K`-class of `φ` splits into two `N`-classes if and only if the
centralizer of the image of `φ` is contained in `N`. -/
theorem ncard_preimage_postcomp_subtype_eq_two_iff (hN : N.index = 2) {φ : G →* N} :
    (postcomp N.subtype ⁻¹' {postcomp N.subtype φ.conjugacyClass}).ncard = 2 ↔
      Subgroup.centralizer (Set.range (N.subtype.comp φ)) ≤ N := by
  have h₁ := ncard_preimage_postcomp_subtype_eq_one_or_two hN φ.conjugacyClass
  have h₂ := ncard_preimage_postcomp_subtype_eq_one_iff hN (φ := φ)
  rw [← not_iff_not, ← h₂]
  omega

end IndexTwo

end MonoidHom.ConjugacyClass
