/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group
import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Trivial-intersection subgroups and Frobenius complements

A subgroup `H` of `G` is called a **trivial-intersection subgroup** here when `H ⊓ g H g⁻¹ = ⊥`
whenever `g ∉ H`. This is the condition that `H` is *malnormal*: a nonidentity element of `H` is
conjugated out of `H` by every `g ∉ H`. It is stronger than the usual trivial-intersection
condition, which asks only that `H` meet each of its distinct conjugates trivially: a proper
nontrivial normal subgroup satisfies the usual condition and not this one. A **Frobenius
complement** is such a subgroup that is in addition proper and nontrivial, and `G` is then called a
Frobenius group with complement `H`.

The elementwise form is the definition taken here, because it is what every proof uses; the
lattice form is `TauCeti.isTISubgroup_iff_inf_conj_smul_eq_bot`.

Alongside the subgroup notion there is a set-level one.  A **trivial-intersection set** for `H` is
a subset `S ⊆ H` normalized by `H` whose distinct `G`-conjugates are pairwise disjoint.  The
example that matters is the nonidentity part `H# = (H : Set G) \ {1}` of a Frobenius complement
(`TauCeti.IsFrobeniusComplement.isTISet_diff_one`).  Because the conjugates of such an `S` depend
only on the coset of the conjugator and distinct cosets give disjoint conjugates, the elements they
cover between them are indexed bijectively by the pairs (a coset of `H`, an element of `S`).  That
bijection is the `Set.ncard` identity `(Group.conjugatesOfSet S).ncard = |G : H| · |S|`
(`TauCeti.IsTISet.ncard_conjugatesOfSet`), which counts the covered elements when the parametrizing
sets are finite — `H` of finite index and `S` finite — and reads `0` on an infinite side otherwise;
that count is what makes the Frobenius kernel of `TauCeti/GroupTheory/FrobeniusKernel.lean` come
out with `|G : H|` elements.

A class function on `H` supported on such an `S` induces to `G` without changing its norm, as long
as the order of `G` is invertible in the coefficient field `k` (`IsUnit (Nat.card G : k)`, as
everywhere in this theory, because induction divides by that order).  That is the input to the
exceptional-character argument for Frobenius's theorem.  That induction statement is
`TauCeti.characterPairing_ind_ind_of_isTISet`, in
`TauCeti/RepresentationTheory/Induction/TrivialIntersection.lean`.

A concrete Frobenius group is normally presented the other way round, as a semidirect product
`G = N ⋊ H` with `H` acting on `N` without nonidentity fixed points, and that presentation is
enough: `TauCeti.isTISubgroup_of_sup_eq_top_of_fixedPointFree` reads the trivial-intersection
condition off it, needing only `N ⊔ H = ⊤`, since the fixed-point hypothesis already forces
`N ⊓ H = ⊥`.
Conjugation by an element `g = n · t` outside `H` is conjugation by its `H`-part `t`, which stays
inside `H`, followed by conjugation by its `N`-part `n`; so an element of `H` conjugated back into
`H` commutes with `n`, and the fixed-point hypothesis leaves only the identity.  That is the
recognition criterion a concrete Frobenius group is checked with, and
`TauCeti.IsTISubgroup.coe_eq_frobeniusKernel_of_isComplement'` completes it by identifying `N`
with the Frobenius kernel.

## Main definitions

* `TauCeti.IsTISubgroup`: `H` meets `g H g⁻¹` trivially for every `g ∉ H`.
* `TauCeti.IsTISet`: `S` is a trivial-intersection set relative to `H`.
* `TauCeti.IsFrobeniusComplement`: `H` is a proper nontrivial trivial-intersection subgroup.

## Main results

* `TauCeti.isTISubgroup_iff_inf_conj_smul_eq_bot`: the lattice form of the definition.
* `TauCeti.isTISubgroup_stabilizer_iff`: a point stabilizer is a trivial-intersection subgroup
  exactly when only the identity fixes the point and another point of its orbit.
* `TauCeti.IsTISubgroup.normalizer_eq_self`: a nontrivial trivial-intersection subgroup is
  self-normalizing.
* `TauCeti.IsTISubgroup.index_eq_zero_or_one_of_infinite`: in an infinite group a
  trivial-intersection subgroup has index `0` or `1`.
* `TauCeti.IsTISubgroup.mem_of_conj_eq_self` and
  `TauCeti.IsTISubgroup.centralizer_singleton_le`: the centralizer of a nonidentity element of a
  trivial-intersection subgroup is contained in that subgroup.
* `TauCeti.IsTISubgroup.isTISet`: an `H`-invariant subset of `H` avoiding the identity is a
  trivial-intersection set, and in particular so is the nonidentity part of `H`.
* `TauCeti.isTISet_normalizer_of_le_zpowers`: if a finite subgroup `U` lies in `⟨k⟩` for every `k`
  in a set `S` normalized by `N_G(U)`, then `S` is a trivial-intersection set for `N_G(U)`.
* `TauCeti.IsTISet.one_notMem`: conversely, a trivial-intersection set for a proper subgroup
  avoids the identity.
* `TauCeti.IsTISet.normalizer_eq`: a nonempty trivial-intersection set has normalizer its
  subgroup.
* `TauCeti.IsTISet.ncard_conjugatesOfSet`: the `Set.ncard` identity
  `(Group.conjugatesOfSet S).ncard = |G : H| · |S|`, an actual count of the elements the conjugates
  of a trivial-intersection set cover when `H` has finite index and `S` is finite.
* `TauCeti.isTISubgroup_of_sup_eq_top_of_fixedPointFree`: **a supplement to a normal subgroup
  on which it acts without nonidentity fixed points is a trivial-intersection subgroup**, with
  `TauCeti.isFrobeniusComplement_of_sup_eq_top_of_fixedPointFree` its bundled form for a proper
  nontrivial `H`.

## Implementation notes

The count `TauCeti.IsTISet.ncard_conjugatesOfSet` is proved through a map *into* `G` out of
`(G ⧸ H) × S`, rather than through an `Equiv` onto `Group.conjugatesOfSet S`, because the two facts
it is used through are cleaner apart than bundled: that its range is the set of conjugates uses only
that `S` is normalized by `H`, while its injectivity is exactly the disjointness of the distinct
conjugates.  The coset representatives are `Quotient.out`, so the map is noncomputable and needs no
well-definedness argument; the price is that hitting a conjugate has to move a witness `x` to
`(x H).out` by `QuotientGroup.mk_out_eq_mul`, conjugating the element of `S` along the way.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 7.
-/

public section

namespace TauCeti

open scoped Pointwise

variable {G : Type*} [Group G] {H : Subgroup G} {S : Set G}

/-! ### Trivial-intersection subgroups -/

/-- **A trivial-intersection subgroup**, in the strong sense of a malnormal subgroup: `H` meets
`g H g⁻¹` trivially for every `g ∉ H`. The usual trivial-intersection condition asks this only when
`g H g⁻¹ ≠ H`, so it is weaker: a proper nontrivial normal subgroup satisfies it and is not
malnormal. The definition is stated elementwise: only the identity of `H` can be conjugated back
into `H` by an element outside `H`; `TauCeti.isTISubgroup_iff_inf_conj_smul_eq_bot` is the
equivalent statement `H ⊓ g H g⁻¹ = ⊥` about the subgroup lattice. -/
def IsTISubgroup (H : Subgroup G) : Prop :=
  ∀ ⦃g x : G⦄, g ∉ H → x ∈ H → g * x * g⁻¹ ∈ H → x = 1

/-- The defining elementwise condition for a trivial-intersection subgroup. -/
theorem isTISubgroup_iff :
    IsTISubgroup H ↔ ∀ ⦃g x : G⦄, g ∉ H → x ∈ H → g * x * g⁻¹ ∈ H → x = 1 := Iff.rfl

namespace IsTISubgroup

/-- The whole group is malnormal. -/
theorem top : IsTISubgroup (⊤ : Subgroup G) := by
  intro g _ hg _ _
  exact absurd (Subgroup.mem_top g) hg

/-- The trivial subgroup is malnormal. -/
theorem bot : IsTISubgroup (⊥ : Subgroup G) := by
  intro _ _ _ hx _
  exact Subgroup.mem_bot.mp hx

/-- The defining property of a trivial-intersection subgroup, as a named lemma. -/
theorem eq_one (hH : IsTISubgroup H) {g x : G} (hg : g ∉ H) (hx : x ∈ H)
    (hgx : g * x * g⁻¹ ∈ H) : x = 1 :=
  hH hg hx hgx

/-- A nonidentity element of a trivial-intersection subgroup is conjugated out of it by every
element outside it. -/
theorem conj_notMem (hH : IsTISubgroup H) {g x : G} (hg : g ∉ H) (hx : x ∈ H) (hx1 : x ≠ 1) :
    g * x * g⁻¹ ∉ H :=
  fun h => hx1 (hH hg hx h)

/-- **A nontrivial trivial-intersection subgroup is self-normalizing.**  An element of the
normalizer conjugates a chosen nonidentity element of `H` back into `H`, so it cannot lie outside
`H`. -/
theorem normalizer_eq_self (hH : IsTISubgroup H) (hne : H ≠ ⊥) :
    Subgroup.normalizer (H : Set G) = H := by
  refine le_antisymm (fun g hg => ?_) Subgroup.le_normalizer
  obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  by_contra hgH
  exact hx1 (Subtype.ext (hH hgH hx ((Subgroup.mem_normalizer_iff.mp hg x).mp hx)))

/-- **An element commuting with a nonidentity element of a trivial-intersection subgroup lies in
that subgroup**, in conjugation form; the inclusion form is
`TauCeti.IsTISubgroup.centralizer_singleton_le`. -/
theorem mem_of_conj_eq_self (hH : IsTISubgroup H) {g x : G} (hx : x ∈ H) (hx1 : x ≠ 1)
    (hgx : g * x * g⁻¹ = x) : g ∈ H := by
  by_contra hg
  refine hH.conj_notMem hg hx hx1 ?_
  rw [hgx]
  exact hx

/-- **The centralizer of a nonidentity element of a trivial-intersection subgroup is contained in
it**, the inclusion form of `TauCeti.IsTISubgroup.mem_of_conj_eq_self`.  So the centralizers of the
nonidentity elements of `H` are as small as `H` itself allows, which is what makes the conjugation
action of `H` on the nonidentity part of its Frobenius kernel free. -/
theorem centralizer_singleton_le (hH : IsTISubgroup H) {x : G} (hx : x ∈ H) (hx1 : x ≠ 1) :
    Subgroup.centralizer {x} ≤ H := by
  intro g hg
  rw [Subgroup.mem_centralizer_singleton_iff] at hg
  refine hH.mem_of_conj_eq_self hx hx1 ?_
  rw [hg]
  group

/-- The preimage of a malnormal subgroup under an injective homomorphism is malnormal. -/
theorem comap {K : Type*} [Group K] (hH : IsTISubgroup H) (f : K →* G)
    (hf : Function.Injective f) : IsTISubgroup (H.comap f) := by
  intro g x hg hx hgx
  apply hf
  have hfg : f g ∉ H := by simpa only [Subgroup.mem_comap] using hg
  have hfx : f x ∈ H := Subgroup.mem_comap.mp hx
  have hfgx : f g * f x * (f g)⁻¹ ∈ H := by
    simpa only [Subgroup.mem_comap, map_mul, map_inv] using hgx
  simpa only [map_one] using hH hfg hfx hfgx

/-- If `y⁻¹ * h * y` and `y'⁻¹ * h * y'` both lie in a malnormal subgroup `H` for the same
nonidentity element `h`, then `y` and `y'` lie in the same left coset of `H`. -/
theorem inv_mul_mem_of_inv_mul_mul_mem (hH : IsTISubgroup H) {h y y' : G} (hh : h ≠ 1)
    (hy : y⁻¹ * h * y ∈ H) (hy' : y'⁻¹ * h * y' ∈ H) : y⁻¹ * y' ∈ H := by
  by_contra hnot
  refine hH.conj_notMem hnot hy' (fun h1 => hh ?_) ?_
  · simpa [mul_assoc] using congrArg (fun z => y' * z * y'⁻¹) h1
  · convert hy using 1; group

/-- Distinct integer powers of an element of infinite order outside a malnormal subgroup lie
in distinct left cosets of that subgroup. -/
theorem eq_of_inv_zpow_mul_zpow_mem (hH : IsTISubgroup H) {v : G} (hv : v ∉ H)
    (hvo : ¬IsOfFinOrder v) {n n' : ℤ} (h : (v ^ n)⁻¹ * v ^ n' ∈ H) : n = n' := by
  by_contra hne
  rw [← zpow_neg, ← zpow_add, neg_add_eq_sub] at h
  have hd : v ^ (n' - n) ≠ 1 := fun h1 => hne (sub_eq_zero.1
    (injective_zpow_iff_not_isOfFinOrder.2 hvo (h1.trans (zpow_zero v).symm))).symm
  exact hv (hH.centralizer_singleton_le h hd
    (Subgroup.mem_centralizer_singleton_iff.2 (Commute.self_zpow v _).eq))

/-- Let `v` be an element of infinite order outside a malnormal subgroup `H`. On a finite index
set `s`, for a finite set `T` of prescribed elements, powers `v ^ m x` can be chosen so that
`(v ^ m x)⁻¹ * h * v ^ m x' ∉ H` for all `x, x' ∈ s` and every nonidentity `h ∈ T`, and also
for `h = 1` whenever `x ≠ x'`; the latter says that distinct indices give distinct left cosets
of `H`. -/
theorem exists_inv_pow_mul_mul_pow_notMem (hH : IsTISubgroup H) {ι : Type*} {v : G}
    (hv : v ∉ H) (hvo : ¬IsOfFinOrder v) (s : Finset ι) (T : Set G) (hT : T.Finite) :
    ∃ m : ι → ℕ, ∀ x ∈ s, ∀ x' ∈ s, ∀ h : G, (h = 1 ∧ x ≠ x' ∨ h ∈ T ∧ h ≠ 1) →
      (v ^ m x)⁻¹ * h * v ^ m x' ∉ H := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, hm⟩ := ih
    -- Each condition on the new conjugator `v ^ n` excludes at most one `n`.
    have hsub : ∀ P : ℕ → Prop,
        (∀ n n', P n → P n' → (v ^ n)⁻¹ * v ^ n' ∈ H) → {n | P n}.Finite :=
      fun P hP => Set.Subsingleton.finite fun n hn n' hn' => by
        have heq := hH.eq_of_inv_zpow_mul_zpow_mem hv hvo
          (n := (n : ℤ)) (n' := (n' : ℤ)) (by simpa only [zpow_natCast] using hP n n' hn hn')
        exact_mod_cast heq
    have hT1 : (insert 1 T).Finite := hT.insert 1
    have hfin : ((⋃ x' ∈ (s : Set ι), ⋃ h ∈ insert 1 T,
          {n | (v ^ n)⁻¹ * h * v ^ m x' ∈ H}) ∪
        (⋃ x' ∈ (s : Set ι), ⋃ h ∈ insert 1 T,
          {n | (v ^ m x')⁻¹ * h * v ^ n ∈ H}) ∪
        ⋃ h ∈ T \ {1}, {n | (v ^ n)⁻¹ * h * v ^ n ∈ H}).Finite := by
      refine .union (.union ?_ ?_) ?_
      · refine s.finite_toSet.biUnion fun x' _ => hT1.biUnion fun h _ =>
          hsub _ fun n n' hn hn' => ?_
        convert H.mul_mem hn (H.inv_mem hn') using 1
        group
      · refine s.finite_toSet.biUnion fun x' _ => hT1.biUnion fun h _ =>
          hsub _ fun n n' hn hn' => ?_
        convert H.mul_mem (H.inv_mem hn) hn' using 1
        group
      · exact hT.sdiff.biUnion fun h hh =>
          hsub _ fun n n' hn hn' => hH.inv_mul_mem_of_inv_mul_mul_mem hh.2 hn hn'
    obtain ⟨n, hn⟩ := hfin.exists_notMem
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_insert_iff, Finset.mem_coe,
      Set.mem_sdiff, Set.mem_singleton_iff, not_or, not_exists] at hn
    obtain ⟨⟨hn₁, hn₂⟩, hn₃⟩ := hn
    refine ⟨Function.update m a n, fun x hx x' hx' h hh => ?_⟩
    have hT' : h = 1 ∨ h ∈ T := hh.imp And.left And.left
    rw [Finset.mem_insert] at hx hx'
    have hxa : ∀ y ∈ s, y ≠ a := fun y hy hya => ha (hya ▸ hy)
    rcases hx with rfl | hx <;> rcases hx' with rfl | hx'
    · obtain ⟨hh, h1⟩ := hh.resolve_left fun h => h.2 rfl
      simpa using hn₃ h ⟨hh, h1⟩
    · simpa [hxa x' hx'] using hn₁ x' hx' h hT'
    · simpa [hxa x hx] using hn₂ x hx h hT'
    · simpa [hxa x hx, hxa x' hx'] using hm x hx x' hx' h hh

/-- **A trivial-intersection subgroup of an infinite group has index `0` or `1`.**  A proper
subgroup of finite index meets each of its conjugates in a subgroup of finite index, which is
infinite in an infinite group and so cannot be trivial. -/
theorem index_eq_zero_or_one_of_infinite [Infinite G] (hH : IsTISubgroup H) :
    H.index = 0 ∨ H.index = 1 := by
  by_contra hcon
  push Not at hcon
  have : H.FiniteIndex := ⟨hcon.1⟩
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra hall
    push Not at hall
    exact hcon.2 (Subgroup.index_eq_one.2 (eq_top_iff.2 fun x _ => hall x))
  have hKinf : ¬ Finite ↥(H ⊓ H.comap (MulAut.conj g).toMonoidHom) := fun hfin =>
    (Subgroup.finite_iff_finite_and_finiteIndex _).2 ⟨hfin, inferInstance⟩ |>.false
  have hne : H ⊓ H.comap (MulAut.conj g).toMonoidHom ≠ ⊥ := fun hbot => by
    rw [hbot] at hKinf
    exact hKinf inferInstance
  obtain ⟨⟨x, hxK⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
  rw [Subgroup.mem_inf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hxK
  exact Subtype.coe_ne_coe.2 hx1 (hH hg hxK.1 hxK.2)

end IsTISubgroup

/-- **The lattice form of the trivial-intersection condition**: `H` meets each conjugate
`g H g⁻¹` with `g ∉ H` in the trivial subgroup.  This is the usual form of malnormality; the
elementwise `TauCeti.IsTISubgroup` is the form the proofs use. -/
theorem isTISubgroup_iff_inf_conj_smul_eq_bot :
    IsTISubgroup H ↔ ∀ g : G, g ∉ H → H ⊓ MulAut.conj g • H = ⊥ := by
  have key : ∀ g y : G, y ∈ MulAut.conj g • H ↔ g⁻¹ * y * g ∈ H := by
    intro g y
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp [MulAut.smul_def]
  constructor
  · intro hH g hg
    refine (Subgroup.eq_bot_iff_forall _).mpr fun y hy => ?_
    obtain ⟨hyH, hyc⟩ := Subgroup.mem_inf.mp hy
    exact hH (g := g⁻¹) (by simpa using hg) hyH (by simpa using (key g y).mp hyc)
  · intro hH g x hg hx hgx
    have hmem : g * x * g⁻¹ ∈ H ⊓ MulAut.conj g • H :=
      Subgroup.mem_inf.mpr ⟨hgx, (key g _).mpr (by simpa [mul_assoc] using hx)⟩
    have h1 : g * x * g⁻¹ = 1 := (Subgroup.eq_bot_iff_forall _).mp (hH g hg) _ hmem
    exact mul_eq_left.mp (mul_inv_eq_one.mp h1)

/-- **Point stabilizers as trivial-intersection subgroups.** For a group acting on a type, the
stabilizer of a point `a` is a trivial-intersection subgroup if and only if the identity is the
only element fixing both `a` and another point of the orbit of `a`. -/
theorem isTISubgroup_stabilizer_iff {α : Type*} [MulAction G α] {a : α} :
    IsTISubgroup (MulAction.stabilizer G a) ↔
      ∀ ⦃g : G⦄ ⦃x : α⦄, x ∈ MulAction.orbit G a → x ≠ a → g • a = a → g • x = x → g = 1 := by
  simp only [isTISubgroup_iff, MulAction.mem_stabilizer_iff]
  refine ⟨?_, fun h k g hk hg hkg ↦ h (MulAction.mem_orbit a k⁻¹)
    (fun hka ↦ hk (inv_smul_eq_iff.mp hka).symm) hg (eq_inv_smul_iff.mpr ?_)⟩
  · rintro h g _ ⟨k, rfl⟩ hk hg hgk
    refine h (g := k⁻¹) (fun hka ↦ hk (inv_smul_eq_iff.mp hka).symm) hg ?_
    rw [inv_inv, mul_smul, mul_smul, hgk, inv_smul_smul]
  · rwa [mul_smul, mul_smul] at hkg

/-! ### Trivial-intersection sets -/

/-- **A trivial-intersection set** for `H`: a subset of `H`, normalized by `H`, whose
`G`-conjugates by elements outside `H` are disjoint from it.  Since conjugation by an element of
`H` fixes `S`, the conjugates of `S` are indexed by the cosets of `H`, and the condition says that
the distinct ones are pairwise disjoint.

The motivating example is the nonidentity part `(H : Set G) \ {1}` of a trivial-intersection
subgroup (`TauCeti.IsTISubgroup.isTISet_diff_one`). -/
structure IsTISet (S : Set G) (H : Subgroup G) : Prop where
  /-- A trivial-intersection set is contained in its subgroup. -/
  subset : S ⊆ (H : Set G)
  /-- A trivial-intersection set is normalized by its subgroup. -/
  conj_mem : ∀ h ∈ H, ∀ x ∈ S, h * x * h⁻¹ ∈ S
  /-- Conjugating a trivial-intersection set by an element outside its subgroup moves it off
  itself. -/
  disjoint_conj : ∀ g : G, g ∉ H → ∀ x ∈ S, g * x * g⁻¹ ∉ S

namespace IsTISet

/-- The image of a trivial-intersection set under conjugation by an element of its subgroup is the
set itself; the two inclusions come from `TauCeti.IsTISet.conj_mem` at `h` and at `h⁻¹`. -/
theorem conj_image_eq (hS : IsTISet S H) {h : G} (hh : h ∈ H) :
    (fun x => h * x * h⁻¹) '' S = S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hS.conj_mem h hh x hx
  · intro x hx
    refine ⟨h⁻¹ * x * h, ?_, ?_⟩
    · simpa using hS.conj_mem h⁻¹ (H.inv_mem hh) x hx
    · group

/-- **Distinct conjugates of a trivial-intersection set are disjoint**, in the form the name of the
notion refers to. -/
theorem disjoint_conj_image (hS : IsTISet S H) {g : G} (hg : g ∉ H) :
    Disjoint ((fun x => g * x * g⁻¹) '' S) S :=
  Set.disjoint_left.mpr <| by
    rintro _ ⟨x, hx, rfl⟩
    exact hS.disjoint_conj g hg x hx

/-- **A trivial-intersection set for a proper subgroup avoids the identity.**  The identity is
fixed by every conjugation, so it could not be moved off the set. -/
theorem one_notMem (hS : IsTISet S H) (hH : H ≠ ⊤) : (1 : G) ∉ S := by
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
    by_contra h
    exact hH ((Subgroup.eq_top_iff' H).mpr (by simpa using h))
  intro h1
  exact hS.disjoint_conj g hg 1 h1 (by simpa using h1)

/-- **A nonempty trivial-intersection set has normalizer its subgroup.**  The subgroup normalizes
the set by `TauCeti.IsTISet.conj_image_eq`, and an element outside it moves any point of the set
off the set.  Nonemptiness is needed: every element normalizes `∅`. -/
theorem normalizer_eq (hS : IsTISet S H) (hS0 : S.Nonempty) : Subgroup.normalizer S = H := by
  refine le_antisymm (fun g hg => ?_) fun h hh =>
    Subgroup.mem_normalizer_iff_conj_image_eq.2 (hS.conj_image_eq hh)
  obtain ⟨s, hs⟩ := hS0
  by_contra hgH
  exact hS.disjoint_conj g hgH s hs ((Subgroup.mem_set_normalizer_iff.1 hg s).1 hs)

end IsTISet

/-- **An `H`-invariant subset of `H` avoiding the identity is a trivial-intersection set.**  This
is where the trivial-intersection condition on the subgroup does the work: an element of `S`
conjugated by some `g ∉ H` back into `H` would have to be the identity. -/
theorem IsTISubgroup.isTISet (hH : IsTISubgroup H) (hS : S ⊆ (H : Set G)) (h1 : (1 : G) ∉ S)
    (hconj : ∀ h ∈ H, ∀ x ∈ S, h * x * h⁻¹ ∈ S) : IsTISet S H where
  subset := hS
  conj_mem := hconj
  disjoint_conj _g hg _x hx hmem :=
    hH.conj_notMem hg (hS hx) (fun h => h1 (h ▸ hx)) (hS hmem)

/-- **The nonidentity part of a trivial-intersection subgroup is a trivial-intersection set.**
This is the set `H#` the exceptional-character argument induces from. -/
theorem IsTISubgroup.isTISet_diff_one (hH : IsTISubgroup H) :
    IsTISet ((H : Set G) \ {1}) H := by
  refine hH.isTISet Set.sdiff_subset (by simp) fun h hh x hx => ⟨?_, ?_⟩
  · exact H.mul_mem (H.mul_mem hh hx.1) (H.inv_mem hh)
  · simp only [Set.mem_singleton_iff]
    intro hcon
    exact hx.2 (mul_eq_left.mp (mul_inv_eq_one.mp hcon))

/-- **A set of elements whose cyclic subgroups all contain a fixed finite subgroup `U` is a
trivial-intersection set for `N_G(U)`**, as soon as `N_G(U)` normalizes it. If `k` and `g k g⁻¹`
both lie in the set, then `U` and `g U g⁻¹` are subgroups of the same finite order of the cyclic
group `⟨g k g⁻¹⟩`, hence equal. The set lies in `N_G(U)` because `k` commutes with its powers. -/
theorem isTISet_normalizer_of_le_zpowers {U : Subgroup G} [Finite U]
    (hconj : ∀ h ∈ Subgroup.normalizer (U : Set G), ∀ x ∈ S, h * x * h⁻¹ ∈ S)
    (hU : ∀ k ∈ S, U ≤ Subgroup.zpowers k) : IsTISet S (Subgroup.normalizer (U : Set G)) where
  subset k hk := Subgroup.centralizer_le_normalizer _ <|
    Subgroup.centralizer_le (hU k hk)
      (Subgroup.le_centralizer (Subgroup.zpowers k) (Subgroup.mem_zpowers k))
  conj_mem := hconj
  disjoint_conj g hg k hk hgk := by
    have h : U.map (MulAut.conj g).toMonoidHom ≤ Subgroup.zpowers (g * k * g⁻¹) := by
      have h := Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom) (hU k hk)
      rwa [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h
    exact hg (Subgroup.mem_normalizer_iff_map_conj_eq.mpr
      ((Subgroup.eq_iff_card_eq_of_le_zpowers (hU _ hgk) h).mpr
        (Subgroup.card_map_of_injective (MulAut.conj g).injective).symm).symm)

/-! ### Counting the conjugates of a trivial-intersection set -/

/-- The parametrization of the conjugates of a subset `S` of `H` by a coset of `H` together with an
element of `S`: the coset picks a conjugator through the representative `Quotient.out`, and the
element of `S` is transported along it.  For a trivial-intersection set its range is
`Group.conjugatesOfSet S` (`TauCeti.IsTISet.range_conjugatesOfSetParam`, which uses only that `S`
is normalized by `H`) and it is injective
(`TauCeti.IsTISet.conjugatesOfSetParam_injective`, which is exactly the disjointness of the
distinct conjugates); together those give the count
`TauCeti.IsTISet.ncard_conjugatesOfSet`. -/
private noncomputable def conjugatesOfSetParam (H : Subgroup G) (S : Set G) :
    (G ⧸ H) × S → G :=
  fun p => p.1.out * (p.2 : G) * p.1.out⁻¹

private theorem IsTISet.range_conjugatesOfSetParam (hS : IsTISet S H) :
    Set.range (conjugatesOfSetParam H S) = Group.conjugatesOfSet S := by
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨⟨C, s, hs⟩, rfl⟩
    exact Group.mem_conjugatesOfSet_iff.2 ⟨s, hs, isConj_iff.2 ⟨C.out, rfl⟩⟩
  · obtain ⟨s, hs, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hy
    obtain ⟨x, rfl⟩ := isConj_iff.1 hconj
    obtain ⟨h, hout⟩ := QuotientGroup.mk_out_eq_mul H x
    refine ⟨⟨QuotientGroup.mk x, ⟨(h : G)⁻¹ * s * h, ?_⟩⟩, ?_⟩
    · simpa using hS.conj_mem (h : G)⁻¹ (H.inv_mem h.property) s hs
    · simp only [conjugatesOfSetParam, hout]
      group

private theorem IsTISet.conjugatesOfSetParam_injective (hS : IsTISet S H) :
    Function.Injective (conjugatesOfSetParam H S) := by
  rintro ⟨C, s, hs⟩ ⟨D, s', hs'⟩ hEq
  simp only [conjugatesOfSetParam] at hEq
  -- The two coset representatives differ by an element conjugating `s` back into `S`, so the
  -- trivial-intersection condition puts that difference inside `H`: the cosets agree.
  have hconj : D.out⁻¹ * C.out * s * (D.out⁻¹ * C.out)⁻¹ = s' := by
    have hshift : D.out⁻¹ * C.out * s * (D.out⁻¹ * C.out)⁻¹
        = D.out⁻¹ * (C.out * s * C.out⁻¹) * D.out := by group
    rw [hshift, hEq]
    group
  have hmem : D.out⁻¹ * C.out ∈ H := by
    by_contra hx
    exact hS.disjoint_conj _ hx s hs (hconj ▸ hs')
  have hCD : C = D := by
    have h1 : (QuotientGroup.mk C.out : G ⧸ H) = QuotientGroup.mk D.out :=
      (QuotientGroup.eq.2 hmem).symm
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h1
  subst hCD
  have hss : s = s' := mul_left_cancel (mul_right_cancel hEq)
  subst hss
  rfl

/-- **The conjugates of a trivial-intersection set have `Set.ncard` equal to `|G : H| · |S|`.**  The
conjugate `g S g⁻¹` depends only on the coset `g H`, because `S` is normalized by `H`, and distinct
cosets give disjoint conjugates, so the elements covered are indexed bijectively by the pairs (a
coset of `H`, an element of `S`).  The parametrization argument is uniform, so no finiteness is
assumed — but this is an `ncard` identity, and it counts elements only when the parametrizing sets
are finite, `H` of finite index and `S` finite: an infinite side otherwise reads as the junk value
`0` that `Set.ncard` and `Subgroup.index` take on infinite arguments.  The Frobenius kernel count
`TauCeti.IsTISubgroup.ncard_compl_frobeniusKernel` is the case `S = H \ {1}`. -/
theorem IsTISet.ncard_conjugatesOfSet (hS : IsTISet S H) :
    (Group.conjugatesOfSet S).ncard = H.index * S.ncard := by
  rw [← hS.range_conjugatesOfSetParam,
    Set.ncard_range_of_injective hS.conjugatesOfSetParam_injective, Nat.card_prod,
    ← Subgroup.index_eq_card, Nat.card_coe_set_eq]

/-! ### Frobenius complements -/

/-- **A Frobenius complement**: a proper, nontrivial trivial-intersection subgroup.  A group with
such a subgroup is a *Frobenius group* with complement `H`; Frobenius's theorem says that the
elements lying in no conjugate of `H`, together with the identity, form a normal complement to
`H`. -/
structure IsFrobeniusComplement (H : Subgroup G) : Prop where
  /-- A Frobenius complement is nontrivial. -/
  ne_bot : H ≠ ⊥
  /-- A Frobenius complement is proper. -/
  ne_top : H ≠ ⊤
  /-- A Frobenius complement is malnormal: it meets `g H g⁻¹` trivially for every `g ∉ H`. -/
  isTISubgroup : IsTISubgroup H

namespace IsFrobeniusComplement

/-- A Frobenius complement is self-normalizing. -/
theorem normalizer_eq_self (hH : IsFrobeniusComplement H) :
    Subgroup.normalizer (H : Set G) = H :=
  hH.isTISubgroup.normalizer_eq_self hH.ne_bot

/-- The nonidentity part of a Frobenius complement is a trivial-intersection set. -/
theorem isTISet_diff_one (hH : IsFrobeniusComplement H) : IsTISet ((H : Set G) \ {1}) H :=
  hH.isTISubgroup.isTISet_diff_one

/-- **A Frobenius complement is not normal.**  It is self-normalizing and proper, so its
normalizer is not the whole group. -/
theorem not_normal (hH : IsFrobeniusComplement H) : ¬H.Normal := by
  intro hnorm
  have htop : Subgroup.normalizer (H : Set G) = ⊤ := Subgroup.normalizer_eq_top_iff.mpr hnorm
  exact hH.ne_top (hH.normalizer_eq_self ▸ htop)

end IsFrobeniusComplement

/-! ### Fixed-point-free supplements -/

section Semidirect

variable {N : Subgroup G}

/-- **A supplement to a normal subgroup that acts on it without nonidentity fixed points is a
trivial-intersection subgroup.**  This is the elementary converse direction of Frobenius's
theorem: where Frobenius's theorem *produces* a normal complement out of the trivial-intersection
condition, here a normal subgroup `N` with `N ⊔ H = ⊤` is given and the trivial-intersection
condition is read off the action of `H` on it.  Disjointness of `N` and `H` is not assumed: it
follows from the fixed-point hypothesis, since an element of `N ⊓ H` is fixed by its own
conjugation, so `H` is automatically a complement to `N`.  It is the criterion a concrete Frobenius
group, presented as a semidirect product `G = N ⋊ H`, is recognized by;
`TauCeti.IsTISubgroup.coe_eq_frobeniusKernel_of_isComplement'` then identifies `N` as the
Frobenius kernel. -/
theorem isTISubgroup_of_sup_eq_top_of_fixedPointFree [N.Normal] (hNH : N ⊔ H = ⊤)
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (MulAut.conjNormal (h : G) : MulAut N)) :
    IsTISubgroup H := by
  -- an element of `H` commuting with an element of `N` is trivial, or the latter is
  have hfix : ∀ {y n : G}, y ∈ H → n ∈ N → Commute y n → y = 1 ∨ n = 1 := by
    intro y n hy hn hyn
    refine or_iff_not_imp_left.2 fun hy1 => congrArg Subtype.val (hfpf ⟨y, hy⟩ ?_ ⟨n, hn⟩ ?_)
    · exact fun h1 => hy1 (congrArg Subtype.val h1)
    · exact Subtype.ext (by rw [MulAut.conjNormal_apply, hyn.eq, mul_inv_cancel_right])
  intro g x hg hx hgx
  -- split `g` into its `N`-part `n` and its `H`-part `t`
  obtain ⟨n, hn, t, ht, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (hNH ▸ Subgroup.mem_top g)
  have hy : t * x * t⁻¹ ∈ H := H.mul_mem (H.mul_mem ht hx) (H.inv_mem ht)
  -- the commutator of `n` with `t x t⁻¹` lies in `N` by normality and in `H` by construction;
  -- like any element, it commutes with itself, so `hfix` makes it trivial
  have hcN : n * (t * x * t⁻¹) * n⁻¹ * (t * x * t⁻¹)⁻¹ ∈ N := by
    convert N.mul_mem hn (‹N.Normal›.conj_mem n⁻¹ (N.inv_mem hn) (t * x * t⁻¹)) using 1
    group
  have hcH : n * (t * x * t⁻¹) * n⁻¹ * (t * x * t⁻¹)⁻¹ ∈ H := by
    refine H.mul_mem ?_ (H.inv_mem hy)
    convert hgx using 1
    group
  have hc : n * (t * x * t⁻¹) * n⁻¹ * (t * x * t⁻¹)⁻¹ = 1 :=
    (hfix hcH hcN (Commute.refl _)).elim id id
  -- so `n` commutes with `t x t⁻¹`, and as `n ≠ 1` (because `g ∉ H`) that element is trivial
  have hcomm : Commute n (t * x * t⁻¹) := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hc)
  rcases hfix hy hn hcomm.symm with h1 | h1
  · exact conj_eq_one_iff.mp h1
  · exact absurd (by rw [h1, one_mul]; exact ht) hg

/-- **A proper nontrivial fixed-point-free supplement to a normal subgroup is a Frobenius
complement.**  The trivial-intersection condition is
`TauCeti.isTISubgroup_of_sup_eq_top_of_fixedPointFree`; properness and nontriviality are exactly
what the bundled predicate adds. -/
theorem isFrobeniusComplement_of_sup_eq_top_of_fixedPointFree [N.Normal]
    (hNH : N ⊔ H = ⊤) (hbot : H ≠ ⊥) (htop : H ≠ ⊤)
    (hfpf : ∀ h : H, h ≠ 1 → MonoidHom.FixedPointFree (MulAut.conjNormal (h : G) : MulAut N)) :
    IsFrobeniusComplement H where
  ne_bot := hbot
  ne_top := htop
  isTISubgroup := isTISubgroup_of_sup_eq_top_of_fixedPointFree hNH hfpf

end Semidirect

end TauCeti
