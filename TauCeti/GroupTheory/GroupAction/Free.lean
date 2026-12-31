/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Preorder.Finite

/-!
# Free actions

## A descent principle

Let a monoid `G` act freely on `X`, and let `E, P ⊆ G` with `1 ∈ P` be such that `e * p ∈ P` and
`e * p ≠ 1` for all `e ∈ E` and `p ∈ P`. Then a finite subset `s ⊆ X` in which every point is
moved back into `s` by some element of `E` is empty: following such moves from a point of `s`,
some point must return to itself under a product `e * p ≠ 1`, which freeness forbids.

## Transport

Freeness pulls back along an injective map of the acting types that intertwines the two actions,
and along an equivariant map over an injective map of acting types. In particular it pulls back
along an injective monoid homomorphism into the acting monoid, descends from a subobject of the
acting monoid to any smaller one, and passes from a subgroup `V` to its preimage `V.subgroupOf U`
in a subgroup `U`.

## Counting

If a group `G` acts freely on `X`, every orbit is a copy of `G`, so `Nat.card G` divides
`Nat.card X`.

## Orbit decomposition

Mathlib's `MulAction.selfEquivOrbitsQuotientProd` identifies `X` with the product of its orbit space
and `G`; its inverse sends `(q, g)` to the translate `g • q.out` of the chosen representative.
Given an indexed family of orbit representatives `s : ι → X`, `MulAction.sigmaSMulEquiv` identifies
`Σ _ : ι, G` with `X` by sending `⟨a, g⟩` to `g • s a`.

## Tubes

The map `(g, s) ↦ g • σ s : G × S → X` is injective on a tube `G × U` iff every `σ s` with
`s ∈ U` has trivial stabilizer and `s ↦ ⟦σ s⟧ : U → X ⧸ G` is injective. This is the injectivity
of a quotient chart in the free proper quotient theorem.

## Freeness in stages

For a normal subgroup `H` of `G`, the group `G` acts freely at a point exactly when `H` acts freely
at it and `G ⧸ H` acts freely at its `H`-orbit.

## Main results

* `MulAction.eq_empty_of_forall_exists_smul_mem`: the descent principle.
* `MulAction.isCancelSMul_of_subsingleton`: a monoid with at most one element acts freely.
* `IsCancelSMul.of_smul_eq`: freeness pulls back along an injective map intertwining two actions.
* `MulActionHom.isCancelSMul`: freeness pulls back along a map equivariant along an injective map
  of acting types.
* `MulAction.injective_of_map_smul`: a map from a pretransitive action to a free action
  that is equivariant along an injective function on scalars is injective.
* `MulAction.isCancelSMul_compHom`, `IsCancelSMul.of_le`, `Subgroup.isCancelSMul_subgroupOf`:
  freeness pulls back along an injective homomorphism, descends to smaller subobjects of the
  acting monoid, and passes from a subgroup `V` to its preimage `V.subgroupOf U`.
* `MulAction.natCard_dvd_natCard_of_isCancelSMul`: the order of a group acting freely divides
  the number of points.
* `MulAction.selfEquivOrbitsQuotientProd_symm_apply`: the inverse of the orbit decomposition of a
  free action evaluated at `(q, g)` is `g • q.out`.
* `MulAction.existsUnique_out_mk_smul_eq`: a unique group element moves a point with trivial
  stabilizer to the chosen representative of its orbit.
* `MulAction.sum_ite_out_mk_inv_smul_eq`: a sum over the group which selects the translate of such
  a point at the chosen representative has a single term.
* `MulAction.sigmaSMulEquiv`: parametrization of a free `G`-set from a family of orbit
  representatives.
* `MulAction.smul_left_injective_of_stabilizer_eq_bot`: the orbit map of a point with trivial
  stabilizer is injective.
* `MulAction.injOn_smul_univ_prod_iff`: injectivity of `(g, s) ↦ g • σ s` on a tube `G × U`.
* `MulAction.orbitRel.Quotient.stabilizer_mk_eq_bot_of_stabilizer_eq_bot`,
  `MulAction.orbitRel.Quotient.stabilizer_eq_bot_of_stabilizer_mk_eq_bot`: freeness in stages.

## References

This is the descent in the proof of Lemma 2 of A. Popa and D. Zagier, *An elementary proof of the
Eichler–Selberg trace formula*, J. Reine Angew. Math. **762** (2020), 105–122, arXiv:1711.00327,
§3, with `G = PSL(2, ℤ)`, `E = {T, T′}` and `P` the classes of matrices with non-negative entries.
-/

public section

namespace MulAction

/-- Freeness pulls back along an injective map of the acting types that intertwines the two
actions: if `M` acts freely on `X` and `f : N → M` is injective with `f c • x = c • x`, then `N`
acts freely on `X`. This is the analogue for freeness of Mathlib's
`MulAction.IsPretransitive.of_smul_eq`. -/
theorem _root_.IsCancelSMul.of_smul_eq {M N X : Type*} [SMul M X] [SMul N X] [IsCancelSMul M X]
    (f : N → M) (hf : Function.Injective f) (h : ∀ {c : N} {x : X}, f c • x = c • x) :
    IsCancelSMul N X where
  left_cancel' c x y e := IsCancelSMul.left_cancel (f c) x y (h.trans (e.trans h.symm))
  right_cancel' c d x e :=
    hf (IsCancelSMul.right_cancel (f c) (f d) x (h.trans (e.trans h.symm)))

/-- A map from a pretransitive action to a free action is injective if it intertwines the
actions along an injective function on scalars. -/
theorem injective_of_map_smul {M N X Y : Type*} [SMul M X]
    [MulAction.IsPretransitive M X] [SMul N Y] [IsCancelSMul N Y]
    (φ : M → N) (f : X → Y) (hφ : Function.Injective φ)
    (hf : ∀ (g : M) (x : X), f (g • x) = φ g • f x) : Function.Injective f := by
  intro x y h
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq M x x
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq M x y
  have he : φ g • f x = φ k • f x := by
    rw [← hf, ← hf, hg, hk, h]
  obtain rfl := hφ (IsCancelSMul.right_cancel _ _ (f x) he)
  exact hg.symm.trans hk

section Monoid

variable {G X : Type*} [Monoid G] [MulAction G X]

/-- **Descent for free actions.** If `G` acts freely on `X`, `1 ∈ P`, and `e * p ∈ P` with
`e * p ≠ 1` for all `e ∈ E`, `p ∈ P`, then a finite set `s` in which every point is moved back
into `s` by an element of `E` is empty. -/
theorem eq_empty_of_forall_exists_smul_mem [IsCancelSMul G X] {E P : Set G} (hP : 1 ∈ P)
    (hE : ∀ e ∈ E, ∀ p ∈ P, e * p ∈ P ∧ e * p ≠ 1) {s : Finset X}
    (hs : ∀ x ∈ s, ∃ e ∈ E, e • x ∈ s) : s = ∅ := by
  choose! e he hes using hs
  set f : X → X := fun x ↦ e x • x
  -- every iterate of `f` stays in `s` and is the action of an element of `P`
  have hiter (m : ℕ) : ∀ x ∈ s, f^[m] x ∈ s ∧ ∃ p ∈ P, f^[m] x = p • x := by
    induction m with
    | zero => exact fun x hx ↦ ⟨hx, 1, hP, by simp⟩
    | succ m ih =>
      intro x hx
      obtain ⟨hmem, p, hp, hpx⟩ := ih x hx
      rw [Function.iterate_succ_apply']
      exact ⟨hes _ hmem, e (f^[m] x) * p, (hE _ (he _ hmem) p hp).1, by rw [mul_smul, ← hpx]⟩
  -- by pigeonhole some `y = f^[i] x` returns to itself, under an element `e * p ≠ 1`
  refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨i, j, hij, heq⟩ := s.finite_toSet.exists_lt_map_eq_of_forall_mem
    (f := fun m ↦ f^[m] x) fun m ↦ (hiter m x hx).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
  obtain ⟨hmem, p, hp, hpx⟩ := hiter m _ (hiter i x hx).1
  rw [add_assoc i m 1, add_comm i (m + 1), Function.iterate_add_apply,
    Function.iterate_succ_apply'] at heq
  refine (hE _ (he _ hmem) p hp).2 (IsCancelSMul.eq_one_of_smul (x := f^[i] x) ?_)
  rw [mul_smul, ← hpx]
  exact heq.symm

/-- Pulling a free action back along an injective homomorphism gives a free action. -/
theorem isCancelSMul_compHom {K : Type*} [Monoid K] [IsCancelSMul G X] (f : K →* G)
    (hf : Function.Injective f) :
    letI := MulAction.compHom X f
    IsCancelSMul K X :=
  letI := MulAction.compHom X f
  -- By definition of `MulAction.compHom`, `k` acts as `f k`.
  .of_smul_eq f hf (rfl)

/-- A monoid with at most one element acts freely. -/
theorem isCancelSMul_of_subsingleton [Subsingleton G] : IsCancelSMul G X where
  left_cancel' g a b h := by rwa [Subsingleton.elim g 1, one_smul, one_smul] at h
  right_cancel' _ _ _ _ := Subsingleton.elim _ _

end Monoid

/-- Freeness descends to smaller subobjects: if `H ≤ K` are subobjects of `G` (submonoids or
subgroups, for instance) and `K` acts freely, then so does `H`. -/
theorem _root_.IsCancelSMul.of_le {G X S : Type*} [SMul G X] [SetLike S G] [LE S]
    [IsMemLE S G] {H K : S} (h : H ≤ K) [IsCancelSMul K X] : IsCancelSMul H X :=
  -- Both subobjects act through the action of `G` on the underlying element.
  .of_smul_eq (M := K) (fun g ↦ ⟨g, IsMemLE.le_iff_mem_imp_mem.mp h g.property⟩)
    (fun _ _ e ↦ Subtype.ext (Subtype.mk.inj e)) (rfl)

/-- If a subgroup `V` of `G` acts freely on `X` through a scalar action of `G`, then so does
`V.subgroupOf U`, its preimage in a subgroup `U`. -/
instance _root_.Subgroup.isCancelSMul_subgroupOf {G X : Type*} [Group G] [SMul G X]
    (U V : Subgroup G) [IsCancelSMul V X] : IsCancelSMul (V.subgroupOf U) X :=
  -- Both subgroups act through the action of `G` on the underlying element.
  .of_smul_eq (U.subtype.subgroupComap V)
    (U.subtype.subgroupComap_injective V U.subtype_injective) (rfl)

/-- **Freeness pulls back along equivariant maps over injective maps of acting types.** If
`φ : H → K` is injective, `f (h • x) = φ h • f x`, and `K` acts freely on `Y`, then `H` acts
freely on `X` as soon as it acts by injective maps, which holds for every group action. -/
@[to_additive
/-- **Freeness pulls back along equivariant maps over injective maps of acting types.** If
`φ : H → K` is injective, `f (h +ᵥ x) = φ h +ᵥ f x`, and `K` acts freely on `Y`, then `H` acts
freely on `X` as soon as it acts by injective maps, which holds for every additive group
action. -/]
theorem _root_.MulActionHom.isCancelSMul {H K X Y : Type*} [SMul H X] [IsLeftCancelSMul H X]
    [SMul K Y] [IsCancelSMul K Y] {φ : H → K} (hφ : Function.Injective φ) (f : X →ₑ[φ] Y) :
    IsCancelSMul H X where
  left_cancel' := IsLeftCancelSMul.left_cancel
  right_cancel' h h' x e := hφ <| IsCancelSMul.right_cancel _ _ (f x) <| by
    rw [← map_smulₛₗ f, ← map_smulₛₗ f, e]

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Trivial stabilizers give injective orbit maps.** If the stabilizer of `x` is trivial, then
`g ↦ g • x` is injective: `g • x = g' • x` puts `g'⁻¹ * g` in the stabilizer. -/
@[to_additive /-- **Trivial stabilizers give injective orbit maps.** If the stabilizer of `x` is
trivial, then `g ↦ g +ᵥ x` is injective: `g +ᵥ x = g' +ᵥ x` puts `-g' + g` in the
stabilizer. -/]
theorem smul_left_injective_of_stabilizer_eq_bot {x : X} (hx : stabilizer G x = ⊥) :
    Function.Injective fun g : G ↦ g • x := fun g g' (h : g • x = g' • x) ↦ by
  have hmem : g'⁻¹ * g ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
  rwa [hx, Subgroup.mem_bot, inv_mul_eq_one, eq_comm] at hmem

/-- **The order of a group acting freely divides the number of points**: every orbit of a free
action of `G` is a copy of `G`. No finiteness is needed, as `Nat.card` vanishes on infinite types,
and a free action on a nonempty finite type is by a finite group. -/
theorem natCard_dvd_natCard_of_isCancelSMul [IsCancelSMul G X] :
    Nat.card G ∣ Nat.card X := by
  rw [Nat.card_congr (selfEquivOrbitsQuotientProd (G := G) (X := X)
    IsCancelSMul.stabilizer_eq_bot), Nat.card_prod]
  exact Dvd.intro_left _ rfl

/-- For a free action, the inverse of the orbit decomposition `selfEquivOrbitsQuotientProd'`
attached to a choice `φ` of orbit representatives sends `(q, g)` to `g • φ q`. -/
@[to_additive (attr := simp) selfEquivOrbitsQuotientProd'_symm_apply
  /-- For a free additive action, the inverse of the orbit decomposition
  `selfEquivOrbitsQuotientProd'` attached to a choice `φ` of orbit representatives sends `(q, g)`
  to `g +ᵥ φ q`. -/]
theorem selfEquivOrbitsQuotientProd'_symm_apply {φ : orbitRel.Quotient G X → X}
    (hφ : Function.LeftInverse Quotient.mk'' φ) (h : ∀ b : X, stabilizer G b = ⊥)
    (q : orbitRel.Quotient G X) (g : G) :
    (selfEquivOrbitsQuotientProd' hφ h).symm (q, g) = g • φ q := by
  -- Mathlib states no evaluation lemma for `selfEquivOrbitsQuotientProd'` or for the class-formula
  -- equivalences it is assembled from, in either direction, so the definitions must be unfolded.
  simp [selfEquivOrbitsQuotientProd', selfEquivSigmaOrbitsQuotientStabilizer',
    selfEquivSigmaOrbits', QuotientGroup.quotientEquivSelf, Subgroup.quotientEquivOfEq,
    Equiv.sigmaCongrRight_symm]

/-- For a free action, the inverse of the orbit decomposition `selfEquivOrbitsQuotientProd` sends
`(q, g)` to the translate `g • q.out` of the chosen representative of the orbit `q`. -/
@[to_additive (attr := simp) selfEquivOrbitsQuotientProd_symm_apply
  /-- For a free additive action, the inverse of the orbit decomposition
  `selfEquivOrbitsQuotientProd` sends `(q, g)` to the translate `g +ᵥ q.out` of the chosen
  representative of the orbit `q`. -/]
theorem selfEquivOrbitsQuotientProd_symm_apply (h : ∀ b : X, stabilizer G b = ⊥)
    (q : orbitRel.Quotient G X) (g : G) :
    (selfEquivOrbitsQuotientProd h).symm (q, g) = g • q.out :=
  selfEquivOrbitsQuotientProd'_symm_apply _ h q g

/-- If `x` has trivial stabilizer, then exactly one group element moves `x` to the chosen
representative of its orbit. -/
@[to_additive
  /-- If `x` has trivial stabilizer, then exactly one element of the additive group moves `x` to the
  chosen representative of its orbit. -/]
theorem existsUnique_out_mk_smul_eq {x : X} (hx : stabilizer G x = ⊥) :
    ∃! g : G, (⟦g • x⟧ : orbitRel.Quotient G X).out = g • x := by
  obtain ⟨g, hg⟩ : ∃ g : G, g • x = (⟦x⟧ : orbitRel.Quotient G X).out :=
    orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G X) x)
  simp only [orbitRel.Quotient.quotient_smul_eq, ← hg]
  exact ⟨g, rfl, fun _ h ↦ smul_left_injective_of_stabilizer_eq_bot hx h.symm⟩

/-- If `x` has trivial stabilizer, then the sum over `g` of the terms equal to `v` when `g⁻¹ • x` is
the chosen representative of its orbit, and to `0` otherwise, is `v`: this happens for exactly one
`g`. -/
@[to_additive
  /-- If `x` has trivial stabilizer, then the sum over `g` of the terms equal to `v` when `-g +ᵥ x`
  is the chosen representative of its orbit, and to `0` otherwise, is `v`: this happens for exactly
  one `g`. -/]
theorem sum_ite_out_mk_inv_smul_eq {V : Type*} [Fintype G] [DecidableEq X] [AddCommMonoid V] {x : X}
    (hx : stabilizer G x = ⊥) (v : V) :
    ∑ g : G, (if (⟦g⁻¹ • x⟧ : orbitRel.Quotient G X).out = g⁻¹ • x then v else 0) = v := by
  obtain ⟨g₁, hg₁, huniq⟩ := existsUnique_out_mk_smul_eq hx
  rw [Fintype.sum_eq_single g₁⁻¹ fun g hg ↦ ite_eq_right fun h ↦
    hg (by rw [← huniq g⁻¹ h, inv_inv]), inv_inv, ite_eq_left hg₁]

/-- For a free action, the number of points in any collection of orbits is the number of
those orbits times the order of the group. -/
@[to_additive
  /-- For a free additive action, the number of points in any collection of orbits is the
  number of those orbits times the order of the group. -/]
theorem natCard_subtype_orbitRel_mk [IsCancelSMul G X] (p : orbitRel.Quotient G X → Prop) :
    Nat.card {x : X // p ⟦x⟧} = Nat.card {q // p q} * Nat.card G := by
  rw [← Nat.card_prod]
  symm
  apply Nat.card_congr
  refine Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans
    ((selfEquivOrbitsQuotientProd IsCancelSMul.stabilizer_eq_bot).symm.subtypeEquiv ?_)
  rintro ⟨q, g⟩
  rw [selfEquivOrbitsQuotientProd_symm_apply, orbitRel.Quotient.quotient_smul_eq, Quotient.out_eq]

/-- Given one representative `s a` in each `G`-orbit of a free action of `G` on `X`, every element
of `X` is uniquely of the form `g • s a`. -/
@[to_additive
/-- Given one representative `s a` in each `G`-orbit of a free additive action of `G` on `X`,
every element of `X` is uniquely of the form `g +ᵥ s a`. -/]
noncomputable def sigmaSMulEquiv [IsCancelSMul G X] {ι : Type*} (s : ι → X)
    (hs : Function.Bijective (fun a ↦ (Quotient.mk'' (s a) : orbitRel.Quotient G X))) :
    (Σ _ : ι, G) ≃ X :=
  let e : ι ≃ orbitRel.Quotient G X := Equiv.ofBijective _ hs
  (Equiv.sigmaEquivProd ι G).trans <|
    (Equiv.prodCongr e (Equiv.refl G)).trans
      (selfEquivOrbitsQuotientProd' (Equiv.ofBijective_apply_symm_apply _ hs)
        IsCancelSMul.stabilizer_eq_bot).symm

/-- The element indexed by `⟨a, g⟩` under `MulAction.sigmaSMulEquiv` is the translate `g • s a`. -/
@[to_additive (attr := simp)
/-- The element indexed by `⟨a, g⟩` under `AddAction.sigmaVAddEquiv` is the translate
`g +ᵥ s a`. -/]
theorem sigmaSMulEquiv_apply [IsCancelSMul G X] {ι : Type*} (s : ι → X)
    (hs : Function.Bijective (fun a ↦ (Quotient.mk'' (s a) : orbitRel.Quotient G X)))
    (x : Σ _ : ι, G) :
    sigmaSMulEquiv s hs x = x.2 • s x.1 := by
  simp [sigmaSMulEquiv]

/-- The inverse of `MulAction.sigmaSMulEquiv` sends the translate `g • s a` to `⟨a, g⟩`. -/
@[to_additive (attr := simp)
/-- The inverse of `AddAction.sigmaVAddEquiv` sends the translate `g +ᵥ s a` to `⟨a, g⟩`. -/]
theorem sigmaSMulEquiv_symm_smul [IsCancelSMul G X] {ι : Type*} (s : ι → X)
    (hs : Function.Bijective (fun a ↦ (Quotient.mk'' (s a) : orbitRel.Quotient G X)))
    (a : ι) (g : G) :
    (sigmaSMulEquiv s hs).symm (g • s a) = ⟨a, g⟩ :=
  (sigmaSMulEquiv s hs).symm_apply_eq.2 (sigmaSMulEquiv_apply s hs ⟨a, g⟩).symm

open Set in
/-- **Injectivity of a slice map on a tube.** The map `(g, s) ↦ g • σ s` is injective on
`G × U` iff every `σ s` with `s ∈ U` has trivial stabilizer and `s ↦ ⟦σ s⟧` is injective on `U`
as a map to the orbit space. -/
@[to_additive /-- **Injectivity of a slice map on a tube.** The map `(g, s) ↦ g +ᵥ σ s` is
injective on `G × U` iff every `σ s` with `s ∈ U` has trivial stabilizer and `s ↦ ⟦σ s⟧` is
injective on `U` as a map to the orbit space. -/]
theorem injOn_smul_univ_prod_iff {S : Type*} {σ : S → X} {U : Set S} :
    InjOn (fun p : G × S ↦ p.1 • σ p.2) (univ ×ˢ U) ↔
      (∀ s ∈ U, stabilizer G (σ s) = ⊥) ∧
        InjOn (fun s ↦ (Quotient.mk (orbitRel G X) (σ s) : orbitRel.Quotient G X)) U := by
  constructor
  · intro h
    refine ⟨fun s hs ↦ (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_, fun s hs s' hs' hss' ↦ ?_⟩
    · have := @h (g, s) ⟨mem_univ _, hs⟩ (1, s) ⟨mem_univ _, hs⟩ (by simpa using hg)
      exact congrArg Prod.fst this
    · obtain ⟨g, hg⟩ := Quotient.exact hss'
      have := @h (g, s') ⟨mem_univ _, hs'⟩ (1, s) ⟨mem_univ _, hs⟩ (by simpa using hg)
      exact (congrArg Prod.snd this).symm
  · rintro ⟨hstab, hinj⟩ ⟨g, s⟩ ⟨-, hs⟩ ⟨g', s'⟩ ⟨-, hs'⟩ (hgg' : g • σ s = g' • σ s')
    have hmove : (g'⁻¹ * g) • σ s = σ s' := by rw [mul_smul, hgg', inv_smul_smul]
    have hrel : orbitRel G X (σ s') (σ s) := orbitRel_apply.mpr ⟨g'⁻¹ * g, hmove⟩
    obtain rfl : s = s' := hinj hs hs' (Quotient.sound hrel).symm
    rw [smul_left_injective_of_stabilizer_eq_bot (hstab s hs) hgg']


namespace orbitRel.Quotient

variable {H : Subgroup G} [H.Normal] {p : X}

/-- **Freeness descends to the quotient group.** If `G` acts freely at `p`, then `G ⧸ H` acts
freely at the `H`-orbit of `p`. -/
@[to_additive /-- **Freeness descends to the quotient group.** If `G` acts freely at `p`, then
`G ⧸ H` acts freely at the `H`-orbit of `p`. -/]
theorem stabilizer_mk_eq_bot_of_stabilizer_eq_bot (hp : stabilizer G p = ⊥) :
    stabilizer (G ⧸ H) (Quotient.mk'' p : orbitRel.Quotient H X) = ⊥ := by
  rw [Subgroup.stabilizer_quotientGroup_orbitRelQuotient_mk, hp, Subgroup.map_bot]

/-- **Freeness in stages.** If `H` acts freely at `p` and `G ⧸ H` acts freely at the `H`-orbit
of `p`, then `G` acts freely at `p`. -/
@[to_additive /-- **Freeness in stages.** If `H` acts freely at `p` and `G ⧸ H` acts freely at
the `H`-orbit of `p`, then `G` acts freely at `p`. -/]
theorem stabilizer_eq_bot_of_stabilizer_mk_eq_bot (hH : stabilizer H p = ⊥)
    (hq : stabilizer (G ⧸ H) (Quotient.mk'' p : orbitRel.Quotient H X) = ⊥) :
    stabilizer G p = ⊥ := by
  -- The cosets fixing the `H`-orbit of `p` pull back to `H ⊔ stabilizer G p`, which is `H`.
  have hle := Subgroup.comap_stabilizer_quotientGroup_orbitRelQuotient_mk H p
  rw [hq, MonoidHom.comap_bot, QuotientGroup.ker_mk', left_eq_sup] at hle
  rwa [← stabilizer_subgroupOf, Subgroup.subgroupOf_eq_bot,
    disjoint_of_le_iff_left_eq_bot hle] at hH

end orbitRel.Quotient

end MulAction
