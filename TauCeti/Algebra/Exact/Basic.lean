/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Exact pairs for group homomorphisms and semilinear equivalences

For a monoid homomorphism `f : G →* M` out of a group `G`, the kernel inclusion `f.ker.subtype`
and `f` form an exact pair (`MonoidHom.mulExact_subtype_ker_map`), with additive counterpart
`AddMonoidHom.exact_subtype_ker_map`. Exactness, stated as `range g = ker h'`, transports along a
surjection `e` with `f = e ∘ g` and `h' = h ∘ e` to `range f = ker h`
(`MonoidHom.range_eq_ker_of_comp_eq`, `AddMonoidHom.range_eq_ker_of_comp_eq`). In an exact sequence
of four groups the first map is surjective exactly when the last one is injective
(`Function.MulExact.surjective_iff_injective`, `Function.Exact.surjective_iff_injective`).
An exact pair stays exact when its second map is restricted to a submonoid containing its values
(`Function.MulExact.codRestrict`), and a map exact before `g` is onto `ker g`
(`Function.MulExact.surjective_codRestrict_ker`). An exact sequence `A' → A → C → B → B'` with first
map `α` and last map `β` gives the short exact sequence `1 → A/α(A') → C → ker β → 1`
(`Function.MulExact.quotientLift_shortExact`). `Function.Exact.toMultiplicative` transports an
exact pair of additive homomorphisms to the multiplicative copies of their source, middle and
target types. The image of the first map of an exact pair absorbs left multiplication when the
second map is multiplicative (`Function.Exact.mul_apply_mem_range`).

A short exact sequence `1 → A → G → B → 1` of groups gives a bijection `G ≃ B × A`
(`Function.MulExact.equivProd`, `Function.Exact.equivProd`). Its first component is the map
`G → B`, and right multiplication by the image of `a : A` multiplies the second component by `a`.
Its inverse sends `(b, a)` to an element over `b` and `(b, a * a')` to that element times `i a'`.
In particular the source of a homomorphism `f` is in bijection with `ker f × range f`, with `f` as
second projection (`MonoidHom.exists_ker_prod_range_equiv`,
`AddMonoidHom.exists_ker_prod_range_equiv`).

An exact pair of linear maps `M₁ → M₂ → M₃` stays exact after conjugating each term by a
semilinear equivalence over a ring isomorphism (`Function.Exact.conj_semilinearEquiv`); this
transports resolutions from one ring to an isomorphic one. Over a single ring, the conjugated pair
is exact exactly when the original one is (`LinearEquiv.symm_comp_comp_exact_iff_exact`).
If the first term is a finite set, so is the kernel of the second map (`Function.Exact.finite_ker`).

A short exact sequence of modules with finitely generated middle term is isomorphic to one of the
form `0 → N → P → P ⧸ N → 0` with `P` in the universe of the ring
(`Function.Exact.exists_submodule_equiv`). This reduces statements about modules in arbitrary
universes to a single category of modules.

The restrictions `p₁ → p₂ → p₃` of linear maps `f`, `g` to submodules they preserve form an exact
pair exactly when `f p₁ = p₂ ∩ ker g` (`LinearMap.exact_restrict_iff`), and the restriction of `g`
is surjective exactly when `g p₂ = p₃` (`LinearMap.surjective_restrict_iff`). These test exactness
of a sequence of lattices inside an exact sequence of vector spaces.
`Function.Exact.shortExact_restrict_of_comap_eq` combines these tests for submodules given by
comap and map. If the comaps of two middle submodules span the source, their intersection maps
onto the intersection of their images (`Function.Exact.map_inf_eq_of_comap_sup_eq_top`).
If the preimage and image of a middle set span the source and target, the set spans the middle
module (`Function.Exact.span_eq_top_of_preimage_of_image`).
-/

public section

universe u

namespace MonoidHom

/-- The kernel inclusion `f.ker.subtype` and `f` form an exact pair. -/
@[to_additive
  /-- The kernel inclusion `f.ker.subtype` and `f` form an exact pair. -/]
theorem mulExact_subtype_ker_map {G M : Type*} [Group G] [MulOneClass M] (f : G →* M) :
    Function.MulExact f.ker.subtype f :=
  fun y ↦ ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩

/-- If `f = e ∘ g` and `h' = h ∘ e` with `e` surjective, then exactness of `g, h'` (`range g =
ker h'`) gives exactness of `f, h`. -/
@[to_additive /-- If `f = e ∘ g` and `h' = h ∘ e` with `e` surjective, then exactness of `g, h'`
(`range g = ker h'`) gives exactness of `f, h`. -/]
theorem range_eq_ker_of_comp_eq {G H K L : Type*} [Group G] [Group H] [Group K] [MulOneClass L]
    {f : G →* K} {g : G →* H} {e : H →* K} {h : K →* L} {h' : H →* L}
    (hf : f = e.comp g) (hh : h' = h.comp e) (hg : g.range = h'.ker)
    (he : Function.Surjective e) : f.range = h.ker := by
  rw [hf, MonoidHom.range_comp, hg, hh, ← MonoidHom.comap_ker,
    Subgroup.map_comap_eq_self_of_surjective he]

end MonoidHom

/-- In an exact sequence of groups `G → H → K → L`, the first map is surjective exactly when the
last one is injective: both say that the middle map is trivial. -/
@[to_additive /-- In an exact sequence of additive groups `G → H → K → L`, the first map is
surjective exactly when the last one is injective: both say that the middle map is zero. -/]
theorem Function.MulExact.surjective_iff_injective {G H K L : Type*} [MulOneClass H] [Group K]
    [MulOneClass L] {f : G → H} {g : H →* K} {h : K →* L} (hfg : Function.MulExact f g)
    (hgh : Function.MulExact g h) : Function.Surjective f ↔ Function.Injective h := by
  rw [injective_iff_map_eq_one]
  constructor
  · intro hf z hz
    obtain ⟨y, rfl⟩ := (hgh z).1 hz
    exact (hfg y).2 (hf y)
  · exact fun hh y ↦ (hfg y).1 (hh _ (hgh.apply_apply_eq_one y))

namespace Function.MulExact

/-- An exact pair stays exact when the target of its second map is replaced by a submonoid
containing the values of that map. -/
@[to_additive /-- An exact pair stays exact when the target of its second map is replaced by an
additive submonoid containing the values of that map. -/]
theorem codRestrict {M N P S : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P]
    [SetLike S P] [SubmonoidClass S P] {f : M →* N} {g : N →* P} (h : MulExact f g) (s : S)
    (hs : ∀ x, g x ∈ s) : MulExact f (g.codRestrict s hs) :=
  fun y ↦ Subtype.ext_iff.trans (h y)

/-- The first map of an exact pair is onto the kernel of the second. -/
@[to_additive /-- The first map of an exact pair is onto the kernel of the second. -/]
theorem surjective_codRestrict_ker {M N P : Type*} [MulOneClass M] [Group N] [MulOneClass P]
    {f : M →* N} {g : N →* P} (h : MulExact f g) :
    Surjective (f.codRestrict g.ker fun x ↦ MonoidHom.mem_ker.2 (h.apply_apply_eq_one x)) :=
  fun y ↦ ((h y).1 y.property).imp fun _ ↦ Subtype.ext

/-- **A five-term exact sequence splits off a short one.** If `A' → A → C → B → B'` is exact with
maps `α`, `δ`, `p` and `β`, then `1 → A/α(A') → C → ker β → 1` is exact. -/
@[to_additive /-- **A five-term exact sequence splits off a short one.** If `A' → A → C → B → B'`
is exact with maps `α`, `δ`, `p` and `β`, then `0 → A/α(A') → C → ker β → 0` is exact. -/]
theorem quotientLift_shortExact {A' A C B B' : Type*} [Group A'] [Group A] [Group C] [Group B]
    [MulOneClass B'] {α : A' →* A} {δ : A →* C} {p : C →* B} {β : B →* B'} [α.range.Normal]
    (hα : MulExact α δ) (hδ : MulExact δ p) (hp : MulExact p β) :
    Injective (QuotientGroup.lift α.range δ hα.monoidHom_ker_eq.ge) ∧
      MulExact (QuotientGroup.lift α.range δ hα.monoidHom_ker_eq.ge)
        (p.codRestrict β.ker fun x ↦ MonoidHom.mem_ker.2 (hp.apply_apply_eq_one x)) ∧
      Surjective (p.codRestrict β.ker
        fun x ↦ MonoidHom.mem_ker.2 (hp.apply_apply_eq_one x)) := by
  refine ⟨(QuotientGroup.injective_lift_iff _ _ _).2 hα.monoidHom_ker_eq.symm, fun x ↦ ?_,
    hp.surjective_codRestrict_ker⟩
  rw [← (QuotientGroup.mk_surjective (s := α.range)).range_comp]
  simp only [comp_def, QuotientGroup.lift_mk']
  exact hδ.codRestrict _ _ x

/-- An exact pair of homomorphisms stays exact in additive notation. -/
theorem toAdditive {M N P : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P]
    {f : M →* N} {g : N →* P} (h : MulExact f g) :
    Exact (MonoidHom.toAdditive f) (MonoidHom.toAdditive g) :=
  -- The type tag leaves the underlying functions unchanged and interprets one as additive zero.
  fun y ↦ h y.toMul

section EquivProd

variable {A G B : Type*} [MulOneClass A] [Group G] [Group B] {i : A →* G} {p : G →* B}
  (h : MulExact i p) (hi : Injective i) (hp : Surjective p)

/-- For an exact pair `i : A →* G`, `p : G →* B` with `i` injective and `p` surjective, a bijection
`G ≃ B × A` with first component `p`. It depends on a choice of coset representatives. -/
@[to_additive equivProd /-- For an exact pair `i : A →+ G`, `p : G →+ B` with `i` injective and `p`
surjective, a bijection `G ≃ B × A` with first component `p`. It depends on a choice of coset
representatives. -/]
noncomputable def equivProd : G ≃ B × A :=
  (Subgroup.groupEquivQuotientProdSubgroup (s := p.ker)).trans <| Equiv.prodCongr
    (QuotientGroup.quotientKerEquivOfSurjective p hp).toEquiv
    -- State bijectivity as such, so that the evaluation rule of `MulEquiv.ofBijective` applies.
    (MulEquiv.ofBijective _ (show Bijective _ from
      ⟨(i.injective_codRestrict p.ker _).2 hi, h.surjective_codRestrict_ker⟩)).symm.toEquiv

/-- The first component of `equivProd` is the second map of the exact pair. -/
@[to_additive (attr := simp) equivProd_apply_fst
  /-- The first component of `equivProd` is the second map of the exact pair. -/]
theorem equivProd_apply_fst (x : G) : (h.equivProd hi hp x).1 = p x := by
  simp only [equivProd, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Subgroup.groupEquivQuotientProdSubgroup_apply_fst, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv, TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk]

/-- Right multiplication by `i a` fixes the first component of `equivProd` and multiplies the
second by `a` on the right. -/
@[to_additive equivProd_add /-- Right addition of `i a` fixes the first component of
`equivProd` and adds `a` to the second on the right. -/]
theorem equivProd_mul (x : G) (a : A) :
    h.equivProd hi hp (x * i a) = ((h.equivProd hi hp x).1, (h.equivProd hi hp x).2 * a) := by
  have ha : i a = i.codRestrict p.ker (fun a ↦ MonoidHom.mem_ker.2 (h.apply_apply_eq_one a)) a := by
    rw [MonoidHom.codRestrict_apply]
  simp only [ha, equivProd, Equiv.trans_apply, Subgroup.groupEquivQuotientProdSubgroup_mul_coe,
    Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv, map_mul]
  rw [(MulEquiv.symm_apply_eq _).2 (MulEquiv.ofBijective_apply _ _ a).symm]

/-- The second map of the exact pair sends the element of a pair to its first component. -/
@[to_additive (attr := simp) apply_equivProd_symm /-- `p` sends the element of `z` to `z.1`. -/]
theorem apply_equivProd_symm (z : B × A) : p ((h.equivProd hi hp).symm z) = z.1 := by
  rw [← h.equivProd_apply_fst hi hp, Equiv.apply_symm_apply]

/-- The element of the pair `(b, a * a')` is the element of the pair `(b, a)` times `i a'`. -/
@[to_additive equivProd_symm_add /-- `(b, a + a')` goes to the element of `(b, a)` plus `i a'`. -/]
theorem equivProd_symm_mul (b : B) (a a' : A) :
    (h.equivProd hi hp).symm (b, a * a') = (h.equivProd hi hp).symm (b, a) * i a' := by
  rw [Equiv.symm_apply_eq, equivProd_mul, Equiv.apply_symm_apply]

end EquivProd

end Function.MulExact

/-- The source of a group homomorphism `f` is in bijection with `ker f × range f`, in such a way
that `f` becomes the second projection. The bijection depends on a choice of preimages. -/
@[to_additive exists_ker_prod_range_equiv
  /-- The source of a homomorphism `f` of additive groups is in bijection with `ker f × range f`, in
such a way that `f` becomes the second projection. The bijection depends on a choice of
preimages. -/]
theorem MonoidHom.exists_ker_prod_range_equiv {G H : Type*} [Group G] [Group H] (f : G →* H) :
    ∃ e : f.ker × f.range ≃ G, ∀ p, f (e p) = p.2 := by
  have h : Function.MulExact f.ker.subtype f.rangeRestrict :=
    f.mulExact_subtype_ker_map.codRestrict f.range _
  refine ⟨(Equiv.prodComm _ _).trans
    (h.equivProd f.ker.subtype_injective f.rangeRestrict_surjective).symm, fun p ↦ ?_⟩
  exact congrArg Subtype.val
    (h.apply_equivProd_symm f.ker.subtype_injective f.rangeRestrict_surjective p.swap)

namespace Function.Exact

/-- In an exact sequence `M → N → P` whose second map is multiplicative, the image of the first map
absorbs multiplication by `N` from the left. -/
theorem mul_apply_mem_range {M N P G : Type*} [Mul N] [MulZeroClass P] [FunLike G N P]
    [MulHomClass G N P] {f : M → N} {g : G} (h : Exact f g) (n : N) (m : M) :
    n * f m ∈ Set.range f :=
  (h _).1 (by rw [map_mul, h.apply_apply_eq_zero, mul_zero])

/-- An exact pair of additive homomorphisms stays exact in multiplicative notation. -/
theorem toMultiplicative {M N P : Type*} [AddZeroClass M] [AddZeroClass N] [AddZeroClass P]
    {f : M →+ N} {g : N →+ P} (h : Exact f g) :
    MulExact (AddMonoidHom.toMultiplicative f) (AddMonoidHom.toMultiplicative g) :=
  -- The type tag leaves the underlying functions unchanged and interprets additive zero as one.
  fun y ↦ h y.toAdd

variable {R S : Type*} [Semiring R] [Semiring S] {σ : R →+* S} {τ : S →+* R}
  [RingHomInvPair σ τ] [RingHomInvPair τ σ] {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid N₁] [AddCommMonoid N₂]
  [AddCommMonoid N₃] [Module R M₁] [Module R M₂] [Module R M₃] [Module S N₁] [Module S N₂]
  [Module S N₃]

/-- **Exactness transports along semilinear equivalences.** If `M₁ → M₂ → M₃` is exact and
`eᵢ : Mᵢ ≃ Nᵢ` are `σ`-semilinear equivalences, the conjugated pair `N₁ → N₂ → N₃` is exact. -/
theorem conj_semilinearEquiv {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (h : Exact f g)
    (e₁ : M₁ ≃ₛₗ[σ] N₁) (e₂ : M₂ ≃ₛₗ[σ] N₂) (e₃ : M₃ ≃ₛₗ[σ] N₃) :
    Exact (e₂.toLinearMap ∘ₛₗ f ∘ₛₗ e₁.symm.toLinearMap)
      (e₃.toLinearMap ∘ₛₗ g ∘ₛₗ e₂.symm.toLinearMap) :=
  of_ladder_addEquiv_of_exact e₁.toAddEquiv e₂.toAddEquiv e₃.toAddEquiv
    (f₁₂ := f.toAddMonoidHom) (f₂₃ := g.toAddMonoidHom)
    (g₁₂ := (e₂.toLinearMap ∘ₛₗ f ∘ₛₗ e₁.symm.toLinearMap).toAddMonoidHom)
    (g₂₃ := (e₃.toLinearMap ∘ₛₗ g ∘ₛₗ e₂.symm.toLinearMap).toAddMonoidHom) (by ext; simp)
    (by ext; simp) h

end Function.Exact

namespace LinearEquiv

variable {R : Type*} [Semiring R] {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommMonoid M₁]
  [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid N₁] [AddCommMonoid N₂] [AddCommMonoid N₃]
  [Module R M₁] [Module R M₂] [Module R M₃] [Module R N₁] [Module R N₂] [Module R N₃]

/-- **Exactness is invariant under conjugation by linear equivalences.** For linear equivalences
`eᵢ : Mᵢ ≃ Nᵢ`, the pair `e₂⁻¹ ∘ f ∘ e₁`, `e₃⁻¹ ∘ g ∘ e₂` is exact exactly when `f : N₁ → N₂`,
`g : N₂ → N₃` is. -/
theorem symm_comp_comp_exact_iff_exact (e₁ : M₁ ≃ₗ[R] N₁) (e₂ : M₂ ≃ₗ[R] N₂) (e₃ : M₃ ≃ₗ[R] N₃)
    (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃) :
    Function.Exact (e₂.symm.toLinearMap ∘ₗ f ∘ₗ e₁.toLinearMap)
        (e₃.symm.toLinearMap ∘ₗ g ∘ₗ e₂.toLinearMap) ↔
      Function.Exact f g := by
  rw [← LinearMap.comp_assoc e₂.toLinearMap, conj_symm_exact_iff_exact, precomp_exact_iff_exact,
    postcomp_exact_iff_exact]

end LinearEquiv

/-- Every short exact sequence `0 → M₁ → M → M₂ → 0` with `M` finitely generated is isomorphic to
`0 → N → P → P ⧸ N → 0` for a submodule `N` of a module `P` in the universe of the ring: there are
linear equivalences between the terms that commute with the maps of the two sequences. -/
theorem Function.Exact.exists_submodule_equiv {R : Type u} [Ring R] {M M₁ M₂ : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [Module.Finite R M] {f : M₁ →ₗ[R] M} {g : M →ₗ[R] M₂} (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P) (N : Submodule R P)
      (e₁ : N ≃ₗ[R] M₁) (e : P ≃ₗ[R] M) (e₂ : (P ⧸ N) ≃ₗ[R] M₂),
      f ∘ₗ e₁.toLinearMap = e.toLinearMap ∘ₗ N.subtype ∧
        g ∘ₗ e.toLinearMap = e₂.toLinearMap ∘ₗ N.mkQ := by
  -- Take for `P` a quotient of a finite free module, and for `N` the submodule of `P`
  -- corresponding to `ker g`.
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' R M
  let e : ((Fin k → R) ⧸ LinearMap.ker π) ≃ₗ[R] M := π.quotKerEquivOfSurjective hπ
  have hmap : ((LinearMap.ker g).comap e.toLinearMap).map e.toLinearMap = LinearMap.ker g :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  let e₁ := (e.ofSubmodules _ _ hmap).trans
    ((LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hfg)).trans (LinearEquiv.ofInjective f hf).symm)
  refine ⟨_, _, _, (LinearMap.ker g).comap e.toLinearMap, e₁, e,
    (Submodule.Quotient.equiv _ _ e hmap).trans (g.quotKerEquivOfSurjective hg), ?_, ?_⟩
  · ext x
    simp [e₁]
  · ext x
    simp

namespace LinearMap

variable {R : Type*} [Semiring R] {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid M₃] [Module R M₁] [Module R M₂] [Module R M₃] {f : M₁ →ₗ[R] M₂}
  {g : M₂ →ₗ[R] M₃} {p₁ : Submodule R M₁} {p₂ : Submodule R M₂} {p₃ : Submodule R M₃}

/-- **Exactness of restrictions to submodules.** For linear maps `f : M₁ → M₂`, `g : M₂ → M₃`
carrying submodules `p₁ → p₂ → p₃`, the restricted pair is exact exactly when `f` maps `p₁` onto
the part of `p₂` killed by `g`. -/
theorem exact_restrict_iff (hf : ∀ x ∈ p₁, f x ∈ p₂) (hg : ∀ x ∈ p₂, g x ∈ p₃) :
    Function.Exact (f.restrict hf) (g.restrict hg) ↔ p₁.map f = p₂ ⊓ ker g := by
  rw [exact_iff, ker_restrict, range_restrict, eq_comm,
    ← (Submodule.map_injective_of_injective p₂.injective_subtype).eq_iff,
    Submodule.map_comap_subtype, Submodule.map_comap_subtype,
    inf_eq_right.2 (Submodule.map_le_iff_le_comap.2 hf)]

/-- The restriction `p₂ → p₃` of a linear map `g` carrying `p₂` into `p₃` is surjective exactly
when `g` maps `p₂` onto `p₃`. -/
theorem surjective_restrict_iff (hg : ∀ x ∈ p₂, g x ∈ p₃) :
    Function.Surjective (g.restrict hg) ↔ p₂.map g = p₃ := by
  rw [← range_eq_top, range_restrict, Submodule.comap_subtype_eq_top]
  exact ⟨fun h ↦ le_antisymm (Submodule.map_le_iff_le_comap.2 hg) h, fun h ↦ h.ge⟩

end LinearMap

namespace Function.Exact

section Semiring

variable {R : Type*} [Semiring R] {M₁ M₂ M₃ : Type*}
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
  [Module R M₁] [Module R M₂] [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
  {p₁ : Submodule R M₁} {p₂ : Submodule R M₂} {p₃ : Submodule R M₃}

/-- An injective exact pair restricts to a short exact sequence on a middle submodule, its
preimage under the first map, and its image under the second map. -/
theorem shortExact_restrict_of_comap_eq (hex : Exact f g) (hf : Injective f)
    (hc : p₂.comap f = p₁) (hm : p₂.map g = p₃)
    (ha : ∀ x ∈ p₁, f x ∈ p₂) (hb : ∀ x ∈ p₂, g x ∈ p₃) :
    Injective (f.restrict ha) ∧ Exact (f.restrict ha) (g.restrict hb) ∧
      Surjective (g.restrict hb) := by
  refine ⟨fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)), ?_,
    (LinearMap.surjective_restrict_iff hb).mpr hm⟩
  rw [LinearMap.exact_restrict_iff, ← hc, Submodule.map_comap_eq, inf_comm f.range,
    ← LinearMap.exact_iff.mp hex]

/-- In an exact sequence `M₁ → M₂ → M₃` whose first term is a finite set, the kernel of
`M₂ → M₃` is a finite set. -/
theorem finite_ker [Finite M₁] (hex : Exact f g) : Finite (LinearMap.ker g) :=
  .of_surjective (fun x ↦ ⟨f x, hex.apply_apply_eq_zero x⟩) fun y ↦
    ((hex y).1 y.property).imp fun _ ↦ Subtype.ext

end Semiring

/-- A set in the middle of an exact pair spans the middle module if its preimage under the
first map spans the source and its image under the second map spans the target. -/
theorem span_eq_top_of_preimage_of_image {R : Type*} [Ring R] {M₁ M₂ M₃ : Type*}
    [AddCommMonoid M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hex : Exact f g) {s : Set M₂} (hf : Submodule.span R (f ⁻¹' s) = ⊤)
    (hg : Submodule.span R (g '' s) = ⊤) :
    Submodule.span R s = ⊤ := by
  have hrange : f.range ≤ Submodule.span R s := by
    rw [← Submodule.map_top, ← hf, Submodule.map_le_iff_le_comap, Submodule.span_le]
    exact fun _ hx ↦ Submodule.subset_span hx
  exact (Submodule.comap_map_eq_self (hex.linearMap_ker_eq.trans_le hrange)).symm.trans
    (by rw [Submodule.map_span, hg, Submodule.comap_top])

/-- For an exact pair `f, g`, if the preimages of two submodules under `f` sum to the
whole source, then `g` maps their intersection onto the intersection of their images. -/
theorem map_inf_eq_of_comap_sup_eq_top {R : Type*} [Ring R] {M₁ M₂ M₃ : Type*}
    [AddCommMonoid M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hex : Exact f g) {p q : Submodule R M₂} (hspan : p.comap f ⊔ q.comap f = ⊤) :
    (p ⊓ q).map g = p.map g ⊓ q.map g := by
  refine le_antisymm (Submodule.map_inf_le _) ?_
  intro x hx
  obtain ⟨hxP, hxQ⟩ := Submodule.mem_inf.mp hx
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hxP
  obtain ⟨b, hb, hab⟩ := Submodule.mem_map.mp hxQ
  have hzero : g (a - b) = 0 := by rw [map_sub, hab, sub_self]
  obtain ⟨v, hv⟩ := (hex (a - b)).mp hzero
  have hv' : v ∈ p.comap f ⊔ q.comap f := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hv'
  have heq : a - f c = b + f d := by
    rw [map_add] at hv
    rw [sub_eq_iff_eq_add]
    calc
      a = b + (a - b) := by abel
      _ = b + f d + f c := by rw [← hv]; abel
  have hc' : f c ∈ p := Submodule.mem_comap.mp hc
  have hd' : f d ∈ q := Submodule.mem_comap.mp hd
  refine Submodule.mem_map.mpr ⟨a - f c, ?_, by simp [hex.apply_apply_eq_zero]⟩
  exact Submodule.mem_inf.mpr ⟨p.sub_mem ha hc', heq.symm ▸ q.add_mem hb hd'⟩

end Function.Exact
