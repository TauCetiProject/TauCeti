/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Complementary submodules under restriction, quotients and products

Complementarity under restriction, quotients and products, and finite free complements over
local rings.

**Restriction to a subspace.** Mathlib's `Submodule.isCompl_comap_subtype_of_isCompl_of_le`
restricts a complementary pair to a subspace that contains one of the two. This file characterises
complementarity of the restrictions of an arbitrary pair to a subspace `U`: the two intersections
with `U` must be disjoint and span `U`. For a general `U` spanning is a genuine condition, not a
consequence of the pair spanning the ambient module.

**Quotients.** The images of two submodules `A` and `B` in `M ⧸ p` are complementary exactly when
`A ⊔ p` and `B ⊔ p` meet in `p` and `A`, `B` and `p` together span `M`. This is the form in which
opposedness of filtrations induced on a graded piece is checked in the ambient module. Read through
complements, the isomorphism of quotients `M ⧸ p ≃ M' ⧸ q` induced by a linear isomorphism carrying
`p` to `q` is the restriction of that isomorphism to the complements.

**Products.** Complementarity is also preserved by products: a complementary pair in `E` and one in
`F` give a complementary pair in `E × F` (`IsCompl.prod`), and complementary pairs in every
factor of a family give a complementary pair of products of submodules (`IsCompl.pi`). This is
what lets a direct-sum decomposition be built factor by factor, and it is used that way for the
doubled totally real modules in `TauCeti/LinearAlgebra/TotallyReal/Basic.lean`.

A complement in a finite flat module over a local ring is finite free
(`Submodule.finite_free_of_isCompl`). In particular this applies to finite free ambient modules.
So a complemented submodule of full rank is the whole module
(`Submodule.eq_top_of_isCompl_of_finrank_eq`).

## Main results

* `Submodule.isCompl_comap_subtype_iff`: two submodules restrict to a complementary pair of
  submodules of `U` exactly when their intersections with `U` are disjoint and span `U`.
* `Submodule.isCompl_map_mkQ_iff`: complementarity of images in a quotient, read in the
  ambient module.
* `Submodule.quotientEquiv_trans_quotientEquivOfIsCompl`: an isomorphism of quotients induced by a
  linear isomorphism, read through matching complements, is its restriction to the complements.
* `IsCompl.prod`: a product of complementary pairs is complementary.
* `LinearEquiv.exists_isCompl_of_prod`: a product splitting `e : V ≃ₗ[R] H × W` identifying `H`
  with `H × {0}` induces a complement `Z` of `H` and an equivalence `W ≃ₗ[R] Z` matching `e.symm`.
* `IsCompl.pi`: the products of the members of a family of complementary pairs are complementary.
* `Submodule.finite_free_of_isCompl`: a direct summand of a finite flat module over a local ring
  is finite free.
* `Submodule.finrank_add_eq_of_isCompl_of_isLocalRing`: over a local ring, the ranks of
  complementary submodules of a finite flat module add up to the rank of the module.
* `Submodule.eq_top_of_isCompl_of_finrank_eq`: over a local ring, a complemented submodule of a
  finite flat module with the module's rank is the whole module.
* `Submodule.finrank_lt_of_isCompl_of_ne_bot`: over a domain satisfying rank-nullity, a nonzero
  summand of a finite torsion-free module has a complement of strictly smaller rank.
-/

public section

universe u v

namespace Submodule

/-- The traces of `A` and `B` on a subspace `U` are complementary in `U` exactly when the two
intersections with `U` are disjoint and together span `U`. -/
theorem isCompl_comap_subtype_iff {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module R M] {U A B : Submodule R M} :
    IsCompl (A.comap U.subtype) (B.comap U.subtype) ↔
      Disjoint (U ⊓ A) (U ⊓ B) ∧ U ≤ U ⊓ A ⊔ U ⊓ B := by
  simp [U.mapIic.isCompl_iff, Set.Iic.isCompl_iff, le_antisymm_iff]

/-- The images of two submodules in the quotient by `p` are complementary exactly when, after
adding `p`, they meet in `p`, and together with `p` they span the whole module. -/
theorem isCompl_map_mkQ_iff {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M]
    {p A B : Submodule R M} :
    IsCompl (A.map p.mkQ) (B.map p.mkQ) ↔ (p ⊔ A) ⊓ (p ⊔ B) ≤ p ∧ p ⊔ (A ⊔ B) = ⊤ := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← Submodule.map_sup, Submodule.map_mkQ_eq_top,
    ← (Submodule.comap_injective_of_surjective p.mkQ_surjective).eq_iff, Submodule.comap_inf,
    Submodule.comap_map_mkQ, Submodule.comap_map_mkQ, Submodule.comap_bot, Submodule.ker_mkQ]
  exact and_congr_left' ⟨le_of_eq, fun h ↦ le_antisymm h (le_inf le_sup_left le_sup_left)⟩

/-- The isomorphism of quotients `M ⧸ p ≃ M' ⧸ q` induced by `e : M ≃ M'` with `e (p) = q`, read
through complements `H` of `p` and `H'` of `q` with `e (H) = H'`, is the restriction of `e` to
`H`. -/
theorem quotientEquiv_trans_quotientEquivOfIsCompl {R M M' : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] {p H : Submodule R M} {q H' : Submodule R M'}
    (e : M ≃ₗ[R] M') (hpq : p.map (e : M →ₗ[R] M') = q) (hH : IsCompl p H) (hH' : IsCompl q H')
    (hHH' : H.map (e : M →ₗ[R] M') = H') :
    (Quotient.equiv p q e hpq).trans (quotientEquivOfIsCompl q H' hH') =
      (quotientEquivOfIsCompl p H hH).trans (e.ofSubmodules H H' hHH') := by
  ext x
  obtain ⟨y, rfl⟩ := (quotientEquivOfIsCompl p H hH).symm.surjective x
  simp only [LinearEquiv.trans_apply, quotientEquivOfIsCompl_symm_apply, Quotient.equiv_apply,
    mapQ_apply, LinearEquiv.coe_toLinearMap]
  rw [← LinearEquiv.ofSubmodules_apply (h := hHH'), quotientEquivOfIsCompl_apply_mk_right,
    quotientEquivOfIsCompl_apply_mk_right]

end Submodule

section Prod

variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
variable {L₁ L₂ : Submodule R E} {M₁ M₂ : Submodule R F}

/-- Products of complementary submodules are complementary. -/
theorem IsCompl.prod (hL : IsCompl L₁ L₂) (hM : IsCompl M₁ M₂) :
    IsCompl (L₁.prod M₁) (L₂.prod M₂) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [Submodule.prod_inf_prod, hL.inf_eq_bot, hM.inf_eq_bot, Submodule.prod_bot]
  · rw [Submodule.prod_sup_prod, hL.sup_eq_top, hM.sup_eq_top, Submodule.prod_top]

/-- Given a linear equivalence `e : V ≃ₗ[R] H × W` identifying `H` with `H × {0}`, the image
`Z = range (e.symm ∘ₗ inr)` is a complement of `H` in `V` equipped with a linear equivalence
`eW : W ≃ₗ[R] Z` such that `(H.prodEquivOfIsCompl Z hHZ) (h, eW w) = e.symm (h, w)`. -/
theorem LinearEquiv.exists_isCompl_of_prod {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddCommMonoid W] [Module R W] {H : Submodule R V}
    (e : V ≃ₗ[R] H × W) (he : ∀ h : H, e h = (h, 0)) :
    ∃ (Z : Submodule R V) (hHZ : IsCompl H Z) (eW : W ≃ₗ[R] Z),
      ∀ (h : H) (w : W), (H.prodEquivOfIsCompl Z hHZ) (h, eW w) = e.symm (h, w) := by
  let j : W →ₗ[R] V := e.symm.toLinearMap.comp (LinearMap.inr R H W)
  have hj : Function.Injective j := e.symm.injective.comp fun _ _ h ↦ by simpa using h
  have hH : (LinearMap.range (LinearMap.inl R H W)).map e.symm.toLinearMap = H := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨_, ⟨h, rfl⟩, hv⟩ ↦ by simp [← hv, e.symm_apply_eq.mpr (he h).symm],
      fun hv ↦ ⟨(⟨v, hv⟩, 0), ⟨⟨v, hv⟩, rfl⟩, e.symm_apply_eq.mpr (he ⟨v, hv⟩).symm⟩⟩
  have hHZ : IsCompl H (LinearMap.range j) := by
    have hc := (Submodule.orderIsoMapComap e.symm).isCompl (by
      rw [LinearMap.range_inl, LinearMap.range_inr]; exact Submodule.isCompl_fst_snd R H W :
        IsCompl (LinearMap.range (LinearMap.inl R H W)) (LinearMap.range (LinearMap.inr R H W)))
    simpa [Submodule.orderIsoMapComap_apply, hH, ← LinearMap.range_comp, j, -LinearMap.range_inl,
      -LinearMap.range_inr] using hc
  refine ⟨LinearMap.range j, hHZ, LinearEquiv.ofInjective j hj, fun h w ↦ e.injective ?_⟩
  rw [Submodule.coe_prodEquivOfIsCompl', map_add, he, LinearEquiv.ofInjective_apply]
  simp [j]

end Prod

section Pi

variable {R ι : Type*} [Semiring R] {φ : ι → Type*} [∀ i, AddCommMonoid (φ i)]
  [∀ i, Module R (φ i)] {p q : (i : ι) → Submodule R (φ i)}

/-- Products of complementary submodules are complementary, for any family of factors. -/
theorem IsCompl.pi (h : ∀ i, IsCompl (p i) (q i)) :
    IsCompl (Submodule.pi Set.univ p) (Submodule.pi Set.univ q) := by
  refine ⟨Submodule.disjoint_def.2 fun x hp hq => funext fun i =>
    Submodule.disjoint_def.1 (h i).disjoint _ (hp i trivial) (hq i trivial),
    codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  -- split every coordinate along its complementary pair
  choose a ha b hb hab using fun i => Submodule.mem_sup.1 ((h i).sup_eq_top ▸
    Submodule.mem_top : x i ∈ p i ⊔ q i)
  exact Submodule.mem_sup.2 ⟨a, fun i _ => ha i, b, fun i _ => hb i, funext hab⟩

end Pi

namespace Submodule

/-- A direct summand of a finite flat module over a local ring is finite free. -/
theorem finite_free_of_isCompl {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M]
    (S : Submodule R M) {T : Submodule R M} (h : IsCompl S T) :
    Module.Finite R S ∧ Module.Free R S := by
  have : Module.Finite R S := .equiv (Submodule.quotientEquivOfIsCompl _ _ h.symm)
  have : Module.Flat R S := Module.Flat.of_retract S.subtype
    (S.projectionOnto T h) (by ext; simp)
  exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

/-- Over a local ring, the ranks of complementary submodules of a finite flat module add up to the
rank of the module. -/
theorem finrank_add_eq_of_isCompl_of_isLocalRing {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M]
    {T T' : Submodule R M} (h : IsCompl T T') :
    Module.finrank R T + Module.finrank R T' = Module.finrank R M := by
  obtain ⟨_, _⟩ := T.finite_free_of_isCompl h
  obtain ⟨_, _⟩ := T'.finite_free_of_isCompl h.symm
  rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl T T' h).finrank_eq]

/-- **A complemented submodule of full rank is everything**, over a local ring: if `T` has a
complement `T'` in a finite flat module `M` and `T` has the rank of `M`, then `T = M`. Without
the complement this fails: over a discrete valuation ring with uniformizer `ϖ`, the submodule
`ϖ M` has the rank of `M`. -/
theorem eq_top_of_isCompl_of_finrank_eq {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M]
    {T T' : Submodule R M} (hcompl : IsCompl T T') (h : Module.finrank R T = Module.finrank R M) :
    T = ⊤ := by
  -- The complement `T'` is finite free of rank zero.
  obtain ⟨_, _⟩ := T'.finite_free_of_isCompl hcompl.symm
  have hT' : Module.finrank R T' = 0 := by
    have := finrank_add_eq_of_isCompl_of_isLocalRing hcompl
    omega
  rw [Module.finrank_eq_zero_iff_of_free] at hT'
  exact eq_top_of_isCompl_bot (T'.eq_bot_of_subsingleton ▸ hcompl)

/-- Over a domain satisfying rank-nullity (for instance a commutative domain or a division ring), a
nonzero summand of a finite torsion-free module has a complement of strictly smaller rank. -/
theorem finrank_lt_of_isCompl_of_ne_bot {R : Type u} {M : Type v} [Ring R] [IsDomain R]
    [StrongRankCondition R] [HasRankNullity.{v} R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] [Module.Finite R M]
    {S T : Submodule R M} (h : IsCompl S T) (hS : S ≠ ⊥) :
    Module.finrank R T < Module.finrank R M := by
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  have : Module.Finite R S := .equiv (Submodule.quotientEquivOfIsCompl _ _ h.symm)
  have : Module.Finite R T := .equiv (Submodule.quotientEquivOfIsCompl _ _ h)
  have hr := S.finrank_quotient_add_finrank
  rw [(Submodule.quotientEquivOfIsCompl _ _ h).finrank_eq] at hr
  have hs : 0 < Module.finrank R S := Module.finrank_pos
  omega

end Submodule
