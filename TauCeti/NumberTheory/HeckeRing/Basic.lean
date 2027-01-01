/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.Group.Submonoid.Pointwise
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.NumberTheory.HeckeRing.Defs
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.DoubleCoset.RightCoset
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coset.RightCosetFamily
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.DoubleCoset.Map

/-!
# Hecke rings: the double coset API

Basic API for the double cosets `HeckeCoset` indexing a Hecke coset module, following
[Shimura][shimura1971], Chapter 3. This file provides representatives of double cosets, the
characterisation of when two elements give the same double coset, and the quotient
`Γ₁ ⧸ (Γ₁ ∩ gΓ₂g⁻¹)` indexing the left cosets inside a double coset `Γ₁gΓ₂`, which is used to
define the Hecke product in later files and is finite for a Hecke triple. It also houses
the basis-element API of the coset module: `HeckeCosetModule.single` with its evaluation,
summation, and additivity laws, the `induction_linear` principle, and the transported
`Module` instance — placed at this layer so every later file (convolution, one, and the
coset actions) can build on one shared vocabulary. Finally it defines the degree of a
double coset, the number of left cosets in its decomposition, together with its
relative-index form, since that count is read straight off `DecompQuotient`.

The coset vocabulary is vendored from mathlib4 PR
[#41253](https://github.com/leanprover-community/mathlib4/pull/41253) (Chris Birkbeck). The
degree section is instead ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/HeckeRIngs/AbstractHeckeRing/Degree.lean`, Chris Birkbeck,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>).

## Main definitions

* `HeckeCoset.toSet`: the underlying set `H₁gH₂` of a double coset.
* `HeckeCoset.rep`: a chosen representative in `Δ`.
* `HeckeCoset.map`: functoriality in the triple `(Δ, H₁, H₂)` along inclusions — widening the
  coefficient subgroups can only merge double cosets, never split them. Its computation rule is
  `map_mk` and its functor laws are `map_id` and `map_map`; `HeckeRing.GL2.toLevelOneCoset`
  (`HeckeRing/GL2/Gamma0/CosetMap.lean`) is its `Γ₀`-specialisation.
* `HeckeCoset.mapHom`: a double coset `H₁gH₂` carried along a group homomorphism `φ` to the
  double coset `φ(H₁)φ(g)φ(H₂)` of `φ(Δ)`, whose underlying set is the image of `H₁gH₂`
  (`HeckeCoset.toSet_mapHom`); the image of a Hecke triple is a Hecke triple
  (`IsHeckeTriple.map`).
* `HeckeCoset.restrict` and `HeckeCoset.restrictEquiv`: a Hecke coset re-read over a subgroup
  `H` containing its whole triple, and the resulting equivalence of quotients. Where
  `HeckeCoset.map` moves a coset along inclusions *within* a fixed ambient group, these move it
  *between* ambient groups — the case a theorem needs when it is applied along a homomorphism
  defined only on a subgroup.
* `DoubleCoset.DecompQuotient`: the quotient `Γ₁ ⧸ (Γ₁ ∩ gΓ₂g⁻¹)` indexing the left cosets
  in `Γ₁gΓ₂`; finite for a Hecke triple. Its mirror `DecompQuotient Γ₂ Γ₁ g⁻¹` indexes the
  right cosets `Γ₁a`, and is finite too.
* `DoubleCoset.decompQuotientEquivMapOfInjective`: that quotient transported along an injective
  homomorphism, with `DoubleCoset.map_subgroupOf_smul` for the subgroup underneath it.
* `DoubleCoset.decompQuotientEquivMapOfKerInfLe`: the same transport **without** injectivity,
  under an ambient subgroup `H` containing `Γ₂` and receiving `g⁻¹ Γ₁ g`, and
  `φ.ker ⊓ H ≤ Γ₂`. The target element is supplied by an equation `hd : φ g = d`, so a consumer
  holding `(φ g)⁻¹` rather than `φ g⁻¹` needs no type transport of its own. This is the version a
  fundamental-domain statement needs: the group that acts
  faithfully on `ℍ` is a *quotient*, so the homomorphism reaching it is deliberately non-injective,
  and the kernel is absorbed by the denominator instead.
* `DoubleCoset.decompQuotientEquivOfInf`: bijection `DecompQuotient H H g ≃ DecompQuotient H' H' g`
  for `g ∈ P` when `H = H' ⊓ P` meets every left coset of `H' ∩ g H' g⁻¹` in `H'`.
* `HeckeCosetModule.single`: the basis element `b • [D]` of the Hecke coset module, with
  `single_apply`, `sum_single_index`, `smul_single_one`, `single_add`, `induction_linear`,
  and the `Module R` instance `HeckeCosetModule.instModule`.
* Pointwise evaluation of the coset module: `zero_apply`, `add_apply`, `smul_apply`,
  `mem_support_iff`, `notMem_support_iff`, `sum_def`, `sum_apply` and `sum_smul_index`, and the
  basis expansion `eq_sum_smul_single`, and `mem_span_image_single_one_iff` describes the spans of
  sets of unit basis elements.
  `HeckeCosetModule` is a `def` over `Finsupp` carrying transported instances, so Mathlib's
  `Finsupp` evaluation lemmas hold *definitionally* — they can be applied in term mode — but
  `rw`, `simp` and `grind` match syntactically and so cannot see through the wrapper. These
  restatements are what makes those facts usable tactically.

  In particular these do not compete with their `Finsupp` originals: at this type
  `simp [Finsupp.mem_support_iff]` reports the argument as unused and `simp [add_apply]`
  makes no progress, because neither left-hand side matches through the wrapper. The wrapper
  restatement is the only form `simp` can apply.
* `HeckeCoset.invEquiv`: inversion `H₁gH₂ ↦ H₂g⁻¹H₁` of double cosets, a bijection
  `H₁\Δ/H₂ ≃ H₂\Δ⁻¹/H₁` onto the double cosets of the pointwise inverse submonoid `Δ⁻¹`, and
  `HeckeCosetModule.invLinearEquiv`, its linear extension to Hecke coset modules; the
  `IsHeckeTriple.inv` instance makes `(H₂, Δ⁻¹, H₁)` a Hecke triple whenever `(H₁, Δ, H₂)` is.
  That inversion reverses the convolution product is proved in
  `TauCeti.NumberTheory.HeckeRing.Inversion`.
* `HeckeCoset.degree`: the number of left cosets in the decomposition of a double coset,
  with `degree_eq_relIndex` and `degree_mk` presenting it as a relative index,
  `degree_eq_natCard_decompQuotient` as the (hypothesis-free) count of that quotient, and
  `degree_one` the identity coset.

## Main results

* `HeckeCoset.eq_iff`: `mk H₁ H₂ g = mk H₁ H₂ h ↔ H₁gH₂ = H₁hH₂`, with `HeckeCoset.mk_congr_val`
  when `g` and `h` have the same underlying element of `G` and `HeckeCoset.rep_map_mem_doubleCoset`
  for chosen representatives of mapped cosets.
* `HeckeCoset.toSet_injective`: a double coset is determined by its underlying set.
* `HeckeCoset.eq_of_mem_doubleCoset_rep`: two double cosets sharing a point are equal, and
  `HeckeCoset.rep_coe_injective`: distinct double cosets `H₁gH₂` have representatives in distinct
  left cosets of `H₂`.
* `IsHeckeTriple.mem_of_mem_doubleCoset`: the double coset `H₁gH₂` of `g ∈ Δ` lies in `Δ` for a
  Hecke triple, the case of `Submonoid.mem_of_mem_doubleCoset`.
* `HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_of_mem`,
  `HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_of_notMem`: the function `∑_D f(D) 1_D` on
  `G` of `f ∈ HeckeCosetModule Δ H₁ H₂ R` takes the value `f(D)` on each double coset `D`, and
  vanishes outside `Δ` when `H₁` and `H₂` lie in `Δ`;
  `HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_mul_mul`: this function is invariant under
  `H₁` on the left and `H₂` on the right, hence, for a Hecke ring, under conjugation by `H`.
* `DoubleCoset.doubleCoset_eq_iUnion_rightCosets` and
  `DoubleCoset.op_mul_out_inv_smul_injective`: Shimura's decomposition `Γ₁gΓ₂ = ⊔ᵥ Γ₁(gτᵥ⁻¹)`
  into *right* cosets, indexed without repetition by `DecompQuotient Γ₂ Γ₁ g⁻¹` — the mirror of
  `DoubleCoset.doubleCoset_eq_iUnion_leftCosets` and `mk_out_mul_injective`.
* `DoubleCoset.rightCosetRep_mem`, `DoubleCoset.exists_mem_out_mul_inv_eq_mul_rightCosetRep` and
  `DoubleCoset.exists_bijective_rightCosetRep_smul_eq`: the representatives `δ τᵥ⁻¹` lie in any
  submonoid containing `δ` and `Γ₂`; an element `δ h₂⁻¹` of the double coset is a `Γ₁`-multiple of
  the representative of `h₂`'s class; and any family of representatives of the right cosets is
  matched with the chosen one by a bijection — the coset bookkeeping every operator built by
  summing over the decomposition (slash sums, Hecke sums on a representation) reindexes with.
* `DoubleCoset.card_filter_eq_of_rightCosetRep_smul_eq`: a family naming each right coset of the
  double coset exactly `m` times has exactly `m` members over each chosen representative — the
  counting half of collapsing such a sum to `m •` the operator.
* `DoubleCoset.doubleCoset_mul_doubleCoset_eq_iUnion_rightCosets`: Shimura's covering identity —
  the products `aᵢbⱼ` of two families of right-coset representatives cover the product set
  `Γ₁δ₁Γ₂ · Γ₂δ₂Γ₃`, though not without repetition.
* `IsHeckeTriple.commensurable_conjAct_inv_left`, and the `Finite` instance beside it: that
  right-coset index is finite, the mirror of the `Fintype` instance on `DecompQuotient H₁ H₂ g`.
* `HeckeCoset.restrict_bijective`, with `HeckeCoset.restrict_injective` and
  `HeckeCoset.restrict_surjective`: restriction loses nothing — the double cosets of `Δ` and those
  of `Δ.comap H.subtype` are the same objects described twice.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971]
* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `Lib/Shimura/Transfer/MarkedPairs`
  (`New.Variety.heckeAlgebra.heckeCosetFn_conj`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  `HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_mul_mul` is its two-sided form, for any
  Hecke coset module and the function `∑_D f(D) 1_D` in place of the coset function of an element
  of the group ring.
-/

public section

open DoubleCoset Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

namespace HeckeCoset

variable {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

/-- The underlying set `H₁gH₂` of a double coset, well-defined on the quotient.

The `@[simp]` lemma `toSet_mk` evaluates it at a representative and `toSet_eq_doubleCoset_rep` at
the chosen `rep`. Mathlib's `DoubleCoset.quotToDoubleCoset` is the analogue for the double cosets
of the whole group `G` rather than of the submonoid `Δ`. -/
def toSet (D : HeckeCoset Δ H₁ H₂) : Set G :=
  Quotient.lift (fun g : Δ ↦ doubleCoset (g : G) H₁ H₂) (fun _ _ h ↦ h) D

/-- The chosen representative in `Δ` of a double coset `D`, picked by `Quotient.out`: it lies
in `D.toSet` (`rep_mem`), and `mk_rep` recovers `D` from it. The choice is arbitrary —
`(mk H₁ H₂ w).rep` need not be `w`; it only spans the same double coset (`doubleCoset_rep_mk`). -/
noncomputable def rep (D : HeckeCoset Δ H₁ H₂) : Δ := Quotient.out D

/-- The chosen representative of a double coset `D` is `Quotient.out D`. -/
-- Deliberately not `@[simp]`: `mk_rep` is the `simp` normal form eliminating `rep`, and its
-- left-hand side matches on `rep` itself. `rep` is not `@[expose]`d, so importing modules cannot
-- reach this by `rfl`; rewriting along it, in either direction, is how they move between `rep`
-- and the `Quotient.out` form Mathlib's quotient API is stated in.
theorem rep_def (D : HeckeCoset Δ H₁ H₂) : D.rep = Quotient.out D := (rfl)

/-- The double coset of a chosen representative is the double coset it was chosen from. -/
-- The `simp` normal form eliminating `rep`. Mathlib's `Quotient.out_eq'` is the same fact one
-- level down, but matches on `Quotient.mk''` and `Quotient.out` rather than the `mk` and `rep`
-- wrappers, so it is not a substitute here.
@[simp] lemma mk_rep (D : HeckeCoset Δ H₁ H₂) : mk H₁ H₂ D.rep = D := Quotient.out_eq' D

/-- Two elements of `Δ` define the same `HeckeCoset` iff their double cosets coincide.

The right-hand side is an equality of subsets of the ambient group `G`, so `g` and `h` are
identified through elements of `H₁` and `H₂` that need not lie in `Δ`. Use
`HeckeCoset.mk_eq_mk_of_mem` for the one-directional form starting from a membership. -/
lemma eq_iff {g h : Δ} : mk H₁ H₂ g = mk H₁ H₂ h ↔ doubleCoset (g : G) H₁ H₂ =
    doubleCoset (h : G) H₁ H₂ := Quotient.eq

/-- The underlying set of the double coset of `g` is `H₁gH₂`.

For an arbitrary double coset, rather than an explicit `mk H₁ H₂ g`, use
`toSet_eq_doubleCoset_rep`. -/
-- Evaluates `toSet` at an explicit representative, which is how concrete coset calculations
-- present a double coset.
@[simp] lemma toSet_mk (g : Δ) : toSet (mk H₁ H₂ g) = doubleCoset (g : G) H₁ H₂ := (rfl)

/-- The underlying set of a double coset is the double coset of its chosen representative.

For an explicit `mk H₁ H₂ g` use `toSet_mk` instead; `rep_mem` is the membership fact this
yields. -/
-- Deliberately not `@[simp]`: the `rep` its right-hand side introduces is matched by neither
-- `mk_rep` nor `doubleCoset_rep_mk`.
lemma toSet_eq_doubleCoset_rep (D : HeckeCoset Δ H₁ H₂) :
    D.toSet = doubleCoset (D.rep : G) H₁ H₂ := by rw [← toSet_mk, mk_rep]

/-- **Membership in the underlying set characterises the double coset**: for `g : Δ`, the element
`g` lies in `D.toSet` exactly when `D` is the double coset of `g`.

This is the elimination rule for `toSet`: it turns a membership into an equation between double
cosets, so a consumer need not unfold the quotient. It is the `Δ`-indexed analogue of Mathlib's
`DoubleCoset.mem_quotToDoubleCoset_iff`, which characterises membership for the double cosets of
the whole group `G`. -/
-- Not `@[simp]`, matching Mathlib's `mem_quotToDoubleCoset_iff`: at an explicit `mk H₁ H₂ w` the
-- `@[simp]` lemma `toSet_mk` already evaluates the `toSet` away, so the only goals this would fire
-- on are those stated at an abstract `D`, where turning a membership into an equation of cosets is
-- a choice the caller should make.
lemma mem_toSet_iff {D : HeckeCoset Δ H₁ H₂} {g : Δ} : (g : G) ∈ D.toSet ↔ mk H₁ H₂ g = D := by
  constructor
  · intro hg
    rw [toSet_eq_doubleCoset_rep] at hg
    rw [← mk_rep D]
    exact eq_iff.mpr (doubleCoset_eq_of_mem hg)
  · rintro rfl
    rw [toSet_mk]
    exact mem_doubleCoset_self H₁ H₂ _

/-- The chosen representative of a double coset `D` lies in the double coset of `g : Δ` exactly
when `D` is the double coset of `g`.

This is `mem_toSet_iff` read at the representative of `D` instead of at `g`. -/
-- Not `@[simp]`, for the same reason as `mem_toSet_iff`.
lemma rep_mem_doubleCoset_iff (D : HeckeCoset Δ H₁ H₂) (g : Δ) :
    (D.rep : G) ∈ doubleCoset (g : G) H₁ H₂ ↔ mk H₁ H₂ g = D := by
  rw [← toSet_mk, mem_toSet_iff, mk_rep, eq_comm]

/-- A double coset is determined by its underlying set.

This is `eq_iff` read at the level of double cosets rather than of representatives; the `Iff` form
`D₁.toSet = D₂.toSet ↔ D₁ = D₂` is `toSet_injective.eq_iff`. -/
lemma toSet_injective : Function.Injective (toSet : HeckeCoset Δ H₁ H₂ → Set G) :=
  Quotient.ind₂ fun a b h ↦ eq_iff.mpr (by rwa [← toSet_mk a, ← toSet_mk b])

/-- **Double cosets sharing a point are equal**: if `x` lies in the double cosets of the
representatives of `D` and of `D'`, then `D = D'`. -/
lemma eq_of_mem_doubleCoset_rep {D D' : HeckeCoset Δ H₁ H₂} {x : G}
    (hx : x ∈ doubleCoset (D.rep : G) H₁ H₂) (hx' : x ∈ doubleCoset (D'.rep : G) H₁ H₂) :
    D = D' :=
  toSet_injective <| by
    rw [toSet_eq_doubleCoset_rep, toSet_eq_doubleCoset_rep]
    exact eq_of_not_disjoint (Set.not_disjoint_iff.mpr ⟨x, hx, hx'⟩)

/-- **Distinct double cosets have representatives in distinct left cosets**: double cosets whose
representatives lie in the same left coset of `H₂` are equal. -/
lemma rep_coe_injective :
    Function.Injective fun D : HeckeCoset Δ H₁ H₂ ↦ ((D.rep : G) : G ⧸ H₂) := fun D D' h ↦
  eq_of_mem_doubleCoset_rep (mem_doubleCoset_self H₁ H₂ (D.rep : G))
    (mem_doubleCoset_of_quotient_eq H₁.one_mem (by rw [_root_.one_mul]; exact h))

/-- The chosen representative of a double coset lies in its underlying set.

The membership form of `toSet_eq_doubleCoset_rep`, for an arbitrary double coset. At an explicit
`mk H₁ H₂ w`, use `rep_mk_mem_doubleCoset` instead. -/
lemma rep_mem (D : HeckeCoset Δ H₁ H₂) : (D.rep : G) ∈ D.toSet :=
  D.toSet_eq_doubleCoset_rep ▸ mem_doubleCoset_self H₁ H₂ _

/-- The chosen representative of `mk H₁ H₂ w` lies in the double coset of `w`.

The `toSet`-evaluated form of `rep_mem` at an explicit `mk H₁ H₂ w`. Its mirror
`mem_doubleCoset_rep_mk` states the same relation with the two elements exchanged: `w` left of
the `∈` and the representative inside the `doubleCoset`. -/
-- Only this one survives `simp`: the `@[simp]` lemma `doubleCoset_rep_mk` matches on the double
-- coset *of* the representative, which does not occur here.
lemma rep_mk_mem_doubleCoset (w : Δ) :
    (((mk H₁ H₂ w).rep : Δ) : G) ∈ doubleCoset (w : G) H₁ H₂ := by
  simpa only [toSet_mk] using rep_mem (mk H₁ H₂ w)

/-- **`mk` and `rep` name the same double coset**: the chosen representative of `mk H₁ H₂ w`
spans the double coset `w` was taken from.

The cancellation holds only inside `doubleCoset`: `(mk H₁ H₂ w).rep = w` is false in general, as
the representative is chosen arbitrarily from the coset. `mem_doubleCoset_rep_mk` and
`rep_mk_mem_doubleCoset` are its membership forms. -/
-- The second `@[simp]` rule eliminating `rep`, and no competition with `mk_rep`: that one cancels
-- `mk` applied to a `rep`, this one `rep` applied to a `mk`.
@[simp] lemma doubleCoset_rep_mk (w : Δ) :
    doubleCoset (((mk H₁ H₂ w).rep : Δ) : G) H₁ H₂ = doubleCoset (w : G) H₁ H₂ :=
  doubleCoset_eq_of_mem (rep_mk_mem_doubleCoset w)

/-- `w` lies in the double coset of the chosen representative of `mk H₁ H₂ w`.

The mirror of `rep_mk_mem_doubleCoset`, which places the representative left of the membership and
`w` inside the double coset; both hold because `doubleCoset_rep_mk` identifies the two sets. -/
-- Use in term position: the conclusion is deliberately not in `simp` normal form, since the
-- `@[simp]` lemma `doubleCoset_rep_mk` rewrites it back to `mem_doubleCoset_self`.
lemma mem_doubleCoset_rep_mk (w : Δ) : (w : G) ∈ doubleCoset (((mk H₁ H₂ w).rep : Δ) : G) H₁ H₂ :=
  (doubleCoset_rep_mk w).symm ▸ mem_doubleCoset_self H₁ H₂ _

/-- `mk H₁ H₂ g₁ = mk H₁ H₂ g₂` when `g₁` lies in the double coset of `g₂`.

The one-directional form of `eq_iff`, starting from a membership rather than an equality of sets.
The membership is between the images in `G`, so call sites typically supply it as
`DoubleCoset.mem_doubleCoset.mpr ⟨l, hl, r, hr, _⟩` after unfolding any `Δ`-side coercion.
Mathlib's `DoubleCoset.mk_eq_of_doubleCoset_eq` does not cover this: its conclusion lands in the
double coset quotient of all of `G`, not in `HeckeCoset Δ H₁ H₂`. -/
lemma mk_eq_mk_of_mem {g₁ g₂ : Δ} (h : (g₁ : G) ∈ doubleCoset (g₂ : G) H₁ H₂) :
    mk H₁ H₂ g₁ = mk H₁ H₂ g₂ :=
  eq_iff.mpr (doubleCoset_eq_of_mem h)

/-- Two elements of `Δ` with equal underlying group elements define the same `HeckeCoset`,
irrespective of how their `Δ`-memberships are bundled. -/
lemma mk_congr_val {g₁ g₂ : Δ} (h : (g₁ : G) = (g₂ : G)) : mk H₁ H₂ g₁ = mk H₁ H₂ g₂ :=
  congrArg (mk H₁ H₂) (Subtype.ext h)

section Map

variable {Δ' : Submonoid G} {H₁' H₂' : Subgroup G}

/-- **Functoriality of `HeckeCoset` in its triple.** Inclusions `Δ ≤ Δ'`, `H₁ ≤ H₁'` and
`H₂ ≤ H₂'` send `H₁ g H₂` to `H₁' g H₂'`: widening the coefficient subgroups can only merge
double cosets, never split them.

Compute with `map_mk`: the underlying element of `G` is unchanged, only retyped into `Δ'` by
`Submonoid.inclusion`. The functor laws are `map_id` and `map_map`; all three are `@[simp]`.
This widens subgroups inside one fixed ambient group — transporting a double coset along a
homomorphism `G →* G'` is a different operation, `HeckeCoset.mapHom`, carried out for the
decomposition quotient by `DoubleCoset.decompQuotientEquivMapOfInjective`. -/
def map (hΔ : Δ ≤ Δ') (h₁ : H₁ ≤ H₁') (h₂ : H₂ ≤ H₂') :
    HeckeCoset Δ H₁ H₂ → HeckeCoset Δ' H₁' H₂' :=
  Quotient.map (Submonoid.inclusion hΔ) fun a b hab ↦ by
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hb⟩ := DoubleCoset.rel_iff.mp hab
    exact DoubleCoset.rel_iff.mpr ⟨γ₁, h₁ hγ₁, γ₂, h₂ hγ₂, hb⟩

/-- The computation rule for `map`: it keeps the representative, re-typed by the inclusion `hΔ`.

The representative lands in `Δ'`, not in `G`, so a call site holding `g : Δ` needs no coercion of
its own. Its neighbours `map_id` and `map_map` are instead stated for an arbitrary coset. -/
-- Mathlib's `Quotient.map_mk` cannot match through the `map` and `mk` wrappers, so this
-- restatement is the form `simp` applies.
@[simp] lemma map_mk (hΔ : Δ ≤ Δ') (h₁ : H₁ ≤ H₁') (h₂ : H₂ ≤ H₂') (g : Δ) :
    map hΔ h₁ h₂ (mk H₁ H₂ g) = mk H₁' H₂' (Submonoid.inclusion hΔ g) := (rfl)

@[simp] lemma map_id (D : HeckeCoset Δ H₁ H₂) :
    map (le_refl Δ) (le_refl H₁) (le_refl H₂) D = D :=
  Quotient.inductionOn D fun _ ↦ rfl

variable {Δ'' : Submonoid G} {H₁'' H₂'' : Subgroup G}

@[simp] lemma map_map (hΔ : Δ ≤ Δ') (h₁ : H₁ ≤ H₁') (h₂ : H₂ ≤ H₂') (hΔ' : Δ' ≤ Δ'')
    (h₁' : H₁' ≤ H₁'') (h₂' : H₂' ≤ H₂'') (D : HeckeCoset Δ H₁ H₂) :
    map hΔ' h₁' h₂' (map hΔ h₁ h₂ D) = map (hΔ.trans hΔ') (h₁.trans h₁') (h₂.trans h₂') D :=
  Quotient.inductionOn D fun _ ↦ rfl

/-- `HeckeCoset.map` preserves the identity double coset. -/
@[simp] lemma map_one {H H' : Subgroup G} (hΔ : Δ ≤ Δ') (hH : H ≤ H') :
    map hΔ hH hH (1 : HeckeCoset Δ H H) = (1 : HeckeCoset Δ' H' H') := by
  rw [one_def, one_def, map_mk]
  exact mk_congr_val (by simp)

/-- The chosen representative of `D.map hΔ h₁ h₂` lies in the `(H₁', H₂')`-double coset of
`D.rep`. -/
theorem rep_map_mem_doubleCoset (hΔ : Δ ≤ Δ') (h₁ : H₁ ≤ H₁') (h₂ : H₂ ≤ H₂')
    (D : HeckeCoset Δ H₁ H₂) :
    (((D.map hΔ h₁ h₂).rep : Δ') : G) ∈ doubleCoset (D.rep : G) H₁' H₂' := by
  have hmap : D.map hΔ h₁ h₂ = mk H₁' H₂' (Submonoid.inclusion hΔ D.rep) := by
    conv_lhs => rw [← mk_rep D, map_mk]
  simpa only [hmap, Submonoid.coe_inclusion] using
    rep_mk_mem_doubleCoset (H₁ := H₁') (H₂ := H₂') (Submonoid.inclusion hΔ D.rep)

end Map

/-- Induction: to prove something for all double cosets, prove it for `mk H₁ H₂ g`. -/
protected lemma induction {motive : HeckeCoset Δ H₁ H₂ → Prop}
    (h : ∀ g : Δ, motive (mk H₁ H₂ g)) :
    ∀ D, motive D :=
  Quotient.ind h

/-- Two-argument induction for double cosets. -/
protected lemma induction₂ {motive : HeckeCoset Δ H₁ H₂ → HeckeCoset Δ H₁ H₂ → Prop}
    (h : ∀ g₁ g₂ : Δ, motive (mk H₁ H₂ g₁) (mk H₁ H₂ g₂)) : ∀ D₁ D₂, motive D₁ D₂ := fun D₁ D₂ ↦
  Quotient.inductionOn₂ D₁ D₂ h

section MapHom

variable {G' : Type*} [Group G'] {φ : G →* G'}

variable (φ) in
/-- **Double cosets along a group homomorphism.** `φ : G →* G'` sends the double coset `H₁ g H₂` of
`Δ` to the double coset `φ(H₁) φ(g) φ(H₂)` of `φ(Δ)`, whose underlying set is the image of
`H₁ g H₂` (`toSet_mapHom`). -/
def mapHom : HeckeCoset Δ H₁ H₂ → HeckeCoset (Δ.map φ) (H₁.map φ) (H₂.map φ) :=
  Quotient.map (fun g : Δ ↦ ⟨φ g, Submonoid.mem_map_of_mem φ g.property⟩) fun a b hab ↦ by
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hb⟩ := DoubleCoset.rel_iff.mp hab
    exact DoubleCoset.rel_iff.mpr ⟨φ γ₁, mem_map_of_mem φ hγ₁, φ γ₂, mem_map_of_mem φ hγ₂,
      by simp only [hb, map_mul]⟩

variable (φ) in
/-- The computation rule for `mapHom`: the representative `g` goes to `φ g`. -/
@[simp]
lemma mapHom_mk (g : Δ) :
    mapHom φ (mk H₁ H₂ g) =
      mk (H₁.map φ) (H₂.map φ) ⟨φ g, Submonoid.mem_map_of_mem φ g.property⟩ :=
  (rfl)

variable (φ) in
/-- `mapHom` preserves the identity double coset. -/
@[simp]
lemma mapHom_one {H : Subgroup G} : mapHom φ (1 : HeckeCoset Δ H H) = 1 := by
  rw [one_def, one_def, mapHom_mk]
  exact mk_congr_val (_root_.map_one φ)

variable (φ) in
/-- **The underlying set of `mapHom φ D` is the image of that of `D`**: `φ` maps `H₁ g H₂` onto
`φ(H₁) φ(g) φ(H₂)`. -/
@[simp]
lemma toSet_mapHom (D : HeckeCoset Δ H₁ H₂) : (mapHom φ D).toSet = φ '' D.toSet := by
  induction D using HeckeCoset.induction with
  | h g => rw [mapHom_mk, toSet_mk, toSet_mk, coe_map, coe_map, image_doubleCoset]

variable (φ) in
/-- The chosen representative of `mapHom φ D` lies in the double coset of `φ` of the chosen
representative of `D`. -/
theorem rep_mapHom_mem_doubleCoset (D : HeckeCoset Δ H₁ H₂) :
    (((mapHom φ D).rep : Δ.map φ) : G') ∈ doubleCoset (φ D.rep) (H₁.map φ) (H₂.map φ) := by
  have hD : mapHom φ D =
      mk (H₁.map φ) (H₂.map φ) ⟨φ D.rep, Submonoid.mem_map_of_mem φ D.rep.property⟩ := by
    conv_lhs => rw [← mk_rep D]
    exact mapHom_mk φ D.rep
  rw [hD]
  exact rep_mk_mem_doubleCoset (H₁ := H₁.map φ) (H₂ := H₂.map φ)
    (⟨φ D.rep, Submonoid.mem_map_of_mem φ D.rep.property⟩ : Δ.map φ)

variable (φ) in
/-- `mapHom φ` is surjective: every element of `φ(Δ)` is `φ` of an element of `Δ`. -/
theorem mapHom_surjective :
    Function.Surjective (mapHom φ : HeckeCoset Δ H₁ H₂ → _) := by
  intro E
  induction E using HeckeCoset.induction with
  | h g =>
    obtain ⟨x, hx, hgx⟩ := Submonoid.mem_map.mp g.property
    exact ⟨mk H₁ H₂ ⟨x, hx⟩, mk_congr_val hgx⟩

end MapHom

variable {H : Subgroup G}

@[simp] lemma toSet_one : toSet (1 : HeckeCoset Δ H H) = (H : Set G) := by
  -- `toSet 1` unfolds to the set product `↑H * {1} * ↑H`; `change` states it so that the
  -- pointwise set lemmas apply (there is no rewriting lemma through the quotient here)
  change (H : Set G) * {(1 : G)} * H = (H : Set G)
  rw [Subgroup.subgroup_mul_singleton H.one_mem, coe_mul_coe]

/-- The double coset of `g` is trivial exactly when `g` lies in the subgroup. -/
@[simp] lemma mk_eq_one_iff {g : Δ} : mk H H g = 1 ↔ (g : G) ∈ H := by
  rw [← mem_toSet_iff, toSet_one, SetLike.mem_coe]

lemma rep_one_mem : (rep (1 : HeckeCoset Δ H H) : G) ∈ H := by
  simpa using rep_mem (1 : HeckeCoset Δ H H)

/-! ### Restriction to a smaller ambient group

`map` above moves a Hecke coset along inclusions *within a fixed* `G`. This moves one **between
ambient groups**: when the whole triple `(Δ, H₁, H₂)` lies inside a subgroup `H`, the double
cosets are the same sets read inside `↥H`, so the quotient is the same quotient.

Why it is wanted: a theorem quantified over the ambient group is applied along a homomorphism out
of that group, and the available homomorphisms are frequently defined only on a subgroup — the
motivating case being `TauCeti.ratPosToPSL2R`, whose source is `GL(2, ℚ)⁺`, while the Hecke cosets
of interest live in `GL (Fin 2) ℚ`. -/

/-- **Re-read a Hecke coset over a subgroup containing its whole triple.** With `Δ ≤ H`,
`H₁ ≤ H` and `H₂ ≤ H`, the double coset `H₁ g H₂` of `g : Δ` is a subset of `H`, and this is
that same double coset read in `↥H`.

Like `map`, this is induced on the quotient rather than defined through a chosen representative,
so `restrict_mk` is its defining equation. -/
noncomputable def restrict (D : HeckeCoset Δ H₁ H₂) (hΔ : Δ ≤ H.toSubmonoid)
    (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    HeckeCoset (Δ.comap H.subtype) (H₁.subgroupOf H) (H₂.subgroupOf H) :=
  Quotient.map (fun g : Δ ↦ (⟨⟨(g : G), hΔ g.property⟩, g.property⟩ : ↥(Δ.comap H.subtype)))
    (fun a b hab ↦ by
      obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hb⟩ := DoubleCoset.rel_iff.mp hab
      exact DoubleCoset.rel_iff.mpr
        ⟨(⟨γ₁, h₁ hγ₁⟩ : ↥H), hγ₁, (⟨γ₂, h₂ hγ₂⟩ : ↥H), hγ₂, Subtype.ext hb⟩) D

-- The two subgroups are written `Hᵢ.subgroupOf H` rather than `Hᵢ.comap H.subtype` because
-- `Subgroup.comap_subtype` is a `simp` lemma rewriting the latter to the former: only the
-- `subgroupOf` spelling is in simp normal form, which is what lets the computation rules below
-- carry `@[simp]`. The two are definitionally equal, so every proof here is still `rfl`; the
-- parentheses in `:= (rfl)` remain load-bearing, since `restrict` itself is not `@[expose]`d.
-- `Δ` keeps `comap`: it is a `Submonoid`, and `Submonoid` has no `subgroupOf`.
/-- Restriction of an explicitly constructed coset. -/
@[simp] theorem restrict_mk (g : Δ) (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    (mk H₁ H₂ g).restrict hΔ h₁ h₂ =
      mk (H₁.subgroupOf H) (H₂.subgroupOf H)
        (⟨⟨(g : G), hΔ g.property⟩, g.property⟩ : ↥(Δ.comap H.subtype)) := (rfl)

/-- **Restriction is an equivalence.** With the whole triple inside `H`, the double cosets of
`Δ` and those of `Δ.comap H.subtype` are the same objects described twice, so the two quotients
are canonically equivalent — `restrict` is the forward direction, and the inverse simply forgets
that a representative lies in `H`. -/
noncomputable def restrictEquiv (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    HeckeCoset Δ H₁ H₂ ≃
      HeckeCoset (Δ.comap H.subtype) (H₁.subgroupOf H) (H₂.subgroupOf H) where
  toFun D := D.restrict hΔ h₁ h₂
  invFun := Quotient.map (fun g : ↥(Δ.comap H.subtype) ↦ (⟨((g : ↥H) : G), g.property⟩ : Δ))
    fun a b hab ↦ by
      obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hb⟩ := DoubleCoset.rel_iff.mp hab
      exact DoubleCoset.rel_iff.mpr
        ⟨(γ₁ : G), hγ₁, (γ₂ : G), hγ₂, by simpa using congrArg Subtype.val hb⟩
  left_inv D := by induction D using HeckeCoset.induction with | h g => rfl
  right_inv D := by induction D using HeckeCoset.induction with | h g => rfl

/-- `restrictEquiv` computes as `restrict` in the forward direction. -/
@[simp] lemma restrictEquiv_apply (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H)
    (D : HeckeCoset Δ H₁ H₂) : restrictEquiv hΔ h₁ h₂ D = D.restrict hΔ h₁ h₂ := (rfl)

/-- The inverse of `restrictEquiv` on an explicitly constructed coset: it simply forgets that the
representative lies in `H`. -/
@[simp] lemma restrictEquiv_symm_mk (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H)
    (g : ↥(Δ.comap H.subtype)) :
    (restrictEquiv hΔ h₁ h₂).symm (mk (H₁.subgroupOf H) (H₂.subgroupOf H) g) =
      mk H₁ H₂ (⟨((g : ↥H) : G), g.property⟩ : Δ) := (rfl)

/-- **The round trip through `restrictEquiv` is the identity**, in the direction that starts in
the ambient group. -/
@[simp] lemma restrictEquiv_symm_apply_restrict (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H)
    (h₂ : H₂ ≤ H) (D : HeckeCoset Δ H₁ H₂) :
    (restrictEquiv hΔ h₁ h₂).symm (D.restrict hΔ h₁ h₂) = D :=
  (restrictEquiv hΔ h₁ h₂).left_inv D

/-- **The round trip through `restrictEquiv` is the identity**, in the direction that starts in
the subgroup. -/
@[simp] lemma restrict_restrictEquiv_symm_apply (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H)
    (h₂ : H₂ ≤ H)
    (D : HeckeCoset (Δ.comap H.subtype) (H₁.subgroupOf H) (H₂.subgroupOf H)) :
    ((restrictEquiv hΔ h₁ h₂).symm D).restrict hΔ h₁ h₂ = D :=
  (restrictEquiv hΔ h₁ h₂).right_inv D

/-- **`restrict` is bijective.** -/
theorem restrict_bijective (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    Function.Bijective (fun D : HeckeCoset Δ H₁ H₂ ↦ D.restrict hΔ h₁ h₂) :=
  (restrictEquiv hΔ h₁ h₂).bijective

/-- **`restrict` is injective.** -/
theorem restrict_injective (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    Function.Injective (fun D : HeckeCoset Δ H₁ H₂ ↦ D.restrict hΔ h₁ h₂) :=
  (restrict_bijective hΔ h₁ h₂).1

/-- **`restrict` is surjective.** -/
theorem restrict_surjective (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    Function.Surjective (fun D : HeckeCoset Δ H₁ H₂ ↦ D.restrict hΔ h₁ h₂) :=
  (restrict_bijective hΔ h₁ h₂).2

end HeckeCoset

namespace DoubleCoset

/-- The decomposition quotient `Γ₁ ⧸ (Γ₁ ∩ gΓ₂g⁻¹)`, indexing the left cosets of `Γ₂` inside
the double coset `Γ₁gΓ₂`; see `DoubleCoset.doubleCoset_eq_iUnion_leftCosets`. -/
abbrev DecompQuotient (Γ₁ Γ₂ : Subgroup G) (g : G) :=
  Γ₁ ⧸ (ConjAct.toConjAct g • Γ₂).subgroupOf Γ₁

instance (Γ₁ Γ₂ : Subgroup G) (g : G) : Nonempty (DecompQuotient Γ₁ Γ₂ g) :=
  ⟨QuotientGroup.mk 1⟩

/-- The left cosets `σᵢ g Γ₂` of the decomposition of `Γ₁gΓ₂` are pairwise distinct: the map
`i ↦ σᵢ g Γ₂` into `G ⧸ Γ₂` is injective. -/
lemma mk_out_mul_injective (Γ₁ Γ₂ : Subgroup G) (g : G) :
    Function.Injective fun i : DecompQuotient Γ₁ Γ₂ g ↦ (((i.out : G) * g : G) : G ⧸ Γ₂) := by
  intro i j hij
  simp only [QuotientGroup.eq] at hij
  rw [← QuotientGroup.out_eq' i, ← QuotientGroup.out_eq' j, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
  simpa [mul_assoc] using hij

open scoped Pointwise in
/-- The conjugation criterion for the stabilizer subgroup indexing `DecompQuotient`: an element
of `(ConjAct.toConjAct g • H₂).subgroupOf H₁` conjugates by `g` into `H₂`. -/
lemma conj_mem_of_stabilizer {H₁ H₂ : Subgroup G} (g : G)
    (n : (ConjAct.toConjAct g • H₂).subgroupOf H₁) : g⁻¹ * (n : G) * g ∈ H₂ := by
  have hn := n.property
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ConjAct.smul_def] at hn
  simpa [ConjAct.ofConjAct_toConjAct] using hn

open scoped Pointwise in
/-- **The stabilizer indexing the decomposition transports along an injective homomorphism**:
the image of `(gΓ₂g⁻¹) ∩ Γ₁` inside `φ(Γ₁)` is `(φ(g) φ(Γ₂) φ(g)⁻¹) ∩ φ(Γ₁)`. Injectivity is what
gives the inclusion that is not formal: an element of `φ(Γ₁)` conjugating into `φ(Γ₂)` must come
from one of `Γ₁` conjugating into `Γ₂`. -/
lemma map_subgroupOf_smul {G' : Type*} [Group G'] (φ : G →* G') (hφ : Function.Injective φ)
    (Γ₁ Γ₂ : Subgroup G) (g : G) :
    ((ConjAct.toConjAct g • Γ₂).subgroupOf Γ₁).map
        (Subgroup.equivMapOfInjective Γ₁ φ hφ : Γ₁ →* (Γ₁.map φ)) =
      (ConjAct.toConjAct (φ g) • (Γ₂.map φ)).subgroupOf (Γ₁.map φ) := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, ConjAct.ofConjAct_inv, inv_inv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g⁻¹ * (y : G) * g, hy, by
      simp [Subgroup.coe_equivMapOfInjective_apply, mul_assoc]⟩
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨y, hy, hyx⟩ := x.property
    have hzy : z = g⁻¹ * y * g := hφ (by rw [hzx, ← hyx]; simp [mul_assoc])
    exact ⟨⟨y, hy⟩, hzy ▸ hz, Subtype.ext (by simpa [Subgroup.coe_equivMapOfInjective_apply])⟩

/-- **The decomposition quotient transports along an injective homomorphism.** For `φ` injective,
`Γ₁ ⧸ (Γ₁ ∩ gΓ₂g⁻¹)` and `φ(Γ₁) ⧸ (φ(Γ₁) ∩ φ(g)φ(Γ₂)φ(g)⁻¹)` are in bijection, by `φ` on
representatives.

This is index transport along an injective map, and nothing more: it identifies the two
decomposition quotients, leaving the acting group unchanged. `G` and `G'` are arbitrary groups
here, with no action in sight.

It does **not** supply a fundamental-domain tiling, and the reason is specific to the modular
setting rather than general: there the target acts on `ℍ` through a matrix group modulo scalars, so
an injective `φ` retains `-I ∈ Γ₂`, whose image is a non-identity element acting trivially — and
`MeasureTheory.IsFundamentalDomain` then holds for no set of positive measure, its disjointness
being `Pairwise` over distinct group elements. `decompQuotientEquivMapOfKerInfLe` is the version for
that application: it drops injectivity for a kernel condition, which is what leaves room for a
faithful action downstream. -/
noncomputable def decompQuotientEquivMapOfInjective {G' : Type*} [Group G'] (φ : G →* G')
    (hφ : Function.Injective φ) (Γ₁ Γ₂ : Subgroup G) (g : G) :
    DecompQuotient Γ₁ Γ₂ g ≃ DecompQuotient (Γ₁.map φ) (Γ₂.map φ) (φ g) :=
  TauCeti.QuotientGroup.congrOfMapEq (Subgroup.equivMapOfInjective Γ₁ φ hφ)
    (map_subgroupOf_smul φ hφ Γ₁ Γ₂ g)

@[simp]
theorem decompQuotientEquivMapOfInjective_mk {G' : Type*} [Group G'] (φ : G →* G')
    (hφ : Function.Injective φ) (Γ₁ Γ₂ : Subgroup G) (g : G) (y : Γ₁) :
    decompQuotientEquivMapOfInjective φ hφ Γ₁ Γ₂ g (QuotientGroup.mk y) =
      QuotientGroup.mk (Subgroup.equivMapOfInjective Γ₁ φ hφ y) := by
  unfold decompQuotientEquivMapOfInjective
  exact TauCeti.QuotientGroup.congrOfMapEq_mk _ _ _

open scoped Pointwise in
/-- **The stabilizer of the decomposition transports along `φ`.** The image under `φ` of
`(gΓ₂g⁻¹ ∩ Γ₁)`, viewed inside `Γ₁`, is `(φ(g)φ(Γ₂)φ(g)⁻¹ ∩ φ(Γ₁))` viewed inside `φ(Γ₁)`.

Injectivity of `φ` is not required. In its place: an ambient subgroup `H` containing `Γ₂` and
receiving `g⁻¹ Γ₁ g`, together with `φ.ker ⊓ H ≤ Γ₂`. The kernel may therefore be
nontrivial, which is what lets the decomposition reach a group acting faithfully on `ℍ`; the
injective version is `map_subgroupOf_smul`. -/
lemma map_subgroupOf_smul_of_ker_inf_le {G' : Type*} [Group G'] (φ : G →* G')
    (Γ₁ Γ₂ H : Subgroup G) (g : G) (h₂ : Γ₂ ≤ H)
    (hconj : ∀ y ∈ Γ₁, g⁻¹ * y * g ∈ H) (hker : φ.ker ⊓ H ≤ Γ₂) :
    ((ConjAct.toConjAct g • Γ₂).subgroupOf Γ₁).map (φ.subgroupMap Γ₁) =
      (ConjAct.toConjAct (φ g) • (Γ₂.map φ)).subgroupOf (Γ₁.map φ) := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, ConjAct.ofConjAct_inv, inv_inv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨g⁻¹ * (y : G) * g, hy, ?_⟩
    simp [map_mul, map_inv, mul_assoc]
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨y, hy, hyx⟩ := x.property
    refine ⟨⟨y, hy⟩, ?_, Subtype.ext hyx⟩
    have hφ : φ (g⁻¹ * y * g) = φ z := by rw [hzx, ← hyx]; simp [mul_assoc]
    have hmemker : z⁻¹ * (g⁻¹ * y * g) ∈ φ.ker := by simp [MonoidHom.mem_ker, hφ]
    have hmemH : z⁻¹ * (g⁻¹ * y * g) ∈ H :=
      H.mul_mem (H.inv_mem (h₂ hz)) (hconj y hy)
    rw [← mul_inv_cancel_left z (g⁻¹ * y * g)]
    exact Γ₂.mul_mem hz (hker ⟨hmemker, hmemH⟩)

open scoped Pointwise in
/-- **The decomposition quotient transports without injectivity**, under an ambient subgroup.
The kernel is absorbed by the denominator, so the index is unchanged. -/
noncomputable def decompQuotientEquivMapOfKerInfLe {G' : Type*} [Group G'] (φ : G →* G')
    (Γ₁ Γ₂ H : Subgroup G) (g : G) {d : G'} (hd : φ g = d) (h₂ : Γ₂ ≤ H)
    (hconj : ∀ y ∈ Γ₁, g⁻¹ * y * g ∈ H) (hker : φ.ker ⊓ H ≤ Γ₂) :
    DecompQuotient Γ₁ Γ₂ g ≃ DecompQuotient (Γ₁.map φ) (Γ₂.map φ) d :=
  hd ▸ TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe (φ.subgroupMap Γ₁)
    (MonoidHom.subgroupMap_surjective φ Γ₁)
    (by
      rw [Subgroup.ker_subgroupMap]
      intro y hy
      have hyker : (y : G) ∈ φ.ker := (Subgroup.mem_subgroupOf).mp hy
      refine (Subgroup.mem_subgroupOf).mpr ?_
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
        ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
      refine hker ⟨?_, hconj (y : G) y.property⟩
      simpa [mul_assoc] using (MonoidHom.normal_ker φ).conj_mem (y : G) hyker g⁻¹)
    (map_subgroupOf_smul_of_ker_inf_le φ Γ₁ Γ₂ H g h₂ hconj hker)

open scoped Pointwise in
@[simp]
theorem decompQuotientEquivMapOfKerInfLe_mk {G' : Type*} [Group G'] (φ : G →* G')
    (Γ₁ Γ₂ H : Subgroup G) (g : G) {d : G'} (hd : φ g = d) (h₂ : Γ₂ ≤ H)
    (hconj : ∀ y ∈ Γ₁, g⁻¹ * y * g ∈ H) (hker : φ.ker ⊓ H ≤ Γ₂) (y : Γ₁) :
    decompQuotientEquivMapOfKerInfLe φ Γ₁ Γ₂ H g hd h₂ hconj hker (QuotientGroup.mk y) =
      QuotientGroup.mk (φ.subgroupMap Γ₁ y) := by
  subst hd
  unfold decompQuotientEquivMapOfKerInfLe
  exact TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe_mk _ _ _ _ _

open scoped Pointwise in
/-- When `H = H' ⊓ P`, `g ∈ P`, and `H` meets every left coset of `H' ∩ g H' g⁻¹` in `H'`,
inclusion `H ≤ H'` induces a bijection `DecompQuotient H H g ≃ DecompQuotient H' H' g`. -/
noncomputable def decompQuotientEquivOfInf {H H' P : Subgroup G} (hHP : H = H' ⊓ P) {g : G}
    (hgP : g ∈ P) (hstab : ∀ u ∈ H', ∃ x ∈ H, x⁻¹ * u ∈ ConjAct.toConjAct g • H') :
    DecompQuotient H H g ≃ DecompQuotient H' H' g :=
  have hsub : (ConjAct.toConjAct g • H).subgroupOf H =
      ((ConjAct.toConjAct g • H').subgroupOf H').comap
        (Subgroup.inclusion (hHP ▸ inf_le_left)) := by
    have hmem_iff (w : G) : w ∈ H ↔ w ∈ H' ∧ w ∈ P := by rw [hHP, Subgroup.mem_inf]
    ext x; have hxP : (x : G) ∈ P := ((hmem_iff (x : G)).mp x.property).2
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.coe_inclusion,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv,
      ConjAct.ofConjAct_toConjAct, inv_inv, hmem_iff]
    exact and_iff_left (P.mul_mem (P.mul_mem (P.inv_mem hgP) hxP) hgP)
  (Subgroup.quotientEquivOfEq hsub).trans
    (TauCeti.QuotientGroup.congrComapOfSurjectiveMk (Subgroup.inclusion (hHP ▸ inf_le_left))
      ((ConjAct.toConjAct g • H').subgroupOf H') fun q ↦
        QuotientGroup.induction_on q fun u ↦
          let ⟨x, hxH, hxu⟩ := hstab (u : G) u.property
          ⟨⟨x, hxH⟩, QuotientGroup.eq.mpr (by simpa [Subgroup.mem_subgroupOf] using hxu)⟩)

open scoped Pointwise in
/-- `decompQuotientEquivOfInf` sends the coset of `x : H` to the coset of `x` in `H'`. -/
@[simp] theorem decompQuotientEquivOfInf_mk {H H' P : Subgroup G} (hHP : H = H' ⊓ P) {g : G}
    (hgP : g ∈ P) (hstab : ∀ u ∈ H', ∃ x ∈ H, x⁻¹ * u ∈ ConjAct.toConjAct g • H') (x : H) :
    decompQuotientEquivOfInf hHP hgP hstab (QuotientGroup.mk x) =
      QuotientGroup.mk (Subgroup.inclusion (hHP ▸ inf_le_left) x) := by
  rw [decompQuotientEquivOfInf, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk]
  exact TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk _ _ _ x

/-- Equality of classes in `DecompQuotient H₁ H₂ g` gives the conjugation relation between their
representatives: `u₁⁻¹ u₂` lies in the stabilizer indexing the decomposition, so conjugating it
by `g` lands in `H₂`.

Note the two subgroups play different roles: the representatives live in `H₁`, which indexes the
quotient, while the conclusion lands in `H₂`, which is the one being conjugated. They coincide in
the common case `DecompQuotient H H g`. -/
-- Reach for this whenever a class equality `⟦u₁⟧ = ⟦u₂⟧` has to become a membership:
-- `QuotientGroup.eq` supplies the stabilizer membership and `conj_mem_of_stabilizer` does the
-- conjugation, so unfolding `QuotientGroup.leftRel` by hand duplicates both.
lemma conj_mem_of_mk_eq {H₁ H₂ : Subgroup G} (g : G) {u₁ u₂ : H₁}
    (h : (QuotientGroup.mk u₁ : DecompQuotient H₁ H₂ g) = QuotientGroup.mk u₂) :
    g⁻¹ * ((u₁ : G)⁻¹ * u₂) * g ∈ H₂ :=
  conj_mem_of_stabilizer g ⟨_, QuotientGroup.eq.mp h⟩

/-- **Shimura's decomposition of a double coset into right cosets.** `Γ₁gΓ₂` is the union of the
right cosets `Γ₁ · (g τᵥ⁻¹)`, where `τᵥ` runs over representatives of `Γ₂ ⧸ (Γ₂ ∩ g⁻¹Γ₁g)` — the
mirror of `DoubleCoset.doubleCoset_eq_iUnion_leftCosets`, and of Mathlib's
`doubleCoset_union_rightCoset`, which is indexed by all of `Γ₂` and so repeats each coset.

The inverse on `τᵥ` is what converts the *left*-coset quotient `Γ₂ ⧸ (Γ₂ ∩ g⁻¹Γ₁g)` into an index
for the right cosets: `Γ₁ g τ = Γ₁ g τ'` exactly when `τ'τ⁻¹ ∈ Γ₂ ∩ g⁻¹Γ₁g`.

It lives here rather than beside `doubleCoset_eq_iUnion_leftCosets` because it is phrased with
`DecompQuotient`, which this file defines. -/
lemma doubleCoset_eq_iUnion_rightCosets (Γ₁ Γ₂ : Subgroup G) (g : G) :
    doubleCoset g Γ₁ Γ₂ =
      ⋃ v : DecompQuotient Γ₂ Γ₁ g⁻¹,
        MulOpposite.op (g * ((v.out : G))⁻¹) • (Γ₁ : Set G) := by
  rw [← doubleCoset_union_rightCoset]
  refine le_antisymm (Set.iUnion_subset fun t ↦ ?_) (Set.iUnion_subset fun v ↦ ?_)
  · -- `t : Γ₂` lands in the coset of the class of `t⁻¹`
    refine Set.subset_iUnion_of_subset (QuotientGroup.mk t⁻¹) (le_of_eq ?_)
    refine (rightCoset_eq_iff Γ₁).mpr ?_
    have h := conj_mem_of_mk_eq (H₁ := Γ₂) (H₂ := Γ₁) g⁻¹ (Quotient.out_eq (QuotientGroup.mk t⁻¹))
    simpa [mul_assoc] using h
  · exact Set.subset_iUnion_of_subset ((v.out)⁻¹) (le_of_eq (by simp))

/-- The right cosets of `doubleCoset_eq_iUnion_rightCosets` are pairwise distinct, so that union
is a partition and the sum of a `Γ₁`-invariant function over it counts each coset once. -/
lemma op_mul_out_inv_smul_injective (Γ₁ Γ₂ : Subgroup G) (g : G) :
    Function.Injective fun v : DecompQuotient Γ₂ Γ₁ g⁻¹ ↦
      MulOpposite.op (g * ((v.out : G))⁻¹) • (Γ₁ : Set G) := by
  intro v w hvw
  have h := (rightCoset_eq_iff Γ₁).mp hvw.symm
  rw [← QuotientGroup.out_eq' v, ← QuotientGroup.out_eq' w, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
  simpa [mul_assoc] using h

/-- **Shimura's covering identity for a product of double cosets** (§3.4). If `Γ₁ δ₁ Γ₂` is the
union of the right cosets `Γ₁ aᵢ` and `Γ₂ δ₂ Γ₃` is the union of the right cosets `Γ₂ bⱼ`, then
the pointwise product `Γ₁ δ₁ Γ₂ · Γ₂ δ₂ Γ₃` is the union of the right cosets `Γ₁ aᵢ bⱼ`.

The two double cosets splice because `Γ₂ Γ₂ = Γ₂`: an element of the product is `u v` with
`u ∈ Γ₁ δ₁ Γ₂` and `v ∈ Γ₂ δ₂ Γ₃`; writing `v = g bⱼ` with `g ∈ Γ₂` moves `g` into `u`, and `u g`
is again in `Γ₁ δ₁ Γ₂`, hence in some `Γ₁ aᵢ`.

⚠ The union is **not** disjoint, and the family `(i, j) ↦ Γ₁ aᵢ bⱼ` is in general far from
injective. Any repetitions here are right-coset collisions; this theorem neither counts them nor
identifies them with `DoubleCoset.multiplicity`, which uses left-coset representatives. The
identity supplies coverage only, exactly as
`doubleCoset_eq_iUnion_rightCosets_of_forall_exists` does for a single double coset. -/
lemma doubleCoset_mul_doubleCoset_eq_iUnion_rightCosets {Γ₁ Γ₂ Γ₃ : Subgroup G} {δ₁ δ₂ : G}
    {ι κ : Type*} (a : ι → G) (b : κ → G)
    (hcover₁ : doubleCoset δ₁ (Γ₁ : Set G) Γ₂ = ⋃ i, MulOpposite.op (a i) • (Γ₁ : Set G))
    (hcover₂ : doubleCoset δ₂ (Γ₂ : Set G) Γ₃ = ⋃ j, MulOpposite.op (b j) • (Γ₂ : Set G)) :
    doubleCoset δ₁ (Γ₁ : Set G) Γ₂ * doubleCoset δ₂ (Γ₂ : Set G) Γ₃ =
      ⋃ p : ι × κ, MulOpposite.op (a p.1 * b p.2) • (Γ₁ : Set G) := by
  ext x
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    -- name the coset of `v`, and push its `Γ₂`-part across into `u`
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover₂ ▸ hv)
    have hg : v * (b j)⁻¹ ∈ Γ₂ := (mem_rightCoset_iff _).mp hj
    obtain ⟨h₁, hh₁, h₂, hh₂, hu'⟩ := mem_doubleCoset.mp hu
    have hug : u * (v * (b j)⁻¹) ∈ doubleCoset δ₁ (Γ₁ : Set G) Γ₂ :=
      mem_doubleCoset.mpr ⟨h₁, hh₁, h₂ * (v * (b j)⁻¹), Γ₂.mul_mem hh₂ hg, by rw [hu', mul_assoc]⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover₁ ▸ hug)
    exact Set.mem_iUnion.mpr ⟨(i, j), (mem_rightCoset_iff _).mpr
      (by simpa [mul_assoc] using (mem_rightCoset_iff _).mp hi)⟩
  · intro hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    have hxa : x * (b p.2)⁻¹ * (a p.1)⁻¹ ∈ Γ₁ := by
      simpa [mul_assoc] using (mem_rightCoset_iff _).mp hp
    have ha : a p.1 ∈ doubleCoset δ₁ (Γ₁ : Set G) Γ₂ :=
      hcover₁ ▸ Set.mem_iUnion.mpr ⟨p.1, (mem_rightCoset_iff _).mpr (by simp)⟩
    have hb : b p.2 ∈ doubleCoset δ₂ (Γ₂ : Set G) Γ₃ :=
      hcover₂ ▸ Set.mem_iUnion.mpr ⟨p.2, (mem_rightCoset_iff _).mpr (by simp)⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, ha'⟩ := mem_doubleCoset.mp ha
    refine ⟨x * (b p.2)⁻¹, mem_doubleCoset.mpr
      ⟨x * (b p.2)⁻¹ * (a p.1)⁻¹ * h₁, Γ₁.mul_mem hxa hh₁, h₂, hh₂, ?_⟩, b p.2, hb, by simp⟩
    rw [mul_assoc _ h₁ δ₁, mul_assoc _ (h₁ * δ₁) h₂, ← ha', inv_mul_cancel_right]

/-! ### Representatives of the right cosets in a double-coset decomposition -/

variable {Δ : Submonoid G}

/-- The representative `δ τᵥ⁻¹` of the `v`-th right coset `Γ₁ aᵥ` in the decomposition
`Γ₁ δ Γ₂ = ⊔ᵥ Γ₁ aᵥ`, where `δ` is the chosen representative of the double coset `D` and `τᵥ`
runs over the chosen representatives of `Γ₂ ⧸ (Γ₂ ∩ δ⁻¹Γ₁δ)`.

This is the named form of the union in `doubleCoset_eq_iUnion_rightCosets` above, at `g := D.out`.
It is pure group theory — `δ τᵥ⁻¹` in any group — which is why it sits here rather than with the
modular-forms slash action that consumes it.

The inverse is what converts the *left*-coset quotient Mathlib supplies into the right-coset
index the decomposition needs. -/
noncomputable def rightCosetRep {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) : G :=
  (D.out : G) * (v.out : G)⁻¹

/-- Defining equation for `rightCosetRep`. Since `rightCosetRep` is not `@[expose]`, a
downstream module rewrites with this instead of unfolding the body. -/
lemma rightCosetRep_def {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) :
    rightCosetRep D v = (D.out : G) * (v.out : G)⁻¹ := (rfl)

/-- **Shimura's decomposition of the double coset**, in the `rightCosetRep` spelling:
`Γ₁ δ Γ₂ = ⋃ᵥ Γ₁ (δ τᵥ⁻¹)`. Since `rightCosetRep` is not `@[expose]`, this is how a downstream
module reads `DoubleCoset.doubleCoset_eq_iUnion_rightCosets` at the representatives the slash sum
is defined with. -/
lemma doubleCoset_eq_iUnion_rightCosetRep {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂) :
    doubleCoset (D.out : G) Γ₁ Γ₂ =
      ⋃ v, MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) := by
  simpa only [rightCosetRep_def] using
    doubleCoset_eq_iUnion_rightCosets Γ₁ Γ₂ (D.out : G)

/-- **The pieces of that decomposition are pairwise distinct**, in the same spelling:
`DoubleCoset.op_mul_out_inv_smul_injective` read at `rightCosetRep`. -/
lemma op_rightCosetRep_smul_injective {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂) :
    Function.Injective fun v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹ ↦
      MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) := by
  simpa only [rightCosetRep_def] using op_mul_out_inv_smul_injective Γ₁ Γ₂ (D.out : G)

/-- Each representative lies in the double coset, being a member of its own piece. -/
lemma rightCosetRep_mem_doubleCoset {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) :
    rightCosetRep D v ∈ doubleCoset (D.out : G) Γ₁ Γ₂ := by
  rw [doubleCoset_eq_iUnion_rightCosetRep D]
  exact Set.mem_iUnion_of_mem v (mem_own_rightCoset Γ₁.toSubmonoid _)

/-- Every member of the double coset shares its right coset with a chosen representative: it
lies in one of the pieces, and two right cosets of `Γ₁` that meet are equal. -/
lemma exists_rightCosetRep_smul_eq {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂) {x : G}
    (hx : x ∈ doubleCoset (D.out : G) Γ₁ Γ₂) :
    ∃ v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹,
      MulOpposite.op x • (Γ₁ : Set G) =
        MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) := by
  rw [doubleCoset_eq_iUnion_rightCosetRep D] at hx
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
  exact ⟨v, (rightCoset_eq_iff Γ₁).mpr (by simpa using inv_mem ((mem_rightCoset_iff _).mp hv))⟩

/-- Each representative `δ τᵥ⁻¹` lies in any submonoid `Δ'` containing the chosen `δ` and the
group `Γ₂`. Only `Γ₂` and `δ` are constrained: nothing is asked of `Γ₁`, nor of `Δ` beyond
supplying `δ`. The hypothesis on `Γ₂` is used at `τᵥ⁻¹`, which lies in `Γ₂` because `Γ₂` is a
group. -/
lemma rightCosetRep_mem {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂) {Δ' : Submonoid G}
    (hD : (D.out : G) ∈ Δ') (hΓ₂ : Γ₂.toSubmonoid ≤ Δ')
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) : rightCosetRep D v ∈ Δ' := by
  have hv : ((v.out : Γ₂) : G)⁻¹ ∈ Γ₂ := inv_mem v.out.property
  rw [rightCosetRep_def]
  exact mul_mem hD (hΓ₂ hv)

/-- **An element `δ h₂⁻¹` of the double coset is a `Γ₁`-multiple of the representative attached
to `h₂`'s class.** For `h₂ ∈ Γ₂`, `δ h₂⁻¹ = γ₁ · rightCosetRep D ⟦h₂⟧` for some `γ₁ ∈ Γ₁`, where
`δ = D.out`: if `u` is the chosen representative of `⟦h₂⟧` then `δ (u⁻¹ h₂) δ⁻¹ ∈ Γ₁`
(`conj_mem_of_mk_eq`), and `γ₁` is its inverse.

`hh₂` is part of the statement rather than a side condition: the right-hand side names the class
`⟦⟨h₂, hh₂⟩⟧`. Membership is a `Prop`, so any proof of `h₂ ∈ Γ₂` names the same class. This is
the per-summand step behind Shimura's Proposition 3.37: right multiplication by an element of
`Γ₂` permutes the right cosets `Γ₁ aᵥ`, and a `Γ₁`-invariant summand does not see `γ₁`. -/
lemma exists_mem_out_mul_inv_eq_mul_rightCosetRep {Γ₁ Γ₂ : Subgroup G}
    (D : HeckeCoset Δ Γ₁ Γ₂) {h₂ : G} (hh₂ : h₂ ∈ Γ₂) :
    ∃ γ₁ ∈ Γ₁, (D.out : G) * h₂⁻¹ =
      γ₁ * rightCosetRep D (QuotientGroup.mk ⟨h₂, hh₂⟩) := by
  set u : G := (((QuotientGroup.mk ⟨h₂, hh₂⟩ : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹).out : Γ₂) : G)
    with hu
  -- `u` and `h₂` have the same class, so `δ (u⁻¹ h₂) δ⁻¹` lies in `Γ₁`.
  have hconj : (D.out : G) * (u⁻¹ * h₂) * (D.out : G)⁻¹ ∈ Γ₁ := by
    rw [hu]
    simpa using conj_mem_of_mk_eq ((D.out : G)⁻¹) (Quotient.out_eq _)
  refine ⟨_, inv_mem hconj, ?_⟩
  rw [rightCosetRep_def, ← hu]
  group

/-- **Two families of representatives of the same right cosets are matched by a bijection.**
If the cosets `Γ₁ aᵢ` are pairwise distinct and cover `Γ₁ D.out Γ₂`, then the index type `ι` is
matched with `DecompQuotient Γ₂ Γ₁ (D.out)⁻¹` — the index Shimura's decomposition sums over — by a
bijection `φ` carrying each `Γ₁ aᵢ` to `Γ₁ (rightCosetRep D (φ i))`.

This is pure coset bookkeeping. It identifies the two index sets compatibly with the cosets they
name, and only that: the matched representatives `aᵢ` and `rightCosetRep D (φ i)` differ by a
factor of `Γ₁`, so a summand that can see the representative still distinguishes them. Equating
two sums over the families needs, in addition, a summand depending only on the coset — for a
slash term, `SlashAction.slash_eq_of_rightCoset_eq` on a `Γ₁`-invariant function; for a
representation, `Representation.comp_eq_of_rightCoset_eq`. -/
theorem exists_bijective_rightCosetRep_smul_eq {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    {ι : Type*} (a : ι → G)
    (hcover : doubleCoset (D.out : G) Γ₁ Γ₂ = ⋃ i, MulOpposite.op (a i) • (Γ₁ : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (Γ₁ : Set G)) :
    ∃ φ : ι → DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹, Function.Bijective φ ∧
      ∀ i, MulOpposite.op (a i) • (Γ₁ : Set G) =
        MulOpposite.op (rightCosetRep D (φ i)) • (Γ₁ : Set G) := by
  obtain ⟨e, he⟩ := Subgroup.exists_equiv_rightCoset_eq_of_iUnion_eq
    (hcover.symm.trans (doubleCoset_eq_iUnion_rightCosetRep D)) hinj
    (op_rightCosetRep_smul_injective D)
  exact ⟨e, e.bijective, fun i ↦ (he i).symm⟩

/-- **Each fibre of the naming map has `m` elements.** Let `g` name, for each index `i`, the
right coset that `aᵢ` lies in — `Γ₁ aᵢ = Γ₁ (rightCosetRep D (g i))` — and let every right coset
of the double coset be named by exactly `m` members of the family. Then `g i = v` for exactly
`m` indices `i`, whatever `v`.

The hypothesis counts indices by the coset they name and the conclusion counts them by their
image under `g`; the two agree because `rightCosetRep` names distinct cosets by distinct
elements (`op_rightCosetRep_smul_injective`).

Like `exists_bijective_rightCosetRep_smul_eq` this is pure coset bookkeeping. It is the counting
half of the multiplicity-weighted collapse of a sum over a family that names each right coset `m`
times: each fibre has `m` elements. Reaching `m •` a single operator needs the other half too —
that the terms on a fibre agree, which is what a summand depending only on the right coset
supplies. -/
theorem card_filter_eq_of_rightCosetRep_smul_eq {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    {ι : Type*} [Fintype ι] {a : ι → G} {m : ℕ}
    (hcard : ∀ x ∈ doubleCoset (D.out : G) Γ₁ Γ₂,
      Nat.card {i // MulOpposite.op (a i) • (Γ₁ : Set G) = MulOpposite.op x • (Γ₁ : Set G)} = m)
    {g : ι → DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹}
    (hg : ∀ i, MulOpposite.op (a i) • (Γ₁ : Set G) =
      MulOpposite.op (rightCosetRep D (g i)) • (Γ₁ : Set G))
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) [DecidablePred fun i ↦ g i = v] :
    (Finset.univ.filter fun i ↦ g i = v).card = m := by
  classical
  have hfib : (Finset.univ.filter fun i ↦ g i = v) =
      Finset.univ.filter fun i ↦ MulOpposite.op (a i) • (Γ₁ : Set G) =
        MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) :=
    Finset.filter_congr fun i _ ↦
      ⟨fun h ↦ h ▸ hg i, fun h ↦ op_rightCosetRep_smul_injective D ((hg i).symm.trans h)⟩
  have hm := hcard _ (rightCosetRep_mem_doubleCoset D v)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hm
  rw [hfib, hm]

end DoubleCoset

namespace IsHeckeTriple

/-- Every member of the double coset `H₁gH₂` of an element of `Δ` lies in `Δ`. -/
theorem mem_of_mem_doubleCoset {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂]
    {g x : G} (hg : g ∈ Δ) (hx : x ∈ doubleCoset g (H₁ : Set G) H₂) : x ∈ Δ :=
  Submonoid.mem_of_mem_doubleCoset (fun _ hk ↦ mem_of_mem_left H₂ hk)
    (fun _ hk ↦ mem_of_mem_right H₁ hk) hg hx

/-- For a Hecke triple, the decomposition quotient of any `g : Δ` is finite: `Δ`
commensurates `H₂`, which is commensurable with `H₁`. -/
noncomputable instance {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂]
    (g : Δ) : Fintype (DecompQuotient H₁ H₂ (g : G)) :=
  Subgroup.fintypeOfIndexNeZero
    (IsHeckeTriple.commensurable_conjAct_right g).1.relIndex_ne_zero

/-- Conjugating the *left* subgroup by the inverse of an element of `Δ` gives a subgroup
commensurable with the right one. This is `commensurable_conjAct_right` on the other flank:
the commensurator is a subgroup, so it contains `g⁻¹` along with `g`.

It is what makes `DecompQuotient H₂ H₁ g⁻¹` — the index of Shimura's decomposition of `H₁gH₂`
into *right* cosets `H₁a` — finite. -/
theorem commensurable_conjAct_inv_left {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    [IsHeckeTriple Δ H₁ H₂] (g : Δ) :
    Commensurable (ConjAct.toConjAct (g : G)⁻¹ • H₁) H₂ := by
  have hg : Commensurable (ConjAct.toConjAct ((g : G)⁻¹) • H₁) H₁ :=
    inv_mem (mem_commensurator_left H₂ g)
  exact hg.trans (commensurable (Δ := Δ))

/-- For a Hecke triple, the *right*-coset decomposition quotient of any `g : Δ` is finite.

This is the companion of the instance above on the other flank, and it is the finiteness the
slash sum over Shimura's decomposition `H₁gH₂ = ⊔ᵥ H₁aᵥ` needs. `Finite` rather than `Fintype`:
no enumeration is chosen here, and a second `Fintype` on a quotient of the same shape would
compete with the one above. -/
instance {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂] (g : Δ) :
    Finite (DecompQuotient H₂ H₁ (g : G)⁻¹) :=
  @Finite.of_fintype _
    (Subgroup.fintypeOfIndexNeZero
      (IsHeckeTriple.commensurable_conjAct_inv_left g).1.relIndex_ne_zero)

open Commensurable in
/-- **The image of a Hecke triple under a group homomorphism is a Hecke triple**: images of
commensurable subgroups are commensurable (`Subgroup.Commensurable.map`), so `φ` carries the
commensurator of `H₂` into that of `φ(H₂)`. -/
instance map {G' : Type*} [Group G'] {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    [IsHeckeTriple Δ H₁ H₂] (φ : G →* G') : IsHeckeTriple (Δ.map φ) (H₁.map φ) (H₂.map φ) where
  left_le := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submonoid.mem_map_of_mem φ (mem_of_mem_left H₂ hx)
  right_le := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submonoid.mem_map_of_mem φ (mem_of_mem_right H₁ hx)
  commensurable := (IsHeckeTriple.commensurable Δ).map φ
  le_commensurator_right := by
    rintro _ ⟨g, hg, rfl⟩
    rw [Subgroup.mem_toSubmonoid, commensurator_mem_iff]
    -- `MulAut.conj g • H₂` is `H₂.map (MulAut.conj g).toMonoidHom` by definition, the form of
    -- `Subgroup.map_map_conj`
    convert ((commensurator_mem_iff H₂ g).mp (mem_commensurator_right H₁ ⟨g, hg⟩)).map φ using 1
    exact (Subgroup.map_map_conj H₂ φ g).symm

/-- **Inversion of a Hecke triple.** If `(H₁, Δ, H₂)` is a Hecke triple, so is
`(H₂, Δ⁻¹, H₁)`. -/
instance inv {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂] :
    IsHeckeTriple Δ⁻¹ H₂ H₁ where
  left_le _ hx := Submonoid.mem_inv.mpr (mem_of_mem_right H₁ (H₂.inv_mem hx))
  right_le _ hx := Submonoid.mem_inv.mpr (mem_of_mem_left H₂ (H₁.inv_mem hx))
  commensurable := (commensurable (Δ := Δ) (H₁ := H₁) (H₂ := H₂)).symm
  le_commensurator_right _ hx := by
    simpa using (Commensurable.commensurator H₁).inv_mem
      (le_commensurator_left (Δ := Δ) (H₁ := H₁) H₂ (Submonoid.mem_inv.mp hx))

end IsHeckeTriple

namespace HeckeCoset

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

section Inversion

/-- **Inversion of double cosets**: `H₁ g H₂ ↦ H₂ g⁻¹ H₁`, a bijection from the double cosets
`H₁\Δ/H₂` to the double cosets `H₂\Δ⁻¹/H₁`. -/
def invEquiv : HeckeCoset Δ H₁ H₂ ≃ HeckeCoset Δ⁻¹ H₂ H₁ :=
  Quotient.congr ((Equiv.inv G).subtypeEquiv fun _ ↦ by simp [Submonoid.mem_inv])
    fun a b ↦ by
      -- both relations are equalities of double cosets, which inversion exchanges
      simp only [Setoid.comap_rel, Setoid.ker_def, Equiv.subtypeEquiv_apply,
        Equiv.inv_apply, ← doubleCoset_inv, inv_inj]

/-- `invEquiv` sends the double coset of `g` to the double coset of `g⁻¹`. -/
@[simp]
theorem invEquiv_mk (g : Δ) :
    invEquiv (mk H₁ H₂ g) = mk H₂ H₁ ⟨(g : G)⁻¹, by simp [Submonoid.mem_inv]⟩ :=
  (rfl)

/-- The inverse of `invEquiv` sends the double coset of `g ∈ Δ⁻¹` to the double coset of `g⁻¹`. -/
@[simp]
theorem invEquiv_symm_mk (g : ↥(Δ⁻¹)) :
    invEquiv.symm (mk H₂ H₁ g) = mk H₁ H₂ ⟨(g : G)⁻¹, Submonoid.mem_inv.mp g.property⟩ :=
  (rfl)

/-- The underlying set of the inverted double coset is the pointwise inverse. -/
@[simp]
theorem toSet_invEquiv (D : HeckeCoset Δ H₁ H₂) : (invEquiv D).toSet = D.toSet⁻¹ := by
  induction D using HeckeCoset.induction with
  | h g => rw [invEquiv_mk, toSet_mk, toSet_mk, doubleCoset_inv]

/-- The chosen representative of the inverted double coset lies in the double coset of the inverse
of the chosen representative. -/
theorem rep_invEquiv_mem_doubleCoset (D : HeckeCoset Δ H₁ H₂) :
    ((invEquiv D).rep : G) ∈ doubleCoset (D.rep : G)⁻¹ (H₂ : Set G) H₁ := by
  rw [← doubleCoset_inv, ← toSet_eq_doubleCoset_rep, ← toSet_invEquiv]
  exact rep_mem _

/-- Inversion fixes the identity double coset. -/
@[simp]
theorem invEquiv_one {H : Subgroup G} : invEquiv (1 : HeckeCoset Δ H H) = 1 := by
  rw [one_def, one_def, invEquiv_mk]
  exact mk_congr_val inv_one

end Inversion

open scoped Pointwise in
/-- The degree of a double coset: the number of left cosets `σᵢgH₂` in the decomposition
`H₁gH₂ = ⊔ᵢ σᵢgH₂`, i.e. the relative index `[H₁ : H₁ ∩ gH₂g⁻¹]`. Stating it needs no
finiteness — `Subgroup.relIndex` is a `Nat.card`, which is `0` when the index is infinite;
the Hecke-triple hypothesis enters only where the count is genuinely finite. -/
noncomputable def degree (D : HeckeCoset Δ H₁ H₂) : ℕ :=
  (ConjAct.toConjAct (D.rep : G) • H₂).relIndex H₁

open scoped Pointwise in
/-- The degree as a relative index: `deg(H₁gH₂) = [H₁ : H₁ ∩ gH₂g⁻¹]`. This is the form in
which concrete degree computations identify the count with a congruence-subgroup index. -/
lemma degree_eq_relIndex (D : HeckeCoset Δ H₁ H₂) :
    D.degree = (ConjAct.toConjAct (D.rep : G) • H₂).relIndex H₁ :=
  (rfl)

open scoped Pointwise in
/-- The degree at an explicit representative: the count computed from any `g`, not only
from the chosen `rep`. This is the form concrete coset calculations use, since they present
a double coset as `mk H H g`. -/
@[simp] lemma degree_mk (g : Δ) :
    (HeckeCoset.mk H₁ H₂ g).degree = (ConjAct.toConjAct (g : G) • H₂).relIndex H₁ := by
  obtain ⟨h₁, hh₁, h₂, hh₂, heq⟩ :=
    DoubleCoset.mem_doubleCoset.mp (toSet_mk g ▸ rep_mem (HeckeCoset.mk H₁ H₂ g))
  have hfix₂ : ConjAct.toConjAct h₂ • H₂ = H₂ :=
    Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hh₂)
  have hfix₁ : ConjAct.toConjAct h₁ • H₁ = H₁ :=
    Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hh₁)
  have htransport := Subgroup.relIndex_pointwise_smul
    (ConjAct.toConjAct h₁) (ConjAct.toConjAct (g : G) • H₂) H₁
  rw [hfix₁] at htransport
  rw [degree_eq_relIndex, heq, map_mul, map_mul, ← smul_smul, ← smul_smul, hfix₂,
    htransport]

/-- The identity double coset has degree one: `H·1·H = H` is a single left coset. -/
@[simp] lemma degree_one {H : Subgroup G} : (1 : HeckeCoset Δ H H).degree = 1 := by
  rw [one_def H, degree_mk]
  simp

/-- The degree counts the decomposition quotient. No finiteness is involved: a relative
index is by definition the `Nat.card` of exactly this quotient, so the two sides are the
same term. -/
lemma degree_eq_natCard_decompQuotient (D : HeckeCoset Δ H₁ H₂) :
    D.degree = Nat.card (DecompQuotient H₁ H₂ (D.rep : G)) :=
  (rfl)

variable [IsHeckeTriple Δ H₁ H₂]

/-- Under the Hecke-triple hypothesis the decomposition quotient is finite, so the degree is
its `Fintype.card`. The hypothesis is needed only for the `Fintype` instance, not for the
count itself — see `degree_eq_natCard_decompQuotient`. -/
lemma degree_eq_card_decompQuotient (D : HeckeCoset Δ H₁ H₂) :
    D.degree = Fintype.card (DecompQuotient H₁ H₂ (D.rep : G)) := by
  rw [degree_eq_natCard_decompQuotient, Nat.card_eq_fintype_card]

/-- Every double coset has positive degree. -/
lemma degree_pos (D : HeckeCoset Δ H₁ H₂) : 0 < D.degree := by
  rw [degree_eq_card_decompQuotient]; exact Fintype.card_pos

end HeckeCoset

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

section SingleWrapper

variable (R : Type*) [Zero R]

/-- A basis element of the Hecke coset module: `single R D b` is the formal sum `b • [D]`. As
for `Finsupp` itself, this is the type-correct way to produce elements of
`HeckeCosetModule Δ H₁ H₂ R`. Only `[Zero R]` is assumed, so consumers with coefficient
assumptions below `Semiring` (the left-coset scalar operations) can use it. -/
noncomputable def single (D : HeckeCoset Δ H₁ H₂) (b : R) :
    HeckeCosetModule Δ H₁ H₂ R :=
  Finsupp.single D b

/-- `Finsupp.sum_single_index`, as a wrapper-level equation: summing over a basis element
evaluates the summand at its point. -/
lemma sum_single_index {N : Type*} [AddCommMonoid N] {D : HeckeCoset Δ H₁ H₂} {b : R}
    {F : HeckeCoset Δ H₁ H₂ → R → N} (h : F D 0 = 0) : (single R D b).sum F = F D b :=
  Finsupp.sum_single_index h

/-- Evaluating a basis element: `single R D b` is `b` at `D` and `0` elsewhere. -/
@[simp, grind =]
lemma single_apply {D A : HeckeCoset Δ H₁ H₂} {b : R} [Decidable (D = A)] :
    single R D b A = if D = A then b else 0 := by
  classical exact Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)

end SingleWrapper

section SingleAlgebra

variable (R : Type*) [AddCommMonoid R]

/-- `Finsupp.single_zero`, as a wrapper-level equation. -/
@[simp] lemma single_zero (D : HeckeCoset Δ H₁ H₂) : single R D (0 : R) = 0 :=
  Finsupp.single_zero D

/-- Every element is the sum of its basis components. -/
@[simp]
lemma sum_single (f : HeckeCosetModule Δ H₁ H₂ R) : f.sum (single R) = f :=
  Finsupp.sum_single f

/-- `Finsupp.single_add`, as a wrapper-level equation. -/
@[simp]
lemma single_add (D : HeckeCoset Δ H₁ H₂) (b c : R) :
    single R D (b + c) = single R D b + single R D c :=
  Finsupp.single_add D b c

/-- `Finsupp.mapDomain_single`, as a wrapper-level equation between two Hecke coset modules. -/
lemma mapDomain_single {G' : Type*} [Group G'] {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'}
    (k : HeckeCoset Δ H₁ H₂ → HeckeCoset Δ' H₁' H₂') (D : HeckeCoset Δ H₁ H₂) (b : R) :
    (Finsupp.mapDomain k (single R D b) : HeckeCosetModule Δ' H₁' H₂' R) = single R (k D) b :=
  Finsupp.mapDomain_single

/-- `Finsupp.induction_linear`, restated for the wrapper type `HeckeCosetModule Δ H₁ H₂ R` in
its basis vocabulary `single`, in the same way that `MonoidAlgebra.induction_linear` restates
it for `MonoidAlgebra`: to prove a property of all elements, prove it for `0`, for sums, and
for basis elements. -/
lemma induction_linear {p : HeckeCosetModule Δ H₁ H₂ R → Prop}
    (f : HeckeCosetModule Δ H₁ H₂ R) (h0 : p 0)
    (hadd : ∀ f g : HeckeCosetModule Δ H₁ H₂ R, p f → p g → p (f + g))
    (hsingle : ∀ (D : HeckeCoset Δ H₁ H₂) (b : R), p (single R D b)) : p f :=
  Finsupp.induction_linear f h0 hadd hsingle

end SingleAlgebra

section SingleModule

variable (R : Type*) [Semiring R]

/-- The `R`-module structure of the Hecke coset module, transporting the standard `Finsupp`
module structure to the wrapper type. -/
noncomputable instance instModule : Module R (HeckeCosetModule Δ H₁ H₂ R) :=
  inferInstanceAs (Module R (HeckeCoset Δ H₁ H₂ →₀ R))

/-- Scaling the unit basis element produces the basis element of the scalar. -/
@[simp]
lemma smul_single_one (D : HeckeCoset Δ H₁ H₂) (b : R) : b • single R D 1 = single R D b :=
  Finsupp.smul_single_one D b

end SingleModule

/-! ### Pointwise evaluation

`HeckeCosetModule` is a `def` over `Finsupp`, so Mathlib's `Finsupp` evaluation lemmas hold
definitionally but neither `rw` nor `simp` can match them through the wrapper. These are the
wrapper-level restatements; without them every consumer re-derives its own private copies.
Each is stated at the coefficient assumptions its underlying operation actually needs: the
`FunLike` coercion and `Finsupp.support` need only `[Zero R]`, while the wrapper's `0`, `+`
and `•` come from its `AddCommMonoid` and `Module` instances. -/

section EvalSupport

variable {R : Type*} [Zero R]

/-- `Finsupp.mem_support_iff`, at the wrapper type. -/
@[simp, grind =] lemma mem_support_iff {f : HeckeCosetModule Δ H₁ H₂ R}
    {D : HeckeCoset Δ H₁ H₂} : D ∈ f.support ↔ f D ≠ 0 :=
  Finsupp.mem_support_iff

/-- `Finsupp.notMem_support_iff`, at the wrapper type: the elimination form of
`mem_support_iff`. Deliberately unannotated — `mem_support_iff` is the `@[simp]` normal form,
and `simp` discharges this direction from it. -/
lemma notMem_support_iff {f : HeckeCosetModule Δ H₁ H₂ R} {D : HeckeCoset Δ H₁ H₂} :
    D ∉ f.support ↔ f D = 0 :=
  Finsupp.notMem_support_iff

/-- `Finsupp.sum` unfolded to a `Finset.sum`, at the wrapper type. -/
-- `rfl` rather than a cited lemma: `Finsupp.sum` is a plain `def` for exactly this
-- `Finset.sum`, and Mathlib exposes no unfolding lemma to name here.
lemma sum_def {N : Type*} [AddCommMonoid N] (f : HeckeCosetModule Δ H₁ H₂ R)
    (F : HeckeCoset Δ H₁ H₂ → R → N) : f.sum F = ∑ D ∈ f.support, F D (f D) := (rfl)

/-- `Finsupp.sum_apply`, at the wrapper type: evaluation commutes with a `Finsupp.sum`. The
target coefficients are independent of the source's. -/
@[simp, grind =] lemma sum_apply {S : Type*} [AddCommMonoid S] {H₃ H₄ : Subgroup G}
    (f : HeckeCosetModule Δ H₁ H₂ R)
    (F : HeckeCoset Δ H₁ H₂ → R → HeckeCosetModule Δ H₃ H₄ S) (D : HeckeCoset Δ H₃ H₄) :
    (f.sum F) D = f.sum fun E c ↦ F E c D :=
  Finsupp.sum_apply (F := HeckeCoset Δ H₃ H₄ →₀ S) f F D

end EvalSupport

section EvalZero

variable {R : Type*} [AddCommMonoid R]

/-- `zero_apply`, at the wrapper type. Not `@[grind =]`: unlike Mathlib's
`zero_apply`, where `M` is recoverable from `(0 : α →₀ M)`, the wrapper's coercion
leaves `R` and its `AddCommMonoid` uninstantiable, and `grind` rejects the pattern. -/
@[simp] lemma zero_apply (D : HeckeCoset Δ H₁ H₂) :
    (0 : HeckeCosetModule Δ H₁ H₂ R) D = 0 :=
  _root_.zero_apply (F := HeckeCoset Δ H₁ H₂ →₀ R) D

/-- `add_apply`, at the wrapper type. -/
@[simp, grind =] lemma add_apply (f g : HeckeCosetModule Δ H₁ H₂ R) (D : HeckeCoset Δ H₁ H₂) :
    (f + g) D = f D + g D :=
  _root_.add_apply (F := HeckeCoset Δ H₁ H₂ →₀ R) f g D

end EvalZero

section EvalSMul

variable {R : Type*} [Semiring R]

/-- `smul_apply`, at the wrapper type. -/
@[simp, grind =] lemma smul_apply (a : R) (f : HeckeCosetModule Δ H₁ H₂ R)
    (D : HeckeCoset Δ H₁ H₂) : (a • f) D = a * f D :=
  (_root_.smul_apply (F := HeckeCoset Δ H₁ H₂ →₀ R) f a D).trans (smul_eq_mul _ _)

/-- `Finsupp.sum_smul_index`, at the wrapper type: a scalar pushes into a `Finsupp.sum`. -/
@[grind =] lemma sum_smul_index {N : Type*} [AddCommMonoid N] (a : R)
    (f : HeckeCosetModule Δ H₁ H₂ R) (F : HeckeCoset Δ H₁ H₂ → R → N) (h0 : ∀ D, F D 0 = 0) :
    (a • f).sum F = f.sum fun D c ↦ F D (a * c) :=
  Finsupp.sum_smul_index h0

/-- Every element of the coset module is the sum, over its support, of its coefficients times
the unit basis elements. -/
lemma eq_sum_smul_single (f : HeckeCosetModule Δ H₁ H₂ R) :
    f = ∑ D ∈ f.support, f D • single R D 1 := by
  conv_lhs => rw [← sum_single R f, sum_def]
  exact Finset.sum_congr rfl fun D _ ↦ (smul_single_one R D (f D)).symm

/-- `Finsupp.supported_eq_span_single`, at the wrapper type: the span of the unit basis elements of
the double cosets in `S` consists of the elements supported on `S`. -/
lemma mem_span_image_single_one_iff {S : Set (HeckeCoset Δ H₁ H₂)}
    {f : HeckeCosetModule Δ H₁ H₂ R} :
    f ∈ Submodule.span R ((single R · 1) '' S) ↔ (f.support : Set (HeckeCoset Δ H₁ H₂)) ⊆ S :=
  (SetLike.ext_iff.mp (Finsupp.supported_eq_span_single R S) f).symm.trans
    (Finsupp.mem_supported R f)

end EvalSMul

/-! ### The function `∑_D f(D) 1_D` on `G`

An element `f` of the coset module is read as the function `∑_D f(D) 1_D` on `G`, where `1_D` is
the indicator of the double coset `D`. Since the double cosets are disjoint, this function is `f(D)`
on `D`. -/

section Indicator

variable {R : Type*} [Semiring R]

/-- An element `f` of the Hecke coset module, read as the function `∑_D f(D) 1_D` on `G`, takes the
value `f(D)` on each double coset `D`. -/
theorem sum_mul_indicator_doubleCoset_apply_of_mem (f : HeckeCosetModule Δ H₁ H₂ R)
    {D : HeckeCoset Δ H₁ H₂} {x : G} (hx : x ∈ doubleCoset (D.rep : G) H₁ H₂) :
    ∑ D' ∈ f.support, f D' * (doubleCoset (D'.rep : G) H₁ H₂).indicator 1 x = f D := by
  rw [Finset.sum_eq_single D
      (fun D' _ hD' ↦ by
        rw [Set.indicator_of_notMem fun hx' ↦ hD' (HeckeCoset.eq_of_mem_doubleCoset_rep hx' hx),
          MulZeroClass.mul_zero])
      (fun hD ↦ by rw [notMem_support_iff.mp hD, MulZeroClass.zero_mul]),
    Set.indicator_of_mem hx, Pi.one_apply, MulOneClass.mul_one]

/-- An element `f` of the Hecke coset module, read as the function `∑_D f(D) 1_D` on `G`, vanishes
outside `Δ` when `H₁` and `H₂` lie in `Δ`. -/
theorem sum_mul_indicator_doubleCoset_apply_of_notMem (h₁ : H₁.toSubmonoid ≤ Δ)
    (h₂ : H₂.toSubmonoid ≤ Δ) (f : HeckeCosetModule Δ H₁ H₂ R) {x : G} (hx : x ∉ Δ) :
    ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H₁ H₂).indicator 1 x = 0 :=
  Finset.sum_eq_zero fun D _ ↦ by
    rw [Set.indicator_of_notMem
      fun h ↦ hx (Submonoid.mem_of_mem_doubleCoset h₁ h₂ D.rep.property h), MulZeroClass.mul_zero]

end Indicator

section IndicatorInvariance

variable {R : Type*} [AddCommMonoid R] [Mul R] [One R]

/-- An element `f` of the Hecke coset module, read as the function `∑_D f(D) 1_D` on `G`, is
invariant under left multiplication by `H₁` and right multiplication by `H₂`. For `H₁ = H₂ = H`
and `l = k⁻¹`, `r = k` with `k ∈ H`, it is invariant under conjugation by `H`. -/
theorem sum_mul_indicator_doubleCoset_apply_mul_mul (f : HeckeCosetModule Δ H₁ H₂ R) {l r : G}
    (hl : l ∈ H₁) (hr : r ∈ H₂) (x : G) :
    ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H₁ H₂).indicator 1 (l * x * r) =
      ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H₁ H₂).indicator 1 x :=
  Finset.sum_congr rfl fun D _ ↦ by
    rw [DoubleCoset.indicator_doubleCoset_mul_right _ _ hr,
      DoubleCoset.indicator_doubleCoset_mul_left _ _ hl]

end IndicatorInvariance

section Inversion

open HeckeCoset

variable (R : Type*) [Semiring R]

/-- **Inversion of Hecke coset modules**: the `R`-linear equivalence
`[H₁ g H₂] ↦ [H₂ g⁻¹ H₁]` from `HeckeCosetModule Δ H₁ H₂ R` to `HeckeCosetModule Δ⁻¹ H₂ H₁ R`. It
reverses the convolution product (`HeckeCosetModule.invLinearEquiv_mul`). -/
noncomputable def invLinearEquiv : HeckeCosetModule Δ H₁ H₂ R ≃ₗ[R] HeckeCosetModule Δ⁻¹ H₂ H₁ R :=
  Finsupp.domLCongr invEquiv

/-- The coefficient of `E` in the inversion of `f` is the coefficient of `E⁻¹` in `f`. -/
@[simp]
theorem invLinearEquiv_apply (f : HeckeCosetModule Δ H₁ H₂ R) (E : HeckeCoset Δ⁻¹ H₂ H₁) :
    invLinearEquiv R f E = f (invEquiv.symm E) :=
  -- `HeckeCosetModule` is a type synonym of `Finsupp`; the evaluation is that of `domLCongr`.
  Finsupp.equivMapDomain_apply _ _ _

/-- The coefficient of `D` in the inverse inversion of `f` is the coefficient of `D⁻¹` in `f`. -/
@[simp]
theorem invLinearEquiv_symm_apply (f : HeckeCosetModule Δ⁻¹ H₂ H₁ R) (D : HeckeCoset Δ H₁ H₂) :
    (invLinearEquiv R).symm f D = f (invEquiv D) := by
  conv_rhs => rw [← (invLinearEquiv R).apply_symm_apply f]
  rw [invLinearEquiv_apply, Equiv.symm_apply_apply]

/-- Inversion sends the basis element `b [D]` to `b [D⁻¹]`. -/
@[simp]
theorem invLinearEquiv_single (D : HeckeCoset Δ H₁ H₂) (b : R) :
    invLinearEquiv R (single R D b) = single R (invEquiv D) b := by
  classical
  ext E
  rw [invLinearEquiv_apply, single_apply, single_apply, Equiv.eq_symm_apply]

/-- The inverse of the inversion sends the basis element `b [E]` to `b [E⁻¹]`. -/
@[simp]
theorem invLinearEquiv_symm_single (E : HeckeCoset Δ⁻¹ H₂ H₁) (b : R) :
    (invLinearEquiv R).symm (single R E b) = single R (invEquiv.symm E) b := by
  rw [LinearEquiv.symm_apply_eq, invLinearEquiv_single, Equiv.apply_symm_apply]

/-- Summing over the inversion of `f` is summing over `f` at the inverted double cosets. -/
theorem sum_invLinearEquiv {N : Type*} [AddCommMonoid N] (f : HeckeCosetModule Δ H₁ H₂ R)
    (F : HeckeCoset Δ⁻¹ H₂ H₁ → R → N) :
    (invLinearEquiv R f).sum F = f.sum fun D c ↦ F (invEquiv D) c :=
  Finsupp.sum_equivMapDomain _ _ _

end Inversion

end HeckeCosetModule
