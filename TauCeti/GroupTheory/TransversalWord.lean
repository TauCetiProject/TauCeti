/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Complement
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.GroupTheory.Index.Two
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# The transversal word of a subgroup

Let `U` be a subgroup of a group `G` and let `t : G ⧸ U → G` be a *transversal*, that is, a map
picking a representative of each coset. The **transversal word**
```
ℓᵗ_u(γ) = (t u)⁻¹ * γ * t (γ⁻¹ • u)
```
measures the failure of `γ * t (γ⁻¹ • u)` to be the chosen representative `t u` of its coset. It
lies in `U` whenever `t` really is a transversal, and it is a `1`-cocycle for the action of `G` on
`G ⧸ U`:
```
ℓᵗ_u(γ) * ℓᵗ_{γ⁻¹ • u}(η) = ℓᵗ_u(γ * η).
```

This file records the word calculus through `TauCeti.lWord` and the three identities that make it
useful: `TauCeti.lWord_mem`, `TauCeti.lWord_mul_lWord`, and
`TauCeti.transversal_mul_lWord`, the last of which is the rewriting rule
`t u * ℓᵗ_u(γ) = γ * t (γ⁻¹ • u)` that turns a `U`-cocycle relation into a `G`-cocycle relation.
Along `n` steps of the inverse orbit of `g` the words telescope to the word of `g ^ n`
(`TauCeti.prod_ofFn_lWord_eq_lWord_pow`).
It also records how the word changes when the transversal does (`TauCeti.transversalDiff` and
`TauCeti.transversalDiff_mul_lWord`), computes the word of the composite transversal
`Subgroup.compositeTransversal` of a tower `V ≤ U ≤ G` as the word of `V ≤ U` evaluated at the word
of `U ≤ G` (`TauCeti.lWord_compositeTransversal`), builds the transversal adapted to a map
`w : G → U` that is equivariant for left multiplication by `U` (`TauCeti.factorizationTransversal`),
on which `w` reads off the transversal word, and computes the word for a subgroup of index two at
the two-element transversal `{1, s}` (`Subgroup.indexTwoTransversal`): on an element `γ` of the
subgroup it is `γ` at the trivial coset and `s⁻¹ * γ * s` at the other, and on an element outside
it is `γ * s` and `s⁻¹ * γ` respectively. For a normal subgroup contained in the given one, the
word of an element of that normal subgroup at any coset is its conjugate by the representative
(`TauCeti.lWord_of_mem_of_normal`); more generally, so is the word of any element whose
conjugates all lie in the given subgroup (`TauCeti.lWord_eq_conj_of_forall_conj_mem`). At a
transversal, the word of an element of a normal subgroup `N ≤ U` lies in `N.subgroupOf U`
(`TauCeti.mk_lWord_mem_subgroupOf`).
For a transitive action the representatives of the cosets of the stabilizer of a point move this
point to the distinct points (`Subgroup.bijective_leftTransversalRep_smul`).
A homomorphism inducing a map of coset spaces carries the word of a transversal to the word of
any transversal extending its image (`TauCeti.lWord_map`).
Continuity of `γ ↦ ℓᵗ_u(γ)` for
an open subgroup of a topological group is `TauCeti.continuous_lWord`, in
`TauCeti/Topology/Algebra/Group/TransversalWord.lean`; nothing in this file needs a topology.

In the word calculus, the transversal is a variable. Only `lWord_mem`,
`TauCeti.mk_lWord_mul_mk_lWord`, `TauCeti.mk_lWord_mem_subgroupOf`, `transversalDiff_mem` and the
tower identities
`TauCeti.quotientEquivProdOfLE'_inv_smul_symm` and `TauCeti.lWord_compositeTransversal` ask that
`t` actually represent each coset.

## Implementation notes

The word calculus takes a map `t : G ⧸ U → G` because its consuming formulas index by `G ⧸ U`.
The map satisfies `↑(t u) = u` when membership in `U` is needed; `Quotient.out` is the canonical
example. A Mathlib `Subgroup.LeftTransversal` yields the map `Subgroup.leftTransversalRep` via
`Subgroup.IsComplement.leftQuotientEquiv`; `Subgroup.leftTransversalRep_mk` gives its
representative property, and `Subgroup.compositeLeftTransversal` bundles the composite transversal
of a subgroup tower, whose elements are the products of the two given transversals
(`Subgroup.mem_compositeLeftTransversal_iff`).
A homomorphism `φ : G →* G'` inducing a bijection of coset spaces carries a left transversal
`s` to the left transversal `φ '' s` (`Subgroup.LeftTransversal.map`).

The transversal word supplies the subgroup-valued arguments in the cochain formulas for
corestriction; its cocycle and change-of-transversal identities support their algebraic proofs.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G]

variable (U : Subgroup G) (t t' : G ⧸ U → G)

/-- The **transversal word** `ℓᵗ_u(γ) = (t u)⁻¹ * γ * t (γ⁻¹ • u)` of a subgroup `U ≤ G`, a map
`t : G ⧸ U → G`, a coset `u` and a group element `γ`. It lies in `U` as soon as `t` is a
transversal (`TauCeti.lWord_mem`). -/
def lWord (u : G ⧸ U) (γ : G) : G := (t u)⁻¹ * γ * t (γ⁻¹ • u)

theorem lWord_def (u : G ⧸ U) (γ : G) : lWord U t u γ = (t u)⁻¹ * γ * t (γ⁻¹ • u) := (rfl)

@[simp]
theorem lWord_one (u : G ⧸ U) : lWord U t u 1 = 1 := by simp [lWord_def]

/-- The rewriting rule `t u * ℓᵗ_u(γ) = γ * t (γ⁻¹ • u)`. It is what turns the cocycle relation of
a function on `U` into the cocycle relation of the corresponding sum over `G ⧸ U`. -/
theorem transversal_mul_lWord (u : G ⧸ U) (γ : G) :
    t u * lWord U t u γ = γ * t (γ⁻¹ • u) := by
  rw [lWord_def]
  group

/-- The rewriting rule at the translated coset: `t (γ • u) * ℓᵗ_{γ • u}(γ) = γ * t u`. -/
theorem transversal_smul_mul_lWord (u : G ⧸ U) (γ : G) :
    t (γ • u) * lWord U t (γ • u) γ = γ * t u := by
  rw [transversal_mul_lWord, inv_smul_smul]

/-- The **transversal 1-cocycle law** `ℓᵗ_u(γ) * ℓᵗ_{γ⁻¹ • u}(η) = ℓᵗ_u(γ * η)`. It holds for an
arbitrary map `t`, with no normality, no finite index and no transversal condition. -/
theorem lWord_mul_lWord (u : G ⧸ U) (γ η : G) :
    lWord U t u γ * lWord U t (γ⁻¹ • u) η = lWord U t u (γ * η) := by
  simp only [lWord_def, mul_inv_rev, mul_smul]
  group

/-- The transversal word of `γ⁻¹` is the inverse of the transversal word of `γ`, at the translated
coset. This is the cocycle law at `η = γ⁻¹`. -/
theorem lWord_inv (u : G ⧸ U) (γ : G) : lWord U t u γ⁻¹ = (lWord U t (γ • u) γ)⁻¹ := by
  have h := lWord_mul_lWord U t u γ⁻¹ γ
  rw [inv_inv, inv_mul_cancel, lWord_one] at h
  exact mul_eq_one_iff_eq_inv.mp h

/-- Telescoping product of `TauCeti.lWord` along `n` steps of the inverse orbit of `g`: by the
cocycle law `TauCeti.lWord_mul_lWord`, it is the transversal word of `g ^ n`. -/
theorem prod_ofFn_lWord_eq_lWord_pow (g : G) (q : G ⧸ U) (n : ℕ) :
    (List.ofFn fun k : Fin n ↦ lWord U t ((g⁻¹ ^ (k : ℕ)) • q) g).prod =
      lWord U t q (g ^ n) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have hshift :
        (fun k : Fin n ↦ lWord U t ((g⁻¹ ^ (k.succ : ℕ)) • q) g) =
          fun k : Fin n ↦ lWord U t ((g⁻¹ ^ (k : ℕ)) • (g⁻¹ • q)) g := by
      funext k
      simp [pow_succ, mul_smul]
    rw [hshift, ih (g⁻¹ • q), Fin.val_zero, pow_zero, one_smul, lWord_mul_lWord,
      ← pow_succ']

/-- At the coset of the identity, the transversal word of an element of `U` is that element
conjugated by the chosen representative of that coset: no hypothesis on `t` is needed, and for a
transversal normalized by `t 1 = 1` the word is the element itself. This is the reduction that
identifies the restriction of a cochain to `U` inside a corestriction sum. -/
theorem lWord_mk_one_of_mem {γ : G} (hγ : γ ∈ U) :
    lWord U t (QuotientGroup.mk 1) γ =
      (t (QuotientGroup.mk 1))⁻¹ * γ * t (QuotientGroup.mk 1) := by
  have h : (γ⁻¹ • (QuotientGroup.mk 1 : G ⧸ U)) = QuotientGroup.mk 1 := by
    simpa [QuotientGroup.eq] using hγ
  rw [lWord_def, h]

/-- If every conjugate `s⁻¹ * γ * s` lies in `U`, the transversal word of `γ` at any coset is
`γ` conjugated by the chosen representative of the coset: such an element fixes every coset of
`U`, so no hypothesis on `t` is needed. -/
theorem lWord_eq_conj_of_forall_conj_mem {γ : G} (hγ : ∀ s : G, s⁻¹ * γ * s ∈ U) (u : G ⧸ U) :
    lWord U t u γ = (t u)⁻¹ * γ * t u := by
  have h : γ⁻¹ • u = u := by
    induction u using QuotientGroup.induction_on with
    | H g =>
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_inv_rev, inv_inv]
      exact hγ g
  rw [lWord_def, h]

/-- For a normal subgroup `N` contained in `U`, the transversal word of an element of `N` at any
coset is that element conjugated by the chosen representative of the coset: an element of `N`
fixes every coset of `U`, so no hypothesis on `t` is needed. This is the reduction that turns the
restriction of a corestriction sum to `N` into a sum of conjugates; `U` itself need not be
normal. -/
theorem lWord_of_mem_of_normal {N : Subgroup G} [N.Normal] (hNU : N ≤ U) {γ : G} (hγ : γ ∈ N)
    (u : G ⧸ U) : lWord U t u γ = (t u)⁻¹ * γ * t u :=
  lWord_eq_conj_of_forall_conj_mem U t (fun s ↦ hNU (‹N.Normal›.conj_mem' γ hγ s)) u

/-- A map `e : G ⧸ U → G' ⧸ U'` of coset spaces induced by `φ : G →* G'`, so that
`e ⟦g⟧ = ⟦φ g⟧`, turns translation by `g` into translation by `φ g`. -/
theorem apply_smul_of_apply_mk {G' : Type*} [Group G'] {U' : Subgroup G'} (φ : G →* G')
    (e : G ⧸ U → G' ⧸ U') (he : ∀ g : G, e g = (φ g : G' ⧸ U')) (g : G) (u : G ⧸ U) :
    e (g • u) = φ g • e u := by
  induction u using QuotientGroup.induction_on with
  | H x => simp [he, MulAction.Quotient.smul_mk]

/-- **Naturality of the transversal word.** Let `φ : G →* G'`, let `e : G ⧸ U → G' ⧸ U'` be a
map of coset spaces induced by `φ`, so that `e ⟦g⟧ = ⟦φ g⟧`, and let `t'` extend the image of
`t`, so that `t' (e u) = φ (t u)`. Then `φ` carries the transversal word of `t` at `u` to the
transversal word of `t'` at `e u`. Neither map needs to be a transversal. -/
theorem lWord_map {G' : Type*} [Group G'] (U' : Subgroup G') (t' : G' ⧸ U' → G')
    (φ : G →* G') (e : G ⧸ U → G' ⧸ U') (he : ∀ g : G, e g = (φ g : G' ⧸ U'))
    (ht : ∀ u, t' (e u) = φ (t u)) (u : G ⧸ U) (γ : G) :
    lWord U' t' (e u) (φ γ) = φ (lWord U t u γ) := by
  rw [lWord_def, lWord_def, ← map_inv φ γ, ← apply_smul_of_apply_mk U φ e he, ht, ht, map_mul,
    map_mul, map_inv]

section IsTransversal

variable (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
include ht

/-- The transversal word of a genuine transversal lies in `U`. -/
theorem lWord_mem (u : G ⧸ U) (γ : G) : lWord U t u γ ∈ U := by
  have h : (QuotientGroup.mk (γ * t (γ⁻¹ • u)) : G ⧸ U) = QuotientGroup.mk (t u) := by
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, ht, smul_inv_smul, ht]
  rw [lWord_def, mul_assoc, ← QuotientGroup.eq, h]

/-- The factorization of `TauCeti.lWord_mul_lWord` as an identity in `U`. -/
theorem mk_lWord_mul_mk_lWord (u : G ⧸ U) (γ η : G) :
    (⟨lWord U t u γ, lWord_mem U t ht u γ⟩ : U) *
        ⟨lWord U t (γ⁻¹ • u) η, lWord_mem U t ht (γ⁻¹ • u) η⟩ =
      ⟨lWord U t u (γ * η), lWord_mem U t ht u (γ * η)⟩ :=
  Subtype.ext (lWord_mul_lWord U t u γ η)

/-- The transversal words of an element of a normal subgroup `N ≤ U` of `G`, as elements of `U`, lie
in `N`. -/
theorem mk_lWord_mem_subgroupOf {N : Subgroup G} [N.Normal] (hNU : N ≤ U) {γ : G} (hγ : γ ∈ N)
    (u : G ⧸ U) : (⟨lWord U t u γ, lWord_mem U t ht u γ⟩ : U) ∈ N.subgroupOf U := by
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mk, lWord_of_mem_of_normal U t hNU hγ]
  exact ‹N.Normal›.conj_mem' γ hγ (t u)

end IsTransversal

/-- The **difference of two transversals**, `d^{t,t'}_u = (t u)⁻¹ * t' u`. It lies in `U` when both
are transversals, and it intertwines the two transversal words in the twisted form
`d_u * ℓᵗ'_u(γ) = ℓᵗ_u(γ) * d_{γ⁻¹ • u}` (`TauCeti.transversalDiff_mul_lWord`). -/
def transversalDiff (u : G ⧸ U) : G := (t u)⁻¹ * t' u

theorem transversalDiff_def (u : G ⧸ U) : transversalDiff U t t' u = (t u)⁻¹ * t' u := (rfl)

@[simp]
theorem transversalDiff_self (u : G ⧸ U) : transversalDiff U t t u = 1 := by
  simp [transversalDiff_def]

/-- The chosen representative of the second transversal, recovered from the first. -/
@[simp]
theorem transversal_mul_transversalDiff (u : G ⧸ U) : t u * transversalDiff U t t' u = t' u := by
  rw [transversalDiff_def, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The difference of two genuine transversals lies in `U`: if both `t` and `t'` pick
representatives of every coset, then `(t u)⁻¹ * t' u` is a member of `U` for every `u`. -/
theorem transversalDiff_mem (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
    (ht' : ∀ u : G ⧸ U, (QuotientGroup.mk (t' u) : G ⧸ U) = u) (u : G ⧸ U) :
    transversalDiff U t t' u ∈ U := by
  rw [transversalDiff_def, ← QuotientGroup.eq, ht, ht']

/-- **Change of transversal.** The two transversal words differ by the transversal difference,
in the twisted form the change-of-transversal computations use. No hypothesis on `t` or `t'` is
needed for the identity itself. -/
theorem transversalDiff_mul_lWord (u : G ⧸ U) (γ : G) :
    transversalDiff U t t' u * lWord U t' u γ =
      lWord U t u γ * transversalDiff U t t' (γ⁻¹ • u) := by
  rw [transversalDiff_def, transversalDiff_def, lWord_def, lWord_def]
  group

/-! ### Transversal words in a subgroup tower -/

section Tower

variable {V : Subgroup G} (hVU : V ≤ U) (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)

/-- In the coordinates `(G ⧸ U) × (U ⧸ V)` of `Subgroup.quotientEquivProdOfLE'`, translating a
coset of `V` by `γ⁻¹` translates its outer coordinate by `γ⁻¹` and its inner coordinate by the
inverse of the transversal word of `γ` at the outer coordinate. -/
theorem quotientEquivProdOfLE'_inv_smul_symm (a : G ⧸ U) (b : U ⧸ V.subgroupOf U) (γ : G) :
    Subgroup.quotientEquivProdOfLE' hVU t ht
        (γ⁻¹ • (Subgroup.quotientEquivProdOfLE' hVU t ht).symm (a, b)) =
      (γ⁻¹ • a, (⟨lWord U t a γ, lWord_mem U t ht a γ⟩ : U)⁻¹ • b) := by
  let e := Subgroup.quotientEquivProdOfLE' hVU t ht
  apply e.symm.injective
  rw [e.symm_apply_apply]
  induction b using Quotient.inductionOn with
  | _ b =>
      -- Quotient induction exposes representatives on both sides of the translated coset.
      change QuotientGroup.mk (γ⁻¹ * (t a * (b : G))) =
        QuotientGroup.mk (t (γ⁻¹ • a) *
          ((⟨lWord U t a γ, lWord_mem U t ht a γ⟩ : U)⁻¹ * b : U))
      congr 1
      simp only [lWord_def, Subgroup.coe_mul, Subgroup.coe_inv]
      group

/-- **The transversal word of a composite transversal.** For `V ≤ U ≤ G`, the word of the
composite transversal `Subgroup.compositeTransversal` of `V` in `G` at a coset `q` with tower
coordinates `(a, b)` is the word, at `b`, of the transversal `s` of `V` in `U`, evaluated at the
word of `t` at `a`. -/
theorem lWord_compositeTransversal (s : U ⧸ V.subgroupOf U → U) (q : G ⧸ V) (γ : G) :
    lWord V (Subgroup.compositeTransversal G U V hVU t ht s) q γ =
      (lWord (V.subgroupOf U) s
        (Subgroup.quotientEquivProdOfLE' hVU t ht q).2
        ⟨lWord U t (Subgroup.quotientEquivProdOfLE' hVU t ht q).1 γ,
          lWord_mem U t ht _ γ⟩ : U) := by
  let e := Subgroup.quotientEquivProdOfLE' hVU t ht
  let L : U := ⟨lWord U t (e q).1 γ, lWord_mem U t ht _ γ⟩
  have hcoords : e (γ⁻¹ • q) = (γ⁻¹ • (e q).1, L⁻¹ • (e q).2) := by
    calc
      e (γ⁻¹ • q) = e (γ⁻¹ • e.symm (e q)) :=
        congrArg (fun x => e (γ⁻¹ • x)) (e.symm_apply_apply q).symm
      _ = (γ⁻¹ • (e q).1, L⁻¹ • (e q).2) :=
        quotientEquivProdOfLE'_inv_smul_symm U t hVU ht (e q).1 (e q).2 γ
  have hfst := congrArg Prod.fst hcoords
  have hsnd := congrArg Prod.snd hcoords
  simp only at hfst hsnd
  rw [lWord_def, lWord_def]
  simp only [Subgroup.compositeTransversal_apply]
  -- Expose the outer and inner representatives in the two transversal words.
  change (t (e q).1 * (s (e q).2 : G))⁻¹ * γ *
      (t (e (γ⁻¹ • q)).1 * (s (e (γ⁻¹ • q)).2 : G)) =
    ((s (e q).2 : U)⁻¹ * L * s (L⁻¹ • (e q).2) : U)
  rw [hfst, hsnd]
  -- After rewriting the tower coordinates, forget the remaining subgroup coercions.
  change (t (e q).1 * (s (e q).2 : G))⁻¹ * γ *
      (t (γ⁻¹ • (e q).1) * (s (L⁻¹ • (e q).2) : G)) =
    (s (e q).2 : G)⁻¹ * (L : G) * (s (L⁻¹ • (e q).2) : G)
  simp only [L, lWord_def]
  group

end Tower

/-! ### The transversal adapted to a right-coset factorization -/

section Factorization

variable {U} (w : G → U) (hwmul : ∀ (u : U) (g : G), w ((u : G) * g) = u * w g)

/-- The transversal of `G ⧸ U` adapted to a map `w : G → U` that is `U`-equivariant for left
multiplication, such as the `U`-component of a factorization `G = U · R` over the right cosets: the
representative `r * w r⁻¹` of the coset of `r = x.out`. When `w` is equivariant it sends the
inverse of every chosen representative to `1` (`TauCeti.apply_inv_factorizationTransversal`), and
it sends `(t x)⁻¹ * γ` to the transversal word `ℓᵗ_x(γ)`
(`TauCeti.apply_inv_factorizationTransversal_mul`). -/
noncomputable def factorizationTransversal (x : G ⧸ U) : G :=
  x.out * (w x.out⁻¹ : G)

theorem factorizationTransversal_def (x : G ⧸ U) :
    factorizationTransversal w x = x.out * (w x.out⁻¹ : G) := (rfl)

/-- The adapted transversal picks a representative of every coset. -/
@[simp]
theorem factorizationTransversal_mk (x : G ⧸ U) :
    (QuotientGroup.mk (factorizationTransversal w x) : G ⧸ U) = x := by
  rw [factorizationTransversal, QuotientGroup.mk_mul_of_mem _ (w _).property, QuotientGroup.out_eq']

include hwmul

/-- An equivariant `w` sends the inverse of every representative of the adapted transversal to
`1`. -/
theorem apply_inv_factorizationTransversal (x : G ⧸ U) :
    w (factorizationTransversal w x)⁻¹ = 1 := by
  have h := hwmul (w x.out⁻¹)⁻¹ x.out⁻¹
  rw [inv_mul_cancel] at h
  rw [factorizationTransversal, mul_inv_rev, ← Subgroup.coe_inv, h]

/-- An equivariant `w` sends `(t x)⁻¹ * γ` to the transversal word `ℓᵗ_x(γ)` of the adapted
transversal `t`. -/
theorem apply_inv_factorizationTransversal_mul (x : G ⧸ U) (γ : G) :
    w ((factorizationTransversal w x)⁻¹ * γ) =
      ⟨lWord U (factorizationTransversal w) x γ,
        lWord_mem U _ (factorizationTransversal_mk w) x γ⟩ := by
  have h : (factorizationTransversal w x)⁻¹ * γ =
      lWord U (factorizationTransversal w) x γ * (factorizationTransversal w (γ⁻¹ • x))⁻¹ := by
    rw [lWord_def]
    group
  rw [h, hwmul ⟨_, lWord_mem U _ (factorizationTransversal_mk w) x γ⟩,
    apply_inv_factorizationTransversal w hwmul, mul_one]

end Factorization

end TauCeti

namespace Subgroup

/-! ### Representatives of a bundled left transversal -/

section LeftTransversalRep

variable {G : Type*} [Group G] (U : Subgroup G) (t : G ⧸ U → G)

/-- Representatives supplied by Mathlib's bundled left transversal. -/
noncomputable def leftTransversalRep (s : U.LeftTransversal) : G ⧸ U → G :=
  fun x => (s.property.leftQuotientEquiv x : G)

/-- The representative of a coset from a bundled left transversal. -/
theorem leftTransversalRep_apply (s : U.LeftTransversal) (x : G ⧸ U) :
    leftTransversalRep U s x = (s.property.leftQuotientEquiv x : G) := (rfl)

/-- The chosen representative belongs to the left transversal. -/
theorem leftTransversalRep_mem (s : U.LeftTransversal) (x : G ⧸ U) :
    leftTransversalRep U s x ∈ (s : Set G) :=
  (s.property.leftQuotientEquiv x).property

/-- The chosen representative maps back to its coset. -/
@[simp] theorem leftTransversalRep_mk (s : U.LeftTransversal) (x : G ⧸ U) :
    (QuotientGroup.mk (leftTransversalRep U s x) : G ⧸ U) = x :=
  s.property.quotientGroupMk_leftQuotientEquiv x

/-- For the representative `r` of the coset of `x⁻¹`, the product `x * r` lies in the subgroup. This
is `Subgroup.IsComplement.inv_mul_toLeftFun_mem` for `Subgroup.leftTransversalRep`. -/
theorem mul_leftTransversalRep_inv_mem (s : U.LeftTransversal) (x : G) :
    x * leftTransversalRep U s (x⁻¹ : G) ∈ U := by
  simpa [leftTransversalRep_apply, IsComplement.toLeftFun] using
    s.property.inv_mul_toLeftFun_mem x⁻¹

/-- The inverses of the representatives of the left cosets represent the right cosets: every element
of the group is `u * r⁻¹` for exactly one `u` in the subgroup and one representative `r`. -/
theorem bijective_mul_leftTransversalRep_inv (s : U.LeftTransversal) :
    Function.Bijective fun p : U × (G ⧸ U) ↦ (p.1 : G) * (leftTransversalRep U s p.2)⁻¹ := by
  refine ⟨fun p q h ↦ ?_, fun g ↦
    ⟨⟨⟨_, mul_leftTransversalRep_inv_mem U s g⟩, (g⁻¹ : G)⟩, mul_inv_cancel_right _ _⟩⟩
  have h2 : p.2 = q.2 := by simpa using congrArg (fun g : G ↦ ((g⁻¹ : G) : G ⧸ U)) h
  exact Prod.ext (Subtype.ext (by simpa [h2] using h)) h2

/-- Packaging a section as a left transversal recovers the original representative map. -/
@[simp] theorem leftTransversalRep_range
    (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u) :
    leftTransversalRep U ⟨Set.range t, Subgroup.isComplement_range_left ht⟩ = t := by
  funext x
  rw [leftTransversalRep_apply, Subgroup.IsComplement.leftQuotientEquiv_apply ht]

/-- The representative of the coset of an element of the left transversal is that element. -/
@[simp] theorem leftTransversalRep_mk_of_mem (s : U.LeftTransversal) {g : G}
    (hg : g ∈ (s : Set G)) : leftTransversalRep U s (g : G ⧸ U) = g :=
  congrArg Subtype.val <| (isComplement_subgroup_right_iff_bijective.mp s.property).injective
    (a₁ := ⟨_, leftTransversalRep_mem U s g⟩) (a₂ := ⟨g, hg⟩) (leftTransversalRep_mk U s g)

/-- **Orbit-stabilizer for a left transversal.** If `G` acts transitively on `X` and `U` is the
stabilizer of the point `x`, the representatives of the cosets of `U` move `x` to the distinct
points of `X`. -/
theorem bijective_leftTransversalRep_smul {X : Type*} [MulAction G X]
    [MulAction.IsPretransitive G X] {x : X} (hU : MulAction.stabilizer G x = U)
    (s : U.LeftTransversal) :
    Function.Bijective fun q : G ⧸ U ↦ leftTransversalRep U s q • x := by
  subst hU
  convert (TauCeti.quotientStabilizerEquiv G x).bijective using 2 with q
  conv_rhs => rw [← leftTransversalRep_mk _ s q]
  rw [TauCeti.quotientStabilizerEquiv_mk]

variable {U} {V : Subgroup G} (hVU : V ≤ U)

/-- **The composite left transversal of a subgroup tower.** For `V ≤ U ≤ G`, a left transversal
`s` of `U` in `G` and a left transversal `t` of `V` (as the subgroup `V.subgroupOf U`) in `U`
give the left transversal of `V` in `G` whose representative of a coset with tower coordinates
`(a, b)` is `r_s(a) * r_t(b)` (`leftTransversalRep_compositeLeftTransversal`). -/
noncomputable def compositeLeftTransversal (s : U.LeftTransversal)
    (t : (V.subgroupOf U).LeftTransversal) : V.LeftTransversal :=
  ⟨Set.range (compositeTransversal G U V hVU (leftTransversalRep U s) (leftTransversalRep_mk U s)
      (leftTransversalRep (V.subgroupOf U) t)),
    isComplement_range_left (compositeTransversal_spec G U V hVU _ (leftTransversalRep_mk U s)
      _ (leftTransversalRep_mk (V.subgroupOf U) t))⟩

/-- The representatives of the composite left transversal are those of
`Subgroup.compositeTransversal`. -/
@[simp] theorem leftTransversalRep_compositeLeftTransversal (s : U.LeftTransversal)
    (t : (V.subgroupOf U).LeftTransversal) :
    leftTransversalRep V (compositeLeftTransversal hVU s t) =
      compositeTransversal G U V hVU (leftTransversalRep U s) (leftTransversalRep_mk U s)
        (leftTransversalRep (V.subgroupOf U) t) :=
  leftTransversalRep_range V _ (compositeTransversal_spec G U V hVU _ (leftTransversalRep_mk U s)
    _ (leftTransversalRep_mk (V.subgroupOf U) t))

/-- The composite left transversal of `V ≤ U ≤ G` is the set of products `a * b` of an element `a`
of `s` and an element `b` of `t`. -/
theorem coe_compositeLeftTransversal (s : U.LeftTransversal)
    (t : (V.subgroupOf U).LeftTransversal) :
    (compositeLeftTransversal hVU s t : Set G) =
      Set.image2 (fun (a : G) (b : U) ↦ a * b) (s : Set G) (t : Set U) := by
  ext g
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, leftTransversalRep_mem U s _, _, leftTransversalRep_mem _ t _,
      (compositeTransversal_apply G U V hVU _ _ _ q).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    let e := quotientEquivProdOfLE' hVU (leftTransversalRep U s) (leftTransversalRep_mk U s)
    refine ⟨e.symm (QuotientGroup.mk a, QuotientGroup.mk b), ?_⟩
    rw [compositeTransversal_apply, e.apply_symm_apply]
    -- A coset of an element of a transversal is represented by that element.
    exact congrArg₂ (fun (x : G) (y : U) ↦ x * y)
      (congrArg Subtype.val (s.property.leftQuotientEquiv.apply_symm_apply ⟨a, ha⟩))
      (congrArg Subtype.val (t.property.leftQuotientEquiv.apply_symm_apply ⟨b, hb⟩))

/-- An element lies in the composite left transversal of `V ≤ U ≤ G` exactly when it is a product
`a * b` of an element `a` of `s` and an element `b` of `t`. -/
@[simp] theorem mem_compositeLeftTransversal_iff {s : U.LeftTransversal}
    {t : (V.subgroupOf U).LeftTransversal} {g : G} :
    g ∈ (compositeLeftTransversal hVU s t : Set G) ↔
      ∃ a ∈ (s : Set G), ∃ b ∈ (t : Set U), a * (b : G) = g := by
  rw [coe_compositeLeftTransversal, Set.mem_image2]

end LeftTransversalRep

/-! ### Transporting a left transversal along a homomorphism -/

section LeftTransversalMap

variable {G G' : Type*} [Group G] [Group G'] {U : Subgroup G} {U' : Subgroup G'}
  (s : U.LeftTransversal) (φ : G →* G') (e : G ⧸ U ≃ G' ⧸ U')
  (he : ∀ g : G, e g = (φ g : G' ⧸ U'))

/-- The image `φ '' s` of a left transversal `s` of `U` under a homomorphism `φ : G →* G'`
inducing a bijection `e` of coset spaces, as a left transversal of `U'`. Its representative of
`e x` is the image of the representative of `x` (`Subgroup.leftTransversalRep_map_apply`). -/
noncomputable def LeftTransversal.map : U'.LeftTransversal :=
  ⟨Set.range fun y ↦ φ (leftTransversalRep U s (e.symm y)),
    isComplement_range_left fun y ↦ by rw [← he, leftTransversalRep_mk, e.apply_symm_apply]⟩

/-- The representatives of the image transversal are the images of the representatives. -/
theorem leftTransversalRep_map :
    leftTransversalRep U' (s.map φ e he) = fun y ↦ φ (leftTransversalRep U s (e.symm y)) :=
  leftTransversalRep_range U' _ fun y ↦ by rw [← he, leftTransversalRep_mk, e.apply_symm_apply]

/-- The representative of `e x` in the image transversal is the image of the representative
of `x`. -/
@[simp]
theorem leftTransversalRep_map_apply (x : G ⧸ U) :
    leftTransversalRep U' (s.map φ e he) (e x) = φ (leftTransversalRep U s x) := by
  simp only [leftTransversalRep_map, Equiv.symm_apply_apply]

/-- The image transversal is the image of `s` under `φ`. -/
@[simp]
theorem LeftTransversal.coe_map : ((s.map φ e he : U'.LeftTransversal) : Set G') = φ '' s := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, leftTransversalRep_mem U s _, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨e (g : G ⧸ U), by
      simp only [Equiv.symm_apply_apply, leftTransversalRep_mk_of_mem U s hg]⟩

end LeftTransversalMap

/-! ### The two-element transversal of a subgroup of index two -/

variable {G : Type*} [Group G] {U : Subgroup G}

open scoped Classical in
/-- The map `G ⧸ U → G` sending the coset of `1` to `1` and every other coset to `s`. For a
subgroup `U` of index two and `s ∉ U` it is the transversal `{1, s}`
(`Subgroup.indexTwoTransversal_mk`), the one on which the index-two corestriction formulas are
computed. -/
noncomputable def indexTwoTransversal (U : Subgroup G) (s : G) : G ⧸ U → G :=
  fun u => if u = QuotientGroup.mk 1 then 1 else s

/-- The two-element transversal sends the trivial coset to `1`. -/
@[simp]
theorem indexTwoTransversal_mk_one (s : G) :
    U.indexTwoTransversal s (QuotientGroup.mk 1) = 1 :=
  ite_eq_left rfl

/-- The two-element transversal sends every nontrivial coset to `s`. -/
@[simp]
theorem indexTwoTransversal_of_ne (s : G) {u : G ⧸ U} (hu : u ≠ QuotientGroup.mk 1) :
    U.indexTwoTransversal s u = s :=
  ite_eq_right hu

/-- For a subgroup of index two and `s ∉ U`, `U.indexTwoTransversal s` is a transversal. -/
@[simp]
theorem indexTwoTransversal_mk (hU : U.index = 2) {s : G} (hs : s ∉ U) (u : G ⧸ U) :
    (QuotientGroup.mk (U.indexTwoTransversal s u) : G ⧸ U) = u := by
  rcases TauCeti.eq_mk_one_or_eq_mk_of_index_two hU hs u with rfl | rfl
  · rw [indexTwoTransversal_mk_one]
  · rw [indexTwoTransversal_of_ne s (TauCeti.mk_ne_mk_one_of_notMem hs)]

end Subgroup

namespace TauCeti

variable {G : Type*} [Group G] {U : Subgroup G}

/-- At the trivial coset, the transversal word of `U.indexTwoTransversal s` on an element of `U`
is that element. -/
@[simp]
theorem lWord_indexTwoTransversal_mk_one_of_mem (s : G) {γ : G} (hγ : γ ∈ U) :
    lWord U (U.indexTwoTransversal s) (QuotientGroup.mk 1) γ = γ := by
  rw [lWord_mk_one_of_mem U _ hγ, Subgroup.indexTwoTransversal_mk_one, inv_one, one_mul, mul_one]

/-- At the coset of `s`, the transversal word of `U.indexTwoTransversal s` on an element `γ` of
the subgroup `U` is the conjugate `s⁻¹ * γ * s`, for `s ∉ U`. -/
@[simp]
theorem lWord_indexTwoTransversal_mk_of_mem {s : G} (hs : s ∉ U) {γ : G} (hγ : γ ∈ U) :
    lWord U (U.indexTwoTransversal s) (QuotientGroup.mk s) γ = s⁻¹ * γ * s := by
  have hne : γ⁻¹ • (QuotientGroup.mk s : G ⧸ U) ≠ QuotientGroup.mk 1 := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    exact mk_ne_mk_one_of_notMem fun h => hs (by simpa using U.mul_mem hγ h)
  rw [lWord_def, Subgroup.indexTwoTransversal_of_ne s (mk_ne_mk_one_of_notMem hs),
    Subgroup.indexTwoTransversal_of_ne s hne]

/-- At the trivial coset, the transversal word of `U.indexTwoTransversal s` on an element `γ`
outside the subgroup `U` is `γ * s`. -/
@[simp]
theorem lWord_indexTwoTransversal_mk_one_of_notMem (s : G) {γ : G} (hγ : γ ∉ U) :
    lWord U (U.indexTwoTransversal s) (QuotientGroup.mk 1) γ = γ * s := by
  rw [lWord_def, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
    Subgroup.indexTwoTransversal_mk_one,
    Subgroup.indexTwoTransversal_of_ne s (mk_ne_mk_one_of_notMem (mt U.inv_mem_iff.1 hγ)),
    inv_one, one_mul]

/-- At the coset of `s`, the transversal word of `U.indexTwoTransversal s` on an element `γ`
outside a subgroup `U` of index two is `s⁻¹ * γ`. -/
@[simp]
theorem lWord_indexTwoTransversal_mk_of_notMem (hU : U.index = 2) {s : G} (hs : s ∉ U)
    {γ : G} (hγ : γ ∉ U) :
    lWord U (U.indexTwoTransversal s) (QuotientGroup.mk s) γ = s⁻¹ * γ := by
  rw [lWord_def, smul_mk_of_notMem_of_index_two hU hs (mt U.inv_mem_iff.1 hγ),
    Subgroup.indexTwoTransversal_mk_one,
    Subgroup.indexTwoTransversal_of_ne s (mk_ne_mk_one_of_notMem hs), mul_one]

end TauCeti
