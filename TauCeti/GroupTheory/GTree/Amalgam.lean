/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PushoutI
public import TauCeti.GroupTheory.GTree.Basic
import TauCeti.GroupTheory.PushoutI.Reduced

/-!
# A group acting on a tree with an edge as fundamental domain is an amalgam

Let a group `G` act on a tree `T` without inversions, and let `e` be a dart of `T` with endpoints
`P = src e` and `Q = tgt e`. The stabilizer `G_e` of `e` lies in the stabilizers `G_P` and `G_Q`,
and the inclusions of `G_P` and `G_Q` into `G` agree on `G_e`, so they induce a homomorphism

  `G_P ∗_{G_e} G_Q → G`

from the amalgamated product (Mathlib's `Monoid.PushoutI`, indexed by `Bool` with `false` the
source and `true` the target; `TauCeti.GTree.amalgamToGroup`).

*Injectivity.* This homomorphism is always injective. By the normal form theorem every element of
the amalgam is `h * g₁ ⋯ gₙ` with `h ∈ G_e` and a reduced word `g₁, …, gₙ`: consecutive letters
lie in different factors and no letter lies in `G_e`. If `gₖ` lies in the stabilizer of the
endpoint `v_k` of `e`, the darts `(g₁ ⋯ gₖ) • e_k`, where `e_k` is the dart of the edge of `e`
issuing from `v_k`, form a path of length `n` in `T` starting at `v₁`. Two consecutive darts of
it are mutually reverse only if `g_{k+1}` fixes `e`, so the path is reduced, and in a tree its
length is the distance between its endpoints. If the word maps to `h⁻¹ ∈ G_e`, the path ends at
an endpoint of `e`, at distance at most one from `v₁`; hence `n ≤ 1`, and `n = 1` would put `g₁`
in `G_e`. So `n = 0`, and the element is `h = 1`.

*Surjectivity.* Suppose that `G_P` acts transitively on the darts issuing from `P` and `G_Q` on the
darts issuing from `Q`. The vertices `h • P` and `h • Q` with `h` in the image `H` of the amalgam
are then closed under passing to neighbours, so, `T` being connected, every vertex is of this
form. The endpoints `P` and `Q` are not in the same orbit: if `g • P = Q`, the dart `g • e` issues
from `Q`, so it is `k • rev e` with `k ∈ G_Q`, and `(g⁻¹ * k) • rev e = e` would be an inversion.
Hence for every `g ∈ G` the vertex `g • P` is `h • P` with `h ∈ H`, and `g ∈ h G_P ⊆ H`.

The two transitivity hypotheses say exactly that the edge of `e` is a fundamental domain for the
action: every vertex is in the orbit of `P` or of `Q` but not both, and every dart is in the orbit
of `e` or of `rev e`. Under them `G` is the amalgam `G_P ∗_{G_e} G_Q`
(`TauCeti.GTree.amalgamEquiv`). This is how amalgams such as Ihara's decomposition of `SL₂` over a
field with a discrete valuation are recognised from an action on a tree.

## Main definitions

* `TauCeti.GTree.endpoint`: the endpoints of a dart, indexed by `Bool`.
* `TauCeti.GTree.stabilizerInclusion`: the inclusions `G_e → G_P` and `G_e → G_Q`.
* `TauCeti.GTree.amalgamToGroup`: the homomorphism `G_P ∗_{G_e} G_Q → G`.
* `TauCeti.GTree.amalgamEquiv`: the isomorphism `G_P ∗_{G_e} G_Q ≃* G` when the edge of `e` is a
  fundamental domain.

## Main results

* `TauCeti.GTree.amalgamToGroup_injective`: the homomorphism `G_P ∗_{G_e} G_Q → G` is injective.
* `TauCeti.GTree.amalgamToGroup_surjective`: it is surjective when `G_P` and `G_Q` act transitively
  on the darts issuing from `P` and from `Q`.

## References

* J.-P. Serre, *Trees*, Chapter I, §4.1, Theorem 6 and its proof.
-/

public section

universe u v w

namespace TauCeti

open SerreGraph _root_.MulAction

namespace GTree

variable {G : Type w} [Group G] (T : GTree.{u, v} G) (e : T.E)

/-- The endpoints of a dart `e`, indexed by `Bool`: `false` gives the source and `true` the
target. The body is exposed so that `T.endpoint e false` and `T.endpoint e true` unfold to
`T.src e` and `T.tgt e`, and elements of their stabilizers can be used as letters of the factors
of the amalgam `GTree.amalgamToGroup` without a cast. -/
@[expose] def endpoint (b : Bool) : T.V := cond b (T.tgt e) (T.src e)

@[simp] theorem endpoint_false : T.endpoint e false = T.src e := (rfl)

@[simp] theorem endpoint_true : T.endpoint e true = T.tgt e := (rfl)

/-- The stabilizer of a dart fixes both of its endpoints. -/
theorem stabilizer_dart_le_stabilizer_endpoint (b : Bool) :
    stabilizer G e ≤ stabilizer G (T.endpoint e b) := by
  cases b
  exacts [T.stabilizer_dart_le_stabilizer_src e, T.stabilizer_dart_le_stabilizer_tgt e]

/-- The inclusion of the stabilizer of a dart `e` into the stabilizer of an endpoint of `e`. These
are the two homomorphisms amalgamated in `GTree.amalgamToGroup`. -/
def stabilizerInclusion (b : Bool) : stabilizer G e →* stabilizer G (T.endpoint e b) :=
  Subgroup.inclusion (T.stabilizer_dart_le_stabilizer_endpoint e b)

@[simp] theorem coe_stabilizerInclusion (b : Bool) (g : stabilizer G e) :
    (T.stabilizerInclusion e b g : G) = g :=
  (rfl)

theorem stabilizerInclusion_injective (b : Bool) :
    Function.Injective (T.stabilizerInclusion e b) :=
  Subgroup.inclusion_injective _

/-- An element of the stabilizer of an endpoint of `e` comes from the stabilizer of `e` exactly
when it fixes `e`. -/
theorem mem_range_stabilizerInclusion_iff {b : Bool} {g : stabilizer G (T.endpoint e b)} :
    g ∈ (T.stabilizerInclusion e b).range ↔ (g : G) ∈ stabilizer G e := by
  rw [stabilizerInclusion, Subgroup.inclusion_range, Subgroup.mem_subgroupOf]

/-- The homomorphism `G_P ∗_{G_e} G_Q → G` from the amalgamated product of the stabilizers of the
endpoints `P = src e` and `Q = tgt e` of a dart `e` over the stabilizer of `e`, which includes
each factor into `G`. It is injective (`GTree.amalgamToGroup_injective`), and bijective when the
edge of `e` is a fundamental domain (`GTree.amalgamToGroup_surjective`). -/
def amalgamToGroup : Monoid.PushoutI (T.stabilizerInclusion e) →* G :=
  Monoid.PushoutI.lift (fun b => (stabilizer G (T.endpoint e b)).subtype) (stabilizer G e).subtype
    fun b => Subgroup.subtype_comp_inclusion (T.stabilizer_dart_le_stabilizer_endpoint e b)

@[simp] theorem amalgamToGroup_of (b : Bool) (g : stabilizer G (T.endpoint e b)) :
    T.amalgamToGroup e (Monoid.PushoutI.of b g) = g :=
  Monoid.PushoutI.lift_of ..

@[simp] theorem amalgamToGroup_base (g : stabilizer G e) :
    T.amalgamToGroup e (Monoid.PushoutI.base (T.stabilizerInclusion e) g) = g :=
  Monoid.PushoutI.lift_base ..

/-! ### Injectivity -/

/-- The dart of the edge of `e` ending at `T.endpoint e b`: `e` itself for `b = true` and its
reverse for `b = false`. -/
private def toward (b : Bool) : T.E := cond b e (T.rev e)

private theorem src_toward (b : Bool) : T.src (T.toward e b) = T.endpoint e (!b) := by
  cases b <;> simp [toward]

private theorem tgt_toward (b : Bool) : T.tgt (T.toward e b) = T.endpoint e b := by
  cases b <;> simp [toward]

private theorem rev_toward (b : Bool) : T.rev (T.toward e b) = T.toward e (!b) := by
  cases b <;> simp [toward]

private theorem stabilizer_toward (b : Bool) : stabilizer G (T.toward e b) = stabilizer G e := by
  cases b <;> simp [toward]

/-- The endpoints of a dart are at distance at most one. -/
private theorem dist_endpoint_le_one (a b : Bool) : T.dist (T.endpoint e a) (T.endpoint e b) ≤ 1 :=
  by
  cases a <;> cases b
  · exact (T.dist_eq_zero_iff ⟨.nil⟩).2 rfl ▸ zero_le_one
  · exact T.dist_src_tgt_le_one e
  · exact T.dist_comm _ _ ▸ T.dist_src_tgt_le_one e
  · exact (T.dist_eq_zero_iff ⟨.nil⟩).2 rfl ▸ zero_le_one

/-- The one-dart path from the endpoint `T.endpoint e i` of `e` along the translate by an element
`g` fixing that endpoint of the dart of the edge of `e` issuing from it. -/
private def letterHom (i : Bool) (g : stabilizer G (T.endpoint e i)) :
    Quiver.Hom (T.endpoint e i) ((g : G) • T.endpoint e (!i)) :=
  ⟨(g : G) • T.toward e (!i),
    by rw [src_smul, src_toward, Bool.not_not, mem_stabilizer_iff.mp g.property],
    by rw [tgt_smul, tgt_toward]⟩

/-- A reduced word `g₀, g₁, …, gₙ` of the amalgam, with `g₀` in the stabilizer of
`T.endpoint e i`, traces a reduced path of length `n + 1` in `T` from `T.endpoint e i` to a
translate of an endpoint of `e` by `g₀ g₁ ⋯ gₙ`, starting with the dart `g₀ • toward (!i)`. Only
the letters after the first one need to avoid the stabilizer of `e`. -/
private theorem exists_isReduced_path (L : List (Σ b, stabilizer G (T.endpoint e b))) :
    ∀ (i : Bool) (g : stabilizer G (T.endpoint e i)),
      (⟨i, g⟩ :: L).IsChain (fun l l' => l.1 ≠ l'.1) → (∀ l ∈ L, (l.2 : G) ∉ stabilizer G e) →
      ∃ (j : Bool) (v : T.V) (p : T.Path (T.endpoint e i) v),
        v = ((⟨i, g⟩ :: L).map fun l => (l.2 : G)).prod • T.endpoint e j ∧
        Path.IsReduced T.toSerreGraph p ∧ p.length = L.length + 1 ∧
        (Path.darts T.toSerreGraph p).head? = some ((g : G) • T.toward e (!i)) := by
  induction L with
  | nil =>
    intro i g _ _
    exact ⟨!i, _, (T.letterHom e i g).toPath, by simp, Path.isReduced_toPath _ _, rfl, by
      simp [letterHom]⟩
  | cons l L ih =>
    rintro i g hc hred
    obtain ⟨i', g'⟩ := l
    obtain ⟨hii', hc⟩ := List.isChain_cons_cons.mp hc
    obtain rfl : i' = !i := by cases i <;> cases i' <;> simp_all
    obtain ⟨j, v, p, rfl, hp, hlen, hhead⟩ :=
      ih (!i) g' hc fun l hl => hred l (List.mem_cons_of_mem _ hl)
    have hg' : (g' : G) ∉ stabilizer G e := hred _ List.mem_cons_self
    refine ⟨j, _, (T.letterHom e i g).toPath.comp (smulPath (g : G) p), ?_, ?_, ?_, ?_⟩
    · simp [mul_smul]
    · refine (Path.isReduced_comp_iff _ _ _).2 ⟨Path.isReduced_toPath _ _,
        (isReduced_smulPath _ _).2 hp, ?_⟩
      -- The second dart `g g' • toward i` would reverse the first `g • toward (!i)` only if `g'`
      -- fixed `toward i`, that is `e`.
      simp only [Path.darts_toPath, List.getLast?_singleton, Option.mem_def, Option.some.injEq,
        darts_smulPath, List.head?_map, hhead, Option.map_some, forall_eq', letterHom, rev_smul,
        rev_toward, Bool.not_not, ne_eq, smul_left_cancel_iff]
      rwa [← mem_stabilizer_iff, stabilizer_toward]
    · simp [Quiver.Path.length_comp, hlen]
      omega
    · simp [letterHom]

/-- The homomorphism `G_P ∗_{G_e} G_Q → G` is injective: the subgroup of `G` generated by the
stabilizers of the endpoints of a dart `e` is their amalgamated product over the stabilizer of
`e`. -/
theorem amalgamToGroup_injective : Function.Injective (T.amalgamToGroup e) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  obtain ⟨h, w, hw, rfl⟩ := Monoid.PushoutI.exists_eq_base_mul_ofCoprodI_prod z
  have hprod : T.amalgamToGroup e (Monoid.PushoutI.ofCoprodI w.prod) =
      (w.toList.map fun l => (l.2 : G)).prod := by
    simp [Monoid.CoprodI.Word.prod, map_list_prod, Function.comp_def]
  rw [map_mul, amalgamToGroup_base, hprod] at hz
  have hred : ∀ l ∈ w.toList, (l.2 : G) ∉ stabilizer G e := fun l hl =>
    (T.mem_range_stabilizerInclusion_iff e).not.mp (hw l hl)
  have hchain := w.chain_ne
  cases hL : w.toList with
  | nil =>
    rw [hL, List.map_nil, List.prod_nil, mul_one, OneMemClass.coe_eq_one] at hz
    simp [Monoid.CoprodI.Word.prod, hL, hz]
  | cons l L =>
    exfalso
    rw [hL] at hz hred hchain
    -- The product of the word is `h⁻¹`, which fixes `e` and hence both of its endpoints.
    have hx : ((l :: L).map fun l => (l.2 : G)).prod ∈ stabilizer G e := by
      rw [eq_inv_of_mul_eq_one_right hz]
      exact inv_mem h.property
    obtain ⟨j, v, p, hv, hp, hlen, -⟩ :=
      T.exists_isReduced_path e L l.1 l.2 hchain fun l' hl' => hred l' (List.mem_cons_of_mem _ hl')
    rw [mem_stabilizer_iff.mp (T.stabilizer_dart_le_stabilizer_endpoint e j hx)] at hv
    subst hv
    -- A reduced path in a tree realizes the distance between its endpoints, which is at most one.
    have hdist := T.isAcyclic.dist_eq_length hp
    have hle := T.dist_endpoint_le_one e l.1 j
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hred l List.mem_cons_self (by simpa using hx)

/-! ### Surjectivity -/

/-- The homomorphism `G_P ∗_{G_e} G_Q → G` is surjective when the stabilizer of each endpoint of
`e` acts transitively on the darts issuing from it. -/
theorem amalgamToGroup_surjective
    (hsrc : ∀ d : T.E, T.src d = T.src e → ∃ g ∈ stabilizer G (T.src e), g • e = d)
    (htgt : ∀ d : T.E, T.src d = T.tgt e → ∃ g ∈ stabilizer G (T.tgt e), g • T.rev e = d) :
    Function.Surjective (T.amalgamToGroup e) := by
  have hstab : ∀ b, stabilizer G (T.endpoint e b) ≤ (T.amalgamToGroup e).range :=
    fun b g hg => ⟨Monoid.PushoutI.of b ⟨g, hg⟩, by simp⟩
  -- Every vertex is a translate of an endpoint of `e` by an element of the image.
  have hV : ∀ v : T.V, ∃ h ∈ (T.amalgamToGroup e).range, ∃ b, h • T.endpoint e b = v := by
    intro v
    obtain ⟨p⟩ := T.nonempty_path (T.src e) v
    induction p with
    | nil => exact ⟨1, one_mem _, false, one_smul _ _⟩
    | cons _ f ih =>
      obtain ⟨h, hh, b, hb⟩ := ih
      obtain ⟨d, hd, rfl⟩ := f
      have hsd : T.src (h⁻¹ • d) = T.endpoint e b := by rw [src_smul, hd, ← hb, inv_smul_smul]
      cases b
      · obtain ⟨k, hk, hkd⟩ := hsrc _ hsd
        refine ⟨h * k, mul_mem hh (hstab false hk), true, ?_⟩
        rw [endpoint_true, mul_smul, ← tgt_smul, hkd, tgt_smul, smul_inv_smul]
      · obtain ⟨k, hk, hkd⟩ := htgt _ hsd
        refine ⟨h * k, mul_mem hh (hstab true hk), false, ?_⟩
        rw [endpoint_false, mul_smul, ← tgt_rev, ← tgt_smul, hkd, tgt_smul, smul_inv_smul]
  intro g
  obtain ⟨h, hh, b, hb⟩ := hV (g • T.src e)
  cases b
  · -- `g • P = h • P`, so `g ∈ h G_P`.
    have hg : h⁻¹ * g ∈ stabilizer G (T.endpoint e false) := by
      rw [mem_stabilizer_iff, mul_smul, endpoint_false, ← hb, inv_smul_smul, endpoint_false]
    simpa using mul_mem hh (hstab false hg)
  · -- `g • P = h • Q` is impossible: `(h⁻¹ g) • e` would issue from `Q`, giving an inversion.
    exfalso
    obtain ⟨k, -, hk⟩ := htgt ((h⁻¹ * g) • e) (by rw [src_smul, mul_smul, ← hb, inv_smul_smul,
      endpoint_true])
    refine T.smul_ne_rev ((h⁻¹ * g)⁻¹ * k) (T.rev e) ?_
    rw [mul_smul, hk, inv_smul_smul, T.rev_rev]

/-- The homomorphism `G_P ∗_{G_e} G_Q → G` is bijective when the stabilizer of each endpoint of
`e` acts transitively on the darts issuing from it. -/
theorem amalgamToGroup_bijective
    (hsrc : ∀ d : T.E, T.src d = T.src e → ∃ g ∈ stabilizer G (T.src e), g • e = d)
    (htgt : ∀ d : T.E, T.src d = T.tgt e → ∃ g ∈ stabilizer G (T.tgt e), g • T.rev e = d) :
    Function.Bijective (T.amalgamToGroup e) :=
  ⟨T.amalgamToGroup_injective e, T.amalgamToGroup_surjective e hsrc htgt⟩

/-- **Serre's theorem.** If the stabilizer of each endpoint of a dart `e` of a `G`-tree acts
transitively on the darts issuing from it, so that the edge of `e` is a fundamental domain for the
action, then `G` is the amalgamated product `G_P ∗_{G_e} G_Q` of the stabilizers of the endpoints
`P` and `Q` of `e` over the stabilizer of `e`. -/
noncomputable def amalgamEquiv
    (hsrc : ∀ d : T.E, T.src d = T.src e → ∃ g ∈ stabilizer G (T.src e), g • e = d)
    (htgt : ∀ d : T.E, T.src d = T.tgt e → ∃ g ∈ stabilizer G (T.tgt e), g • T.rev e = d) :
    Monoid.PushoutI (T.stabilizerInclusion e) ≃* G :=
  MulEquiv.ofBijective (T.amalgamToGroup e) (T.amalgamToGroup_bijective e hsrc htgt)

@[simp] theorem coe_amalgamEquiv
    (hsrc : ∀ d : T.E, T.src d = T.src e → ∃ g ∈ stabilizer G (T.src e), g • e = d)
    (htgt : ∀ d : T.E, T.src d = T.tgt e → ∃ g ∈ stabilizer G (T.tgt e), g • T.rev e = d) :
    ⇑(T.amalgamEquiv e hsrc htgt) = T.amalgamToGroup e :=
  (rfl)

end GTree

end TauCeti
