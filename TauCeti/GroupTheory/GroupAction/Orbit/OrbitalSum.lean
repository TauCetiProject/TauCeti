/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Blocks
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Normalizer

/-!
# Sums over the orbits of a subgroup, and orbital sums of a kernel

Let `G` act on `X`, let `H` be a subgroup and let `κ : X → X → ℝ≥0∞` be an `H`-invariant kernel,
`κ (h x) (h y) = κ x y`. For a point `x₀` and an element `m` normalizing `H`, this file compares the
two sums

* `∑' x : orbit H x₀, κ x₀ (m • x)`, a discrete constant term, and
* `∑' x : orbit H x₀, κ x (m • x)`, a discrete orbital integral.

For `X = G ⧸ K` and `κ (g K) (h K) = f (g⁻¹ h)` they are `∑ f(m n)` and `∑ f(n⁻¹ m n)`, over `n` in
`H` modulo `H ∩ K`. The comparison is motivated by Haar integrals. If `H` is a unimodular locally
compact group and `H ∩ K` is compact and open in it, then up to a common constant the two sums are
the integrals of `f(m n)` and of `f(n⁻¹ m n)` over `H`. If moreover `n ↦ m⁻¹ n⁻¹ m n` is a bijection
of `H` that multiplies the Haar measure of sets by `c`, then the integral of `f(m n)` is `c` times
that of `f(n⁻¹ m n)`. The main result is one step of the proof of such a statement by induction on a
filtration of `H`, and it uses neither a measure nor a topology on `G`.

## Main results

* `MulAction.tsum_orbit_smul`: translating an orbit sum by an element of the normalizer.
* `MulAction.tsum_smul_of_smul_mem_iff`: the sum of a function that is invariant under a group `T`,
  over a set `s` that meets every `T`-orbit, does not change under translation by an element that
  normalizes both `T` and a subgroup `T₀`. Here `T₀ ∩ T` is normal in `T`, and for every `x ∈ s` and
  `g ∈ T` the point `g • x` is in `s` if and only if `g ∈ T₀`.
* `MulAction.tsum_kernel_smul_eq_mul_tsum_kernel_self_smul_of_mem_normalizer`: passing from a
  normal subgroup `V` of `H` to `H`, when `H ⧸ V` is the image of an additive group `Q`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over p-adic fields*,
  Publ. Math. IHÉS 18 (1963), for the comparison of the two integrals.
* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §4.2.
-/

public section

open MulAction
open scoped ENNReal Pointwise

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

section Translate

variable {M : Type*} [AddCommMonoid M] [TopologicalSpace M]

/-- For `g` normalizing `H`, translating a sum over the `H`-orbit of `x` by `g` gives the sum over
the `H`-orbit of `g • x`. -/
theorem tsum_orbit_smul {H : Subgroup G} {g : G} (hg : g ∈ Subgroup.normalizer (H : Set G))
    (F : X → M) (x : X) :
    ∑' y : orbit H x, F (g • (y : X)) = ∑' y : orbit H (g • x), F y := by
  rw [← H.image_smul_orbit_of_mem_normalizer hg x,
    tsum_image F (MulAction.injective g).injOn]

/-- In the situation of `MulAction.tsum_smul_of_smul_mem_iff`, there is for each `T`-orbit an
`l ∈ T` such that `x ↦ l • w • x` maps the points of `s` in this orbit into `s`. -/
private theorem exists_forall_smul_smul_mem {T T₀ : Subgroup G} [hn : (T₀.subgroupOf T).Normal]
    {s : Set X} (hex : ∀ x : X, ∃ g ∈ T, g • x ∈ s)
    (hs : ∀ x ∈ s, ∀ g ∈ T, g • x ∈ s ↔ g ∈ T₀) {w : G}
    (hw : w ∈ Subgroup.normalizer (T : Set G)) (hw₀ : w ∈ Subgroup.normalizer (T₀ : Set G))
    (q : orbitRel.Quotient T X) :
    ∃ l ∈ T, ∀ x ∈ s, Quotient.mk (orbitRel T X) x = q → l • w • x ∈ s := by
  rw [Subgroup.mem_normalizer_iff] at hw hw₀
  induction q using Quotient.inductionOn with | _ x
  obtain ⟨g, hg, hx⟩ := hex x
  obtain ⟨l, hl, hlx⟩ := hex (w • g • x)
  refine ⟨l, hl, fun y hy hyx ↦ ?_⟩
  obtain ⟨⟨h, hh⟩, rfl⟩ := orbitRel_apply.1 (Quotient.eq.1 hyx)
  have hmem : h * g⁻¹ ∈ T := mul_mem hh (inv_mem hg)
  have h₀ : h * g⁻¹ ∈ T₀ := (hs _ hx _ hmem).1 (by simpa [mul_smul, Subgroup.smul_def] using hy)
  have hmem' := (hw _).1 hmem
  have h₀' : l * (w * (h * g⁻¹) * w⁻¹) * l⁻¹ ∈ T₀ := by
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using
      hn.conj_mem ⟨_, hmem'⟩ (Subgroup.mem_subgroupOf.2 ((hw₀ _).1 h₀)) ⟨l, hl⟩
  convert (hs _ hlx _ (mul_mem (mul_mem hl hmem') (inv_mem hl))).2 h₀' using 1
  simp [mul_smul, Subgroup.smul_def]

/-- Let `T` be a group acting on `X` and `s` a set that meets every `T`-orbit, such that an element
of `T` that maps one point of `s` into `s` maps every point of `s` into `s`. Suppose that the group
of these elements, the intersection of `T` with a subgroup `T₀`, is normal in `T`. If `w` normalizes
`T` and `T₀`, then translating a `T`-invariant function by `w` does not change its sum over `s`. For
`T₀ = ⊥` the set `s` has exactly one point in each `T`-orbit. -/
theorem tsum_smul_of_smul_mem_iff {T T₀ : Subgroup G} [hn : (T₀.subgroupOf T).Normal]
    {s : Set X} (hex : ∀ x : X, ∃ g ∈ T, g • x ∈ s)
    (hs : ∀ x ∈ s, ∀ g ∈ T, g • x ∈ s ↔ g ∈ T₀) {w : G}
    (hw : w ∈ Subgroup.normalizer (T : Set G)) (hw₀ : w ∈ Subgroup.normalizer (T₀ : Set G))
    {φ : X → M} (hφ : ∀ g ∈ T, ∀ x : X, φ (g • x) = φ x) :
    ∑' x : s, φ (w • (x : X)) = ∑' x : s, φ x := by
  choose l hlT hls using exists_forall_smul_smul_mem hex hs hw hw₀
  have hq {g : G} (hg : g ∈ T) (x : X) :
      Quotient.mk (orbitRel T X) (g • x) = Quotient.mk (orbitRel T X) x :=
    Quotient.sound (mem_orbit x (⟨g, hg⟩ : T))
  let Ψ (x : s) : s := ⟨l (Quotient.mk _ (x : X)) • w • (x : X), hls _ x x.property rfl⟩
  have hΨ : Function.Bijective Ψ := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have h : l (Quotient.mk _ (x : X)) • w • (x : X) = l (Quotient.mk _ (y : X)) • w • (y : X) :=
        congrArg Subtype.val hxy
      have hcl : Quotient.mk (orbitRel T X) (x : X) = Quotient.mk (orbitRel T X) (y : X) := by
        refine (TauCeti.MulAction.normalizerOrbitRelQuotientEquiv T ⟨w, hw⟩).injective ?_
        rw [TauCeti.MulAction.normalizerOrbitRelQuotientEquiv_apply,
          TauCeti.MulAction.normalizerOrbitRelQuotientEquiv_apply]
        exact (hq (hlT _) _).symm.trans ((congrArg _ h).trans (hq (hlT _) _))
      rw [hcl] at h
      exact Subtype.ext (MulAction.injective _ (MulAction.injective _ h))
    · obtain ⟨g, hg, hgy⟩ := hex (w⁻¹ • y)
      set L := l (Quotient.mk _ (g • w⁻¹ • y))
      have hwg : w * g * w⁻¹ ∈ T := (Subgroup.mem_normalizer_iff.1 hw g).1 hg
      have hk : w * g * w⁻¹ * L ∈ T := mul_mem hwg (hlT _)
      have hLk : L * (w * g * w⁻¹) ∈ T₀ :=
        (hs y hy _ (mul_mem (hlT _) hwg)).1 (by simpa [mul_smul] using hls _ _ hgy rfl)
      have hk₀ : w * g * w⁻¹ * L ∈ T₀ := by
        convert Subgroup.mem_subgroupOf.1 (hn.conj_mem ⟨_, mul_mem (hlT _) hwg⟩
          (Subgroup.mem_subgroupOf.2 hLk) ⟨L⁻¹, inv_mem (hlT _)⟩) using 1
        simp [L, mul_assoc]
      have hk' : w⁻¹ * (w * g * w⁻¹ * L)⁻¹ * w ∈ T :=
        (Subgroup.mem_normalizer_iff''.1 hw _).1 (inv_mem hk)
      have hk₀' : w⁻¹ * (w * g * w⁻¹ * L)⁻¹ * w ∈ T₀ :=
        (Subgroup.mem_normalizer_iff''.1 hw₀ _).1 (inv_mem hk₀)
      refine ⟨⟨_, (hs _ hgy _ hk').2 hk₀'⟩, Subtype.ext ?_⟩
      refine (congrArg (· • _) (congrArg l (hq hk' _))).trans ?_
      simp [L, mul_smul]
  refine Eq.trans (tsum_congr fun x ↦ ?_) ((Equiv.ofBijective Ψ hΨ).tsum_eq fun x ↦ φ x)
  exact (hφ _ (hlT _) _).symm

end Translate

section Step

variable {Q : Type*} [AddGroup Q] {Q₀ : AddSubgroup Q} {V H : Subgroup G} {x₀ : X}
  {s : Multiplicative Q →* G}

/-- Let `H = s(Q) V`, with `s(Q)` normalizing `V`, and let `Q₀` be the subgroup of those `q` for
which `s(q)` keeps `x₀` in its `V`-orbit. Then the sum of `F` over the `H`-orbit of `x₀` is the sum
over `q ∈ Q ⧸ Q₀` of the sums of `F (s(q) • y)` over `y` in its `V`-orbit, because the `H`-orbit is
the disjoint union of the translates by `s(q)` of the `V`-orbit. -/
theorem tsum_orbit_eq_tsum_quotient_tsum_orbit {M : Type*} [AddCommMonoid M] [CompleteLattice M]
    [CanonicallyOrderedAdd M] [TopologicalSpace M] [SupConvergenceClass M] [ContinuousAdd M]
    [T3Space M]
    (hH : ∀ g, g ∈ H ↔ ∃ q, ∃ v ∈ V, g = s (.ofAdd q) * v)
    (hV : ∀ q, s (.ofAdd q) ∈ Subgroup.normalizer (V : Set G))
    (hQ : ∀ q, s (.ofAdd q) • x₀ ∈ orbit V x₀ ↔ q ∈ Q₀) (F : X → M) :
    ∑' x : orbit H x₀, F x = ∑' q : Q ⧸ Q₀, ∑' y : orbit V x₀, F (s (.ofAdd q.out) • (y : X)) := by
  -- `Q` acts on `X` through `s`; `hvadd` unfolds this action, through the type tags
  let _ : AddAction Q X := AddAction.compHom X (MonoidHom.toAdditiveRight s)
  have hvadd (q : Q) (x : X) : q +ᵥ x = s (.ofAdd q) • x := rfl
  have horb (q : Q) : q +ᵥ orbit V x₀ = orbit V (s (.ofAdd q) • x₀) := by
    rw [← Set.image_vadd, Set.image_congr fun x _ ↦ hvadd q x]
    exact V.image_smul_orbit_of_mem_normalizer (hV q) x₀
  have hset : orbit H x₀ = ⋃ q : Q ⧸ Q₀, q.out +ᵥ orbit V x₀ := by
    rw [QuotientAddGroup.iUnion_out_vadd_eq fun q hq ↦
      (horb q).trans (orbit_eq_iff.2 ((hQ q).2 hq))]
    ext x
    simp only [Set.mem_iUnion, horb, ← V.image_smul_orbit_of_mem_normalizer (hV _) x₀]
    constructor
    · rintro ⟨⟨h, hh⟩, rfl⟩
      obtain ⟨q, v, hv, rfl⟩ := (hH h).1 hh
      exact ⟨q, v • x₀, ⟨⟨v, hv⟩, rfl⟩, by simp [mul_smul, Subgroup.smul_def]⟩
    · rintro ⟨q, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨⟨s (.ofAdd q) * v, (hH _).2 ⟨_, v, v.property, rfl⟩⟩,
        by simp [mul_smul, Subgroup.smul_def]⟩
  have hdisj := QuotientAddGroup.pairwise_disjoint_out_vadd (H := Q₀) (V := orbit V x₀)
    fun q hq ↦ horb q ▸ (orbit.eq_or_disjoint _ _).resolve_left
      fun h ↦ hq ((hQ q).1 (orbit_eq_iff.1 h))
  rw [hset]
  refine (tsum_iUnion fun _ _ _ _ h ↦ hdisj h).trans (tsum_congr fun q ↦ ?_)
  rw [horb, tsum_orbit_smul (hV _) F x₀]

/-- **Comparing a constant term with an orbital sum, one step at a time.** Let `H = s(Q) V` as in
`MulAction.tsum_orbit_eq_tsum_quotient_tsum_orbit`, and suppose that `s(q)⁻¹ m s(q)` is
`m s(φ(q))` up to `V`. If summing over `Q ⧸ Q₀` a function of `φ(q)` rather than of `q` costs a
factor `c`, and the comparison for `V` holds with the factor `c'` at each conjugate of `m` by
`s(Q)`, then the comparison for `H` holds at `m` with the factor `c * c'`. The kernel `κ` only has
to be invariant under `s(Q)`. -/
theorem tsum_kernel_smul_eq_mul_tsum_kernel_self_smul_of_mem_normalizer {κ : X → X → ℝ≥0∞}
    (hκ : ∀ q x y, κ (s (.ofAdd q) • x) (s (.ofAdd q) • y) = κ x y)
    (hH : ∀ g, g ∈ H ↔ ∃ q, ∃ v ∈ V, g = s (.ofAdd q) * v)
    (hV : ∀ q, s (.ofAdd q) ∈ Subgroup.normalizer (V : Set G))
    (hQ : ∀ q, s (.ofAdd q) • x₀ ∈ orbit V x₀ ↔ q ∈ Q₀)
    {m : G} {φ : Q → Q}
    (hφ : ∀ q, ∃ v ∈ V, (s (.ofAdd q))⁻¹ * m * s (.ofAdd q) = m * s (.ofAdd (φ q)) * v)
    {c c' : ℝ≥0∞}
    (hc : ∀ f : Q → ℝ≥0∞, (∀ q, ∀ k ∈ Q₀, f (q + k) = f q) →
      (∀ q, ∀ k ∈ Q₀, f (φ (q + k)) = f (φ q)) →
        ∑' q : Q ⧸ Q₀, f q.out = c * ∑' q : Q ⧸ Q₀, f (φ q.out))
    (hc' : ∀ q, ∑' y : orbit V x₀, κ x₀ (((s (.ofAdd q))⁻¹ * m * s (.ofAdd q)) • (y : X)) =
      c' * ∑' y : orbit V x₀, κ y (((s (.ofAdd q))⁻¹ * m * s (.ofAdd q)) • (y : X))) :
    ∑' x : orbit H x₀, κ x₀ (m • (x : X)) =
      c * c' * ∑' x : orbit H x₀, κ x (m • (x : X)) := by
  -- the sum over the orbit of `V`, as a function on `G`
  let f : G → ℝ≥0∞ := fun g ↦ ∑' y : orbit V x₀, κ x₀ (g • (y : X))
  have hright (g n : G) (hn : n ∈ Subgroup.normalizer (V : Set G)) (hx : n • x₀ ∈ orbit V x₀) :
      f (g * n) = f g := by
    simp only [f, mul_smul]
    rw [tsum_orbit_smul hn (fun x ↦ κ x₀ (g • x)), orbit_eq_iff.2 hx]
  have hrightV (g v : G) (hv : v ∈ V) : f (g * v) = f g :=
    hright g v (V.le_normalizer hv) ⟨⟨v, hv⟩, rfl⟩
  have hrightQ (g : G) (k : Q) (hk : k ∈ Q₀) : f (g * s (.ofAdd k)) = f g :=
    hright g _ (hV k) ((hQ k).2 hk)
  have hconj (q : Q) : f (m * s (.ofAdd (φ q))) = f ((s (.ofAdd q))⁻¹ * m * s (.ofAdd q)) := by
    obtain ⟨v, hv, h⟩ := hφ q
    rw [h, hrightV _ v hv]
  have hf (q : Q) : f ((s (.ofAdd q))⁻¹ * m * s (.ofAdd q)) =
      c' * ∑' y : orbit V x₀, κ (s (.ofAdd q) • (y : X)) ((m * s (.ofAdd q)) • (y : X)) := by
    refine (hc' q).trans (congrArg _ (tsum_congr fun y ↦ ?_))
    rw [← hκ q, smul_smul, ← mul_assoc, mul_inv_cancel_left]
  rw [tsum_orbit_eq_tsum_quotient_tsum_orbit hH hV hQ fun x ↦ κ x₀ (m • x),
    tsum_orbit_eq_tsum_quotient_tsum_orbit hH hV hQ fun x ↦ κ x (m • x)]
  calc
    _ = ∑' q : Q ⧸ Q₀, f (m * s (.ofAdd q.out)) := by simp only [f, mul_smul]
    _ = c * ∑' q : Q ⧸ Q₀, f (m * s (.ofAdd (φ q.out))) :=
      hc (fun q ↦ f (m * s (.ofAdd q)))
        (fun q k hk ↦ by rw [ofAdd_add, map_mul, ← mul_assoc, hrightQ _ _ hk])
        fun q k hk ↦ by
          rw [hconj, hconj, hf, hf, ofAdd_add, map_mul]
          simp only [mul_smul]
          rw [tsum_orbit_smul (hV k) fun x ↦ κ (s (.ofAdd q) • x) (m • s (.ofAdd q) • x),
            orbit_eq_iff.2 ((hQ k).2 hk)]
    _ = c * ∑' q : Q ⧸ Q₀, c' * ∑' y : orbit V x₀,
          κ (s (.ofAdd q.out) • (y : X)) (m • s (.ofAdd q.out) • (y : X)) := by
      congr 2 with q
      rw [hconj, hf]
      simp only [mul_smul]
    _ = _ := by rw [ENNReal.tsum_mul_left, mul_assoc]

end Step

end MulAction
