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

Take `X = G ⧸ K` and `κ (g K) (h K) = f (g⁻¹ h)`, for a function `f` on `G` that is left and right
invariant under `K`, and let `x₀ = K` be the identity coset. In this case the two sums are
`∑ f(m n)` and `∑ f(n⁻¹ m n)`, over `n` in `H` modulo `H ∩ K`, and the comparison is motivated by
Haar integrals. If `H` is a unimodular locally compact group and `H ∩ K` is compact and open in it,
then up to a common constant these two sums are the integrals of `f(m n)` and of `f(n⁻¹ m n)` over
`H`. If moreover `n ↦ m⁻¹ n⁻¹ m n` is a bijection of `H` that multiplies the Haar measure of sets by
`c`, then the integral of `f(m n)` is `c` times that of `f(n⁻¹ m n)`. The main result is one step of
the proof of such a statement by induction on a filtration of `H`, and it uses neither a measure nor
a topology on `G`.

## Main results

* `MulAction.tsum_orbit_smul`: translating an orbit sum by an element of the normalizer.
* `MulAction.tsum_smul_of_smul_mem_iff`: the sum of a function that is invariant under a group `T`,
  over a set `s` that meets every `T`-orbit, does not change under translation by an element that
  normalizes both `T` and a subgroup `T₀`. Here `T₀ ∩ T` is normal in `T`, and for every `x ∈ s` and
  `g ∈ T` the point `g • x` is in `s` if and only if `g ∈ T₀`.
* `MulAction.tsum_kernel_smul_eq_mul_tsum_kernel_self_smul_of_mem_normalizer`: passing from a
  normal subgroup `V` of `H` to `H`, when `H = s(Q) V` for a map `s` on an additive group `Q` that
  is additive up to `V`, and `s(q)⁻¹ m s(q)` is `m s(φ(q))` up to `V` for a map `φ : Q → Q`. The
  comparison for `V` at the conjugates of `m` by `s(Q)`, and the factor by which `φ` scales sums
  over `Q ⧸ Q₀`, are hypotheses. Here `Q₀` consists of the `q` for which `s(q)` keeps `x₀` in its
  `V`-orbit.
* `MulAction.tsum_kernel_smul_eq_mul_tsum_kernel_self_smul_of_surjective`: the same when `V` is the
  kernel of a homomorphism from `H` onto a commutative group.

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
  choose l hlT hls using exists_forall_smul_smul_mem_of_mem_normalizer hex hs hw hw₀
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
      have hk₀ : w * g * w⁻¹ * L ∈ T₀ := Subgroup.mem_subgroupOf.1 <|
        hn.mem_comm (a := ⟨L, hlT _⟩) (b := ⟨_, hwg⟩) (Subgroup.mem_subgroupOf.2 hLk)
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

variable {Q : Type*} [AddGroup Q] {Q₀ : AddSubgroup Q} {V H : Subgroup G} {x₀ : X} {s : Q → G}

/-- Two points `s(a) • x₀` and `s(b) • x₀` lie in the same `V`-orbit exactly when `a` and `b` lie in
the same coset of `Q₀`, for a map `s` that is additive up to `V`. -/
private theorem orbit_smul_eq_orbit_smul_iff
    (hs : ∀ a b, ∃ v ∈ V, s (a + b) = s a * s b * v)
    (hV : ∀ q, s q ∈ Subgroup.normalizer (V : Set G))
    (hQ : ∀ q, s q • x₀ ∈ orbit V x₀ ↔ q ∈ Q₀) (a b : Q) :
    orbit V (s a • x₀) = orbit V (s b • x₀) ↔ -b + a ∈ Q₀ := by
  obtain ⟨v, hv, h⟩ := hs b (-b + a)
  rw [add_neg_cancel_left] at h
  have hvx : orbit V (v • x₀) = orbit V x₀ := orbit_eq_iff.2 ⟨⟨v, hv⟩, rfl⟩
  rw [h, mul_smul, mul_smul, ← V.image_smul_orbit_of_mem_normalizer (hV b),
    ← V.image_smul_orbit_of_mem_normalizer (hV (-b + a)), hvx,
    V.image_smul_orbit_of_mem_normalizer (hV (-b + a)),
    ← V.image_smul_orbit_of_mem_normalizer (hV b),
    (Set.image_injective.2 (MulAction.injective (s b))).eq_iff, orbit_eq_iff, hQ]

/-- Let `H = s(Q) V`, where `s` is additive up to `V` and `s(Q)` normalizes `V`, and let `Q₀` be the
subgroup of those `q` for which `s(q)` keeps `x₀` in its `V`-orbit. Then the sum of `F` over the
`H`-orbit of `x₀` is the sum over `q ∈ Q ⧸ Q₀` of the sums of `F (s(q) • y)` over `y` in its
`V`-orbit. -/
theorem tsum_orbit_eq_tsum_quotient_tsum_orbit {M : Type*} [AddCommMonoid M] [CompleteLattice M]
    [CanonicallyOrderedAdd M] [TopologicalSpace M] [SupConvergenceClass M] [ContinuousAdd M]
    [T3Space M]
    (hs : ∀ a b, ∃ v ∈ V, s (a + b) = s a * s b * v)
    (hH : ∀ g, g ∈ H ↔ ∃ q, ∃ v ∈ V, g = s q * v)
    (hV : ∀ q, s q ∈ Subgroup.normalizer (V : Set G))
    (hQ : ∀ q, s q • x₀ ∈ orbit V x₀ ↔ q ∈ Q₀) (F : X → M) :
    ∑' x : orbit H x₀, F x = ∑' q : Q ⧸ Q₀, ∑' y : orbit V x₀, F (s q.out • (y : X)) := by
  have horb := orbit_smul_eq_orbit_smul_iff hs hV hQ
  -- the `H`-orbit is the disjoint union of the translates by `s(q)` of the `V`-orbit
  have hset : orbit H x₀ = ⋃ q : Q ⧸ Q₀, orbit V (s q.out • x₀) := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨⟨h, hh⟩, rfl⟩
      obtain ⟨q, v, hv, rfl⟩ := (hH h).1 hh
      refine ⟨(q : Q ⧸ Q₀), ?_⟩
      rw [(horb _ q).2 (QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (q : Q ⧸ Q₀)).symm),
        ← V.image_smul_orbit_of_mem_normalizer (hV q)]
      exact ⟨v • x₀, ⟨⟨v, hv⟩, rfl⟩, by simp [mul_smul, Subgroup.smul_def]⟩
    · rintro ⟨q, hq⟩
      rw [← V.image_smul_orbit_of_mem_normalizer (hV _)] at hq
      obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hq
      exact ⟨⟨s q.out * v, (hH _).2 ⟨_, v, v.property, rfl⟩⟩,
        by simp [mul_smul, Subgroup.smul_def]⟩
  have hdisj : Pairwise fun a b : Q ⧸ Q₀ ↦
      Disjoint (orbit V (s a.out • x₀)) (orbit V (s b.out • x₀)) := fun a b hab ↦
    (orbit.eq_or_disjoint _ _).resolve_left fun h ↦ hab <| by
      rw [← QuotientAddGroup.out_eq' a, ← QuotientAddGroup.out_eq' b]
      exact (QuotientAddGroup.eq.2 ((horb _ _).1 h)).symm
  rw [hset]
  refine (tsum_iUnion fun _ _ _ _ h ↦ hdisj h).trans (tsum_congr fun q ↦ ?_)
  rw [tsum_orbit_smul (hV _) F x₀]

/-- **Comparing a constant term with an orbital sum, one step at a time.** Let `H = s(Q) V` as in
`MulAction.tsum_orbit_eq_tsum_quotient_tsum_orbit`, and suppose that `s(q)⁻¹ m s(q)` is
`m s(φ(q))` up to `V`. Suppose also that the sum over `Q ⧸ Q₀` of `f(q)` is `c` times that of
`f(φ(q))`, whenever both functions of `q` are invariant under `Q₀`. If the comparison for `V` holds
with the factor `c'` at each conjugate of `m` by `s(Q)`, then the comparison for `H` holds at `m`
with the factor `c * c'`. The kernel `κ` only has to be invariant under `s(Q)`. -/
theorem tsum_kernel_smul_eq_mul_tsum_kernel_self_smul_of_mem_normalizer {κ : X → X → ℝ≥0∞}
    (hκ : ∀ q x y, κ (s q • x) (s q • y) = κ x y)
    (hs : ∀ a b, ∃ v ∈ V, s (a + b) = s a * s b * v)
    (hH : ∀ g, g ∈ H ↔ ∃ q, ∃ v ∈ V, g = s q * v)
    (hV : ∀ q, s q ∈ Subgroup.normalizer (V : Set G))
    (hQ : ∀ q, s q • x₀ ∈ orbit V x₀ ↔ q ∈ Q₀)
    {m : G} {φ : Q → Q}
    (hφ : ∀ q, ∃ v ∈ V, (s q)⁻¹ * m * s q = m * s (φ q) * v)
    {c c' : ℝ≥0∞}
    (hc : ∀ f : Q → ℝ≥0∞, (∀ q, ∀ k ∈ Q₀, f (q + k) = f q) →
      (∀ q, ∀ k ∈ Q₀, f (φ (q + k)) = f (φ q)) →
        ∑' q : Q ⧸ Q₀, f q.out = c * ∑' q : Q ⧸ Q₀, f (φ q.out))
    (hc' : ∀ q, ∑' y : orbit V x₀, κ x₀ (((s q)⁻¹ * m * s q) • (y : X)) =
      c' * ∑' y : orbit V x₀, κ y (((s q)⁻¹ * m * s q) • (y : X))) :
    ∑' x : orbit H x₀, κ x₀ (m • (x : X)) =
      c * c' * ∑' x : orbit H x₀, κ x (m • (x : X)) := by
  -- a sum over the orbit of `V`, translated by `g`, only depends on `g` modulo `V` and `s(Q₀)`
  have hright (F : X → ℝ≥0∞) (g n : G) (hn : n ∈ Subgroup.normalizer (V : Set G))
      (hx : n • x₀ ∈ orbit V x₀) :
      ∑' y : orbit V x₀, F ((g * n) • (y : X)) = ∑' y : orbit V x₀, F (g • (y : X)) := by
    simp only [mul_smul]
    rw [tsum_orbit_smul hn (fun x ↦ F (g • x)), orbit_eq_iff.2 hx]
  have hrightV (F : X → ℝ≥0∞) (g v : G) (hv : v ∈ V) :
      ∑' y : orbit V x₀, F ((g * v) • (y : X)) = ∑' y : orbit V x₀, F (g • (y : X)) :=
    hright F g v (V.le_normalizer hv) ⟨⟨v, hv⟩, rfl⟩
  have hrightQ (F : X → ℝ≥0∞) (g : G) (q k : Q) (hk : k ∈ Q₀) :
      ∑' y : orbit V x₀, F ((g * s (q + k)) • (y : X)) =
        ∑' y : orbit V x₀, F ((g * s q) • (y : X)) := by
    obtain ⟨v, hv, h⟩ := hs q k
    rw [h, ← mul_assoc, ← mul_assoc, hrightV F _ v hv, hright F _ _ (hV k) ((hQ k).2 hk)]
  let f : G → ℝ≥0∞ := fun g ↦ ∑' y : orbit V x₀, κ x₀ (g • (y : X))
  have hconj (q : Q) : f (m * s (φ q)) =
      c' * ∑' y : orbit V x₀, κ (s q • (y : X)) (m • s q • (y : X)) := by
    obtain ⟨v, hv, h⟩ := hφ q
    rw [← show f ((s q)⁻¹ * m * s q) = f (m * s (φ q)) by rw [h]; exact hrightV _ _ v hv]
    refine (hc' q).trans (congrArg _ (tsum_congr fun y ↦ ?_))
    rw [← hκ q, smul_smul, ← mul_assoc, mul_inv_cancel_left, mul_smul]
  rw [tsum_orbit_eq_tsum_quotient_tsum_orbit hs hH hV hQ fun x ↦ κ x₀ (m • x),
    tsum_orbit_eq_tsum_quotient_tsum_orbit hs hH hV hQ fun x ↦ κ x (m • x)]
  calc
    _ = ∑' q : Q ⧸ Q₀, f (m * s q.out) := by simp only [f, mul_smul]
    _ = c * ∑' q : Q ⧸ Q₀, f (m * s (φ q.out)) :=
      hc (fun q ↦ f (m * s q)) (fun q k hk ↦ hrightQ _ m q k hk) fun q k hk ↦ by
        rw [hconj, hconj]
        simpa only [one_mul] using congrArg (c' * ·) (hrightQ (fun x ↦ κ x (m • x)) 1 q k hk)
    _ = _ := by simp only [hconj, ENNReal.tsum_mul_left, mul_assoc]

/-- **Comparing a constant term with an orbital sum, along a homomorphism.** Let `χ` be a
homomorphism from a subgroup `H` onto a commutative additive group `Q`, with kernel `V`, and let
`Q₀` be the subgroup of `Q` such that `g` in `H` keeps `x₀` in its `V`-orbit if and only if `χ(g)`
is in `Q₀`. Suppose that `χ(m⁻¹ g m) = χ(g) - φ(χ(g))` for `g` in `H`, and that the sum over `Q ⧸
Q₀` of `f(q)` is `c` times that of `f(φ(q))`, whenever both functions of `q` are invariant under
`Q₀`. If the comparison for `V` holds with the factor `c'` at each conjugate of `m` by `H`, then the
comparison for `H` holds at `m` with the factor `c * c'`. -/
theorem tsum_kernel_smul_eq_mul_tsum_kernel_self_smul_of_surjective {Q : Type*} [AddCommGroup Q]
    {Q₀ : AddSubgroup Q} {κ : X → X → ℝ≥0∞} (hκ : ∀ g ∈ H, ∀ x y, κ (g • x) (g • y) = κ x y)
    {χ : H →* Multiplicative Q} (hχ : Function.Surjective χ) (hVH : V ≤ H)
    (hV : ∀ g, χ g = 1 ↔ (g : G) ∈ V)
    (hQ : ∀ g : H, (g : G) • x₀ ∈ orbit V x₀ ↔ (χ g).toAdd ∈ Q₀) {m : G} {φ : Q → Q}
    (hm : ∀ g : H, ∃ g' : H, (g' : G) = m⁻¹ * g * m ∧
      (χ g').toAdd = (χ g).toAdd - φ (χ g).toAdd) {c c' : ℝ≥0∞}
    (hc : ∀ f : Q → ℝ≥0∞, (∀ q, ∀ k ∈ Q₀, f (q + k) = f q) →
      (∀ q, ∀ k ∈ Q₀, f (φ (q + k)) = f (φ q)) →
        ∑' q : Q ⧸ Q₀, f q.out = c * ∑' q : Q ⧸ Q₀, f (φ q.out))
    (hc' : ∀ g ∈ H, ∑' y : orbit V x₀, κ x₀ ((g⁻¹ * m * g) • (y : X)) =
      c' * ∑' y : orbit V x₀, κ y ((g⁻¹ * m * g) • (y : X))) :
    ∑' x : orbit H x₀, κ x₀ (m • (x : X)) =
      c * c' * ∑' x : orbit H x₀, κ x (m • (x : X)) := by
  choose e he using hχ
  have hconj (g x : G) (hg : g ∈ H) (hx : x ∈ V) : g * x * g⁻¹ ∈ V :=
    (hV (⟨g, hg⟩ * ⟨x, hVH hx⟩ * ⟨g, hg⟩⁻¹)).1 (by
      rw [map_mul, map_mul, (hV ⟨x, hVH hx⟩).2 hx, mul_one, map_inv, mul_inv_cancel])
  have hnorm (g : H) : (g : G) ∈ Subgroup.normalizer (V : Set G) :=
    Subgroup.mem_normalizer_iff.2 fun x ↦ ⟨hconj g x g.property, fun h ↦ by
      simpa [mul_assoc] using hconj (g : G)⁻¹ _ (inv_mem g.property) h⟩
  refine tsum_kernel_smul_eq_mul_tsum_kernel_self_smul_of_mem_normalizer
    (s := fun q ↦ (e (.ofAdd q) : G)) (fun q ↦ hκ _ (e _).property) (fun a b ↦ ?_)
    (fun g ↦ ⟨fun hg ↦ ?_, ?_⟩) (fun q ↦ hnorm _)
    (fun q ↦ (hQ _).trans (by rw [he]; rfl)) (fun q ↦ ?_) hc fun q ↦ hc' _ (e _).property
  · refine ⟨_, (hV ((e (.ofAdd a) * e (.ofAdd b))⁻¹ * e (.ofAdd (a + b)))).1 ?_,
      (mul_inv_cancel_left _ _).symm⟩
    rw [map_mul, map_inv, map_mul, he, he, he, ofAdd_add, inv_mul_cancel]
  · refine ⟨(χ ⟨g, hg⟩).toAdd, _, (hV ((e (χ ⟨g, hg⟩))⁻¹ * ⟨g, hg⟩)).1 ?_,
      (mul_inv_cancel_left _ _).symm⟩
    rw [map_mul, map_inv, he, inv_mul_cancel]
  · rintro ⟨q, x, hx, rfl⟩
    exact mul_mem (e _).property (hVH hx)
  · obtain ⟨g', hg', hχg'⟩ := hm (e (.ofAdd q))
    refine ⟨_, (hV ((e (.ofAdd (φ q)))⁻¹ * g'⁻¹ * e (.ofAdd q))).1 ?_, ?_⟩
    · rw [he, toAdd_ofAdd] at hχg'
      rw [map_mul, map_mul, map_inv, map_inv, he, he, ← ofAdd_toAdd (χ g'), hχg', ← ofAdd_neg,
        ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add, ofAdd_eq_one]
      abel
    · simp [hg', mul_assoc]

end Step

end MulAction
