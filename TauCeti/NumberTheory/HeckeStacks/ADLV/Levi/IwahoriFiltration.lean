/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.TwistedConj
import Mathlib.Tactic.Group

/-!
# Iwahori filtrations and descent of twisted conjugation to a Levi subgroup

Let `H` be the group of points of a reductive group over the completed maximal unramified extension
of a local field, let `I` be an Iwahori subgroup with its filtration `I = F 0 ≥ F 1 ≥ ⋯`, and let
`M` be a semistandard Levi subgroup, `U` and `V` the unipotent radicals of two opposite parabolic
subgroups with Levi subgroup `M`. This file isolates what the comparison of `I`-cells with
`I ∩ M`-cells uses about these groups, as a predicate on subgroups of an abstract group
(`TauCeti.ADLV.IsIwahoriFiltration`): the steps `F r` are normal in `F 0`; commutators with
`U ∩ F 0` and `V ∩ F 0` move `F r` into `F (r + 1)`; an element of `F r` is a product of elements of
`U ∩ F r`, `M ∩ F r` and `V ∩ F r` up to an element of `F (r + 1)`; and `M` normalizes `U` and `V`.

When `H` is complete, the `F r` are closed and shrink to the identity, and `M`, `U` and `V` are
closed, the approximate factorizations give exact ones
(`TauCeti.ADLV.IsIwahoriFiltration.exists_mul_mul_eq`).

The main result, `TauCeti.ADLV.IsIwahoriFiltration.exists_twistedConjugate_mem`, is about a complete
group `H` with closed `F r` that shrink to the identity, a continuous endomorphism `σ` of `H` and a
closed set `T` stable under left multiplication by `M ∩ F 0`. If Lang's theorem holds on `U ∩ F r`
and on `V ∩ F r`, for `r = 0` and for arbitrarily large `r`, and for all the endomorphisms
`x ↦ m * σ x * m⁻¹` with `m ∈ T` (`TauCeti.ADLV.LangSurjOn`), then every element of `F 0 * T` is
`σ`-conjugate by an element of `F 0` to an element of `T`.

## Main definitions

* `TauCeti.ADLV.IsIwahoriFiltration F M U V`: the filtration `F` is compatible with `M`, `U`, `V`.
* `TauCeti.ADLV.LangSurjOn σ T K`: for each `m ∈ T`, every element of `K * m` is `σ`-conjugate to
  `m` by an element of `K`.

## Main results

* `TauCeti.ADLV.LangSurjOn.of_forall_step`: Lang's theorem for a complete filtered group follows
  from its graded pieces.
* `TauCeti.ADLV.IsIwahoriFiltration.map`: the image of an Iwahori filtration under a homomorphism.
* `TauCeti.ADLV.IsIwahoriFiltration.exists_mul_mul_eq`: exact Iwahori factorization.
* `TauCeti.ADLV.IsIwahoriFiltration.exists_twistedConjugate_mem`: descent of twisted conjugation.

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. **146** (2010), 1339–1382, Theorem 2.1.2 and its proof.
* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. **48** (2015), 647–665, Theorem 3.3.1.
-/

public section

open Filter Topology MonoidHom Subgroup
open scoped Pointwise commutatorElement

namespace TauCeti.ADLV

variable {H : Type*} [Group H]

/-- A decreasing sequence `F` of subgroups of `H` is an **Iwahori filtration** with respect to the
subgroups `M`, `U` and `V` when each `F r` is normalized by `F 0`, commutators with elements of
`U ⊓ F 0` or of `V ⊓ F 0` raise the level, each `F r` is the product of its intersections with `U`,
`M` and `V` modulo `F (r + 1)`, and `M` normalizes `U` and `V`. The main example is the filtration
of an Iwahori subgroup, with `M` a semistandard Levi subgroup and `U`, `V` the unipotent radicals of
two opposite parabolic subgroups containing it. -/
structure IsIwahoriFiltration (F : ℕ → Subgroup H) (M U V : Subgroup H) : Prop where
  /-- The filtration is decreasing. -/
  antitone : Antitone F
  /-- Every step is normalized by the first one. -/
  conj_mem : ∀ r, ∀ g ∈ F 0, ∀ x ∈ F r, g * x * g⁻¹ ∈ F r
  /-- Commutators with elements of `U ⊓ F 0` raise the level. -/
  commutator_left_mem : ∀ r, ∀ u ∈ U ⊓ F 0, ∀ x ∈ F r, ⁅u, x⁆ ∈ F (r + 1)
  /-- Commutators with elements of `V ⊓ F 0` raise the level. -/
  commutator_right_mem : ∀ r, ∀ v ∈ V ⊓ F 0, ∀ x ∈ F r, ⁅v, x⁆ ∈ F (r + 1)
  /-- Every element of `F r` is a product `u * a * v` modulo `F (r + 1)`, with factors in `F r`. -/
  exists_inv_mul_mem : ∀ r, ∀ x ∈ F r, ∃ u ∈ U ⊓ F r, ∃ a ∈ M ⊓ F r, ∃ v ∈ V ⊓ F r,
    (u * a * v)⁻¹ * x ∈ F (r + 1)
  /-- The subgroup `M` normalizes `U`. -/
  le_normalizer_left : M ≤ normalizer U
  /-- The subgroup `M` normalizes `V`. -/
  le_normalizer_right : M ≤ normalizer V

/-- **Lang's theorem** on the subgroup `K`, for the twists of `σ` by the elements of `T`: for each
`m ∈ T`, every element `x * m` with `x ∈ K` is `σ`-conjugate to `m` by an element of `K`.
Equivalently, `g ↦ g * (m * σ g * m⁻¹)⁻¹` maps `K` onto a set containing `K`
(`TauCeti.ADLV.langSurjOn_iff_surjOn`). The subgroup `K` need not be stable under
`x ↦ m * σ x * m⁻¹`. -/
def LangSurjOn (σ : H →* H) (T : Set H) (K : Subgroup H) : Prop :=
  ∀ m ∈ T, ∀ x ∈ K, ∃ g ∈ K, σ.twistedConjugate (x * m) g = m

section

variable {σ : H →* H} {T : Set H} {K : Subgroup H}

/-- The definition of `LangSurjOn σ T K`, in terms of twisted conjugates. -/
theorem langSurjOn_iff :
    LangSurjOn σ T K ↔ ∀ m ∈ T, ∀ x ∈ K, ∃ g ∈ K, σ.twistedConjugate (x * m) g = m :=
  (iff_of_eq rfl)

/-- The condition `LangSurjOn σ T K` in terms of the Lang maps of the twisted endomorphisms
`x ↦ m * σ x * m⁻¹`. -/
theorem langSurjOn_iff_surjOn :
    LangSurjOn σ T K ↔ ∀ m ∈ T, Set.SurjOn (fun g ↦ g * (m * σ g * m⁻¹)⁻¹) (K : Set H) K := by
  refine langSurjOn_iff.trans <| forall₂_congr fun m _ ↦ forall₂_congr fun x _ ↦
    exists_congr fun g ↦ and_congr_right fun _ ↦ ?_
  rw [twistedConjugate_apply, ← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul,
    ← eq_mul_inv_iff_mul_eq, eq_comm]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

end

namespace LangSurjOn

variable {σ : H →* H} {T : Set H} {K : Subgroup H}

/-- The element of `K` that absorbs `x` in `x * m` carries `x * c * m` to a conjugate of `c` by an
element of `K`, times `m`, for every `c`. -/
theorem exists_twistedConjugate_mul_eq (h : LangSurjOn σ T K) {m x : H} (hm : m ∈ T)
    (hx : x ∈ K) :
    ∃ g ∈ K, ∃ z ∈ K, ∀ c, σ.twistedConjugate (x * c * m) g = z * c * z⁻¹ * m := by
  obtain ⟨g, hg, hgm⟩ := langSurjOn_iff.mp h m hm x hx
  refine ⟨g, hg, g⁻¹ * x, mul_mem (inv_mem hg) hx, fun c ↦ ?_⟩
  rw [twistedConjugate_apply, ← eq_inv_mul_iff_mul_eq] at hgm
  rw [twistedConjugate_apply, hgm]
  group

section Complete

variable [UniformSpace H] [IsLeftUniformGroup H] [CompleteSpace H] [T1Space H]
  {K : ℕ → Subgroup H}

/-- **Lang's theorem for a complete filtered group**, reduced to the graded pieces. Let `K` be a
decreasing sequence of closed subgroups of a complete Hausdorff group, shrinking to the identity,
and let `σ` be an endomorphism for which the images `σ (K k)` also shrink to the identity, for
instance a continuous one. If for every `k` and every `m ∈ T` each `x ∈ K k` can be brought into
`K (k + 1)` by an element `g` of `K k`, as `g⁻¹ * x * (m * σ g * m⁻¹)`, then Lang's theorem holds on
`K 0` for the twists of `σ` by elements of `T`. -/
theorem of_forall_step (hK : Antitone K)
    (hsmall : Tendsto (fun k ↦ (K k : Set H)) atTop (𝓝 1).smallSets)
    (hclosed : ∀ k, IsClosed (K k : Set H))
    (hσ : Tendsto (fun k ↦ σ '' K k) atTop (𝓝 1).smallSets)
    (hstep : ∀ k, ∀ m ∈ T, ∀ x ∈ K k, ∃ g ∈ K k, g⁻¹ * x * (m * σ g * m⁻¹) ∈ K (k + 1)) :
    LangSurjOn σ T (K 0) := langSurjOn_iff.mpr fun m hm x hx ↦ by
  refine exists_twistedConjugate_mem_of_forall_step hK hsmall hclosed hσ
    (isClosed_singleton (x := m)) (fun k y hy ↦ ?_) (Set.mul_mem_mul hx rfl)
  obtain ⟨x, hx, _, rfl, rfl⟩ := hy
  obtain ⟨g, hg, h⟩ := hstep k _ hm x hx
  exact ⟨g, hg, _, h, _, rfl, by simp [mul_assoc]⟩

end Complete

end LangSurjOn

namespace IsIwahoriFiltration

variable {F : ℕ → Subgroup H} {M U V : Subgroup H}

/-- The subgroups `U` and `V` play symmetric roles. -/
theorem symm (hF : IsIwahoriFiltration F M U V) : IsIwahoriFiltration F M V U where
  antitone := hF.antitone
  conj_mem := hF.conj_mem
  commutator_left_mem := hF.commutator_right_mem
  commutator_right_mem := hF.commutator_left_mem
  exists_inv_mul_mem r x hx := by
    obtain ⟨u, hu, a, ha, v, hv, h⟩ := hF.exists_inv_mul_mem r x⁻¹ (inv_mem hx)
    refine ⟨v⁻¹, inv_mem hv, a⁻¹, inv_mem ha, u⁻¹, inv_mem hu, ?_⟩
    have huav : u * a * v ∈ F 0 := hF.antitone r.zero_le (mul_mem (mul_mem hu.2 ha.2) hv.2)
    have : (v⁻¹ * a⁻¹ * u⁻¹)⁻¹ * x = u * a * v * ((u * a * v)⁻¹ * x⁻¹)⁻¹ * (u * a * v)⁻¹ := by group
    exact this ▸ hF.conj_mem _ _ huav _ (inv_mem h)
  le_normalizer_left := hF.le_normalizer_right
  le_normalizer_right := hF.le_normalizer_left

/-- The image under a homomorphism `f` of an Iwahori filtration with respect to the preimages of
`M`, `U` and `V` is an Iwahori filtration with respect to `M`, `U` and `V`, if `M` normalizes `U`
and `V`. For instance, `f` can be the map from the integral points of a group to its rational
points. -/
theorem map {G : Type*} [Group G] {F : ℕ → Subgroup G} {f : G →* H}
    (hF : IsIwahoriFiltration F (M.comap f) (U.comap f) (V.comap f)) (hU : M ≤ normalizer U)
    (hV : M ≤ normalizer V) : IsIwahoriFiltration (fun r ↦ (F r).map f) M U V where
  antitone := fun _ _ h ↦ Subgroup.map_mono (hF.antitone h)
  conj_mem := by
    rintro r _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨_, hF.conj_mem r g hg x hx, by simp⟩
  commutator_left_mem := by
    rintro r _ ⟨hu, u, hu₀, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨_, hF.commutator_left_mem r u ⟨hu, hu₀⟩ x hx, by simp [commutatorElement_def]⟩
  commutator_right_mem := by
    rintro r _ ⟨hv, v, hv₀, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨_, hF.commutator_right_mem r v ⟨hv, hv₀⟩ x hx, by simp [commutatorElement_def]⟩
  exists_inv_mul_mem := by
    rintro r _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, a, ha, v, hv, h⟩ := hF.exists_inv_mul_mem r x hx
    exact ⟨f u, ⟨hu.1, u, hu.2, rfl⟩, f a, ⟨ha.1, a, ha.2, rfl⟩, f v, ⟨hv.1, v, hv.2, rfl⟩,
      _, h, by simp⟩
  le_normalizer_left := hU
  le_normalizer_right := hV

section Step

variable {σ : H →* H} {T : Set H}

/-- One step of the descent, for a set `T` stable under left multiplication by `M ⊓ F 0`. For
`u ∈ U ⊓ F s`, `c ∈ F r` with `s ≤ r` and `m ∈ T`, Lang's theorem on `U ⊓ F s` carries `u * c * m`
to `v * c' * m'` with `v ∈ V ⊓ F s`, `c' ∈ F (r + 1)` and `m' ∈ T`. -/
private theorem exists_twistedConjugate_eq_mul_mul (hF : IsIwahoriFiltration F M U V)
    (hT : ∀ a ∈ M ⊓ F 0, ∀ m ∈ T, a * m ∈ T) {s r : ℕ} (hsr : s ≤ r)
    (hU : LangSurjOn σ T (U ⊓ F s)) {u c m : H} (hu : u ∈ U ⊓ F s) (hc : c ∈ F r) (hm : m ∈ T) :
    ∃ g ∈ F s, ∃ v ∈ V ⊓ F s, ∃ c' ∈ F (r + 1), ∃ m' ∈ T,
      σ.twistedConjugate (u * c * m) g = v * c' * m' := by
  obtain ⟨u₁, hu₁, a, ha, v, hv, hd⟩ := hF.exists_inv_mul_mem r c hc
  have ha₀ : a ∈ F 0 := hF.antitone r.zero_le ha.2
  set d := (u₁ * a * v)⁻¹ * c
  have hcd : c = u₁ * a * v * d := (mul_inv_cancel_left _ _).symm
  -- After `a` is moved to the right, `v₁` and `d₁` are the parts of `c` in `V` and in `F (r + 1)`.
  have hv₁ : a * v * a⁻¹ ∈ V ⊓ F r :=
    ⟨(mem_normalizer_iff.mp (hF.le_normalizer_right ha.1) v).mp hv.1, hF.conj_mem r a ha₀ v hv.2⟩
  have hd₁ : a * d * a⁻¹ ∈ F (r + 1) := hF.conj_mem _ a ha₀ d hd
  have ham : a * m ∈ T := hT a ⟨ha.1, ha₀⟩ m hm
  obtain ⟨g, hg, z, hz, hgz⟩ := hU.exists_twistedConjugate_mul_eq ham
    (mul_mem hu ⟨hu₁.1, hF.antitone hsr hu₁.2⟩)
  have hz₀ : z ∈ U ⊓ F 0 := ⟨hz.1, hF.antitone s.zero_le hz.2⟩
  refine ⟨g, hg.2, a * v * a⁻¹, ⟨hv₁.1, hF.antitone hsr hv₁.2⟩,
    ⁅z, (a * v * a⁻¹)⁻¹⁆⁻¹ * (z * (a * d * a⁻¹) * z⁻¹),
    mul_mem (inv_mem (hF.commutator_left_mem r z hz₀ _ (inv_mem hv₁.2)))
      (hF.conj_mem _ z hz₀.2 _ hd₁), a * m, ham, ?_⟩
  have huc : u * c * m = u * u₁ * (a * v * a⁻¹ * (a * d * a⁻¹)) * (a * m) := by
    rw [hcd]
    group
  rw [huc, hgz, commutatorElement_def]
  group

/-- Let `F` be an Iwahori filtration and let `T` be a set stable under left multiplication by
`M ⊓ F 0`. Suppose that Lang's theorem holds on `U ⊓ F s` and on `V ⊓ F s` for the twists of `σ` by
elements of `T`. Then every element of `F s * T` is `σ`-conjugate by an element of `F s` to an
element of `F r * T`, for every `r`. No topology is involved. -/
theorem exists_twistedConjugate_mem_mul (hF : IsIwahoriFiltration F M U V)
    (hT : ∀ a ∈ M ⊓ F 0, ∀ m ∈ T, a * m ∈ T) {s : ℕ} (hU : LangSurjOn σ T (U ⊓ F s))
    (hV : LangSurjOn σ T (V ⊓ F s)) {y : H} (hy : y ∈ (F s : Set H) * T) (r : ℕ) :
    ∃ g ∈ F s, σ.twistedConjugate y g ∈ (F r : Set H) * T := by
  -- Two steps, for `(U, V)` and for `(V, U)`, move the middle factor at least one level down.
  have key (n : ℕ) : ∃ g ∈ F s, ∃ u ∈ U ⊓ F s, ∃ c ∈ F (s + n), ∃ m ∈ T,
      σ.twistedConjugate y g = u * c * m := by
    induction n with
    | zero =>
      obtain ⟨c, hc, m, hm, rfl⟩ := hy
      exact ⟨1, one_mem _, 1, one_mem _, c, hc, m, hm, by simp⟩
    | succ n ih =>
      obtain ⟨g, hg, u, hu, c, hc, m, hm, h⟩ := ih
      obtain ⟨g₁, hg₁, v, hv, c₁, hc₁, m₁, hm₁, h₁⟩ :=
        hF.exists_twistedConjugate_eq_mul_mul hT (Nat.le_add_right s n) hU hu hc hm
      obtain ⟨g₂, hg₂, u', hu', c₂, hc₂, m₂, hm₂, h₂⟩ :=
        hF.symm.exists_twistedConjugate_eq_mul_mul hT (by omega) hV hv hc₁ hm₁
      exact ⟨g * g₁ * g₂, mul_mem (mul_mem hg hg₁) hg₂, u', hu', c₂,
        hF.antitone (by omega) hc₂, m₂, hm₂, by
          rw [← twistedConjugate_twistedConjugate, ← twistedConjugate_twistedConjugate, h, h₁, h₂]⟩
  obtain ⟨g, hg, u, hu, c, hc, m, hm, h⟩ := key r
  obtain ⟨g', hg', z, hz, hgz⟩ := hU.exists_twistedConjugate_mul_eq hm hu
  exact ⟨g * g', mul_mem hg hg'.2, _, hF.conj_mem r z (hF.antitone s.zero_le hz.2) c
    (hF.antitone (Nat.le_add_left r s) hc), m, hm, by
      rw [← twistedConjugate_twistedConjugate, h, hgz]⟩

end Step

/-- The approximate factorizations, iterated: the parts of `x` in `U`, in `M` and in `V` are
products of elements of deeper and deeper steps of the filtration. -/
private theorem exists_forall_prod_mul_prod_mul (hF : IsIwahoriFiltration F M U V) {r : ℕ} {x : H}
    (hx : x ∈ F r) : ∃ gu ga gv c : ℕ → H, (∀ k, gu k ∈ U ⊓ F (r + k)) ∧
      (∀ k, ga k ∈ M ⊓ F (r + k)) ∧ (∀ k, gv k ∈ V ⊓ F (r + k)) ∧ (∀ k, c k ∈ F (r + k)) ∧
      ∀ k, ((List.range k).map gu).prod * ((List.range k).map ga).prod * c k *
        ((List.range k).map gv).prod⁻¹ = x := by
  choose! fu hu fa ha fv hv hd using hF.exists_inv_mul_mem
  -- At stage `k` we have `x = uₖ * aₖ * cₖ * vₖ` with `cₖ ∈ F (r + k)`; here `z k = (aₖ, cₖ)`. The
  -- factorization of `cₖ` changes `uₖ`, `aₖ` and `vₖ` by elements of `F (r + k)`.
  let z : ℕ → H × H := fun k ↦ k.rec (1, x) fun k z ↦
    (z.1 * fa (r + k) z.2, (fu (r + k) z.2 * fa (r + k) z.2)⁻¹ * z.2 * (fv (r + k) z.2)⁻¹)
  let gu (k : ℕ) : H := (z k).1 * fu (r + k) (z k).2 * (z k).1⁻¹
  let ga (k : ℕ) : H := fa (r + k) (z k).2
  let gv (k : ℕ) : H := (fv (r + k) (z k).2)⁻¹
  have hz_succ_fst (k : ℕ) : (z (k + 1)).1 = (z k).1 * ga k := rfl
  have hz_succ_snd (k : ℕ) : (z (k + 1)).2 =
      (fu (r + k) (z k).2 * fa (r + k) (z k).2)⁻¹ * (z k).2 * (fv (r + k) (z k).2)⁻¹ := rfl
  have hc (k : ℕ) : (z k).2 ∈ F (r + k) := by
    induction k with
    | zero => simpa [z] using hx
    | succ k ih =>
      have hv₀ := hF.antitone (Nat.zero_le _) (hv _ _ ih).2
      have h := hF.conj_mem _ _ hv₀ _ (hd _ _ ih)
      rwa [mul_inv_rev, mul_assoc _⁻¹, mul_inv_cancel_left, ← hz_succ_snd] at h
  have hz (k : ℕ) : (z k).1 = ((List.range k).map ga).prod := by
    induction k with
    | zero => simp [z]
    | succ k ih => rw [List.prod_range_succ, ← ih, hz_succ_fst]
  have hz_mem (k : ℕ) : (z k).1 ∈ M ⊓ F 0 := by
    rw [hz]
    exact list_prod_mem (List.forall_mem_map.mpr fun j _ ↦
      ⟨(ha _ _ (hc j)).1, hF.antitone (Nat.zero_le _) (ha _ _ (hc j)).2⟩)
  have hx' (k : ℕ) : ((List.range k).map gu).prod * ((List.range k).map ga).prod * (z k).2 *
      ((List.range k).map gv).prod⁻¹ = x := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      rw [List.prod_range_succ, List.prod_range_succ, List.prod_range_succ, hz_succ_snd]
      refine Eq.trans ?_ ih
      simp only [gu, gv, ga, ← hz]
      group
  refine ⟨gu, ga, gv, fun k ↦ (z k).2, fun k ↦ ?_, fun k ↦ ha _ _ (hc k),
    fun k ↦ inv_mem (hv _ _ (hc k)), hc, hx'⟩
  exact ⟨(mem_normalizer_iff.mp (hF.le_normalizer_left (hz_mem k).1) _).mp (hu _ _ (hc k)).1,
    hF.conj_mem _ _ (hz_mem k).2 _ (hu _ _ (hc k)).2⟩

section Complete

variable [UniformSpace H] [IsLeftUniformGroup H] [CompleteSpace H]

/-- **Descent of twisted conjugation.** Let `F` be an Iwahori filtration of a complete group by
closed subgroups shrinking to the identity, let `σ` be an endomorphism for which the images
`σ (F r)` also shrink to the identity, for instance a continuous one, and let `T` be a closed set
stable under left multiplication by `M ⊓ F 0`. If Lang's theorem holds on `U ⊓ F r` and on `V ⊓ F r`
for the twists of `σ` by elements of `T` and all terms `r` of a strictly increasing sequence that
starts with `0`, then every element of `F 0 * T` is `σ`-conjugate by an element of `F 0` to an
element of `T`. -/
theorem exists_twistedConjugate_mem (hF : IsIwahoriFiltration F M U V)
    (hsmall : Tendsto (fun k ↦ (F k : Set H)) atTop (𝓝 1).smallSets)
    (hclosed : ∀ k, IsClosed (F k : Set H)) {σ : H →* H}
    (hσ : Tendsto (fun k ↦ σ '' F k) atTop (𝓝 1).smallSets) {T : Set H}
    (hTc : IsClosed T) (hT : ∀ a ∈ M ⊓ F 0, ∀ m ∈ T, a * m ∈ T) {s : ℕ → ℕ} (hs : StrictMono s)
    (hs₀ : s 0 = 0) (hU : ∀ k, LangSurjOn σ T (U ⊓ F (s k)))
    (hV : ∀ k, LangSurjOn σ T (V ⊓ F (s k)))
    {y : H} (hy : y ∈ (F 0 : Set H) * T) : ∃ g ∈ F 0, σ.twistedConjugate y g ∈ T := by
  have h := exists_twistedConjugate_mem_of_forall_step (F := fun k ↦ F (s k))
    (hF.antitone.comp_monotone hs.monotone) (hsmall.comp hs.tendsto_atTop)
    (fun k ↦ hclosed _) (hσ.comp hs.tendsto_atTop) hTc
    (fun k y hy ↦ hF.exists_twistedConjugate_mem_mul hT (hU k) (hV k) hy _) (y := y)
  simp only [hs₀] at h
  exact h hy

/-- **Exact Iwahori factorization.** Let `F` be an Iwahori filtration of a complete group by closed
subgroups shrinking to the identity, for closed subgroups `M`, `U` and `V`. Then every element of
`F r` is a product `u * a * v` with `u ∈ U ⊓ F r`, `a ∈ M ⊓ F r` and `v ∈ V ⊓ F r`. -/
theorem exists_mul_mul_eq (hF : IsIwahoriFiltration F M U V)
    (hsmall : Tendsto (fun k ↦ (F k : Set H)) atTop (𝓝 1).smallSets)
    (hclosed : ∀ k, IsClosed (F k : Set H)) (hMc : IsClosed (M : Set H))
    (hUc : IsClosed (U : Set H)) (hVc : IsClosed (V : Set H)) {r : ℕ} {x : H} (hx : x ∈ F r) :
    ∃ u ∈ U ⊓ F r, ∃ a ∈ M ⊓ F r, ∃ v ∈ V ⊓ F r, u * a * v = x := by
  obtain ⟨gu, ga, gv, c, hu, ha, hv, hc, hx'⟩ := hF.exists_forall_prod_mul_prod_mul hx
  -- The products of the factors in `U` and in `M` converge.
  have hlim {K : Subgroup H} (hK : IsClosed (K : Set H)) {g : ℕ → H}
      (hg : ∀ k, g k ∈ K ⊓ F (r + k)) :
      ∃ y ∈ K ⊓ F r, Tendsto (fun k ↦ ((List.range k).map g).prod) atTop (𝓝 y) := by
    obtain ⟨y, hy, hmem⟩ := exists_tendsto_prod_and_forall_inv_mul_mem
      (F := fun k ↦ K ⊓ F (r + k))
      (fun i j hij ↦ inf_le_inf_left K (hF.antitone (Nat.add_le_add_left hij r)))
      ((hsmall.comp (tendsto_atTop_mono (Nat.le_add_left · r) tendsto_id)).smallSets_mono
        (.of_forall fun k ↦ Set.inter_subset_right))
      (fun k ↦ hK.inter (hclosed _)) hg
    exact ⟨y, by simpa using hmem 0, hy⟩
  obtain ⟨u, hu', hut⟩ := hlim hUc hu
  obtain ⟨a, ha', hat⟩ := hlim hMc ha
  have hct : Tendsto c atTop (𝓝 1) :=
    hsmall.of_smallSets (.of_forall fun k ↦ hF.antitone (Nat.le_add_left k r) (hc k))
  -- Hence the inverse products of the factors in `V` converge to `(u * a)⁻¹ * x`.
  have hvt : Tendsto (fun k ↦ ((List.range k).map gv).prod⁻¹) atTop (𝓝 ((u * a * 1)⁻¹ * x)) :=
    (((hut.mul hat).mul hct).inv.mul_const x).congr fun k ↦ inv_mul_eq_of_eq_mul (hx' k).symm
  have hvmem (k : ℕ) : ((List.range k).map gv).prod⁻¹ ∈ V ⊓ F r :=
    inv_mem (list_prod_mem (List.forall_mem_map.mpr fun j _ ↦
      ⟨(hv j).1, hF.antitone (Nat.le_add_right r j) (hv j).2⟩))
  exact ⟨u, hu', a, ha', _, (hVc.inter (hclosed r)).mem_of_tendsto hvt (.of_forall hvmem),
    by rw [mul_one, mul_inv_cancel_left]⟩

end Complete

end IsIwahoriFiltration

end TauCeti.ADLV
