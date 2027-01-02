/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Group.Semiconj
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.Index.Pointwise

/-!
# Iwahori factorizations and positive elements

Let `N` and `N'` be subgroups of a group `G` and `φ : M → G` a homomorphism. The motivating case is
that of the unipotent radicals `N` and `N'` of two opposite parabolic subgroups with common Levi
subgroup `M`. A subgroup `K` of `G` has an *Iwahori factorization* if
`K = (K ∩ N) φ(K_M) (K ∩ N')`, where `K_M = φ⁻¹(K)`, with unique factors: the multiplication map
`(K ∩ N) × K_M × (K ∩ N') → K` is bijective.

An element `a` of `M` is *positive* if conjugation by `a` maps `K ∩ N` into itself and conjugation
by `a⁻¹` maps `K ∩ N'` into itself. For a positive `a` with `a⁻¹ N a ⊆ N` and
`a⁻¹ K_M a ⊆ K_M`, the index `[K : K ∩ a K a⁻¹]`, which is the number of left cosets of `K` in
`K a K`, is `[K ∩ N : a (K ∩ N) a⁻¹]`, and it is multiplicative in `a`.

Strictly positive elements of topological groups, and the comparison of the index with the modulus
of conjugation on `N`, are in `TauCeti.Topology.Algebra.Group.IwahoriFactorization`.

## Main definitions

* `Subgroup.HasIwahoriFactorization`: the unique factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`.
* `Subgroup.positiveSubmonoid`: the submonoid of positive elements of `M`.
* `Subgroup.positiveIndex`: the index character `a ↦ [K ∩ N : a (K ∩ N) a⁻¹]` of the positive
  elements.
* `Subgroup.positiveIndexChar`: its restriction to a submonoid of positive elements, with values in
  a semiring.

## Main results

* `Subgroup.hasIwahoriFactorization_iff_of_disjoint`: a criterion for the factors to be unique.
* `Subgroup.exists_eq_mul_symm`: the factors can be taken in the opposite order.
* `Subgroup.exists_mem_eq_mul`: the factorization, forgetting that the factor in `N` lies in `K`.
* `Subgroup.HasIwahoriFactorization.mem_comap_of_mul_mem`: for opposite parabolic subgroups, an
  element `n * φ m` of `K` with `n ∈ N` has both factors in `K`.
* `Subgroup.comap_le_positiveSubmonoid`: the elements of `K_M` are positive if `M` normalizes `N`
  and `N'`.
* `Subgroup.HasIwahoriFactorization.comap`: preimages of subgroups with Iwahori factorizations.
* `Subgroup.inv_mem_positiveSubmonoid_iff`: passing to inverses exchanges `N` and `N'`.
* `Subgroup.pow_mul_mul_inv_mem_of_mem_positiveSubmonoid`,
  `Subgroup.inv_pow_mul_mul_mem_of_mem_positiveSubmonoid`: conjugation by the powers of a positive
  element, or by their inverses, maps `K ∩ N`, or `K ∩ N'`, into itself.
* `Subgroup.mem_positiveSubmonoid_map`: homomorphisms `G → G'` preserve positive elements.
* `Subgroup.map_mul_positiveSubmonoid_mul_map_eq_univ`: a decomposition `G = K φ(M⁺) K`, where `M⁺`
  consists of the positive elements, is transported along surjective homomorphisms `G → G'`.
* `Subgroup.HasIwahoriFactorization.subset_mul_conjAct_smul`: `K ⊆ (K ∩ N) (a K a⁻¹)` for positive
  `a` with `a⁻¹ K_M a ⊆ K_M`.
* `Subgroup.relIndex_conjAct_smul_eq_of_subset_mul`: the index of `K ∩ g K g⁻¹` in `K` can be
  computed in `N` if `K ⊆ (K ∩ N) (g K g⁻¹)` and `g⁻¹ N g ⊆ N`, in particular for `g = φ(a)` with
  `a` positive, `a⁻¹ N a ⊆ N` and `a⁻¹ K_M a ⊆ K_M`, by
  `Subgroup.HasIwahoriFactorization.subset_mul_conjAct_smul`.
* `Subgroup.relIndex_conjAct_mul_smul_eq_of_subset_mul`,
  `Subgroup.HasIwahoriFactorization.relIndex_conjAct_mul_smul`: this index is multiplicative on the
  elements `g` with these properties that also conjugate `K ∩ N` into itself, as `φ(a)` does for
  `a` positive.
* `Subgroup.HasIwahoriFactorization.positiveIndex_eq_relIndex`: the index character is the number of
  left cosets of `K` in `K φ(a) K` if `a⁻¹` conjugates `N` and `K_M` into themselves.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4 and Lemma 1.5.1.
* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze, R. Taylor
  and J. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023), §2.1.9.
-/

public section

open scoped Pointwise

namespace Subgroup

variable {G M : Type*} [Group G] [Group M] {K N N' : Subgroup G} {φ : M →* G} {a b : M}

/-! ### Factorizations and positive elements -/

variable (K N N' φ) in
/-- `K` has an **Iwahori factorization** with respect to `N`, `φ : M → G` and `N'` if every element
of `K` is a product `n * φ m * n'` for unique `n ∈ K ∩ N`, `m ∈ φ⁻¹(K)` and `n' ∈ K ∩ N'`. -/
def HasIwahoriFactorization : Prop :=
  Set.BijOn (fun x : G × M × G ↦ x.1 * φ x.2.1 * x.2.2)
    ((K ⊓ N : Subgroup G) ×ˢ (K.comap φ : Set M) ×ˢ (K ⊓ N' : Subgroup G)) K

/-- `K` has an Iwahori factorization if and only if the multiplication map
`(K ∩ N) × φ⁻¹(K) × (K ∩ N') → K`, `(n, m, n') ↦ n * φ m * n'`, is bijective. -/
theorem hasIwahoriFactorization_def : K.HasIwahoriFactorization N N' φ ↔
    Set.BijOn (fun x : G × M × G ↦ x.1 * φ x.2.1 * x.2.2)
      ((K ⊓ N : Subgroup G) ×ˢ (K.comap φ : Set M) ×ˢ (K ⊓ N' : Subgroup G)) K :=
  Iff.rfl

/-- `K` has an Iwahori factorization if and only if the factors exist and are unique. -/
theorem hasIwahoriFactorization_iff : K.HasIwahoriFactorization N N' φ ↔
    (∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n') ∧
      Set.InjOn (fun x : G × M × G ↦ x.1 * φ x.2.1 * x.2.2)
        ((K ⊓ N : Subgroup G) ×ˢ (K.comap φ : Set M) ×ˢ (K ⊓ N' : Subgroup G)) := by
  refine hasIwahoriFactorization_def.trans
    ⟨fun h ↦ ⟨fun c hc ↦ ?_, h.injOn⟩, fun h ↦ ⟨?_, h.2, fun c hc ↦ ?_⟩⟩
  · obtain ⟨⟨n, m, n'⟩, ⟨hn, hm, hn'⟩, hx⟩ := h.surjOn hc
    exact ⟨n, hn, m, hm, n', hn', hx.symm⟩
  · rintro ⟨n, m, n'⟩ ⟨hn, hm, hn'⟩
    exact K.mul_mem (K.mul_mem hn.1 hm) hn'.1
  · obtain ⟨n, hn, m, hm, n', hn', hx⟩ := h.1 c hc
    exact ⟨(n, m, n'), ⟨hn, hm, hn'⟩, hx.symm⟩

/-- If `φ` is injective, `φ(M) ∩ N' = 1` and `N` meets the subgroup generated by `φ(M)` and `N'`
trivially, as for opposite parabolic subgroups, then the factors are automatically unique. -/
theorem hasIwahoriFactorization_iff_of_disjoint (hφ : Function.Injective φ)
    (hM : Disjoint φ.range N') (hN : Disjoint N (φ.range ⊔ N')) :
    K.HasIwahoriFactorization N N' φ ↔
      ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n' := by
  refine hasIwahoriFactorization_iff.trans (and_iff_left ?_)
  rintro ⟨n₁, m₁, n₁'⟩ ⟨hn₁, -, hn₁'⟩ ⟨n₂, m₂, n₂'⟩ ⟨hn₂, -, hn₂'⟩ (h : _ * _ * _ = _ * _ * _)
  have hl (m : M) {n' : G} (hn' : n' ∈ N') : φ m * n' ∈ φ.range ⊔ N' := mul_mem_sup ⟨m, rfl⟩ hn'
  have h₁ := mul_injective_of_disjoint hN (a₁ := (⟨n₁, hn₁.2⟩, ⟨_, hl m₁ hn₁'.2⟩))
    (a₂ := (⟨n₂, hn₂.2⟩, ⟨_, hl m₂ hn₂'.2⟩)) (by simpa [mul_assoc] using h)
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h₁
  have h₂ := mul_injective_of_disjoint hM (a₁ := (⟨φ m₁, m₁, rfl⟩, ⟨n₁', hn₁'.2⟩))
    (a₂ := (⟨φ m₂, m₂, rfl⟩, ⟨n₂', hn₂'.2⟩)) h₁.2
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h₂
  exact Prod.ext h₁.1 (Prod.ext (hφ (congrArg Subtype.val h₂.1)) h₂.2)

/-- Existence of the factors in an Iwahori factorization. -/
theorem HasIwahoriFactorization.exists_eq_mul (h : K.HasIwahoriFactorization N N' φ) (c : G)
    (hc : c ∈ K) : ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n' :=
  (hasIwahoriFactorization_iff.1 h).1 c hc

/-- Uniqueness of the factors in an Iwahori factorization. -/
theorem HasIwahoriFactorization.mul_mul_inj (h : K.HasIwahoriFactorization N N' φ)
    {n₁ n₂ n₁' n₂' : G} {m₁ m₂ : M} (hn₁ : n₁ ∈ K ⊓ N) (hm₁ : m₁ ∈ K.comap φ) (hn₁' : n₁' ∈ K ⊓ N')
    (hn₂ : n₂ ∈ K ⊓ N) (hm₂ : m₂ ∈ K.comap φ) (hn₂' : n₂' ∈ K ⊓ N') :
    n₁ * φ m₁ * n₁' = n₂ * φ m₂ * n₂' ↔ n₁ = n₂ ∧ m₁ = m₂ ∧ n₁' = n₂' := by
  simpa using (hasIwahoriFactorization_def.1 h).injOn.eq_iff (x := (n₁, m₁, n₁'))
    (y := (n₂, m₂, n₂')) ⟨hn₁, hm₁, hn₁'⟩ ⟨hn₂, hm₂, hn₂'⟩

/-- Let `K` have an Iwahori factorization, and let `N` meet the subgroup generated by `φ(M)` and
`N'` trivially, as for opposite parabolic subgroups. If `n * φ m` lies in `K` for some `n ∈ N`, then
so does `φ m`. -/
theorem HasIwahoriFactorization.mem_comap_of_mul_mem (h : K.HasIwahoriFactorization N N' φ)
    (hN : Disjoint N (φ.range ⊔ N')) {n : G} {m : M} (hn : n ∈ N) (hnm : n * φ m ∈ K) :
    m ∈ K.comap φ := by
  obtain ⟨n₁, hn₁, m₁, hm₁, n', hn', h⟩ := h.exists_eq_mul _ hnm
  have hφ (m : M) : φ m ∈ φ.range := ⟨m, rfl⟩
  have h₁ := mul_injective_of_disjoint hN (a₁ := (⟨n, hn⟩, ⟨φ m, mem_sup_left (hφ m)⟩))
    (a₂ := (⟨n₁, hn₁.2⟩, ⟨φ m₁ * n', mul_mem_sup (hφ m₁) hn'.2⟩)) (by simpa [mul_assoc] using h)
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h₁
  rw [mem_comap, h₁.2]
  exact K.mul_mem hm₁ hn'.1

/-- If every element of `K` is a product of elements of `K ∩ N`, `φ(φ⁻¹(K))` and `K ∩ N'`, the
factors can also be taken in the opposite order. They need not be unique. -/
theorem exists_eq_mul_symm
    (h : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n') (c : G)
    (hc : c ∈ K) : ∃ n' ∈ K ⊓ N', ∃ m ∈ K.comap φ, ∃ n ∈ K ⊓ N, c = n' * φ m * n := by
  obtain ⟨n, hn, m, hm, n', hn', h⟩ := h c⁻¹ (inv_mem hc)
  exact ⟨n'⁻¹, inv_mem hn', m⁻¹, inv_mem hm, n⁻¹, inv_mem hn, by
    rw [← inv_inv c, h, map_inv, mul_inv_rev, mul_inv_rev, mul_assoc]⟩

/-- If every element of `K` is a product of elements of `K ∩ N`, `φ(φ⁻¹(K))` and a set `L`, it is in
particular a product of elements of `N`, `φ(φ⁻¹(K))` and `L`. -/
theorem exists_mem_eq_mul {L : Set G}
    (h : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) (c : G) (hc : c ∈ K) :
    ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l :=
  (h c hc).imp fun _ ↦ And.imp_left fun hn ↦ (mem_inf.1 hn).2

/-- The factors of an Iwahori factorization can be taken in the opposite order. -/
theorem HasIwahoriFactorization.symm (h : K.HasIwahoriFactorization N N' φ) :
    K.HasIwahoriFactorization N' N φ := by
  refine hasIwahoriFactorization_iff.2 ⟨exists_eq_mul_symm h.exists_eq_mul, ?_⟩
  rintro ⟨n₁', m₁, n₁⟩ ⟨hn₁', hm₁, hn₁⟩ ⟨n₂', m₂, n₂⟩ ⟨hn₂', hm₂, hn₂⟩ hx
  obtain ⟨hn, hm, hn'⟩ := (h.mul_mul_inj (inv_mem hn₁) (inv_mem hm₁) (inv_mem hn₁')
    (inv_mem hn₂) (inv_mem hm₂) (inv_mem hn₂')).1 (by simpa [mul_assoc] using congrArg (·⁻¹) hx)
  exact Prod.ext (inv_injective hn') (Prod.ext (inv_injective hm) (inv_injective hn))

/-- **Pulling back an Iwahori factorization.** Let `ψ : G' → G` and `φ' : M' → G'` be injective
with `ψ (φ' (M')) ⊆ φ(M)`, and let products `n * φ m * n'` with `n ∈ N` and `n' ∈ N'` have unique
factors in `G`. If `K` has an Iwahori factorization and every element of `ψ⁻¹(K)` is a product
`n * φ' m * n'` with `n ∈ ψ⁻¹(N)` and `n' ∈ ψ⁻¹(N')`, then `ψ⁻¹(K)` has an Iwahori factorization:
by uniqueness in `G` the factors lie in `ψ⁻¹(K)`. -/
theorem HasIwahoriFactorization.comap (h : K.HasIwahoriFactorization N N' φ)
    (hinj : Set.InjOn (fun x : G × M × G ↦ x.1 * φ x.2.1 * x.2.2) (N ×ˢ Set.univ ×ˢ N'))
    {G' M' : Type*} [Group G'] [Group M'] {ψ : G' →* G} (hψ : Function.Injective ψ) {φ' : M' →* G'}
    (hφ' : Function.Injective φ') (hφψ : ∀ m, ψ (φ' m) ∈ φ.range)
    (hdec : ∀ c ∈ K.comap ψ, ∃ n ∈ N.comap ψ, ∃ m, ∃ n' ∈ N'.comap ψ, c = n * φ' m * n') :
    (K.comap ψ).HasIwahoriFactorization (N.comap ψ) (N'.comap ψ) φ' := by
  choose θ hθ using hφψ
  have hmap (n : G') (m : M') (n' : G') : ψ (n * φ' m * n') = ψ n * φ (θ m) * ψ n' := by
    rw [map_mul, map_mul, hθ]
  refine hasIwahoriFactorization_iff.2 ⟨fun c hc ↦ ?_, ?_⟩
  · obtain ⟨n, hn, m, n', hn', rfl⟩ := hdec c hc
    -- The image of the factorization in `G` is the Iwahori factorization of `ψ c`.
    obtain ⟨u, hu, d, hd, u', hu', hc'⟩ := h.exists_eq_mul _ hc
    have hx := hinj (x₁ := (ψ n, θ m, ψ n')) (x₂ := (u, d, u')) ⟨hn, trivial, hn'⟩
      ⟨hu.2, trivial, hu'.2⟩ ((hmap n m n').symm.trans hc')
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact ⟨n, ⟨hu.1, hn⟩, m, by simpa only [mem_comap, hθ] using hd, n', ⟨hu'.1, hn'⟩, rfl⟩
  · rintro ⟨n₁, m₁, n₁'⟩ ⟨hn₁, -, hn₁'⟩ ⟨n₂, m₂, n₂'⟩ ⟨hn₂, -, hn₂'⟩ hx
    have hx := hinj (x₁ := (ψ n₁, θ m₁, ψ n₁')) (x₂ := (ψ n₂, θ m₂, ψ n₂')) ⟨hn₁.2, trivial, hn₁'.2⟩
      ⟨hn₂.2, trivial, hn₂'.2⟩ (by simpa only [hmap] using congrArg ψ hx)
    simp only [Prod.mk.injEq] at hx
    exact Prod.ext (hψ hx.1) (Prod.ext (hφ' (hψ (by rw [← hθ, ← hθ, hx.2.1]))) (hψ hx.2.2))

variable (K N N' φ) in
/-- The submonoid of **positive** elements of `M`: those `a` for which conjugation by `φ a` maps
`K ∩ N` into itself and conjugation by `(φ a)⁻¹` maps `K ∩ N'` into itself. -/
def positiveSubmonoid : Submonoid M where
  carrier := {a | (∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) ∧
    ∀ n ∈ K ⊓ N', (φ a)⁻¹ * n * φ a ∈ K ⊓ N'}
  one_mem' := ⟨fun n hn ↦ by simpa using hn, fun n hn ↦ by simpa using hn⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · simpa [mul_assoc] using ha.1 _ (hb.1 n hn)
    · simpa [mul_assoc] using hb.2 _ (ha.2 n hn)

theorem mem_positiveSubmonoid_iff : a ∈ K.positiveSubmonoid N N' φ ↔
    (∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) ∧ ∀ n ∈ K ⊓ N', (φ a)⁻¹ * n * φ a ∈ K ⊓ N' :=
  Iff.rfl

/-- The positive elements for `N'` and `N` are the inverses of the positive elements for `N` and
`N'`. -/
@[simp]
theorem inv_mem_positiveSubmonoid_iff :
    a⁻¹ ∈ K.positiveSubmonoid N' N φ ↔ a ∈ K.positiveSubmonoid N N' φ := by
  simp only [mem_positiveSubmonoid_iff, map_inv, inv_inv]
  exact and_comm

/-- **Images of positive elements.** Let `ψ : G → G'` be a homomorphism, and let `a ∈ M` and
`a' ∈ M'` have `φ'(a') = ψ(φ(a))`. If `a` is positive for `K`, `ψ⁻¹(N)` and `ψ⁻¹(N')`, where `N` and
`N'` are subgroups of `G'`, then `a'` is positive for `ψ(K)`, `N` and `N'`. -/
theorem mem_positiveSubmonoid_map {G' M' : Type*} [Group G'] [Group M'] {ψ : G →* G'}
    {N N' : Subgroup G'} {φ' : M' →* G'} {a' : M'} (h : φ' a' = ψ (φ a))
    (ha : a ∈ K.positiveSubmonoid (N.comap ψ) (N'.comap ψ) φ) :
    a' ∈ (K.map ψ).positiveSubmonoid N N' φ' := by
  rw [mem_positiveSubmonoid_iff] at ha ⊢
  rw [h]
  constructor
  · rintro _ ⟨⟨n, hn, rfl⟩, hnN⟩
    have := ha.1 n ⟨hn, hnN⟩
    simpa using (⟨mem_map_of_mem ψ this.1, this.2⟩ : ψ _ ∈ K.map ψ ⊓ N)
  · rintro _ ⟨⟨n, hn, rfl⟩, hnN⟩
    have := ha.2 n ⟨hn, hnN⟩
    simpa using (⟨mem_map_of_mem ψ this.1, this.2⟩ : ψ _ ∈ K.map ψ ⊓ N')

/-- **Decompositions with positive elements and surjective homomorphisms.** Let `ψ : G → G'` be
surjective, and let `φ' : M' → G'` be a homomorphism whose image contains `ψ(φ(M))`. If
`G = K φ(M⁺) K`, where `M⁺` consists of the positive elements of `M` for `K`, `ψ⁻¹(N)` and
`ψ⁻¹(N')`, then `G' = ψ(K) φ'(M'⁺) ψ(K)`, where `M'⁺` consists of the positive elements of `M'` for
`ψ(K)`, `N` and `N'`. -/
theorem map_mul_positiveSubmonoid_mul_map_eq_univ {G' M' : Type*} [Group G'] [Group M']
    {ψ : G →* G'} (hψ : Function.Surjective ψ) {N N' : Subgroup G'} {φ' : M' →* G'}
    (hφ : ∀ a, ∃ a', φ' a' = ψ (φ a))
    (h : (K : Set G) * ((K.positiveSubmonoid (N.comap ψ) (N'.comap ψ) φ).map φ : Set G) *
      (K : Set G) = Set.univ) :
    (K.map ψ : Set G') * (((K.map ψ).positiveSubmonoid N N' φ').map φ' : Set G') *
      (K.map ψ : Set G') = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨g, rfl⟩ := hψ g
  obtain ⟨_, ⟨x, hx, _, ⟨a, ha, rfl⟩, rfl⟩, y, hy, rfl⟩ := h.ge (Set.mem_univ g)
  obtain ⟨a', ha'⟩ := hφ a
  rw [map_mul, map_mul, ← ha']
  exact Set.mul_mem_mul (Set.mul_mem_mul (mem_map_of_mem ψ hx)
    ⟨a', mem_positiveSubmonoid_map ha' ha, rfl⟩) (mem_map_of_mem ψ hy)

/-- An element `a` of `φ⁻¹(K)` is positive if conjugation by `φ a` maps `N` into itself and
conjugation by `(φ a)⁻¹` maps `N'` into itself. -/
theorem mem_positiveSubmonoid_of_mem_comap (ha : a ∈ K.comap φ)
    (hN : ∀ n ∈ N, φ a * n * (φ a)⁻¹ ∈ N) (hN' : ∀ n ∈ N', (φ a)⁻¹ * n * φ a ∈ N') :
    a ∈ K.positiveSubmonoid N N' φ :=
  mem_positiveSubmonoid_iff.2
    ⟨fun n hn ↦ ⟨K.mul_mem (K.mul_mem ha hn.1) (K.inv_mem ha), hN n hn.2⟩,
    fun n hn ↦ ⟨K.mul_mem (K.mul_mem (K.inv_mem ha) hn.1) ha, hN' n hn.2⟩⟩

/-- If `φ(M)` normalizes `N` and `N'`, then all elements of `φ⁻¹(K)` are positive. -/
theorem comap_le_positiveSubmonoid (hN : φ.range ≤ normalizer (N : Set G))
    (hN' : φ.range ≤ normalizer (N' : Set G)) :
    (K.comap φ).toSubmonoid ≤ K.positiveSubmonoid N N' φ := fun a ha ↦
  mem_positiveSubmonoid_of_mem_comap ha (le_normalizer_iff.1 hN _ ⟨a, rfl⟩) fun n hn ↦ by
    simpa using le_normalizer_iff.1 hN' _ (inv_mem ⟨a, rfl⟩) n hn

/-- Conjugation by a positive element maps `K ∩ N` into itself. -/
theorem conjAct_smul_inf_le_of_mem_positiveSubmonoid (ha : a ∈ K.positiveSubmonoid N N' φ) :
    ConjAct.toConjAct (φ a) • (K ⊓ N) ≤ K ⊓ N := fun x hx ↦ by
  simpa [mul_assoc] using (mem_positiveSubmonoid_iff.1 ha).1 _ (mem_conjAct_smul_iff.1 hx)

/-- Conjugation by the powers of a positive element maps `K ∩ N` into itself. -/
theorem pow_mul_mul_inv_mem_of_mem_positiveSubmonoid (ha : a ∈ K.positiveSubmonoid N N' φ) (k : ℕ)
    {n : G} (hn : n ∈ K ⊓ N) : φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N := by
  simpa only [map_pow] using (mem_positiveSubmonoid_iff.1 (pow_mem ha k)).1 n hn

/-- Conjugation by the inverses of the powers of a positive element maps `K ∩ N'` into itself. -/
theorem inv_pow_mul_mul_mem_of_mem_positiveSubmonoid (ha : a ∈ K.positiveSubmonoid N N' φ) (k : ℕ)
    {n' : G} (hn' : n' ∈ K ⊓ N') : (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ K ⊓ N' := by
  simpa only [map_pow] using (mem_positiveSubmonoid_iff.1 (pow_mem ha k)).2 n' hn'

/-- If conjugation by the positive element `a` maps `φ⁻¹(K)` into itself, then conjugation by the
powers of `φ a` maps `(K ∩ N) φ(φ⁻¹(K))` into `K`. -/
theorem pow_mul_mul_map_mul_inv_mem_of_mem_positiveSubmonoid
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : ∀ m ∈ K.comap φ, a * m * a⁻¹ ∈ K.comap φ) (k : ℕ)
    {n : G} (hn : n ∈ K ⊓ N) {m : M} (hm : m ∈ K.comap φ) :
    φ a ^ k * (n * φ m) * (φ a ^ k)⁻¹ ∈ K := by
  have h : φ (a ^ k * m * (a ^ k)⁻¹) ∈ K :=
    Set.pow_mul_mul_inv_mem_of_forall (s := (K.comap φ : Set M)) haK k m hm
  simpa [mul_assoc] using
    K.mul_mem (pow_mul_mul_inv_mem_of_mem_positiveSubmonoid ha k hn).1 h

/-! ### Splitting `K` along a positive element -/

/-- Let every element of `K` be a product `n * φ m * l` with `n ∈ K ∩ N`, `m ∈ φ⁻¹(K)` and `l ∈ L`,
where `L ⊆ K`, and let conjugation by `a⁻¹` map `φ⁻¹(K)` and `L` into themselves. Then every element
of `K` is a product `n * y` with `n ∈ K ∩ N` such that conjugation by every power of `φ(a)⁻¹` maps
`y` into `K`. -/
theorem exists_eq_mul_forall_inv_pow_mul_mul_mem {L : Set G}
    (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) (hLK : L ⊆ K)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ L)
    {c : G} (hc : c ∈ K) :
    ∃ n ∈ K ⊓ N, ∃ y : G, c = n * y ∧ ∀ k : ℕ, (φ a ^ k)⁻¹ * y * φ a ^ k ∈ K := by
  obtain ⟨n, hn, m, hm, l, hl, rfl⟩ := hdec c hc
  refine ⟨n, hn, φ m * l, mul_assoc _ _ _, fun k ↦ ?_⟩
  have h₁ : φ ((a ^ k)⁻¹ * m * a ^ k) ∈ K :=
    Set.inv_pow_mul_mul_mem_of_forall (s := (K.comap φ : Set M)) ha k m hm
  have h₂ := hLK (Set.inv_pow_mul_mul_mem_of_forall hL k l hl)
  simpa [mul_assoc] using K.mul_mem h₁ h₂

/-- Let `K` have an Iwahori factorization, and let `a` be a positive element such that conjugation
by `a⁻¹` maps `φ⁻¹(K)` into itself. Then every element of `K` is a product `n * y` with `n ∈ K ∩ N`
such that conjugation by every power of `φ(a)⁻¹` maps `y` into `K`. -/
theorem HasIwahoriFactorization.exists_eq_mul_forall_inv_pow_mul_mul_mem
    (h : K.HasIwahoriFactorization N N' φ) (ha : a ∈ K.positiveSubmonoid N N' φ)
    (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) {c : G} (hc : c ∈ K) :
    ∃ n ∈ K ⊓ N, ∃ y : G, c = n * y ∧ ∀ k : ℕ, (φ a ^ k)⁻¹ * y * φ a ^ k ∈ K :=
  Subgroup.exists_eq_mul_forall_inv_pow_mul_mul_mem h.exists_eq_mul (fun _ hl ↦ hl.1)
    haK (mem_positiveSubmonoid_iff.1 ha).2 hc

/-- If `K` has an Iwahori factorization, then `K ⊆ (K ∩ N) (a K a⁻¹)` for every positive element `a`
such that conjugation by `a⁻¹` maps `φ⁻¹(K)` into itself. -/
theorem HasIwahoriFactorization.subset_mul_conjAct_smul (h : K.HasIwahoriFactorization N N' φ)
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) :
    (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct (φ a) • K : Subgroup G) := by
  intro c hc
  obtain ⟨n, hn, y, hcy, hy⟩ := h.exists_eq_mul_forall_inv_pow_mul_mul_mem ha haK hc
  exact ⟨n, hn, y, mem_conjAct_smul_iff.2 (by simpa using hy 1), hcy.symm⟩

/-- For positive elements `a` and `b` such that conjugation by `b⁻¹` maps `φ⁻¹(K)` into itself,
every element of `K` is a product `x * y` with `φ(a) x φ(a)⁻¹ ∈ K` and `φ(b)⁻¹ y φ(b) ∈ K`. -/
theorem HasIwahoriFactorization.exists_eq_mul_of_mem_positiveSubmonoid
    (h : K.HasIwahoriFactorization N N' φ) (ha : a ∈ K.positiveSubmonoid N N' φ)
    (hb : b ∈ K.positiveSubmonoid N N' φ) (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ) {c : G}
    (hc : c ∈ K) : ∃ x y : G, c = x * y ∧ φ a * x * (φ a)⁻¹ ∈ K ∧ (φ b)⁻¹ * y * φ b ∈ K := by
  obtain ⟨n, hn, y, hy, hc⟩ := h.subset_mul_conjAct_smul hb hbK hc
  exact ⟨n, y, hc.symm, ((mem_positiveSubmonoid_iff.1 ha).1 n hn).1, mem_conjAct_smul_iff.1 hy⟩

/-! ### The index of `K ∩ a K a⁻¹` -/

/-- **The index can be computed in `N`.** If `K ⊆ (K ∩ N) (g K g⁻¹)` and `g⁻¹ N g ⊆ N`, then
`[K : K ∩ g K g⁻¹] = [K ∩ N : (K ∩ N) ∩ g (K ∩ N) g⁻¹]`. -/
theorem relIndex_conjAct_smul_eq_of_subset_mul {g : G}
    (hg : (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct g • K : Subgroup G))
    (hgN : ∀ n ∈ N, g⁻¹ * n * g ∈ N) :
    (ConjAct.toConjAct g • K).relIndex K =
      (ConjAct.toConjAct g • (K ⊓ N)).relIndex (K ⊓ N) := by
  rw [relIndex_eq_relIndex_of_subset_mul inf_le_left hg, ← inf_relIndex_right,
    ← inf_relIndex_right (ConjAct.toConjAct g • (K ⊓ N))]
  congr 1
  ext x
  simp only [mem_inf, mem_conjAct_smul_iff]
  exact ⟨fun h ↦ ⟨⟨h.1, hgN x h.2.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

/-- If `K ⊆ (K ∩ N) (g K g⁻¹)` and `K ⊆ (K ∩ N) (g' K g'⁻¹)`, and conjugation by `g` maps `K ∩ N`
into itself, then `K ⊆ (K ∩ N) (g g' K (g g')⁻¹)`. -/
theorem subset_mul_conjAct_mul_smul {g g' : G}
    (hg : (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct g • K : Subgroup G))
    (hgK : ConjAct.toConjAct g • (K ⊓ N) ≤ K ⊓ N)
    (hg' : (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct g' • K : Subgroup G)) :
    (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct (g * g') • K : Subgroup G) := by
  intro c hc
  obtain ⟨n, hn, x, hx, rfl⟩ := hg hc
  obtain ⟨n', hn', y, hy, hxy⟩ := hg' (mem_conjAct_smul_iff.1 hx)
  have hn'' : g * n' * g⁻¹ ∈ K ⊓ N :=
    hgK (mem_conjAct_smul_iff.2 (by simpa [mul_assoc] using hn'))
  refine ⟨n * (g * n' * g⁻¹), mul_mem hn hn'', g * y * g⁻¹, mem_conjAct_smul_iff.2 ?_, ?_⟩
  · simpa [mul_assoc] using mem_conjAct_smul_iff.1 hy
  · have hx' : x = g * (n' * y) * g⁻¹ := by simp [show n' * y = _ from hxy, mul_assoc]
    simp [hx', mul_assoc]

/-- **Multiplicativity of the index.** Let `K ⊆ (K ∩ N) (g K g⁻¹)`, and let conjugation by `g` map
`K ∩ N` into itself and conjugation by `g⁻¹` map `N` into itself, and let the same hold for `g'`.
Then `[K : K ∩ g g' K (g g')⁻¹] = [K : K ∩ g K g⁻¹] [K : K ∩ g' K g'⁻¹]`. -/
theorem relIndex_conjAct_mul_smul_eq_of_subset_mul {g g' : G}
    (hg : (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct g • K : Subgroup G))
    (hgK : ConjAct.toConjAct g • (K ⊓ N) ≤ K ⊓ N) (hgN : ∀ n ∈ N, g⁻¹ * n * g ∈ N)
    (hg' : (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct g' • K : Subgroup G))
    (hgK' : ConjAct.toConjAct g' • (K ⊓ N) ≤ K ⊓ N) (hgN' : ∀ n ∈ N, g'⁻¹ * n * g' ∈ N) :
    (ConjAct.toConjAct (g * g') • K).relIndex K =
      (ConjAct.toConjAct g • K).relIndex K * (ConjAct.toConjAct g' • K).relIndex K := by
  have hN (n : G) (hn : n ∈ N) : (g * g')⁻¹ * n * (g * g') ∈ N := by
    simpa only [mul_inv_rev, mul_assoc] using hgN' _ (hgN n hn)
  rw [relIndex_conjAct_smul_eq_of_subset_mul (subset_mul_conjAct_mul_smul hg hgK hg') hN,
    ConjAct.toConjAct_mul, relIndex_mul_smul_of_le hgK hgK',
    relIndex_conjAct_smul_eq_of_subset_mul hg hgN, relIndex_conjAct_smul_eq_of_subset_mul hg' hgN']

/-- **The index is multiplicative on positive elements.** If `K` has an Iwahori factorization, then
`[K : K ∩ ab K (ab)⁻¹] = [K : K ∩ a K a⁻¹] [K : K ∩ b K b⁻¹]` for positive elements `a` and `b`
whose inverses conjugate `N` and `φ⁻¹(K)` into themselves. -/
theorem HasIwahoriFactorization.relIndex_conjAct_mul_smul (h : K.HasIwahoriFactorization N N' φ)
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (haN : ∀ n ∈ N, (φ a)⁻¹ * n * φ a ∈ N) (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ) (hbN : ∀ n ∈ N, (φ b)⁻¹ * n * φ b ∈ N) :
    (ConjAct.toConjAct (φ (a * b)) • K).relIndex K =
      (ConjAct.toConjAct (φ a) • K).relIndex K * (ConjAct.toConjAct (φ b) • K).relIndex K := by
  rw [map_mul]
  exact relIndex_conjAct_mul_smul_eq_of_subset_mul (h.subset_mul_conjAct_smul ha haK)
    (conjAct_smul_inf_le_of_mem_positiveSubmonoid ha) haN (h.subset_mul_conjAct_smul hb hbK)
    (conjAct_smul_inf_le_of_mem_positiveSubmonoid hb) hbN

variable (K N N' φ) in
/-- **The index character** of the positive elements: the index `[K ∩ N : a (K ∩ N) a⁻¹]`, which is
multiplicative in the positive element `a`. For the unipotent radical `N` of a parabolic subgroup
over a nonarchimedean local field and a compact open subgroup `K`, this is the inverse of the
modulus character, by `Subgroup.conjModulus_mul_positiveIndex_eq_one`. -/
noncomputable def positiveIndex : K.positiveSubmonoid N N' φ →* ℕ where
  toFun a := (ConjAct.toConjAct (φ a) • (K ⊓ N)).relIndex (K ⊓ N)
  map_one' := by simp
  map_mul' a b := by
    rw [Submonoid.coe_mul, map_mul, ConjAct.toConjAct_mul]
    exact relIndex_mul_smul_of_le (conjAct_smul_inf_le_of_mem_positiveSubmonoid a.property)
      (conjAct_smul_inf_le_of_mem_positiveSubmonoid b.property)

/-- The defining formula of the index character. -/
theorem positiveIndex_apply (a : K.positiveSubmonoid N N' φ) :
    K.positiveIndex N N' φ a = (ConjAct.toConjAct (φ a) • (K ⊓ N)).relIndex (K ⊓ N) :=
  (rfl)

/-- The index character is trivial on the elements of `K_M` that normalize `N`. -/
theorem positiveIndex_eq_one {a : K.positiveSubmonoid N N' φ} (ha : (a : M) ∈ K.comap φ)
    (haN : φ a ∈ normalizer (N : Set G)) : K.positiveIndex N N' φ a = 1 := by
  rw [positiveIndex_apply, relIndex_eq_one]
  intro n hn
  rw [mem_conjAct_smul_iff]
  exact ⟨K.mul_mem (K.mul_mem (K.inv_mem ha) hn.1) ha, (mem_normalizer_iff''.1 haN n).1 hn.2⟩

/-- If conjugation by the inverse of the positive element `a` maps `N` and `φ⁻¹(K)` into themselves,
then the index character at `a` is `[K : K ∩ a K a⁻¹]`, the number of left cosets of `K` in
`K φ(a) K`. -/
theorem HasIwahoriFactorization.positiveIndex_eq_relIndex (h : K.HasIwahoriFactorization N N' φ)
    (a : K.positiveSubmonoid N N' φ) (haK : ∀ m ∈ K.comap φ, (a : M)⁻¹ * m * a ∈ K.comap φ)
    (haN : ∀ n ∈ N, (φ a)⁻¹ * n * φ a ∈ N) :
    K.positiveIndex N N' φ a = (ConjAct.toConjAct (φ a) • K).relIndex K := by
  rw [positiveIndex_apply,
    relIndex_conjAct_smul_eq_of_subset_mul (h.subset_mul_conjAct_smul a.property haK) haN]

section PositiveIndexChar

variable {Δ : Submonoid M} {A : Type*} [NonAssocSemiring A]

variable (K N N' φ A) in
/-- **The index character** `a ↦ [K ∩ N : a (K ∩ N) a⁻¹]` of a submonoid `Δ` of positive elements of
`M`, with values in `A`. -/
noncomputable def positiveIndexChar (hΔ : Δ ≤ K.positiveSubmonoid N N' φ) : Δ →* A :=
  (Nat.castRingHom A : ℕ →* A).comp ((K.positiveIndex N N' φ).comp (Submonoid.inclusion hΔ))

/-- The index character of `Δ` is the restriction of `Subgroup.positiveIndex`. -/
theorem positiveIndexChar_apply (hΔ : Δ ≤ K.positiveSubmonoid N N' φ) (a : Δ) :
    K.positiveIndexChar N N' φ A hΔ a = K.positiveIndex N N' φ ⟨a, hΔ a.property⟩ :=
  (rfl)

/-- The index character of `Δ` is trivial on the elements of `K_M` that normalize `N`. -/
theorem positiveIndexChar_eq_one (hΔ : Δ ≤ K.positiveSubmonoid N N' φ) {a : Δ}
    (ha : (a : M) ∈ K.comap φ) (haN : φ a ∈ normalizer (N : Set G)) :
    K.positiveIndexChar N N' φ A hΔ a = 1 := by
  rw [positiveIndexChar_apply, positiveIndex_eq_one ha haN, Nat.cast_one]

/-- A left inverse of the value of the index character at an element of `K_M` that normalizes `N` is
equal to `1`. -/
theorem eq_one_of_mul_positiveIndexChar_eq_one (hΔ : Δ ≤ K.positiveSubmonoid N N' φ) {a : Δ}
    (ha : (a : M) ∈ K.comap φ) (haN : φ a ∈ normalizer (N : Set G)) {x : A}
    (hx : x * K.positiveIndexChar N N' φ A hΔ a = 1) : x = 1 := by
  rwa [positiveIndexChar_eq_one hΔ ha haN, mul_one] at hx

end PositiveIndexChar

end Subgroup
