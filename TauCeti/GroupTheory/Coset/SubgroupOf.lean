/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Coset.Basic

/-!
# The coset space of a subgroup inside the coset space of the group

For subgroups `H` and `K` of a group `G`, the inclusion of `H` induces a map
`H ⧸ K.subgroupOf H → G ⧸ K`, sending the coset of `h` to the coset of `h`
(`Subgroup.quotientSubgroupOfToQuotient`). It is injective
(`Subgroup.quotientSubgroupOfToQuotient_injective`). The subgroup `K` need not be contained in `H`.
Mathlib's `Subgroup.quotientSubgroupOfEmbeddingOfLE` and `Subgroup.quotientSubgroupOfMapOfLE`
compare the coset spaces of two subgroups, not of a subgroup and the group.

For `M ≤ H` the fibre of the projection `G ⧸ M → G ⧸ H` over the coset of `k` is the translate by
`k` of the image of `H ⧸ M` (`Subgroup.quotientMapOfLE_eq_mk_iff`).

For right cosets, that is orbits of the left multiplication action, `Subgroup.quotientMk_out_mul`
says that the coset `K (h * g)` depends on `h : H` only through its coset in the orbit space of
`K.subgroupOf H`.

If a right `K`-invariant function on `G` is supported on finitely many left cosets of `K`, then on
every translate `g H` it is supported on finitely many cosets of `K.subgroupOf H`
(`Subgroup.finite_support_apply_mul_out`). The sum of a right `K`-invariant function over `g H`,
modulo `H ∩ K`, does not change when `g` is multiplied on the right by an element of `K` that
normalizes `H` (`Subgroup.finsum_apply_mul_mul_out_of_mem_normalizer`).

Let `φ : M →* G` be a homomorphism whose image normalizes a subgroup `N`, as for the Levi subgroup
and the unipotent radical of a parabolic subgroup, and suppose that `φ m * n ∈ K` only if `φ m ∈ K`.
Then the cosets of `K` that meet `φ(M) N` are indexed by pairs of a coset in `M` and one in `N`
(`Subgroup.mk_map_out_mul_out_injective`, `Subgroup.range_mk_map_out_mul_out`), and sums over them
with finitely many nonzero terms are iterated sums (`Subgroup.finsum_finsum_map_out_mul_out`). If
`N'` is a subgroup of `M` with the same two properties for a homomorphism `ψ : M' →* M`, then
`φ(N') N` has them for `φ ∘ ψ` (`Subgroup.map_comp_mem_normalizer_of_coe_eq_mul`,
`Subgroup.map_comp_mem_of_mul_mem_of_coe_eq_mul`).
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` induced by the inclusion of a subgroup `H` of `G`. -/
def quotientSubgroupOfToQuotient (K H : Subgroup G) (q : H ⧸ K.subgroupOf H) : G ⧸ K :=
  Quotient.map' (fun h : H ↦ (h : G)) (fun a b h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mem_subgroupOf] using h) q

/-- The induced map sends the coset of `h` to the coset of `h`. -/
@[simp]
theorem quotientSubgroupOfToQuotient_apply_mk (K H : Subgroup G) (h : H) :
    quotientSubgroupOfToQuotient K H (h : H ⧸ K.subgroupOf H) = ((h : G) : G ⧸ K) :=
  (rfl)

/-- The induced map is compatible with the projections `H → H ⧸ K.subgroupOf H` and `G → G ⧸ K`. -/
theorem quotientSubgroupOfToQuotient_comp_mk (K H : Subgroup G) :
    quotientSubgroupOfToQuotient K H ∘ (QuotientGroup.mk : H → H ⧸ K.subgroupOf H) =
      (QuotientGroup.mk : G → G ⧸ K) ∘ Subtype.val :=
  funext (quotientSubgroupOfToQuotient_apply_mk K H)

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` is injective. -/
theorem quotientSubgroupOfToQuotient_injective (K H : Subgroup G) :
    Function.Injective (quotientSubgroupOfToQuotient K H) := by
  intro a b
  induction a using QuotientGroup.induction_on with | _ a
  induction b using QuotientGroup.induction_on with | _ b
  simp [QuotientGroup.eq, mem_subgroupOf]

/-- **The fibres of the projection `G ⧸ M → G ⧸ H`** for `M ≤ H`: the fibre over the coset of `k` is
the translate by `k` of the image of `H ⧸ M`. -/
theorem quotientMapOfLE_eq_mk_iff {M H : Subgroup G} (h : M ≤ H) {c : G ⧸ M} {k : G} :
    quotientMapOfLE h c = k ↔
      ∃ q : H ⧸ M.subgroupOf H, k • quotientSubgroupOfToQuotient M H q = c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [quotientMapOfLE_apply_mk, eq_comm, QuotientGroup.eq]
  refine ⟨fun hk ↦ ⟨((⟨_, hk⟩ : H) : H ⧸ M.subgroupOf H), ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  · rw [quotientSubgroupOfToQuotient_apply_mk, MulAction.Quotient.smul_coe, smul_eq_mul,
      mul_inv_cancel_left]
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [quotientSubgroupOfToQuotient_apply_mk, MulAction.Quotient.smul_coe, smul_eq_mul,
      QuotientGroup.eq] at hq
    simpa [mul_assoc] using H.mul_mem x.property (h hq)

/-- For `M ≤ H`, the preimage in `G` of the image in `G ⧸ H` of a subset `C` of `G ⧸ M` is the union
over `H ⧸ M` of the preimages of `C` under the orbit maps. -/
theorem preimage_mk_image_quotientMapOfLE {M H : Subgroup G} (h : M ≤ H) (C : Set (G ⧸ M)) :
    (QuotientGroup.mk : G → G ⧸ H) ⁻¹' (quotientMapOfLE h '' C) =
      ⋃ q : H ⧸ M.subgroupOf H, (fun k : G ↦ k • quotientSubgroupOfToQuotient M H q) ⁻¹' C := by
  ext k
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, quotientMapOfLE_eq_mk_iff h]
  exact ⟨fun ⟨_, hc, q, hq⟩ ↦ ⟨q, hq ▸ hc⟩, fun ⟨q, hq⟩ ↦ ⟨_, hq, q, rfl⟩⟩

/-- The right coset `K (h * g)` depends on `h : H` only through the right coset of `h` for
`K.subgroupOf H`: the chosen representative of that coset gives the same coset. -/
@[to_additive /-- The right coset `K + (h + g)` depends on `h : H` only through the right coset of
`h` for `K.addSubgroupOf H`: the chosen representative of that coset gives the same coset. -/]
theorem quotientMk_out_mul {K H : Subgroup G} (h : H) (g : G) :
    Quotient.mk (MulAction.orbitRel K G)
        ((Quotient.mk (MulAction.orbitRel (K.subgroupOf H) H) h).out * g) =
      Quotient.mk (MulAction.orbitRel K G) (h * g) := by
  obtain ⟨a, ha⟩ := TauCeti.MulAction.exists_smul_out_eq (G := K.subgroupOf H) (y := h) rfl
  refine (Quotient.sound
    (MulAction.mem_orbit_iff.2 ⟨⟨(a : H), mem_subgroupOf.1 a.property⟩, ?_⟩)).symm
  conv_rhs => rw [← ha]
  simp [Subgroup.smul_def, mul_assoc]

/-- Let `f` be right `K`-invariant and supported on finitely many left cosets of `K`. For a subgroup
`H` and `g : G`, only finitely many cosets of `K.subgroupOf H` in `H` contribute to the sum of
`f (g * h)` over `h ∈ H ⧸ K.subgroupOf H`. -/
@[to_additive /-- Let `f` be right `K`-invariant and supported on finitely many left cosets of `K`.
For a subgroup `H` and `g : G`, only finitely many cosets of `K.addSubgroupOf H` in `H` contribute
to the sum of `f (g + h)` over `h ∈ H ⧸ K.addSubgroupOf H`. -/]
theorem finite_support_apply_mul_out {A : Type*} [Zero A] {K : Subgroup G}
    {f : G → A} (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (Function.support fun q : G ⧸ K ↦ f q.out).Finite) (H : Subgroup G) (g : G) :
    (Function.support fun h : H ⧸ K.subgroupOf H ↦ f (g * (h.out : G))).Finite := by
  refine ((QuotientGroup.finite_support_comp_inv_mul hf hf_fin g⁻¹).preimage
    (f := fun h : H ⧸ K.subgroupOf H ↦ ((h.out : G) : G ⧸ K)) fun _ _ _ _ h ↦
      QuotientGroup.eq_of_out_inv_mul_out_mem (QuotientGroup.eq.1 h)).subset fun h hh ↦ ?_
  have hout := QuotientGroup.apply_out_mk (H := K) (f := fun x ↦ f (g * x))
    (fun x k hk ↦ by rw [← mul_assoc, hf _ k hk]) (h.out : G)
  simpa only [Set.mem_preimage, Function.mem_support, inv_inv, hout] using hh

/-- Let `f` be right `K`-invariant. The sum of `f` over `g H`, modulo `H ∩ K`, does not change when
`g` is multiplied on the right by an element of `K` that normalizes the subgroup `H`. -/
theorem finsum_apply_mul_mul_out_of_mem_normalizer {A : Type*} [AddCommMonoid A] {K : Subgroup G}
    {f : G → A} (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) {H : Subgroup G} (g : G) {k : G} (hk : k ∈ K)
    (hkH : k ∈ normalizer (H : Set G)) :
    ∑ᶠ u : H ⧸ K.subgroupOf H, f (g * k * u.out) = ∑ᶠ u : H ⧸ K.subgroupOf H, f (g * u.out) := by
  let e : H ≃* H := H.normalizerMonoidHom ⟨k, hkH⟩
  -- by definition, `H.normalizerMonoidHom` sends `k` to conjugation by `k`
  have he (x : H) : (e x : G) = k * x * k⁻¹ := rfl
  have hbij := mk_mulEquiv_out_bijective (H := K.subgroupOf H) (H' := K.subgroupOf H) e fun x ↦ by
    rw [mem_subgroupOf, mem_subgroupOf, he, K.mul_mem_cancel_right (inv_mem hk),
      K.mul_mem_cancel_left hk]
  refine finsum_eq_of_bijective _ hbij fun u ↦ ?_
  rw [QuotientGroup.apply_out_mk (f := fun x : H ↦ f (g * x)) (fun x l hl ↦ by
      rw [coe_mul, ← mul_assoc, hf _ _ (mem_subgroupOf.1 hl)]) (e u.out),
    he, ← mul_assoc, ← mul_assoc, hf _ _ (inv_mem hk)]

section Factorization

open scoped Pointwise

variable {M : Type*} [Group M] {φ : M →* G} {J : Subgroup M} {N K : Subgroup G}

/-- **Uniqueness in a factorization of cosets.** Let `φ : M →* G` and let `φ(M)` normalize the
subgroup `N` of `G`. If `φ m * n ∈ K` with `n ∈ N` implies `m ∈ J`, then the products
`φ m.out * n.out` of representatives of the cosets in `M ⧸ J` and `N ⧸ (N ∩ K)` lie in distinct
cosets of `K`. -/
theorem mk_map_out_mul_out_injective (hN : ∀ m, φ m ∈ normalizer (N : Set G))
    (hK : ∀ m, ∀ n ∈ N, φ m * n ∈ K → m ∈ J) :
    Function.Injective fun i : (M ⧸ J) × (N ⧸ K.subgroupOf N) ↦
      ((φ i.1.out * i.2.out : G) : G ⧸ K) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ h
  have h' : (φ a.out * u.out)⁻¹ * (φ b.out * v.out) ∈ K := QuotientGroup.eq.1 h
  obtain rfl : a = b := by
    rw [← a.out_eq', ← b.out_eq', QuotientGroup.eq]
    refine hK _ _ (mul_mem ((mem_normalizer_iff''.1 (hN (a.out⁻¹ * b.out)) _).1
      (inv_mem u.out.property)) v.out.property) ?_
    simpa [mul_assoc] using h'
  exact Prod.ext rfl (QuotientGroup.eq_of_out_inv_mul_out_mem (by simpa [mul_assoc] using h'))

/-- Let `φ : M →* G` map `J` into `K` and let `φ(J)` normalize the subgroup `N` of `G`. The cosets
of the products `φ m.out * n.out` of representatives of the cosets in `M ⧸ J` and `N ⧸ (N ∩ K)` are
all the cosets of `K` that meet `φ(M) N`. -/
theorem range_mk_map_out_mul_out (hN : ∀ j ∈ J, φ j ∈ normalizer (N : Set G))
    (hJ : ∀ m ∈ J, φ m ∈ K) :
    Set.range (fun i : (M ⧸ J) × (N ⧸ K.subgroupOf N) ↦ ((φ i.1.out * i.2.out : G) : G ⧸ K)) =
      QuotientGroup.mk '' (Set.range φ * (N : Set G)) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact Set.mem_image_of_mem _ (Set.mul_mem_mul ⟨_, rfl⟩ i.2.out.property)
  · rintro _ ⟨_, ⟨_, ⟨m, rfl⟩, n, hn, rfl⟩, rfl⟩
    obtain ⟨⟨j, hj⟩, hm⟩ := QuotientGroup.mk_out_eq_mul J m
    have hn' : φ j⁻¹ * n * (φ j⁻¹)⁻¹ ∈ N := (mem_normalizer_iff.1 (hN _ (inv_mem hj)) n).1 hn
    obtain ⟨⟨k, hk⟩, hk'⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf N) ⟨_, hn'⟩
    refine ⟨(m, (⟨_, hn'⟩ : N)), QuotientGroup.eq.2 ?_⟩
    dsimp only
    rw [hm, hk']
    simpa [mul_assoc] using mul_mem (inv_mem (mem_subgroupOf.1 hk)) (inv_mem (hJ j hj))

/-- **A sum over cosets as an iterated sum along a factorization.** Let `φ : M →* G` and let `φ(M)`
normalize the subgroup `N` of `G`, and suppose that `φ m * n ∈ K` with `n ∈ N` exactly when `m ∈ J`
and `n ∈ K`. Let `θ : Q →* G` be a homomorphism with `φ(M) N K = θ(Q) K` and let `L` be the preimage
of `K` in `Q`. Let `F` be a right `K`-invariant function on `G` such that `F ∘ θ` is supported on
finitely many cosets of `L`. Then the sum of `F ∘ θ` over `Q ⧸ L` is the iterated sum of `F` over
`M ⧸ J` and `N ⧸ (N ∩ K)`. For `Q = G` and `θ = id` the condition is `G = φ(M) N K`. -/
theorem finsum_finsum_map_out_mul_out {Q A : Type*} [Group Q] [AddCommMonoid A] {θ : Q →* G}
    {L : Subgroup Q} (hN : ∀ m, φ m ∈ normalizer (N : Set G)) (hJ : ∀ m ∈ J, φ m ∈ K)
    (hK : ∀ m, ∀ n ∈ N, φ m * n ∈ K → m ∈ J) (hL : ∀ q, q ∈ L ↔ θ q ∈ K)
    (h : Set.range φ * (N : Set G) * K = Set.range θ * K) {F : G → A}
    (hF : ∀ g, ∀ k ∈ K, F (g * k) = F g)
    (hfin : (Function.support fun q : Q ⧸ L ↦ F (θ q.out)).Finite) :
    ∑ᶠ m : M ⧸ J, ∑ᶠ n : N ⧸ K.subgroupOf N, F (φ m.out * n.out) =
      ∑ᶠ q : Q ⧸ L, F (θ q.out) := by
  obtain rfl : L = K.comap θ := Subgroup.ext hL
  let ι := TauCeti.QuotientGroup.mapComap θ K
  have hinj := mk_map_out_mul_out_injective hN hK
  have hinjι : Function.Injective ι := TauCeti.QuotientGroup.injective_mapComap θ K
  have hout (g : G) : F (g : G ⧸ K).out = F g := QuotientGroup.apply_out_mk hF g
  have hι (q : Q ⧸ K.comap θ) : F (ι q).out = F (θ q.out) := by
    rw [← hout (θ q.out), ← TauCeti.QuotientGroup.mapComap_mk, QuotientGroup.out_eq']
  have hrange : Set.range (fun i : (M ⧸ J) × (N ⧸ K.subgroupOf N) ↦
      ((φ i.1.out * i.2.out : G) : G ⧸ K)) = Set.range ι := by
    rw [range_mk_map_out_mul_out (fun j _ ↦ hN j) hJ,
      ← (QuotientGroup.mk_surjective (s := K.comap θ)).range_comp,
      TauCeti.QuotientGroup.mapComap_comp_mk, Set.range_comp,
      ← (Set.preimage_injective.2 (QuotientGroup.mk_surjective (s := K))).eq_iff,
      QuotientGroup.preimage_image_mk_eq_mul, QuotientGroup.preimage_image_mk_eq_mul, h]
  simp only [← hι] at hfin ⊢
  calc
    _ = ∑ᶠ i : (M ⧸ J) × (N ⧸ K.subgroupOf N), F (φ i.1.out * i.2.out) := by
      refine (finsum_curry (fun i ↦ F (φ i.1.out * i.2.out))
        (((hfin.image ι).preimage hinj.injOn).subset fun i hi ↦ ?_)).symm
      obtain ⟨q, hq⟩ := hrange.subset (Set.mem_range_self i)
      exact ⟨q, by simpa only [Function.mem_support, hq, hout] using hi, hq⟩
    _ = ∑ᶠ x ∈ Set.range ι, F x.out := by
      rw [← hrange, finsum_mem_range hinj]
      simp only [hout]
    _ = _ := finsum_mem_range hinjι

/-- **Normalizers in stages.** Let `φ : M →* G` and `ψ : M' →* M`, and let `N ≤ G` and `N' ≤ M` be
subgroups normalized by `φ(M)` and `ψ(M')`. If `N'' = φ(N') N` is a subgroup of `G`, it is
normalized by `φ(ψ(M'))`. -/
theorem map_comp_mem_normalizer_of_coe_eq_mul {M' : Type*} [Group M'] {ψ : M' →* M}
    {N' : Subgroup M} {N'' : Subgroup G} (hN : ∀ m, φ m ∈ normalizer (N : Set G))
    (hN' : ∀ m, ψ m ∈ normalizer (N' : Set M)) (h : (N'' : Set G) = φ '' N' * (N : Set G))
    (m : M') : φ.comp ψ m ∈ normalizer (N'' : Set G) := by
  suffices H : (φ.comp ψ).range ≤ normalizer (N'' : Set G) from H ⟨m, rfl⟩
  refine le_normalizer_iff.2 ?_
  rintro _ ⟨m, rfl⟩ x hx
  obtain ⟨_, ⟨n', hn', rfl⟩, n, hn, rfl⟩ := Set.mem_mul.1 (h.subset hx)
  refine h.superset (Set.mem_mul.2 ⟨φ (ψ m * n' * (ψ m)⁻¹),
    ⟨_, (mem_normalizer_iff.1 (hN' m) n').1 hn', rfl⟩, φ (ψ m) * n * (φ (ψ m))⁻¹,
    (mem_normalizer_iff.1 (hN (ψ m)) n).1 hn, ?_⟩)
  simp [mul_assoc]

/-- Let `φ : M →* G` and `ψ : M' →* M`, and let `N ≤ G`, `N' ≤ M` and `N'' ≤ G` be subgroups with
`N'' = φ(N') N`. If `φ m * n ∈ K` with `n ∈ N` only if `φ m ∈ K`, and `ψ m * n ∈ φ⁻¹(K)` with
`n ∈ N'` only if `ψ m ∈ φ⁻¹(K)`, then `φ (ψ m) * n ∈ K` with `n ∈ N''` only if `φ (ψ m) ∈ K`. -/
theorem map_comp_mem_of_mul_mem_of_coe_eq_mul {M' : Type*} [Group M'] {ψ : M' →* M}
    {N' : Subgroup M} {N'' : Subgroup G} (hK : ∀ m, ∀ n ∈ N, φ m * n ∈ K → φ m ∈ K)
    (hK' : ∀ m, ∀ n ∈ N', ψ m * n ∈ K.comap φ → ψ m ∈ K.comap φ)
    (h : (N'' : Set G) = φ '' N' * (N : Set G)) (m : M') (x : G) (hx : x ∈ N'')
    (hmx : φ.comp ψ m * x ∈ K) : φ.comp ψ m ∈ K := by
  obtain ⟨_, ⟨n', hn', rfl⟩, n, hn, rfl⟩ := h.subset hx
  exact hK' m n' hn' (hK _ n hn (by simpa [mul_assoc] using hmx))

end Factorization

end Subgroup
