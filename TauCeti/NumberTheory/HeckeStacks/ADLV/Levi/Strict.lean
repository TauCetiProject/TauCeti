/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.TwistedProduct
import Mathlib.Tactic.Group

/-!
# Bijectivity of the twisted-product comparison for strict inclusions

Let `F 0 ≥ F 1 ≥ ⋯` be a filtration of a subgroup `I = F 0` of a group `H` by subgroups normalized
by `I`, let `M` be a subgroup and let `U` and `V` be subgroups normalized by `M`. Suppose that every
element of `F r` is a product `u * a * v` of elements of `U ∩ F r`, `M ∩ F r` and `V ∩ F r`, and
that the map `(u, a, v) ↦ u * a * v` is injective on `U × M × V`. For an Iwahori subgroup `I` with
its filtration and a Levi subgroup `M`, the groups `U` and `V` are the unipotent radicals of two
opposite parabolic subgroups with Levi subgroup `M`.

Let `σ` be an injective endomorphism of `H`, let `w : H` and put `φ(x) = w * σ x * w⁻¹`. This file
shows that the comparison map

`I ×^J (J w σ(J)) → I w σ(I)`, `[i, m] ↦ i * m * (σ i)⁻¹`, `J = M ∩ I`,

is bijective when `φ` preserves `U`, `M` and `V` and moves the filtration strictly, in opposite
directions on the two sides: `φ(U ∩ F r) ⊆ U ∩ F (r + 1)` and `V ∩ F r ⊆ φ(V ∩ F (r + 1))`. This is
the case of a `P`-alcove element `w` for which the inclusions of affine root subgroups that define
the notion are all strict, and Lang's theorem plays no role in it.

The filtration is assumed to be separated, that is, `⋂ F r = 1`. Surjectivity also uses that it is
complete, that is, every product `g 0 * g 1 * ⋯` with `g k ∈ F k` converges. Both conditions are
expressed without a topology. In a complete Hausdorff group with closed subgroups `F r` that shrink
to the identity, convergence is `Subgroup.exists_tendsto_prod_and_forall_inv_mul_mem`, and for
closed `M`, `U` and `V` the factorizations are provided by
`TauCeti.ADLV.IsIwahoriFiltration.exists_mul_mul_eq`. Continuity of `σ` is not needed.

## Main results

* `TauCeti.ADLV.TwistedProduct.toCell_injective_of_strict`: injectivity, which does not use
  completeness.
* `TauCeti.ADLV.TwistedProduct.toCell_surjective_of_strict`: surjectivity.
* `TauCeti.ADLV.TwistedProduct.toCell_bijective_of_strict`: the comparison map is a bijection.

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. **146** (2010), 1339–1382, Theorem 2.1.2.
* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. **48** (2015), 647–665, Theorem 3.3.1.
-/

public section

open MonoidHom Subgroup

namespace TauCeti.ADLV

variable {H : Type*} [Group H] {σ : H →* H} {w : H} {F : ℕ → Subgroup H} {M U V : Subgroup H}

/-- Let `(u, a, v) ↦ u * a * v` be injective on `U × M × V`, and let every `F r` be the product of
its intersections with `U`, `M` and `V`. If `u * a * v` lies in `F r`, then so do its factors in
`U`, `M` and `V`. -/
private theorem mem_and_mem_and_mem_of_mul_mul_mem
    (hinj : Function.Injective fun p : U × M × V ↦ (p.1 * p.2.1 * p.2.2 : H))
    (hfac : ∀ r, ∀ x ∈ F r, ∃ u ∈ U ⊓ F r, ∃ a ∈ M ⊓ F r, ∃ v ∈ V ⊓ F r, u * a * v = x) {r : ℕ}
    {u a v : H} (hu : u ∈ U) (ha : a ∈ M) (hv : v ∈ V) (h : u * a * v ∈ F r) :
    u ∈ F r ∧ a ∈ F r ∧ v ∈ F r := by
  obtain ⟨u', hu', a', ha', v', hv', h'⟩ := hfac r _ h
  have := @hinj (⟨u', hu'.1⟩, ⟨a', ha'.1⟩, ⟨v', hv'.1⟩) (⟨u, hu⟩, ⟨a, ha⟩, ⟨v, hv⟩) h'
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
  exact ⟨this.1 ▸ hu'.2, this.2.1 ▸ ha'.2, this.2.2 ▸ hv'.2⟩

/-- The approximations in the contracting direction: with `Pₙ = p₀ ⋯ pₙ₋₁`, the factor of
`Pₙ⁻¹ * c * φ Pₙ` in `U` is an element `pₙ` of `F n`. The assumptions on `F`, `U`, `M` and `V` are
among those of `TauCeti.ADLV.TwistedProduct.toCell_surjective_of_strict`. -/
private theorem exists_seq_inv_prod_mul_mul_eq (hanti : Antitone F)
    (hconj : ∀ r, ∀ g ∈ F 0, ∀ x ∈ F r, g * x * g⁻¹ ∈ F r) (hMV : M ≤ normalizer V)
    (hfac : ∀ r, ∀ x ∈ F r, ∃ u ∈ U ⊓ F r, ∃ a ∈ M ⊓ F r, ∃ v ∈ V ⊓ F r, u * a * v = x)
    {φ : H →* H} (hU : ∀ r, ∀ x ∈ U ⊓ F r, φ x ∈ F (r + 1)) {c : H} (hc : c ∈ F 0) :
    ∃ s : ℕ → H × H × H,
      (∀ n, (s n).1 ∈ U ⊓ F n ∧ (s n).2.1 ∈ M ⊓ F 0 ∧ (s n).2.2 ∈ V ⊓ F 0) ∧
      ∀ n, ((List.range n).map fun n ↦ (s n).1).prod⁻¹ * c *
        φ ((List.range n).map fun n ↦ (s n).1).prod = (s n).1 * (s n).2.1 * (s n).2.2 := by
  have hF0 (r : ℕ) : F r ≤ F 0 := hanti r.zero_le
  have hMV' {a v : H} (ha : a ∈ M ⊓ F 0) (hv : v ∈ V ⊓ F 0) : a⁻¹ * v * a ∈ V ⊓ F 0 :=
    mem_inf.mpr ⟨(mem_normalizer_iff''.mp (hMV ha.1) v).mp hv.1,
      mul_mem (mul_mem (inv_mem ha.2) hv.2) ha.2⟩
  -- One step: the factor `p` in `U` moves one level down.
  have hstep (n : ℕ) (s : H × H × H) (hs : s.1 ∈ U ⊓ F n ∧ s.2.1 ∈ M ⊓ F 0 ∧ s.2.2 ∈ V ⊓ F 0) :
      ∃ s' : H × H × H, (s'.1 ∈ U ⊓ F (n + 1) ∧ s'.2.1 ∈ M ⊓ F 0 ∧ s'.2.2 ∈ V ⊓ F 0) ∧
        s.2.1 * s.2.2 * φ s.1 = s'.1 * s'.2.1 * s'.2.2 := by
    obtain ⟨p, a, v⟩ := s
    obtain ⟨hp, ha, hv⟩ := hs
    obtain ⟨p', hp', a', ha', v', hv', h⟩ :=
      hfac (n + 1) _ (hconj _ (a * v) (mul_mem ha.2 hv.2) _ (hU n p hp))
    refine ⟨(p', a' * a, a⁻¹ * v' * a * v), ⟨hp', mul_mem ⟨ha'.1, hF0 _ ha'.2⟩ ha,
      mul_mem (hMV' ha ⟨hv'.1, hF0 _ hv'.2⟩) hv⟩, ?_⟩
    calc a * v * φ p = a * v * φ p * (a * v)⁻¹ * (a * v) := by group
      _ = p' * (a' * a) * (a⁻¹ * v' * a * v) := by rw [← h]; group
  choose! next hnext hnext' using hstep
  obtain ⟨p₀, hp₀, a₀, ha₀, v₀, hv₀, h₀⟩ := hfac 0 c hc
  let s : ℕ → H × H × H := fun n ↦ n.rec (p₀, a₀, v₀) next
  have hs_zero : s 0 = (p₀, a₀, v₀) := rfl
  have hs_succ (n : ℕ) : s (n + 1) = next n (s n) := rfl
  have hs (n : ℕ) : (s n).1 ∈ U ⊓ F n ∧ (s n).2.1 ∈ M ⊓ F 0 ∧ (s n).2.2 ∈ V ⊓ F 0 := by
    induction n with
    | zero => rw [hs_zero]; exact ⟨hp₀, ha₀, hv₀⟩
    | succ n ih => rw [hs_succ]; exact hnext n _ ih
  let P (n : ℕ) : H := ((List.range n).map fun n ↦ (s n).1).prod
  refine ⟨s, hs, fun n ↦ ?_⟩
  induction n with
  | zero => simp [hs_zero, h₀]
  | succ n ih =>
    have : P (n + 1) = P n * (s n).1 := List.prod_range_succ (fun n ↦ (s n).1) n
    calc (P (n + 1))⁻¹ * c * φ (P (n + 1))
        = (s n).1⁻¹ * ((P n)⁻¹ * c * φ (P n)) * φ (s n).1 := by rw [this, map_mul]; group
      _ = (s n).2.1 * (s n).2.2 * φ (s n).1 := by rw [ih]; group
      _ = _ := by rw [hs_succ]; exact hnext' n _ (hs n)

/-- The contracting direction. If `φ` maps `U ⊓ F r` into `F (r + 1)`, then `c ∈ F 0` can be brought
into `(M ⊓ F 0) (V ⊓ F 0)` by an element of `U ⊓ F 0`. The assumptions on `F`, `U`, `M` and `V` are
those of `TauCeti.ADLV.TwistedProduct.toCell_surjective_of_strict`. -/
private theorem exists_inv_mul_mul_eq_mul (hanti : Antitone F)
    (hconj : ∀ r, ∀ g ∈ F 0, ∀ x ∈ F r, g * x * g⁻¹ ∈ F r) (hsep : ∀ x, (∀ r, x ∈ F r) → x = 1)
    (hcomplete : ∀ g : ℕ → H, (∀ k, g k ∈ F k) →
      ∃ x, ∀ k, ((List.range k).map g).prod⁻¹ * x ∈ F k)
    (hinj : Function.Injective fun p : U × M × V ↦ (p.1 * p.2.1 * p.2.2 : H))
    (hMV : M ≤ normalizer V)
    (hfac : ∀ r, ∀ x ∈ F r, ∃ u ∈ U ⊓ F r, ∃ a ∈ M ⊓ F r, ∃ v ∈ V ⊓ F r, u * a * v = x)
    {φ : H →* H} (hU : ∀ r, ∀ x ∈ U ⊓ F r, φ x ∈ F (r + 1)) {c : H} (hc : c ∈ F 0) :
    ∃ u ∈ U ⊓ F 0, ∃ a ∈ M ⊓ F 0, ∃ v ∈ V ⊓ F 0, u⁻¹ * c * φ u = a * v := by
  have hF0 (r : ℕ) : F r ≤ F 0 := hanti r.zero_le
  obtain ⟨s, hs, hP⟩ := exists_seq_inv_prod_mul_mul_eq hanti hconj hMV hfac hU hc
  set P : ℕ → H := fun n ↦ ((List.range n).map fun n ↦ (s n).1).prod
  have hPU (n : ℕ) : P n ∈ U := list_prod_mem fun y hy ↦ by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    exact (hs j).1.1
  -- The limit `x` of the products `P n` lies in `U`.
  obtain ⟨x, hx⟩ := hcomplete _ fun k ↦ (hs k).1.2
  have hx0 : x ∈ F 0 := by simpa using hx 0
  have hxU : x ∈ U := by
    obtain ⟨u, hu, a, ha, v, hv, rfl⟩ := hfac 0 x hx0
    have key (r : ℕ) := mem_and_mem_and_mem_of_mul_mul_mem hinj hfac
      (mul_mem (inv_mem (hPU r)) hu.1) ha.1 hv.1 (r := r) (by simpa [mul_assoc] using hx r)
    simpa [hsep a fun r ↦ (key r).2.1, hsep v fun r ↦ (key r).2.2] using hu.1
  -- The factor of `x⁻¹ * c * φ x` in `U` lies in every `F n`.
  have hφx : φ x ∈ F 0 := hF0 _ (hU 0 x ⟨hxU, hx0⟩)
  obtain ⟨u, hu, a, ha, v, hv, h⟩ := hfac 0 _ (mul_mem (mul_mem (inv_mem hx0) hc) hφx)
  refine ⟨x, ⟨hxU, hx0⟩, a, ha, v, hv, ?_⟩
  suffices hu1 : u = 1 by rw [← h, hu1, one_mul]
  refine hsep u fun n ↦ ?_
  obtain ⟨hp, ha', hv'⟩ := hs n
  set q := (s n).2.1 * (s n).2.2 with hq
  have hr : (P n)⁻¹ * x ∈ U ⊓ F n := mem_inf.mpr ⟨mul_mem (inv_mem (hPU n)) hxU, hx n⟩
  have hmem : u * (a * (s n).2.1⁻¹) * ((s n).2.1 * (v * (s n).2.2⁻¹) * (s n).2.1⁻¹) ∈ F n := by
    have : u * (a * (s n).2.1⁻¹) * ((s n).2.1 * (v * (s n).2.2⁻¹) * (s n).2.1⁻¹) =
        ((P n)⁻¹ * x)⁻¹ * (s n).1 * (q * φ ((P n)⁻¹ * x) * q⁻¹) := by
      calc _ = u * a * v * q⁻¹ := by rw [hq]; group
        _ = ((P n)⁻¹ * x)⁻¹ * ((P n)⁻¹ * c * φ (P n)) * φ ((P n)⁻¹ * x) * q⁻¹ := by
          rw [h, map_mul, map_inv]; group
        _ = _ := by rw [hP, hq]; group
    rw [this]
    exact mul_mem (mul_mem (inv_mem hr.2) hp.2)
      (hconj _ _ (mul_mem ha'.2 hv'.2) _ (hanti n.le_succ (hU n _ hr)))
  exact (mem_and_mem_and_mem_of_mul_mul_mem hinj hfac hu.1 (mul_mem ha.1 (inv_mem ha'.1))
    ((mem_normalizer_iff.mp (hMV ha'.1) _).mp (mul_mem hv.1 (inv_mem hv'.1))) hmem).1

/-- The expanding direction. If `φ` is injective and `V ⊓ F r` is contained in the image of
`V ⊓ F (r + 1)`, then every element `c` of `V ⊓ F 0` can be brought to `1` by an element of
`V ⊓ F 0`: the equation `z⁻¹ * c * φ z = 1` has a solution. The assumptions on `F`, `U`, `M` and `V`
are among those of `TauCeti.ADLV.TwistedProduct.toCell_surjective_of_strict`. -/
private theorem exists_map_eq_inv_mul (hanti : Antitone F) (hsep : ∀ x, (∀ r, x ∈ F r) → x = 1)
    (hcomplete : ∀ g : ℕ → H, (∀ k, g k ∈ F k) →
      ∃ x, ∀ k, ((List.range k).map g).prod⁻¹ * x ∈ F k)
    (hinj : Function.Injective fun p : U × M × V ↦ (p.1 * p.2.1 * p.2.2 : H))
    (hfac : ∀ r, ∀ x ∈ F r, ∃ u ∈ U ⊓ F r, ∃ a ∈ M ⊓ F r, ∃ v ∈ V ⊓ F r, u * a * v = x)
    {φ : H →* H} (hφ : Function.Injective φ)
    (hV : ∀ r, ∀ x ∈ V ⊓ F r, ∃ z ∈ V ⊓ F (r + 1), φ z = x) {c : H} (hc : c ∈ V ⊓ F 0) :
    ∃ z ∈ V ⊓ F 0, φ z = c⁻¹ * z := by
  choose! ψ hψ hφψ using hV
  let g : ℕ → H := fun n ↦ n.rec (ψ 0 c⁻¹) fun n ↦ ψ (n + 1)
  have hg_zero : g 0 = ψ 0 c⁻¹ := rfl
  have hg_succ (n : ℕ) : g (n + 1) = ψ (n + 1) (g n) := rfl
  have hg (n : ℕ) : g n ∈ V ⊓ F (n + 1) := by
    induction n with
    | zero => rw [hg_zero]; exact hψ 0 _ (inv_mem hc)
    | succ n ih => rw [hg_succ]; exact hψ _ _ ih
  have hφg (n : ℕ) : φ (g (n + 1)) = g n := by rw [hg_succ, hφψ _ _ (hg n)]
  set P : ℕ → H := fun n ↦ ((List.range n).map g).prod
  have hPsucc (n : ℕ) : P (n + 1) = P n * g n := List.prod_range_succ g n
  have hP (n : ℕ) : φ (P (n + 1)) = c⁻¹ * P n := by
    induction n with
    | zero => simpa [P, hg_zero] using hφψ 0 _ (inv_mem hc)
    | succ n ih => rw [hPsucc, map_mul, ih, hPsucc n, mul_assoc, hφg]
  have hPV (n : ℕ) : P n ∈ V := list_prod_mem fun y hy ↦ by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    exact (hg j).1
  obtain ⟨x, hx⟩ := hcomplete _ fun k ↦ hanti k.le_succ (hg k).2
  have hx0 : x ∈ F 0 := by simpa using hx 0
  have hxV : x ∈ V := by
    obtain ⟨u, hu, a, ha, v, hv, h⟩ := hfac 0 x⁻¹ (inv_mem hx0)
    have key (r : ℕ) := mem_and_mem_and_mem_of_mul_mul_mem hinj hfac hu.1 ha.1
      (mul_mem hv.1 (hPV r)) (r := r) (by
        rw [← mul_assoc, h]
        simpa using inv_mem (hx r))
    rw [← inv_mem_iff, ← h, hsep a fun r ↦ (key r).2.1, hsep u fun r ↦ (key r).1]
    simpa using hv.1
  -- The preimage `z` of `c⁻¹ * x` agrees with `x`, since both are limits of the products `P n`.
  obtain ⟨z, hzx⟩ : ∃ z, φ z = c⁻¹ * x :=
    ⟨_, hφψ 0 _ (mul_mem (inv_mem hc) (mem_inf.mpr ⟨hxV, hx0⟩))⟩
  have hzx' : z⁻¹ * x = 1 := hsep _ fun n ↦ by
    have hr : (P n)⁻¹ * x ∈ V ⊓ F n := mem_inf.mpr ⟨mul_mem (inv_mem (hPV n)) hxV, hx n⟩
    have : (P (n + 1))⁻¹ * z = ψ n ((P n)⁻¹ * x) := hφ <| by
      rw [hφψ _ _ hr, map_mul, map_inv, hP, hzx]
      group
    have h1 : (P (n + 1))⁻¹ * z ∈ F (n + 1) := this ▸ (hψ _ _ hr).2
    have h2 : z⁻¹ * x = ((P (n + 1))⁻¹ * z)⁻¹ * ((P (n + 1))⁻¹ * x) := by group
    exact h2 ▸ hanti n.le_succ (mul_mem (inv_mem h1) (hx (n + 1)))
  rw [inv_mul_eq_one] at hzx'
  exact ⟨x, ⟨hxV, hx0⟩, hzx' ▸ hzx⟩

/-- If `M` normalizes `K` and `F 0` normalizes every `F r`, then `M ⊓ F 0` normalizes `K ⊓ F r`. -/
private theorem inf_le_normalizer_inf (hconj : ∀ r, ∀ g ∈ F 0, ∀ x ∈ F r, g * x * g⁻¹ ∈ F r)
    {K : Subgroup H} (hK : M ≤ normalizer K) (r : ℕ) :
    M ⊓ F 0 ≤ normalizer (K ⊓ F r : Subgroup H) :=
  (inf_le_inf hK (le_normalizer_iff.mpr (hconj r))).trans inf_normalizer_le_normalizer_inf

namespace TwistedProduct

/-- **Injectivity of the comparison map for strict inclusions.** Let `σ` be injective and let `F` be
a separated sequence of subgroups normalized by `F 0`. Let `M` normalize `U` and `V`, let
`(u, a, v) ↦ u * a * v` be injective on `U × M × V`, and let `F 0` be the product
`(U ⊓ F 0) (M ⊓ F 0) (V ⊓ F 0)`. If `φ(x) = w * σ x * w⁻¹` maps `M ⊓ F 0` into `M`, `V ⊓ F 0` into
`V` and `U ⊓ F r` into `U ⊓ F (r + 1)`, and `V ⊓ F r` is contained in the image of `V ⊓ F (r + 1)`,
for every `r`, then the comparison map for `M ⊓ F 0 ≤ F 0` is injective. -/
theorem toCell_injective_of_strict (hconj : ∀ r, ∀ g ∈ F 0, ∀ x ∈ F r, g * x * g⁻¹ ∈ F r)
    (hsep : ∀ x, (∀ r, x ∈ F r) → x = 1)
    (hinj : Function.Injective fun p : U × M × V ↦ (p.1 * p.2.1 * p.2.2 : H))
    (hMU : M ≤ normalizer U) (hMV : M ≤ normalizer V)
    (hfac : ∀ x ∈ F 0, ∃ u ∈ U ⊓ F 0, ∃ a ∈ M ⊓ F 0, ∃ v ∈ V ⊓ F 0, u * a * v = x)
    (hσ : Function.Injective σ) (hwM : ∀ x ∈ M ⊓ F 0, w * σ x * w⁻¹ ∈ M)
    (hwV : ∀ x ∈ V ⊓ F 0, w * σ x * w⁻¹ ∈ V)
    (hU : ∀ r, ∀ x ∈ U ⊓ F r, w * σ x * w⁻¹ ∈ U ⊓ F (r + 1))
    (hV : ∀ r, ∀ x ∈ V ⊓ F r, ∃ z ∈ V ⊓ F (r + 1), w * σ z * w⁻¹ = x) :
    Function.Injective (toCell : TwistedProduct σ w (inf_le_right : M ⊓ F 0 ≤ F 0) → _) := by
  intro p q hpq
  induction p using TwistedProduct.ind with | h i m => ?_
  induction q using TwistedProduct.ind with | h i' m' => ?_
  obtain ⟨u, hu, a, ha, v, hv, huav, ham, hum, hvm⟩ := exists_eq_mul_mul_of_mul_mul_inv_eq hinj
    hMU hMV hfac hwM (fun x hx ↦ (hU 0 x hx).1) hwV
    (mul_mem (inv_mem i'.property) i.property) m.property m'.property
    (toCell_mk_eq_toCell_mk_iff.mp hpq)
  have hu1 : u = 1 := hsep u fun r ↦ And.right <| show u ∈ U ⊓ F r by
    induction r with
    | zero => exact hu
    | succ r ih =>
      rw [← hum]
      exact conj_mem_of_mem_twistedCell (inf_le_normalizer_inf hconj hMU r)
        (inf_le_normalizer_inf hconj hMU _) (hU r) m'.property ih
  have hv1 : v = 1 := hsep v fun r ↦ And.right <| show v ∈ V ⊓ F r by
    induction r with
    | zero => exact hv
    | succ r ih =>
      obtain ⟨z, hz, hzv⟩ := exists_conj_eq_of_mem_twistedCell
        (inf_le_normalizer_inf hconj hMV r) (inf_le_normalizer_inf hconj hMV _) (hV r) m.property ih
      have : z = v := hσ (mul_left_cancel (mul_right_cancel (hzv.trans hvm.symm)))
      exact this ▸ hz
  refine mk_eq_mk_iff.mpr ⟨a, ha, ?_, ham.symm⟩
  simpa [hu1, hv1, eq_inv_mul_iff_mul_eq] using huav

/-- **Surjectivity of the comparison map for strict inclusions.** Let `σ` be injective and let `F`
be a decreasing, separated and complete filtration by subgroups normalized by `F 0`. Let `M`
normalize `V`, let `(u, a, v) ↦ u * a * v` be injective on `U × M × V`, and let every `F r` be the
product `(U ⊓ F r) (M ⊓ F r) (V ⊓ F r)`. If `φ(x) = w * σ x * w⁻¹` maps `U ⊓ F r` into `F (r + 1)`,
and `V ⊓ F r` is contained in the image of `V ⊓ F (r + 1)`, for every `r`, then the comparison map
for `M ⊓ F 0 ≤ F 0` is surjective. The endomorphism `φ` need not preserve `M`. -/
theorem toCell_surjective_of_strict (hanti : Antitone F)
    (hconj : ∀ r, ∀ g ∈ F 0, ∀ x ∈ F r, g * x * g⁻¹ ∈ F r) (hsep : ∀ x, (∀ r, x ∈ F r) → x = 1)
    (hcomplete : ∀ g : ℕ → H, (∀ k, g k ∈ F k) →
      ∃ x, ∀ k, ((List.range k).map g).prod⁻¹ * x ∈ F k)
    (hinj : Function.Injective fun p : U × M × V ↦ (p.1 * p.2.1 * p.2.2 : H))
    (hMV : M ≤ normalizer V)
    (hfac : ∀ r, ∀ x ∈ F r, ∃ u ∈ U ⊓ F r, ∃ a ∈ M ⊓ F r, ∃ v ∈ V ⊓ F r, u * a * v = x)
    (hσ : Function.Injective σ)
    (hU : ∀ r, ∀ x ∈ U ⊓ F r, w * σ x * w⁻¹ ∈ F (r + 1))
    (hV : ∀ r, ∀ x ∈ V ⊓ F r, ∃ z ∈ V ⊓ F (r + 1), w * σ z * w⁻¹ = x) :
    Function.Surjective (toCell : TwistedProduct σ w (inf_le_right : M ⊓ F 0 ≤ F 0) → _) := by
  refine toCell_surjective_iff.mpr fun y hy ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_twistedCell_iff.mp hy
  obtain ⟨u, hu, a', ha', v, hv, h⟩ := exists_inv_mul_mul_eq_mul hanti hconj hsep hcomplete hinj
    hMV hfac (φ := (MulAut.conj w).toMonoidHom.comp σ) (by simpa using hU) (mul_mem hb ha)
  have hm : a' * w ∈ twistedCell σ (M ⊓ F 0) w :=
    (mul_mem_twistedCell_iff ha').mpr (self_mem_twistedCell ..)
  have hv' : a' * v * a'⁻¹ ∈ V ⊓ F 0 :=
    (mem_normalizer_iff.mp (inf_le_normalizer_inf hconj hMV 0 ha') v).mp hv
  obtain ⟨z, hz, hzc⟩ := exists_map_eq_inv_mul hanti hsep hcomplete hinj hfac
    (φ := (MulAut.conj (a' * w)).toMonoidHom.comp σ)
    (by simpa only [coe_comp, MulEquiv.coe_toMonoidHom] using (MulAut.conj _).injective.comp hσ)
    (fun r x hx ↦ by
      simpa [mul_assoc] using exists_conj_eq_of_mem_twistedCell
        (inf_le_normalizer_inf hconj hMV r) (inf_le_normalizer_inf hconj hMV _) (hV r) hm hx) hv'
  refine ⟨b⁻¹ * u * z, mul_mem (mul_mem (inv_mem hb) hu.2) hz.2, ?_⟩
  convert hm using 1
  simp only [coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h hzc
  calc σ.twistedConjugate (a * w * σ b) (b⁻¹ * u * z)
      = z⁻¹ * (u⁻¹ * (b * a) * (w * σ u * w⁻¹)) * w * σ z := by simp [mul_assoc]
    _ = z⁻¹ * (a' * v * a'⁻¹) * (a' * w * σ z * (a' * w)⁻¹) * (a' * w) := by rw [h]; group
    _ = a' * w := by rw [hzc]; group

/-- **Bijectivity of the comparison map for strict inclusions.** Let `σ` be injective and let `F` be
a decreasing, separated and complete filtration by subgroups normalized by `F 0`. Let `M` normalize
`U` and `V`, let `(u, a, v) ↦ u * a * v` be injective on `U × M × V`, and let every `F r` be the
product `(U ⊓ F r) (M ⊓ F r) (V ⊓ F r)`. If `φ(x) = w * σ x * w⁻¹` maps `M ⊓ F 0` into `M`,
`V ⊓ F 0` into `V` and `U ⊓ F r` into `U ⊓ F (r + 1)`, and `V ⊓ F r` is contained in the image of
`V ⊓ F (r + 1)`, for every `r`, then the comparison map for `M ⊓ F 0 ≤ F 0` is bijective. -/
theorem toCell_bijective_of_strict (hanti : Antitone F)
    (hconj : ∀ r, ∀ g ∈ F 0, ∀ x ∈ F r, g * x * g⁻¹ ∈ F r) (hsep : ∀ x, (∀ r, x ∈ F r) → x = 1)
    (hcomplete : ∀ g : ℕ → H, (∀ k, g k ∈ F k) →
      ∃ x, ∀ k, ((List.range k).map g).prod⁻¹ * x ∈ F k)
    (hinj : Function.Injective fun p : U × M × V ↦ (p.1 * p.2.1 * p.2.2 : H))
    (hMU : M ≤ normalizer U) (hMV : M ≤ normalizer V)
    (hfac : ∀ r, ∀ x ∈ F r, ∃ u ∈ U ⊓ F r, ∃ a ∈ M ⊓ F r, ∃ v ∈ V ⊓ F r, u * a * v = x)
    (hσ : Function.Injective σ) (hwM : ∀ x ∈ M ⊓ F 0, w * σ x * w⁻¹ ∈ M)
    (hwV : ∀ x ∈ V ⊓ F 0, w * σ x * w⁻¹ ∈ V)
    (hU : ∀ r, ∀ x ∈ U ⊓ F r, w * σ x * w⁻¹ ∈ U ⊓ F (r + 1))
    (hV : ∀ r, ∀ x ∈ V ⊓ F r, ∃ z ∈ V ⊓ F (r + 1), w * σ z * w⁻¹ = x) :
    Function.Bijective (toCell : TwistedProduct σ w (inf_le_right : M ⊓ F 0 ≤ F 0) → _) :=
  ⟨toCell_injective_of_strict hconj hsep hinj hMU hMV (hfac 0) hσ hwM hwV hU hV,
    toCell_surjective_of_strict hanti hconj hsep hcomplete hinj hMV hfac hσ
      (fun r x hx ↦ (hU r x hx).2) hV⟩

end TwistedProduct

end TauCeti.ADLV
