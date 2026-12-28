/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.SpincAdmissibility

/-!
# Strong admissibility

Strong admissibility restricts periodic domains using the Maslov index of a chosen generator.
For a nonzero periodic domain of nonnegative index `2m`, some region must have multiplicity
greater than `m`. We use the rational half-index because the abstract region system accepts
an arbitrary Euler-characteristic function; on a geometric Heegaard diagram this is the usual
integer-valued condition. In particular, an index-zero periodic domain has both positive and
negative coefficients, so strong admissibility at `x` implies weak admissibility at `x`
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt`).

Through weak admissibility at the terminal generator `y`, this makes nonnegative domains from
`x` to `y` with fixed basepoint multiplicities and fixed Maslov index finite
(`HeegaardRegionSystem.WeaklyAdmissibleAt.finite_setOf_isDomainBetween_basepoint_eq_nonneg_index`).
In a singly pointed diagram of a closed surface, strong admissibility at `y` gives more: the
nonnegative domains from `x` to `y` with fixed Maslov index are finite whatever their basepoint
multiplicity. A domain from `y` to itself is a periodic domain plus `n_z` copies of the whole
surface `Σ`, which has Maslov index two, so strong admissibility at `y` is the statement that
no nonzero nonnegative domain from `y` to itself has Maslov index zero, and Dickson's lemma turns
this into finiteness. This is the finiteness needed for differentials that count holomorphic
disks of every basepoint multiplicity, recording `n_z` as a power of a formal variable `U`.

The same holds in a multipointed diagram with basepoints `z₁, …, z_b` in distinct components of
`Σ - α`, each a sphere with holes, as in a balanced diagram of a closed `3`-manifold. There a
domain from `y` to itself is a periodic domain plus `n_{zᵢ}` copies of the domain `A(zᵢ)` of the
component of each basepoint (`TauCeti.LowDimTopology.Heegaard.AlphaComponent`), which has Maslov
index two, so strong admissibility at `y` again excludes nonzero nonnegative domains from `y` to
itself of Maslov index zero, whatever their multiplicities at the basepoints. Both cases are
instances of one statement
(`HeegaardRegionSystem.StronglyAdmissible.eq_zero_of_sub_mem_periodicDomains`): a nonnegative
index-zero domain `E` from `y` to itself which is a periodic domain plus a domain `F` with
`0 ≤ F ≤ k` and Maslov index `2 k` vanishes. In the multipointed case this is the finiteness behind
the differentials that record the multiplicity at each basepoint `zᵢ` by its own variable `U_i`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.StronglyAdmissible`: every nonzero periodic domain of
  nonnegative Maslov index `2m` has a coefficient greater than `m`.

## Main results

* `TauCeti.HeegaardRegionSystem.StronglyAdmissible.weaklyAdmissibleAt`: strong admissibility
  at a generator implies weak admissibility there.
* `TauCeti.HeegaardRegionSystem.StronglyAdmissible.eq_zero_of_sub_mem_periodicDomains`: a
  nonnegative index-zero domain from `y` to itself which is a periodic domain plus a domain `F`
  with `0 ≤ F ≤ k` of Maslov index `2 k` is zero.
* `HeegaardRegionSystem.finite_setOf_isDomainBetween_nonneg_index_of_forall_isDomainBetween_self`:
  if the only nonnegative index-zero domain from `y` to itself is zero, the nonnegative domains
  from `x` to `y` of each Maslov index are finite.
* `TauCeti.HeegaardRegionSystem.stronglyAdmissible_iff_forall_isDomainBetween_self`: in a singly
  pointed diagram, strong admissibility at `y` says that the only nonnegative domain from `y` to
  itself of Maslov index zero is zero.
* `TauCeti.HeegaardRegionSystem.StronglyAdmissible.finite_setOf_isDomainBetween_nonneg_index`:
  in a singly pointed diagram, strong admissibility at `y` makes the nonnegative domains from `x`
  to `y` of each Maslov index finite.
* `TauCeti.HeegaardRegionSystem.stronglyAdmissible_iff_forall_finite`: conversely, this
  finiteness characterizes strong admissibility at `y`.
* `StronglyAdmissible.eq_zero_of_isDomainBetween_self_of_alphaComponent` and
  `StronglyAdmissible.finite_setOf_isDomainBetween_nonneg_index_of_alphaComponent`, in the
  namespace `TauCeti.HeegaardRegionSystem`: the same two consequences of strong admissibility at
  `y` in a multipointed diagram whose basepoints lie in distinct sphere-with-holes components of
  `Σ - α`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.2: Definition 4.10 (strong
  admissibility for a spin^c structure) and Lemmas 4.13–4.14 (finiteness of nonnegative classes
  in admissible diagrams).
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3 (admissibility of multipointed
  Heegaard diagrams and the finiteness of their counts).
-/

public section

namespace TauCeti.HeegaardRegionSystem

variable {n : ℕ} {Point Region Basepoint : Type*}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [Fintype Region] [DecidableEq Region]

variable (H) in
/-- Strong admissibility at a generator `x`: every nonzero periodic domain `P` of nonnegative
Maslov index has a coefficient strictly greater than half its index. The Euler characteristics
of the regions are supplied by `χ`. -/
def StronglyAdmissible (χ : Region → ℤ) (x : H.Generator) : Prop :=
  ∀ P ∈ H.periodicDomains, P ≠ 0 → 0 ≤ H.maslovIndex χ x x P →
    ∃ r, H.maslovIndex χ x x P / 2 < (P r : ℚ)

/-- Strong admissibility at `x` means every nonzero periodic domain of nonnegative Maslov
index has a coefficient strictly greater than half its index. -/
theorem stronglyAdmissible_iff {χ : Region → ℤ} {x : H.Generator} :
    H.StronglyAdmissible χ x ↔
      ∀ P ∈ H.periodicDomains, P ≠ 0 → 0 ≤ H.maslovIndex χ x x P →
        ∃ r, H.maslovIndex χ x x P / 2 < (P r : ℚ) := Iff.rfl

/-- Strong admissibility has the same value at generators joined by a domain: the Maslov
index of a periodic domain is independent of the generator within that class. -/
theorem stronglyAdmissible_iff_of_isDomainBetween {χ : Region → ℤ} {x y : H.Generator}
    {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    H.StronglyAdmissible χ x ↔ H.StronglyAdmissible χ y := by
  constructor
  · intro h P hP hne hidx
    have hμ := hD.maslovIndex_self_eq χ (H.isDomainBetween_self_iff.mpr hP).1
    rw [← hμ] at hidx ⊢
    exact h P hP hne hidx
  · intro h P hP hne hidx
    have hμ := hD.maslovIndex_self_eq χ (H.isDomainBetween_self_iff.mpr hP).1
    rw [hμ] at hidx ⊢
    exact h P hP hne hidx

/-- A strongly admissible diagram at `x` is weakly admissible at `x`: an index-zero periodic
domain `P` must have a coefficient greater than zero, and so must `-P`. -/
theorem StronglyAdmissible.weaklyAdmissibleAt {χ : Region → ℤ} {x : H.Generator}
    (hH : H.StronglyAdmissible χ x) : H.WeaklyAdmissibleAt χ x := by
  refine weaklyAdmissibleAt_def.mpr fun P hP hindex hne => ?_
  obtain ⟨r, hr⟩ := hH P hP hne (by simp [hindex])
  have hnegindex : H.maslovIndex χ x x (-P) = 0 := by
    rw [map_neg, hindex]
    exact neg_zero
  obtain ⟨s, hs⟩ := hH (-P) (H.periodicDomains.neg_mem hP)
    (by simpa using hne) (hnegindex ▸ le_refl _)
  simp only [hindex, zero_div] at hr
  simp only [hnegindex, zero_div] at hs
  refine ⟨⟨r, by exact_mod_cast hr⟩, ⟨s, ?_⟩⟩
  have hsInt : (0 : ℤ) < -P s := by exact_mod_cast hs
  exact neg_pos.mp hsInt

section Finiteness

variable {χ : Region → ℤ} {x y : H.Generator} {E : Region → ℤ}

variable (H) in
/-- The domains from `y` to itself of Maslov index zero at `y`; any two nonnegative domains from
`x` to `y` of the same Maslov index differ by one of them. -/
private def selfDomainsIndexZero (χ : Region → ℤ) (y : H.Generator) :
    AddSubgroup (Region → ℤ) where
  carrier := {E | H.IsDomainBetween y y E ∧ H.maslovIndex χ y y E = 0}
  add_mem' {E F} hE hF :=
    ⟨hE.1.add hF.1, by rw [hE.1.maslovIndex_add χ hF.1, hE.2, hF.2, add_zero]⟩
  zero_mem' := ⟨isDomainBetween_zero y, map_zero _⟩
  neg_mem' {E} hE := ⟨hE.1.neg, by rw [maslovIndex_neg, hE.2, neg_zero]⟩

private theorem mem_selfDomainsIndexZero :
    E ∈ H.selfDomainsIndexZero χ y ↔ H.IsDomainBetween y y E ∧ H.maslovIndex χ y y E = 0 :=
  Iff.rfl

/-- **Strong admissibility excludes nonnegative index-zero domains from `y` to itself.** Let the
diagram be strongly admissible at `y`, and let `E` be a nonnegative domain of Maslov index zero at
`y` which is a periodic domain plus a domain `F` with `0 ≤ F ≤ k` and Maslov index `2 k` at `y`.
Then `E = 0`. In a singly pointed diagram `F` is `n_z(E)` copies of the whole surface; in a
multipointed one it is `n_{zᵢ}(E)` copies of the domain of the component of `Σ - α` containing
each basepoint `zᵢ`. -/
theorem StronglyAdmissible.eq_zero_of_sub_mem_periodicDomains (hH : H.StronglyAdmissible χ y)
    {F : Region → ℤ} {k : ℤ} (hE₀ : 0 ≤ E) (hμ : H.maslovIndex χ y y E = 0)
    (hEF : E - F ∈ H.periodicDomains) (hF₀ : 0 ≤ F) (hFk : ∀ r, F r ≤ k)
    (hμF : H.maslovIndex χ y y F = 2 * k) : E = 0 := by
  -- The periodic domain `F - E` has index `2 k` and every coefficient at most `k`.
  have hμQ : H.maslovIndex χ y y (-(E - F)) = 2 * k := by
    rw [map_neg, map_sub, hμ, hμF]
    ring
  have hQ : E - F = 0 := by
    by_contra hne
    obtain ⟨r₀, -⟩ := Function.ne_iff.mp hne
    have hk : (0 : ℚ) ≤ k := by exact_mod_cast (hF₀ r₀).trans (hFk r₀)
    obtain ⟨r, hr⟩ := hH _ (neg_mem hEF) (neg_ne_zero.mpr hne) (by rw [hμQ]; positivity)
    rw [hμQ] at hr
    have hEr : (0 : ℚ) ≤ E r := by exact_mod_cast hE₀ r
    have hFr : (F r : ℚ) ≤ k := by exact_mod_cast hFk r
    simp only [Pi.neg_apply, Pi.sub_apply, neg_sub, Int.cast_sub] at hr
    linarith
  -- So `E = F`, whose index `2 k` is that of `E`, zero; then `0 ≤ F ≤ 0`.
  rw [sub_eq_zero] at hQ
  subst hQ
  have hk : k = 0 := by
    have h2k : (2 * k : ℚ) = 0 := hμF.symm.trans hμ
    exact_mod_cast (mul_eq_zero.mp h2k).resolve_left two_ne_zero
  exact funext fun r => le_antisymm (by simpa [hk] using hFk r) (hE₀ r)

/-- If the only nonnegative domain from `y` to itself of Maslov index zero is zero, then only
finitely many nonnegative domains connect `x` to `y` with prescribed Maslov index `m`: any two of
them differ by a domain from `y` to itself of Maslov index zero. Strong admissibility at `y`
supplies the hypothesis, both in a singly pointed diagram
(`TauCeti.HeegaardRegionSystem.StronglyAdmissible.eq_zero_of_isDomainBetween_self`) and in a
multipointed one (`StronglyAdmissible.eq_zero_of_isDomainBetween_self_of_alphaComponent`). -/
theorem finite_setOf_isDomainBetween_nonneg_index_of_forall_isDomainBetween_self
    (h : ∀ E, H.IsDomainBetween y y E → 0 ≤ E → H.maslovIndex χ y y E = 0 → E = 0)
    (x : H.Generator) (m : ℚ) :
    {D : Region → ℤ | H.IsDomainBetween x y D ∧ 0 ≤ D ∧ H.maslovIndex χ x y D = m}.Finite :=
  AddSubgroup.finite_of_forall_sub_mem (P := H.selfDomainsIndexZero χ y)
    (fun E hE hE₀ => h E (mem_selfDomainsIndexZero.mp hE).1 hE₀ (mem_selfDomainsIndexZero.mp hE).2)
    (fun _ hD => hD.2.1) fun D ⟨hD, _, hDm⟩ D' ⟨hD', _, hD'm⟩ => by
      rw [mem_selfDomainsIndexZero, sub_eq_neg_add]
      refine ⟨hD.neg.add hD', ?_⟩
      rw [hD.neg.maslovIndex_add χ hD', maslovIndex_neg, hDm, hD'm, neg_add_cancel]

section SinglyPointed

variable [Subsingleton Basepoint] (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ))
include hχ

/-- In a singly pointed diagram of a closed surface of genus `n` that is strongly admissible at
`y`, the only nonnegative domain from `y` to itself of Maslov index zero is zero. Unlike weak
admissibility at `y`, which only excludes such domains with multiplicity zero at the basepoint,
this excludes them for every basepoint multiplicity. -/
theorem StronglyAdmissible.eq_zero_of_isDomainBetween_self (hH : H.StronglyAdmissible χ y)
    (hE : H.IsDomainBetween y y E) (hE₀ : 0 ≤ E) (hμ : H.maslovIndex χ y y E = 0) : E = 0 := by
  -- Write `E = Q + m Σ` with `Q` periodic and `m ≥ 0`; the whole surface `Σ` has index two.
  obtain ⟨m, hm, hQ⟩ := hE.exists_nonneg_sub_smul_one_mem_periodicDomains hE₀
  refine hH.eq_zero_of_sub_mem_periodicDomains (k := m) hE₀ hμ hQ (fun _ => by simpa using hm)
    (fun _ => by simp) ?_
  rw [map_zsmul, maslovIndex_one_eq_two hχ, zsmul_eq_mul, mul_comm]

/-- A singly pointed diagram of a closed surface of genus `n` is strongly admissible at `y`
exactly when its only nonnegative domain from `y` to itself of Maslov index zero is zero. If a
nonzero periodic domain `P` of index `2m ≥ 0` has every coefficient at most `m`, then a multiple
of `m Σ - P` is a nonzero nonnegative domain of index zero from `y` to itself. -/
theorem stronglyAdmissible_iff_forall_isDomainBetween_self [Nonempty Basepoint] :
    H.StronglyAdmissible χ y ↔ ∀ E, H.IsDomainBetween y y E → 0 ≤ E →
      H.maslovIndex χ y y E = 0 → E = 0 := by
  refine ⟨fun hH E => hH.eq_zero_of_isDomainBetween_self hχ, fun h P hP hne _ => ?_⟩
  obtain ⟨z⟩ := ‹Nonempty Basepoint›
  by_contra hcon
  push Not at hcon
  -- The index of `P` is `k / 4`, so `E = k Σ - 8 P` is nonnegative of index zero.
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (H.maslovIndex_mem_zmultiples_inv_four χ y y P)
  rw [zsmul_eq_mul] at hk
  have hE : H.IsDomainBetween y y (k • 1 - (8 : ℤ) • P) := by
    obtain ⟨-, hα, hβ⟩ := mem_periodicDomains_iff.mp hP
    simp only [isDomainBetween_iff, sub_self, map_sub, map_zsmul, alphaBoundary_one,
      betaBoundary_one, hα, hβ, smul_zero, map_zero, and_self]
  have hE₀ : 0 ≤ k • (1 : Region → ℤ) - (8 : ℤ) • P := fun r => by
    have hr : (8 * P r : ℚ) ≤ k := by linarith [hcon r]
    simpa using (by exact_mod_cast hr : 8 * P r ≤ k)
  have hμ : H.maslovIndex χ y y (k • 1 - (8 : ℤ) • P) = 0 := by
    rw [map_sub, map_zsmul, map_zsmul, maslovIndex_one_eq_two hχ, ← hk, zsmul_eq_mul,
      zsmul_eq_mul]
    push_cast
    ring
  -- Evaluating `E = 0` at the basepoint gives `k = 0`, and then `8 P = 0`.
  have h0 := h _ hE hE₀ hμ
  have hk₀ : k = 0 := by
    simpa [(mem_periodicDomains_iff.mp hP).1 z] using congr_fun h0 (H.basepoint z)
  exact hne (funext fun r => by simpa [hk₀] using congr_fun h0 r)

/-- In a singly pointed diagram of a closed surface of genus `n` that is strongly admissible at
`y`, only finitely many nonnegative domains connect `x` to `y` with prescribed Maslov index `m`.
Their basepoint multiplicities are not prescribed, in contrast to the finiteness given by weak
admissibility at `y`
(`WeaklyAdmissibleAt.finite_setOf_isDomainBetween_basepoint_eq_nonneg_index`);
this is the finiteness behind differentials that record every basepoint multiplicity by a power
of a formal variable. -/
theorem StronglyAdmissible.finite_setOf_isDomainBetween_nonneg_index
    (hH : H.StronglyAdmissible χ y) (x : H.Generator) (m : ℚ) :
    {D : Region → ℤ | H.IsDomainBetween x y D ∧ 0 ≤ D ∧ H.maslovIndex χ x y D = m}.Finite :=
  finite_setOf_isDomainBetween_nonneg_index_of_forall_isDomainBetween_self
    (fun _ => hH.eq_zero_of_isDomainBetween_self hχ) x m

/-- A singly pointed diagram of a closed surface of genus `n` is strongly admissible at `y`
exactly when, for every generator `x` and Maslov index `m`, only finitely many nonnegative
domains connect `x` to `y` with this Maslov index. Without strong admissibility at `y`, the
multiples of a nonzero nonnegative domain of index zero from `y` to itself are infinitely many
such domains. -/
theorem stronglyAdmissible_iff_forall_finite [Nonempty Basepoint] :
    H.StronglyAdmissible χ y ↔ ∀ (x : H.Generator) (m : ℚ),
      {D : Region → ℤ | H.IsDomainBetween x y D ∧ 0 ≤ D ∧ H.maslovIndex χ x y D = m}.Finite := by
  refine ⟨fun hH => hH.finite_setOf_isDomainBetween_nonneg_index hχ,
    fun hfin => (stronglyAdmissible_iff_forall_isDomainBetween_self hχ).mpr fun E hE hE₀ hμ =>
      (H.selfDomainsIndexZero χ y).finite_setOf_mem_nonneg_iff.mp ((hfin y 0).subset ?_) E
        (mem_selfDomainsIndexZero.mpr ⟨hE, hμ⟩) hE₀⟩
  rintro F ⟨hF, hF₀⟩
  exact ⟨(mem_selfDomainsIndexZero.mp hF).1, hF₀, (mem_selfDomainsIndexZero.mp hF).2⟩

end SinglyPointed

section Multipointed

variable (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
  (hχ : ∀ z, H.alphaComponentEuler χ (H.basepoint z) =
    2 - H.alphaComponentBoundaryCount (H.basepoint z))
include hz hχ

/-- **Strong admissibility in a multipointed diagram.** Let the basepoints lie in distinct
components of `Σ - α`, each a sphere with holes, and let the diagram be strongly admissible at `y`.
Then the only nonnegative domain from `y` to itself of Maslov index zero is zero, whatever its
multiplicities at the basepoints. Such a domain `E` is a periodic domain plus `n_{zᵢ}(E)` copies of
the domain `A(zᵢ)` of the component of each basepoint `zᵢ`, which has Maslov index two and
coefficients at most one; this is the multipointed counterpart of
`TauCeti.HeegaardRegionSystem.StronglyAdmissible.eq_zero_of_isDomainBetween_self`. -/
theorem StronglyAdmissible.eq_zero_of_isDomainBetween_self_of_alphaComponent
    (hH : H.StronglyAdmissible χ y) (hE : H.IsDomainBetween y y E) (hE₀ : 0 ≤ E)
    (hμ : H.maslovIndex χ y y E = 0) : E = 0 := by
  have := H.finite_basepoint (basepoint_injective_of_sameAlphaComponent hz)
  have := Fintype.ofFinite Basepoint
  refine hH.eq_zero_of_sub_mem_periodicDomains (k := ∑ z, E (H.basepoint z)) hE₀ hμ
    ((isDomainBetween_self_iff_sub_sum_smul_mem_periodicDomains hz).mp hE) (fun r => ?_)
    (fun r => ?_) ?_
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hE₀ _) (alphaComponentDomain_nonneg r)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun z _ =>
      mul_le_of_le_one_right (hE₀ _) (alphaComponentDomain_le_one r)
  · rw [map_sum, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_zsmul, H.maslovIndex_alphaComponentDomain_eq_two (hχ z), zsmul_eq_mul, mul_comm]

/-- In a multipointed diagram whose basepoints lie in distinct sphere-with-holes components of
`Σ - α` and which is strongly admissible at `y`, only finitely many nonnegative domains connect `x`
to `y` with prescribed Maslov index `m`, whatever their multiplicities at the basepoints. This is
the finiteness behind the multipointed differentials that record the multiplicity at each basepoint
by a power of its own formal variable. -/
theorem StronglyAdmissible.finite_setOf_isDomainBetween_nonneg_index_of_alphaComponent
    (hH : H.StronglyAdmissible χ y) (x : H.Generator) (m : ℚ) :
    {D : Region → ℤ | H.IsDomainBetween x y D ∧ 0 ≤ D ∧ H.maslovIndex χ x y D = m}.Finite :=
  finite_setOf_isDomainBetween_nonneg_index_of_forall_isDomainBetween_self
    (fun _ => hH.eq_zero_of_isDomainBetween_self_of_alphaComponent hz hχ) x m

end Multipointed

end Finiteness

end TauCeti.HeegaardRegionSystem
