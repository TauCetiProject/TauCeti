/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Complements of `u L` in a lattice `L` over `O = R + u O`

Let `O` be an `R`-algebra with an element `u` such that `O = R + u O`, that is, `R → O / u O` is
surjective. The main examples are discrete valuation rings with a uniformizer `u` and a field `R` of
representatives of the residue field, such as `K⟦X⟧` with `u = X`. Let `L` be an `O`-submodule of a
module `V` and `E` an `R`-submodule of `L`. This file compares bases of `E` over `R` with bases of
`L` over `O`, and of `V` over a commutative `O`-algebra `F`.

The `O`-span of any family in `V` is the sum of its `R`-span and `u` times its `O`-span; this needs
only `O = R + u O`. If moreover `R` is a field, `u` is not a unit of `O` and the family is linearly
independent over `O`, then its `R`-span meets `u` times its `O`-span only in zero.

Conversely, let `F` be a domain in which `u` is nonzero and each element of which is moved into `O`
by a power of `u`, and suppose that no nonzero element of `E` lies in `u L`. Then a basis of `V`
over `F` consisting of elements of `E` spans `L` over `O`. If `F` is a field, then elements of `E`
that are linearly independent over `R` are linearly independent over `F`. No finiteness is assumed.

Both conditions together, `E ∩ u L = 0` and `L = E + u L`, say that `E → L / u L` is bijective, by
`QuotSMulTop.bijective_iff_of_coe_inclusion`.

## Main results

* `Submodule.exists_eq_add_smul_of_mem_span`: if `O = R + u O`, then the `O`-span of a set is the
  sum of its `R`-span and `u` times its `O`-span.
* `LinearIndependent.eq_zero_of_mem_span_range_of_eq_smul`: if `R` is a field and `u` is not a unit,
  then the `R`-span of a family that is linearly independent over `O` meets `u` times its `O`-span
  only in zero.
* `Module.Basis.eq_zero_and_exists_eq_add_smul`: under all these hypotheses, the `R`-span of a basis
  of `L` is a complement of `u L` in `L`.

The other results assume that `O = R + u O`, that `F` is a domain in which `u` is nonzero, that
every element of `F` is moved into `O` by a power of `u`, and that `E ⊆ L` has no nonzero element in
`u L`.

* `Submodule.exists_algebraMap_eq_of_sum_smul_mem`: if an `F`-combination of elements of `E` that
  are linearly independent over `R` lies in `L`, then its coefficients lie in `O`.
* `Submodule.span_range_eq_of_forall_eq_smul`: a basis of `V` over `F` consisting of elements of `E`
  spans `L` over `O`.
* `Submodule.linearIndependent_coe_of_forall_eq_smul`: if `F` is a field, then elements of `E` that
  are linearly independent over `R` are linearly independent over `F`.
-/

public section

/-- Let `u` be a non-unit of a commutative algebra `O` over a field `K`. For a family that is
linearly independent over `O`, no nonzero element of its `K`-span is `u` times an element of its
`O`-span. -/
theorem LinearIndependent.eq_zero_of_mem_span_range_of_eq_smul {K O V ι : Type*} [Field K]
    [CommRing O] [Algebra K O] [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower K O V]
    {u : O} {v : ι → V} (hv : LinearIndependent O v) (hu : ¬ IsUnit u) {e w : V}
    (he : e ∈ Submodule.span K (Set.range v)) (hw : w ∈ Submodule.span O (Set.range v))
    (h : e = u • w) : e = 0 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 he
  obtain ⟨r, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
  suffices c = 0 by simp [this]
  have hc : c.mapRange (algebraMap K O) (map_zero _) = u • r := by
    refine hv.finsuppLinearCombination_injective ?_
    rw [map_smul, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index fun i => zero_smul O (v i)]
    simpa only [algebraMap_smul] using h
  ext i
  exact (TauCeti.dvd_algebraMap_iff_eq_zero hu).1 ⟨r i, by simpa using DFunLike.congr_fun hc i⟩

namespace Submodule

variable {R O V ι : Type*} [CommRing R] [CommRing O] [Algebra R O] [AddCommGroup V] [Module O V]
  [Module R V] [IsScalarTower R O V] {u : O}

/-- If `O = R + u O`, then the `O`-span of a set is the sum of its `R`-span and `u` times its
`O`-span. -/
theorem exists_eq_add_smul_of_mem_span (hres : ∀ r : O, ∃ (c : R) (g : O), r = algebraMap R O c +
    u * g) {S : Set V} {x : V} (hx : x ∈ span O S) :
    ∃ e ∈ span R S, ∃ w ∈ span O S, x = e + u • w := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨x, subset_span hx, 0, zero_mem _, by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he, w, hw, rfl⟩ := hx
    obtain ⟨e', he', w', hw', rfl⟩ := hy
    exact ⟨e + e', add_mem he he', w + w', add_mem hw hw', by rw [smul_add]; abel⟩
  | smul r x _ hx =>
    obtain ⟨e, he, w, hw, rfl⟩ := hx
    obtain ⟨c, g, h⟩ := hres r
    refine ⟨c • e, smul_mem _ c he, g • e + r • w,
      add_mem (smul_mem _ g (span_le_restrictScalars R O _ he)) (smul_mem _ r hw), ?_⟩
    rw [smul_add, smul_add, smul_comm r u w, smul_smul u g, ← add_assoc, ← algebraMap_smul O c e,
      ← add_smul, ← h]

/-- Let `K` be a field, let `O = K + u O` and let `u` not be a unit. If `L` has a basis over `O`,
then the `K`-span `E` of this basis is a complement of `u L` in `L`: no nonzero element of `E` lies
in `u L`, and `L = E + u L`. -/
theorem _root_.Module.Basis.eq_zero_and_exists_eq_add_smul {K : Type*} [Field K] [Algebra K O]
    [Module K V] [IsScalarTower K O V] {L : Submodule O V} (B : Module.Basis ι O L)
    (hres : ∀ r : O, ∃ (c : K) (g : O), r = algebraMap K O c + u * g) (hu : ¬ IsUnit u)
    {E : Submodule K V} (hE : span K (Set.range fun i => (B i : V)) = E) :
    (∀ e ∈ E, ∀ w ∈ L, e = u • w → e = 0) ∧ ∀ x ∈ L, ∃ e ∈ E, ∃ w ∈ L, x = e + u • w := by
  subst hE
  refine ⟨fun e he w hw => B.linearIndependent_coe_basis.eq_zero_of_mem_span_range_of_eq_smul hu he
    (B.span_range_coe.ge hw), fun x hx => ?_⟩
  simpa only [B.span_range_coe] using exists_eq_add_smul_of_mem_span hres (B.span_range_coe.ge hx)

section Domain

variable {F : Type*} [CommRing F] [IsDomain F] [Algebra O F] [Module F V] [IsScalarTower O F V]
  {L : Submodule O V} {E : Submodule R V}
  (hres : ∀ r : O, ∃ (c : R) (g : O), r = algebraMap R O c + u * g)
  (hfin : ∀ f : F, ∃ (n : ℕ) (r : O), algebraMap O F u ^ n * f = algebraMap O F r)
  (hu : algebraMap O F u ≠ 0) (hE : E ≤ L.restrictScalars R)
  (hinj : ∀ e ∈ E, ∀ w ∈ L, e = u • w → e = 0)

include hres hfin hu hE hinj

/-- The common step of the results below, under the same hypotheses. It needs independence over `R`
only up to the kernel of `R → F`. -/
private theorem exists_algebraMap_eq_of_forall {v : ι → V} (hvE : ∀ i, v i ∈ E) {s : Finset ι}
    (hv : ∀ c : ι → R, ∑ i ∈ s, c i • v i = 0 →
      ∀ i ∈ s, algebraMap O F (algebraMap R O (c i)) = 0)
    {f : ι → F} (hf : ∑ i ∈ s, f i • v i ∈ L) : ∀ i ∈ s, ∃ r : O, algebraMap O F r = f i := by
  classical
  have key (n : ℕ) : (∀ i ∈ s, ∃ r : O, algebraMap O F r = algebraMap O F u ^ n * f i) →
      ∀ i ∈ s, ∃ r : O, algebraMap O F r = f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun hn => ih fun i hi => ?_
      choose! r hr using hn
      choose c g hcg using hres
      have hsum : ∑ i ∈ s, c (r i) • v i =
          u • (u ^ n • ∑ i ∈ s, f i • v i - ∑ i ∈ s, g (r i) • v i) := by
        simp only [smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [eq_sub_iff_add_eq, ← algebraMap_smul O (c (r i)) (v i), smul_smul, ← add_smul,
          ← hcg, ← algebraMap_smul F (r i), hr i hi, smul_smul, ← pow_succ', mul_smul, ← map_pow,
          algebraMap_smul]
      have hc := hv (fun i => c (r i)) (hinj _ (E.sum_mem fun i _ => E.smul_mem _ (hvE i)) _
        (L.sub_mem (L.smul_mem _ hf) (L.sum_mem fun i _ => L.smul_mem _ (hE (hvE i)))) hsum) i hi
      have h := congrArg (algebraMap O F) (hcg (r i))
      rw [map_add, hc, zero_add, map_mul, hr i hi, pow_succ', mul_assoc] at h
      exact ⟨g (r i), (mul_left_cancel₀ hu h).symm⟩
  choose n r hr using hfin
  refine key (∑ i ∈ s, n (f i)) fun i hi => ⟨u ^ (∑ j ∈ s.erase i, n (f j)) * r (f i), ?_⟩
  rw [map_mul, map_pow, ← hr, ← mul_assoc, ← pow_add, Finset.sum_erase_add _ _ hi]

/-- Let `O = R + u O`, let `F` be a domain in which `u` is nonzero and every element of which is
moved into `O` by a power of `u`, and let `E ⊆ L` be such that no nonzero element of `E` lies in
`u L`. If an `F`-combination of elements of `E` that are linearly independent over `R` lies in `L`,
then its coefficients lie in `O`. -/
theorem exists_algebraMap_eq_of_sum_smul_mem {v : ι → E} (hv : LinearIndependent R v)
    {s : Finset ι} {f : ι → F} (hf : ∑ i ∈ s, f i • (v i : V) ∈ L) :
    ∀ i ∈ s, ∃ r : O, algebraMap O F r = f i :=
  exists_algebraMap_eq_of_forall hres hfin hu hE hinj (fun i => (v i).property)
    (fun c hc i hi => by
      rw [linearIndependent_iff'.1 hv s c (Subtype.ext (by simpa using hc)) i hi, map_zero,
        map_zero]) hf

/-- Let `O = R + u O`, let `F` be a domain in which `u` is nonzero and every element of which is
moved into `O` by a power of `u`, and let `E ⊆ L` be such that no nonzero element of `E` lies in
`u L`. If a basis of `V` over `F` consists of elements of `E`, then it spans `L` over `O`. -/
theorem span_range_eq_of_forall_eq_smul (B : Module.Basis ι F V) (hB : ∀ i, B i ∈ E) :
    span O (Set.range B) = L := by
  refine le_antisymm (span_le.2 (Set.range_subset_iff.2 fun i => hE (hB i))) fun x hx => ?_
  rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum] at hx ⊢
  refine Submodule.sum_mem _ fun i hi => ?_
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_forall hres hfin hu hE hinj hB (fun c hc =>
    linearIndependent_iff'.1 B.linearIndependent _ (fun i => algebraMap O F (algebraMap R O (c i)))
      (by simpa only [algebraMap_smul] using hc)) hx i hi
  rw [← hr, algebraMap_smul]
  exact smul_mem _ r (subset_span ⟨i, rfl⟩)

end Domain

/-- Let `O = R + u O`, let `F` be a field in which `u` is nonzero and every element of which is
moved into `O` by a power of `u`, and let `E ⊆ L` be such that no nonzero element of `E` lies in
`u L`. Then elements of `E` that are linearly independent over `R` are linearly independent over
`F`. -/
theorem linearIndependent_coe_of_forall_eq_smul {F : Type*} [Field F] [Algebra O F] [Module F V]
    [IsScalarTower O F V] {L : Submodule O V} {E : Submodule R V}
    (hres : ∀ r : O, ∃ (c : R) (g : O), r = algebraMap R O c + u * g)
    (hfin : ∀ f : F, ∃ (n : ℕ) (r : O), algebraMap O F u ^ n * f = algebraMap O F r)
    (hu : algebraMap O F u ≠ 0) (hE : E ≤ L.restrictScalars R)
    (hinj : ∀ e ∈ E, ∀ w ∈ L, e = u • w → e = 0) {v : ι → E} (hv : LinearIndependent R v) :
    LinearIndependent F fun i => (v i : V) := by
  refine linearIndependent_iff'.2 fun s f hf i hi => ?_
  by_contra hfi
  obtain ⟨n, r, hr⟩ := hfin (f i)⁻¹
  obtain ⟨t, ht⟩ := exists_algebraMap_eq_of_sum_smul_mem hres hfin hu hE hinj hv
    (f := fun j => (algebraMap O F u)⁻¹ ^ (n + 1) * f j)
    (by simp only [mul_smul, ← Finset.smul_sum, hf, smul_zero, L.zero_mem]) i hi
  have hut : (v i : V) = u • (r * t) • (v i : V) := by
    have h1 : algebraMap O F (u * (r * t)) = 1 := by
      rw [map_mul, map_mul, ← hr, ht, mul_mul_mul_comm, inv_mul_cancel₀ hfi, mul_one, ← mul_assoc,
        ← pow_succ', ← mul_pow, mul_inv_cancel₀ hu, one_pow]
    rw [smul_smul, ← algebraMap_smul F (u * (r * t)), h1, one_smul]
  have : Nontrivial R := ((algebraMap O F).comp (algebraMap R O)).domain_nontrivial
  exact hv.ne_zero i (Subtype.ext (hinj _ (v i).property _
    (L.smul_mem _ (hE (v i).property)) hut))

end Submodule
