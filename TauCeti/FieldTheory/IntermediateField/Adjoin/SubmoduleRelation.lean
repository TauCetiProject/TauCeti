/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Adjoin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Localization.Integer
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Transferring submodule relations over adjoined intermediate fields

Given an intermediate field `IntermediateField.adjoin K S` of a field extension `L / K` and a
`D`-submodule `W` of `L`, this file transfers linear relations `∑ l ∈ s, φ (r l) * v l ∈ W` with
weights `v l ∈ IntermediateField.adjoin K S` across a map `f : A → A` whenever `f` scales the
corresponding `Algebra.adjoin K S`-weighted sums by an element of `D`. It also clears denominators
in the span over a simple extension `K⟮x⟯` of a set that is closed under addition and under
multiplication by polynomials in `x`.

## Main results

* `TauCeti.IntermediateField.exists_aeval_mul_mem_of_mem_span_adjoin_simple`: finitely many elements
  of the `K⟮x⟯`-span of such a set `S` are carried into `S` by one nonzero polynomial in `x`.
* `Module.Basis.exists_aeval_smul_eq_sum_of_repr_mem`: a vector whose coordinates in a basis lie in
  `K⟮x⟯` has a multiple whose coordinates are polynomials in `x`.
* `TauCeti.IntermediateField.sum_map_mul_mem_of_mem_adjoin`: clearing denominators transfers
  `∑ l ∈ s, φ (r l) * v l ∈ W` to `∑ l ∈ s, φ (f (r l)) * v l ∈ W` for `v l ∈ adjoin K S`.
* `TauCeti.IntermediateField.sum_map_mul_mem_of_mem_adjoin_submonoid`: generator form for a
  submonoid `P : Submonoid L`, checking the scaling hypothesis on `K`-linear combinations in `P`.
* `TauCeti.IntermediateField.sub_map_mem_of_sub_mem`: two-term specialization for `y - φ r ∈ W`.
* `TauCeti.IntermediateField.smul_sum_sub_mem_of_approx`: transfers `G`-equivariant congruences
  from `f r` to `x` via an approximation `c * x - φ r ∈ W` with `c * x ∈ adjoin K S`.

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
file `src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean`
(`New.Lift.KummerChart.sum_phiInvToBdR_map_mul_mem_of_mem_valueField` and
`New.Lift.KummerChart.smul_sub_mem_hodgeFil_of_valueField`), generalized to arbitrary
intermediate fields, submodules, and equivariant monoid actions.
-/

public section

namespace TauCeti.IntermediateField

open _root_.IntermediateField
open scoped algebraAdjoinAdjoin Polynomial

section Adjoin

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Clearing denominators over a simple extension.** Let `S` be a subset of `L` that contains `0`
and is closed under addition and under multiplication by polynomials in `x` over `K`. Finitely many
elements of the `K⟮x⟯`-span of `S` are carried into `S` by multiplication with one polynomial in `x`
that is nonzero in `L`. -/
theorem exists_aeval_mul_mem_of_mem_span_adjoin_simple {x : L} {S : Set L} (h0 : 0 ∈ S)
    (hadd : ∀ y ∈ S, ∀ z ∈ S, y + z ∈ S)
    (hmul : ∀ p : K[X], ∀ y ∈ S, Polynomial.aeval x p * y ∈ S) {ι : Type*} (s : Finset ι)
    {y : ι → L} (hy : ∀ i ∈ s, y i ∈ Submodule.span K⟮x⟯ S) :
    ∃ q : K[X], Polynomial.aeval x q ≠ 0 ∧ ∀ i ∈ s, Polynomial.aeval x q * y i ∈ S := by
  have haeval (r : Algebra.adjoin K {x}) : ∃ p : K[X], Polynomial.aeval x p = r := by
    simpa [Algebra.adjoin_singleton_eq_range_aeval] using r.property
  -- `S` is a submodule over the ring `K[x]`, whose fraction field is `K⟮x⟯`
  let P : Submodule (Algebra.adjoin K {x}) L :=
    { carrier := S
      add_mem' := fun ha hb ↦ hadd _ ha _ hb
      zero_mem' := h0
      smul_mem' := fun r z hz ↦ by
        obtain ⟨p, hp⟩ := haeval r
        rw [Subalgebra.smul_def, smul_eq_mul, ← hp]
        exact hmul p z hz }
  obtain ⟨r, hr, hrS⟩ := (Submodule.fg_span (s.finite_toSet.image y)).exists_smul_mem_of_le_span
    (F := K⟮x⟯) (nonZeroDivisors (Algebra.adjoin K {x})) (M := P)
    (Submodule.span_le (p := (Submodule.span K⟮x⟯ S).restrictScalars _).mpr
      (Set.image_subset_iff.mpr hy))
  obtain ⟨q, hq⟩ := haeval r
  refine ⟨q, by simpa only [hq, ne_eq, ZeroMemClass.coe_eq_zero] using nonZeroDivisors.ne_zero hr,
    fun i hi ↦ ?_⟩
  have h := hrS (y i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  rwa [Subalgebra.smul_def, smul_eq_mul, ← hq] at h

/-- **Clearing the denominators of coordinates.** If the coordinates of a vector `y` in a basis `b`
of an `L`-vector space lie in `K⟮x⟯`, then a multiple of `y` by a nonzero polynomial in `x` over `K`
has coordinates which are polynomials in `x` over `K`. -/
theorem _root_.Module.Basis.exists_aeval_smul_eq_sum_of_repr_mem {x : L} {ι V : Type*}
    [AddCommGroup V] [Module L V] (b : Module.Basis ι L V) {y : V} (hy : ∀ i, b.repr y i ∈ K⟮x⟯) :
    ∃ (q : K[X]) (P : ι → K[X]), Polynomial.aeval x q ≠ 0 ∧
      Polynomial.aeval x q • y = ∑ i ∈ (b.repr y).support, Polynomial.aeval x (P i) • b i := by
  obtain ⟨q, hq, hqP⟩ := exists_aeval_mul_mem_of_mem_span_adjoin_simple
    (S := (Polynomial.aeval x : K[X] →ₐ[K] L).range) (zero_mem _)
    (fun _ hx _ hz ↦ add_mem hx hz) (fun p _ hz ↦ mul_mem (AlgHom.mem_range_self _ p) hz)
    (b.repr y).support (y := b.repr y) (fun i _ ↦ by
      simpa [IntermediateField.smul_def] using
        Submodule.smul_mem _ (⟨b.repr y i, hy i⟩ : K⟮x⟯) (Submodule.subset_span (R := K⟮x⟯)
          (one_mem (Polynomial.aeval x : K[X] →ₐ[K] L).range)))
  have hqP' (i) (hi : i ∈ (b.repr y).support) :
      ∃ p : K[X], Polynomial.aeval x p = Polynomial.aeval x q * b.repr y i :=
    (AlgHom.mem_range _).1 (hqP i hi)
  choose! P hP using hqP'
  refine ⟨q, P, hq, ?_⟩
  conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [smul_smul, hP i hi]

/-- If `f : A → A` scales every `Algebra.adjoin K S`-weighted sum `∑ l ∈ s, w l * φ (r l)` by an
element of `D`, then `∑ l ∈ s, φ (r l) * v l ∈ W` implies `∑ l ∈ s, φ (f (r l)) * v l ∈ W` for any
`D`-submodule `W` of `L` and weights `v l ∈ IntermediateField.adjoin K S`. -/
theorem sum_map_mul_mem_of_mem_adjoin {D A ι : Type*} [CommSemiring D] [Algebra D L]
    {S : Set L} {φ : A → L} {f : A → A} {s : Finset ι} {r : ι → A} {v : ι → L}
    (hv : ∀ l ∈ s, v l ∈ adjoin K S)
    (hscale : ∀ w : ι → L, (∀ l ∈ s, w l ∈ Algebra.adjoin K S) →
      ∃ u : D, ∑ l ∈ s, w l * φ (f (r l)) = u • ∑ l ∈ s, w l * φ (r l))
    {W : Submodule D L} (hsum : ∑ l ∈ s, φ (r l) * v l ∈ W) :
    ∑ l ∈ s, φ (f (r l)) * v l ∈ W := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Algebra.adjoin K S))
    (fun l : s ↦ (⟨v l.val, hv l.val l.property⟩ : adjoin K S))
  have hd_ne : ((d : Algebra.adjoin K S) : L) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero d.property (Subtype.ext h0)
  choose w hw using hd
  let w' : ι → L := fun l ↦ if hl : l ∈ s then (w ⟨l, hl⟩ : L) else 0
  have hw'_mem : ∀ l ∈ s, w' l ∈ Algebra.adjoin K S := fun l hl ↦ by
    simp only [w', hl, ↓reduceDIte]
    exact (w ⟨l, hl⟩).property
  have hw'_eq : ∀ l ∈ s, ((d : Algebra.adjoin K S) : L)⁻¹ * w' l = v l := fun l hl ↦ by
    have hmul : ((d : Algebra.adjoin K S) : L) * v l = w' l := by
      simpa [w', hl, Algebra.smul_def] using (congrArg Subtype.val (hw ⟨l, hl⟩)).symm
    rw [← hmul, inv_mul_cancel_left₀ hd_ne]
  obtain ⟨u, hu⟩ := hscale w' hw'_mem
  have hfactor (z : ι → L) :
      ∑ l ∈ s, z l * v l = ((d : Algebra.adjoin K S) : L)⁻¹ * ∑ l ∈ s, w' l * z l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [← hw'_eq l hl, mul_comm (w' l), mul_left_comm]
  have heq : ∑ l ∈ s, φ (f (r l)) * v l = u • ∑ l ∈ s, φ (r l) * v l := by
    rw [hfactor, hfactor, hu, Algebra.smul_def, Algebra.smul_def, mul_left_comm]
  rw [heq]
  exact W.smul_mem u hsum

/-- Submonoid-generator form of `sum_map_mul_mem_of_mem_adjoin`: when `P : Submonoid L`, it
suffices to check the scaling hypothesis on `K`-linear combinations of elements of `P`. -/
theorem sum_map_mul_mem_of_mem_adjoin_submonoid {D A ι : Type*} [CommSemiring D] [Algebra D L]
    {P : Submonoid L} {φ : A → L} {f : A → A} {s : Finset ι} {r : ι → A} {v : ι → L}
    (hv : ∀ l ∈ s, v l ∈ adjoin K (P : Set L))
    (hscale : ∀ (n : ℕ) (c : Fin n → K) (m : Fin n → P) (a : Fin n → A),
      ∃ u : D, ∑ i : Fin n, algebraMap K L (c i) * (m i : L) * φ (f (a i)) =
        u • ∑ i : Fin n, algebraMap K L (c i) * (m i : L) * φ (a i))
    {W : Submodule D L} (hsum : ∑ l ∈ s, φ (r l) * v l ∈ W) :
    ∑ l ∈ s, φ (f (r l)) * v l ∈ W := by
  classical
  refine sum_map_mul_mem_of_mem_adjoin hv (fun w hw ↦ ?_) hsum
  have hspan : ∀ l ∈ s, ∃ g : P →₀ K,
      ∑ m ∈ g.support, algebraMap K L (g m) * (m : L) = w l := fun l hl ↦ by
    have hmem : w l ∈ Submodule.span K (Set.range (Subtype.val : P → L)) := by
      have h : w l ∈ (Algebra.adjoin K (P : Set L)).toSubmodule := hw l hl
      rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at h
      rwa [Subtype.range_coe]
    obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    refine ⟨g, ?_⟩
    simpa [Finsupp.sum, Algebra.smul_def] using hg
  choose g hg using fun l : s ↦ hspan l.val l.property
  let t : Finset (Σ _ : s, P) := Finset.univ.sigma fun l : s ↦ (g l).support
  let e : Fin t.card ≃ t := t.equivFin.symm
  obtain ⟨u, hu⟩ := hscale t.card (fun i ↦ g (e i).val.fst (e i).val.snd)
    (fun i ↦ (e i).val.snd) (fun i ↦ r (e i).val.fst.val)
  have hsum_eq (z : A → L) :
      ∑ i : Fin t.card,
          algebraMap K L (g (e i).val.fst (e i).val.snd) * ((e i).val.snd : L) *
            z (r (e i).val.fst.val) =
        ∑ l ∈ s, w l * z (r l) := by
    rw [Fintype.sum_equiv e _ (fun x : t ↦
      algebraMap K L (g x.val.fst x.val.snd) * (x.val.snd : L) * z (r x.val.fst.val))
      (fun _ ↦ rfl),
      Finset.sum_coe_sort t (fun x : Σ _ : s, P ↦
        algebraMap K L (g x.fst x.snd) * (x.snd : L) * z (r x.fst.val)),
      Finset.sum_sigma, ← Finset.sum_coe_sort s (fun l ↦ w l * z (r l))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, hg l]
  exact ⟨u, by rw [← hsum_eq (fun a ↦ φ (f a)), ← hsum_eq φ]; exact hu⟩

/-- Two-term specialization of `sum_map_mul_mem_of_mem_adjoin`: if `φ 1 = 1` and `f 1 = 1`, then
an approximation `y - φ r ∈ W` with `y ∈ IntermediateField.adjoin K S` transfers to
`y - φ (f r) ∈ W`. -/
theorem sub_map_mem_of_sub_mem {D A : Type*} [CommSemiring D] [Algebra D L] [One A]
    {S : Set L} {φ : A → L} {f : A → A} {y : L} {r : A}
    (hφ1 : φ 1 = 1) (hf1 : f 1 = 1) (hy : y ∈ adjoin K S)
    (hscale : ∀ w : Fin 2 → L, (∀ i, w i ∈ Algebra.adjoin K S) →
      ∃ u : D, ∑ i : Fin 2, w i * φ (f (![1, r] i)) = u • ∑ i : Fin 2, w i * φ (![1, r] i))
    {W : Submodule D L} (hsub : y - φ r ∈ W) :
    y - φ (f r) ∈ W := by
  have hv : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ![y, -1] i ∈ adjoin K S := fun i _ ↦ by
    fin_cases i
    · exact hy
    · exact neg_mem (one_mem _)
  have hsum : ∑ i : Fin 2, φ (![1, r] i) * ![y, -1] i ∈ W := by
    simpa [Fin.sum_univ_two, hφ1, sub_eq_add_neg] using hsub
  have hres := sum_map_mul_mem_of_mem_adjoin hv
    (fun w hw ↦ hscale w fun i ↦ hw i (Finset.mem_univ i)) hsum
  simpa [Fin.sum_univ_two, hf1, hφ1, sub_eq_add_neg] using hres

/-- For a `G`-equivariant additive map `φ : A →+ L` with `φ 1 = 1` and a `G`-stable `D`-submodule
`W`, if `c * x ∈ IntermediateField.adjoin K S` (where multiplication by `c` commutes with the
`G`-action and `c` is `W`-regular) is approximated modulo `W` by `φ r`, then
`φ (g • ∑ l ∈ s, t l • f r - ∑ l ∈ s, t l • f r) ∈ W` implies
`g • ∑ l ∈ s, t l • x - ∑ l ∈ s, t l • x ∈ W`. -/
theorem smul_sum_sub_mem_of_approx {D A G ι : Type*} [CommRing D] [Algebra D L]
    [AddCommGroup A] [One A] [Monoid G] [DistribMulAction G L] [SMul G A]
    {S : Set L} {φ : A →+ L} {f : A → A}
    (hφ1 : φ 1 = 1) (hf1 : f 1 = 1) (hφ_smul : ∀ (g : G) (a : A), φ (g • a) = g • φ a)
    {W : Submodule D L} (hW : ∀ (g : G), ∀ y ∈ W, g • y ∈ W)
    {g : G} {s : Finset ι} {t : ι → G} {c x : L} {r : A}
    (hcx : c * x ∈ adjoin K S)
    (hc_smul : ∀ (h : G) (y : L), h • (c * y) = c * (h • y))
    (hc_mem : ∀ y : L, c * y ∈ W → y ∈ W)
    (hscale : ∀ w : Fin 2 → L, (∀ i, w i ∈ Algebra.adjoin K S) →
      ∃ u : D, ∑ i : Fin 2, w i * φ (f (![1, r] i)) = u • ∑ i : Fin 2, w i * φ (![1, r] i))
    (happrox : c * x - φ r ∈ W)
    (hg : φ (g • ∑ l ∈ s, t l • f r - ∑ l ∈ s, t l • f r) ∈ W) :
    g • ∑ l ∈ s, t l • x - ∑ l ∈ s, t l • x ∈ W := by
  have hfr : c * x - φ (f r) ∈ W :=
    sub_map_mem_of_sub_mem hφ1 hf1 hcx hscale happrox
  have hsum_approx : ∑ l ∈ s, t l • (c * x - φ (f r)) ∈ W :=
    W.sum_mem fun l _ ↦ hW (t l) _ hfr
  have hg_approx : g • ∑ l ∈ s, t l • (c * x - φ (f r)) ∈ W := hW g _ hsum_approx
  refine hc_mem _ ?_
  have hcomb : (g • ∑ l ∈ s, t l • (c * x - φ (f r))) +
      φ (g • ∑ l ∈ s, t l • f r - ∑ l ∈ s, t l • f r) -
      ∑ l ∈ s, t l • (c * x - φ (f r)) ∈ W :=
    W.sub_mem (W.add_mem hg_approx hg) hsum_approx
  have heq : (g • ∑ l ∈ s, t l • (c * x - φ (f r))) +
      φ (g • ∑ l ∈ s, t l • f r - ∑ l ∈ s, t l • f r) -
      ∑ l ∈ s, t l • (c * x - φ (f r)) =
      c * (g • ∑ l ∈ s, t l • x - ∑ l ∈ s, t l • x) := by
    simp only [map_sub, hφ_smul, map_sum, smul_sub, Finset.smul_sum, hc_smul, mul_sub,
      Finset.mul_sum, Finset.sum_sub_distrib]
    abel
  rwa [heq] at hcomb

end Adjoin

end TauCeti.IntermediateField
