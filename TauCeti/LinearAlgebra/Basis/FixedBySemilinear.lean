/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Filter.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Bases of vectors fixed by a family of semilinear maps

Let `ρ g` (`g : G`) be ring endomorphisms of a commutative ring `B` without zero divisors, and
`σ g : W →ₛₗ[ρ g] W` semilinear maps of a torsion-free `B`-module `W`. Fix a filter `F` on `G`,
and call a vector `x ∈ W` *fixed along `F`* when `σ g x = x` for `F`-almost all `g`. Suppose that
every fraction `b / c` of `B` that is invariant along `F`, in the sense that
`ρ g b * c = b * ρ g c` for `F`-almost all `g`, has `c ∣ b`. Then a family of fixed vectors that
is maximal among the `B`-linearly independent ones spans every fixed vector of the family. In
particular, if the fixed vectors span `W`, then `W` has a `B`-basis of fixed vectors.

The argument: if `x` is fixed and `a • x = ∑ l y • y` with `a ≠ 0` and the `y` independent and
fixed, then applying `σ g` to the relation and comparing coefficients shows that each fraction
`l y / a` is invariant along `F`, so `a` divides every `l y` and `x` is a combination of the `y`.
The independence of the `y` is then removed by passing to a maximal independent subfamily
(Mathlib's `exists_maximal_linearIndepOn`).

Moreover, in a basis of fixed vectors the coordinates of a fixed vector are fixed by `ρ g` for
`F`-almost all `g`, by comparison with `Module.Basis.semilinearMap`; this needs none of the
hypotheses above.

## Main results

* `Maximal.image_subset_span_of_eventually_apply_eq`: if `v i` is fixed for every `i ∈ S`, a
  subset `s` of `S` maximal among those on which `v` is independent has
  `v '' S ⊆ span B (v '' s)`.
* `TauCeti.mem_span_of_smul_mem_span_of_eventually_apply_eq`: if `a ≠ 0` and `a • x` lies in the
  span of a set `s` of fixed vectors, with `x` fixed, then `x ∈ span B s`.
* `TauCeti.exists_basis_forall_eventually_apply_eq`: if the fixed vectors span `W`, then `W` has
  a basis of fixed vectors.
* `Module.Basis.repr_smul_of_forall_smul_eq`: in a basis of vectors fixed by a group that acts
  semilinearly, the group acts on the coordinates.
* `Module.Basis.eventually_repr_apply_eq_mapRange`: in a basis of fixed vectors, for any `x` and
  `F`-almost all `g`, the coordinates of `σ g x` are the `ρ g`-images of the coordinates of `x`.
* `Module.Basis.eventually_forall_apply_repr_eq`: in a basis of fixed vectors, the coordinates of
  a fixed vector are fixed by `ρ g` for `F`-almost all `g`.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), §5.2.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.
* The formal proof whose route this follows: the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  `Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.fontaine_regularity`,
  `New.Period.le_of_fixed_mem_of_saturated`, `New.Period.IsAdmissible.exists_basis`).
-/

public section

open Module Submodule

section Coordinates

variable {G R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {ρ : G → R →+* R} {σ : (g : G) → M →ₛₗ[ρ g] M} {F : Filter G}

/-- Let `σ g : M →ₛₗ[ρ g] M` be semilinear maps, indexed by `g : G`, and `F` a filter on `G`. If
every vector of a basis `b` is fixed by `σ g` for `F`-almost all `g`, then for any `x : M` and
`F`-almost all `g`, the coordinates of `σ g x` in `b` are obtained by applying `ρ g` to the
coordinates of `x`. -/
theorem Module.Basis.eventually_repr_apply_eq_mapRange (b : Basis ι R M)
    (hb : ∀ i, ∀ᶠ g in F, σ g (b i) = b i) (x : M) :
    ∀ᶠ g in F, b.repr (σ g x) = Finsupp.mapRange (ρ g) (map_zero _) (b.repr x) := by
  filter_upwards [(Filter.eventually_all_finset (b.repr x).support).mpr fun i _ ↦ hb i] with g hgb
  -- On the span of the `b j` in the support, `σ g` agrees with `b.semilinearMap (ρ g) b`.
  have h : σ g x = b.semilinearMap (ρ g) b x :=
    LinearMap.eqOn_span (s := b '' (b.repr x).support)
      (Set.forall_mem_image.mpr fun j hj ↦ by simp [hgb j hj]) (b.mem_span_repr_support x)
  ext i
  rw [h, Module.Basis.repr_semilinearMap_apply, Finsupp.mapRange_apply]

/-- Let `σ g : M →ₛₗ[ρ g] M` be semilinear maps, indexed by `g : G`, and `F` a filter on `G`. If
every vector of a basis `b` is fixed by `σ g` for `F`-almost all `g`, and so is `x`, then for
`F`-almost all `g` every coordinate of `x` in `b` is fixed by `ρ g`. -/
theorem Module.Basis.eventually_forall_apply_repr_eq (b : Basis ι R M)
    (hb : ∀ i, ∀ᶠ g in F, σ g (b i) = b i) {x : M} (hx : ∀ᶠ g in F, σ g x = x) :
    ∀ᶠ g in F, ∀ i, ρ g (b.repr x i) = b.repr x i := by
  filter_upwards [hx, b.eventually_repr_apply_eq_mapRange hb x] with g hgx hgr i
  simpa only [hgx, Finsupp.mapRange_apply] using DFunLike.congr_fun hgr.symm i

/-- Let `G` act on `V` semilinearly. In a basis of vectors that are fixed by `G`, the coordinates of
`g • v` are the images of the coordinates of `v` under `g`. -/
theorem Module.Basis.repr_smul_of_forall_smul_eq {G L V ι : Type*} [Monoid G] [Semiring L]
    [MulSemiringAction G L] [AddCommMonoid V] [Module L V] [DistribMulAction G V]
    [SMulDistribClass G L V] (b : Basis ι L V) (hb : ∀ (g : G) (i : ι), g • b i = b i)
    (g : G) (v : V) (i : ι) : b.repr (g • v) i = g • b.repr v i := by
  have h : TauCeti.DistribMulAction.toSemilinearMap L V g =
      b.semilinearMap (MulSemiringAction.toRingHom G L g) b := b.ext fun i ↦ by simp [hb]
  rw [← TauCeti.DistribMulAction.toSemilinearMap_apply L, h, Basis.repr_semilinearMap_apply,
    MulSemiringAction.toRingHom_apply]

end Coordinates

section FixedBasis

variable {G B W : Type*} [CommRing B] [IsCancelMulZero B] [AddCommGroup W] [Module B W]
  [IsTorsionFree B W] {ρ : G → B →+* B} {σ : (g : G) → W →ₛₗ[ρ g] W} {F : Filter G}

/-- The independent case of `TauCeti.mem_span_of_smul_mem_span_of_eventually_apply_eq`, from
which the general case follows by passing to a maximal independent subfamily. -/
private theorem mem_span_of_linearIndepOn {s : Set W} {x : W} {a : B}
    (hs : LinearIndepOn B id s)
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b)
    (hsF : ∀ y ∈ s, ∀ᶠ g in F, σ g y = y) (hx : ∀ᶠ g in F, σ g x = x) (ha : a ≠ 0)
    (hax : a • x ∈ span B s) : x ∈ span B s := by
  obtain ⟨l, t, hts, -, hsum⟩ := mem_span_iff_exists_finset_subset.1 hax
  -- Applying `σ g` to `∑ l y • y = a • x` and comparing with the original relation shows that
  -- every fraction `l y / a` is invariant along `F`, so `a` divides each coefficient.
  have hdvd (y : W) (hy : y ∈ t) : a ∣ l y := by
    refine hfrac ha ?_
    filter_upwards [hx, (Filter.eventually_all_finset t).2 fun z hz ↦ hsF z (hts hz)]
      with g hgx hgt
    have hg : ∑ z ∈ t, ρ g (l z) • z = ρ g a • x :=
      calc ∑ z ∈ t, ρ g (l z) • z = ∑ z ∈ t, σ g (l z • z) :=
            Finset.sum_congr rfl fun z hz ↦ by rw [LinearMap.map_smulₛₗ, hgt z hz]
        _ = ρ g a • x := by rw [← map_sum, hsum, LinearMap.map_smulₛₗ, hgx]
    have h0 : ∑ z ∈ t, (a * ρ g (l z) - ρ g a * l z) • z = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hg, hsum,
        smul_comm a (ρ g a), sub_self]
    linear_combination (linearIndepOn_iff'.1 hs t _ hts h0 y hy)
  choose! d hd using hdvd
  -- Scaling `∑ d y • y` by `a` recovers `a • x`, and `a` cancels.
  have had : a • ∑ z ∈ t, d z • z = a • x := by
    rw [Finset.smul_sum, ← hsum]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [smul_smul, ← hd z hz]
  rw [← smul_right_injective W ha had]
  exact sum_mem fun z hz ↦ smul_mem _ _ (subset_span (hts hz))

/-- A set of fixed vectors contains an independent subset with the same span: a maximal
independent subfamily (`exists_maximal_linearIndepOn`) leaves out only vectors with a nonzero
multiple in its span, and these lie in its span by `mem_span_of_linearIndepOn`. -/
private theorem exists_linearIndepOn_subset_span_eq {s : Set W}
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b)
    (hsF : ∀ y ∈ s, ∀ᶠ g in F, σ g y = y) :
    ∃ t ⊆ s, LinearIndepOn B id t ∧ span B t = span B s := by
  obtain ⟨t, ht, hmax⟩ := exists_maximal_linearIndepOn B ((↑) : s → W)
  refine ⟨(↑) '' t, Subtype.coe_image_subset _ _, ht.id_image,
    le_antisymm (span_mono (Subtype.coe_image_subset _ _)) (span_le.2 fun y hy ↦ ?_)⟩
  by_cases hyt : (⟨y, hy⟩ : s) ∈ t
  · exact subset_span ⟨_, hyt, rfl⟩
  obtain ⟨r, hr0, hr⟩ := hmax _ hyt
  exact mem_span_of_linearIndepOn ht.id_image hfrac
    (Set.forall_mem_image.2 fun j _ ↦ hsF j j.property) (hsF y hy) hr0 hr

/-- Let `σ g : W →ₛₗ[ρ g] W` be semilinear maps of a torsion-free module over a commutative ring
`B` without zero divisors, and suppose every fraction `b / c` of `B` that is invariant under
`ρ g` for `F`-almost all `g` has `c ∣ b`. Let `v` be a family with `v i` fixed by `σ g` for
`F`-almost all `g`, for each `i ∈ S`. If `s` is maximal among the subsets of `S` on which `v` is
linearly independent, then `v '' S ⊆ span B (v '' s)`. -/
theorem Maximal.image_subset_span_of_eventually_apply_eq {ι : Type*} {v : ι → W} {S s : Set ι}
    (hs : Maximal (fun t : Set ι ↦ t ⊆ S ∧ LinearIndepOn B v t) s)
    (hS : ∀ i ∈ S, ∀ᶠ g in F, σ g (v i) = v i)
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b) :
    v '' S ⊆ span B (v '' s) := by
  rintro _ ⟨i, hi, rfl⟩
  -- Either `i` can be added to `s`, or some `r • v i` with `r ≠ 0` is a combination of `v '' s`.
  by_cases h : ∀ r : B, r • v i ∈ span B (v '' s) → r = 0
  · exact subset_span <| Set.mem_image_of_mem v <| hs.2 ⟨Set.insert_subset hi hs.1.1,
      hs.1.2.insert' h⟩ (Set.subset_insert _ _) (Set.mem_insert _ _)
  · push Not at h
    obtain ⟨r, hr, hr0⟩ := h
    exact mem_span_of_linearIndepOn hs.1.2.id_image hfrac
      (Set.forall_mem_image.2 fun j hj ↦ hS j (hs.1.1 hj)) (hS i hi) hr0 hr

/-- Let `σ g : W →ₛₗ[ρ g] W` be semilinear maps of a torsion-free module over a commutative ring
`B` without zero divisors, and suppose every fraction `b / c` of `B` that is invariant under
`ρ g` for `F`-almost all `g` has `c ∣ b`. If `s` is a set of vectors fixed by `σ g` for
`F`-almost all `g`, `x` is such a vector too, and `a • x ∈ span B s` for some `a ≠ 0`, then
`x ∈ span B s`. -/
theorem TauCeti.mem_span_of_smul_mem_span_of_eventually_apply_eq {s : Set W} {x : W} {a : B}
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b)
    (hsF : ∀ y ∈ s, ∀ᶠ g in F, σ g y = y) (hx : ∀ᶠ g in F, σ g x = x) (ha : a ≠ 0)
    (hax : a • x ∈ span B s) : x ∈ span B s := by
  obtain ⟨t, hts, ht, hspan⟩ := exists_linearIndepOn_subset_span_eq hfrac hsF
  rw [← hspan] at hax ⊢
  exact mem_span_of_linearIndepOn ht hfrac (fun y hy ↦ hsF y (hts hy)) hx ha hax

/-- **A basis of fixed vectors.** Let `σ g : W →ₛₗ[ρ g] W` be semilinear maps of a torsion-free
module over a commutative ring `B` without zero divisors, and suppose every fraction `b / c` of
`B` that is invariant under `ρ g` for `F`-almost all `g` has `c ∣ b`. If the vectors fixed by
`σ g` for `F`-almost all `g` span `W`, then `W` has a `B`-basis of such vectors. -/
theorem TauCeti.exists_basis_forall_eventually_apply_eq
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b)
    (hspan : span B {x : W | ∀ᶠ g in F, σ g x = x} = ⊤) :
    ∃ (s : Set W) (b : Basis s B W), ∀ i, ∀ᶠ g in F, σ g (b i) = b i := by
  obtain ⟨s, hs, hsi, hss⟩ := exists_linearIndepOn_subset_span_eq
    (s := {x : W | ∀ᶠ g in F, σ g x = x}) hfrac fun _ hy ↦ hy
  have hsp : ⊤ ≤ span B (Set.range fun i : s ↦ id (i : W)) := by
    rw [← hspan, ← hss]
    exact span_mono fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩
  refine ⟨s, Basis.mk hsi.linearIndependent hsp, fun i ↦ ?_⟩
  rw [Basis.mk_apply]
  exact hs i.property

end FixedBasis
