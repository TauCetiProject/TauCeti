/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.FieldTheory.RatFunc.BalancedTriple.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.FieldTheory.RatFunc.LatticeApproximation
import TauCeti.FieldTheory.RatFunc.Laurent.Regular
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Bases of balanced triples

Let `(Q, L₀, L_∞)` be a triple in a vector space `V` over `K(T)`, and let `E = Q ∩ L₀ ∩ L_∞`. If the
triple is balanced, then a `K`-basis of `E` is at the same time a basis of `V` over `K(T)`, of `Q`
over `K[T, T⁻¹]`, of `L₀` over `A₀` and of `L_∞` over `A_∞`. So `Q`, `L₀` and `L_∞` are the scalar
extensions of `E`. Conversely, a triple spanned by a basis of `V` is
balanced, and a triple is balanced as soon as one of `Q`, `L₀` and `L_∞` spans `V` and is the scalar
extension of `E`.

Consequently there are no proper inclusions between balanced triples in the same space. Neither
statement needs `V` to be finite-dimensional.

## Main definitions

* `TauCeti.IsBalancedTriple.basis`: the basis of `V` given by a `K`-basis of `E`.

## Main results

* `TauCeti.isBalancedTriple_span_range`: a basis of `V` spans a balanced triple.
* `TauCeti.isBalancedTriple_iff_isBaseChange_form`,
  `TauCeti.isBalancedTriple_iff_isBaseChange_zeroLattice` and
  `TauCeti.isBalancedTriple_iff_isBaseChange_inftyLattice`: the triple is balanced exactly when
  `Q`, or `L₀`, or `L_∞`, is the scalar extension of `E`. Each criterion assumes only that the
  member in question spans `V`.
* `TauCeti.IsBalancedTriple.eq_of_le`: nested balanced triples are equal.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485,
  Lemmas 2.1.1 and 2.2.4.
* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16
  (1995), 155–197, Proposition 12.1.
-/

public section

namespace TauCeti

open RationalSpecialization

/-! ### Lattices over a ring `O = K + u O`

Zero and infinity are treated together: `O` is a `K`-algebra with an element `u` such that
`O = K + u O`, and `L` is an `O`-submodule of `V`. For the triple, `(O, u)` is `(A₀, T)` or
`(A_∞, T⁻¹)`. -/

section Lattice

variable {K O V ι : Type*} [Field K] [CommRing O] [Algebra K O] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower K O V] {u : O} {L : Submodule O V} {E : Submodule K V}

/-- If `u` is not a unit, then no nonzero constant is a multiple of `u`. -/
private theorem eq_zero_of_algebraMap_eq_mul (hu : ¬ IsUnit u) {c : K} {r : O}
    (h : algebraMap K O c = u * r) : c = 0 := by
  by_contra hc
  exact hu (isUnit_of_mul_isUnit_left (h ▸ (IsUnit.mk0 c hc).map (algebraMap K O)))

/-- Suppose that `O = K + u O` and that `u` is not a unit. If `L` has a basis over `O`, then the
`K`-span `E` of this basis is a complement of `u L` in `L`. -/
private theorem disjoint_and_exists_of_basis (B : Module.Basis ι O L)
    (hB : Submodule.span K (Set.range fun i => (B i : V)) = E)
    (hres : ∀ r : O, ∃ (c : K) (g : O), r = algebraMap K O c + u * g) (hu : ¬ IsUnit u) :
    (∀ e ∈ E, ∀ w ∈ L, e = u • w → e = 0) ∧ ∀ x ∈ L, ∃ e ∈ E, ∃ w ∈ L, x = e + u • w := by
  subst hB
  constructor
  · intro e he w hw h
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 he
    suffices c = 0 by simp [this]
    ext i
    refine eq_zero_of_algebraMap_eq_mul hu (r := B.repr ⟨w, hw⟩ i) ?_
    have hc : Finsupp.linearCombination O B (c.mapRange (algebraMap K O) (map_zero _)) =
        u • ⟨w, hw⟩ := by
      refine Subtype.ext (Eq.trans ?_ h)
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index fun i => zero_smul O (B i)]
      simp [Finsupp.sum]
    simpa only [B.repr_linearCombination, Finsupp.mapRange_apply, map_smul, smul_apply,
      smul_eq_mul] using congrArg (fun x => B.repr x i) hc
  · intro x hx
    rw [← B.span_range_coe] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨B i, Submodule.subset_span ⟨i, rfl⟩, 0, zero_mem _, by simp⟩
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨e, he, w, hw, rfl⟩ := hx
      obtain ⟨e', he', w', hw', rfl⟩ := hy
      exact ⟨e + e', add_mem he he', w + w', add_mem hw hw', by rw [smul_add]; abel⟩
    | smul r x _ hx =>
      obtain ⟨e, he, w, hw, rfl⟩ := hx
      obtain ⟨c, g, h⟩ := hres r
      have heL : e ∈ L := by
        rw [← B.span_range_coe]
        exact Submodule.span_le_restrictScalars K O _ he
      refine ⟨c • e, Submodule.smul_mem _ c he, g • e + r • w,
        add_mem (L.smul_mem g heL) (L.smul_mem r hw), ?_⟩
      rw [smul_add, smul_add, smul_comm r u w, smul_smul u g, ← add_assoc,
        ← algebraMap_smul O c e, ← add_smul, ← h]

variable {F : Type*} [Field F] [Algebra O F] [Module F V] [IsScalarTower O F V] {v : ι → E}
  (hres : ∀ r : O, ∃ (c : K) (g : O), r = algebraMap K O c + u * g)
  (hfin : ∀ f : F, ∃ (n : ℕ) (r : O), algebraMap O F r = algebraMap O F u ^ n * f)
  (hu : algebraMap O F u ≠ 0) (hE : ∀ e ∈ E, e ∈ L) (hinj : ∀ e ∈ E, ∀ w ∈ L, e = u • w → e = 0)

include hres hfin hu hE hinj

/-- Let `E ⊆ L` be such that no nonzero element of `E` lies in `u L`. If an `F`-combination of
elements of `E` that are linearly independent over `K` lies in `L`, then its coefficients lie in
`O`. -/
private theorem exists_algebraMap_eq_of_sum_mem (hv : LinearIndependent K v) {s : Finset ι}
    {f : ι → F} (hf : ∑ i ∈ s, f i • (v i : V) ∈ L) :
    ∀ i ∈ s, ∃ r : O, algebraMap O F r = f i := by
  classical
  have key (n : ℕ) : (∀ i ∈ s, ∃ r : O, algebraMap O F r = algebraMap O F u ^ n * f i) →
      ∀ i ∈ s, ∃ r : O, algebraMap O F r = f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun hn => ih fun i hi => ?_
      choose! r hr using hn
      choose c g hcg using hres
      have hsum : ∑ i ∈ s, c (r i) • (v i : V) =
          u • (u ^ n • ∑ i ∈ s, f i • (v i : V) - ∑ i ∈ s, g (r i) • (v i : V)) := by
        simp only [smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [eq_sub_iff_add_eq, ← algebraMap_smul O (c (r i)) (v i : V), smul_smul, ← add_smul,
          ← hcg, ← algebraMap_smul F (r i), hr i hi, smul_smul, ← pow_succ', mul_smul, ← map_pow,
          algebraMap_smul]
      have hc : c (r i) = 0 := linearIndependent_iff'.1 hv s (fun i => c (r i)) (Subtype.ext <|
        hinj (∑ i ∈ s, c (r i) • v i : E) (Subtype.property _) _
          (L.sub_mem (L.smul_mem _ hf) (L.sum_mem fun i _ => L.smul_mem _ (hE _ (v i).property)))
          (by simpa using hsum)) i hi
      have h := hcg (r i)
      rw [hc, map_zero, zero_add] at h
      exact ⟨g (r i), mul_left_cancel₀ hu
        (by rw [← map_mul, ← h, hr i hi, pow_succ', mul_assoc])⟩
  choose n r hr using hfin
  refine key (∑ i ∈ s, n (f i)) fun i hi => ⟨u ^ (∑ j ∈ s.erase i, n (f j)) * r (f i), ?_⟩
  rw [map_mul, map_pow, hr, ← mul_assoc, ← pow_add, Finset.sum_erase_add _ _ hi]

/-- Let `E ⊆ L` be such that no nonzero element of `E` lies in `u L`. Then elements of `E` that are
linearly independent over `K` are linearly independent over `F`. -/
private theorem linearIndependent_coe_of_forall (hv : LinearIndependent K v) :
    LinearIndependent F fun i => (v i : V) := by
  refine linearIndependent_iff'.2 fun s f hf i hi => ?_
  by_contra hfi
  obtain ⟨n, r, hr⟩ := hfin (f i)⁻¹
  obtain ⟨t, ht⟩ := exists_algebraMap_eq_of_sum_mem hres hfin hu hE hinj hv
    (f := fun j => (algebraMap O F u)⁻¹ ^ (n + 1) * f j)
    (by simp only [mul_smul, ← Finset.smul_sum, hf, smul_zero, L.zero_mem]) i hi
  have hut : (v i : V) = u • (r * t) • (v i : V) := by
    have h1 : algebraMap O F (u * (r * t)) = 1 := by
      rw [map_mul, map_mul, hr, ht, mul_mul_mul_comm, inv_mul_cancel₀ hfi, mul_one, ← mul_assoc,
        ← pow_succ', ← mul_pow, mul_inv_cancel₀ hu, one_pow]
    rw [smul_smul, ← algebraMap_smul F (u * (r * t)), h1, one_smul]
  exact hv.ne_zero i (Subtype.ext (hinj _ (v i).property _
    (L.smul_mem _ (hE _ (v i).property)) hut))

/-- Let `E ⊆ L` be such that no nonzero element of `E` lies in `u L`. If a basis of `V` over `F`
consists of elements of `E`, then it spans `L` over `O`. -/
private theorem span_range_eq_of_forall (hv : LinearIndependent K v) (B : Module.Basis ι F V)
    (hB : ∀ i, B i = v i) : Submodule.span O (Set.range B) = L := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    hB i ▸ hE _ (v i).property)) fun x hx => ?_
  rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum] at hx ⊢
  refine Submodule.sum_mem _ fun i hi => ?_
  simp only [hB] at hx
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_sum_mem hres hfin hu hE hinj hv hx i hi
  rw [← hr, algebraMap_smul]
  exact Submodule.smul_mem _ r (Submodule.subset_span ⟨i, rfl⟩)

end Lattice

variable {K V : Type*} [Field K] [AddCommGroup V] [Module (RatFunc K) V] [Module K V]
  [IsScalarTower K (RatFunc K) V]
  {Q : Submodule (laurentToRatFunc K).range V} {L₀ : Submodule (regularSubring (0 : K)) V}
  {L_inf : Submodule (Place.infty K).integers V} {ι : Type*}

/-! ### A basis spans a balanced triple -/

/-- The elements of `K(T)` which are Laurent polynomials regular at zero and at infinity are the
constants. -/
private theorem exists_algebraMap_eq {f : RatFunc K} (hf : f ∈ (laurentToRatFunc K).range)
    (h₀ : f ∈ regularSubring 0) (h_inf : f ∈ (Place.infty K).integers) :
    ∃ c : K, algebraMap K (RatFunc K) c = f := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨c, rfl⟩ :=
    laurentToRatFunc_mem_regularSubring_zero_and_mem_integers_infty_iff.1 ⟨h₀, h_inf⟩
  exact ⟨c, by simp⟩

/-- For the triple spanned by a basis `b` of `V`, the space `E` is the `K`-span of `b`. -/
theorem latticeSections_span_range (b : Module.Basis ι (RatFunc K) V) :
    latticeSections (Submodule.span (laurentToRatFunc K).range (Set.range b))
      (Submodule.span (regularSubring (0 : K)) (Set.range b))
      (Submodule.span (Place.infty K).integers (Set.range b)) = Submodule.span K (Set.range b) := by
  ext x
  simp only [mem_latticeSections, Module.Basis.mem_span_iff_repr_mem]
  refine ⟨fun ⟨hp, hr, hs⟩ i => ?_, fun h => ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩⟩
  · obtain ⟨p, hp⟩ := hp i
    obtain ⟨r, hr⟩ := hr i
    obtain ⟨s, hs⟩ := hs i
    exact exists_algebraMap_eq (hp ▸ p.property) (hr ▸ r.property) (hs ▸ s.property)
  all_goals
    obtain ⟨c, hc⟩ := h i
    exact ⟨algebraMap K _ c, (IsScalarTower.algebraMap_apply K _ (RatFunc K) c).symm.trans hc⟩

private theorem exists_eq_algebraMap_add_zeroUniformizer_mul (r : regularSubring (0 : K)) :
    ∃ (c : K) (g : regularSubring (0 : K)),
      r = algebraMap K (regularSubring (0 : K)) c + zeroUniformizer K * g := by
  obtain ⟨c, g, hg, h⟩ := exists_eq_algebraMap_add_X_mul_of_mem_regularSubring_zero r.property
  exact ⟨c, ⟨g, hg⟩, Subtype.ext (by simpa using h)⟩

private theorem exists_eq_algebraMap_add_inftyUniformizer_mul (r : (Place.infty K).integers) :
    ∃ (c : K) (g : (Place.infty K).integers),
      r = algebraMap K (Place.infty K).integers c + inftyUniformizer K * g := by
  obtain ⟨c, g, hg, h⟩ := exists_eq_algebraMap_add_X_inv_mul_of_mem_integers_infty r.property
  exact ⟨c, ⟨g, hg⟩, Subtype.ext (by simpa using h)⟩

variable (K) in
private theorem not_isUnit_zeroUniformizer : ¬ IsUnit (zeroUniformizer K) := by
  intro h
  obtain ⟨r, hr⟩ := h.exists_right_inv
  refine inv_X_notMem_regularSubring_zero K ?_
  rw [inv_eq_of_mul_eq_one_right (b := (r : RatFunc K)) (by simpa using congrArg Subtype.val hr)]
  exact r.property

variable (K) in
private theorem not_isUnit_inftyUniformizer : ¬ IsUnit (inftyUniformizer K) := by
  intro h
  obtain ⟨r, hr⟩ := h.exists_right_inv
  refine Place.X_notMem_integers_iff_eq_infty.mpr (rfl : Place.infty K = _) ?_
  rw [← inv_inv (RatFunc.X : RatFunc K),
    inv_eq_of_mul_eq_one_right (b := (r : RatFunc K)) (by simpa using congrArg Subtype.val hr)]
  exact r.property

/-- If `L₀` has a basis over `A₀` which is a `K`-basis of `E`, then `E → L₀ / T L₀` is bijective. -/
private theorem bijective_latticeSectionsToZeroLattice_of_basis
    (B : Module.Basis ι (regularSubring (0 : K)) L₀)
    (hB : Submodule.span K (Set.range fun i => (B i : V)) = latticeSections Q L₀ L_inf) :
    Function.Bijective (latticeSectionsToZeroLattice Q L₀ L_inf) :=
  bijective_latticeSectionsToZeroLattice_iff.2 <| by
    simpa only [zeroUniformizer_smul] using disjoint_and_exists_of_basis B hB
      exists_eq_algebraMap_add_zeroUniformizer_mul (not_isUnit_zeroUniformizer K)

/-- If `L_∞` has a basis over `A_∞` which is a `K`-basis of `E`, then `E → L_∞ / T⁻¹ L_∞` is
bijective. -/
private theorem bijective_latticeSectionsToInftyLattice_of_basis
    (B : Module.Basis ι (Place.infty K).integers L_inf)
    (hB : Submodule.span K (Set.range fun i => (B i : V)) = latticeSections Q L₀ L_inf) :
    Function.Bijective (latticeSectionsToInftyLattice Q L₀ L_inf) :=
  bijective_latticeSectionsToInftyLattice_iff.2 <| by
    simpa only [inftyUniformizer_smul] using disjoint_and_exists_of_basis B hB
      exists_eq_algebraMap_add_inftyUniformizer_mul (not_isUnit_inftyUniformizer K)

/-- **A basis spans a balanced triple.** -/
theorem isBalancedTriple_span_range (b : Module.Basis ι (RatFunc K) V) :
    IsBalancedTriple (Submodule.span (laurentToRatFunc K).range (Set.range b))
      (Submodule.span (regularSubring (0 : K)) (Set.range b))
      (Submodule.span (Place.infty K).integers (Set.range b)) where
  span_form_eq_top := by rw [Submodule.span_span_of_tower, b.span_eq]
  span_zeroLattice_eq_top := by rw [Submodule.span_span_of_tower, b.span_eq]
  span_inftyLattice_eq_top := by rw [Submodule.span_span_of_tower, b.span_eq]
  bijective_latticeSectionsToZeroLattice :=
    bijective_latticeSectionsToZeroLattice_of_basis
        (b.restrictScalars (regularSubring (0 : K))) <| by
      simp only [Module.Basis.restrictScalars_apply, latticeSections_span_range]

/-- If one of `Q`, `L₀` and `L_∞` spans `V` and is the scalar extension of `E`, then `E` spans
`V`. -/
private theorem span_latticeSections_eq_top_of_isBaseChange {O : Type*} [CommRing O] [Algebra K O]
    [Algebra O (RatFunc K)] [Module O V] [IsScalarTower O (RatFunc K) V] {L : Submodule O V}
    [Module K L] [IsScalarTower K O L] {f : latticeSections Q L₀ L_inf →ₗ[K] L}
    (hf : ∀ x, (f x : V) = x)
    (h : IsBaseChange O f) (hL : Submodule.span (RatFunc K) (L : Set V) = ⊤) :
    Submodule.span (RatFunc K) (latticeSections Q L₀ L_inf : Set V) = ⊤ := by
  have hE : Submodule.span O (latticeSections Q L₀ L_inf : Set V) = L := by
    have h1 := congrArg (Submodule.map L.subtype) h.span_range_eq_top
    rwa [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp,
      show L.subtype ∘ f = Subtype.val from funext hf, Subtype.range_coe] at h1
  rw [← Submodule.span_span_of_tower O, hE, hL]

/-- If `L₀` is the scalar extension of `E` to `A₀`, then `E → L₀ / T L₀` is bijective. -/
theorem bijective_latticeSectionsToZeroLattice_of_isBaseChange_zeroLattice
    (h : IsBaseChange (regularSubring (0 : K)) (latticeSectionsInclZeroLattice Q L₀ L_inf)) :
    Function.Bijective (latticeSectionsToZeroLattice Q L₀ L_inf) :=
  bijective_latticeSectionsToZeroLattice_of_basis (h.basis (.ofVectorSpace K _)) <| by
    simpa only [IsBaseChange.basis_apply, coe_latticeSectionsInclZeroLattice] using
      (Module.Basis.ofVectorSpace K (latticeSections Q L₀ L_inf)).span_range_coe

/-- If `L_∞` is the scalar extension of `E` to `A_∞`, then `E → L_∞ / T⁻¹ L_∞` is bijective. -/
theorem bijective_latticeSectionsToInftyLattice_of_isBaseChange_inftyLattice
    (h : IsBaseChange (Place.infty K).integers (latticeSectionsInclInftyLattice Q L₀ L_inf)) :
    Function.Bijective (latticeSectionsToInftyLattice Q L₀ L_inf) :=
  bijective_latticeSectionsToInftyLattice_of_basis (h.basis (.ofVectorSpace K _)) <| by
    simpa only [IsBaseChange.basis_apply, coe_latticeSectionsInclInftyLattice] using
      (Module.Basis.ofVectorSpace K (latticeSections Q L₀ L_inf)).span_range_coe

/-! ### Injectivity at zero

The basis of a balanced triple needs only that no nonzero element of `E` lies in `T L₀`. This is
also what the scalar extension criterion for `Q` provides. -/

private theorem algebraMap_zeroUniformizer :
    algebraMap (regularSubring (0 : K)) (RatFunc K) (zeroUniformizer K) = RatFunc.X := by
  rw [Algebra.algebraMap_ofSubring, Subring.subtype_apply, coe_zeroUniformizer]

private theorem exists_eq_zeroUniformizer_pow_mul (f : RatFunc K) :
    ∃ (n : ℕ) (r : regularSubring (0 : K)), algebraMap (regularSubring (0 : K)) (RatFunc K) r =
      algebraMap (regularSubring (0 : K)) (RatFunc K) (zeroUniformizer K) ^ n * f := by
  obtain ⟨n, hn⟩ := f.exists_X_pow_mul_mem_regularSubring
  exact ⟨n, ⟨_, hn⟩, by
    rw [algebraMap_zeroUniformizer, Algebra.algebraMap_ofSubring, Subring.subtype_apply]⟩

section Injective

variable
  (hinj : ∀ e ∈ latticeSections Q L₀ L_inf, ∀ w ∈ L₀, e = (RatFunc.X : RatFunc K) • w → e = 0)

include hinj

private theorem linearIndependent_coe_of_zeroLattice {v : ι → latticeSections Q L₀ L_inf}
    (hv : LinearIndependent K v) : LinearIndependent (RatFunc K) fun i => (v i : V) :=
  linearIndependent_coe_of_forall exists_eq_algebraMap_add_zeroUniformizer_mul
    exists_eq_zeroUniformizer_pow_mul (algebraMap_zeroUniformizer.trans_ne RatFunc.X_ne_zero)
    (fun _ he => (mem_latticeSections.1 he).2.1) (by simpa only [zeroUniformizer_smul] using hinj)
    hv

private theorem span_range_eq_zeroLattice
    (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) (B : Module.Basis ι (RatFunc K) V)
    (hB : ∀ i, B i = b i) : Submodule.span (regularSubring (0 : K)) (Set.range B) = L₀ :=
  span_range_eq_of_forall exists_eq_algebraMap_add_zeroUniformizer_mul
    exists_eq_zeroUniformizer_pow_mul (algebraMap_zeroUniformizer.trans_ne RatFunc.X_ne_zero)
    (fun _ he => (mem_latticeSections.1 he).2.1) (by simpa only [zeroUniformizer_smul] using hinj)
    b.linearIndependent B hB

end Injective

/-- If `Q` is the scalar extension of `E` to the Laurent polynomials, then no nonzero element of `E`
lies in `T L₀`: it would be `T e` with `e ∈ E`. -/
private theorem eq_zero_of_isBaseChange_form
    (h : IsBaseChange (laurentToRatFunc K).range (latticeSectionsInclForm Q L₀ L_inf)) :
    ∀ e ∈ latticeSections Q L₀ L_inf, ∀ w ∈ L₀, e = (RatFunc.X : RatFunc K) • w → e = 0 := by
  intro e he w hw hew
  obtain ⟨heQ, -, he_inf⟩ := mem_latticeSections.1 he
  have hwe : w = (RatFunc.X : RatFunc K)⁻¹ • e := by rw [hew, inv_smul_smul₀ RatFunc.X_ne_zero]
  have hwE : w ∈ latticeSections Q L₀ L_inf := mem_latticeSections.2
    ⟨by simpa [hwe] using Q.ratFunc_X_zpow_smul_mem_of_range_laurentToRatFunc (-1) heQ, hw,
      hwe ▸ L_inf.ratFunc_X_inv_smul_mem_of_integers_infty he_inf⟩
  let b := Module.Basis.ofVectorSpace K (latticeSections Q L₀ L_inf)
  let t : (laurentToRatFunc K).range := ⟨RatFunc.X, LaurentPolynomial.T 1, by simp⟩
  have ht : latticeSectionsInclForm Q L₀ L_inf ⟨e, he⟩ =
      t • latticeSectionsInclForm Q L₀ L_inf ⟨w, hwE⟩ :=
    Subtype.ext (by simpa [t, Subalgebra.smul_def] using hew)
  suffices (⟨e, he⟩ : latticeSections Q L₀ L_inf) = 0 from congrArg Subtype.val this
  refine b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)
  -- The coordinates of `e` and `w` are constants `c` and `d` with `c = T d`.
  have hc : algebraMap K (RatFunc K) (b.repr ⟨e, he⟩ i) =
      RatFunc.X * algebraMap K (RatFunc K) (b.repr ⟨w, hwE⟩ i) := by
    have := congrArg (fun x => (h.basis b).repr x i) ht
    simp only [map_smul, smul_apply, smul_eq_mul, h.basis_repr_comp_apply] at this
    simpa [t] using congrArg Subtype.val this
  exact eq_zero_of_algebraMap_eq_mul (not_isUnit_zeroUniformizer K)
    (r := algebraMap K (regularSubring (0 : K)) (b.repr ⟨w, hwE⟩ i))
    (Subtype.ext (by simpa using hc))

/-- If `Q` spans `V` and is the scalar extension of `E` to the Laurent polynomials, then
`E → L₀ / T L₀` is bijective. -/
theorem bijective_latticeSectionsToZeroLattice_of_isBaseChange_form
    (hQ : Submodule.span (RatFunc K) (Q : Set V) = ⊤)
    (h : IsBaseChange (laurentToRatFunc K).range (latticeSectionsInclForm Q L₀ L_inf)) :
    Function.Bijective (latticeSectionsToZeroLattice Q L₀ L_inf) := by
  have hinj := eq_zero_of_isBaseChange_form h
  let b := Module.Basis.ofVectorSpace K (latticeSections Q L₀ L_inf)
  let B : Module.Basis _ (RatFunc K) V :=
    .mk (linearIndependent_coe_of_zeroLattice hinj b.linearIndependent)
      ((span_latticeSections_eq_top_of_isBaseChange
        (coe_latticeSectionsInclForm Q L₀ L_inf) h hQ).ge.trans (Submodule.span_le.2 fun _ hx =>
          Submodule.span_le_restrictScalars K (RatFunc K) _ (b.span_range_coe.ge hx)))
  refine bijective_latticeSectionsToZeroLattice_of_basis ((B.restrictScalars _).map
    (LinearEquiv.ofEq _ _ (span_range_eq_zeroLattice hinj b B (by simp [B])))) ?_
  simp [B]

/-! ### The basis given by a balanced triple -/

namespace IsBalancedTriple

variable (h : IsBalancedTriple Q L₀ L_inf)

include h

private theorem eq_zero_of_eq_X_smul :
    ∀ e ∈ latticeSections Q L₀ L_inf, ∀ w ∈ L₀, e = (RatFunc.X : RatFunc K) • w → e = 0 :=
  (bijective_latticeSectionsToZeroLattice_iff.1 h.bijective_latticeSectionsToZeroLattice).1

/-- Elements of `E` that are linearly independent over `K` are linearly independent over
`K(T)`. -/
theorem linearIndependent_coe {v : ι → latticeSections Q L₀ L_inf} (hv : LinearIndependent K v) :
    LinearIndependent (RatFunc K) fun i => (v i : V) :=
  linearIndependent_coe_of_zeroLattice h.eq_zero_of_eq_X_smul hv

private theorem span_range_coe_eq_form (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Submodule.span (laurentToRatFunc K).range (Set.range fun i => (b i : V)) = Q := by
  conv_rhs => rw [← h.span_latticeSections_eq_form, ← b.span_range_coe]
  exact (Submodule.span_span_of_tower K _ _).symm

/-- **The basis of a balanced triple.** A `K`-basis of `E = Q ∩ L₀ ∩ L_∞` is a basis of `V` over
`K(T)`. -/
noncomputable def basis (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Module.Basis ι (RatFunc K) V :=
  .mk (h.linearIndependent_coe b.linearIndependent) <| by
    rw [← h.span_form_eq_top, Submodule.span_le]
    conv_lhs => rw [← h.span_range_coe_eq_form b]
    exact Submodule.span_le_restrictScalars _ (RatFunc K) _

@[simp]
theorem basis_apply (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) (i : ι) :
    h.basis b i = b i := by
  simp [basis]

/-- The basis of a balanced triple is a basis of `Q` over the Laurent polynomials. -/
theorem span_range_basis_eq_form (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Submodule.span (laurentToRatFunc K).range (Set.range (h.basis b)) = Q := by
  simpa only [← funext (h.basis_apply b)] using h.span_range_coe_eq_form b

/-- The basis of a balanced triple is a basis of `L₀` over `A₀`. -/
theorem span_range_basis_eq_zeroLattice (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Submodule.span (regularSubring (0 : K)) (Set.range (h.basis b)) = L₀ :=
  span_range_eq_zeroLattice h.eq_zero_of_eq_X_smul b _ (h.basis_apply b)

/-- The basis of a balanced triple is a basis of `L_∞` over `A_∞`. -/
theorem span_range_basis_eq_inftyLattice (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Submodule.span (Place.infty K).integers (Set.range (h.basis b)) = L_inf := by
  have hinj := (bijective_latticeSectionsToInftyLattice_iff.1
    ((isBalancedTriple_iff_bijective_latticeSectionsToInftyLattice h.span_form_eq_top
      h.span_zeroLattice_eq_top h.span_inftyLattice_eq_top).1 h)).1
  refine span_range_eq_of_forall exists_eq_algebraMap_add_inftyUniformizer_mul (fun f => ?_)
    (by simp [RatFunc.X_ne_zero]) (fun _ he => (mem_latticeSections.1 he).2.2)
    (by simpa only [inftyUniformizer_smul] using hinj) b.linearIndependent _ (h.basis_apply b)
  obtain ⟨n, hn⟩ := f.exists_X_inv_pow_mul_mem_integers_infty
  exact ⟨n, ⟨_, hn⟩, by simp⟩

/-- In a balanced triple, `L₀` is generated by `E = Q ∩ L₀ ∩ L_∞` over `A₀`. -/
theorem span_latticeSections_eq_zeroLattice :
    Submodule.span (regularSubring (0 : K)) (latticeSections Q L₀ L_inf : Set V) = L₀ := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => (mem_latticeSections.1 hx).2.1) ?_
  conv_lhs => rw [← h.span_range_basis_eq_zeroLattice (.ofVectorSpace K _)]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  simp

/-- In a balanced triple, `L_∞` is generated by `E = Q ∩ L₀ ∩ L_∞` over `A_∞`. -/
theorem span_latticeSections_eq_inftyLattice :
    Submodule.span (Place.infty K).integers (latticeSections Q L₀ L_inf : Set V) = L_inf := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => (mem_latticeSections.1 hx).2.2) ?_
  conv_lhs => rw [← h.span_range_basis_eq_inftyLattice (.ofVectorSpace K _)]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  simp

/-! ### Scalar extension -/

/-- In a balanced triple, `Q` is the scalar extension of `E` to the Laurent polynomials. -/
theorem isBaseChange_form :
    IsBaseChange (laurentToRatFunc K).range (latticeSectionsInclForm Q L₀ L_inf) := by
  let b := Module.Basis.ofVectorSpace K (latticeSections Q L₀ L_inf)
  refine b.isBaseChange_of_map_basis (((h.basis b).restrictScalars _).map
    (LinearEquiv.ofEq _ _ (h.span_range_basis_eq_form b))) _ fun i => Subtype.ext ?_
  simp

/-- In a balanced triple, `L₀` is the scalar extension of `E` to `A₀`. -/
theorem isBaseChange_zeroLattice :
    IsBaseChange (regularSubring (0 : K)) (latticeSectionsInclZeroLattice Q L₀ L_inf) := by
  let b := Module.Basis.ofVectorSpace K (latticeSections Q L₀ L_inf)
  refine b.isBaseChange_of_map_basis (((h.basis b).restrictScalars _).map
    (LinearEquiv.ofEq _ _ (h.span_range_basis_eq_zeroLattice b))) _ fun i => Subtype.ext ?_
  simp

/-- In a balanced triple, `L_∞` is the scalar extension of `E` to `A_∞`. -/
theorem isBaseChange_inftyLattice :
    IsBaseChange (Place.infty K).integers (latticeSectionsInclInftyLattice Q L₀ L_inf) := by
  let b := Module.Basis.ofVectorSpace K (latticeSections Q L₀ L_inf)
  refine b.isBaseChange_of_map_basis (((h.basis b).restrictScalars _).map
    (LinearEquiv.ofEq _ _ (h.span_range_basis_eq_inftyLattice b))) _ fun i => Subtype.ext ?_
  simp

/-- **Nested balanced triples are equal** (Kashiwara). If two balanced triples in `V` satisfy
`Q ⊆ Q'`, `L₀ ⊆ L₀'` and `L_∞ ⊆ L_∞'`, then they are equal. -/
theorem eq_of_le {Q' : Submodule (laurentToRatFunc K).range V}
    {L₀' : Submodule (regularSubring (0 : K)) V} {L_inf' : Submodule (Place.infty K).integers V}
    (h' : IsBalancedTriple Q' L₀' L_inf') (hQQ : Q ≤ Q') (h₀₀ : L₀ ≤ L₀')
    (h_inf_inf : L_inf ≤ L_inf') : Q = Q' ∧ L₀ = L₀' ∧ L_inf = L_inf' := by
  have hE : latticeSections Q L₀ L_inf ≤ latticeSections Q' L₀' L_inf' := fun x hx =>
    have hx := mem_latticeSections.1 hx
    mem_latticeSections.2 ⟨hQQ hx.1, h₀₀ hx.2.1, h_inf_inf hx.2.2⟩
  -- Extend a `K`-basis of `E` to one of `E'`. Both are bases of `V`, so nothing was added.
  let b := Module.Basis.ofVectorSpace K (latticeSections Q L₀ L_inf)
  have hli : LinearIndepOn K id (Set.range (Submodule.inclusion hE ∘ b)) :=
    (b.linearIndependent.map' _ (Submodule.ker_inclusion _ _ hE)).linearIndepOn_id
  let b' := Module.Basis.extend hli
  have hspan : Submodule.span (RatFunc K) (Set.range fun i => (b i : V)) = ⊤ := by
    simpa only [← funext (h.basis_apply b)] using (h.basis b).span_eq
  have hmem (j : hli.extend (Set.subset_univ _)) :
      (j : latticeSections Q' L₀' L_inf') ∈ Set.range (Submodule.inclusion hE ∘ b) := by
    by_contra hj
    refine (h'.linearIndependent_coe b'.linearIndependent).notMem_span_image
      (s := {k | (k : latticeSections Q' L₀' L_inf') ∈ Set.range (Submodule.inclusion hE ∘ b)})
      (x := j) hj ?_
    rw [top_le_iff.1 (hspan.ge.trans (Submodule.span_mono ?_))]
    · trivial
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, hli.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩, ⟨i, rfl⟩, by simp [b']⟩
  have hE' : latticeSections Q' L₀' L_inf' = latticeSections Q L₀ L_inf := by
    refine le_antisymm ?_ hE
    rw [← b'.span_range_coe, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hmem j
    simp only [b', Module.Basis.extend_apply_self, ← hi]
    exact (b i).property
  exact ⟨by rw [← h.span_latticeSections_eq_form, ← hE',
      h'.span_latticeSections_eq_form],
    by rw [← h.span_latticeSections_eq_zeroLattice, ← hE',
      h'.span_latticeSections_eq_zeroLattice],
    by rw [← h.span_latticeSections_eq_inftyLattice, ← hE',
      h'.span_latticeSections_eq_inftyLattice]⟩

end IsBalancedTriple

/-! ### The scalar extension criteria -/

/-- If `E` spans `V` and `E → L₀ / T L₀` is bijective, then the triple is balanced. -/
private theorem isBalancedTriple_of_span_latticeSections_eq_top
    (hE : Submodule.span (RatFunc K) (latticeSections Q L₀ L_inf : Set V) = ⊤)
    (h : Function.Bijective (latticeSectionsToZeroLattice Q L₀ L_inf)) :
    IsBalancedTriple Q L₀ L_inf where
  span_form_eq_top := top_le_iff.1 <| hE ▸ Submodule.span_mono fun _ hx =>
    (mem_latticeSections.1 hx).1
  span_zeroLattice_eq_top := top_le_iff.1 <| hE ▸ Submodule.span_mono fun _ hx =>
    (mem_latticeSections.1 hx).2.1
  span_inftyLattice_eq_top := top_le_iff.1 <| hE ▸ Submodule.span_mono fun _ hx =>
    (mem_latticeSections.1 hx).2.2
  bijective_latticeSectionsToZeroLattice := h

/-- **The scalar extension criterion for `Q`.** If `Q` spans `V`, then the triple is balanced
exactly when `Q` is the scalar extension of `E = Q ∩ L₀ ∩ L_∞` to the Laurent polynomials. -/
theorem isBalancedTriple_iff_isBaseChange_form
    (hQ : Submodule.span (RatFunc K) (Q : Set V) = ⊤) :
    IsBalancedTriple Q L₀ L_inf ↔
      IsBaseChange (laurentToRatFunc K).range (latticeSectionsInclForm Q L₀ L_inf) :=
  ⟨fun h => h.isBaseChange_form, fun h => isBalancedTriple_of_span_latticeSections_eq_top
    (span_latticeSections_eq_top_of_isBaseChange (coe_latticeSectionsInclForm Q L₀ L_inf) h hQ)
    (bijective_latticeSectionsToZeroLattice_of_isBaseChange_form hQ h)⟩

/-- **The scalar extension criterion at zero.** If `L₀` spans `V`, then the triple is balanced
exactly when `L₀` is the scalar extension of `E = Q ∩ L₀ ∩ L_∞` to `A₀`. -/
theorem isBalancedTriple_iff_isBaseChange_zeroLattice
    (h₀ : Submodule.span (RatFunc K) (L₀ : Set V) = ⊤) :
    IsBalancedTriple Q L₀ L_inf ↔
      IsBaseChange (regularSubring (0 : K)) (latticeSectionsInclZeroLattice Q L₀ L_inf) :=
  ⟨fun h => h.isBaseChange_zeroLattice, fun h => isBalancedTriple_of_span_latticeSections_eq_top
    (span_latticeSections_eq_top_of_isBaseChange
      (coe_latticeSectionsInclZeroLattice Q L₀ L_inf) h h₀)
    (bijective_latticeSectionsToZeroLattice_of_isBaseChange_zeroLattice h)⟩

/-- **The scalar extension criterion at infinity.** If `L_∞` spans `V`, then the triple is balanced
exactly when `L_∞` is the scalar extension of `E = Q ∩ L₀ ∩ L_∞` to `A_∞`. -/
theorem isBalancedTriple_iff_isBaseChange_inftyLattice
    (h_inf : Submodule.span (RatFunc K) (L_inf : Set V) = ⊤) :
    IsBalancedTriple Q L₀ L_inf ↔
      IsBaseChange (Place.infty K).integers (latticeSectionsInclInftyLattice Q L₀ L_inf) := by
  refine ⟨fun h => h.isBaseChange_inftyLattice, fun h => ?_⟩
  have hE := span_latticeSections_eq_top_of_isBaseChange
    (coe_latticeSectionsInclInftyLattice Q L₀ L_inf) h h_inf
  refine (isBalancedTriple_iff_bijective_latticeSectionsToInftyLattice
    (top_le_iff.1 <| hE ▸ Submodule.span_mono fun _ hx => (mem_latticeSections.1 hx).1)
    (top_le_iff.1 <| hE ▸ Submodule.span_mono fun _ hx => (mem_latticeSections.1 hx).2.1) h_inf).2
    (bijective_latticeSectionsToInftyLattice_of_isBaseChange_inftyLattice h)

end TauCeti
