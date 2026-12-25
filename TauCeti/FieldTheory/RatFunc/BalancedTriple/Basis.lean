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

/-! ### Coordinates of the elements of a lattice

Zero and infinity are treated together: `O` is a subring of a field `F`, with an element `u` such
that `O = K + u O`. -/

section Coordinates

variable {K F V ι : Type*} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module F V]
  [Module K V] [IsScalarTower K F V] {O : Subring F} {u : F} {L : Submodule K V} {b : ι → V}

/-- If no nontrivial `K`-combination of the `bᵢ ∈ L` lies in `u L`, then an `F`-combination of the
`bᵢ` that lies in `L` has all its coefficients in `O`. -/
private theorem coeff_mem_of_sum_mem (hu : u ∈ O)
    (hres : ∀ r ∈ O, ∃ c : K, ∃ g ∈ O, r = algebraMap K F c + u * g)
    (hfin : ∀ f : F, ∃ n : ℕ, u ^ n * f ∈ O) (hu₀ : u ≠ 0)
    (hL : ∀ r ∈ O, ∀ x ∈ L, r • x ∈ L) (hb : ∀ i, b i ∈ L)
    (h : ∀ (s : Finset ι) (c : ι → K), ∀ w ∈ L, ∑ i ∈ s, c i • b i = u • w → ∀ i ∈ s, c i = 0)
    {s : Finset ι} {f : ι → F} (hf : ∑ i ∈ s, f i • b i ∈ L) : ∀ i ∈ s, f i ∈ O := by
  classical
  have key (n : ℕ) : (∀ i ∈ s, u ^ n * f i ∈ O) → ∀ i ∈ s, f i ∈ O := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun hn => ih fun i hi => ?_
      choose! c g hg hcg using fun i hi => hres _ (hn i hi)
      have hsum : ∑ i ∈ s, c i • b i =
          u • (u ^ n • ∑ i ∈ s, f i • b i - ∑ i ∈ s, g i • b i) := by
        simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [mul_sub, ← mul_assoc, ← pow_succ', hcg i hi, add_sub_cancel_right, algebraMap_smul]
      have hc := h s c _ (L.sub_mem (hL _ (pow_mem hu n) _ hf)
        (L.sum_mem fun i hi => hL _ (hg i hi) _ (hb i))) hsum i hi
      have := hcg i hi
      rw [hc, map_zero, zero_add, pow_succ', mul_assoc] at this
      rw [mul_left_cancel₀ hu₀ this]
      exact hg i hi
  choose n hn using hfin
  refine key (∑ i ∈ s, n (f i)) fun i hi => ?_
  rw [← Finset.sum_erase_add _ _ hi, pow_add, mul_assoc]
  exact O.mul_mem (pow_mem hu _) (hn _)

/-- If no nontrivial `K`-combination of the `bᵢ ∈ L` lies in `u L`, then the `bᵢ` are linearly
independent over `F`. -/
private theorem linearIndependent_of_sum_mem (hu : u ∈ O)
    (hres : ∀ r ∈ O, ∃ c : K, ∃ g ∈ O, r = algebraMap K F c + u * g)
    (hfin : ∀ f : F, ∃ n : ℕ, u ^ n * f ∈ O) (hu₀ : u ≠ 0)
    (hL : ∀ r ∈ O, ∀ x ∈ L, r • x ∈ L) (hb : ∀ i, b i ∈ L)
    (h : ∀ (s : Finset ι) (c : ι → K), ∀ w ∈ L, ∑ i ∈ s, c i • b i = u • w → ∀ i ∈ s, c i = 0) :
    LinearIndependent F b := by
  refine linearIndependent_iff'.2 fun s f hf i hi => ?_
  by_contra hfi
  obtain ⟨n, hn⟩ := hfin (f i)⁻¹
  have h1 : ∑ i ∈ s, (u⁻¹ ^ (n + 1) * f i) • b i ∈ L := by
    simp only [mul_smul, ← Finset.smul_sum, hf, smul_zero, L.zero_mem]
  have hu' : u⁻¹ ∈ O := by
    convert O.mul_mem hn (coeff_mem_of_sum_mem hu hres hfin hu₀ hL hb h h1 i hi) using 1
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hfi, mul_one, pow_succ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hu₀, one_pow, one_mul]
  exact one_ne_zero (h {i} (fun _ => 1) (u⁻¹ • b i) (hL _ hu' _ (hb i))
    (by simp [smul_inv_smul₀ hu₀]) i (Finset.mem_singleton_self i))

/-- If `B` is a basis of `V` over `F` whose elements lie in `L`, and no nontrivial `K`-combination
of them lies in `u L`, then the elements of `L` have all their coordinates in `O`. -/
private theorem repr_mem_of_sum_mem (B : Module.Basis ι F V) (hu : u ∈ O)
    (hres : ∀ r ∈ O, ∃ c : K, ∃ g ∈ O, r = algebraMap K F c + u * g)
    (hfin : ∀ f : F, ∃ n : ℕ, u ^ n * f ∈ O) (hu₀ : u ≠ 0)
    (hL : ∀ r ∈ O, ∀ x ∈ L, r • x ∈ L) (hb : ∀ i, B i ∈ L)
    (h : ∀ (s : Finset ι) (c : ι → K), ∀ w ∈ L, ∑ i ∈ s, c i • B i = u • w → ∀ i ∈ s, c i = 0)
    {x : V} (hx : x ∈ L) (i : ι) : B.repr x i ∈ O := by
  by_cases hi : i ∈ (B.repr x).support
  · rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum] at hx
    exact coeff_mem_of_sum_mem hu hres hfin hu₀ hL hb h hx i hi
  · rw [Finsupp.notMem_support_iff.1 hi]
    exact O.zero_mem

end Coordinates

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

/-- Suppose that `O = K + u O`, and that no nonzero constant is a multiple of `u`. In a module `M`
over `O` with a basis, the `K`-span of the basis is a complement of `u M`. -/
private theorem disjoint_and_exists_of_basis {O M : Type*} [CommRing O] [Algebra K O]
    [AddCommGroup M] [Module O M] [Module K M] [IsScalarTower K O M] (B : Module.Basis ι O M)
    {u : O} (hres : ∀ r : O, ∃ (c : K) (g : O), r = algebraMap K O c + u * g)
    (hu : ∀ (c : K) (r : O), algebraMap K O c = u * r → c = 0) :
    (∀ e ∈ Submodule.span K (Set.range B), ∀ w : M, e = u • w → e = 0) ∧
      ∀ x : M, ∃ e ∈ Submodule.span K (Set.range B), ∃ w : M, x = e + u • w := by
  constructor
  · intro e he w h
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 he
    suffices c = 0 by simp [this]
    ext i
    refine hu (c i) (B.repr w i) ?_
    have hc : c.sum (fun i a => a • B i) =
        Finsupp.linearCombination O B (c.mapRange (algebraMap K O) (map_zero _)) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index fun i => zero_smul O (B i)]
      simp only [algebraMap_smul]
    have := congrArg (fun x => B.repr x i) (hc.symm.trans h)
    simpa only [B.repr_linearCombination, Finsupp.mapRange_apply, map_smul, smul_apply,
      smul_eq_mul] using this
  · intro x
    have hx : x ∈ Submodule.span O (Set.range B) := by rw [B.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨x, Submodule.subset_span hx, 0, by simp⟩
    | zero => exact ⟨0, zero_mem _, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨e, he, w, rfl⟩ := hx
      obtain ⟨e', he', w', rfl⟩ := hy
      exact ⟨e + e', add_mem he he', w + w', by rw [smul_add]; abel⟩
    | smul r x _ hx =>
      obtain ⟨e, he, w, rfl⟩ := hx
      obtain ⟨c, g, h⟩ := hres r
      refine ⟨c • e, Submodule.smul_mem _ c he, g • e + r • w, ?_⟩
      rw [smul_add, smul_add, smul_comm r u w, smul_smul u g, ← add_assoc,
        ← algebraMap_smul O c e, ← add_smul, ← h]

variable (K) in
/-- `T⁻¹` has a pole at `T = 0`. -/
private theorem X_inv_notMem_regularSubring_zero :
    (RatFunc.X : RatFunc K)⁻¹ ∉ regularSubring (0 : K) := by
  simp

/-- If `L₀` has a basis over `A₀` which is a `K`-basis of `E`, then `E → L₀ / T L₀` is bijective. -/
private theorem bijective_latticeSectionsToZeroLattice_of_basis
    (B : Module.Basis ι (regularSubring (0 : K)) L₀)
    (hB : Submodule.span K (Set.range fun i => (B i : V)) = latticeSections Q L₀ L_inf) :
    Function.Bijective (latticeSectionsToZeroLattice Q L₀ L_inf) := by
  obtain ⟨h1, h2⟩ := disjoint_and_exists_of_basis (K := K) B (u := zeroUniformizer K)
    (fun r => by
      obtain ⟨c, g, hg, h⟩ := exists_eq_algebraMap_add_X_mul_of_mem_regularSubring_zero r.property
      exact ⟨c, ⟨g, hg⟩, Subtype.ext (by simpa using h)⟩)
    fun c r h => by
      by_contra hc
      refine X_inv_notMem_regularSubring_zero K ?_
      have h' : algebraMap K (RatFunc K) c = RatFunc.X * (r : RatFunc K) := by
        simpa using congrArg Subtype.val h
      rw [show (RatFunc.X : RatFunc K)⁻¹ = r * algebraMap K (RatFunc K) c⁻¹ from
        inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← h', ← map_mul, mul_inv_cancel₀ hc,
          map_one])]
      have hc' := (algebraMap K (regularSubring (0 : K)) c⁻¹).property
      rw [coe_algebraMap_regularSubring] at hc'
      exact mul_mem r.property hc'
  have hE (x : L₀) : x ∈ Submodule.span K (Set.range B) ↔ (x : V) ∈ latticeSections Q L₀ L_inf := by
    rw [← hB, show (fun i => (B i : V)) = (L₀.subtype.restrictScalars K) ∘ B from rfl,
      Set.range_comp, Submodule.span_image]
    exact (Function.Injective.mem_set_image (f := L₀.subtype.restrictScalars K)
      Subtype.val_injective).symm
  refine bijective_latticeSectionsToZeroLattice_iff.2 ⟨fun e he w hw h => ?_, fun x hx => ?_⟩
  · have he₀ := (mem_latticeSections.1 he).2.1
    exact congrArg Subtype.val (h1 ⟨e, he₀⟩ ((hE _).2 he) ⟨w, hw⟩ (Subtype.ext (by
      simpa [Subring.smul_def] using h)))
  · obtain ⟨e, he, w, h⟩ := h2 ⟨x, hx⟩
    exact ⟨e, (hE e).1 he, w, w.property, by
      simpa [Subring.smul_def] using congrArg Subtype.val h⟩

/-- If `L_∞` has a basis over `A_∞` which is a `K`-basis of `E`, then `E → L_∞ / T⁻¹ L_∞` is
bijective. -/
private theorem bijective_latticeSectionsToInftyLattice_of_basis
    (B : Module.Basis ι (Place.infty K).integers L_inf)
    (hB : Submodule.span K (Set.range fun i => (B i : V)) = latticeSections Q L₀ L_inf) :
    Function.Bijective (latticeSectionsToInftyLattice Q L₀ L_inf) := by
  obtain ⟨h1, h2⟩ := disjoint_and_exists_of_basis (K := K) B (u := inftyUniformizer K)
    (fun r => by
      obtain ⟨c, g, hg, h⟩ := exists_eq_algebraMap_add_X_inv_mul_of_mem_integers_infty r.property
      exact ⟨c, ⟨g, hg⟩, Subtype.ext (by simpa using h)⟩)
    fun c r h => by
      by_contra hc
      refine Place.X_notMem_integers_iff_eq_infty.mpr (rfl : Place.infty K = _) ?_
      have h' : algebraMap K (RatFunc K) c = RatFunc.X⁻¹ * (r : RatFunc K) := by
        simpa using congrArg Subtype.val h
      rw [show (RatFunc.X : RatFunc K) = r * algebraMap K (RatFunc K) c⁻¹ from
        (inv_inv _).symm.trans <| inv_eq_of_mul_eq_one_right (by
          rw [← mul_assoc, ← h', ← map_mul, mul_inv_cancel₀ hc, map_one])]
      exact mul_mem r.property (algebraMap K (Place.infty K).integers c⁻¹).property
  have hE (x : L_inf) :
      x ∈ Submodule.span K (Set.range B) ↔ (x : V) ∈ latticeSections Q L₀ L_inf := by
    rw [← hB, show (fun i => (B i : V)) = (L_inf.subtype.restrictScalars K) ∘ B from rfl,
      Set.range_comp, Submodule.span_image]
    exact (Function.Injective.mem_set_image (f := L_inf.subtype.restrictScalars K)
      Subtype.val_injective).symm
  refine bijective_latticeSectionsToInftyLattice_iff.2 ⟨fun e he w hw h => ?_, fun x hx => ?_⟩
  · have he₀ := (mem_latticeSections.1 he).2.2
    exact congrArg Subtype.val (h1 ⟨e, he₀⟩ ((hE _).2 he) ⟨w, hw⟩ (Subtype.ext (by
      simpa [inftyUniformizer_smul] using h)))
  · obtain ⟨e, he, w, h⟩ := h2 ⟨x, hx⟩
    exact ⟨e, (hE e).1 he, w, w.property, by
      simpa [inftyUniformizer_smul] using congrArg Subtype.val h⟩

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

private theorem span_range_coe (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Submodule.span K (Set.range fun i => (b i : V)) = latticeSections Q L₀ L_inf := by
  rw [show (fun i => (b i : V)) = (latticeSections Q L₀ L_inf).subtype ∘ b from rfl,
    Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- If one of `Q`, `L₀` and `L_∞` spans `V` and is the scalar extension of `E`, then `E` spans
`V`. -/
private theorem span_latticeSections_eq_top_of_isBaseChange {O : Type*} [CommRing O] [Algebra K O]
    [Algebra O (RatFunc K)] [Module O V] [IsScalarTower O (RatFunc K) V] {L : Submodule O V}
    [Module K L] [IsScalarTower K O L] {f : latticeSections Q L₀ L_inf →ₗ[K] L}
    (hf : ∀ x, (f x : V) = x)
    (h : IsBaseChange O f) (hL : Submodule.span (RatFunc K) (L : Set V) = ⊤) :
    Submodule.span (RatFunc K) (latticeSections Q L₀ L_inf : Set V) = ⊤ := by
  refine top_le_iff.1 (hL ▸ Submodule.span_le.2 fun x hx => ?_)
  refine h.inductionOn (motive := fun y : L => (y : V) ∈ Submodule.span (RatFunc K)
    (latticeSections Q L₀ L_inf : Set V)) ⟨x, hx⟩
    (fun e => hf e ▸ Submodule.subset_span e.property) (fun r y hy => ?_)
    fun y z hy hz => add_mem hy hz
  rw [Submodule.coe_smul, ← algebraMap_smul (RatFunc K) r (y : V)]
  exact Submodule.smul_mem _ _ hy

/-- If `L₀` is the scalar extension of `E` to `A₀`, then `E → L₀ / T L₀` is bijective. -/
theorem bijective_latticeSectionsToZeroLattice_of_isBaseChange_zeroLattice
    (h : IsBaseChange (regularSubring (0 : K)) (latticeSectionsInclZeroLattice Q L₀ L_inf)) :
    Function.Bijective (latticeSectionsToZeroLattice Q L₀ L_inf) :=
  bijective_latticeSectionsToZeroLattice_of_basis (h.basis (.ofVectorSpace K _)) <| by
    simpa only [IsBaseChange.basis_apply, coe_latticeSectionsInclZeroLattice] using span_range_coe _

/-- If `L_∞` is the scalar extension of `E` to `A_∞`, then `E → L_∞ / T⁻¹ L_∞` is bijective. -/
theorem bijective_latticeSectionsToInftyLattice_of_isBaseChange_inftyLattice
    (h : IsBaseChange (Place.infty K).integers (latticeSectionsInclInftyLattice Q L₀ L_inf)) :
    Function.Bijective (latticeSectionsToInftyLattice Q L₀ L_inf) :=
  bijective_latticeSectionsToInftyLattice_of_basis (h.basis (.ofVectorSpace K _)) <| by
    simpa only [IsBaseChange.basis_apply, coe_latticeSectionsInclInftyLattice] using
      span_range_coe _

/-! ### Injectivity at zero

The basis of a balanced triple needs only that no nonzero element of `E` lies in `T L₀`. This is
also what the scalar extension criterion for `Q` provides. -/

section Injective

variable
  (hinj : ∀ e ∈ latticeSections Q L₀ L_inf, ∀ w ∈ L₀, e = (RatFunc.X : RatFunc K) • w → e = 0)

include hinj

private theorem coeff_eq_zero_of_forall {v : ι → latticeSections Q L₀ L_inf}
    (hv : LinearIndependent K v) (s : Finset ι) (c : ι → K) (w : V) (hw : w ∈ L₀)
    (hs : ∑ i ∈ s, c i • (v i : V) = (RatFunc.X : RatFunc K) • w) : ∀ i ∈ s, c i = 0 :=
  linearIndependent_iff'.1 hv s c <| Subtype.ext <|
    hinj (∑ i ∈ s, c i • v i : latticeSections Q L₀ L_inf) (Subtype.property _) w hw
      (by simpa using hs)

private theorem linearIndependent_coe_of_forall {v : ι → latticeSections Q L₀ L_inf}
    (hv : LinearIndependent K v) : LinearIndependent (RatFunc K) fun i => (v i : V) :=
  linearIndependent_of_sum_mem (L := L₀.restrictScalars K) X_mem_regularSubring_zero
    (fun _ => exists_eq_algebraMap_add_X_mul_of_mem_regularSubring_zero)
    RatFunc.exists_X_pow_mul_mem_regularSubring RatFunc.X_ne_zero
    (fun r hr _ hx => L₀.smul_mem ⟨r, hr⟩ hx)
    (fun i => (mem_latticeSections.1 (v i).property).2.1) (coeff_eq_zero_of_forall hinj hv)

private theorem span_range_eq_zeroLattice_of_forall
    (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) (B : Module.Basis ι (RatFunc K) V)
    (hB : ∀ i, B i = b i) : Submodule.span (regularSubring (0 : K)) (Set.range B) = L₀ := by
  have hb (i : ι) : B i ∈ L₀ := hB i ▸ (mem_latticeSections.1 (b i).property).2.1
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx =>
    (Module.Basis.mem_span_iff_repr_mem _ _ _).2 fun i => ⟨⟨_, repr_mem_of_sum_mem
      (L := L₀.restrictScalars K) B X_mem_regularSubring_zero
      (fun _ => exists_eq_algebraMap_add_X_mul_of_mem_regularSubring_zero)
      RatFunc.exists_X_pow_mul_mem_regularSubring RatFunc.X_ne_zero
      (fun r hr _ hx => L₀.smul_mem ⟨r, hr⟩ hx) hb ?_ hx i⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hb i
  · intro s c w hw
    simpa only [hB] using coeff_eq_zero_of_forall hinj b.linearIndependent s c w hw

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
  by_contra hne
  refine X_inv_notMem_regularSubring_zero K ?_
  have hd : (RatFunc.X : RatFunc K)⁻¹ =
      algebraMap K (RatFunc K) (b.repr ⟨w, hwE⟩ i * (b.repr ⟨e, he⟩ i)⁻¹) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [map_mul, ← mul_assoc, ← hc, ← map_mul, mul_inv_cancel₀ (by simpa using hne), map_one]
  rw [hd, ← coe_algebraMap_regularSubring]
  exact Subtype.property _

/-- If `Q` spans `V` and is the scalar extension of `E` to the Laurent polynomials, then
`E → L₀ / T L₀` is bijective. -/
theorem bijective_latticeSectionsToZeroLattice_of_isBaseChange_form
    (hQ : Submodule.span (RatFunc K) (Q : Set V) = ⊤)
    (h : IsBaseChange (laurentToRatFunc K).range (latticeSectionsInclForm Q L₀ L_inf)) :
    Function.Bijective (latticeSectionsToZeroLattice Q L₀ L_inf) := by
  have hinj := eq_zero_of_isBaseChange_form h
  let b := Module.Basis.ofVectorSpace K (latticeSections Q L₀ L_inf)
  let B : Module.Basis _ (RatFunc K) V :=
    .mk (linearIndependent_coe_of_forall hinj b.linearIndependent)
      ((span_latticeSections_eq_top_of_isBaseChange
        (coe_latticeSectionsInclForm Q L₀ L_inf) h hQ).ge.trans (Submodule.span_le.2 fun _ hx =>
          Submodule.span_le_restrictScalars K (RatFunc K) _ ((span_range_coe b).ge hx)))
  refine bijective_latticeSectionsToZeroLattice_of_basis ((B.restrictScalars _).map
    (LinearEquiv.ofEq _ _ (span_range_eq_zeroLattice_of_forall hinj b B (by simp [B])))) ?_
  simpa [B] using span_range_coe b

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
  linearIndependent_coe_of_forall h.eq_zero_of_eq_X_smul hv

/-- A `K`-basis of `E` spans `Q` over the Laurent polynomials. -/
theorem span_range_coe_eq_form (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Submodule.span (laurentToRatFunc K).range (Set.range fun i => (b i : V)) = Q := by
  conv_rhs => rw [← h.span_latticeSections_eq_form, ← span_range_coe b]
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
  span_range_eq_zeroLattice_of_forall h.eq_zero_of_eq_X_smul b _ (h.basis_apply b)

/-- The basis of a balanced triple is a basis of `L_∞` over `A_∞`. -/
theorem span_range_basis_eq_inftyLattice (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Submodule.span (Place.infty K).integers (Set.range (h.basis b)) = L_inf := by
  have hinj := (bijective_latticeSectionsToInftyLattice_iff.1
    ((isBalancedTriple_iff_bijective_latticeSectionsToInftyLattice h.span_form_eq_top
      h.span_zeroLattice_eq_top h.span_inftyLattice_eq_top).1 h)).1
  have hb (i : ι) : h.basis b i ∈ L_inf :=
    h.basis_apply b i ▸ (mem_latticeSections.1 (b i).property).2.2
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx =>
    (Module.Basis.mem_span_iff_repr_mem _ _ _).2 fun i => ⟨⟨_, repr_mem_of_sum_mem
      (O := (Place.infty K).integers.toSubring) (L := L_inf.restrictScalars K) (h.basis b)
      Place.inv_X_mem_integers_infty
      (fun _ => exists_eq_algebraMap_add_X_inv_mul_of_mem_integers_infty)
      RatFunc.exists_X_inv_pow_mul_mem_integers_infty (inv_ne_zero RatFunc.X_ne_zero)
      (fun r hr _ hx => L_inf.smul_mem ⟨r, hr⟩ hx) hb (fun s c w hw hs => ?_) hx i⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hb i
  · exact linearIndependent_iff'.1 b.linearIndependent s c <| Subtype.ext <|
      hinj (∑ i ∈ s, c i • b i : latticeSections Q L₀ L_inf) (Subtype.property _) w hw
        (by simpa using hs)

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
    rw [← span_range_coe b', Submodule.span_le]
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
