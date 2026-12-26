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
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.Algebra.Module.Lattice.ResidueComplement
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

Consequently there are no proper inclusions between balanced triples in the same space. None of
these statements needs `V` to be finite-dimensional.

## Main definitions

* `TauCeti.IsBalancedTriple.basis`: for a balanced triple, the basis of `V` given by a `K`-basis of
  `E`.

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

variable {K V : Type*} [Field K] [AddCommGroup V] [Module (RatFunc K) V] [Module K V]
  [IsScalarTower K (RatFunc K) V]
  {Q : Submodule (laurentToRatFunc K).range V} {L₀ : Submodule (regularSubring (0 : K)) V}
  {L_inf : Submodule (Place.infty K).integers V} {ι : Type*}

/-! ### A basis spans a balanced triple -/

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
    exact exists_algebraMap_eq_iff_mem_range_laurentToRatFunc.2
      ⟨hp ▸ p.property, hr ▸ r.property, hs ▸ s.property⟩
  all_goals
    obtain ⟨c, hc⟩ := h i
    exact ⟨algebraMap K _ c, (IsScalarTower.algebraMap_apply K _ (RatFunc K) c).symm.trans hc⟩

/-- If `L₀` has a basis over `A₀` which is a `K`-basis of `E`, then `E → L₀ / T L₀` is bijective. -/
private theorem bijective_latticeSectionsToZeroLattice_of_basis
    (B : Module.Basis ι (regularSubring (0 : K)) L₀)
    (hB : Submodule.span K (Set.range fun i => (B i : V)) = latticeSections Q L₀ L_inf) :
    Function.Bijective (latticeSectionsToZeroLattice Q L₀ L_inf) :=
  bijective_latticeSectionsToZeroLattice_iff.2 <| by
    simpa only [zeroUniformizer_smul] using B.eq_zero_and_exists_eq_add_smul
      exists_eq_algebraMap_add_zeroUniformizer_mul (not_isUnit_zeroUniformizer K) hB

/-- If `L_∞` has a basis over `A_∞` which is a `K`-basis of `E`, then `E → L_∞ / T⁻¹ L_∞` is
bijective. -/
private theorem bijective_latticeSectionsToInftyLattice_of_basis
    (B : Module.Basis ι (Place.infty K).integers L_inf)
    (hB : Submodule.span K (Set.range fun i => (B i : V)) = latticeSections Q L₀ L_inf) :
    Function.Bijective (latticeSectionsToInftyLattice Q L₀ L_inf) :=
  bijective_latticeSectionsToInftyLattice_iff.2 <| by
    simpa only [inftyUniformizer_smul] using B.eq_zero_and_exists_eq_add_smul
      exists_eq_algebraMap_add_inftyUniformizer_mul (not_isUnit_inftyUniformizer K) hB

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

section IsBaseChange

variable {O : Type*} [CommRing O] [Algebra K O] [Module O V] {L : Submodule O V} [Module K L]
  [IsScalarTower K O L] {f : latticeSections Q L₀ L_inf →ₗ[K] L} (hf : ∀ x, (f x : V) = x)

include hf

/-- If one of `Q`, `L₀` and `L_∞` is the scalar extension of `E`, then `E` generates it. -/
private theorem span_latticeSections_eq_of_isBaseChange (h : IsBaseChange O f) :
    Submodule.span O (latticeSections Q L₀ L_inf : Set V) = L := by
  have h1 := congrArg (Submodule.map L.subtype) h.span_range_eq_top
  rwa [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp,
    show L.subtype ∘ f = Subtype.val from funext hf, Subtype.range_coe] at h1

variable [Algebra O (RatFunc K)] [IsScalarTower O (RatFunc K) V]

/-- If one of `Q`, `L₀` and `L_∞` spans `V` and is the scalar extension of `E`, then `E` spans
`V`. -/
private theorem span_latticeSections_eq_top_of_isBaseChange (h : IsBaseChange O f)
    (hL : Submodule.span (RatFunc K) (L : Set V) = ⊤) :
    Submodule.span (RatFunc K) (latticeSections Q L₀ L_inf : Set V) = ⊤ := by
  rw [← Submodule.span_span_of_tower O, span_latticeSections_eq_of_isBaseChange hf h, hL]

/-- If a basis of `V` which is a `K`-basis of `E` spans one of `Q`, `L₀` and `L_∞`, then this member
is the scalar extension of `E`. -/
private theorem isBaseChange_of_span_range_eq [IsDomain O] [FaithfulSMul O (RatFunc K)]
    (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) (B : Module.Basis ι (RatFunc K) V)
    (hB : ∀ i, B i = b i) (hL : Submodule.span O (Set.range B) = L) : IsBaseChange O f :=
  b.isBaseChange_of_map_basis ((B.restrictScalars O).map (LinearEquiv.ofEq _ _ hL)) f fun i =>
    Subtype.ext (by simp [hf, hB])

end IsBaseChange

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

/-- Suppose that no nonzero element of `E` lies in `T L₀`, that is, `E → L₀ / T L₀` is injective.
Then a basis of `V` over `K(T)` consisting of elements of `E` spans `L₀` over `A₀`. The condition
holds for a balanced triple, and also when `Q` is the scalar extension of `E`. -/
private theorem span_range_eq_zeroLattice
    (hinj : ∀ e ∈ latticeSections Q L₀ L_inf, ∀ w ∈ L₀, e = (RatFunc.X : RatFunc K) • w → e = 0)
    (B : Module.Basis ι (RatFunc K) V) (hB : ∀ i, B i ∈ latticeSections Q L₀ L_inf) :
    Submodule.span (regularSubring (0 : K)) (Set.range B) = L₀ :=
  Submodule.span_range_eq_of_forall_eq_smul exists_eq_algebraMap_add_zeroUniformizer_mul
    exists_zeroUniformizer_pow_mul_eq_algebraMap
    (by simp [Algebra.algebraMap_ofSubring, RatFunc.X_ne_zero])
    (fun _ he => (mem_latticeSections.1 he).2.1) (by simpa only [zeroUniformizer_smul] using hinj)
    B hB

/-- If `Q` is the scalar extension of `E` to the Laurent polynomials, then a `K`-basis of `E` is
linearly independent over `K(T)`. -/
private theorem linearIndependent_coe_of_isBaseChange_form
    (h : IsBaseChange (laurentToRatFunc K).range (latticeSectionsInclForm Q L₀ L_inf))
    (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    LinearIndependent (RatFunc K) fun i => (b i : V) := by
  refine (LinearIndependent.iff_fractionRing (laurentToRatFunc K).range (RatFunc K)).1 ?_
  simpa [Function.comp_def] using (h.basis b).linearIndependent.map' Q.subtype Q.ker_subtype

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
  exact ((linearIndependent_coe_of_isBaseChange_form h b).restrict_scalars' _)
    |>.eq_zero_of_mem_span_range_of_eq_smul (not_isUnit_zeroUniformizer K) (b.span_range_coe.ge he)
      (Submodule.span_le_restrictScalars K _ _ (b.span_range_coe.ge hwE)) (by simpa using hew)

/-- If `Q` spans `V` and is the scalar extension of `E` to the Laurent polynomials, then
`E → L₀ / T L₀` is bijective. -/
theorem bijective_latticeSectionsToZeroLattice_of_isBaseChange_form
    (hQ : Submodule.span (RatFunc K) (Q : Set V) = ⊤)
    (h : IsBaseChange (laurentToRatFunc K).range (latticeSectionsInclForm Q L₀ L_inf)) :
    Function.Bijective (latticeSectionsToZeroLattice Q L₀ L_inf) := by
  let b := Module.Basis.ofVectorSpace K (latticeSections Q L₀ L_inf)
  let B : Module.Basis _ (RatFunc K) V :=
    .mk (linearIndependent_coe_of_isBaseChange_form h b)
      ((span_latticeSections_eq_top_of_isBaseChange
        (coe_latticeSectionsInclForm Q L₀ L_inf) h hQ).ge.trans (Submodule.span_le.2 fun _ hx =>
          Submodule.span_le_restrictScalars K (RatFunc K) _ (b.span_range_coe.ge hx)))
  refine bijective_latticeSectionsToZeroLattice_of_basis ((B.restrictScalars _).map
    (LinearEquiv.ofEq _ _ (span_range_eq_zeroLattice (eq_zero_of_isBaseChange_form h) B (by simp [B])))) ?_
  simp [B]

/-! ### The basis given by a balanced triple -/

namespace IsBalancedTriple

variable (h : IsBalancedTriple Q L₀ L_inf)

include h

private theorem eq_zero_of_eq_X_smul :
    ∀ e ∈ latticeSections Q L₀ L_inf, ∀ w ∈ L₀, e = (RatFunc.X : RatFunc K) • w → e = 0 :=
  (bijective_latticeSectionsToZeroLattice_iff.1 h.bijective_latticeSectionsToZeroLattice).1

/-- In a balanced triple, elements of `E = Q ∩ L₀ ∩ L_∞` that are linearly independent over `K`
are linearly independent over `K(T)`. -/
theorem linearIndependent_coe {v : ι → latticeSections Q L₀ L_inf} (hv : LinearIndependent K v) :
    LinearIndependent (RatFunc K) fun i => (v i : V) :=
  Submodule.linearIndependent_coe_of_forall_eq_smul exists_eq_algebraMap_add_zeroUniformizer_mul
    exists_zeroUniformizer_pow_mul_eq_algebraMap
    (by simp [Algebra.algebraMap_ofSubring, RatFunc.X_ne_zero])
    (fun _ he => (mem_latticeSections.1 he).2.1)
    (by simpa only [zeroUniformizer_smul] using h.eq_zero_of_eq_X_smul) hv

private theorem span_range_coe_eq_form (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Submodule.span (laurentToRatFunc K).range (Set.range fun i => (b i : V)) = Q := by
  conv_rhs => rw [← h.span_latticeSections_eq_form, ← b.span_range_coe]
  exact (Submodule.span_span_of_tower K _ _).symm

/-- **The basis of a balanced triple.** For a balanced triple, a `K`-basis of `E = Q ∩ L₀ ∩ L_∞` is
a basis of `V` over `K(T)`. -/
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

/-- The basis of a balanced triple spans `Q` over the Laurent polynomials. As it is linearly
independent over `K(T)`, it is a basis of `Q`. -/
theorem span_range_basis_eq_form (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Submodule.span (laurentToRatFunc K).range (Set.range (h.basis b)) = Q := by
  simpa only [← funext (h.basis_apply b)] using h.span_range_coe_eq_form b

/-- The basis of a balanced triple spans `L₀` over `A₀`. As it is linearly independent over
`K(T)`, it is a basis of `L₀`. -/
theorem span_range_basis_eq_zeroLattice (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Submodule.span (regularSubring (0 : K)) (Set.range (h.basis b)) = L₀ :=
  span_range_eq_zeroLattice h.eq_zero_of_eq_X_smul _ (by simp)

/-- The basis of a balanced triple spans `L_∞` over `A_∞`. As it is linearly independent over
`K(T)`, it is a basis of `L_∞`. -/
theorem span_range_basis_eq_inftyLattice (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    Submodule.span (Place.infty K).integers (Set.range (h.basis b)) = L_inf := by
  have hinj := (bijective_latticeSectionsToInftyLattice_iff.1
    ((isBalancedTriple_iff_bijective_latticeSectionsToInftyLattice h.span_form_eq_top
      h.span_zeroLattice_eq_top h.span_inftyLattice_eq_top).1 h)).1
  exact Submodule.span_range_eq_of_forall_eq_smul exists_eq_algebraMap_add_inftyUniformizer_mul
    exists_inftyUniformizer_pow_mul_eq_algebraMap
    (by simp [RatFunc.X_ne_zero])
    (fun _ he => (mem_latticeSections.1 he).2.2) (by simpa only [inftyUniformizer_smul] using hinj)
    _ (by simp)

/-! ### Scalar extension -/

/-- In a balanced triple, `Q` is the scalar extension of `E` to the Laurent polynomials. -/
theorem isBaseChange_form :
    IsBaseChange (laurentToRatFunc K).range (latticeSectionsInclForm Q L₀ L_inf) :=
  isBaseChange_of_span_range_eq (coe_latticeSectionsInclForm Q L₀ L_inf) (.ofVectorSpace K _) _
    (h.basis_apply _) (h.span_range_basis_eq_form _)

/-- In a balanced triple, `L₀` is the scalar extension of `E` to `A₀`. -/
theorem isBaseChange_zeroLattice :
    IsBaseChange (regularSubring (0 : K)) (latticeSectionsInclZeroLattice Q L₀ L_inf) :=
  isBaseChange_of_span_range_eq (coe_latticeSectionsInclZeroLattice Q L₀ L_inf)
    (.ofVectorSpace K _) _ (h.basis_apply _) (h.span_range_basis_eq_zeroLattice _)

/-- In a balanced triple, `L_∞` is the scalar extension of `E` to `A_∞`. -/
theorem isBaseChange_inftyLattice :
    IsBaseChange (Place.infty K).integers (latticeSectionsInclInftyLattice Q L₀ L_inf) :=
  isBaseChange_of_span_range_eq (coe_latticeSectionsInclInftyLattice Q L₀ L_inf)
    (.ofVectorSpace K _) _ (h.basis_apply _) (h.span_range_basis_eq_inftyLattice _)

/-- In a balanced triple, `L₀` is generated by `E = Q ∩ L₀ ∩ L_∞` over `A₀`. -/
theorem span_latticeSections_eq_zeroLattice :
    Submodule.span (regularSubring (0 : K)) (latticeSections Q L₀ L_inf : Set V) = L₀ :=
  span_latticeSections_eq_of_isBaseChange (coe_latticeSectionsInclZeroLattice Q L₀ L_inf)
    h.isBaseChange_zeroLattice

/-- In a balanced triple, `L_∞` is generated by `E = Q ∩ L₀ ∩ L_∞` over `A_∞`. -/
theorem span_latticeSections_eq_inftyLattice :
    Submodule.span (Place.infty K).integers (latticeSections Q L₀ L_inf : Set V) = L_inf :=
  span_latticeSections_eq_of_isBaseChange (coe_latticeSectionsInclInftyLattice Q L₀ L_inf)
    h.isBaseChange_inftyLattice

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

/-- If `E` spans `V`, then so does every set that contains `E`. -/
private theorem span_eq_top_of_latticeSections_subset {S : Set V}
    (hE : Submodule.span (RatFunc K) (latticeSections Q L₀ L_inf : Set V) = ⊤)
    (hS : ∀ x ∈ latticeSections Q L₀ L_inf, x ∈ S) : Submodule.span (RatFunc K) S = ⊤ :=
  top_le_iff.1 (hE.ge.trans (Submodule.span_mono hS))

/-- If `E` spans `V` and `E → L₀ / T L₀` is bijective, then the triple is balanced. -/
theorem isBalancedTriple_of_span_latticeSections_eq_top
    (hE : Submodule.span (RatFunc K) (latticeSections Q L₀ L_inf : Set V) = ⊤)
    (h : Function.Bijective (latticeSectionsToZeroLattice Q L₀ L_inf)) :
    IsBalancedTriple Q L₀ L_inf where
  span_form_eq_top := span_eq_top_of_latticeSections_subset hE fun _ hx =>
    (mem_latticeSections.1 hx).1
  span_zeroLattice_eq_top := span_eq_top_of_latticeSections_subset hE fun _ hx =>
    (mem_latticeSections.1 hx).2.1
  span_inftyLattice_eq_top := span_eq_top_of_latticeSections_subset hE fun _ hx =>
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
    (span_eq_top_of_latticeSections_subset hE fun _ hx => (mem_latticeSections.1 hx).1)
    (span_eq_top_of_latticeSections_subset hE fun _ hx => (mem_latticeSections.1 hx).2.1) h_inf).2
    (bijective_latticeSectionsToInftyLattice_of_isBaseChange_inftyLattice h)

end TauCeti
