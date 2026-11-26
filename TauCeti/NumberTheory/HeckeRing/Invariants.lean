/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.NumberTheory.HeckeRing.Associativity
public import TauCeti.RepresentationTheory.Coset
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Hecke operators on invariants

Let `ρ` be a representation of a group `G` on an `R`-module `A`, and let `(Δ, Γ₁, Γ₂)` be a Hecke
triple in `G`. A double coset `D = Γ₁ g Γ₂` is a finite disjoint union of left cosets
`D = ⊔ᵢ bᵢ Γ₂`, and the **Hecke operator** of `D` on invariants is

`[D] : A^{Γ₂} → A^{Γ₁}`, `a ↦ ∑ᵢ ρ(bᵢ) a`.

Each summand depends only on the left coset `bᵢ Γ₂` because `a` is `Γ₂`-invariant, and left
multiplication by `Γ₁` permutes these cosets, so the sum is `Γ₁`-invariant. The operator is
attached to the double coset itself: any family naming each left coset of `D` exactly once gives
the same operator (`invariantsHecke_apply_eq_sum_of_leftCosets`).

Extending linearly over the double cosets gives a map from the Hecke coset module, and this map
turns the convolution product of Hecke coset modules into composition of operators, at mixed
levels:

`[f * g] = [f] ∘ [g]` for `f ∈ HeckeCosetModule Δ Γ₁ Γ₂ R` and `g ∈ HeckeCosetModule Δ Γ₂ Γ₃ R`.

The structure constants of the product are Shimura's multiplicities, which count the pairs of
left-coset representatives whose product lands in a given left coset; this is why the left-coset
decomposition `Γ₁ g Γ₂ = ⊔ᵢ σᵢ g Γ₂` underlying `HeckeCosetModule.mul` is the natural one for a
left action on invariants. In particular the invariants `A^Γ` form a module over the Hecke ring
`𝕋 Δ Γ R`.

This is the abstract form of the classical Hecke operators: for `ρ` the right-regular
representation on functions on a group, `[D]` is the operator `φ ↦ ∑ᵢ φ(· bᵢ)` on functions that
are right invariant under the level subgroup.

## Main definitions

* `Representation.invariantsHecke`: the Hecke operator `A^{Γ₂} →ₗ[R] A^{Γ₁}` of a double coset.
* `Representation.invariantsHeckeLinearMap`: its `R`-linear extension to the Hecke coset module
  `HeckeCosetModule Δ Γ₁ Γ₂ R`.
* `Representation.invariantsHeckeRingHom`: the diagonal case as a ring homomorphism
  `𝕋 Δ Γ R →+* Module.End R A^Γ`, and the resulting `Module (𝕋 Δ Γ R) A^Γ` instance
  `Representation.instModuleHeckeRingInvariants`.

## Main results

* `Representation.invariantsHecke_apply_eq_sum_of_leftCosets`: the operator is the sum over any
  family of representatives of the left cosets in the double coset.
* `Representation.IntertwiningMap.map_invariantsHecke`: the operators commute with intertwining
  maps of coefficients.
* `Representation.invariantsHecke_one`: the identity double coset acts as the identity.
* `Representation.invariantsHeckeLinearMap_mul`: the composition law
  `[f * g] = [f] ∘ [g]` at mixed levels.
* `HeckeCoset.exists_mk_eq_out_mul_rep`, `HeckeCoset.mk_eq_of_mk_eq_out_mul_rep`: the left
  cosets `σₖ g Γ₂` of the chosen decompositions partition `Δ` along its double cosets.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1 and §3.4, (3.4.1).
* The design, with Hecke operators defined on the invariants of an abstract representation and
  shown independent of all choices, follows the abstract Hecke operators of the Imperial College
  London FLT project, <https://github.com/ImperialCollegeLondon/FLT>.
-/

public section

open DoubleCoset
open scoped Pointwise HeckeCosetModule

namespace HeckeCoset

variable {G : Type*} [Group G] {Δ : Submonoid G} {Γ Γ₁ Γ₂ : Subgroup G}

/-- The left coset `σₖ g Γ₂` of the decomposition `D = ⊔ₖ σₖ g Γ₂` of `D = Γ₁ g Γ₂` lies in `D`. -/
theorem out_mul_rep_mem_toSet (D : HeckeCoset Δ Γ₁ Γ₂) (k : DecompQuotient Γ₁ Γ₂ (D.rep : G)) :
    (k.out : G) * D.rep ∈ D.toSet := by
  rw [toSet_eq_doubleCoset_rep]
  exact mem_doubleCoset.mpr ⟨k.out, k.out.property, 1, one_mem _, (mul_one _).symm⟩

/-- Every element of a double coset `D` lies in one of the left cosets `σₖ g Γ₂` of the chosen
decomposition `D = ⊔ₖ σₖ g Γ₂`. -/
theorem exists_mk_eq_out_mul_rep (D : HeckeCoset Δ Γ₁ Γ₂) {x : G} (hx : x ∈ D.toSet) :
    ∃ k : DecompQuotient Γ₁ Γ₂ (D.rep : G), (x : G ⧸ Γ₂) = ((k.out : G) * D.rep : G) := by
  rw [toSet_eq_doubleCoset_rep, doubleCoset_eq_iUnion_leftCosets, Set.mem_iUnion] at hx
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, (QuotientGroup.eq.mpr ((mem_leftCoset_iff _).mp hk)).symm⟩

/-- An element of `Δ` lying in a left coset `σₖ g Γ₂` of the decomposition of `D` lies in `D`. -/
theorem mk_eq_of_mk_eq_out_mul_rep {D : HeckeCoset Δ Γ₁ Γ₂} {x : Δ}
    (k : DecompQuotient Γ₁ Γ₂ (D.rep : G))
    (h : ((x : G) : G ⧸ Γ₂) = ((k.out : G) * D.rep : G)) : mk Γ₁ Γ₂ x = D := by
  rw [← mem_toSet_iff, toSet_eq_doubleCoset_rep]
  exact mem_doubleCoset.mpr ⟨k.out, k.out.property, ((k.out : G) * D.rep)⁻¹ * x,
    QuotientGroup.eq.mp h.symm, (mul_inv_cancel_left _ _).symm⟩

/-- Any family of left-coset representatives of a double coset matches the chosen one: if the
left cosets `bᵢ Γ₂` are pairwise distinct and cover `D`, then `i ↦ k` with `bᵢ Γ₂ = σₖ g Γ₂` is a
bijection onto the index of the chosen decomposition `D = ⊔ₖ σₖ g Γ₂`. -/
private theorem exists_bijective_mk_eq_out_mul_rep (D : HeckeCoset Δ Γ₁ Γ₂) {ι : Type*} (b : ι → G)
    (hcover : D.toSet = ⋃ i, b i • (Γ₂ : Set G))
    (hinj : Function.Injective fun i ↦ b i • (Γ₂ : Set G)) :
    ∃ φ : ι → DecompQuotient Γ₁ Γ₂ (D.rep : G), Function.Bijective φ ∧
      ∀ i, (b i : G ⧸ Γ₂) = ((φ i).out * D.rep : G) := by
  -- Mathlib's lemma is stated for a submonoid, so `Γ₂` is passed through `toSubmonoid`.
  have hmem (i : ι) : b i ∈ D.toSet :=
    hcover ▸ Set.mem_iUnion_of_mem i (mem_own_leftCoset Γ₂.toSubmonoid (b i))
  choose φ hφ using fun i ↦ D.exists_mk_eq_out_mul_rep (hmem i)
  refine ⟨φ, ⟨fun i j hij ↦ hinj ?_, fun k ↦ ?_⟩, hφ⟩
  · have hij' : (b i : G ⧸ Γ₂) = b j := by rw [hφ i, hφ j, hij]
    exact (leftCoset_eq_iff Γ₂).mpr (QuotientGroup.eq.mp hij')
  · have hk := D.out_mul_rep_mem_toSet k
    rw [hcover, Set.mem_iUnion] at hk
    obtain ⟨i, hi⟩ := hk
    exact ⟨i, mk_out_mul_injective Γ₁ Γ₂ (D.rep : G)
      ((hφ i).symm.trans (QuotientGroup.eq.mpr ((mem_leftCoset_iff _).mp hi)))⟩

/-- The identity double coset `Γ 1 Γ = Γ` is a single left coset, so its decomposition is
finite. -/
instance finite_decompQuotient_one :
    Finite (DecompQuotient Γ Γ ((1 : HeckeCoset Δ Γ Γ).rep : G)) :=
  have := subsingleton_decompQuotient_of_mem (rep_one_mem (Δ := Δ) (H := Γ))
  Finite.of_subsingleton

open Classical in
/-- The left cosets `σₖ g Γ₂` of the decompositions of the double cosets partition `Δ`: summing
the indicator of `x Γ₂ = σₖ g Γ₂` over all double cosets `D ∋ x` in a finite set and all `k`
counts exactly one term. -/
private lemma sum_sum_ite_mk_eq_out_mul_rep
    [∀ D : HeckeCoset Δ Γ₁ Γ₂, Fintype (DecompQuotient Γ₁ Γ₂ (D.rep : G))] {M : Type*}
    [AddCommMonoid M] (x : Δ) {S : Finset (HeckeCoset Δ Γ₁ Γ₂)} (hS : mk Γ₁ Γ₂ x ∈ S) (v : M) :
    ∑ D ∈ S, ∑ k : DecompQuotient Γ₁ Γ₂ (D.rep : G),
      (if ((x : G) : G ⧸ Γ₂) = ((k.out : G) * D.rep : G) then v else 0) = v := by
  obtain ⟨k₀, hk₀⟩ := (mk Γ₁ Γ₂ x).exists_mk_eq_out_mul_rep (mem_toSet_iff.mpr rfl)
  rw [Finset.sum_eq_single_of_mem _ hS fun D _ hD ↦ Finset.sum_eq_zero fun k _ ↦
      ite_eq_right fun h ↦ hD (mk_eq_of_mk_eq_out_mul_rep k h).symm,
    Fintype.sum_eq_single k₀ fun k hk ↦
      ite_eq_right fun h ↦ hk (mk_out_mul_injective _ _ _ (h.symm.trans hk₀)), ite_eq_left hk₀]

end HeckeCoset

namespace Representation

open HeckeCoset

variable {G : Type*} [Group G] {Δ : Submonoid G} {Γ Γ₁ Γ₂ Γ₃ : Subgroup G}
  {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] (ρ : Representation R G A)

/-- The image of a `Γ`-invariant vector under `ρ x` depends only on the left coset `x Γ`. -/
private lemma apply_eq_apply_of_mem_invariants (a : invariants (ρ.comp Γ.subtype)) {x y : G}
    (h : (x : G ⧸ Γ) = y) : ρ x a = ρ y a :=
  ρ.apply_eq_apply_of_quotientGroup_mk_eq (fun γ ↦ by simpa using a.property γ) h

/-- The Hecke sum of a `Γ₂`-invariant vector is `Γ₁`-invariant: left multiplication by `Γ₁`
permutes the left cosets `σᵢ g Γ₂` of the decomposition. -/
private lemma finsum_mem_invariants (D : HeckeCoset Δ Γ₁ Γ₂)
    [Finite (DecompQuotient Γ₁ Γ₂ (D.rep : G))] (a : invariants (ρ.comp Γ₂.subtype)) :
    ∑ᶠ i : DecompQuotient Γ₁ Γ₂ (D.rep : G), ρ ((i.out : G) * D.rep) a ∈
      invariants (ρ.comp Γ₁.subtype) := by
  have := Fintype.ofFinite (DecompQuotient Γ₁ Γ₂ (D.rep : G))
  rw [finsum_eq_sum_of_fintype, mem_invariants]
  intro γ
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, map_sum,
    ← mul_apply_eq_comp, ← map_mul]
  -- `γ σᵢ g Γ₂ = σ_{γ • i} g Γ₂`, so translating by `γ` reindexes the sum along `γ • ·`.
  refine Fintype.sum_equiv (MulAction.toPerm γ) _ _ fun i ↦
    ρ.apply_eq_apply_of_mem_invariants a (QuotientGroup.eq.mpr ?_)
  have h := conj_mem_of_mk_eq (D.rep : G) (QuotientGroup.mk_out_smul γ i).symm
  simpa [mul_assoc] using h

/-- **The Hecke operator of a double coset on invariants.** For `D = Γ₁ g Γ₂ = ⊔ᵢ σᵢ g Γ₂`, the
map `A^{Γ₂} → A^{Γ₁}`, `a ↦ ∑ᵢ ρ(σᵢ g) a`.

It is a sum over the chosen representatives `D.rep` and `i.out`, but it depends only on `D`: any
family naming each left coset of `D` exactly once gives the same operator
(`invariantsHecke_apply_eq_sum_of_leftCosets`). Only finiteness of the decomposition is assumed;
a Hecke triple supplies it. -/
noncomputable def invariantsHecke (D : HeckeCoset Δ Γ₁ Γ₂)
    [Finite (DecompQuotient Γ₁ Γ₂ (D.rep : G))] :
    invariants (ρ.comp Γ₂.subtype) →ₗ[R] invariants (ρ.comp Γ₁.subtype) where
  toFun a := ⟨∑ᶠ i : DecompQuotient Γ₁ Γ₂ (D.rep : G), ρ ((i.out : G) * D.rep) a,
    ρ.finsum_mem_invariants D a⟩
  map_add' a b := by
    have := Fintype.ofFinite (DecompQuotient Γ₁ Γ₂ (D.rep : G))
    ext
    simp [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' c a := by
    have := Fintype.ofFinite (DecompQuotient Γ₁ Γ₂ (D.rep : G))
    ext
    simp [finsum_eq_sum_of_fintype, Finset.smul_sum]

section invariantsHecke

variable (D : HeckeCoset Δ Γ₁ Γ₂) [Finite (DecompQuotient Γ₁ Γ₂ (D.rep : G))]

/-- The defining formula of `invariantsHecke`, as a finite sum over the decomposition index. -/
theorem invariantsHecke_apply (a : invariants (ρ.comp Γ₂.subtype)) :
    (ρ.invariantsHecke D a : A) =
      ∑ᶠ i : DecompQuotient Γ₁ Γ₂ (D.rep : G), ρ ((i.out : G) * D.rep) a :=
  (rfl)

/-- `invariantsHecke` as a `Finset` sum, for any enumeration of the decomposition index. -/
theorem invariantsHecke_apply_eq_sum [Fintype (DecompQuotient Γ₁ Γ₂ (D.rep : G))]
    (a : invariants (ρ.comp Γ₂.subtype)) :
    (ρ.invariantsHecke D a : A) =
      ∑ i : DecompQuotient Γ₁ Γ₂ (D.rep : G), ρ ((i.out : G) * D.rep) a :=
  finsum_eq_sum_of_fintype _

/-- **The Hecke operator does not depend on the representatives.** If the left cosets `bᵢ Γ₂` are
pairwise distinct and cover the double coset `D`, then `[D] a = ∑ᵢ ρ(bᵢ) a`. -/
theorem invariantsHecke_apply_eq_sum_of_leftCosets {ι : Type*} [Fintype ι] (b : ι → G)
    (hcover : D.toSet = ⋃ i, b i • (Γ₂ : Set G))
    (hinj : Function.Injective fun i ↦ b i • (Γ₂ : Set G))
    (a : invariants (ρ.comp Γ₂.subtype)) :
    (ρ.invariantsHecke D a : A) = ∑ i, ρ (b i) a := by
  obtain ⟨φ, hφ, hb⟩ := D.exists_bijective_mk_eq_out_mul_rep b hcover hinj
  have := Fintype.ofFinite (DecompQuotient Γ₁ Γ₂ (D.rep : G))
  rw [invariantsHecke_apply_eq_sum]
  exact (Fintype.sum_bijective φ hφ _ _ fun i ↦
    ρ.apply_eq_apply_of_mem_invariants a (hb i)).symm

variable {ρ} in
/-- **The Hecke operators commute with coefficient maps.** An intertwining map `f : A → B` sends
`[D] a` to `[D] (f a)`. -/
theorem IntertwiningMap.map_invariantsHecke {B : Type*} [AddCommGroup B] [Module R B]
    {σ : Representation R G B} (f : IntertwiningMap ρ σ)
    (a : invariants (ρ.comp Γ₂.subtype)) (b : invariants (σ.comp Γ₂.subtype))
    (hb : (b : B) = f a) :
    f (ρ.invariantsHecke D a) = σ.invariantsHecke D b := by
  have := Fintype.ofFinite (DecompQuotient Γ₁ Γ₂ (D.rep : G))
  simp [invariantsHecke_apply_eq_sum, hb, f.isIntertwining]

end invariantsHecke

/-- **The identity double coset acts as the identity.** -/
@[simp]
theorem invariantsHecke_one :
    ρ.invariantsHecke (1 : HeckeCoset Δ Γ Γ) = LinearMap.id := by
  ext a
  rw [invariantsHecke_apply_eq_sum_of_leftCosets ρ _ (fun _ : Unit ↦ 1)
    (by simp [toSet_one, Set.iUnion_const]) fun _ _ _ ↦ rfl]
  simp

/-- **The Hecke operators of a Hecke coset module.** The `R`-linear extension of
`invariantsHecke` over the basis of double cosets: `∑_D c_D [D] ↦ ∑_D c_D • invariantsHecke D`. -/
noncomputable def invariantsHeckeLinearMap
    [∀ D : HeckeCoset Δ Γ₁ Γ₂, Finite (DecompQuotient Γ₁ Γ₂ (D.rep : G))] :
    HeckeCosetModule Δ Γ₁ Γ₂ R →ₗ[R]
      (invariants (ρ.comp Γ₂.subtype) →ₗ[R] invariants (ρ.comp Γ₁.subtype)) :=
  Finsupp.linearCombination R fun D ↦ ρ.invariantsHecke D

section invariantsHeckeLinearMap

variable [∀ D : HeckeCoset Δ Γ₁ Γ₂, Finite (DecompQuotient Γ₁ Γ₂ (D.rep : G))]

/-- The value on a basis element is the scaled operator of that double coset. -/
@[simp]
theorem invariantsHeckeLinearMap_single (D : HeckeCoset Δ Γ₁ Γ₂) (c : R) :
    ρ.invariantsHeckeLinearMap (HeckeCosetModule.single R D c) = c • ρ.invariantsHecke D :=
  -- `Finsupp.linearCombination_single` does not apply: `HeckeCosetModule.single` is a separate
  -- definition, so the wrapper `HeckeCosetModule.sum_single_index` is used instead.
  (Finsupp.linearCombination_apply (R := R) (v := fun D ↦ ρ.invariantsHecke D) _).trans
    (HeckeCosetModule.sum_single_index R (zero_smul _ _))

/-- The operator of an element of the Hecke coset module, evaluated: the sum over its support of
the coefficients times the operators of the double cosets. -/
theorem invariantsHeckeLinearMap_apply_apply (f : HeckeCosetModule Δ Γ₁ Γ₂ R)
    (a : invariants (ρ.comp Γ₂.subtype)) :
    (ρ.invariantsHeckeLinearMap f a : A) = ∑ D ∈ f.support, f D • (ρ.invariantsHecke D a : A) := by
  -- `Finsupp.linearCombination_apply` is stated on `Finsupp`; the term-mode application crosses
  -- the `HeckeCosetModule` wrapper, which `rw` cannot see through.
  have h : ρ.invariantsHeckeLinearMap f = ∑ D ∈ f.support, f D • ρ.invariantsHecke D :=
    Finsupp.linearCombination_apply R f
  simp [h]

end invariantsHeckeLinearMap

/-- The unit of the Hecke ring acts as the identity. -/
@[simp]
theorem invariantsHeckeLinearMap_one
    [∀ D : HeckeCoset Δ Γ Γ, Finite (DecompQuotient Γ Γ (D.rep : G))] :
    ρ.invariantsHeckeLinearMap (1 : 𝕋 Δ Γ R) = LinearMap.id := by
  rw [HeckeCosetModule.one_def, invariantsHeckeLinearMap_single, one_smul, invariantsHecke_one]

open Classical in
/-- Shimura's multiplicity `m(g₁, g₂; d)` times `ρ(d) a` is the sum of `ρ(σᵢ g₁ τⱼ g₂) a` over the
pairs of representatives with `σᵢ g₁ τⱼ g₂ Γ₃ = d Γ₃`. -/
private lemma natCast_multiplicity_smul_eq_sum (g₁ g₂ d : G)
    [Fintype (DecompQuotient Γ₁ Γ₂ g₁)] [Fintype (DecompQuotient Γ₂ Γ₃ g₂)]
    (a : invariants (ρ.comp Γ₃.subtype)) :
    (multiplicity Γ₁ Γ₂ Γ₃ g₁ g₂ d : R) • ρ d a =
      ∑ p : DecompQuotient Γ₁ Γ₂ g₁ × DecompQuotient Γ₂ Γ₃ g₂,
        if (((p.1.out : G) * g₁ * ((p.2.out : G) * g₂) : G) : G ⧸ Γ₃) = d
        then ρ ((p.1.out : G) * g₁ * ((p.2.out : G) * g₂)) a else 0 := by
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun p hp ↦
      ρ.apply_eq_apply_of_mem_invariants a (Finset.mem_filter.mp hp).2,
    Finset.sum_const, multiplicity_def, Nat.card_eq_card_toFinset, Set.toFinset_ofPred,
    Nat.cast_smul_eq_nsmul]

/-- The composition law on basis elements: `[D₁] ∘ [D₂]` is the operator of the structure
constants of `D₁ * D₂`. -/
private lemma invariantsHecke_comp_invariantsHecke [IsHeckeTriple Δ Γ₁ Γ₂]
    [IsHeckeTriple Δ Γ₂ Γ₃] [IsHeckeTriple Δ Γ₁ Γ₃]
    (D₁ : HeckeCoset Δ Γ₁ Γ₂) (D₂ : HeckeCoset Δ Γ₂ Γ₃) :
    ρ.invariantsHecke D₁ ∘ₗ ρ.invariantsHecke D₂ =
      ρ.invariantsHeckeLinearMap
        (HeckeCosetModule.structureConstants R Γ₁ Γ₂ Γ₃ D₁.rep D₂.rep) := by
  classical
  ext a
  -- The left side is the sum of `ρ(σᵢ g₁ τⱼ g₂) a` over all pairs `(i, j)`.
  rw [LinearMap.comp_apply, invariantsHecke_apply_eq_sum, invariantsHecke_apply_eq_sum]
  simp only [map_sum, ← mul_apply_eq_comp, ← map_mul]
  rw [← Fintype.sum_prod_type', invariantsHeckeLinearMap_apply_apply,
    Finset.sum_subset (HeckeCosetModule.support_structureConstants_subset R D₁.rep D₂.rep)
      fun D _ hD ↦ by rw [HeckeCosetModule.notMem_support_iff.mp hD, zero_smul]]
  -- On the right, `m(D) • ρ(σₖ d) a` is the sum over the pairs landing in the coset `σₖ d Γ₃`.
  simp only [HeckeCosetModule.structureConstants_apply, invariantsHecke_apply_eq_sum,
    Finset.smul_sum]
  have key (D : HeckeCoset Δ Γ₁ Γ₃) (k : DecompQuotient Γ₁ Γ₃ (D.rep : G)) :
      (multiplicity Γ₁ Γ₂ Γ₃ (D₁.rep : G) (D₂.rep : G) (D.rep : G) : R) •
          ρ ((k.out : G) * D.rep) a =
        ∑ p : DecompQuotient Γ₁ Γ₂ (D₁.rep : G) × DecompQuotient Γ₂ Γ₃ (D₂.rep : G),
          if (((p.1.out : G) * D₁.rep * ((p.2.out : G) * D₂.rep) : G) : G ⧸ Γ₃) =
              ((k.out : G) * D.rep : G)
          then ρ ((p.1.out : G) * D₁.rep * ((p.2.out : G) * D₂.rep)) a else 0 := by
    have hk : (k.out : G) * D.rep ∈ doubleCoset (D.rep : G) Γ₁ Γ₃ :=
      mem_doubleCoset.mpr ⟨k.out, k.out.property, 1, one_mem _, (mul_one _).symm⟩
    rw [← multiplicity_doubleCoset_congr (Γ₂ := Γ₂) (D₁.rep : G) (D₂.rep : G) hk,
      ρ.natCast_multiplicity_smul_eq_sum]
  rw [Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun k _ ↦ key D k,
    Finset.sum_congr rfl fun D _ ↦ Finset.sum_comm]
  -- Each pair lands in exactly one coset `σₖ d Γ₃`, of the double coset `mulMap` names.
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ ↦ ?_)).symm
  have hx : (p.1.out : G) * D₁.rep * ((p.2.out : G) * D₂.rep) ∈ Δ :=
    Δ.mul_mem (Δ.mul_mem (IsHeckeTriple.mem_of_mem_left Γ₂ p.1.out.property) D₁.rep.property)
      (Δ.mul_mem (IsHeckeTriple.mem_of_mem_right Γ₁ p.2.out.property) D₂.rep.property)
  have hS : mk Γ₁ Γ₃ ⟨_, hx⟩ ∈ Finset.univ.image (mulMap Γ₁ Γ₂ Γ₃ D₁.rep D₂.rep) := by
    rw [← mulMap_eq_mk]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  exact sum_sum_ite_mk_eq_out_mul_rep ⟨_, hx⟩ hS _

/-- **The Hecke operators turn convolution into composition**, at mixed levels: for
`f ∈ HeckeCosetModule Δ Γ₁ Γ₂ R` and `g ∈ HeckeCosetModule Δ Γ₂ Γ₃ R`, the operator of the
convolution product `f * g` is `[f] ∘ [g] : A^{Γ₃} → A^{Γ₁}` (Shimura, §3.4). -/
theorem invariantsHeckeLinearMap_mul [IsHeckeTriple Δ Γ₁ Γ₂] [IsHeckeTriple Δ Γ₂ Γ₃]
    [IsHeckeTriple Δ Γ₁ Γ₃] (f : HeckeCosetModule Δ Γ₁ Γ₂ R) (g : HeckeCosetModule Δ Γ₂ Γ₃ R) :
    ρ.invariantsHeckeLinearMap (HeckeCosetModule.mul R f g) =
      ρ.invariantsHeckeLinearMap f ∘ₗ ρ.invariantsHeckeLinearMap g := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp [HeckeCosetModule.zero_mul]
  | hadd f₁ f₂ h₁ h₂ => rw [HeckeCosetModule.add_mul, map_add, map_add, h₁, h₂, LinearMap.add_comp]
  | hsingle D₁ b₁ =>
    induction g using HeckeCosetModule.induction_linear with
    | h0 => simp [HeckeCosetModule.mul_zero]
    | hadd g₁ g₂ h₁ h₂ =>
      rw [HeckeCosetModule.mul_add, map_add, map_add, h₁, h₂, LinearMap.comp_add]
    | hsingle D₂ b₂ =>
      rw [HeckeCosetModule.mul_single_single, map_smul, map_smul,
        ← invariantsHecke_comp_invariantsHecke, invariantsHeckeLinearMap_single,
        invariantsHeckeLinearMap_single, LinearMap.smul_comp, LinearMap.comp_smul]

/-- **The Hecke ring acts on invariants.** The diagonal case of `invariantsHeckeLinearMap`, as a
ring homomorphism `𝕋 Δ Γ R →+* Module.End R A^Γ`. -/
noncomputable def invariantsHeckeRingHom [IsHeckeTriple Δ Γ Γ] :
    𝕋 Δ Γ R →+* Module.End R (invariants (ρ.comp Γ.subtype)) where
  toFun := ρ.invariantsHeckeLinearMap
  map_one' := ρ.invariantsHeckeLinearMap_one
  map_mul' f g := ρ.invariantsHeckeLinearMap_mul f g
  map_zero' := map_zero _
  map_add' := map_add _

/-- The ring homomorphism `invariantsHeckeRingHom` is `invariantsHeckeLinearMap`. -/
@[simp]
theorem invariantsHeckeRingHom_apply [IsHeckeTriple Δ Γ Γ] (t : 𝕋 Δ Γ R) :
    ρ.invariantsHeckeRingHom t = ρ.invariantsHeckeLinearMap t :=
  (rfl)

/-- The invariants `A^Γ` are a module over the Hecke ring `𝕋 Δ Γ R`, through
`invariantsHeckeRingHom`. -/
noncomputable instance instModuleHeckeRingInvariants [IsHeckeTriple Δ Γ Γ] :
    Module (𝕋 Δ Γ R) (invariants (ρ.comp Γ.subtype)) :=
  Module.compHom _ ρ.invariantsHeckeRingHom

/-- An element of the Hecke ring acts on `A^Γ` by its Hecke operator. -/
theorem heckeRing_smul_def [IsHeckeTriple Δ Γ Γ] (t : 𝕋 Δ Γ R)
    (a : invariants (ρ.comp Γ.subtype)) :
    t • a = ρ.invariantsHeckeLinearMap t a :=
  (rfl)

end Representation

end
