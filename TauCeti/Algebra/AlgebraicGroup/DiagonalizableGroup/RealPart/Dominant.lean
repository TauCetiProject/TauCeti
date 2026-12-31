/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Conjugacy
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeightCocharacter.RealPart
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.FixedWeylGroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Inversions.Functional
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.FixedWeylGroup

/-!
# The dominant real part of a Satake class

Let `J` be an affine group over an algebraically closed field `k` with an embedding `ι : k → ℂ`, and
let `N` be a connected closed subgroup of `J` of finite type, with coordinate map `f`. Let
`T = D(M)` be a maximal torus of `N`, and let `P` be a root datum with a base `b`, whose roots are
the nontrivial adjoint weights of `T` and whose reflections are induced by points of `N` normalizing
`T`. The case to keep in mind is that of the dual group `N` in an L-group `J`. Let `γ` be a point of
`J`, such as a representative of the Satake parameter of an unramified representation.

If the conjugacy class of `γ` has a real part along `T`
(`TauCeti.DiagonalizableGroup.HasConjRealPart`), then its real parts form one orbit of the Weyl
group. This file defines the *dominant real part* of `γ`, the element of this orbit that is
nonnegative on the simple roots (`TauCeti.DiagonalizableGroup.dominantRealPart`). If there is no
real part, then it is `0` by convention, and this value says nothing about `γ`. The dominant real
part depends only on the conjugacy class of `γ` under `N`, and it does not change when `(q, γ)` is
replaced by `(q ^ d, γ ^ d)` or when `γ` is multiplied by a central point of finite order.

Let `γ` lie in the coset `N F` of a point `F` normalizing `N` and `T`, such as Frobenius, and let
`F` act on the characters through an automorphism `g` of `P` preserving the base. Then the dominant
real part is fixed by `g`. Every real part fixed by `g` is conjugate to it under the relative Weyl
group `W^g = RootPairing.fixedWeylGroup P g`. So a class with a real part has a well-defined real
part in the quotient by `W^g` of the space of real cocharacters fixed by `g`.

If the conjugacy class of `γ` has a real part, then the dominant real part vanishes exactly when `γ`
is tempered: all its eigenvalues on a faithful representation of `J` are `ι`-pure of weight `0`.

## Main definitions

* `TauCeti.DiagonalizableGroup.dominantRealPart ι q f π b γ`: the dominant real part of the class of
  `γ`, with the value `0` if this class has no real part.

## Main results

* `TauCeti.DiagonalizableGroup.HasConjRealPart.exists_forall_commute_and_comp_root_nonneg`: every
  real part is made dominant by an element of the Weyl group commuting with the based automorphisms
  that preserve it.
* `TauCeti.DiagonalizableGroup.hasConjRealPart_dominantRealPart` and
  `TauCeti.DiagonalizableGroup.HasConjRealPart.eq_dominantRealPart`: if there is a real part, then
  the dominant real part is the unique one that is nonnegative on the simple roots.
* `TauCeti.DiagonalizableGroup.dominantRealPart_smul`: it is fixed by the action of Frobenius.
* `TauCeti.DiagonalizableGroup.HasConjRealPart.exists_mem_fixedWeylGroup_dominantRealPart_smul`: it
  is conjugate under the relative Weyl group to every real part fixed by Frobenius.
* `TauCeti.DiagonalizableGroup.dominantRealPart_eq_zero_iff`: for a class with a real part, it
  vanishes exactly if the class is tempered.
* `TauCeti.DiagonalizableGroup.dominantRealPart_eq_of_isGradedPure`: it agrees for points at two
  places whose classes have real parts and that are pure of the same weight on the graded pieces of
  one filtration.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, (5.1), and §6.
-/

public section

open WithConv BialgHom RootPairing

namespace TauCeti.DiagonalizableGroup

open TauCeti.HopfAlgebra

universe u v w

section Definition

variable {k H : Type u} {K M I N : Type*} [Field k] [PerfectField k] [CommRing H]
  [_root_.HopfAlgebra k H] [CommRing K] [_root_.HopfAlgebra k K] [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum I M N} (ι : k →+* ℂ) (q : ℝ) (f : H →ₐc[k] K)
  (π : K →ₐc[k] MonoidAlgebra k (Multiplicative M)) (b : P.Base)

open Classical in
/-- The **dominant real part** of the conjugacy class of the point `γ` under `N`: a chosen real part
of this class that is nonnegative on the simple roots of the base `b`, and `0` if there is none. It
is the only one under the hypotheses of
`TauCeti.DiagonalizableGroup.HasConjRealPart.eq_dominantRealPart`. -/
noncomputable def dominantRealPart (γ : WithConv (H →ₐ[k] k)) :
    Additive (Multiplicative M) →+ ℝ :=
  if h : ∃ ν, HasConjRealPart ι q f π γ ν ∧
    ∀ i ∈ b.support, 0 ≤ ν (.ofMul (.ofAdd (P.root i))) then h.choose else 0

/-- The dominant real part is nonnegative on the simple roots. -/
theorem dominantRealPart_root_nonneg (γ : WithConv (H →ₐ[k] k)) {i : I} (hi : i ∈ b.support) :
    0 ≤ dominantRealPart ι q f π b γ (.ofMul (.ofAdd (P.root i))) := by
  rw [dominantRealPart]
  split_ifs with h
  · exact h.choose_spec.2 i hi
  · rfl

variable {ι q f π}

/-- If the conjugacy class of `γ` has no real part, then its dominant real part is `0`. -/
theorem dominantRealPart_eq_zero_of_forall_not {γ : WithConv (H →ₐ[k] k)}
    (h : ∀ ν, ¬ HasConjRealPart ι q f π γ ν) : dominantRealPart ι q f π b γ = 0 := by
  simp [dominantRealPart, h]

/-- The dominant real part depends only on the set of real parts of the conjugacy class. -/
theorem dominantRealPart_congr {ι' : k →+* ℂ} {q' : ℝ} {γ γ' : WithConv (H →ₐ[k] k)}
    (h : ∀ ν, HasConjRealPart ι q f π γ ν ↔ HasConjRealPart ι' q' f π γ' ν) :
    dominantRealPart ι q f π b γ = dominantRealPart ι' q' f π b γ' := by
  have h' : HasConjRealPart ι q f π γ = HasConjRealPart ι' q' f π γ' :=
    funext fun ν ↦ propext (h ν)
  rw [dominantRealPart, dominantRealPart, h']

variable (ι q f π)

/-- A point and its semisimple part have the same dominant real part. -/
@[simp]
theorem dominantRealPart_semisimplePart (γ : WithConv (H →ₐ[k] k)) :
    dominantRealPart ι q f π b (Point.semisimplePart k H k γ) = dominantRealPart ι q f π b γ :=
  dominantRealPart_congr b fun _ ↦ hasConjRealPart_semisimplePart_iff ι q f π

-- `simp↓`: apply before `BialgHom.mapDomain_apply` rewrites the conjugating point.
/-- Conjugating `γ` by a point of `N` does not change the dominant real part. -/
@[simp↓]
theorem dominantRealPart_conj (γ : WithConv (H →ₐ[k] k)) (y : WithConv (K →ₐ[k] k)) :
    dominantRealPart ι q f π b (mapDomain f y * γ * (mapDomain f y)⁻¹) =
      dominantRealPart ι q f π b γ :=
  dominantRealPart_congr b fun _ ↦ hasConjRealPart_conj_iff ι q f π y

/-- Replacing `q` and `γ` by their `d`-th powers does not change the dominant real part. This is the
effect of passing to a place of residue degree `d`. -/
theorem dominantRealPart_pow_pow (γ : WithConv (H →ₐ[k] k)) {d : ℕ} (hd : d ≠ 0) :
    dominantRealPart ι (q ^ d) f π b (γ ^ d) = dominantRealPart ι q f π b γ :=
  dominantRealPart_congr b fun _ ↦ hasConjRealPart_pow_pow_iff ι q f π hd

/-- Let `z` be a point of `J` of finite order commuting with `γ` and with the points of `N`, such as
a central point of finite order. Then `γ * z` and `γ` have the same dominant real part. -/
theorem dominantRealPart_mul_of_pow_eq_one {γ z : WithConv (H →ₐ[k] k)}
    (hz : ∀ x : WithConv (K →ₐ[k] k), Commute (mapDomain f x) z) (hγz : Commute γ z) {m : ℕ}
    (hm : m ≠ 0) (hzm : z ^ m = 1) :
    dominantRealPart ι q f π b (γ * z) = dominantRealPart ι q f π b γ :=
  dominantRealPart_congr b fun _ ↦ hasConjRealPart_mul_iff_of_pow_eq_one hz hγz hm hzm

variable {ι q f π} {hπ : Function.Surjective π} {γ : WithConv (H →ₐ[k] k)}
  {ν : Additive (Multiplicative M) →+ ℝ}

/-- **Every real part is made dominant by the Weyl group.** Let the reflections of the root datum be
induced by points of `N` normalizing the torus. Then for every real part `ν` of the class of `γ`
there is an element `w` of the Weyl group of the root datum, commuting with all based automorphisms
that preserve `ν`, such that `ν ∘ w` is a real part of the class and is nonnegative on the simple
roots. -/
theorem HasConjRealPart.exists_forall_commute_and_comp_root_nonneg [Finite I]
    (h : HasConjRealPart ι q f π γ ν)
    (hrefl : ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative M)
      (RootPairing.Equiv.reflection P i) ∈ weylGroup π hπ) :
    ∃ w : P.weylGroup, ∃ ν' : Additive (Multiplicative M) →+ ℝ,
      (∀ g ∈ b.basedAut, (∀ m, ν (.ofMul (.ofAdd (g • m))) = ν (.ofMul (.ofAdd m))) →
        Commute (w : P.Aut) g) ∧
      (∀ m, ν' (.ofMul (.ofAdd m)) = ν (.ofMul (.ofAdd (w • m)))) ∧
      HasConjRealPart ι q f π γ ν' ∧ ∀ i ∈ b.support, 0 ≤ ν' (.ofMul (.ofAdd (P.root i))) := by
  obtain ⟨w, hw, hν⟩ := exists_forall_commute_and_map_smul_root_nonneg b
    (ν.comp (AddEquiv.additiveMultiplicative M).symm.toAddMonoidHom)
  have hcomp (m : M) : ν.comp (MulDistribMulAction.toMulAut P.Aut (Multiplicative M)
      w).toMonoidHom.toAdditive (.ofMul (.ofAdd m)) = ν (.ofMul (.ofAdd (w • m))) := by
    simp [Subgroup.smul_def]
  refine ⟨w, _, by simpa using hw, hcomp, h.comp_of_mem_weylGroup
    (map_weylGroup_le_weylGroup hrefl (Subgroup.mem_map_of_mem _ w.property)), fun i hi ↦ ?_⟩
  rw [hcomp]
  simpa using hν i hi

/-- Let the reflections of the root datum be induced by points of `N` normalizing the torus. If the
conjugacy class of `γ` has a real part, then its dominant real part is one of its real parts. -/
theorem hasConjRealPart_dominantRealPart [Finite I] (h : HasConjRealPart ι q f π γ ν)
    (hrefl : ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative M)
      (RootPairing.Equiv.reflection P i) ∈ weylGroup π hπ) :
    HasConjRealPart ι q f π γ (dominantRealPart ι q f π b γ) := by
  obtain ⟨-, ν', -, -, hν'⟩ := h.exists_forall_commute_and_comp_root_nonneg b hrefl
  have hex : ∃ ν, HasConjRealPart ι q f π γ ν ∧
      ∀ i ∈ b.support, 0 ≤ ν (.ofMul (.ofAdd (P.root i))) := ⟨ν', hν'⟩
  rw [dominantRealPart, dite_eq_left hex]
  exact hex.choose_spec.1

/-- **Temperedness.** Let the torus be a closed subgroup of `J`, let the reflections of the root
datum be induced by points of `N` normalizing the torus, and suppose that the conjugacy class of `γ`
has a real part. On a faithful representation of `J`, all eigenvalues of `γ` are `ι`-pure of weight
`0` exactly when the dominant real part of `γ` is `0`. For a class without a real part, the default
value `0` carries no information about the eigenvalues. -/
theorem dominantRealPart_eq_zero_iff [IsAlgClosed k] [Finite I] {V : Type u} [AddCommGroup V]
    [Module k V] [Comodule k H V] (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hπf : Function.Surjective (π.comp f)) (h : HasConjRealPart ι q f π γ ν)
    (hrefl : ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative M)
      (RootPairing.Equiv.reflection P i) ∈ weylGroup π hπ) :
    dominantRealPart ι q f π b γ = 0 ↔
      ∀ μ, (Comodule.basePointsRepresentation (R := k) (H := H) V γ).HasEigenvalue μ →
        IsIotaPure ι q 0 μ := by
  have := hV.finite
  exact ((hasConjRealPart_dominantRealPart b h hrefl).forall_isIotaPure_zero_iff_eq_zero
    (hV.closure_setOf_weightSpace_ne_bot_eq_top hπf)).symm

end Definition

section MaximalTorus

variable {k M : Type u} {I : Type v} {N : Type w} [Field k] [IsAlgClosed k]
  {K : FiniteTypeCommHopfAlgCat.{u, u} k} [ConnectedSpace (PrimeSpectrum K)]
  {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum I M N} {ι : k →+* ℂ} {q : ℝ} {f : H →ₐc[k] K}
  {π : K →ₐc[k] MonoidAlgebra k (Multiplicative M)} {hπ : Function.Surjective π}
  {γ : WithConv (H →ₐ[k] k)} {ν : Additive (Multiplicative M) →+ ℝ}
  (hT : HopfIdeal.IsMaximalTorus k K.obj (HopfIdeal.kerOfSurjective π hπ))
  (hf : Function.Surjective f) (b : P.Base)
  (hroots : Derivation.nontrivialAdjointWeights π =
    Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
  (hrefl : ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative M)
    (RootPairing.Equiv.reflection P i) ∈ weylGroup π hπ)
include hT hf hroots hrefl

/-- **Every real part of a class is conjugate to its dominant real part** under the Weyl group of
the root datum. -/
theorem HasConjRealPart.exists_weylGroup_dominantRealPart_smul (h : HasConjRealPart ι q f π γ ν) :
    ∃ w : P.weylGroup, ∀ m,
      dominantRealPart ι q f π b γ (.ofMul (.ofAdd (w • m))) = ν (.ofMul (.ofAdd m)) := by
  -- In characteristic zero every affine group is smooth.
  have : CharZero k := ι.charZero
  have : Algebra.Smooth k K := smooth_of_charZero k K
  have : Finite I := finite_index_of_range_root_subset_nontrivialAdjointWeights hroots.ge
  have := b.isReduced
  exact (exists_mem_weylGroup_comp_eq_iff (weylGroup_eq_map_weylGroup hroots hrefl)).mp
    ((h.hasConjRealPart_iff_exists_mem_weylGroup hT hf).mp
      (hasConjRealPart_dominantRealPart b h hrefl))

/-- **Uniqueness of the dominant real part.** A real part of the class of `γ` that is nonnegative on
the simple roots is the dominant real part. -/
theorem HasConjRealPart.eq_dominantRealPart (h : HasConjRealPart ι q f π γ ν)
    (hν : ∀ i ∈ b.support, 0 ≤ ν (.ofMul (.ofAdd (P.root i)))) :
    ν = dominantRealPart ι q f π b γ := by
  have : Finite I := finite_index_of_range_root_subset_nontrivialAdjointWeights hroots.ge
  obtain ⟨w, hw⟩ := h.exists_weylGroup_dominantRealPart_smul hT hf b hroots hrefl
  exact eq_of_forall_nonneg_of_forall_map_ofMul_ofAdd_smul_eq hν
    (fun _ ↦ dominantRealPart_root_nonneg ι q f π b γ) hw

/-- **The dominant real part is fixed by Frobenius.** Let `γ` lie in the coset under `N` of a point
`F` of `J` normalizing `N` and `T`. If `F` acts on the characters of `T` through an automorphism `g`
of the root datum preserving the base, then `g` fixes the dominant real part of `γ`. -/
theorem dominantRealPart_smul {hπf : Function.Surjective (π.comp f)}
    (F : normalizerPoints (π.comp f) hπf)
    (hF : (F : WithConv (H →ₐ[k] k)) ∈ Subgroup.normalizer ((mapDomain (A := k) f).range : Set _))
    (hγ : γ * (F : WithConv (H →ₐ[k] k))⁻¹ ∈ (mapDomain (A := k) f).range) {g : P.Aut}
    (hg : g ∈ b.basedAut) (hgF : normalizerCharacterHom (π.comp f) hπf F =
      MulDistribMulAction.toMulAut P.Aut (Multiplicative M) g) (m : M) :
    dominantRealPart ι q f π b γ (.ofMul (.ofAdd (g • m))) =
      dominantRealPart ι q f π b γ (.ofMul (.ofAdd m)) := by
  have : Finite I := finite_index_of_range_root_subset_nontrivialAdjointWeights hroots.ge
  by_cases! h : ∃ ν, HasConjRealPart ι q f π γ ν
  swap
  · simp [dominantRealPart_eq_zero_of_forall_not b h]
  obtain ⟨ν, h⟩ := h
  have key := (hasConjRealPart_dominantRealPart b h hrefl).comp_normalizerCharacterHom F hF hγ
  rw [hgF] at key
  have hcomp (m : M) : (dominantRealPart ι q f π b γ).comp (MulDistribMulAction.toMulAut P.Aut
      (Multiplicative M) g).toMonoidHom.toAdditive (.ofMul (.ofAdd m)) =
        dominantRealPart ι q f π b γ (.ofMul (.ofAdd (g • m))) := by simp
  rw [← hcomp, key.eq_dominantRealPart hT hf b hroots hrefl fun i hi ↦ ?_]
  rw [hcomp, ← RootPairing.Equiv.root_indexEquiv_eq_smul]
  exact dominantRealPart_root_nonneg ι q f π b γ
    (Base.mem_basedAut_iff_forall_mem_support.mp hg i hi)

/-- **The real part is well defined up to the relative Weyl group.** Let the automorphism `g` of the
root datum preserve the base, as the action of Frobenius does. Then every real part of the class of
`γ` that is fixed by `g` is conjugate to the dominant one under the subgroup `W^g` of the Weyl group
commuting with `g`. -/
theorem HasConjRealPart.exists_mem_fixedWeylGroup_dominantRealPart_smul
    (h : HasConjRealPart ι q f π γ ν) {g : P.Aut} (hg : g ∈ b.basedAut)
    (hνg : ∀ m, ν (.ofMul (.ofAdd (g • m))) = ν (.ofMul (.ofAdd m))) :
    ∃ w ∈ P.fixedWeylGroup g, ∀ m,
      dominantRealPart ι q f π b γ (.ofMul (.ofAdd (w • m))) = ν (.ofMul (.ofAdd m)) := by
  have : Finite I := finite_index_of_range_root_subset_nontrivialAdjointWeights hroots.ge
  -- An element `u` of `W^g` makes `ν` dominant.
  obtain ⟨u, ν', hu, hνu, hν', hdom⟩ := h.exists_forall_commute_and_comp_root_nonneg b hrefl
  rw [← hν'.eq_dominantRealPart hT hf b hroots hrefl hdom]
  refine ⟨u⁻¹, mem_fixedWeylGroup_iff.mpr ?_, fun m ↦ by rw [hνu, smul_inv_smul]⟩
  rw [Subgroup.coe_inv]
  exact (hu g hg hνg).inv_left

/-- **Dominant real parts at two places are equal.** Let the points `γ` and `γ'` of `J` be pure of
the same weight, relative to `q` and `q'`, on the graded pieces of one finite increasing filtration
of a faithful representation of `J`, and suppose that the conjugacy classes of `γ` and `γ'` both
have a real part. Then they have the same dominant real part, also for two different embeddings of
`k` in `ℂ`. -/
theorem dominantRealPart_eq_of_isGradedPure [Algebra ℚ k] {V : Type u} [AddCommGroup V] [Module k V]
    [Comodule k H V] [FiniteDimensional k V] {w a₀ b₀ : ℤ} {F : ℤ → Submodule k V} {ι' : k →+* ℂ}
    {q' : ℝ} {γ' : WithConv (H →ₐ[k] k)} {ν' : Additive (Multiplicative M) →+ ℝ}
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) (hF : Monotone F)
    (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤)
    (h : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ))
    (h' : IsGradedPure q' w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ'))
    (hν : HasConjRealPart ι q f π γ ν) (hν' : HasConjRealPart ι' q' f π γ' ν') :
    dominantRealPart ι q f π b γ = dominantRealPart ι' q' f π b γ' := by
  have : CharZero k := ι.charZero
  have : Algebra.Smooth k K := smooth_of_charZero k K
  have : Finite I := finite_index_of_range_root_subset_nontrivialAdjointWeights hroots.ge
  have := b.isReduced
  obtain ⟨w, hw⟩ :=
    (exists_mem_weylGroup_comp_eq_iff (weylGroup_eq_map_weylGroup hroots hrefl)).mp
      (HasConjRealPart.exists_mem_weylGroup_comp_eq_of_isGradedPure hV hF ha₀ hb₀ h h' hf hT
        (hasConjRealPart_dominantRealPart b hν hrefl)
        (hasConjRealPart_dominantRealPart b hν' hrefl))
  exact eq_of_forall_nonneg_of_forall_map_ofMul_ofAdd_smul_eq
    (fun _ ↦ dominantRealPart_root_nonneg ι q f π b γ)
    (fun _ ↦ dominantRealPart_root_nonneg ι' q' f π b γ') hw

end MaximalTorus

end TauCeti.DiagonalizableGroup
