/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.RingTheory.HopfAlgebra.Primitive
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Comap
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Primitive
import Mathlib.Algebra.CharP.Algebra
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Solvable.LieKolchin
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Kaehler
import TauCeti.RingTheory.Kaehler.FrobeniusKernel
import TauCeti.RingTheory.Kaehler.Transcendental
import TauCeti.RingTheory.Smooth.Normal
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Additive characters of normal unipotent subgroups of solvable groups

Let `G` be a reduced connected solvable affine group of finite type over an algebraically closed
field, and let `N` be a nontrivial normal unipotent closed subgroup. Then `N` has a nonzero
homomorphism `x : N → 𝔾ₐ` on which `G` acts through a character: `x (g n g⁻¹) = χ(g) x(n)`. If `N`
is smooth and connected, then `x` can be chosen with nonzero differential at the identity. The
kernel of `x` is then a smooth normal subgroup of `G`, of codimension one in `N`, which is the step
in inductions along `N`. There is no hypothesis on the characteristic.

For the existence of `x`, embed `G` in a group of upper triangular matrices by the Lie-Kolchin
theorem. The diagonal entries are trivial on `N`. An entry above the diagonal that is not constant
on `N`, as close to the diagonal as possible, restricts to a homomorphism `N → 𝔾ₐ`, and `G` acts on
it through the ratio of two diagonal entries.

In characteristic `p`, if the differential of `x` vanishes then `x = y ^ p` for a function `y` on
the normal variety `N` (`TauCeti.exists_pow_eq_iff_D_eq_zero`). As `N` is reduced, `y` is a
homomorphism `N → 𝔾ₐ`, and `G` acts on it through a `p`-th root of `χ`. The order of vanishing at
the identity drops, so this process ends.

Here `x` is the restriction to `N` of a function `f` on `G`, and a homomorphism `N → 𝔾ₐ` is a
primitive element of the coordinate algebra of `N`.

## Main declarations

In the `TauCeti.HopfIdeal` namespace:

* `exists_isPrimitiveElem_conj_eq`: a nonzero homomorphism `N → 𝔾ₐ` of some weight.
* `exists_isPrimitiveElem_cotangentMap_ne_zero_conj_eq`: such a homomorphism with nonzero
  differential, for smooth connected `N`.
* `IsNormal.comapOfSurjective_ofPrimitive`: the kernel of such a homomorphism is normal in `G`.

## References

* J. S. Milne, *Algebraic Groups* (2017), the proof of Theorem 16.33(d), p. 336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
-/

public section

open CategoryTheory WithConv Matrix
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}

/-- Let `f` restrict to a primitive element on the closed subgroup `N` cut out by `I`, so that it is
a homomorphism `N → 𝔾ₐ`. The points of its kernel are the points of `N` at which `f` vanishes. -/
theorem mem_quotientPointsSubgroup_comapOfSurjective_ofPrimitive_iff {I : HopfIdeal k H} {f : H}
    (hf : _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom f))
    (A : CommAlgCat.{u} k) (n : HopfAlgebra.points (R := k) (H := H) A) :
    n ∈ CommHopfAlgCat.quotientPointsSubgroup H ((ofPrimitive hf).comapOfSurjective
        (CommHopfAlgCat.mkQuotient H I).hom (CommHopfAlgCat.mkQuotient_surjective H I)) A ↔
      n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ∧ n.ofConv f = 0 := by
  constructor
  · intro hn
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hn ⊢
    refine ⟨fun x hx ↦ hn x (mem_comapOfSurjective.mpr ?_),
      hn f (mem_comapOfSurjective.mpr (self_mem_ofPrimitive hf))⟩
    rw [(CommHopfAlgCat.mkQuotient_eq_zero_iff H I x).mpr hx]
    exact zero_mem _
  · rintro ⟨⟨μ, rfl⟩, hnf⟩
    refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H _ _ _).mpr fun x hx ↦ ?_
    have hv (z : H) := CommHopfAlgCat.quotientPointsHom_apply_apply H I A μ z
    refine (hv x).trans ?_
    exact (ofPrimitive_le_ker_iff hf μ.ofConv).mpr ((hv f).symm.trans hnf)
      (mem_comapOfSurjective.mp hx)

/-- **The kernel of a primitive weight vector is normal.** Let `N` be a normal closed subgroup of
`G`, and let `x : N → 𝔾ₐ` be a homomorphism on which `G` acts through a function `c`, that is
`x (g n g⁻¹) = c(g) x(n)`. Then the kernel of `x` is normal in `G`. -/
theorem IsNormal.comapOfSurjective_ofPrimitive {I : HopfIdeal k H} (hI : I.IsNormal) {f c : H}
    (hf : _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom f))
    (hc : ∀ (A : CommAlgCat.{u} k) (g n : HopfAlgebra.points (R := k) (H := H) A),
      n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A →
        (g * n * g⁻¹).ofConv f = g.ofConv c * n.ofConv f) :
    ((ofPrimitive hf).comapOfSurjective (CommHopfAlgCat.mkQuotient H I).hom
      (CommHopfAlgCat.mkQuotient_surjective H I)).IsNormal := by
  refine (CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal H _).mpr fun A ↦
    ⟨fun n hn g ↦ ?_⟩
  rw [mem_quotientPointsSubgroup_comapOfSurjective_ofPrimitive_iff] at hn ⊢
  exact ⟨((CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal H I).mp hI A).conj_mem n
    hn.1 g, by rw [hc A g n hn.1, hn.2, mul_zero]⟩

/-- The entries of the coefficient matrix of a representation at a product of points. -/
private theorem mul_apply_coefficientMatrix {M : Type*} [AddCommGroup M] [Module k M]
    [Comodule k H M] {m : ℕ} (b : Module.Basis (Fin m) k M) {A : Type*} [CommRing A] [Algebra k A]
    (g n : WithConv (H →ₐ[k] A)) (i j : Fin m) :
    (g * n).ofConv (Comodule.coefficientMatrix (C := H) b i j) =
      ∑ l, g.ofConv (Comodule.coefficientMatrix (C := H) b i l) *
        n.ofConv (Comodule.coefficientMatrix (C := H) b l j) := by
  rw [AlgHom.convMul_apply, Comodule.comul_coefficientMatrix_eq_sum]
  simp

/-- **A unipotent normal subgroup of a solvable group has a nonzero additive character of some
weight.** Let `G` be a smooth connected solvable affine group of finite type over an algebraically
closed field, and let `I` cut out a nontrivial unipotent normal subgroup `N`. There are a function
`f` on `G` whose restriction to `N` is a nonzero homomorphism `N → 𝔾ₐ`, and a character `χ` of `G`,
such that `f (g n g⁻¹) = χ(g) f(n)` for all points `g` of `G` and `n` of `N`. Here `N` may be
nonreduced or disconnected. -/
theorem exists_isPrimitiveElem_conj_eq [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]
    [ConnectedSpace (PrimeSpectrum H)] [Group.IsSolvable (WithConv (H →ₐ[k] k))]
    {I : HopfIdeal k H} (hI : I.IsNormal)
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient H I))
    (hne : I ≠ augmentation k H) :
    ∃ (f : H) (χ : GroupLike k H),
      Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom f) ∧ f ∉ I ∧
      ∀ (A : CommAlgCat.{u} k) (g n : HopfAlgebra.points (R := k) (H := H) A),
        n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A →
          (g * n * g⁻¹).ofConv f = g.ofConv χ * n.ofConv f := by
  classical
  obtain ⟨M, hMf, hM⟩ :=
    Comodule.exists_finite_subcomodule_matrixCoefficientSubalgebra_eq_top (k := k) (C := H)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : FiniteDimensional k M := hMf
  obtain ⟨m, b, hb, hd⟩ :=
    Comodule.exists_basis_coefficientMatrix_isUpperTriangular_of_isSolvable
      (k := k) (H := H) (M := M)
  let a := Comodule.coefficientMatrix (C := H) b
  let π := (CommHopfAlgCat.mkQuotient H I).hom
  have hπ (x : H) : π x = 0 ↔ x ∈ I := CommHopfAlgCat.mkQuotient_eq_zero_iff H I x
  -- The diagonal characters are trivial on the unipotent subgroup.
  have hdiag (i : Fin m) : π (a i i) = 1 :=
    hU.eq_one_of_isGroupLikeElem ((hd i).map π)
  -- Some entry above the diagonal is nonzero on the subgroup, as the representation is faithful.
  have hex : ∃ d : ℕ, ∃ i j : Fin m, (i : ℕ) + d = j ∧ 0 < d ∧ a i j ∉ I := by
    by_contra! hzero
    have hentry (i j : Fin m) : π (a i j) = algebraMap k _ (Coalgebra.counit (R := k) (a i j)) := by
      rw [Comodule.counit_coefficientMatrix]
      split_ifs with h
      · rw [← h, hdiag, map_one]
      · rw [map_zero, hπ]
        rcases lt_or_gt_of_ne h with h | h
        · exact hzero (j - i) i j (by omega) (by omega)
        · rw [show a i j = 0 from hb h]
          exact I.toIdeal.zero_mem
    -- Hence the whole coordinate algebra restricts to constants.
    let S : Subalgebra k H := AlgHom.equalizer π.toAlgHom
      ((Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H))
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hM]
      refine Comodule.matrixCoefficientSubalgebra_le fun φ v ↦ ?_
      have h := b.matrixCoefficientSubmodule_le_of_coefficientMatrix_mem (C := H)
        (P := Subalgebra.toSubmodule S)
        fun i j ↦ hentry i j
      exact h (Comodule.matrixCoefficient_mem_submodule φ v)
    refine hne (le_antisymm (le_augmentation k H I) fun x hx ↦ (hπ x).mp ?_)
    have hxS : x ∈ S := hS ▸ Algebra.mem_top
    have hx0 : Coalgebra.counit (R := k) x = 0 := by simpa using hx
    have hxπ : π x = algebraMap k _ (Coalgebra.counit (R := k) x) := hxS
    rw [hxπ, hx0, map_zero]
  let d := Nat.find hex
  obtain ⟨i, j, hij, hd0, hf⟩ := Nat.find_spec hex
  have hmin (l l' : Fin m) (h0 : l < l') (hlt : (l' : ℕ) < l + d) : a l l' ∈ I := by
    by_contra h
    exact Nat.find_min hex (m := l' - l) (by omega) ⟨l, l', by omega, by omega, h⟩
  have hbz {l l' : Fin m} (h : l' < l) : a l l' = 0 := hb h
  have hij' : i < j := by omega
  -- The entries strictly between vanish on the subgroup, and those outside vanish.
  have hmid (l : Fin m) (hi : l ≠ i) (hj : l ≠ j) :
      (a i l = 0 ∨ a l j = 0) ∨ a i l ∈ I ∧ a l j ∈ I := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact .inl (.inl (hbz h))
    · rcases lt_or_gt_of_ne hj with h' | h'
      · exact .inr ⟨hmin i l h (by omega), hmin l j h' (by omega)⟩
      · exact .inl (.inr (hbz h'))
  let χ : GroupLike k H := ⟨a i i, hd i⟩ * (⟨a j j, hd j⟩ : GroupLike k H)⁻¹
  refine ⟨a i j, χ, ?_, hf, fun A g n hn ↦ ?_⟩
  · rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul,
      ← CoalgHomClass.map_comp_comul_apply, Comodule.comul_coefficientMatrix_eq_sum, map_sum,
      Finset.sum_eq_add i j hij'.ne (fun l _ hl ↦ ?_) (by simp) (by simp)]
    · change π (a i i) ⊗ₜ[k] π (a i j) + π (a i j) ⊗ₜ[k] π (a j j) = _
      rw [hdiag, hdiag]
    · change π (a i l) ⊗ₜ[k] π (a l j) = 0
      rcases hmid l hl.1 hl.2 with (h | h) | h
      · rw [h, map_zero, TensorProduct.zero_tmul]
      · rw [h, map_zero, TensorProduct.tmul_zero]
      · rw [(hπ _).mpr h.1, TensorProduct.zero_tmul]
  · have hnI (x : H) (hx : x ∈ I) : n.ofConv x = 0 :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A n).mp hn x hx
    let _ := CommHopfAlgCat.quotientPointsSubgroup_normal H I hI A
    have hc : g * n * g⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup H I A :=
      Subgroup.Normal.conj_mem (H := CommHopfAlgCat.quotientPointsSubgroup H I A) n hn g
    have hcI (x : H) (hx : x ∈ I) : (g * n * g⁻¹).ofConv x = 0 :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A _).mp hc x hx
    have h1 (l : Fin m) (x : HopfAlgebra.points (R := k) (H := H) A)
        (hx : ∀ y ∈ I, x.ofConv y = 0) : x.ofConv (a l l) = 1 := by
      have : a l l - 1 ∈ I := (hπ _).mp (by rw [map_sub, hdiag, map_one, sub_self])
      simpa [sub_eq_zero] using hx _ this
    -- Compare the `(i, j)` entries of `(g n g⁻¹) g = g n`.
    have h : (g * n * g⁻¹ * g).ofConv (a i j) = (g * n).ofConv (a i j) := by
      rw [inv_mul_cancel_right]
    rw [mul_apply_coefficientMatrix, mul_apply_coefficientMatrix,
      Finset.sum_eq_add i j hij'.ne (fun l _ hl ↦ ?_) (by simp) (by simp),
      Finset.sum_eq_add i j hij'.ne (fun l _ hl ↦ ?_) (by simp) (by simp)] at h
    · change (g * n * g⁻¹).ofConv (a i i) * g.ofConv (a i j) +
        (g * n * g⁻¹).ofConv (a i j) * g.ofConv (a j j) =
          g.ofConv (a i i) * n.ofConv (a i j) + g.ofConv (a i j) * n.ofConv (a j j) at h
      rw [h1 i _ hcI, h1 j _ hnI] at h
      have hinv : g.ofConv (a j j) * g.ofConv ((⟨a j j, hd j⟩ : GroupLike k H)⁻¹ : GroupLike k H) =
          1 := by
        rw [← map_mul]
        exact (congrArg g.ofConv (congrArg GroupLike.val
          (mul_inv_cancel (⟨a j j, hd j⟩ : GroupLike k H)))).trans (map_one g.ofConv)
      have hχ : g.ofConv χ = g.ofConv (a i i) *
          g.ofConv ((⟨a j j, hd j⟩ : GroupLike k H)⁻¹ : GroupLike k H) := by
        rw [← map_mul]; rfl
      rw [hχ]
      linear_combination g.ofConv ((⟨a j j, hd j⟩ : GroupLike k H)⁻¹ : GroupLike k H) * h -
        (g * n * g⁻¹).ofConv (a i j) * hinv
    · change g.ofConv (a i l) * n.ofConv (a l j) = 0
      rcases hmid l hl.1 hl.2 with (h | h) | h
      · rw [h, map_zero, zero_mul]
      · rw [h, map_zero, mul_zero]
      · rw [hnI _ h.2, mul_zero]
    · change (g * n * g⁻¹).ofConv (a i l) * g.ofConv (a l j) = 0
      rcases hmid l hl.1 hl.2 with (h | h) | h
      · rw [h, map_zero, zero_mul]
      · rw [h, map_zero, mul_zero]
      · rw [hcI _ h.1, zero_mul]

/-- Elements of a reduced algebra of characteristic `p` have at most one `p`-th root. -/
private theorem eq_of_pow_eq_pow_of_isReduced (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {A : Type*} [CommRing A] [Algebra k A] [IsReduced A] {a b : A}
    (h : a ^ p = b ^ p) : a = b := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
    exact frobenius_inj A p h

/-- A `p`-th root on `N` of an additive character of weight `χ` has a weight, a `p`-th root
of `χ`. -/
private theorem exists_conj_eq_of_pow_sub_mem {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    [Algebra.FiniteType k H] [IsReduced H] {I : HopfIdeal k H}
    [IsReduced (CommHopfAlgCat.quotient H I)] (hI : I.IsNormal) {f f' : H} {χ : GroupLike k H}
    (hf : f' ^ p - f ∈ I) (hf0 : f ∉ I)
    (hχ : ∀ (A : CommAlgCat.{u} k) (g n : HopfAlgebra.points (R := k) (H := H) A),
      n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A →
        (g * n * g⁻¹).ofConv f = g.ofConv χ * n.ofConv f) :
    ∃ ψ : GroupLike k H, ∀ (A : CommAlgCat.{u} k) (g n : HopfAlgebra.points (R := k) (H := H) A),
      n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A →
        (g * n * g⁻¹).ofConv f' = g.ofConv ψ * n.ofConv f' := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hsmH : Algebra.Smooth k H :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k H)
  have hsmN : Algebra.Smooth k (CommHopfAlgCat.quotient H I) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k (CommHopfAlgCat.quotient H I))
  let N := CommHopfAlgCat.quotient H I
  have hredHH : IsReduced (H ⊗[k] H) := by
    have : Algebra.Smooth k (H ⊗[k] H) := Algebra.Smooth.comp k H _
    exact isReduced_of_smooth k _
  have hredHN : IsReduced (H ⊗[k] N) := by
    have : Algebra.Smooth k (H ⊗[k] N) := Algebra.Smooth.comp k H _
    exact isReduced_of_smooth k _
  have hpow (A : CommAlgCat.{u} k) (n : HopfAlgebra.points (R := k) (H := H) A)
      (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A) :
      n.ofConv f' ^ p = n.ofConv f := by
    have := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A n).mp hn _ hf
    rwa [map_sub, map_pow, sub_eq_zero] at this
  have hconj (A : CommAlgCat.{u} k) (g n : HopfAlgebra.points (R := k) (H := H) A)
      (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A) :
      (g * n * g⁻¹).ofConv f' ^ p = g.ofConv χ * n.ofConv f' ^ p := by
    have := CommHopfAlgCat.quotientPointsSubgroup_normal H I hI A
    rw [hpow A _ (Subgroup.Normal.conj_mem
      (H := CommHopfAlgCat.quotientPointsSubgroup H I A) n hn g), hpow A n hn, hχ A g n hn]
  let q : H →ₐ[k] N := (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom
  have hq (x : H) : q x = 0 ↔ x ∈ I := CommHopfAlgCat.mkQuotient_eq_zero_iff H I x
  -- A rational point of `N` at which `f'` does not vanish.
  obtain ⟨v, hv⟩ := exists_algHom_apply_ne_zero_of_not_isNilpotent (k := k) (K := k)
    (x := q f) fun h ↦ hf0 ((hq f).mp h.eq_zero)
  let c : k := v (q f')
  have hc : c ^ p = v (q f) := by
    have := (hq _).mpr hf
    rw [map_sub, map_pow, sub_eq_zero] at this
    rw [← map_pow, this]
  have hc0 : c ≠ 0 := fun h ↦ hv (by rw [← hc, h, zero_pow hp])
  -- Conjugating it by the universal point of `G` gives a `p`-th root of `χ`.
  let g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k H) := toConv (AlgHom.id k H)
  let n₀ : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k H) :=
    toConv ((Algebra.ofId k H).comp (v.comp q))
  have hn₀ : n₀ ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k H) :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I _ _).mpr fun x hx ↦ by
      simp [n₀, (hq x).mpr hx]
  let ψ₀ : H := (g * n₀ * g⁻¹).ofConv f' * algebraMap k H c⁻¹
  have hψ₀ : ψ₀ ^ p = χ := by
    rw [mul_pow, hconj _ g n₀ hn₀, mul_assoc, ← mul_pow]
    change (χ : H) * (algebraMap k H c * algebraMap k H c⁻¹) ^ p = χ
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one, one_pow, mul_one]
  have hψg : IsGroupLikeElem k ψ₀ := by
    refine ⟨eq_of_pow_eq_pow_of_isReduced k p ?_, eq_of_pow_eq_pow_of_isReduced k p ?_⟩
    · have := congrArg (Bialgebra.counitAlgHom k H) hψ₀
      rw [map_pow] at this
      simpa [χ.isGroupLikeElem_val.counit_eq_one] using this
    · have := congrArg (Bialgebra.comulAlgHom k H) hψ₀
      rw [map_pow] at this
      rw [Algebra.TensorProduct.tmul_pow, hψ₀]
      exact this.trans χ.isGroupLikeElem_val.comul_eq_tmul_self
  refine ⟨⟨ψ₀, hψg⟩, fun A g' n' hn' ↦ ?_⟩
  -- Compare `p`-th powers at the universal pair of points, whose value algebra is reduced.
  let U := CommAlgCat.of k (H ⊗[k] N)
  let gU : HopfAlgebra.points (R := k) (H := H) U := toConv Algebra.TensorProduct.includeLeft
  let nU : HopfAlgebra.points (R := k) (H := H) U :=
    toConv ((Algebra.TensorProduct.includeRight : N →ₐ[k] H ⊗[k] N).comp q)
  have hnU : nU ∈ CommHopfAlgCat.quotientPointsSubgroup H I U :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I _ _).mpr fun x hx ↦ by
      simp [nU, (hq x).mpr hx]
  have hU : (gU * nU * gU⁻¹).ofConv f' = gU.ofConv ψ₀ * nU.ofConv f' :=
    eq_of_pow_eq_pow_of_isReduced k p (by rw [hconj U gU nU hnU, mul_pow, ← hψ₀, map_pow])
  let n'' : N →ₐ[k] A := (CommHopfAlgCat.liftQuotientPoint H I A n'
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A n').mp hn')).ofConv
  have hn'' : n''.comp q = n'.ofConv :=
    AlgHom.ext fun x ↦ CommHopfAlgCat.liftQuotientPoint_mk H I A n' _ x
  let φ : H ⊗[k] N →ₐ[k] A := Algebra.TensorProduct.productMap g'.ofConv n''
  have hφg : AlgHom.mapValue φ gU = g' := by
    apply WithConv.ofConv_injective
    ext x
    simp [gU, φ, AlgHom.mapValue_apply]
  have hφn : AlgHom.mapValue φ nU = n' := by
    apply WithConv.ofConv_injective
    rw [← hn'']
    ext x
    simp [nU, φ, AlgHom.mapValue_apply]
  have := congrArg φ hU
  rw [map_mul] at this
  rw [← hφg, ← hφn, ← map_mul, ← map_inv, ← map_mul]
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] using this

/-- **A smooth connected unipotent normal subgroup of a solvable group has a weight vector with
nonzero differential.** Let `G` be a smooth connected solvable affine group of finite type over an
algebraically closed field, and let `I` cut out a nontrivial smooth connected unipotent normal
subgroup `N`. There are a function `f` on `G` whose restriction to `N` is a homomorphism `N → 𝔾ₐ`
with nonzero differential at the identity, and a character `χ` of `G`, such that
`f (g n g⁻¹) = χ(g) f(n)` for all points `g` of `G` and `n` of `N`. -/
theorem exists_isPrimitiveElem_cotangentMap_ne_zero_conj_eq [IsAlgClosed k] [Algebra.FiniteType k H]
    [IsReduced H] [ConnectedSpace (PrimeSpectrum H)] [Group.IsSolvable (WithConv (H →ₐ[k] k))]
    {I : HopfIdeal k H} [IsReduced (CommHopfAlgCat.quotient H I)]
    [ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient H I))] (hI : I.IsNormal)
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient H I))
    (hne : I ≠ augmentation k H) :
    ∃ (f : H) (χ : GroupLike k H),
      _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom f) ∧
      Bialgebra.cotangentMap k (CommHopfAlgCat.quotient H I)
        ((CommHopfAlgCat.mkQuotient H I).hom f) ≠ 0 ∧
      ∀ (A : CommAlgCat.{u} k) (g n : HopfAlgebra.points (R := k) (H := H) A),
        n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A →
          (g * n * g⁻¹).ofConv f = g.ofConv χ * n.ofConv f := by
  let N := CommHopfAlgCat.quotient H I
  let q : H →ₐc[k] N := (CommHopfAlgCat.mkQuotient H I).hom
  have hq (x : H) : q x = 0 ↔ x ∈ I := CommHopfAlgCat.mkQuotient_eq_zero_iff H I x
  have hsm : Algebra.Smooth k N := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k N)
  have hdom : IsDomain N := by
    have := CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace k N
    exact PrimeSpectrum.isDomain_of_isReduced_of_irreducibleSpace N
  have hnormal : IsIntegrallyClosed N := Algebra.Smooth.isIntegrallyClosed k N
  have hnoeth : IsNoetherianRing N := Algebra.FiniteType.isNoetherianRing k N
  have hredNN : IsReduced (N ⊗[k] N) := by
    have : Algebra.Smooth k (N ⊗[k] N) := Algebra.Smooth.comp k N _
    exact isReduced_of_smooth k _
  let m : Ideal N := (augmentation k N).toIdeal
  have hmem (x : N) : x ∈ m ↔ Coalgebra.counit (R := k) x = 0 := by simp [m]
  have hm : m ≠ ⊤ := fun h ↦ one_ne_zero (α := k) <|
    (Bialgebra.counit_one (R := k) (A := N)).symm.trans
      ((hmem 1).mp (h ▸ Submodule.mem_top))
  -- If the differential vanishes, pass to a `p`-th root, which vanishes to lower order at `1`.
  have key (d : ℕ) : ∀ (f : H) (χ : GroupLike k H), _root_.Bialgebra.IsPrimitiveElem k (q f) →
      q f ∉ m ^ d →
      (∀ (A : CommAlgCat.{u} k) (g n : HopfAlgebra.points (R := k) (H := H) A),
        n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A →
          (g * n * g⁻¹).ofConv f = g.ofConv χ * n.ofConv f) →
      ∃ (f : H) (χ : GroupLike k H), _root_.Bialgebra.IsPrimitiveElem k (q f) ∧
        Bialgebra.cotangentMap k N (q f) ≠ 0 ∧
        ∀ (A : CommAlgCat.{u} k) (g n : HopfAlgebra.points (R := k) (H := H) A),
          n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A →
            (g * n * g⁻¹).ofConv f = g.ofConv χ * n.ofConv f := by
    induction d with
    | zero => intro f χ _ h; simp at h
    | succ d ih =>
      intro f χ hprim hf hχ
      by_cases hD : Bialgebra.cotangentMap k N (q f) = 0
      swap
      · exact ⟨f, χ, hprim, hD, hχ⟩
      have hxm : q f ∈ m := (hmem _).mpr hprim.counit_eq_zero
      have hd : d ≠ 0 := by
        rintro rfl
        exact hf (by simpa using hxm)
      have hf0 : f ∉ I := fun h ↦ hf ((hq f).mpr h ▸ zero_mem _)
      have hD' := (HopfAlgebra.D_eq_zero_iff_cotangentMap_eq_zero_of_isPrimitiveElem hprim).mpr hD
      obtain ⟨p, hp⟩ := CharP.exists k
      obtain hp' | rfl := CharP.char_is_prime_or_zero k p
      · have : Fact p.Prime := ⟨hp'⟩
        have : CharP N p := charP_of_injective_algebraMap (algebraMap k N).injective p
        obtain ⟨z, hz⟩ := (exists_pow_eq_iff_D_eq_zero p).mpr hD'
        obtain ⟨f', rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H I z
        change q f' ^ p = q f at hz
        obtain ⟨ψ, hψ⟩ := exists_conj_eq_of_pow_sub_mem (p := p) hI
          ((hq _).mp (by rw [map_sub, map_pow, hz, sub_self])) hf0 hχ
        refine ih f' ψ ?_ (fun h ↦ hf ?_) hψ
        · rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul]
          have hprim' := hprim.comul_eq_tmul_add_tmul
          rw [← hz] at hprim'
          have : CharP (N ⊗[k] N) p :=
            charP_of_injective_algebraMap (algebraMap k (N ⊗[k] N)).injective p
          refine eq_of_pow_eq_pow_of_isReduced k p ?_
          rw [add_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
            ← hprim', Bialgebra.comul_pow]
        · rw [← hz]
          refine Ideal.pow_le_pow_right (m := d + 1) (n := d * p) ?_ ?_
          · nlinarith [hp'.two_le, Nat.pos_of_ne_zero hd]
          · rw [pow_mul]
            exact Ideal.pow_mem_pow h p
      · have : CharZero k := CharP.charP_to_charZero k
        -- In characteristic zero a function with zero differential is constant.
        have hF : KaehlerDifferential.D k (FractionRing N) (algebraMap N _ (q f)) = 0 := by
          rw [← KaehlerDifferential.map_D k k N (FractionRing N), hD', map_zero]
        have hint := (D_eq_zero_iff_isAlgebraic.mp hF).isIntegral
        obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k _
          (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint))
        have hc' : algebraMap k N c = q f := IsFractionRing.injective N (FractionRing N) <| by
          rw [← IsScalarTower.algebraMap_apply, hc]
        have hc0 : c = 0 := by
          rw [← Bialgebra.counit_algebraMap (A := N) c, hc', hprim.counit_eq_zero]
        exact absurd ((hq f).mp (by rw [← hc', hc0, map_zero])) hf0
  obtain ⟨f, χ, hprim, hf, hχ⟩ := exists_isPrimitiveElem_conj_eq hI hU hne
  obtain ⟨d, hd⟩ : ∃ d, q f ∉ m ^ d := by
    by_contra! h
    have : q f ∈ (⨅ i : ℕ, m ^ i) := by simpa [Ideal.mem_iInf] using h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain m hm] at this
    exact hf ((hq f).mp this)
  exact key d f χ hprim hd hχ

end TauCeti.HopfIdeal
