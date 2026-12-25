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
import Mathlib.Algebra.CharP.Algebra
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Primitive
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Solvable.LieKolchin
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Kaehler
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Convolution
import TauCeti.RingTheory.Kaehler.PBasis
import TauCeti.RingTheory.Kaehler.Transcendental
import TauCeti.RingTheory.Smooth.Normal

/-!
# Additive characters of normal unipotent subgroups of solvable groups

Let `G` be a reduced connected solvable affine group of finite type over an algebraically closed
field, and let `N` be a nontrivial normal unipotent closed subgroup. Then `N` has a nonzero
homomorphism `x : N → 𝔾ₐ` on which `G` acts through a character: `x (g n g⁻¹) = χ(g) x(n)`. If `N`
is smooth and connected, then `x` can be chosen with nonzero differential at the identity. The
kernel of `x` is then a smooth subgroup, normal in `G`
(`TauCeti.HopfIdeal.IsNormal.comapOfSurjective_ofPrimitive`), of codimension one in `N`, which is
the step in inductions along `N`. There is no hypothesis on the characteristic.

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

/-- A function `f` on `G` is a weight vector of weight `χ` on the normal subgroup `N` cut out by `I`
if `f (g n g⁻¹) = χ(g) f(n)` for all points `g` of `G` and `n` of `N`. -/
private def HasWeight (I : HopfIdeal k H) (f : H) (χ : GroupLike k H) : Prop :=
  ∀ (A : CommAlgCat.{u} k) (g n : HopfAlgebra.points (R := k) (H := H) A),
    n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A →
      (g * n * g⁻¹).ofConv f = g.ofConv χ * n.ofConv f

section Matrix

variable {I : HopfIdeal k H} {M : Type*} [AddCommGroup M] [Module k M] [Comodule k H M] {m : ℕ}
  {b : Module.Basis (Fin m) k M}

/-- If an upper triangular representation of `G` is faithful and its diagonal entries are trivial on
a nontrivial closed subgroup, then some entry above the diagonal does not vanish on the subgroup. -/
private theorem exists_coefficientMatrix_notMem (hne : I ≠ augmentation k H)
    (hM : Comodule.matrixCoefficientSubalgebra (R := k) (C := H) (M := M) = ⊤)
    (hb : (Comodule.coefficientMatrix (C := H) b).IsUpperTriangular)
    (hdiag : ∀ i, (CommHopfAlgCat.mkQuotient H I).hom
      (Comodule.coefficientMatrix (C := H) b i i) = 1) :
    ∃ d : ℕ, ∃ i j : Fin m, (i : ℕ) + d = j ∧ 0 < d ∧
      Comodule.coefficientMatrix (C := H) b i j ∉ I := by
  let π := (CommHopfAlgCat.mkQuotient H I).hom
  have hπ (x : H) : π x = 0 ↔ x ∈ I := CommHopfAlgCat.mkQuotient_eq_zero_iff H I x
  by_contra! hzero
  -- Otherwise the entries, hence the whole coordinate algebra, restrict to constants.
  let S : Subalgebra k H := AlgHom.equalizer π.toAlgHom
    ((Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H))
  have hS (x : H) : x ∈ S ↔ π x = algebraMap k _ (Coalgebra.counit (R := k) x) := Iff.rfl
  have hentry (i j : Fin m) : Comodule.coefficientMatrix (C := H) b i j ∈ S := by
    rw [hS, Comodule.counit_coefficientMatrix]
    split_ifs with h
    · rw [← h, map_one]
      exact hdiag i
    · rw [map_zero, hπ]
      rcases lt_or_gt_of_ne h with h | h
      · exact hzero (j - i) i j (by omega) (by omega)
      · rw [hb h]
        exact I.toIdeal.zero_mem
  have hStop : S = ⊤ := by
    rw [eq_top_iff, ← hM]
    exact Comodule.matrixCoefficientSubalgebra_le fun φ v ↦
      b.matrixCoefficientSubmodule_le_of_coefficientMatrix_mem (C := H)
        (P := Subalgebra.toSubmodule S) hentry (Comodule.matrixCoefficient_mem_submodule φ v)
  refine hne (le_antisymm (le_augmentation k H I) fun x hx ↦ (hπ x).mp ?_)
  have hx0 : Coalgebra.counit (R := k) x = 0 := by simpa using hx
  rw [(hS x).mp (hStop ▸ Algebra.mem_top), hx0, map_zero]

variable {i j : Fin m} (hij : i ≠ j)
  (hmid : ∀ l, l ≠ i → l ≠ j →
    (Comodule.coefficientMatrix (C := H) b i l = 0 ∨
      Comodule.coefficientMatrix (C := H) b l j = 0) ∨
    Comodule.coefficientMatrix (C := H) b i l ∈ I ∧ Comodule.coefficientMatrix (C := H) b l j ∈ I)

include hij hmid

/-- If the `i`-th and `j`-th diagonal entries are trivial on `N` and the entries strictly between
them vanish on `N`, then the `(i, j)` entry restricts to a homomorphism `N → 𝔾ₐ`. -/
private theorem isPrimitiveElem_mkQuotient_coefficientMatrix
    (hdiag : ∀ i, (CommHopfAlgCat.mkQuotient H I).hom
      (Comodule.coefficientMatrix (C := H) b i i) = 1) :
    _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom
      (Comodule.coefficientMatrix (C := H) b i j)) := by
  have hπ (x : H) (hx : x ∈ I) : (CommHopfAlgCat.mkQuotient H I).hom x = 0 :=
    (CommHopfAlgCat.mkQuotient_eq_zero_iff H I x).mpr hx
  rw [_root_.Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul,
    ← CoalgHomClass.map_comp_comul_apply, Comodule.comul_coefficientMatrix_eq_sum, map_sum,
    Finset.sum_eq_add i j hij (fun l _ hl ↦ ?_) (by simp) (by simp)]
  · simp only [TensorProduct.map_tmul, LinearMap.coe_ofClass, hdiag]
  · rw [TensorProduct.map_tmul]
    rcases hmid l hl.1 hl.2 with (h | h) | h
    · rw [h, map_zero, TensorProduct.zero_tmul]
    · rw [h, map_zero, TensorProduct.tmul_zero]
    · rw [LinearMap.coe_ofClass, hπ _ h.1, TensorProduct.zero_tmul]

/-- Under the same hypotheses, only two terms contribute to the `(i, j)` entry of a product of two
points one of which lies in `N`. -/
private theorem convMul_apply_coefficientMatrix_eq_add {A : CommAlgCat.{u} k}
    {x y : HopfAlgebra.points (R := k) (H := H) A}
    (hxy : (∀ z ∈ I, x.ofConv z = 0) ∨ ∀ z ∈ I, y.ofConv z = 0) :
    (x * y).ofConv (Comodule.coefficientMatrix (C := H) b i j) =
      x.ofConv (Comodule.coefficientMatrix (C := H) b i i) *
          y.ofConv (Comodule.coefficientMatrix (C := H) b i j) +
        x.ofConv (Comodule.coefficientMatrix (C := H) b i j) *
          y.ofConv (Comodule.coefficientMatrix (C := H) b j j) := by
  rw [Comodule.convMul_apply_coefficientMatrix]
  refine Finset.sum_eq_add i j hij (fun l _ hl ↦ ?_) (by simp) (by simp)
  rcases hmid l hl.1 hl.2 with (h | h) | h
  · rw [h, map_zero, zero_mul]
  · rw [h, map_zero, mul_zero]
  · rcases hxy with hx | hy
    · rw [hx _ h.1, zero_mul]
    · rw [hy _ h.2, mul_zero]

/-- Under the same hypotheses, `G` acts on the `(i, j)` entry through the ratio of the `i`-th and
`j`-th diagonal entries. -/
private theorem hasWeight_coefficientMatrix (hI : I.IsNormal)
    (hdiag : ∀ i, (CommHopfAlgCat.mkQuotient H I).hom
      (Comodule.coefficientMatrix (C := H) b i i) = 1)
    (hd : ∀ i, IsGroupLikeElem k (Comodule.coefficientMatrix (C := H) b i i)) :
    HasWeight I (Comodule.coefficientMatrix (C := H) b i j)
      (⟨_, hd i⟩ * (⟨_, hd j⟩ : GroupLike k H)⁻¹) := by
  intro A g n hn
  have hnI := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A n).mp hn
  have hcI := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A _).mp
    ((CommHopfAlgCat.quotientPointsSubgroup_normal H I hI A).conj_mem n hn g)
  have h1 (l : Fin m) (x : HopfAlgebra.points (R := k) (H := H) A)
      (hx : ∀ y ∈ I, x.ofConv y = 0) :
      x.ofConv (Comodule.coefficientMatrix (C := H) b l l) = 1 := by
    have : Comodule.coefficientMatrix (C := H) b l l - 1 ∈ I :=
      (CommHopfAlgCat.mkQuotient_eq_zero_iff H I _).mp (by
        rw [map_sub, hdiag, map_one, sub_self])
    simpa [sub_eq_zero] using hx _ this
  -- Compare the `(i, j)` entries of `(g n g⁻¹) g = g n`.
  have h := convMul_apply_coefficientMatrix_eq_add hij hmid (x := g * n * g⁻¹) (y := g) (.inl hcI)
  rw [inv_mul_cancel_right, convMul_apply_coefficientMatrix_eq_add hij hmid (.inr hnI),
    h1 i _ hcI, h1 j _ hnI] at h
  have hinv : g.ofConv (Comodule.coefficientMatrix (C := H) b j j) *
      g.ofConv ((⟨_, hd j⟩ : GroupLike k H)⁻¹ : GroupLike k H) = 1 := by
    rw [← map_mul, ← map_one g.ofConv, ← GroupLike.val_one (R := k),
      ← mul_inv_cancel (⟨_, hd j⟩ : GroupLike k H), GroupLike.val_mul]
  rw [GroupLike.val_mul, map_mul]
  linear_combination (-g.ofConv ((⟨_, hd j⟩ : GroupLike k H)⁻¹ : GroupLike k H)) * h -
    (g * n * g⁻¹).ofConv (Comodule.coefficientMatrix (C := H) b i j) * hinv

end Matrix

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
  -- The diagonal characters are trivial on the unipotent subgroup.
  have hdiag (i : Fin m) : (CommHopfAlgCat.mkQuotient H I).hom
      (Comodule.coefficientMatrix (C := H) b i i) = 1 :=
    hU.eq_one_of_isGroupLikeElem ((hd i).map (CommHopfAlgCat.mkQuotient H I).hom)
  -- Take a nonzero entry on the subgroup as close to the diagonal as possible.
  have hex := exists_coefficientMatrix_notMem hne hM hb hdiag
  obtain ⟨i, j, hij, hd0, hf⟩ := Nat.find_spec hex
  have hmin (l l' : Fin m) (h0 : l < l') (hlt : (l' : ℕ) < l + Nat.find hex) :
      Comodule.coefficientMatrix (C := H) b l l' ∈ I := by
    by_contra h
    exact Nat.find_min hex (m := l' - l) (by omega) ⟨l, l', by omega, by omega, h⟩
  have hij' : i ≠ j := by omega
  -- The entries strictly between vanish on the subgroup, and those outside vanish.
  have hmid (l : Fin m) (hi : l ≠ i) (hj : l ≠ j) :
      (Comodule.coefficientMatrix (C := H) b i l = 0 ∨
        Comodule.coefficientMatrix (C := H) b l j = 0) ∨
      Comodule.coefficientMatrix (C := H) b i l ∈ I ∧
        Comodule.coefficientMatrix (C := H) b l j ∈ I := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact .inl (.inl (hb h))
    · rcases lt_or_gt_of_ne hj with h' | h'
      · exact .inr ⟨hmin i l h (by omega), hmin l j h' (by omega)⟩
      · exact .inl (.inr (hb h'))
  exact ⟨_, _, isPrimitiveElem_mkQuotient_coefficientMatrix hij' hmid hdiag, hf,
    hasWeight_coefficientMatrix hij' hmid hI hdiag hd⟩

section Root

variable {p : ℕ} {I : HopfIdeal k H} {f f' : H} {χ : GroupLike k H}

/-- If `f' ^ p` agrees on `N` with a function `f` of weight `χ`, then conjugation multiplies the
`p`-th powers of the values of `f'` by `χ`. -/
private theorem HasWeight.conj_pow (hχ : HasWeight I f χ) (hI : I.IsNormal) (hf : f' ^ p - f ∈ I)
    (A : CommAlgCat.{u} k) (g n : HopfAlgebra.points (R := k) (H := H) A)
    (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A) :
    (g * n * g⁻¹).ofConv f' ^ p = g.ofConv χ * n.ofConv f' ^ p := by
  have hpow (n : HopfAlgebra.points (R := k) (H := H) A)
      (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A) :
      n.ofConv f' ^ p = n.ofConv f := by
    have := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A n).mp hn _ hf
    rwa [map_sub, map_pow, sub_eq_zero] at this
  rw [hpow _ ((CommHopfAlgCat.quotientPointsSubgroup_normal H I hI A).conj_mem n hn g), hpow n hn,
    hχ A g n hn]

/-- The characteristic of the ground field vanishes in every algebra. -/
private theorem natCast_eq_zero (k : Type*) [Field k] [CharP k p] (A : Type*) [CommRing A]
    [Algebra k A] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap k A), CharP.cast_eq_zero, map_zero]

variable [Fact p.Prime]

/-- If the restriction to `N` of a function of weight `χ` is nonzero and has a `p`-th root, then `χ`
has a `p`-th root: conjugate a rational point of `N` by the universal point of `G`. -/
private theorem HasWeight.exists_pow_eq [IsAlgClosed k] [Algebra.FiniteType k H]
    [IsReduced (CommHopfAlgCat.quotient H I)] (hχ : HasWeight I f χ) (hI : I.IsNormal)
    (hf : f' ^ p - f ∈ I) (hf0 : f ∉ I) : ∃ ψ : H, ψ ^ p = χ := by
  let q : H →ₐ[k] CommHopfAlgCat.quotient H I := (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom
  have hq (x : H) : q x = 0 ↔ x ∈ I := CommHopfAlgCat.mkQuotient_eq_zero_iff H I x
  -- A rational point of `N` at which `f'` does not vanish.
  obtain ⟨v, hv⟩ := exists_algHom_apply_ne_zero_of_not_isNilpotent (k := k) (K := k)
    (x := q f) fun h ↦ hf0 ((hq f).mp h.eq_zero)
  let c : k := v (q f')
  have hc : c ^ p = v (q f) := by
    have := (hq _).mpr hf
    rw [map_sub, map_pow, sub_eq_zero] at this
    rw [← map_pow, this]
  have hc0 : c ≠ 0 := fun h ↦ hv (by rw [← hc, h, zero_pow (Fact.out : p.Prime).ne_zero])
  let g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k H) := toConv (AlgHom.id k H)
  let n₀ : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k H) :=
    toConv ((Algebra.ofId k H).comp (v.comp q))
  have hn₀ : n₀ ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k H) :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I _ _).mpr fun x hx ↦ by
      simp [n₀, (hq x).mpr hx]
  have hg : g.ofConv χ = χ.val := by simp [g]
  have hnf : n₀.ofConv f' = algebraMap k H c := by simp [n₀, c, Algebra.ofId_apply]
  refine ⟨(g * n₀ * g⁻¹).ofConv f' * algebraMap k H c⁻¹, ?_⟩
  rw [mul_pow, hχ.conj_pow hI hf _ g n₀ hn₀, hg, hnf, mul_assoc, ← mul_pow, ← map_mul,
    mul_inv_cancel₀ hc0, map_one, one_pow, mul_one]

variable [CharP k p]

/-- A `p`-th root of a character is a character. -/
private theorem isGroupLikeElem_of_pow_eq [IsReduced (H ⊗[k] H)] {ψ : H}
    (h : ψ ^ p = χ) : IsGroupLikeElem k ψ where
  counit_eq_one := powRingHom_injective (natCast_eq_zero k k) <| by
    rw [powRingHom_apply, map_one, ← Bialgebra.counit_pow, h,
      χ.isGroupLikeElem_val.counit_eq_one]
  comul_eq_tmul_self := powRingHom_injective (natCast_eq_zero k _) <| by
    rw [powRingHom_apply, powRingHom_apply, ← Bialgebra.comul_pow, h,
      Algebra.TensorProduct.tmul_pow, h, χ.isGroupLikeElem_val.comul_eq_tmul_self]

/-- A `p`-th root of a homomorphism to `𝔾ₐ` is a homomorphism to `𝔾ₐ`. -/
private theorem isPrimitiveElem_of_pow {N : Type*} [CommRing N] [HopfAlgebra k N]
    [IsReduced (N ⊗[k] N)] {z : N} (h : _root_.Bialgebra.IsPrimitiveElem k (z ^ p)) :
    _root_.Bialgebra.IsPrimitiveElem k z := by
  rw [_root_.Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul]
  refine powRingHom_injective (p := p) (natCast_eq_zero k _) ?_
  rw [map_add, powRingHom_apply, powRingHom_apply, powRingHom_apply, ← Bialgebra.comul_pow,
    h.comul_eq_tmul_add_tmul, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    one_pow]

/-- If `f' ^ p` agrees on `N` with a function of weight `ψ ^ p`, then `f'` has weight `ψ`. It
suffices to compare `p`-th powers at the universal pair of points, whose value algebra is reduced.
-/
private theorem HasWeight.of_pow [IsReduced (H ⊗[k] CommHopfAlgCat.quotient H I)]
    (hχ : HasWeight I f χ) (hI : I.IsNormal) (hf : f' ^ p - f ∈ I) {ψ : GroupLike k H}
    (hψ : ψ.val ^ p = χ) : HasWeight I f' ψ := by
  intro A g n hn
  let N := CommHopfAlgCat.quotient H I
  let q : H →ₐ[k] N := (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom
  let U := CommAlgCat.of k (H ⊗[k] N)
  let gU : HopfAlgebra.points (R := k) (H := H) U := toConv Algebra.TensorProduct.includeLeft
  let nU : HopfAlgebra.points (R := k) (H := H) U :=
    toConv ((Algebra.TensorProduct.includeRight : N →ₐ[k] H ⊗[k] N).comp q)
  have hnU : nU ∈ CommHopfAlgCat.quotientPointsSubgroup H I U :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I _ _).mpr fun x hx ↦ by
      have hx : q x = 0 := (CommHopfAlgCat.mkQuotient_eq_zero_iff H I x).mpr hx
      simp [nU, hx]
  have hU : (gU * nU * gU⁻¹).ofConv f' = gU.ofConv ψ * nU.ofConv f' :=
    powRingHom_injective (p := p) (natCast_eq_zero k (H ⊗[k] N)) (by
      rw [powRingHom_apply, powRingHom_apply]
      exact (hχ.conj_pow hI hf U gU nU hnU).trans (by rw [mul_pow, ← hψ, map_pow]))
  -- The pair `(g, n)` is a specialization of the universal pair.
  let n' : N →ₐ[k] A := (CommHopfAlgCat.liftQuotientPoint H I A n
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A n).mp hn)).ofConv
  have hn' : n'.comp q = n.ofConv :=
    AlgHom.ext fun x ↦ CommHopfAlgCat.liftQuotientPoint_mk H I A n _ x
  let φ : H ⊗[k] N →ₐ[k] A := Algebra.TensorProduct.productMap g.ofConv n'
  have hφg : AlgHom.mapValue φ gU = g := by
    apply WithConv.ofConv_injective
    ext x
    simp [gU, φ, AlgHom.mapValue_apply]
  have hφn : AlgHom.mapValue φ nU = n := by
    apply WithConv.ofConv_injective
    rw [← hn']
    ext x
    simp [nU, φ, AlgHom.mapValue_apply]
  have := congrArg φ hU
  rw [map_mul] at this
  rw [← hφg, ← hφn, ← map_mul, ← map_inv, ← map_mul]
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] using this

end Root

/-- In characteristic zero, a nonzero homomorphism from an integral group to `𝔾ₐ` has nonzero
differential at the identity: a function with zero differential is algebraic over the ground field.
-/
private theorem cotangentMap_ne_zero_of_charZero [IsAlgClosed k] [CharZero k] {N : Type*}
    [CommRing N] [IsDomain N] [HopfAlgebra k N] {x : N}
    (hx : _root_.Bialgebra.IsPrimitiveElem k x) (h0 : x ≠ 0) :
    Bialgebra.cotangentMap k N x ≠ 0 := fun h ↦ by
  have hF : KaehlerDifferential.D k (FractionRing N) (algebraMap N _ x) = 0 := by
    rw [← KaehlerDifferential.map_D k k N (FractionRing N),
      (HopfAlgebra.D_eq_zero_iff_cotangentMap_eq_zero_of_isPrimitiveElem hx).mpr h, map_zero]
  exact (hx.transcendental h0) ((isAlgebraic_algebraMap_iff
    (IsFractionRing.injective N (FractionRing N))).mp (D_eq_zero_iff_isAlgebraic.mp hF))

/-- If a nonzero homomorphism `N → 𝔾ₐ` of some weight has zero differential, then it is a `p`-th
power of another one, where `p` is the characteristic. -/
private theorem HasWeight.exists_pow_eq_of_cotangentMap_eq_zero [IsAlgClosed k]
    [Algebra.FiniteType k H] [IsReduced H] {I : HopfIdeal k H}
    [IsReduced (CommHopfAlgCat.quotient H I)]
    [ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient H I))] (hI : I.IsNormal)
    {f : H} {χ : GroupLike k H} (hχ : HasWeight I f χ)
    (hprim : _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom f))
    (hf0 : f ∉ I) (hD : Bialgebra.cotangentMap k (CommHopfAlgCat.quotient H I)
      ((CommHopfAlgCat.mkQuotient H I).hom f) = 0) :
    ∃ (p : ℕ) (f' : H) (ψ : GroupLike k H), 2 ≤ p ∧ HasWeight I f' ψ ∧
      _root_.Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom f') ∧
      (CommHopfAlgCat.mkQuotient H I).hom f' ^ p = (CommHopfAlgCat.mkQuotient H I).hom f := by
  let N := CommHopfAlgCat.quotient H I
  have hq (x : H) := CommHopfAlgCat.mkQuotient_eq_zero_iff H I x
  have hsmH : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k H)
  have hsmN : Algebra.Smooth k N := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k N)
  have : IsDomain N := CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k N
  have : IsIntegrallyClosed N := Algebra.Smooth.isIntegrallyClosed k N
  have hred (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
      [Algebra.Smooth k A] [Algebra.Smooth k B] : IsReduced (A ⊗[k] B) :=
    have : Algebra.Smooth k (A ⊗[k] B) := Algebra.Smooth.comp k A _
    isReduced_of_smooth k _
  have := hred H H
  have := hred H N
  have := hred N N
  obtain ⟨p, hp⟩ := CharP.exists k
  obtain hp' | rfl := CharP.char_is_prime_or_zero k p
  · have : Fact p.Prime := ⟨hp'⟩
    have : CharP N p := charP_of_injective_algebraMap (algebraMap k N).injective p
    obtain ⟨z, hz⟩ := (exists_pow_eq_iff_D_eq_zero p).mpr
      ((HopfAlgebra.D_eq_zero_iff_cotangentMap_eq_zero_of_isPrimitiveElem hprim).mpr hD)
    obtain ⟨f', rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H I z
    have hf : f' ^ p - f ∈ I := (hq _).mp (by rw [map_sub, map_pow, hz, sub_self])
    obtain ⟨ψ, hψ⟩ := hχ.exists_pow_eq hI hf hf0
    exact ⟨p, f', ⟨ψ, isGroupLikeElem_of_pow_eq hψ⟩, hp'.two_le, hχ.of_pow hI hf hψ,
      isPrimitiveElem_of_pow (hz ▸ hprim), hz⟩
  · have : CharZero k := CharP.charP_to_charZero k
    exact absurd hD (cotangentMap_ne_zero_of_charZero hprim (mt (hq f).mp hf0))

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
  have : IsDomain N := CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k N
  have : IsNoetherianRing N := Algebra.FiniteType.isNoetherianRing k N
  let m : Ideal N := (augmentation k N).toIdeal
  have hmem (x : N) : x ∈ m ↔ Coalgebra.counit (R := k) x = 0 := by simp [m]
  have hm : m ≠ ⊤ := fun h ↦ one_ne_zero (α := k) <|
    (Bialgebra.counit_one (R := k) (A := N)).symm.trans
      ((hmem 1).mp (h ▸ Submodule.mem_top))
  -- If the differential vanishes, pass to a `p`-th root, which vanishes to lower order at `1`.
  have key (d : ℕ) : ∀ (f : H) (χ : GroupLike k H), _root_.Bialgebra.IsPrimitiveElem k (q f) →
      q f ∉ m ^ d → HasWeight I f χ →
      ∃ (f : H) (χ : GroupLike k H), _root_.Bialgebra.IsPrimitiveElem k (q f) ∧
        Bialgebra.cotangentMap k N (q f) ≠ 0 ∧ HasWeight I f χ := by
    induction d with
    | zero => intro f χ _ h; simp at h
    | succ d ih =>
      intro f χ hprim hf hχ
      by_cases hD : Bialgebra.cotangentMap k N (q f) = 0
      swap
      · exact ⟨f, χ, hprim, hD, hχ⟩
      have hd : d ≠ 0 := by
        rintro rfl
        exact hf (by simpa using (hmem _).mpr hprim.counit_eq_zero)
      obtain ⟨p, f', ψ, hp, hψ, hprim', hz⟩ := hχ.exists_pow_eq_of_cotangentMap_eq_zero hI hprim
        (fun h ↦ hf ((hq f).mpr h ▸ zero_mem _)) hD
      refine ih f' ψ hprim' (fun h ↦ hf ?_) hψ
      rw [← show q f' ^ p = q f from hz]
      refine Ideal.pow_le_pow_right (m := d + 1) (n := d * p) ?_ ?_
      · nlinarith [Nat.pos_of_ne_zero hd]
      · rw [pow_mul]
        exact Ideal.pow_mem_pow h p
  obtain ⟨f, χ, hprim, hf, hχ⟩ := exists_isPrimitiveElem_conj_eq hI hU hne
  obtain ⟨d, hd⟩ : ∃ d, q f ∉ m ^ d := by
    by_contra! h
    have : q f ∈ (⨅ i : ℕ, m ^ i) := by simpa [Ideal.mem_iInf] using h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain m hm] at this
    exact hf ((hq f).mp this)
  exact key d f χ hprim hd hχ

end TauCeti.HopfIdeal
