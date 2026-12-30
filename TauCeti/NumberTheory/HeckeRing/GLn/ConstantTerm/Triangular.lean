/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Composition
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.SubgroupOf
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Triangularity of the constant terms of spherical functions on `GL_n`

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`, let `N(K)` be the
group of upper unitriangular matrices, and let `f` be a spherical function: a function on
`GL_n(K)`, bi-invariant under `GL_n(R)` and supported on finitely many cosets. Its *constant term*
at `a : Fin n → ℤ` is the finite sum

`∑ f (ϖ ^ a * u)`, over `u` in `N(K) ⧸ N(R)`.

These are the coefficients of the unnormalized Satake transform of `f`, an element of the group
algebra of `ℤ ^ n`. No power of the residue cardinality enters the definition, so the coefficients
of `f` may lie in any commutative semiring `A`.

The Cartan decomposition says that `f` is determined by its values `f (ϖ ^ b)` at the *monotone*
exponents `b`, and that these values are arbitrary when the residue field is finite. The matrix
from values to constant terms is triangular for the majorization order: the constant term at `a`
only involves the values `f (ϖ ^ b)` with `a` majorized by `b`. For monotone `a` the coefficient of
`f (ϖ ^ a)` is moreover exactly `1`, since `ϖ ^ a * u` lies in `GL_n(R) ϖ ^ a GL_n(R)` only for the
trivial coset `u`. Hence the constant terms at monotone exponents alone determine `f`, and they
identify the spherical Hecke algebra, as an `A`-module, with the finitely supported functions on
monotone exponents. The residue cardinality need not be invertible in `A`.

The restriction to monotone exponents matters for the second statement. For `n = 2` and a residue
field with `q` elements, the constant terms of the indicator function of
`GL_2(R) diag(ϖ, 1) GL_2(R)` are `1` at the monotone exponent `(0, 1)` and `q` at `(1, 0)`.

## Main definitions

* `HeckeRing.GLn.constantTerm`: the constant terms of a spherical function, as a linear map.
* `HeckeRing.GLn.constantTermMonotoneEquiv`: over a commutative ring, and for a discrete valuation
  ring with finite quotients, the constant terms at monotone exponents give a linear equivalence
  from the spherical Hecke algebra to the finitely supported functions on monotone exponents.

## Main results

* `HeckeRing.GLn.exists_monotone_of_constantTerm_ne_zero`: a nonzero constant term at `a` comes from
  a nonzero value at some monotone `b` majorizing `a`.
* `HeckeRing.GLn.finite_support_constantTerm`: only finitely many constant terms are nonzero. Here
  `R` may be any commutative ring and `ϖ` any element that is not a unit.
* `HeckeRing.GLn.constantTerm_eq_apply`: the constant term at `a` is `f (ϖ ^ a)` if `f` vanishes at
  the monotone exponents other than `a` which majorize `a`.
* `HeckeRing.GLn.eq_of_constantTerm_eq`: a spherical function is determined by its constant terms at
  monotone exponents, over any commutative semiring with cancellative addition.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* P. Cartier, *Representations of `p`-adic groups: a survey*, Proc. Sympos. Pure Math. 33 (1979),
  part 1, §4.2, for the triangularity argument.
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §7.2, for the unnormalized transform.
-/

public section

open Matrix TauCeti Subgroup.HeckeFunctionAlgebra
open scoped Pointwise

namespace HeckeRing.GLn

section Defs

variable {R K m A : Type*} [CommRing R] [CommRing K] [Algebra R K] [Fintype m] [LinearOrder m]
  [CommSemiring A]

local notation "N₀" => Subgroup.subgroupOf (integralGL R K m) (upperUnitriangularGroup m K)

private theorem finite_support_apply_mul_out (f : (integralGL R K m).HeckeFunctionAlgebra A)
    (g : GL m K) :
    (Function.support fun u : upperUnitriangularGroup m K ⧸ N₀ ↦
      f (g * (u.out : GL m K))).Finite := by
  refine ((QuotientGroup.finite_support_comp_inv_mul (fun x k hk ↦ f.isHeckeFunction.mul_right x hk)
    f.isHeckeFunction.finite_support g⁻¹).preimage
    (Subgroup.quotientSubgroupOfToQuotient_injective _ _).injOn).subset fun u hu ↦ ?_
  have h := QuotientGroup.apply_out_mk (H := integralGL R K m) (f := fun x ↦ f (g * x))
    (fun x k hk ↦ by rw [← mul_assoc, f.isHeckeFunction.mul_right _ hk]) (u.out : GL m K)
  rw [Set.mem_preimage, Function.mem_support, inv_inv]
  rw [← QuotientGroup.out_eq' u, Subgroup.quotientSubgroupOfToQuotient_apply_mk, h]
  exact hu

/-- The constant terms of a spherical function `f` along the upper unitriangular group `N(K)`: the
value at `a` is the sum of `f (π ^ a * u)` over `u` in `N(K) ⧸ N(R)`, a sum with finitely many
nonzero terms. For a uniformizer `π` these are the coefficients of the unnormalized Satake
transform of `f`. -/
noncomputable def constantTerm (π : Kˣ) :
    (integralGL R K m).HeckeFunctionAlgebra A →ₗ[A] (m → ℤ) → A where
  toFun f a := ∑ᶠ u : upperUnitriangularGroup m K ⧸ N₀,
    f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u.out : GL m K))
  map_add' f f' := funext fun _ ↦
    finsum_add_distrib (finite_support_apply_mul_out f _) (finite_support_apply_mul_out f' _)
  map_smul' c f := funext fun _ ↦ (smul_finsum' c (finite_support_apply_mul_out f _)).symm

/-- The defining sum of the constant term at `a`. -/
theorem constantTerm_apply (π : Kˣ) (f : (integralGL R K m).HeckeFunctionAlgebra A) (a : m → ℤ) :
    constantTerm π f a = ∑ᶠ u : upperUnitriangularGroup m K ⧸ N₀,
      f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u.out : GL m K)) :=
  (rfl)

/-- No power of a non-unit `ϖ` other than `ϖ ^ 0` is a unit. -/
private theorem eq_zero_of_zpow_eq_unitsMap [FaithfulSMul R K] {ϖ : R} {π : Kˣ} (hϖ : ¬IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) {k : ℤ} {v : Rˣ} (h : π ^ k = Units.map (algebraMap R K) v) :
    k = 0 := by
  have key (w : Rˣ) (hw : π ^ k.natAbs = Units.map (algebraMap R K) w) : k = 0 := by
    have hpow : ϖ ^ k.natAbs = w := FaithfulSMul.algebraMap_injective R K <| by
      simpa [hπ] using congrArg Units.val hw
    by_contra hk
    exact hϖ ((isUnit_pow_iff (Int.natAbs_ne_zero.2 hk)).1 (hpow ▸ w.isUnit))
  obtain hk | hk := Int.natAbs_eq k
  · exact key v (by rw [← h, ← zpow_natCast, ← hk])
  · exact key v⁻¹ (by rw [map_inv, ← h, ← zpow_natCast, ← _root_.zpow_neg, neg_eq_iff_eq_neg.2 hk])

/-- The exponent `a` is determined by the coset of `π ^ a * u` modulo `GL_m(R)`, for `u` upper
unitriangular: an integral upper triangular matrix has units on the diagonal. -/
private theorem eq_of_inv_mul_mem_integralGL [FaithfulSMul R K] {ϖ : R} {π : Kˣ} (hϖ : ¬IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) {a b : m → ℤ} {u u' : upperUnitriangularGroup m K}
    (h : (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u : GL m K))⁻¹ *
      (GeneralLinearGroup.diagonal (fun i ↦ π ^ b i) * (u' : GL m K)) ∈ integralGL R K m) :
    a = b := by
  let x (c : m → ℤ) (w : upperUnitriangularGroup m K) : upperTriangularGroup m K :=
    UpperTriangularGroup.diagonalHom (fun i ↦ π ^ c i) *
      ⟨w, UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup w.property⟩
  have hx (c w) : UpperTriangularGroup.diag (x c w) = fun i ↦ π ^ c i := by
    rw [map_mul, UpperTriangularGroup.diag_diagonalHom,
      UpperTriangularGroup.diag_eq_one_iff.2 w.property, mul_one]
  obtain ⟨g, hg⟩ := h
  replace hg : GeneralLinearGroup.map (algebraMap R K) g =
      ((x a u)⁻¹ * x b u' : upperTriangularGroup m K) := by simpa [x] using hg
  have hgtri : g ∈ upperTriangularGroup m R := UpperTriangularGroup.mem_iff.2 fun i j hij ↦
    FaithfulSMul.algebraMap_injective R K <| by
      rw [← GeneralLinearGroup.map_apply, hg, map_zero]
      exact UpperTriangularGroup.isUpperTriangular _ hij
  have hmap : UpperTriangularGroup.map (algebraMap R K) ⟨g, hgtri⟩ = (x a u)⁻¹ * x b u' :=
    Subtype.ext ((UpperTriangularGroup.coe_map _ _).trans hg)
  funext i
  refine (sub_eq_zero.1 (eq_zero_of_zpow_eq_unitsMap (k := b i - a i)
    (v := UpperTriangularGroup.diag ⟨g, hgtri⟩ i) hϖ hπ ?_)).symm
  have hdiag := congrFun (congrArg UpperTriangularGroup.diag hmap) i
  rw [map_mul, map_inv, hx, hx, Pi.mul_apply, Pi.inv_apply, ← _root_.zpow_neg, ← _root_.zpow_add,
    neg_add_eq_sub] at hdiag
  rw [← hdiag]
  ext
  simp

/-- Only finitely many exponents `a` are such that `f` is nonzero somewhere on `π ^ a N(K)`. -/
private theorem finite_setOf_exists_apply_ne_zero [FaithfulSMul R K] {ϖ : R} {π : Kˣ}
    (hϖ : ¬IsUnit ϖ) (hπ : algebraMap R K ϖ = π) (f : (integralGL R K m).HeckeFunctionAlgebra A) :
    {a : m → ℤ | ∃ u : upperUnitriangularGroup m K,
      f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u : GL m K)) ≠ 0}.Finite := by
  choose! u hu using fun a (ha : a ∈ {a : m → ℤ | ∃ u : upperUnitriangularGroup m K,
    f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u : GL m K)) ≠ 0}) ↦ ha
  refine Set.Finite.of_finite_image (f := fun a ↦
    ((GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u a : GL m K) : GL m K) :
      GL m K ⧸ integralGL R K m)) (f.isHeckeFunction.finite_support.subset ?_)
    fun a _ b _ hab ↦ eq_of_inv_mul_mem_integralGL hϖ hπ (QuotientGroup.eq.1 hab)
  rintro _ ⟨a, ha, rfl⟩
  exact (QuotientGroup.apply_out_mk (fun _ _ hk ↦ f.isHeckeFunction.mul_right _ hk) _).trans_ne
    (hu a ha)

/-- A spherical function is nonzero at `ϖ ^ a` for only finitely many `a`. -/
theorem finite_setOf_apply_diagonal_ne_zero [FaithfulSMul R K] {ϖ : R} {π : Kˣ}
    (hϖ : ¬IsUnit ϖ) (hπ : algebraMap R K ϖ = π) (f : (integralGL R K m).HeckeFunctionAlgebra A) :
    {a : m → ℤ | f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) ≠ 0}.Finite :=
  (finite_setOf_exists_apply_ne_zero hϖ hπ f).subset fun _ ha ↦ ⟨1, by simpa using ha⟩

/-- Only finitely many constant terms of a spherical function are nonzero. -/
theorem finite_support_constantTerm [FaithfulSMul R K] {ϖ : R} {π : Kˣ} (hϖ : ¬IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) (f : (integralGL R K m).HeckeFunctionAlgebra A) :
    (Function.support (constantTerm π f)).Finite :=
  (finite_setOf_exists_apply_ne_zero hϖ hπ f).subset fun a ha ↦ by
    rw [Function.mem_support, constantTerm_apply] at ha
    obtain ⟨u, hu⟩ : ∃ u, _ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero ha)
    exact ⟨u.out, hu⟩

end Defs

variable {R K A : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ} [CommSemiring A] {ϖ : R} {π : Kˣ}

/-- **Cartan decomposition**: a spherical function takes the same value at `g` as at the diagonal
matrix of the Cartan exponents of `g`. -/
theorem apply_eq_apply_diagonal_cartanExponents (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A) (g : GL (Fin n) K) :
    f g = f (GeneralLinearGroup.diagonal fun i ↦ π ^ g.cartanExponents R i) := by
  obtain ⟨x, y, hg⟩ := g.exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ
  conv_lhs =>
    rw [hg, f.isHeckeFunction.mul_right _ ⟨y, rfl⟩, f.isHeckeFunction.mul_left _ ⟨x, rfl⟩]

/-- A spherical function is determined by its values at the diagonal matrices `ϖ ^ a` with `a`
monotone. -/
theorem eq_of_apply_diagonal_eq (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f f' : (integralGL R K (Fin n)).HeckeFunctionAlgebra A}
    (h : ∀ a : Fin n → ℤ, Monotone a → f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) =
      f' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)) : f = f' :=
  DFunLike.ext _ _ fun g ↦ by
    rw [apply_eq_apply_diagonal_cartanExponents hϖ hπ f,
      apply_eq_apply_diagonal_cartanExponents hϖ hπ f',
      h _ (GeneralLinearGroup.monotone_cartanExponents g)]

/-- If the constant term of `f` at `a` is nonzero, then `f` is nonzero at `ϖ ^ b` for some monotone
`b` majorizing `a`. -/
theorem exists_monotone_of_constantTerm_ne_zero (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A} {a : Fin n → ℤ}
    (h : constantTerm π f a ≠ 0) :
    ∃ b, Monotone b ∧ Majorizes a b ∧
      f (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) ≠ 0 := by
  rw [constantTerm_apply] at h
  obtain ⟨u, hu⟩ : ∃ u, _ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  rw [apply_eq_apply_diagonal_cartanExponents hϖ hπ] at hu
  exact ⟨_, GeneralLinearGroup.monotone_cartanExponents _,
    GeneralLinearGroup.majorizes_cartanExponents_diagonal_zpow_mul hϖ hπ a u.out.property, hu⟩

/-- **Unitriangularity.** If two spherical functions agree at `ϖ ^ b` for every monotone `b ≠ a`
majorizing the exponent `a`, then their constant terms at `a` differ by exactly as much as
their values at `ϖ ^ a`. The statement is additive, to make sense over a semiring. -/
theorem constantTerm_add_apply_eq (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f f' : (integralGL R K (Fin n)).HeckeFunctionAlgebra A} {a : Fin n → ℤ}
    (h : ∀ b, Monotone b → Majorizes a b → b ≠ a →
      f (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) =
        f' (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)) :
    constantTerm π f a + f' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) =
      constantTerm π f' a + f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) := by
  -- Split off the trivial coset, where a spherical function takes its value at `ϖ ^ a`.
  have hone (F : (integralGL R K (Fin n)).HeckeFunctionAlgebra A) := add_finsum_cond_ne
    (QuotientGroup.mk 1)
    (finite_support_apply_mul_out F (GeneralLinearGroup.diagonal fun i ↦ π ^ a i))
  have hval (F : (integralGL R K (Fin n)).HeckeFunctionAlgebra A) :=
    QuotientGroup.apply_out_mk
      (H := (integralGL R K (Fin n)).subgroupOf (upperUnitriangularGroup (Fin n) K))
      (f := fun u ↦ F (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u : GL (Fin n) K)))
      (fun u k hk ↦ by
        rw [Subgroup.coe_mul, ← mul_assoc,
          F.isHeckeFunction.mul_right _ (Subgroup.mem_subgroupOf.1 hk)]) 1
  simp only [OneMemClass.coe_one, mul_one] at hval
  rw [constantTerm_apply, constantTerm_apply, ← hone f, ← hone f', hval, hval,
    add_right_comm, add_right_comm (f' _), add_comm (f _) (f' _)]
  congr 1
  refine finsum_congr fun u ↦ finsum_congr fun hu ↦ ?_
  rw [apply_eq_apply_diagonal_cartanExponents hϖ hπ f,
    apply_eq_apply_diagonal_cartanExponents hϖ hπ f']
  have hmono := GeneralLinearGroup.monotone_cartanExponents (R := R)
    (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u.out : GL (Fin n) K))
  refine h _ hmono
    (GeneralLinearGroup.majorizes_cartanExponents_diagonal_zpow_mul hϖ hπ a u.out.property)
    fun he ↦ hu ?_
  rw [← QuotientGroup.out_eq' u]
  refine (QuotientGroup.eq.2 ?_).symm
  rw [inv_one, one_mul, Subgroup.mem_subgroupOf]
  exact (GeneralLinearGroup.cartanExponents_diagonal_zpow_mul_eq_iff hϖ hπ (he ▸ hmono)
    u.out.property).1 he

/-- If `f` vanishes at `ϖ ^ b` for every monotone `b ≠ a` majorizing the exponent `a`, then the
constant term of `f` at `a` is `f (ϖ ^ a)`. -/
theorem constantTerm_eq_apply (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A} {a : Fin n → ℤ}
    (h : ∀ b, Monotone b → Majorizes a b → b ≠ a →
      f (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) = 0) :
    constantTerm π f a = f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) := by
  have key := constantTerm_add_apply_eq (f' := 0) hϖ hπ h
  rwa [zero_apply, add_zero, map_zero, Pi.zero_apply, zero_add] at key

/-- **Injectivity of the unnormalized Satake transform.** A spherical function is determined by its
constant terms at monotone exponents. The residue field may be infinite, and its cardinality need
not be invertible in the coefficients. -/
theorem eq_of_constantTerm_eq [IsCancelAdd A] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f f' : (integralGL R K (Fin n)).HeckeFunctionAlgebra A}
    (h : ∀ a, Monotone a → constantTerm π f a = constantTerm π f' a) : f = f' := by
  refine eq_of_apply_diagonal_eq hϖ hπ ?_
  by_contra! hne
  obtain ⟨a₀, ha₀⟩ := hne
  -- Among the exponents where `f` and `f'` differ, take one that is maximal for majorization.
  let S := {a : Fin n → ℤ | Monotone a ∧ f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) ≠
    f' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)}
  have hS : S.Finite :=
    ((finite_setOf_apply_diagonal_ne_zero hϖ.not_isUnit hπ f).union
      (finite_setOf_apply_diagonal_ne_zero hϖ.not_isUnit hπ f')).subset fun a ⟨_, hfa⟩ ↦
        or_iff_not_imp_left.2 fun h0 h0' ↦ hfa ((not_not.1 h0).trans h0'.symm)
  obtain ⟨a, ⟨ha, hfa⟩, hmax⟩ := hS.exists_minimalFor (fun a k ↦ prefixSum k a) S ⟨a₀, ha₀⟩
  have key := constantTerm_add_apply_eq hϖ hπ (f := f) (f' := f') fun b hb hab hba ↦ by
    by_contra hfb
    have hle := (majorizes_iff_prefixSum_of_monotone ha hb).1 hab
    exact hba <| ((majorizes_iff_prefixSum_of_monotone hb ha).2
      ⟨hmax ⟨hb, hfb⟩ hle.1, hle.2.symm⟩).eq_of_monotone hab hb ha
  rw [h a ha] at key
  exact hfa (add_left_cancel key).symm

section Indicator

variable {b : Fin n → ℤ} [(ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) •
  integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n))]

private theorem eq_comp_sort_of_indicatorDoubleCoset_apply_diagonal_ne_zero (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {c : Fin n → ℤ} (hc : Monotone c)
    (h : indicatorDoubleCoset (integralGL R K (Fin n)) A
      (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)
      (GeneralLinearGroup.diagonal fun i ↦ π ^ c i) ≠ 0) : c = b ∘ Tuple.sort b :=
  (GeneralLinearGroup.cartanExponents_diagGL_zpow hϖ hπ hc).symm.trans <|
    GeneralLinearGroup.cartanExponents_eq_comp_sort_of_mem_doubleCoset hϖ hπ
      (support_indicatorDoubleCoset_subset _ A _ h)

/-- For monotone `b`, the constant term of the indicator function of `GL_n(R) ϖ ^ b GL_n(R)` at `b`
itself is `1`. -/
theorem constantTerm_indicatorDoubleCoset_self (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hb : Monotone b) :
    constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) A
      (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)) b = 1 := by
  have hsort : b ∘ Tuple.sort b = b := Tuple.unique_monotone (τ := 1) (Tuple.monotone_sort b) hb
  rw [constantTerm_eq_apply hϖ hπ fun c hc _ hcb ↦ by_contra fun h ↦
    hcb ((eq_comp_sort_of_indicatorDoubleCoset_apply_diagonal_ne_zero hϖ hπ hc h).trans hsort),
    coe_indicatorDoubleCoset, Set.indicator_of_mem (DoubleCoset.mem_doubleCoset_self _ _ _),
    Pi.one_apply]

/-- The constant term of the indicator function of `GL_n(R) ϖ ^ b GL_n(R)` at `a` vanishes unless
`a` is majorized by `b`. -/
theorem majorizes_of_constantTerm_indicatorDoubleCoset_ne_zero (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {a : Fin n → ℤ}
    (h : constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) A
      (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)) a ≠ 0) : Majorizes a b := by
  obtain ⟨c, hc, hac, hne⟩ := exists_monotone_of_constantTerm_ne_zero hϖ hπ h
  rwa [eq_comp_sort_of_indicatorDoubleCoset_apply_diagonal_ne_zero hϖ hπ hc hne,
    majorizes_comp_perm_right_iff] at hac

end Indicator

section Equiv

variable {A : Type*} [CommRing A]

/-- The constant terms at monotone exponents, as a finitely supported function. -/
private noncomputable def constantTermMonotone (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (integralGL R K (Fin n)).HeckeFunctionAlgebra A →ₗ[A] {a : Fin n → ℤ // Monotone a} →₀ A where
  toFun f := Finsupp.ofSupportFinite (fun a ↦ constantTerm π f a)
    ((finite_support_constantTerm hϖ.not_isUnit hπ f).preimage Subtype.val_injective.injOn)
  map_add' f f' := Finsupp.ext fun a ↦ congrFun (map_add (constantTerm π) f f') a
  map_smul' c f := Finsupp.ext fun a ↦ congrFun (map_smul (constantTerm π) c f) a

private theorem constantTermMonotone_apply (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A) (a : {a : Fin n → ℤ // Monotone a}) :
    constantTermMonotone hϖ hπ f a = constantTerm π f a :=
  congrFun Finsupp.ofSupportFinite_coe a

/-- A submodule of finitely supported functions contains `φ` if it contains the indicators of the
points where `φ` is nonzero. -/
private theorem mem_of_forall_single_one_mem {ι : Type*} {p : Submodule A (ι →₀ A)} {φ : ι →₀ A}
    (h : ∀ a, φ a ≠ 0 → Finsupp.single a 1 ∈ p) : φ ∈ p := by
  rw [← Finsupp.sum_single φ]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  rw [← Finsupp.smul_single_one]
  exact p.smul_mem _ (h a (Finsupp.mem_support_iff.1 ha))

variable [Ring.HasFiniteQuotients R]

/-- The indicator of a monotone exponent `b` is a combination of the constant terms of spherical
functions, by induction on `b`: the indicator of the double coset of `ϖ ^ b` has constant term `1`
at `b`, and its other nonzero constant terms are at exponents strictly majorized by `b`. -/
private theorem single_mem_range_constantTermMonotone (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (b : {a : Fin n → ℤ // Monotone a}) :
    Finsupp.single b 1 ∈ LinearMap.range (constantTermMonotone (A := A) hϖ hπ) := by
  induction hN : {a : Fin n → ℤ | Majorizes a b}.ncard using Nat.strong_induction_on
    generalizing b with | _ N ih
  subst hN
  have : (ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ b.val i) •
      integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n)) := by
    rw [Subgroup.toConjAct_smul_eq_mulAut_conj_smul]
    exact Subgroup.Commensurable.commensurator_eq_top_iff.1 commensurator_integralGL_eq_top _
  let e := indicatorDoubleCoset (integralGL R K (Fin n)) A
    (GeneralLinearGroup.diagonal fun i ↦ π ^ b.val i)
  let ψ := constantTermMonotone hϖ hπ e - Finsupp.single b 1
  have hψ : ψ ∈ LinearMap.range (constantTermMonotone (A := A) hϖ hπ) := by
    refine mem_of_forall_single_one_mem fun a hψa ↦ ?_
    rw [sub_apply, constantTermMonotone_apply] at hψa
    have hab : a ≠ b := by
      rintro rfl
      rw [constantTerm_indicatorDoubleCoset_self hϖ hπ a.property, Finsupp.single_eq_same,
        sub_self] at hψa
      exact hψa rfl
    rw [Finsupp.single_eq_of_ne hab, sub_zero] at hψa
    have hmaj := majorizes_of_constantTerm_indicatorDoubleCoset_ne_zero hϖ hπ hψa
    refine ih _ (Set.ncard_lt_ncard ?_ (finite_setOf_majorizes b.val)) a rfl
    exact ⟨fun c hc ↦ Majorizes.trans hc hmaj, fun hsub ↦
      hab (Subtype.ext (hmaj.eq_of_monotone (hsub (Majorizes.refl b.val)) a.property b.property))⟩
  simpa [ψ] using sub_mem (LinearMap.mem_range_self (constantTermMonotone hϖ hπ) e) hψ

private theorem constantTermMonotone_bijective (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) :
    Function.Bijective (constantTermMonotone (A := A) (n := n) hϖ hπ) := by
  refine ⟨fun f f' h ↦ eq_of_constantTerm_eq hϖ hπ fun a ha ↦ ?_, fun φ ↦ LinearMap.mem_range.1
    (mem_of_forall_single_one_mem fun a _ ↦ single_mem_range_constantTermMonotone hϖ hπ a)⟩
  simpa only [constantTermMonotone_apply] using DFunLike.congr_fun h ⟨a, ha⟩

/-- **The unnormalized Satake isomorphism for `GL_n`, on underlying modules.** Over a discrete
valuation ring with finite quotients and any commutative ring `A` of coefficients, sending a
spherical function to its constant terms at monotone exponents is an `A`-linear equivalence from
the spherical Hecke algebra to the finitely supported functions on monotone exponents. -/
noncomputable def constantTermMonotoneEquiv (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (integralGL R K (Fin n)).HeckeFunctionAlgebra A ≃ₗ[A] ({a : Fin n → ℤ // Monotone a} →₀ A) :=
  .ofBijective (constantTermMonotone hϖ hπ) (constantTermMonotone_bijective hϖ hπ)

/-- The value of `constantTermMonotoneEquiv` at `a` is the constant term at `a`. -/
@[simp]
theorem constantTermMonotoneEquiv_apply (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A) (a : {a : Fin n → ℤ // Monotone a}) :
    constantTermMonotoneEquiv hϖ hπ f a = constantTerm π f a :=
  constantTermMonotone_apply hϖ hπ f a

end Equiv

end HeckeRing.GLn
