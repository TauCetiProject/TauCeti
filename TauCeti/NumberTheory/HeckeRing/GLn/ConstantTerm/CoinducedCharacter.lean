/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.CoinducedCharacter
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Function.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.HeckeFunction
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic
import TauCeti.RingTheory.OrderOfVanishing.Basic

/-!
# Spherical characters and spherical functions of `GL_m` in terms of constant terms

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`, let `U` be the
image of `GL_m(R)` in `GL_m(K)`, and let `σ` be a representation of the upper triangular group on
its coefficient ring `A` which is trivial on the matrices in `U`. The algebra of Hecke functions
acts on the `U`-fixed line of the coinduction of `σ` by a character
(`Representation.coindHeckeCharacter`), given by a sum over `GL_m(K) ⧸ U`. By the Iwasawa
decomposition every coset is `ϖ ^ a * u * U` for a unique `a : m → ℤ` and `u` in `N(K) ⧸ N(R)`, with
`N` the upper unitriangular group. As `σ` is trivial on `N(K)`, the character is

`f ↦ ∑ S_f(a) * σ (ϖ ^ a)`, over `a : m → ℤ`,

where `S_f(a)` are the constant terms of `f` (`HeckeRing.GLn.constantTerm`). So the Weyl invariance
of the constant terms says that the character does not change when the parameters `t_i` of `σ` are
permuted. The spherical function of the coinduction then does not change either. Its value at `g` is
the mean of the values `σ (ϖ ^ a)`, weighted by the constant terms of the indicator function of
`U g U`.

## Main results

* `HeckeRing.GLn.bijective_mk_diagGL_zpow_mul_out`: the cosets of `U` in Iwasawa coordinates.
* `HeckeRing.GLn.natCast_relIndex_eq_finsum_constantTerm`: the number of left cosets of `U` in
  `U g U` is the sum of the constant terms of its indicator function.
* `Representation.coindHeckeCharacter_eq_finsum_constantTerm`: the formula for the character.
* `Representation.coindHeckeCharacter_eq_of_comp_perm` and
  `Representation.coindHeckeCharacter_eq_of_comp_perm_of_sq`: its Weyl invariance, in a form without
  square roots of the residue cardinality and in the normalized form.
* `Representation.exists_apply_diagonalHom_zpow_eq`: representations `σ` with any prescribed
  parameters exist.
* `Representation.sphericalFunction_coindHeckeCharacter`: the formula for the spherical function.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over p-adic fields*,
  Publ. Math. IHÉS 18 (1963).
* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §4.
-/

public section

open Matrix TauCeti Subgroup.HeckeFunctionAlgebra HeckeRing.GLn IsLocalRing
open scoped Pointwise

variable {R K m A : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Fintype m] [LinearOrder m] {ϖ : R} {π : Kˣ}

namespace HeckeRing.GLn

/-- **The cosets of `GL_m(R)` in `GL_m(K)`, by the Iwasawa decomposition.** For a uniformizer `ϖ`,
every left coset of `GL_m(R)` contains `ϖ ^ a * u` for exactly one `a : m → ℤ` and one coset `u` of
`N(R)` in the upper unitriangular group `N(K)`. -/
theorem bijective_mk_diagGL_zpow_mul_out (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    Function.Bijective fun p : (m → ℤ) × (upperUnitriangularGroup m K ⧸
        (integralGL R K m).subgroupOf (upperUnitriangularGroup m K)) ↦
      ((GeneralLinearGroup.diagonal (fun i ↦ π ^ p.1 i) * (p.2.out : GL m K) : GL m K) :
        GL m K ⧸ integralGL R K m) := by
  refine ⟨fun ⟨a, u⟩ ⟨b, v⟩ h ↦ ?_, fun q ↦ ?_⟩
  · have h := QuotientGroup.eq.1 h
    obtain rfl : a = b := eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL hϖ.not_isUnit hπ
      u.out.property v.out.property h
    refine Prod.ext rfl ?_
    rw [← u.out_eq', ← v.out_eq']
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
    simpa [mul_assoc] using h
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, hu, a, k, hk, rfl⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hπ g
    set d := GeneralLinearGroup.diagonal fun i ↦ π ^ a i
    let v : upperUnitriangularGroup m K := ⟨d⁻¹ * u * d, (Subgroup.mem_normalizer_iff''.1
      (UpperUnitriangularGroup.diagGL_mem_normalizer _) u).1 hu⟩
    obtain ⟨⟨n, hn⟩, hv⟩ := QuotientGroup.mk_out_eq_mul
      ((integralGL R K m).subgroupOf (upperUnitriangularGroup m K)) v
    refine ⟨(a, v), QuotientGroup.eq.2 ?_⟩
    have hv : (((v : _ ⧸ (integralGL R K m).subgroupOf _).out : upperUnitriangularGroup m K) :
        GL m K) = d⁻¹ * u * d * n := by simp [hv, v]
    rw [hv, show (d * (d⁻¹ * u * d * n))⁻¹ * (u * d * k) = (n : GL m K)⁻¹ * k by group]
    exact mul_mem (inv_mem (Subgroup.mem_subgroupOf.1 hn)) hk

variable [CommSemiring A]

/-- **Integration in Iwasawa coordinates.** Let `w` be a function on `GL_m(K)` whose value at
`ϖ ^ a * u * k` is `c a`, for `u` upper unitriangular and `k` in `GL_m(R)`. The sum of `f * w` over
the left cosets of `GL_m(R)` is the sum of the constant terms of `f` times `c`. -/
theorem finsum_mul_eq_finsum_constantTerm_mul (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (f : (integralGL R K m).HeckeFunctionAlgebra A) {w : GL m K → A} {c : (m → ℤ) → A}
    (hw : ∀ a, ∀ u ∈ upperUnitriangularGroup m K, ∀ k ∈ integralGL R K m,
      w (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u * k) = c a) :
    ∑ᶠ q : GL m K ⧸ integralGL R K m, f q.out * w q.out =
      ∑ᶠ a : m → ℤ, constantTerm π f a * c a := by
  have hbij := bijective_mk_diagGL_zpow_mul_out (m := m) hϖ hπ
  have hfin : (Function.support fun q : GL m K ⧸ integralGL R K m ↦ f q.out * w q.out).Finite :=
    f.isHeckeFunction.finite_support.subset fun q hq ↦ left_ne_zero_of_mul hq
  rw [← finsum_comp _ hbij, finsum_curry _ (hfin.preimage hbij.injective.injOn)]
  refine finsum_congr fun a ↦ ?_
  rw [constantTerm_apply, finsum_mul' _ _ (f.finite_support_apply_mul_out _ _)]
  refine finsum_congr fun u ↦ ?_
  obtain ⟨⟨k, hk⟩, hq⟩ := QuotientGroup.mk_out_eq_mul (integralGL R K m)
    (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u.out : GL m K))
  dsimp only
  rw [hq, hw a _ u.out.property k hk, f.isHeckeFunction.mul_right _ hk]

/-- The sum of a Hecke function over the left cosets of `GL_m(R)` is the sum of its constant
terms. -/
theorem finsum_apply_out_eq_finsum_constantTerm (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (f : (integralGL R K m).HeckeFunctionAlgebra A) :
    ∑ᶠ q : GL m K ⧸ integralGL R K m, f q.out = ∑ᶠ a : m → ℤ, constantTerm π f a := by
  simpa using finsum_mul_eq_finsum_constantTerm_mul hϖ hπ f (w := 1) (c := 1) (by simp)

/-- **The number of left cosets in a double coset.** The index `[U : U ∩ g U g⁻¹]`, for
`U = GL_m(R)`, is the sum of the constant terms of the indicator function of `U g U`. -/
theorem natCast_relIndex_eq_finsum_constantTerm (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (g : GL m K) [(ConjAct.toConjAct g • integralGL R K m).IsFiniteRelIndex (integralGL R K m)] :
    ((ConjAct.toConjAct g • integralGL R K m).relIndex (integralGL R K m) : A) =
      ∑ᶠ a : m → ℤ, constantTerm π (indicatorDoubleCoset (integralGL R K m) A g) a := by
  rw [← finsum_indicatorDoubleCoset_out, finsum_apply_out_eq_finsum_constantTerm hϖ hπ]

/-- A homomorphism from the upper triangular group over the total fraction ring of `R` to a monoid
is trivial on all unitriangular matrices if it is trivial on the matrices in the image of
`GL_m(R)`. -/
theorem map_eq_one_of_mem_upperUnitriangularGroup {R K M : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [IsFractionRing R K] [Monoid M] {φ : upperTriangularGroup m K →* M}
    (hφ : ∀ b : upperTriangularGroup m K, (b : GL m K) ∈ integralGL R K m → φ b = 1)
    {b : upperTriangularGroup m K} (hb : (b : GL m K) ∈ upperUnitriangularGroup m K) :
    φ b = 1 := by
  obtain ⟨t, ht⟩ := exists_diagGL_mul_mul_inv_mem_integralGL (R := R) hb
  let d := UpperTriangularGroup.diagonalHom (R := K) t
  have h : d * b * d⁻¹ ∈ φ.ker := hφ _ (by simpa [d] using ht)
  simpa [mul_assoc] using φ.normal_ker.conj_mem _ h d⁻¹

end HeckeRing.GLn

namespace Representation

section CommSemiring

variable [CommSemiring A] (σ : Representation A (upperTriangularGroup m K) A)
  (hBK : ∀ g : GL m K, ∃ b ∈ upperTriangularGroup m K, ∃ k ∈ integralGL R K m, g = b * k)
  (hσ : ∀ b : upperTriangularGroup m K, (b : GL m K) ∈ integralGL R K m → σ b = 1)

/-- **The spherical character of a principal series of `GL_m` in terms of constant terms.** A Hecke
function `f` with constant terms `S_f(a)` acts on the spherical line of the coinduction of `σ` by
the scalar `∑ S_f(a) * σ (ϖ ^ a)`, summed over `a : m → ℤ`. -/
theorem coindHeckeCharacter_eq_finsum_constantTerm (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (f : (integralGL R K m).HeckeFunctionAlgebra A) :
    σ.coindHeckeCharacter hBK hσ f = ∑ᶠ a : m → ℤ,
      constantTerm π f a * σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 := by
  rw [coindHeckeCharacter_eq_finsum]
  refine finsum_mul_eq_finsum_constantTerm_mul hϖ hπ f fun a u hu k hk ↦ ?_
  let b : upperTriangularGroup m K := UpperTriangularGroup.diagonalHom (fun i ↦ π ^ a i) *
    ⟨u, UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu⟩
  have hb := σ.coindSphericalEquiv_symm_apply_mul hBK hσ 1 b hk
  rw [map_mul, map_eq_one_of_mem_upperUnitriangularGroup hσ (b := ⟨u, _⟩) hu, mul_one] at hb
  rw [← hb]
  simp [b]

variable {σ} {σ' : Representation A (upperTriangularGroup m K) A}
  {hσ' : ∀ b : upperTriangularGroup m K, (b : GL m K) ∈ integralGL R K m → σ' b = 1}

/-- The invariance for an arbitrary twist `δ` for which the constant terms are invariant. -/
private theorem coindHeckeCharacter_eq_of_twist (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (τ : Equiv.Perm m) (t : m → Aˣ) (δ : (m → ℤ) → Aˣ)
    (hδ : ∀ (f : (integralGL R K m).HeckeFunctionAlgebra A) (a : m → ℤ),
      (δ (fun i ↦ a (τ.symm i)) : A) * constantTerm π f (fun i ↦ a (τ.symm i)) =
        δ a * constantTerm π f a)
    (h : ∀ a : m → ℤ, σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (δ a * ∏ i, t i ^ a i : Aˣ))
    (h' : ∀ a : m → ℤ, σ' (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (δ a * ∏ i, t (τ i) ^ a i : Aˣ)) :
    σ.coindHeckeCharacter hBK hσ = σ'.coindHeckeCharacter hBK hσ' := by
  refine AlgHom.ext fun f ↦ ?_
  rw [σ.coindHeckeCharacter_eq_finsum_constantTerm hBK hσ hϖ hπ,
    σ'.coindHeckeCharacter_eq_finsum_constantTerm hBK hσ' hϖ hπ,
    ← finsum_comp_equiv (τ.arrowCongr (_root_.Equiv.refl ℤ))]
  refine finsum_congr fun a ↦ ?_
  have ha : τ.arrowCongr (_root_.Equiv.refl ℤ) a = fun i ↦ a (τ.symm i) := by ext; simp
  have ht : ∏ i, t (τ i) ^ a i = ∏ i, t i ^ a (τ.symm i) := by
    simpa using Equiv.prod_comp τ fun i ↦ t i ^ a (τ.symm i)
  rw [ha, h, h', ht, Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc,
    mul_comm _ (δ a : A), mul_comm _ (δ _ : A), hδ]

/-- **Weyl invariance of the spherical characters of `GL_m`.** Let the residue cardinality `q` be
a unit of the coefficients, let `σ` have the value `q ^ (-∑_{i < j} a_i) * ∏ t_i ^ a_i` at `ϖ ^ a`,
and let `σ'` have the value obtained from the permuted parameters `t ∘ τ`. Then the spherical Hecke
algebra acts by the same character on the spherical lines of the coinductions of `σ` and `σ'`. -/
theorem coindHeckeCharacter_eq_of_comp_perm (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {u : Aˣ} (hu : (u : A) = Nat.card (ResidueField R)) (τ : Equiv.Perm m) (t : m → Aˣ)
    (h : ∀ a : m → ℤ, σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (u ^ (-∑ p : m × m with p.1 < p.2, a p.1) * ∏ i, t i ^ a i : Aˣ))
    (h' : ∀ a : m → ℤ, σ' (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (u ^ (-∑ p : m × m with p.1 < p.2, a p.1) * ∏ i, t (τ i) ^ a i : Aˣ)) :
    σ.coindHeckeCharacter hBK hσ = σ'.coindHeckeCharacter hBK hσ' :=
  coindHeckeCharacter_eq_of_twist hBK hσ hϖ hπ τ t
    (fun a ↦ u ^ (-∑ p : m × m with p.1 < p.2, a p.1))
    (fun f a ↦ by simpa only [constantTerm_apply] using
      zpow_mul_finsum_apply_diagonal_comp_perm f hϖ hπ hu a τ.symm) h h'

/-- **Weyl invariance of the spherical characters of `GL_m`, in the normalized form.** Let `s` be a
unit of the coefficients whose square is the residue cardinality. Let `σ` have the value
`s ^ (-∑_{i < j} (a_i - a_j)) * ∏ t_i ^ a_i` at `ϖ ^ a`, the first factor being the square root of
the modulus character, and let `σ'` have the value obtained from the permuted parameters `t ∘ τ`.
Then the spherical Hecke algebra acts by the same character on the spherical lines of the
coinductions of `σ` and `σ'`. -/
theorem coindHeckeCharacter_eq_of_comp_perm_of_sq (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {s : Aˣ} (hs : (s : A) ^ 2 = Nat.card (ResidueField R))
    (τ : Equiv.Perm m) (t : m → Aˣ)
    (h : ∀ a : m → ℤ, σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)) * ∏ i, t i ^ a i : Aˣ))
    (h' : ∀ a : m → ℤ, σ' (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)) * ∏ i, t (τ i) ^ a i : Aˣ)) :
    σ.coindHeckeCharacter hBK hσ = σ'.coindHeckeCharacter hBK hσ' :=
  coindHeckeCharacter_eq_of_twist hBK hσ hϖ hπ τ t
    (fun a ↦ s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)))
    (fun f a ↦ by simpa only [constantTerm_apply] using
      zpow_mul_finsum_apply_diagonal_comp_perm_of_sq f hϖ hπ hs a τ.symm) h h'

variable (m) in
/-- **Unramified characters of the upper triangular group.** Every character `ψ` of `ℤ ^ m` is the
function `a ↦ σ (ϖ ^ a)` for a representation `σ` of the upper triangular group on the coefficient
ring which is trivial on the integral matrices. -/
theorem exists_apply_diagonalHom_zpow_eq (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (ψ : Multiplicative (m → ℤ) →* Aˣ) :
    ∃ σ : Representation A (upperTriangularGroup m K) A,
      (∀ b : upperTriangularGroup m K, (b : GL m K) ∈ integralGL R K m → σ b = 1) ∧
        ∀ a : m → ℤ, σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 = ψ (.ofAdd a) := by
  let L : (m → Kˣ) →* Multiplicative (m → ℤ) :=
    { toFun x := .ofAdd fun i ↦ WithZero.log (Ring.ordFrac R (x i : K))
      map_one' := congrArg Multiplicative.ofAdd (funext fun i ↦ by simp)
      map_mul' x y := by
        rw [← ofAdd_add]
        congr 1
        funext i
        simp [WithZero.log_mul] }
  refine ⟨ofLinearCharacter (ψ.comp (L.comp UpperTriangularGroup.diag)), fun b hb ↦ ?_, fun a ↦ ?_⟩
  · refine (ofLinearCharacter_apply_eq_one_iff _).2 ?_
    have hL : L (UpperTriangularGroup.diag b) = 1 := by
      refine congrArg Multiplicative.ofAdd (funext fun i ↦ ?_)
      -- the diagonal entries of `b` and of `b⁻¹` are inverse to each other and lie in `R`
      have hinv := inv_mem hb
      obtain ⟨g, hg⟩ := hb
      obtain ⟨g', hg'⟩ : ((b⁻¹ : upperTriangularGroup m K) : GL m K) ∈ integralGL R K m := hinv
      have hi : algebraMap R K (g i i) = UpperTriangularGroup.diag b i := by
        rw [UpperTriangularGroup.diag_apply_val, ← hg, GeneralLinearGroup.map_apply]
      have hi' : algebraMap R K (g' i i) = ((UpperTriangularGroup.diag b i)⁻¹ : Kˣ) := by
        rw [← Pi.inv_apply, ← map_inv, UpperTriangularGroup.diag_apply_val, ← hg',
          GeneralLinearGroup.map_apply]
      have hu : IsUnit (g i i) := .of_mul_eq_one (g' i i) <|
        FaithfulSMul.algebraMap_injective R K <| by rw [map_mul, hi, hi', Units.mul_inv, map_one]
      rw [← hi, Ring.ordFrac_of_isUnit hu, WithZero.log_one, Pi.zero_apply]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hL, map_one]
  · have hL : L (fun i ↦ π ^ a i) = .ofAdd a := by
      refine congrArg Multiplicative.ofAdd (funext fun i ↦ ?_)
      rw [Units.val_zpow_eq_zpow_val, ← hπ, Ring.log_ordFrac_zpow_of_prime hϖ.prime]
    simp [hL]

end CommSemiring

/-- **The spherical function of a principal series of `GL_m` in terms of constant terms.** Write
`S(a)` for the constant terms of the indicator function of `U g U`, where `U = GL_m(R)`. The value
at `g` of the spherical function of the coinduction of `σ` is the mean of the values `σ (ϖ ^ a)`,
with weights `S(a)`. -/
theorem sphericalFunction_coindHeckeCharacter [Semifield A]
    [FiniteStabilizerOrbits (GL m K) (GL m K ⧸ integralGL R K m)]
    (σ : Representation A (upperTriangularGroup m K) A)
    (hBK : ∀ g : GL m K, ∃ b ∈ upperTriangularGroup m K, ∃ k ∈ integralGL R K m, g = b * k)
    (hσ : ∀ b : upperTriangularGroup m K, (b : GL m K) ∈ integralGL R K m → σ b = 1)
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (g : GL m K) :
    Subgroup.HeckeFunctionAlgebra.sphericalFunction (σ.coindHeckeCharacter hBK hσ) g =
      (∑ᶠ a, constantTerm π (indicatorDoubleCoset (integralGL R K m) A g) a)⁻¹ *
        ∑ᶠ a, constantTerm π (indicatorDoubleCoset (integralGL R K m) A g) a *
          σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 := by
  rw [Subgroup.HeckeFunctionAlgebra.sphericalFunction_apply,
    natCast_relIndex_eq_finsum_constantTerm hϖ hπ,
    σ.coindHeckeCharacter_eq_finsum_constantTerm hBK hσ hϖ hπ]

end Representation
