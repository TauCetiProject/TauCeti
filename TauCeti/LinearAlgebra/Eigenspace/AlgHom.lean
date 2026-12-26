/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Eigenspaces and generalized eigenspaces of algebra endomorphisms

For an algebra endomorphism `f` of an `R`-algebra `A`, generalized eigenvalues multiply: the
product of a generalized `λ`-eigenvector and a generalized `μ`-eigenvector of `f` is a
generalized `λ * μ`-eigenvector, with the exponents adding. This is the multiplicative
counterpart of the additivity of generalized weights on tensor products of Lie modules.

It applies for instance to translation by a point on the coordinate algebra of an affine group,
where it shows that the eigenvalues of a point in all representations are controlled by its
eigenvalues on generators of the coordinate algebra.

For a scalar `a`, the eigenspaces `A^{f = aⁿ}`, `n ∈ ℕ`, form a graded family of submodules of `A`:
the product of an `aᵐ`-eigenvector and an `aⁿ`-eigenvector is an `aᵐ⁺ⁿ`-eigenvector.

## Main definitions

* `AlgHom.powEigenspace f a n`: the eigenspace `A^{f = aⁿ}`.

## Main results

* `AlgHom.mul_mem_genEigenspace`: generalized eigenvectors multiply, with exponents adding.
* `AlgHom.mul_mem_maxGenEigenspace`: the same for maximal generalized eigenspaces.
* `AlgHom.one_mem_iSup_maxGenEigenspace`, `AlgHom.mul_mem_iSup_maxGenEigenspace`: the sum of the
  generalized eigenspaces for the eigenvalues in a submonoid contains `1` and is closed under
  multiplication.
* `AlgHom.exists_pow_mem_of_isIntegralElem`: if a non-nilpotent eigenvector with nonzero eigenvalue
  is integral over a subring that lies in the sum of the generalized eigenspaces for the scalars in
  a set `S`, then a positive power of its eigenvalue lies in `S`.
* `AlgHom.isNilpotent_of_apply_eq_smul`: in a torsion-free algebra over a domain,
  an algebraic eigenvector is nilpotent if its eigenvalue has distinct natural powers.
* `AlgHom.toSubmodule_equalizer_id`: `A^{f = a⁰}` is the subalgebra of elements fixed by `f`.
* `AlgHom.gradedMonoid_powEigenspace`: `A^{f = aᵐ} · A^{f = aⁿ} ⊆ A^{f = aᵐ⁺ⁿ}`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent
  groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994),
  §10, pp. 386–387. The application to conjugation by a positive
  split element uses nilpotence on weight spaces of weight different from one.
-/

public section

namespace AlgHom

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- **Generalized eigenvectors of an algebra endomorphism multiply.** If `x` is a generalized
`a`-eigenvector of exponent `m` and `y` a generalized `b`-eigenvector of exponent `n` of the
algebra endomorphism `f`, then `x * y` is a generalized `a * b`-eigenvector of exponent
`m + n`. -/
theorem mul_mem_genEigenspace (f : A →ₐ[R] A) {a b : R} {m n : ℕ} {x y : A}
    (hx : x ∈ Module.End.genEigenspace f.toLinearMap a m)
    (hy : y ∈ Module.End.genEigenspace f.toLinearMap b n) :
    x * y ∈ Module.End.genEigenspace f.toLinearMap (a * b) (m + n) := by
  set F : Module.End R A := f.toLinearMap
  set P := F - a • 1
  set Q := F - b • 1
  set D := F - (a * b) • 1
  -- `D` acts on products by a twisted Leibniz rule.
  have hD (x y : A) : D (x * y) = P x * F y + a • (x * Q y) := by
    simp only [D, P, Q, F, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      AlgHom.toLinearMap_apply, map_mul, sub_mul, mul_sub, smul_sub, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    abel
  have hQF (n : ℕ) (y : A) : (Q ^ n) (F y) = F ((Q ^ n) y) := by
    have : Commute F Q := (Commute.refl F).sub_right (Commute.one_right F |>.smul_right b)
    exact LinearMap.congr_fun (this.pow_right n).eq.symm y
  have key (m n : ℕ) (x y : A) (hx : (P ^ m) x = 0) (hy : (Q ^ n) y = 0) :
      (D ^ (m + n)) (x * y) = 0 := by
    induction m generalizing n x y with
    | zero => simp [show x = 0 by simpa using hx]
    | succ m ihm =>
      induction n generalizing x y with
      | zero => simp [show y = 0 by simpa using hy]
      | succ n ihn =>
        rw [pow_succ, mul_apply_eq_comp] at hx
        have hy' := hy
        rw [pow_succ, mul_apply_eq_comp] at hy'
        have h₁ : (D ^ (m + (n + 1))) (P x * F y) = 0 :=
          ihm (n + 1) _ _ hx (by rw [hQF, hy, map_zero])
        have h₂ : (D ^ (m + 1 + n)) (x * Q y) = 0 :=
          ihn _ _ (by rw [pow_succ, mul_apply_eq_comp, hx]) hy'
        rw [show m + 1 + (n + 1) = m + 1 + n + 1 by omega, pow_succ, mul_apply_eq_comp, hD,
          map_add, map_smul, h₂, smul_zero, add_zero, show m + 1 + n = m + (n + 1) by omega, h₁]
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hx hy
  rw [← Nat.cast_add, Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
  exact key m n x y hx hy

/-- **Maximal generalized eigenspaces of an algebra endomorphism multiply.** The product of a
generalized `a`-eigenvector and a generalized `b`-eigenvector of the algebra endomorphism `f` is
a generalized `a * b`-eigenvector. -/
theorem mul_mem_maxGenEigenspace (f : A →ₐ[R] A) {a b : R} {x y : A}
    (hx : x ∈ Module.End.maxGenEigenspace f.toLinearMap a)
    (hy : y ∈ Module.End.maxGenEigenspace f.toLinearMap b) :
    x * y ∈ Module.End.maxGenEigenspace f.toLinearMap (a * b) := by
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
  exact Module.End.genEigenspace_le_maximal _ _ (m + n) <| f.mul_mem_genEigenspace
    (Module.End.mem_genEigenspace_nat.mpr hm) (Module.End.mem_genEigenspace_nat.mpr hn)

/-- The unit is a generalized eigenvector with eigenvalue `1` of every algebra endomorphism, so
it lies in the sum of the generalized eigenspaces for the eigenvalues in any submonoid. -/
theorem one_mem_iSup_maxGenEigenspace (f : A →ₐ[R] A) (S : Submonoid R) :
    (1 : A) ∈ ⨆ a ∈ S, Module.End.maxGenEigenspace f.toLinearMap a := by
  refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem S.one_mem ?_)
  refine Module.End.eigenspace_le_maxGenEigenspace ?_
  rw [Module.End.mem_eigenspace_iff, AlgHom.toLinearMap_apply, map_one, one_smul]

/-- The sum of the generalized eigenspaces of an algebra endomorphism for the eigenvalues in a
submonoid is closed under multiplication. -/
theorem mul_mem_iSup_maxGenEigenspace (f : A →ₐ[R] A) {S : Submonoid R} {x y : A}
    (hx : x ∈ ⨆ a ∈ S, Module.End.maxGenEigenspace f.toLinearMap a)
    (hy : y ∈ ⨆ a ∈ S, Module.End.maxGenEigenspace f.toLinearMap a) :
    x * y ∈ ⨆ a ∈ S, Module.End.maxGenEigenspace f.toLinearMap a := by
  set E := ⨆ a ∈ S, Module.End.maxGenEigenspace f.toLinearMap a
  suffices hE : E * E ≤ E from hE (Submodule.mul_mem_mul hx hy)
  simp only [E, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun b hb ↦ iSup₂_le fun a ha ↦ Submodule.mul_le.mpr fun x hx y hy ↦ ?_
  exact Submodule.mem_iSup_of_mem (a * b) <|
    Submodule.mem_iSup_of_mem (S.mul_mem ha hb) (f.mul_mem_maxGenEigenspace hx hy)

/-- **Eigenvalues along an integral extension.** Let `f` be an endomorphism of an algebra
`A` over a domain, torsion-free as a module, and let `φ : B → A` be a ring homomorphism whose image
lies in the sum of the generalized eigenspaces of `f` for the scalars in a set `S`. If an
eigenvector `a` of `f` with nonzero eigenvalue `c` is integral over `B` and not nilpotent, then
`c ^ n ∈ S` for some `n ≠ 0`. -/
theorem exists_pow_mem_of_isIntegralElem {K A B : Type*} [CommRing K] [IsDomain K] [Ring A]
    [Algebra K A] [Module.IsTorsionFree K A] [CommRing B] (f : A →ₐ[K] A) {φ : B →+* A} {S : Set K}
    (hS : ∀ b, φ b ∈ ⨆ μ ∈ S, Module.End.maxGenEigenspace f.toLinearMap μ) {a : A} {c : K}
    (hc : c ≠ 0) (hfa : f a = c • a) (hint : φ.IsIntegralElem a) (ha : ¬IsNilpotent a) :
    ∃ n ≠ 0, c ^ n ∈ S := by
  have hpow (i : ℕ) : a ^ i ∈ Module.End.eigenspace f.toLinearMap (c ^ i) := by
    simp [hfa, smul_pow]
  obtain ⟨p, hp, hpa⟩ := hint
  set n := p.natDegree
  -- the integral equation writes `a ^ n` as a sum of terms `φ b * a ^ i` with `i < n`, which are
  -- sums of generalized eigenvectors for the scalars `μ * c ^ i` with `μ ∈ S`
  obtain ⟨μ, hμ, i, hi, hμi⟩ : ∃ μ ∈ S, ∃ i < n, μ * c ^ i = c ^ n := by
    by_contra! hne
    refine ha ⟨n, Submodule.disjoint_def.mp (Module.End.independent_maxGenEigenspace
      f.toLinearMap (c ^ n))
      (a ^ n) (Module.End.eigenspace_le_maxGenEigenspace (hpow n)) ?_⟩
    have hsum : a ^ n = -∑ i ∈ Finset.range n, φ (p.coeff i) * a ^ i := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one,
        one_mul] at hpa
      exact eq_neg_of_add_eq_zero_right hpa
    rw [hsum]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ ?_)
    have hle : ⨆ μ ∈ S, Module.End.maxGenEigenspace f.toLinearMap μ ≤
        (⨆ (ν) (_ : ν ≠ c ^ n), Module.End.maxGenEigenspace f.toLinearMap ν).comap
          (LinearMap.mulRight K (a ^ i)) := iSup₂_le fun μ hμ x hx ↦
      Submodule.mem_iSup_of_mem (μ * c ^ i) <| Submodule.mem_iSup_of_mem
        (hne μ hμ i (Finset.mem_range.1 hi)) <| f.mul_mem_maxGenEigenspace hx
          (Module.End.eigenspace_le_maxGenEigenspace (hpow i))
    exact hle (hS (p.coeff i))
  refine ⟨n - i, by omega, ?_⟩
  rwa [← mul_right_cancel₀ (pow_ne_zero i hc) (hμi.trans (pow_sub_mul_pow c hi.le).symm)]

/-- In a torsion-free algebra over a domain, an algebraic eigenvector is nilpotent
if the natural powers of its eigenvalue are distinct. -/
theorem isNilpotent_of_apply_eq_smul [IsDomain R] [Module.IsTorsionFree R A]
    (f : A →ₐ[R] A) {x : A} {r : R} (hx : f x = r • x) (ha : IsAlgebraic R x)
    (hr : Function.Injective fun n : ℕ ↦ r ^ n) : IsNilpotent x := by
  have h0 : r ≠ 0 := by
    rintro rfl
    have he : (1 : ℕ) = 2 := hr (by simp)
    exact absurd he (by decide)
  obtain ⟨b, hb, hi⟩ := ha.exists_integral_multiple
  by_contra hn
  have hne : ¬IsNilpotent (b • x) := by
    rintro ⟨n, he⟩
    rw [smul_pow] at he
    exact hn ⟨n, (smul_eq_zero.mp he).resolve_left (pow_ne_zero n hb)⟩
  have hs (a : R) : algebraMap R A a ∈
      ⨆ μ ∈ (↑(⊥ : Submonoid R) : Set R), Module.End.maxGenEigenspace f.toLinearMap μ := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (f.one_mem_iSup_maxGenEigenspace ⊥)
  obtain ⟨n, hn', h⟩ := f.exists_pow_mem_of_isIntegralElem hs h0
    (by rw [map_smul, hx, smul_comm]) hi hne
  exact hn' (hr (show r ^ n = r ^ 0 by rw [pow_zero]; exact h))

/-! ### Eigenspaces for the powers of a scalar -/

/-- The eigenspace `A^{f = aⁿ}` of the elements `x` with `f x = aⁿ x`. -/
abbrev powEigenspace (f : A →ₐ[R] A) (a : R) (n : ℕ) : Submodule R A :=
  Module.End.eigenspace f.toLinearMap (a ^ n)

/-- The eigenvector equation for `A^{f = aⁿ}`. -/
theorem mem_powEigenspace_iff {f : A →ₐ[R] A} {a : R} {n : ℕ} {x : A} :
    x ∈ f.powEigenspace a n ↔ f x = a ^ n • x := by
  simp

/-- The subalgebra of elements fixed by `f` is the eigenspace `A^{f = a⁰}`. -/
theorem toSubmodule_equalizer_id (f : A →ₐ[R] A) (a : R) :
    (equalizer f (AlgHom.id R A)).toSubmodule = f.powEigenspace a 0 := by
  ext; simp

/-- `A^{f = aᵐ} · A^{f = aⁿ} ⊆ A^{f = aᵐ⁺ⁿ}`, and `1 ∈ A^{f = 1}`. -/
instance gradedMonoid_powEigenspace (f : A →ₐ[R] A) (a : R) :
    SetLike.GradedMonoid (f.powEigenspace a) where
  one_mem := by simp
  mul_mem m n x y hx hy := by
    rw [mem_powEigenspace_iff] at hx hy ⊢
    rw [map_mul, hx, hy, smul_mul_smul_comm, pow_add]

end AlgHom
