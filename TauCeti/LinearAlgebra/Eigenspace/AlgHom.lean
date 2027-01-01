/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GradedMonoid
import TauCeti.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.RingTheory.Algebraic.LinearIndependent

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

The eigenspaces indexed by all scalars are multiplicatively graded.
The grading by powers of `a` is the pullback of this grading.

## Main definitions

* `AlgHom.powEigenspace f a n`: the eigenspace `A^{f = aⁿ}`.

## Main results

* `AlgHom.gradedMonoid_eigenspace`: the grading by all scalars.
* `AlgHom.mul_mem_genEigenspace`: generalized eigenvectors multiply, with exponents adding.
* `AlgHom.mul_mem_maxGenEigenspace`: the same for maximal generalized eigenspaces.
* `AlgHom.one_mem_iSup_maxGenEigenspace`, `AlgHom.mul_mem_iSup_maxGenEigenspace`: the sum of the
  generalized eigenspaces for the eigenvalues in a submonoid contains `1` and is closed under
  multiplication.
* `AlgHom.exists_pow_mem_of_isIntegralElem`: if a non-nilpotent eigenvector with nonzero eigenvalue
  is integral over a subring that lies in the sum of the generalized eigenspaces for the scalars in
  a set `S`, then a positive power of its eigenvalue lies in `S`.
* `AlgHom.mulUnitEigenspaceEquiv`: if the endomorphism scales a unit `u` by a scalar `a`,
  then multiplication by `u` identifies the `c`-eigenspace with the `a * c`-eigenspace.
* `AlgHom.zpowEigenspaceEquiv`: if it scales a unit `v` by `π' / π`, then multiplication by `v ^ d`
  identifies the `π ^ d`-eigenspace with the `π' ^ d`-eigenspace for every integer `d`.
* `AlgHom.isNilpotent_of_apply_eq_smul`: in a torsion-free algebra over a domain,
  an algebraic eigenvector is nilpotent if its eigenvalue has distinct natural powers.
* `IsAlgebraic.isNilpotent_of_mul_eq_smul_mul`: in a torsion-free algebra over a domain,
  an algebraic element `u` is nilpotent if `x * u = c • (u * x)` for a unit `x` and a scalar `c`
  that is not a root of unity.
* `AlgHom.toSubmodule_equalizer_id`: `A^{f = a⁰}` is the subalgebra of elements fixed by `f`.
* `AlgHom.gradedMonoid_powEigenspace`: `A^{f = aᵐ} · A^{f = aⁿ} ⊆ A^{f = aᵐ⁺ⁿ}`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406, §6.1.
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

/-- **Eigenvalues along an integral extension.** Let `f` be an endomorphism of an algebra `A` over
a domain, torsion-free as a module, and let `φ : B → A` be a ring homomorphism whose image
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
    (hr : Function.Injective fun n : ℕ ↦ r ^ n) : IsNilpotent x :=
  ha.isNilpotent_of_forall_apply_pow_eq_smul f.toLinearMap hr fun n ↦ by simp [hx, smul_pow]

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

/-- Products of elements in the `a`- and `b`-eigenspaces lie in the `a * b`-eigenspace. -/
theorem mul_mem_eigenspace (f : A →ₐ[R] A) {a b : R} {x y : A}
    (hx : x ∈ Module.End.eigenspace f.toLinearMap a)
    (hy : y ∈ Module.End.eigenspace f.toLinearMap b) :
    x * y ∈ Module.End.eigenspace f.toLinearMap (a * b) := by
  rw [Module.End.mem_eigenspace_iff, toLinearMap_apply, map_mul]
  rw [Module.End.mem_eigenspace_iff, toLinearMap_apply] at hx hy
  rw [hx, hy, smul_mul_smul_comm]

/-- Eigenspaces form a multiplicatively graded family indexed by the scalars. -/
instance gradedMonoid_eigenspace (f : A →ₐ[R] A) :
    SetLike.GradedMonoid (fun r : Additive R ↦ Module.End.eigenspace f.toLinearMap r.toMul) where
  one_mem := by
    rw [Module.End.mem_eigenspace_iff, toLinearMap_apply, map_one, toMul_zero, one_smul]
  mul_mem m n _ _ hx hy := by
    rw [toMul_add]
    exact f.mul_mem_eigenspace hx hy

/-- `A^{f = aᵐ} · A^{f = aⁿ} ⊆ A^{f = aᵐ⁺ⁿ}`, and `1 ∈ A^{f = 1}`. -/
instance gradedMonoid_powEigenspace (f : A →ₐ[R] A) (a : R) :
    SetLike.GradedMonoid (f.powEigenspace a) := by
  have h : f.powEigenspace a =
      (fun r : Additive R ↦ Module.End.eigenspace f.toLinearMap r.toMul) ∘
        multiplesHom (Additive R) (.ofMul a) := by
    funext n
    simp only [powEigenspace, Function.comp_apply, multiplesHom_apply, toMul_nsmul, toMul_ofMul]
  rw [h]
  exact SetLike.GradedMonoid.comp _ (multiplesHom (Additive R) (.ofMul a))

/-- If an algebra endomorphism scales the unit `u` by the unit scalar `a`, then it scales `u ^ d`
by `a ^ d` for every integer `d`. -/
theorem map_units_zpow_eq_smul (f : A →ₐ[R] A) {a : Rˣ} {u : Aˣ} (h : f u = (a : R) • (u : A))
    (d : ℤ) : f ↑(u ^ d) = (↑(a ^ d) : R) • (↑(u ^ d) : A) := by
  have hu : Units.map (f : A →* A) u = Units.map (algebraMap R A : R →* A) a * u :=
    Units.ext (by simp [h, Algebra.smul_def])
  have hc : Commute (Units.map (algebraMap R A : R →* A) a) u :=
    Commute.units_of_val (by simpa using Algebra.commute_algebraMap_left (a : R) (u : A))
  have hd := congrArg (fun w : Aˣ => w ^ d) hu
  rw [hc.mul_zpow, ← map_zpow, ← map_zpow] at hd
  rw [Algebra.smul_def]
  simpa only [Units.coe_map, Units.val_mul, MonoidHom.coe_ofClass] using congrArg Units.val hd

/-- If the algebra endomorphism `f` scales the unit `u` by the scalar `a`, then multiplication by
`u` is a linear equivalence from the `c`-eigenspace of `f` to its `a * c`-eigenspace. -/
def mulUnitEigenspaceEquiv (f : A →ₐ[R] A) {a : R} {u : Aˣ} (h : f u = a • (u : A)) (c : R) :
    Module.End.eigenspace f.toLinearMap c ≃ₗ[R] Module.End.eigenspace f.toLinearMap (a * c) :=
  (LinearEquiv.ofEq _ _ (by
    ext x
    -- `f (u * x) = (a * c) • (u * x)` is `f u * f x = f u * (c • x)`, and `f u` is a unit.
    rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
      LinearEquiv.coe_toLinearMap, Units.mulLeftLinearEquiv_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul, ← smul_mul_smul_comm, ← h,
      (u.isUnit.map f).mul_right_inj])).trans
    ((u.mulLeftLinearEquiv R A).ofSubmodule' (Module.End.eigenspace f.toLinearMap (a * c)))

/-- `mulUnitEigenspaceEquiv` is multiplication by `u`. -/
@[simp]
theorem coe_mulUnitEigenspaceEquiv_apply (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (h : f u = a • (u : A)) (c : R) (x : Module.End.eigenspace f.toLinearMap c) :
    (mulUnitEigenspaceEquiv f h c x : A) = u * x := by
  rw [mulUnitEigenspaceEquiv, LinearEquiv.trans_apply, LinearEquiv.ofSubmodule'_apply,
    LinearEquiv.coe_ofEq_apply, Units.mulLeftLinearEquiv_apply]

/-- The inverse of `mulUnitEigenspaceEquiv` is multiplication by `u⁻¹`. -/
@[simp]
theorem coe_mulUnitEigenspaceEquiv_symm_apply (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (h : f u = a • (u : A)) (c : R) (y : Module.End.eigenspace f.toLinearMap (a * c)) :
    ((mulUnitEigenspaceEquiv f h c).symm y : A) = ↑u⁻¹ * y := by
  rw [mulUnitEigenspaceEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofSubmodule'_symm_apply,
    Units.symm_mulLeftLinearEquiv_apply]

/-- If every fixed element is scalar, the one-eigenspace is the image of the scalars. -/
theorem eigenspace_one_eq_bot_toSubmodule (f : A →ₐ[R] A)
    (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x) :
    Module.End.eigenspace f.toLinearMap 1 = (⊥ : Subalgebra R A).toSubmodule := by
  ext x
  rw [Module.End.mem_eigenspace_iff, toLinearMap_apply, one_smul, Subalgebra.mem_toSubmodule,
    Algebra.mem_bot]
  exact ⟨h x, by rintro ⟨r, rfl⟩; exact f.commutes r⟩

/-- If `f` scales the unit `u` by `a` and every element fixed by `f` is a scalar, then
left multiplication by `u⁻¹` identifies the `a`-eigenspace with the image of `R` in `A`. -/
def eigenspaceEquivBot (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x) :
    Module.End.eigenspace f.toLinearMap a ≃ₗ[R] (⊥ : Subalgebra R A) := by
  exact ((mulUnitEigenspaceEquiv f hu 1).trans
    (LinearEquiv.ofEq _ _ (by rw [mul_one]))).symm.trans (
      (LinearEquiv.ofEq _ _ (eigenspace_one_eq_bot_toSubmodule f h)).trans
        (Subalgebra.toSubmoduleEquiv ⊥))

/-- The scalar identification divides on the left by the chosen unit. -/
@[simp]
theorem coe_eigenspaceEquivBot_apply (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (x : Module.End.eigenspace f.toLinearMap a) : (eigenspaceEquivBot f hu h x : A) = ↑u⁻¹ * x := by
  rw [eigenspaceEquivBot, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Subalgebra.coe_toSubmoduleEquiv_apply, LinearEquiv.coe_ofEq_apply]
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, coe_mulUnitEigenspaceEquiv_symm_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]

/-- The inverse scalar identification multiplies on the left by the chosen unit. -/
@[simp]
theorem coe_eigenspaceEquivBot_symm_apply (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (x : (⊥ : Subalgebra R A)) : ((eigenspaceEquivBot f hu h).symm x : A) = u * x := by
  rw [eigenspaceEquivBot, LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  rw [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, coe_mulUnitEigenspaceEquiv_apply]
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, Subalgebra.coe_toSubmoduleEquiv_symm_apply]

/-- Change of the scalar `π` in the eigenspaces of an algebra endomorphism `f`: if `f` scales the
unit `v` by `π' / π`, then multiplication by `v ^ d` is a linear equivalence from the
`π ^ d`-eigenspace of `f` to its `π' ^ d`-eigenspace, for every integer `d`. -/
def zpowEigenspaceEquiv (f : A →ₐ[R] A) {π π' : Rˣ} {v : Aˣ}
    (h : f v = (↑(π' / π) : R) • (v : A)) (d : ℤ) :
    Module.End.eigenspace f.toLinearMap (↑(π ^ d) : R) ≃ₗ[R]
      Module.End.eigenspace f.toLinearMap (↑(π' ^ d) : R) :=
  (mulUnitEigenspaceEquiv f (map_units_zpow_eq_smul f h d) _).trans
    (LinearEquiv.ofEq _ _ (by rw [← Units.val_mul, ← mul_zpow, div_mul_cancel]))

/-- `zpowEigenspaceEquiv` in degree `d` is multiplication by `v ^ d`. -/
@[simp]
theorem coe_zpowEigenspaceEquiv_apply (f : A →ₐ[R] A) {π π' : Rˣ} {v : Aˣ}
    (h : f v = (↑(π' / π) : R) • (v : A)) (d : ℤ)
    (x : Module.End.eigenspace f.toLinearMap (↑(π ^ d) : R)) :
    (zpowEigenspaceEquiv f h d x : A) = ↑(v ^ d) * x := by
  rw [zpowEigenspaceEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    coe_mulUnitEigenspaceEquiv_apply]

/-- The inverse of `zpowEigenspaceEquiv` in degree `d` is multiplication by `(v ^ d)⁻¹`. -/
@[simp]
theorem coe_zpowEigenspaceEquiv_symm_apply (f : A →ₐ[R] A) {π π' : Rˣ} {v : Aˣ}
    (h : f v = (↑(π' / π) : R) • (v : A)) (d : ℤ)
    (y : Module.End.eigenspace f.toLinearMap (↑(π' ^ d) : R)) :
    ((zpowEigenspaceEquiv f h d).symm y : A) = ↑(v ^ d)⁻¹ * y := by
  rw [zpowEigenspaceEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    coe_mulUnitEigenspaceEquiv_symm_apply, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]

end AlgHom

/-- Let `u` be algebraic in a torsion-free algebra over a domain. If conjugation by a unit
`x` scales `u` by a scalar `c` that is not a root of unity, then `u` is nilpotent. -/
theorem IsAlgebraic.isNilpotent_of_mul_eq_smul_mul {R A : Type*} [CommRing R] [IsDomain R]
    [Ring A] [Algebra R A] [Module.IsTorsionFree R A] {x u : A} {c : R}
    (hu : IsAlgebraic R u) (hx : IsUnit x) (hc : ¬IsOfFinOrder c)
    (h : x * u = c • (u * x)) : IsNilpotent u := by
  obtain rfl | hc0 := eq_or_ne c 0
  · exact hx.mul_right_eq_zero.1 (h.trans (zero_smul R _)) ▸ IsNilpotent.zero
  obtain ⟨x, rfl⟩ := hx
  let σ := MulSemiringAction.toAlgEquiv R A (ConjAct.toConjAct x)
  have hσ : σ u = c • u := by
    rw [MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, h,
      smul_mul_assoc, Units.mul_inv_cancel_right]
  refine σ.toAlgHom.isNilpotent_of_apply_eq_smul (x := u) (r := c) hσ hu ?_
  refine Function.Injective.of_lt_imp_ne fun i j hij heq ↦ hc ?_
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero i hc0)
  rw [pow_sub_mul_pow c hij.le, one_mul]
  exact heq.symm
