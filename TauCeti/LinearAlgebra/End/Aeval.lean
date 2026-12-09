/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.Ring

/-!
# Polynomials in intertwined endomorphisms

A (semi)linear map `f` intertwining two endomorphisms `g` and `g₂` intertwines every polynomial
in them: polynomial evaluation at `g₂` after `f` agrees with `f` after evaluation at `g`, with the
coefficients transported along the ring homomorphism of `f`. This extends Mathlib's
`Module.End.commute_pow_left_of_commute` from powers to polynomials. The linear case, where no
transport of coefficients is needed, is `Module.End.aeval_comp_of_comp_eq`.

Consequently a linear map intertwining two endomorphisms with coprime minimal polynomials is zero
(`Module.End.eq_zero_of_comp_eq_of_isCoprime_minpoly`): the minimal polynomial of the source
endomorphism kills it, while evaluated at the target endomorphism it is invertible.

The kernel of `p(f)` is invariant under `f`, and evaluating a polynomial at the restriction of `f`
to an invariant submodule restricts its value at `f` (`Module.End.coe_aeval_restrict_apply`). If
`(A * B)(f) = 0` with `u * A + v * B = 1`, the idempotent `(v * B)(f)` has range the kernel of
`A(f)` (`Module.End.range_aeval_mul_eq_ker_aeval`), and the kernels of `A(f)` and `B(f)` are
complementary (`Module.End.isCompl_ker_aeval_of_isCoprime`). If `(A * B)(f) = 0` and `P` is
coprime to `B`, the kernel of `P(f)` lies in that of `A(f)`
(`Module.End.ker_aeval_le_ker_aeval_of_isCoprime`). For a family of pairwise coprime polynomials,
the kernels of their values at `f` are independent (`Module.End.iSupIndep_ker_aeval`), and over a
finite set of indices they span the kernel of the value of the product
(`Module.End.iSup_ker_aeval_eq_ker_aeval_prod`).

Polynomial identities in an endomorphism are local on `Spec R`: a polynomial kills `f` once its
image kills the base change of `f` to the localization at every maximal ideal
(`Module.End.aeval_eq_zero_of_forall_baseChange_localization`). More generally, any family of
semilinear maps with trivial common kernel intertwining endomorphisms and coefficient actions
reflects polynomial annihilation (`Polynomial.eval₂_eq_zero_of_trivial_common_kernel`).
-/

public section

open Polynomial
open scoped Function

namespace Module.End

section Semiring

/-- If a semilinear map `ψ : M →ₛₗ[σ] M'` intertwines endomorphisms `α` and `β` and intertwines
coefficient ring homomorphisms `c` and `c'` along `φ : R →+* R'`, then `ψ` intertwines
`Polynomial.eval₂ c α Q` and `Polynomial.eval₂ c' β (Q.map φ)`. -/
theorem _root_.LinearMap.comp_eval₂_eq_eval₂_map_comp {A A' M M' R R' : Type*}
    [Semiring A] [Semiring A'] [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A' M']
    [Semiring R] [Semiring R'] {σ : A →+* A'} (ψ : M →ₛₗ[σ] M')
    {α : End A M} {β : End A' M'} (h : ψ.comp α = β.comp ψ) {φ : R →+* R'}
    {c : R →+* End A M} {c' : R' →+* End A' M'} (hc : ∀ r : R, ψ.comp (c r) = (c' (φ r)).comp ψ)
    (Q : R[X]) :
    ψ.comp (Polynomial.eval₂ c α Q) = (Polynomial.eval₂ c' β (Q.map φ)).comp ψ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [hp, hq, LinearMap.comp_add, LinearMap.add_comp]
  | monomial n r =>
    calc
      ψ.comp (Polynomial.eval₂ c α (Polynomial.monomial n r))
        = (ψ.comp (c r)).comp (α ^ n) := by
            simp [Polynomial.eval₂_monomial, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      _ = (c' (φ r)).comp (ψ.comp (α ^ n)) := by rw [hc r, LinearMap.comp_assoc]
      _ = (c' (φ r)).comp ((β ^ n).comp ψ) := by
            rw [(commute_pow_left_of_commute h.symm n).symm]
      _ = (Polynomial.eval₂ c' β ((Polynomial.monomial n r).map φ)).comp ψ := by
            simp [Polynomial.eval₂_monomial, Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- If a family of semilinear maps `ψ i : M →ₛₗ[σ i] N i` has trivial common kernel, intertwines
`(c', β)` with `(c i ∘ φ, β' i)`, and `Q.map φ` annihilates `(c i, β' i)` for every `i`, then
`Q` annihilates `(c', β)`. -/
theorem _root_.Polynomial.eval₂_eq_zero_of_trivial_common_kernel {R' R B M : Type*}
    [Semiring R'] [Semiring R] [Semiring B] [AddCommMonoid M] [Module B M]
    {κ : Sort*} {B' N : κ → Type*}
    [∀ i, Semiring (B' i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module (B' i) (N i)]
    {σ : ∀ i, B →+* B' i} {φ : R' →+* R} {c' : R' →+* End B M}
    {c : ∀ i, R →+* End (B' i) (N i)} {β : End B M}
    {β' : ∀ i, End (B' i) (N i)} (Q : R'[X])
    (ψ : ∀ i, M →ₛₗ[σ i] N i) (hker : ∀ x : M, (∀ i, ψ i x = 0) → x = 0)
    (hβ : ∀ i, (ψ i).comp β = (β' i).comp (ψ i))
    (hc : ∀ i a, (ψ i).comp (c' a) = (c i (φ a)).comp (ψ i))
    (hQ : ∀ i, Polynomial.eval₂ (c i) (β' i) (Q.map φ) = 0) :
    Polynomial.eval₂ c' β Q = 0 :=
  LinearMap.ext fun x ↦ hker _ fun i ↦ by
    have hcomm := (ψ i).comp_eval₂_eq_eval₂_map_comp (hβ i) (hc i) Q
    simpa only [LinearMap.comp_apply, hQ i, LinearMap.zero_apply] using
      LinearMap.congr_fun hcomm x

end Semiring

section CommSemiring

variable {R M M₂ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂]

/-- A semilinear map intertwining two endomorphisms intertwines every polynomial in them, with
coefficients transported along the ring homomorphism. -/
theorem aeval_map_comp_of_comp_eq {R₂ : Type*} [CommSemiring R₂] [Module R₂ M₂] {σ : R →+* R₂}
    {f : M →ₛₗ[σ] M₂} {g : End R M} {g₂ : End R₂ M₂} (h : g₂.comp f = f.comp g) (p : R[X]) :
    (aeval g₂ (p.map σ)).comp f = f.comp (aeval g p) := by
  simpa only [Polynomial.aeval_def] using
    (LinearMap.comp_eval₂_eq_eval₂_map_comp f h.symm (φ := σ)
      (c := algebraMap R (End R M)) (c' := algebraMap R₂ (End R₂ M₂))
      (fun r ↦ by ext x; simp [Algebra.algebraMap_eq_smul_one]) p).symm

/-- A linear map intertwining two endomorphisms intertwines every polynomial in them. -/
theorem aeval_comp_of_comp_eq [Module R M₂] {f : M →ₗ[R] M₂} {g : End R M} {g₂ : End R M₂}
    (h : g₂.comp f = f.comp g) (p : R[X]) : (aeval g₂ p).comp f = f.comp (aeval g p) := by
  simpa using aeval_map_comp_of_comp_eq h p

/-- An endomorphism preserves the kernel of every polynomial in it. -/
theorem mapsTo_ker_aeval (f : End R M) (p : R[X]) :
    ∀ x ∈ LinearMap.ker (aeval f p), f x ∈ LinearMap.ker (aeval f p) := by
  have he := Module.End.aeval_comp_of_comp_eq (f := f) (g := f) (g₂ := f) rfl p
  intro x hx
  simpa only [LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero, LinearMap.mem_ker] using
    LinearMap.congr_fun he x

/-- The polynomial kills the restriction to the kernel of its evaluation. -/
theorem aeval_restrict_ker_aeval (f : End R M) (p : R[X]) :
    aeval (f.restrict (mapsTo_ker_aeval f p)) p = 0 := by
  let U := LinearMap.ker (aeval f p)
  have h := Module.End.aeval_comp_of_comp_eq (f := U.subtype)
    (g := f.restrict (mapsTo_ker_aeval f p)) (g₂ := f) rfl p
  ext x
  have hx := LinearMap.congr_fun h x
  simpa only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_zero, LinearMap.zero_apply,
    LinearMap.mem_ker.1 x.property] using hx.symm

/-- Evaluating a polynomial at the restriction of `f` to an invariant submodule is the
restriction of its value at `f`. -/
@[simp]
theorem coe_aeval_restrict_apply (f : End R M) {N : Submodule R M} (hN : ∀ x ∈ N, f x ∈ N)
    (p : R[X]) (x : N) : (aeval (f.restrict hN) p x : M) = aeval f p x :=
  (LinearMap.congr_fun (aeval_comp_of_comp_eq (f := N.subtype) (LinearMap.ext fun _ ↦ rfl) p)
    x).symm

section Bezout

variable {f : End R M} {A B u v : R[X]}

/-- If `u * A + v * B = 1` and `(A * B)(f) = 0`, the idempotent `(v * B)(f)` has the kernel of
`A(f)` as its range: it is the projection onto that kernel along the kernel of `B(f)`. -/
theorem range_aeval_mul_eq_ker_aeval (huv : u * A + v * B = 1) (hf : aeval f (A * B) = 0) :
    LinearMap.range (aeval f (v * B)) = LinearMap.ker (aeval f A) := by
  have hAvB : A * (v * B) = v * (A * B) := by ring
  refine le_antisymm ?_ fun x hx ↦ ⟨x, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul, hAvB]
    simp [hf]
  · simpa [LinearMap.mem_ker.1 hx] using congrArg (fun g : End R M ↦ g x) (congrArg (aeval f) huv)

/-- If `(A * B)(f) = 0` with `A` and `B` coprime, the kernels of `A(f)` and `B(f)` are
complementary submodules. -/
theorem isCompl_ker_aeval_of_isCoprime (hAB : IsCoprime A B) (hf : aeval f (A * B) = 0) :
    IsCompl (LinearMap.ker (aeval f A)) (LinearMap.ker (aeval f B)) := by
  obtain ⟨u, v, huv⟩ := hAB
  have hx (x : M) : aeval f (u * A) x + aeval f (v * B) x = x := by
    simpa using congrArg (fun g : End R M ↦ g x) (congrArg (aeval f) huv)
  refine ⟨Submodule.disjoint_def.2 fun x hA hB ↦ ?_, codisjoint_iff_le_sup.2 fun x _ ↦ ?_⟩
  · rw [← hx x, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mem_ker.1 hA,
      LinearMap.mem_ker.1 hB, map_zero, map_zero, add_zero]
  · -- `x = (v * B)(f) x + (u * A)(f) x`, with the summands in `ker A(f)` and `ker B(f)`.
    rw [← hx x, add_comm]
    refine Submodule.add_mem_sup ?_ ?_
    · exact range_aeval_mul_eq_ker_aeval huv hf ▸ LinearMap.mem_range_self _ x
    · rw [add_comm] at huv
      exact range_aeval_mul_eq_ker_aeval huv (mul_comm A B ▸ hf) ▸ LinearMap.mem_range_self _ x

end Bezout

open scoped TensorProduct in
/-- **Local-to-global for polynomial identities.** A polynomial `p` kills `f` once its image kills
the base change of `f` to the localization at every maximal ideal. -/
theorem aeval_eq_zero_of_forall_baseChange_localization (f : End R M) (p : R[X])
    (h : ∀ (P : Ideal R) [P.IsMaximal], aeval (f.baseChange (Localization.AtPrime P))
      (p.map (algebraMap R (Localization.AtPrime P))) = 0) :
    aeval f p = 0 := by
  ext x
  refine Module.eq_zero_of_localization_maximal (fun P _ ↦ Localization.AtPrime P ⊗[R] M)
    (fun P _ ↦ TensorProduct.mk R (Localization.AtPrime P) M 1) _ fun P _ ↦ ?_
  let A := Localization.AtPrime P
  have hbase : (aeval f p).baseChange A = 0 := by
    rw [show (aeval f p).baseChange A = aeval (f.baseChange A) p from
        (aeval_algHom_apply (baseChangeHom R A M) f p).symm,
      aeval_eq_aeval_map (IsScalarTower.algebraMap_eq R A (End A (A ⊗[R] M))).symm]
    exact h P
  rw [TensorProduct.mk_apply, ← LinearMap.baseChange_tmul, hbase, LinearMap.zero_apply]

end CommSemiring

section CommRing

variable {R M M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M₂]
  [Module R M₂]

/-- A linear map intertwining two endomorphisms with coprime minimal polynomials is zero. -/
theorem eq_zero_of_comp_eq_of_isCoprime_minpoly {f : M →ₗ[R] M₂} {g : End R M} {g₂ : End R M₂}
    (h : g₂.comp f = f.comp g) (hc : IsCoprime (minpoly R g) (minpoly R g₂)) : f = 0 := by
  obtain ⟨u, v, huv⟩ := hc
  have hf : (aeval g₂ (minpoly R g)).comp f = 0 := by
    simpa using aeval_map_comp_of_comp_eq h (minpoly R g)
  have h₁ : aeval g₂ u * aeval g₂ (minpoly R g) = 1 := by
    simpa using congrArg (aeval g₂) huv
  calc f = (aeval g₂ u * aeval g₂ (minpoly R g)).comp f := by
        rw [h₁, Module.End.one_eq_id, LinearMap.id_comp]
    _ = 0 := by rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, hf, LinearMap.comp_zero]

/-- If `(A * B)(f) = 0` and `P` is coprime to `B`, then the kernel of `P(f)` lies in the kernel
of `A(f)`. -/
theorem ker_aeval_le_ker_aeval_of_isCoprime {f : End R M} {A B P : R[X]}
    (hf : aeval f (A * B) = 0) (hPB : IsCoprime P B) :
    LinearMap.ker (aeval f P) ≤ LinearMap.ker (aeval f A) := by
  obtain ⟨a, b, hab⟩ := hPB
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hA : A = a * A * P + b * (A * B) := by
    calc A = A * (a * P + b * B) := by rw [hab, mul_one]
      _ = _ := by ring
  rw [hA, map_add, map_mul (aeval f) b, hf]
  simp [hx]

/-- For a finite family of pairwise coprime polynomials `p i`, the kernels of the `p i (f)`
together span the kernel of `(∏ i, p i)(f)`. -/
theorem iSup_ker_aeval_eq_ker_aeval_prod (f : End R M) {ι : Type*} {p : ι → R[X]} {s : Finset ι}
    (hp : (s : Set ι).Pairwise (IsCoprime on p)) :
    ⨆ i ∈ s, LinearMap.ker (aeval f (p i)) = LinearMap.ker (aeval f (∏ i ∈ s, p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, map_one, Module.End.one_eq_id, LinearMap.ker_id]; simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hp
    rw [Finset.iSup_insert, Finset.prod_insert ha, ih hp.1,
      sup_ker_aeval_eq_ker_aeval_mul_of_coprime f
        (IsCoprime.prod_right fun i hi ↦ (hp.2 i hi (ne_of_mem_of_not_mem hi ha).symm).1)]

/-- The kernels of the values at `f` of a family of pairwise coprime polynomials are
independent. -/
theorem iSupIndep_ker_aeval (f : End R M) {ι : Type*} {p : ι → R[X]}
    (hp : Pairwise (IsCoprime on p)) : iSupIndep fun i ↦ LinearMap.ker (aeval f (p i)) := by
  classical
  refine iSupIndep_iff_supIndep.2 fun s ↦ Finset.supIndep_iff_disjoint_erase.2 fun i _ ↦ ?_
  rw [Finset.sup_eq_iSup, iSup_ker_aeval_eq_ker_aeval_prod f (hp.set_pairwise _)]
  exact disjoint_ker_aeval_of_isCoprime f
    (IsCoprime.prod_right fun j hj ↦ hp (Finset.ne_of_mem_erase hj).symm)

end CommRing

end Module.End
