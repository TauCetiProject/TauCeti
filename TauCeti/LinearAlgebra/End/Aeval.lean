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
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import TauCeti.Algebra.Polynomial.AlgebraMap

/-!
# Polynomials in intertwined endomorphisms

A (semi)linear map `f` intertwining two endomorphisms `g` and `g₂` intertwines every polynomial
in them: polynomial evaluation at `g₂` after `f` agrees with `f` after evaluation at `g`, with the
coefficients transported along the ring homomorphism of `f`. This extends Mathlib's
`Module.End.commute_pow_left_of_commute` from powers to polynomials. The linear case, where no
transport of coefficients is needed, is `Module.End.aeval_comp_of_comp_eq`.

Consequently a (semi)linear map intertwining two endomorphisms killed by coprime polynomials is
zero (`Module.End.eq_zero_of_comp_eq_of_isCoprime_map`,
`Module.End.eq_zero_of_comp_eq_of_isCoprime`), and in particular one intertwining two endomorphisms
with coprime minimal polynomials is zero (`Module.End.eq_zero_of_comp_eq_of_isCoprime_minpoly`):
the polynomial killing the source endomorphism kills the intertwiner, while evaluated at the
target endomorphism it is invertible.

The kernel of `p(f)` is invariant under `f` (`Module.End.mapsTo_ker_aeval`), and evaluating a
polynomial at the restriction of `f` to an invariant submodule restricts its value at `f`
(`Module.End.coe_aeval_restrict_apply`). Thus `p` kills the restriction of `f` to an invariant
submodule `N` if and only if `N` lies in the kernel of `p(f)`
(`Module.End.aeval_restrict_eq_zero_iff`), and in particular `p` kills the restriction to its own
kernel (`Module.End.aeval_restrict_ker_aeval`). Dually, a polynomial in the endomorphism induced
on the quotient by an invariant submodule is induced by the same polynomial in `f`
(`Module.End.aeval_mapQ_mk`). An endomorphism over a finite `k`-algebra is killed on every
finitely generated invariant submodule by a monic polynomial over `k`
(`Module.End.exists_monic_forall_aeval_apply_eq_zero`).

Over any commutative semiring, if `(A * B)(f) = 0` with `u * A + v * B = 1`, the idempotent
`(v * B)(f)` has range the kernel of `A(f)` (`Module.End.range_aeval_mul_eq_ker_aeval`), and the
kernels of `A(f)` and `B(f)` are complementary (`Module.End.isCompl_ker_aeval_of_isCoprime`). If
`P` is coprime to `B`, vectors killed by both `(A * B)(f)` and `P(f)` are killed by `A(f)`
(`Module.End.inf_ker_aeval_mul_le_ker_aeval`), so when `(A * B)(f) = 0` the kernel of `P(f)` lies
in that of `A(f)` (`Module.End.ker_aeval_le_ker_aeval_of_isCoprime`); likewise a linear map
intertwining `f` with an endomorphism killed by `A * B` carries the kernel of `P(f)` into the
kernel of `A` at the target (`Module.End.map_ker_aeval_le_ker_aeval_of_isCoprime`). Over a
commutative ring, for a family of pairwise coprime polynomials, the kernels of their values at `f`
are independent (`Module.End.iSupIndep_ker_aeval`), and over a finite set of indices they span the
kernel of the value of the product (`Module.End.iSup_ker_aeval_eq_ker_aeval_prod`).

Base change commutes with polynomial evaluation on endomorphisms (`Module.End.baseChange_aeval`),
and polynomial identities in an endomorphism are local on `Spec R`: a polynomial kills `f` if and
only if it kills the base change of `f` to the localization at every maximal ideal
(`Module.End.aeval_eq_zero_iff_forall_baseChange_localization`). More generally, any family of
semilinear maps with trivial common kernel intertwining endomorphisms and coefficient actions
reflects polynomial annihilation (`Polynomial.eval₂_eq_zero_of_trivial_common_kernel`).

For an algebra endomorphism `σ` of a commutative `k`-algebra, the elements killed by a monic
polynomial in `σ` are closed under products, also modulo a `σ`-stable ideal: one monic `Q` works for
all products of elements killed by monic `P` and `P'`
(`Polynomial.exists_monic_forall_aeval_mul_mem`). The proof applies the universal case,
multiplication by `X ⊗ X` on `k[X] ⊗ k[X]` modulo `P ⊗ 1` and `1 ⊗ P'`, where `X ⊗ 1` and `1 ⊗ X`
are integral, hence so is their product.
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
`(c', β)` with `(c i ∘ φ i, β' i)`, and `Q.map (φ i)` annihilates `(c i, β' i)` for every `i`,
then `Q` annihilates `(c', β)`. -/
theorem _root_.Polynomial.eval₂_eq_zero_of_trivial_common_kernel {R' B M : Type*}
    [Semiring R'] [Semiring B] [AddCommMonoid M] [Module B M]
    {κ : Sort*} {R B' N : κ → Type*}
    [∀ i, Semiring (R i)] [∀ i, Semiring (B' i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module (B' i) (N i)]
    {σ : ∀ i, B →+* B' i} {φ : ∀ i, R' →+* R i} {c' : R' →+* End B M}
    {c : ∀ i, R i →+* End (B' i) (N i)} {β : End B M}
    {β' : ∀ i, End (B' i) (N i)} (Q : R'[X])
    (ψ : ∀ i, M →ₛₗ[σ i] N i) (hker : ∀ x : M, (∀ i, ψ i x = 0) → x = 0)
    (hβ : ∀ i, (ψ i).comp β = (β' i).comp (ψ i))
    (hc : ∀ i a, (ψ i).comp (c' a) = (c i (φ i a)).comp (ψ i))
    (hQ : ∀ i, Polynomial.eval₂ (c i) (β' i) (Q.map (φ i)) = 0) :
    Polynomial.eval₂ c' β Q = 0 :=
  LinearMap.ext fun x ↦ hker _ fun i ↦ by
    have hcomm := (ψ i).comp_eval₂_eq_eval₂_map_comp (hβ i) (hc i) Q
    simpa only [LinearMap.comp_apply, hQ i, LinearMap.zero_apply] using
      LinearMap.congr_fun hcomm x

end Semiring

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

section Intertwining

variable {M₂ : Type*} [AddCommMonoid M₂]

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

/-- A semilinear map intertwining two endomorphisms killed by polynomials whose transported image
and target polynomial are coprime is zero. -/
theorem eq_zero_of_comp_eq_of_isCoprime_map {R₂ : Type*} [CommSemiring R₂] [Module R₂ M₂]
    {σ : R →+* R₂} {f : M →ₛₗ[σ] M₂} {g : End R M} {g₂ : End R₂ M₂}
    (h : g₂.comp f = f.comp g) {p : R[X]} {q : R₂[X]}
    (hp : aeval g p = 0) (hq : aeval g₂ q = 0) (hc : IsCoprime (p.map σ) q) : f = 0 := by
  have hu := (Module.End.isUnit_iff _).1 (isUnit_aeval_of_isCoprime hq hc.symm)
  have hf : (aeval g₂ (p.map σ)).comp f = 0 := by
    rw [aeval_map_comp_of_comp_eq h, hp, LinearMap.comp_zero]
  ext x
  exact hu.1 (by simpa using LinearMap.congr_fun hf x)

/-- A linear map intertwining two endomorphisms killed by coprime polynomials is zero. -/
theorem eq_zero_of_comp_eq_of_isCoprime [Module R M₂] {f : M →ₗ[R] M₂} {g : End R M}
    {g₂ : End R M₂} (h : g₂.comp f = f.comp g) {p q : R[X]}
    (hp : aeval g p = 0) (hq : aeval g₂ q = 0) (hc : IsCoprime p q) : f = 0 :=
  eq_zero_of_comp_eq_of_isCoprime_map h hp hq (by simpa using hc)

end Intertwining

/-- An endomorphism preserves the kernel of every polynomial in it. -/
theorem mapsTo_ker_aeval (f : End R M) (p : R[X]) :
    ∀ x ∈ LinearMap.ker (aeval f p), f x ∈ LinearMap.ker (aeval f p) := by
  have he := Module.End.aeval_comp_of_comp_eq (f := f) (g := f) (g₂ := f) rfl p
  intro x hx
  simpa only [LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero, LinearMap.mem_ker] using
    LinearMap.congr_fun he x

/-- Evaluating a polynomial at the restriction of `f` to an invariant submodule is the
restriction of its value at `f`. -/
@[simp]
theorem coe_aeval_restrict_apply (f : End R M) {N : Submodule R M} (hN : ∀ x ∈ N, f x ∈ N)
    (p : R[X]) (x : N) : (aeval (f.restrict hN) p x : M) = aeval f p x :=
  (LinearMap.congr_fun
    (aeval_comp_of_comp_eq (f := N.subtype)
      (LinearMap.ext fun y ↦ (LinearMap.coe_restrict_apply hN y).symm) p)
    x).symm

/-- A polynomial `p` kills the restriction of `f` to an invariant submodule `N` if and only if
`N` is contained in the kernel of `p(f)`. -/
theorem aeval_restrict_eq_zero_iff (f : End R M) {N : Submodule R M} (hN : ∀ x ∈ N, f x ∈ N)
    (p : R[X]) : aeval (f.restrict hN) p = 0 ↔ N ≤ LinearMap.ker (aeval f p) := by
  simp [LinearMap.ext_iff, Subtype.ext_iff, le_iff_mem_imp_mem]

/-- The polynomial kills the restriction to the kernel of its evaluation. -/
@[simp]
theorem aeval_restrict_ker_aeval (f : End R M) (p : R[X]) :
    aeval (f.restrict (mapsTo_ker_aeval f p)) p = 0 :=
  (aeval_restrict_eq_zero_iff f (mapsTo_ker_aeval f p) p).2 le_rfl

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

/-- If `P` is coprime to `B`, every vector killed by both `(A * B)(f)` and `P(f)` is killed by
`A(f)`. -/
theorem inf_ker_aeval_mul_le_ker_aeval {P : R[X]} (hPB : IsCoprime P B) :
    LinearMap.ker (aeval f (A * B)) ⊓ LinearMap.ker (aeval f P) ≤ LinearMap.ker (aeval f A) := by
  obtain ⟨a, b, hab⟩ := hPB
  intro x hx
  obtain ⟨hAB, hP⟩ := Submodule.mem_inf.1 hx
  have hA : A = a * A * P + b * (A * B) := by
    calc A = A * (a * P + b * B) := by rw [hab, mul_one]
      _ = _ := by ring
  have hAB' : aeval f A (aeval f B x) = 0 := by simpa using LinearMap.mem_ker.1 hAB
  rw [LinearMap.mem_ker, hA]
  simp [hAB', LinearMap.mem_ker.1 hP]

/-- If `(A * B)(f) = 0` and `P` is coprime to `B`, then the kernel of `P(f)` lies in the kernel
of `A(f)`. -/
theorem ker_aeval_le_ker_aeval_of_isCoprime {P : R[X]}
    (hf : aeval f (A * B) = 0) (hPB : IsCoprime P B) :
    LinearMap.ker (aeval f P) ≤ LinearMap.ker (aeval f A) := by
  simpa [hf] using inf_ker_aeval_mul_le_ker_aeval (f := f) (A := A) hPB

/-- Let `u` be a linear map intertwining `f` with an endomorphism `f₂`. If `(A * B)(f₂) = 0` and
`P` is coprime to `B`, then `u` carries the kernel of `P(f)` into the kernel of `A(f₂)`. -/
theorem map_ker_aeval_le_ker_aeval_of_isCoprime {M₂ : Type*} [AddCommMonoid M₂] [Module R M₂]
    {f₂ : End R M₂} {u : M →ₗ[R] M₂} {P : R[X]} (hu : f₂ ∘ₗ u = u ∘ₗ f)
    (hf₂ : aeval f₂ (A * B) = 0) (hPB : IsCoprime P B) :
    (LinearMap.ker (aeval f P)).map u ≤ LinearMap.ker (aeval f₂ A) := by
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  refine ker_aeval_le_ker_aeval_of_isCoprime hf₂ hPB ?_
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, aeval_comp_of_comp_eq hu, LinearMap.comp_apply,
    LinearMap.mem_ker.1 hx, map_zero]

/-- If `(A * B)(f) = 0` with `A` and `B` coprime, the kernels of `A(f)` and `B(f)` are
complementary submodules. -/
theorem isCompl_ker_aeval_of_isCoprime (hAB : IsCoprime A B) (hf : aeval f (A * B) = 0) :
    IsCompl (LinearMap.ker (aeval f A)) (LinearMap.ker (aeval f B)) := by
  obtain ⟨u, v, huv⟩ := hAB
  refine ⟨disjoint_iff_inf_le.2 ?_, codisjoint_iff_le_sup.2 fun x _ ↦ ?_⟩
  · rw [inf_comm]
    simpa [Module.End.one_eq_id] using
      inf_ker_aeval_mul_le_ker_aeval (f := f) (A := 1) ⟨u, v, huv⟩
  · -- `x = (v * B)(f) x + (u * A)(f) x`, with the summands in `ker A(f)` and `ker B(f)`.
    have hx : aeval f (v * B) x + aeval f (u * A) x = x := by
      rw [add_comm]
      simpa using congrArg (fun g : End R M ↦ g x) (congrArg (aeval f) huv)
    rw [← hx]
    refine Submodule.add_mem_sup ?_ ?_
    · exact range_aeval_mul_eq_ker_aeval huv hf ▸ LinearMap.mem_range_self _ x
    · rw [add_comm] at huv
      exact range_aeval_mul_eq_ker_aeval huv (mul_comm A B ▸ hf) ▸ LinearMap.mem_range_self _ x

end Bezout

section BaseChange

open scoped TensorProduct

/-- Base change commutes with polynomial evaluation on endomorphisms. -/
@[simp]
theorem baseChange_aeval (A : Type*) [Semiring A] [Algebra R A] (f : End R M) (p : R[X]) :
    (aeval f p).baseChange A = aeval (f.baseChange A) p := by
  -- Mathlib has no `apply` simp lemma for `Module.End.baseChangeHom`, so unfold `.ofLinearMap`
  -- definitionally.
  have hbc (g : End R M) : baseChangeHom R A M g = g.baseChange A := rfl
  rw [← hbc, ← aeval_algHom_apply, hbc]

/-- **Local-to-global for polynomial identities.** A polynomial `p` kills `f` if and only if it
kills the base change of `f` to the localization at every maximal ideal. -/
theorem aeval_eq_zero_iff_forall_baseChange_localization
    (Rₚ : ∀ (P : Ideal R) [P.IsMaximal], Type*)
    [∀ (P : Ideal R) [P.IsMaximal], CommSemiring (Rₚ P)]
    [∀ (P : Ideal R) [P.IsMaximal], Algebra R (Rₚ P)]
    [∀ (P : Ideal R) [P.IsMaximal], IsLocalization.AtPrime (Rₚ P) P]
    (f : End R M) (p : R[X]) :
    aeval f p = 0 ↔ ∀ (P : Ideal R) [P.IsMaximal], aeval (f.baseChange (Rₚ P)) p = 0 := by
  refine ⟨fun h P _ ↦ by rw [← baseChange_aeval, h, LinearMap.baseChange_zero], fun h ↦ ?_⟩
  ext x
  refine Module.eq_zero_of_localization_maximal (fun P _ ↦ Rₚ P ⊗[R] M)
    (fun P _ ↦ TensorProduct.mk R (Rₚ P) M 1) _ fun P _ ↦ ?_
  rw [TensorProduct.mk_apply, ← LinearMap.baseChange_tmul, baseChange_aeval, h P,
    LinearMap.zero_apply]

end BaseChange

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A polynomial in the endomorphism induced by `f` on a quotient is induced by the same polynomial
in `f`. -/
@[simp]
theorem aeval_mapQ_mk (f : End R M) (W : Submodule R M) (h : W ≤ W.comap f) (p : R[X]) (u : M) :
    aeval (W.mapQ W f h) p (Submodule.Quotient.mk u) = Submodule.Quotient.mk (aeval f p u) :=
  LinearMap.congr_fun (aeval_comp_of_comp_eq (f := W.mkQ) (W.mapQ_mkQ W f) p) u

/-- A linear map intertwining two endomorphisms with coprime minimal polynomials is zero. -/
theorem eq_zero_of_comp_eq_of_isCoprime_minpoly {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    {f : M →ₗ[R] M₂} {g : End R M} {g₂ : End R M₂} (h : g₂.comp f = f.comp g)
    (hc : IsCoprime (minpoly R g) (minpoly R g₂)) : f = 0 :=
  eq_zero_of_comp_eq_of_isCoprime h (minpoly.aeval R g) (minpoly.aeval R g₂) hc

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

/-- Let `K` be an algebra finite as a module over a commutative ring `k`. An endomorphism of a
`K`-module is killed, on every finitely generated invariant submodule, by a monic polynomial with
coefficients in `k`. -/
theorem exists_monic_forall_aeval_apply_eq_zero {k K M : Type*} [CommRing k] [Ring K] [Algebra k K]
    [Module.Finite k K] [AddCommGroup M] [Module K M] [Module k M] [IsScalarTower k K M]
    {T : End K M} {V : Submodule K M}
    [Module.Finite K V] (hV : ∀ v ∈ V, T v ∈ V) :
    ∃ q : k[X], q.Monic ∧ ∀ v ∈ V, aeval T q v = 0 := by
  let ρ : End K M →ₐ[k] End k M := Algebra.lsmul k k M
  have hρ (S : End K M) (v : M) : ρ S v = S v := by simp [ρ]
  have hV' : ∀ v ∈ V.restrictScalars k, ρ T v ∈ V.restrictScalars k := by
    simpa only [Submodule.restrictScalars_mem, hρ] using hV
  have : Module.Finite k (V.restrictScalars k) :=
    Module.Finite.iff_fg.2 (Module.Finite.iff_fg.1 ‹_›).restrictScalars
  obtain ⟨q, hq, h⟩ := LinearMap.exists_monic_and_aeval_eq_zero k ((ρ T).restrict hV')
  rw [aeval_restrict_eq_zero_iff, aeval_algHom_apply] at h
  refine ⟨q, hq, fun v hv ↦ ?_⟩
  simpa only [LinearMap.mem_ker, hρ] using h ((Submodule.restrictScalars_mem k V v).2 hv)

end Module.End

namespace Polynomial

open Module.End
open scoped TensorProduct

universe w

/-- **Products of elements annihilated by monic polynomials in an endomorphism.** For monic
polynomials `P` and `P'` there is a monic `Q` such that, for every endomorphism `σ` of a commutative
algebra and every `σ`-stable ideal `I`, if `P(σ) x ∈ I` and `P'(σ) y ∈ I`, then
`Q(σ) (x y) ∈ I`. -/
theorem exists_monic_forall_aeval_mul_mem {k : Type*} [CommRing k] {P P' : k[X]} (hP : P.Monic)
    (hP' : P'.Monic) :
    ∃ Q : k[X], Q.Monic ∧ ∀ {R : Type w} [CommRing R] [Algebra k R] (σ : R →ₐ[k] R) {I : Ideal R},
      I ≤ I.comap σ → ∀ {x y : R}, aeval σ.toLinearMap P x ∈ I → aeval σ.toLinearMap P' y ∈ I →
        aeval σ.toLinearMap Q (x * y) ∈ I := by
  -- Modulo `J = (P ⊗ 1, 1 ⊗ P')` the elements `a` and `b` are integral, hence so is `a * b`.
  let a : k[X] ⊗[k] k[X] := X ⊗ₜ 1
  let b : k[X] ⊗[k] k[X] := 1 ⊗ₜ X
  have ha (p : k[X]) : aeval a p = p ⊗ₜ 1 := by
    simpa using
      aeval_algHom_apply (Algebra.TensorProduct.includeLeft : k[X] →ₐ[k] k[X] ⊗[k] k[X]) X p
  have hb (p : k[X]) : aeval b p = 1 ⊗ₜ p := by
    simpa using
      aeval_algHom_apply (Algebra.TensorProduct.includeRight : k[X] →ₐ[k] k[X] ⊗[k] k[X]) X p
  let J : Ideal (k[X] ⊗[k] k[X]) := Ideal.span {P ⊗ₜ 1, 1 ⊗ₜ P'}
  have hPa : IsIntegral k (Ideal.Quotient.mkₐ k J a) := ⟨P, hP, by
    rw [← aeval_def, aeval_algHom_apply, ha]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))⟩
  have hPb : IsIntegral k (Ideal.Quotient.mkₐ k J b) := ⟨P', hP', by
    rw [← aeval_def, aeval_algHom_apply, hb]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))⟩
  obtain ⟨Q, hQ, hQJ⟩ := IsIntegral.mul (A := (k[X] ⊗[k] k[X]) ⧸ J) hPa hPb
  rw [← aeval_def, ← map_mul, aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem] at hQJ
  refine ⟨Q, hQ, fun {R} _ _ σ {I} hI {x y} hx hy ↦ ?_⟩
  -- The linear map `Θ`, `p ⊗ q ↦ p(σ) x * q(σ) y`, carries multiplication by `a * b` to `σ` and `J`
  -- into `I`, and it maps `Q(a * b) ∈ J` to `Q(σ) (x * y)`.
  let ev (z : R) : k[X] →ₗ[k] R := LinearMap.applyₗ z ∘ₗ (aeval σ.toLinearMap).toLinearMap
  let Θ : k[X] ⊗[k] k[X] →ₗ[k] R := TensorProduct.lift ((LinearMap.mul k R).compl₁₂ (ev x) (ev y))
  have hΘ (p q : k[X]) : Θ (p ⊗ₜ q) = aeval σ.toLinearMap p x * aeval σ.toLinearMap q y := by
    simp [Θ, ev]
  have hmul : Θ ∘ₗ Algebra.lmul k _ (a * b) = σ.toLinearMap ∘ₗ Θ :=
    TensorProduct.ext' fun p q ↦ by simp [a, b, hΘ]
  have hstable (p : k[X]) {z : R} (hz : z ∈ I) : aeval σ.toLinearMap p z ∈ I := by
    rw [← Submodule.restrictScalars_mem k] at hz ⊢
    refine aeval_apply_smul_mem_of_le_comap hz p _ fun w hw ↦ ?_
    rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, Submodule.restrictScalars_mem]
    exact Ideal.mem_comap.1 (hI ((Submodule.restrictScalars_mem k I w).1 hw))
  have hJ : ∀ t ∈ J, Θ t ∈ I := by
    have hgen (u : k[X] ⊗[k] k[X]) (hu : ∀ p q, Θ (p ⊗ₜ q * u) ∈ I) (c) : Θ (c * u) ∈ I := by
      induction c with
      | add c₁ c₂ h₁ h₂ => rw [add_mul, map_add]; exact I.add_mem h₁ h₂
      | tmul p q => exact hu p q
    intro t ht
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 ht
    refine map_add Θ _ _ ▸ I.add_mem (hgen _ (fun p q ↦ ?_) c) (hgen _ (fun p q ↦ ?_) d) <;>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hΘ, map_mul, map_mul, mul_apply_eq_comp,
        mul_apply_eq_comp]
    · exact I.mul_mem_right _ (hstable p hx)
    · exact I.mul_mem_left _ (hstable q hy)
  have := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq hmul.symm Q) 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, aeval_algHom_apply] at this
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one] at this
  rw [Algebra.TensorProduct.one_def, hΘ, map_one] at this
  exact this ▸ hJ _ hQJ

end Polynomial
