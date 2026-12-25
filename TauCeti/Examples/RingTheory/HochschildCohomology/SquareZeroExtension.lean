/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.HochschildCohomology.CupProduct.Derivations
public import TauCeti.RingTheory.HochschildCohomology.SquareZeroExtension.Commutative
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.HochschildCohomology.Separable

/-!
# Examples of twisted square-zero extensions

* For the dual numbers `k[ε]` and the module `k` on which `ε` acts as zero, the cocycle
  `f(a + b ε, a' + b' ε) = b b'` gives the extension `k[X] / (X³) → k[ε]`
  (`TauCeti.DualNumberExtension.quotientEquiv`). For nonzero `k` the projection has no algebra
  section, so the class of the extension is not zero, both in `HH²(k[ε], k)` and in
  `Exal k k[ε] k`.
* On `k[X]` with coefficients in `k`, on which `X` acts as zero, the cochain
  `f(p, q) = p₁ q₂` in the coefficients of `p` and `q` is not a cocycle, and the twisted
  multiplication is not associative (`TauCeti.PolynomialCochain.mul_mul_ne`).
* On `k[X]`, the coboundary of `p ↦ p₀` is a cocycle `f` with `f(1, 1) = 1`. For nonzero `k` the
  element `(1, 0)` is not the unit of the extension twisted by `f`
  (`TauCeti.inl_one_ne_one_constantCoeffCoboundary`).
* If the structure map `R → A` is surjective, then `1 ⊗ 1` is a separability idempotent and
  `HH²(A, M) = 0`. This applies to `R = ℤ` and `A = M = ℤ/2`, where nevertheless
  `ℤ/4 → ℤ/2` is a square-zero extension of `ℤ/2` by `ℤ/2` which does not split
  (`TauCeti.zmodFourSquareZeroExtension`). It has no `ℤ`-linear section, so it does
  not contradict the classification of the linearly split extensions by `HH²`.
* On `k[X, Y]`, the cup product of the derivations `∂/∂X` and `∂/∂Y` is a cocycle whose twisted
  extension is not commutative for nonzero `k`, so its class in `HH²(k[X, Y], k[X, Y])` is not zero
  (`TauCeti.mk_cupPDeriv_ne_zero`).
-/

public section

noncomputable section

open MulOpposite Polynomial

namespace TauCeti

section Augmentation

variable {k B : Type*} [CommRing k] [CommRing B]

/-- The right action of a commutative ring `B` on `k` through a ring homomorphism `e : B → k`. -/
abbrev augmentationModuleOp (e : B →+* k) : Module Bᵐᵒᵖ k :=
  Module.compHom k (e.fromOpposite fun _ _ ↦ .all _ _)

end Augmentation

/-! ### The extension `k[X] / (X³)` of the dual numbers -/

namespace DualNumberExtension

variable (k : Type*) [CommRing k]

attribute [local instance] TrivSqZeroExt.algebraBase

/-- The right action of the dual numbers on `k` for which `ε` acts as zero. -/
local instance moduleOp : Module (DualNumber k)ᵐᵒᵖ k :=
  augmentationModuleOp (TrivSqZeroExt.fstHom k k k).toRingHom

variable {k} in
private theorem smul_eq (x : DualNumber k) (c : k) : x • c = x.fst * c :=
  rfl

variable {k} in
private theorem op_smul_eq (x : DualNumber k) (c : k) : op x • c = x.fst * c :=
  rfl

local instance isCentralScalar : IsCentralScalar (DualNumber k) k where
  op_smul_eq_smul _ _ := rfl

local instance isScalarTower_op : IsScalarTower k (DualNumber k)ᵐᵒᵖ k where
  smul_assoc r x c := by
    induction x with
    | h x => rw [← op_smul, op_smul_eq, op_smul_eq, TrivSqZeroExt.fst_smul, smul_mul_assoc]

/-- The `2`-cochain `f(a + b ε, a' + b' ε) = b b'` of the dual numbers with coefficients in `k`, on
which `ε` acts as zero. -/
def cochain : (Fin 2 → DualNumber k) →ₘₗ[k] k :=
  (MultilinearMap.mkPiAlgebra k (Fin 2) k).compLinearMap fun _ ↦ TrivSqZeroExt.sndHom k k

@[simp]
theorem cochain_apply (x y : DualNumber k) : cochain k ![x, y] = x.snd * y.snd := by
  simp [cochain]

/-- The cochain `f(a + b ε, a' + b' ε) = b b'` is a cocycle. -/
def cocycle : hochschildBimoduleCocycles k (DualNumber k) k 2 :=
  ⟨cochain k, (mem_hochschildBimoduleCocycles_two_iff _).2 fun a b c ↦ by
    simp only [cochain_apply, smul_eq, op_smul_eq, TrivSqZeroExt.snd_mul, smul_eq_mul,
      op_smul_eq_mul]
    ring⟩

@[simp]
theorem coe_cocycle : (cocycle k).val = cochain k :=
  (rfl)

/-- The projection of the twisted extension of `k[ε]` has no algebra section. -/
theorem not_exists_section [Nontrivial k] :
    ¬ ∃ s : DualNumber k →ₐ[k] TwistedSqZeroExt (cocycle k).val, ∀ x, (s x).fst = x := by
  rintro ⟨s, hs⟩
  -- A section sends `ε` to some `(ε, c)`, whose square is `(0, 1)`, although `ε² = 0`.
  have h := congrArg TwistedSqZeroExt.snd (map_mul s DualNumber.eps DualNumber.eps)
  rw [DualNumber.eps_mul_eps, map_zero, TwistedSqZeroExt.snd_mul, hs] at h
  simp [smul_eq] at h

/-- For nonzero `k`, the cocycle of the extension `k[X] / (X³) → k[ε]` has a nonzero class in
`HH²(k[ε], k)`. -/
theorem mk_cocycle_ne_zero [Nontrivial k] :
    hochschildBimoduleCohomology.mk k (DualNumber k) k 2 (cocycle k) ≠ 0 := by
  rw [Ne, hochschildBimoduleCohomology.mk_eq_zero_iff, ← TwistedSqZeroExt.exists_section_iff]
  exact not_exists_section k

/-- The extension of `k[ε]` by `k` twisted by the symmetric cocycle `f` is commutative. -/
theorem ofCocycle_mul_comm (x y : (LinearlySplitSqZeroExt.ofCocycle (cocycle k)).Carrier) :
    x * y = y * x :=
  (LinearlySplitSqZeroExt.mul_comm_iff_of_mk_eq _
    (LinearlySplitSqZeroExt.cohomologyClass_ofCocycle _).symm).2
    (fun a b ↦ by simp [mul_comm]) x y

/-- For nonzero `k`, the class of the extension `k[X] / (X³) → k[ε]` in `Exal k k[ε] k` is not
zero. -/
theorem extensionClass_ofCocycle_ne_zero [Nontrivial k] :
    ((LinearlySplitSqZeroExt.ofCocycle (cocycle k)).toSquareZeroExtension
      (ofCocycle_mul_comm k)).extensionClass ≠ 0 := by
  rw [Ne, LinearlySplitSqZeroExt.extensionClass_toSquareZeroExtension_eq_zero_iff,
    LinearlySplitSqZeroExt.cohomologyClass_ofCocycle]
  exact mk_cocycle_ne_zero k

/-- The element `t = (ε, 0)` of the twisted extension. -/
private abbrev t : TwistedSqZeroExt (cocycle k).val :=
  TwistedSqZeroExt.inl _ DualNumber.eps

private theorem t_pow_two : t k ^ 2 = TwistedSqZeroExt.inr _ 1 := by
  rw [pow_two]
  ext <;> simp

private theorem t_pow_add_three (n : ℕ) : t k ^ (n + 3) = 0 := by
  rw [pow_add, pow_succ _ 2, t_pow_two, TwistedSqZeroExt.inr_mul]
  simp [smul_eq]

/-- The homomorphism `k[X] → k[ε] ⊕_f k` with `X ↦ (ε, 0)` reads off the first three
coefficients. -/
theorem aeval_inl_eps (p : k[X]) :
    aeval (TwistedSqZeroExt.inl (cocycle k).val DualNumber.eps) p =
      ⟨.inl (p.coeff 0) + .inr (p.coeff 1), p.coeff 2⟩ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext <;> simp
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def]
    match n with
    | 0 => ext <;> simp
    | 1 => ext <;> simp [coeff_monomial]
    | 2 =>
      rw [t_pow_two]
      ext <;> simp [coeff_monomial]
    | n + 3 =>
      rw [t_pow_add_three]
      ext <;> simp [coeff_monomial]

private theorem aeval_surjective :
    Function.Surjective (aeval (R := k) (TwistedSqZeroExt.inl (cocycle k).val DualNumber.eps)) :=
  fun x ↦ ⟨C x.fst.fst + C x.fst.snd * X + C x.snd * X ^ 2, by
    rw [aeval_inl_eps]
    ext <;> simp [coeff_X, coeff_C, coeff_X_pow]⟩

private theorem ker_aeval :
    RingHom.ker (aeval (R := k) (TwistedSqZeroExt.inl (cocycle k).val DualNumber.eps) :
      k[X] →+* TwistedSqZeroExt (cocycle k).val) = Ideal.span {X ^ 3} := by
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_pow_dvd_iff, RingHom.coe_coe, aeval_inl_eps]
  simp only [TwistedSqZeroExt.ext_iff, TrivSqZeroExt.ext_iff, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inr, TwistedSqZeroExt.fst_zero, TwistedSqZeroExt.snd_zero,
    TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, add_zero, zero_add]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩ d hd
    interval_cases d <;> assumption
  · exact fun h ↦ ⟨⟨h 0 (by lia), h 1 (by lia)⟩, h 2 (by lia)⟩

/-- The extension of `k[ε]` by `k` twisted by `f(a + b ε, a' + b' ε) = b b'` is `k[X] / (X³)`, the
class of `X` corresponding to `(ε, 0)`. -/
def quotientEquiv :
    (k[X] ⧸ Ideal.span {(X : k[X]) ^ 3}) ≃ₐ[k] TwistedSqZeroExt (cocycle k).val :=
  (Ideal.quotientEquivAlgOfEq k (ker_aeval k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (aeval_surjective k))

@[simp]
theorem quotientEquiv_mk (p : k[X]) :
    quotientEquiv k (Ideal.Quotient.mk _ p) = ⟨.inl (p.coeff 0) + .inr (p.coeff 1), p.coeff 2⟩ :=
  aeval_inl_eps k p

end DualNumberExtension

/-! ### A cochain that is not a cocycle -/

namespace PolynomialCochain

variable (k : Type*) [CommRing k]

/-- The action of `k[X]` on `k` for which `X` acts as zero. -/
local instance moduleLeft : Module k[X] k := Module.compHom k constantCoeff

/-- The right action of `k[X]` on `k` for which `X` acts as zero. -/
local instance moduleOp : Module k[X]ᵐᵒᵖ k := augmentationModuleOp constantCoeff

/-- The `2`-cochain `f(p, q) = p₁ q₂` on `k[X]`, in the coefficients `p₁` of `X` in `p` and `q₂` of
`X²` in `q`, with coefficients in `k`. -/
def cochain : (Fin 2 → k[X]) →ₘₗ[k] k :=
  (MultilinearMap.mkPiAlgebra k (Fin 2) k).compLinearMap ![lcoeff k 1, lcoeff k 2]

@[simp]
theorem cochain_apply (p q : k[X]) : cochain k ![p, q] = p.coeff 1 * q.coeff 2 := by
  simp [cochain]

/-- The multiplication twisted by the cochain `f(p, q) = p₁ q₂` is not associative at
`(X, 0)`: the product `((X, 0) (X, 0)) (X, 0)` is `(X³, 0)` and `(X, 0) ((X, 0) (X, 0))` is
`(X³, 1)`. -/
theorem mul_mul_ne [Nontrivial k] :
    let t := TwistedSqZeroExt.inl (cochain k) X
    t * t * t ≠ t * (t * t) := by
  intro t h
  have h₂ := congrArg TwistedSqZeroExt.snd h
  simp [t, coeff_X, ← pow_two, coeff_X_pow] at h₂

end PolynomialCochain

/-! ### A coboundary that is not normalized -/

section NotNormalized

variable (k : Type*) [CommRing k]

/-- The coboundary of the linear map `p ↦ p₀` from `k[X]` to itself, which sends `1` to `1` and
`X ^ n` to `0` for `n ≥ 1`, as a cocycle. -/
def constantCoeffCoboundary : hochschildBimoduleCocycles k k[X] k[X] 2 :=
  ⟨hochschildBimoduleCoboundary k k[X] k[X] 1 (MultilinearMap.ofSubsingleton (RingHom.id k) _ _ 0
      (Algebra.linearMap k k[X] ∘ₗ lcoeff k 0)),
    hochschildBimoduleCoboundaries_le_hochschildBimoduleCocycles k _ _ 2
      (mem_hochschildBimoduleCoboundaries_succ_iff.2 ⟨_, rfl⟩)⟩

theorem constantCoeffCoboundary_apply (p q : k[X]) :
    (constantCoeffCoboundary k).val ![p, q] =
      p * C (q.coeff 0) - C (p.coeff 0 * q.coeff 0) + C (p.coeff 0) * q := by
  simp [constantCoeffCoboundary, hochschildBimoduleCoboundary_ofSubsingleton, mul_coeff_zero,
    -hochschildBimoduleCoboundary_apply]

/-- For a cocycle that is not normalized, `(1, 0)` need not be the unit of the twisted
extension. -/
theorem inl_one_ne_one_constantCoeffCoboundary [Nontrivial k] :
    TwistedSqZeroExt.inl (constantCoeffCoboundary k).val 1 ≠ 1 := by
  rw [Ne, TwistedSqZeroExt.inl_one_eq_one_iff, constantCoeffCoboundary_apply]
  simp

end NotNormalized

/-! ### Algebras with surjective structure map -/

/-- `HH²(R, M) = 0` for every module `M` over the ground ring `R`. -/
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] : Subsingleton (hochschildBimoduleCohomology R R M 2) :=
  hochschildBimoduleCohomology.subsingleton_succ_of_isSeparabilityIdempotent M
    (isSeparabilityIdempotent_one_tmul_one R) 1

/-- The square-zero extension `ℤ/4 → ℤ/2` of commutative rings, with `ℤ/2` identified with the
kernel `{0, 2}` by `1 ↦ 2`. -/
def zmodFourSquareZeroExtension : SquareZeroExtension ℤ (ZMod 2) (ZMod 2) where
  Ring := ZMod 4
  π := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toIntAlgHom
  π_surjective := by decide
  ι := .mk' (fun a ↦ if a = 0 then 0 else 2) (by decide)
  ι_injective := by decide
  exact := by
    simp only [Function.Exact, Set.mem_range]
    decide
  mul_ι := by decide

/-- The projection `ℤ/4 → ℤ/2` has no `ℤ`-linear section. -/
theorem not_exists_linear_section_zmodFourSquareZeroExtension :
    ¬ ∃ s : ZMod 2 →ₗ[ℤ] zmodFourSquareZeroExtension.Ring,
      ∀ a, zmodFourSquareZeroExtension.π (s a) = a := by
  rintro ⟨s, hs⟩
  have h2 : s 1 + s 1 = 0 := by
    rw [← map_add, show (1 + 1 : ZMod 2) = 0 by decide, map_zero]
  have key : ∀ x : ZMod 4, x + x = 0 →
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = 0 := by decide
  exact absurd ((hs 1).symm.trans (key _ h2)) (by decide)

/-- The class of `ℤ/4 → ℤ/2` in `Exal` is not zero, although `HH²(ℤ/2, ℤ/2) = 0` over `ℤ`
(`TauCeti.subsingleton_hochschildBimoduleCohomology_two_zmod`): the classification by `HH²`
needs the linear section. -/
theorem extensionClass_zmodFourSquareZeroExtension_ne_zero :
    zmodFourSquareZeroExtension.extensionClass ≠ 0 := by
  rw [Ne, SquareZeroExtension.extensionClass_eq_zero_iff]
  exact fun ⟨s⟩ ↦ not_exists_linear_section_zmodFourSquareZeroExtension
    ⟨s.toAlgHom.toLinearMap, s.π_toAlgHom⟩

/-- Over `ℤ`, the Hochschild cohomology `HH²(ℤ/2, ℤ/2)` is zero. -/
theorem subsingleton_hochschildBimoduleCohomology_two_zmod :
    Subsingleton (hochschildBimoduleCohomology ℤ (ZMod 2) (ZMod 2) 2) :=
  hochschildBimoduleCohomology.subsingleton_succ_of_isSeparabilityIdempotent _
    (isSeparabilityIdempotent_one_tmul_one_of_surjective ZMod.intCast_surjective) 1

/-! ### A noncommutative extension of `k[X, Y]` -/

section Plane

variable (k : Type*) [CommRing k]

/-- The cup product of `∂/∂X` and `∂/∂Y`, as a Hochschild `2`-cocycle of `k[X, Y]`:
`f(p, q) = (∂p/∂X) (∂q/∂Y)`. -/
def cupPDeriv :
    hochschildBimoduleCocycles k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) 2 :=
  ⟨cupDerivations fun i ↦ MvPolynomial.pderiv i, cupDerivations_mem_cocycles _⟩

@[simp]
theorem cupPDeriv_apply (p q : MvPolynomial (Fin 2) k) :
    (cupPDeriv k).val ![p, q] = MvPolynomial.pderiv 0 p * MvPolynomial.pderiv 1 q := by
  simp [cupPDeriv]

variable [Nontrivial k]

private theorem not_symmetric :
    ¬ ∀ p q, (cupPDeriv k).val ![p, q] = (cupPDeriv k).val ![q, p] := fun h ↦ by
  simpa [MvPolynomial.pderiv_X] using h (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- The extension of `k[X, Y]` twisted by the cup product of `∂/∂X` and `∂/∂Y` is not
commutative. -/
theorem not_mul_comm_cupPDeriv :
    ¬ ∀ x y : TwistedSqZeroExt (cupPDeriv k).val, x * y = y * x := by
  rw [TwistedSqZeroExt.mul_comm_iff]
  exact not_symmetric k

/-- For nonzero `k`, the class of the cup product of `∂/∂X` and `∂/∂Y` in
`HH²(k[X, Y], k[X, Y])` is not zero. -/
theorem mk_cupPDeriv_ne_zero : hochschildBimoduleCohomology.mk k _ _ 2 (cupPDeriv k) ≠ 0 := by
  rw [Ne, hochschildBimoduleCohomology.mk_eq_zero_iff]
  exact fun h ↦ not_symmetric k (apply_swap_of_mem_hochschildBimoduleCoboundaries_two h)

end Plane

end TauCeti
