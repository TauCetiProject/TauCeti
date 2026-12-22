/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.AlgebraicGeometry.EllipticCurve.Modularity.SwitchParameter.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality

/-!
# The parameter open of the elliptic prime switch

Let `E` be a Weierstrass curve and `n` a natural number. The switch parameters of `E` and `n` over
a field are the `t` at which the twist of `E` by `Ψ₂Sq(t)` exists and its marked point `R_t` gives
five distinct points `O, R_t, -R_t, n R_t, -(n R_t)` (`WeierstrassCurve.switchParameterSet`). This
file shows that they are the points of an open subscheme of the affine line, given by one equation.

The point `R_t` is killed by `m` exactly when the division polynomial `ΨSqₘ` of `E` vanishes at
`t`, so `t` is a switch parameter exactly when `ΨSq₂ₙ ΨSqₙ₋₁ ΨSqₙ₊₁` does not vanish at `t`; the
condition `Ψ₂Sq(t) ≠ 0` is included, since `Ψ₂Sq` divides `ΨSq₂ₙ`. This product is
`WeierstrassCurve.switchParameterPolynomial`, defined over any commutative ring and compatible with
base change, and `WeierstrassCurve.switchParameterOpen` is its nonvanishing locus in
`Spec R[X]`. Its points with values in a field `F` are the switch parameters of `E` over `F`
(`WeierstrassCurve.SpecMap_aeval_apply_mem_switchParameterOpen_iff`).

For `E` elliptic over a field and `n ≥ 2` the polynomial is nonzero, so only its finitely many roots
are excluded (`WeierstrassCurve.finite_compl_switchParameterSet`), and over an infinite field there
are infinitely many switch parameters (`WeierstrassCurve.infinite_switchParameterSet`).

## Main definitions and results

* `WeierstrassCurve.switchParameterPolynomial`: the polynomial `ΨSq₂ₙ ΨSqₙ₋₁ ΨSqₙ₊₁`.
* `WeierstrassCurve.mem_switchParameterSet_iff_eval_ne_zero`: the switch parameters are the
  elements at which it does not vanish.
* `WeierstrassCurve.switchParameterPolynomial_ne_zero`: it is nonzero for `E` elliptic and `n ≥ 2`.
* `WeierstrassCurve.finite_compl_switchParameterSet`: for `E` elliptic and `n ≥ 2`, all but
  finitely many `t` are switch parameters.
* `WeierstrassCurve.infinite_switchParameterSet` and `WeierstrassCurve.nonempty_switchParameterSet`:
  over an infinite field there are infinitely many switch parameters.
* `WeierstrassCurve.switchParameterOpen`: the open subscheme of the affine line it defines.
* `WeierstrassCurve.nonempty_switchParameterOpen`: it is nonempty for `E` elliptic and `n ≥ 2`.

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, 4 October 2026, §3,
  before Lemma 3.1, p. 5.
-/

public section

open Polynomial AlgebraicGeometry

universe u

namespace WeierstrassCurve

section Polynomial

variable {R : Type*} [CommRing R] (E : WeierstrassCurve R) (n : ℕ)

/-- **The polynomial of the switch parameters**, `ΨSq₂ₙ ΨSqₙ₋₁ ΨSqₙ₊₁`. Over a field of
characteristic other than `2`, the switch parameters of `E` and `n` are the elements at which it
does not vanish (`mem_switchParameterSet_iff_eval_ne_zero`). -/
noncomputable def switchParameterPolynomial : R[X] :=
  E.ΨSq (2 * n : ℕ) * E.ΨSq (n - 1 : ℕ) * E.ΨSq (n + 1 : ℕ)

/-- Unfolding `switchParameterPolynomial`. -/
theorem switchParameterPolynomial_def : E.switchParameterPolynomial n =
    E.ΨSq (2 * n : ℕ) * E.ΨSq (n - 1 : ℕ) * E.ΨSq (n + 1 : ℕ) :=
  (rfl)

/-- The polynomial of the switch parameters commutes with base change. -/
@[simp]
theorem map_switchParameterPolynomial {S : Type*} [CommRing S] (f : R →+* S) :
    (E.map f).switchParameterPolynomial n = (E.switchParameterPolynomial n).map f := by
  simp only [switchParameterPolynomial_def, map_ΨSq, Polynomial.map_mul]

/-- The value at `t : A` of the polynomial of the switch parameters of `E⁄A` is the value at `t` of
that of `E`. -/
theorem eval_baseChange_switchParameterPolynomial {A : Type*} [CommRing A] [Algebra R A] (t : A) :
    ((E.baseChange A).switchParameterPolynomial n).eval t =
      aeval t (E.switchParameterPolynomial n) := by
  rw [WeierstrassCurve.baseChange, map_switchParameterPolynomial, eval_map_algebraMap]

/-- `Ψ₂Sq` divides the polynomial of the switch parameters, so the twist by `Ψ₂Sq(t)` is defined at
every switch parameter `t`. -/
theorem Ψ₂Sq_dvd_switchParameterPolynomial : E.Ψ₂Sq ∣ E.switchParameterPolynomial n := by
  refine (Dvd.intro_left (E.preΨ' (2 * n) ^ 2) ?_).mul_right _ |>.mul_right _
  rw [ΨSq_ofNat, ite_eq_left (even_two_mul n)]

end Polynomial

section Field

variable {K : Type*} [Field K] {E : WeierstrassCurve K} {n : ℕ}

/-- **The switch parameters are the nonzeros of `switchParameterPolynomial`.** -/
theorem mem_switchParameterSet_iff_eval_ne_zero [NeZero (2 : K)] [DecidableEq K] {t : K} :
    t ∈ E.switchParameterSet n ↔ (E.switchParameterPolynomial n).eval t ≠ 0 := by
  rw [mem_switchParameterSet_iff_nsmul_ne_zero, switchParameterPolynomial_def, eval_mul, eval_mul,
    mul_ne_zero_iff, mul_ne_zero_iff, and_assoc]
  simp only [ne_eq, nsmul_quadraticTwistAtPoint_eq_zero_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun h0 ↦ h.1 ?_, h⟩⟩
  rw [ΨSq_ofNat, ite_eq_left (even_two_mul n), eval_mul, h0, mul_zero]

/-- The polynomial of the switch parameters is nonzero, for `E` elliptic and `n ≥ 2`. -/
theorem switchParameterPolynomial_ne_zero [E.IsElliptic] (hn : 2 ≤ n) :
    E.switchParameterPolynomial n ≠ 0 := by
  have h {m : ℕ} (hm : m ≠ 0) : E.ΨSq m ≠ 0 :=
    E.ΨSq_ne_zero_of_Δ_ne_zero E.isUnit_Δ.ne_zero (by exact_mod_cast hm)
  exact mul_ne_zero (mul_ne_zero (h (by omega)) (h (by omega))) (h (by omega))

section Finiteness

variable [NeZero (2 : K)] [DecidableEq K] [E.IsElliptic]

/-- **All but finitely many `t` are switch parameters**, for `E` elliptic and `n ≥ 2`: the others
are the roots of `switchParameterPolynomial`. -/
theorem finite_compl_switchParameterSet (hn : 2 ≤ n) : (E.switchParameterSet n)ᶜ.Finite :=
  (finite_setOfPred_isRoot (switchParameterPolynomial_ne_zero hn)).subset fun _ ht ↦
    not_not.mp (mem_switchParameterSet_iff_eval_ne_zero.not.mp ht)

/-- **There are infinitely many switch parameters** over an infinite field, for `E` elliptic and
`n ≥ 2`. -/
theorem infinite_switchParameterSet [Infinite K] (hn : 2 ≤ n) :
    (E.switchParameterSet n).Infinite := by
  simpa using (finite_compl_switchParameterSet hn).infinite_compl

/-- **Switch parameters exist** over an infinite field, for `E` elliptic and `n ≥ 2`. -/
theorem nonempty_switchParameterSet [Infinite K] (hn : 2 ≤ n) :
    (E.switchParameterSet n).Nonempty :=
  (infinite_switchParameterSet hn).nonempty

end Finiteness

end Field

section Open

variable {R : Type u} [CommRing R] (E : WeierstrassCurve R) (n : ℕ)

/-- **The switch parameter open**: the open subscheme of the affine line `Spec R[X]` on which
`switchParameterPolynomial` does not vanish. Its points with values in a field of characteristic
other than `2` are the switch parameters of `E` and `n`
(`SpecMap_aeval_apply_mem_switchParameterOpen_iff`): the `t` with `Ψ₂Sq(t) ≠ 0` for which the
five points `O, R_t, -R_t, n R_t, -(n R_t)` of the twist of `E` at `t` are pairwise distinct. -/
noncomputable def switchParameterOpen : (Spec (.of R[X])).Opens :=
  PrimeSpectrum.basicOpen (E.switchParameterPolynomial n)

/-- Unfolding `switchParameterOpen`. -/
theorem switchParameterOpen_def :
    E.switchParameterOpen n = PrimeSpectrum.basicOpen (E.switchParameterPolynomial n) :=
  (rfl)

variable {E n}

/-- A point of the affine line lies in the switch parameter open exactly when
`switchParameterPolynomial` does not vanish there. -/
@[simp]
theorem mem_switchParameterOpen {x : Spec (.of R[X])} :
    x ∈ E.switchParameterOpen n ↔ E.switchParameterPolynomial n ∉ x.asIdeal := by
  rw [switchParameterOpen_def]
  exact PrimeSpectrum.mem_basicOpen _ _

/-- **The switch parameter open commutes with base change**: for `f : R →+* R'`, the open of
`E.map f` is the preimage of that of `E` under the induced morphism of affine lines. -/
theorem SpecMap_mapRingHom_preimage_switchParameterOpen {R' : Type u} [CommRing R'] (f : R →+* R') :
    Spec.map (CommRingCat.ofHom (mapRingHom f)) ⁻¹ᵁ E.switchParameterOpen n =
      (E.map f).switchParameterOpen n := by
  ext x
  have hx := (congrArg PrimeSpectrum.asIdeal
    (Spec.map_apply (CommRingCat.ofHom (mapRingHom f)) x)).trans (PrimeSpectrum.comap_asIdeal _ x)
  rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage, mem_switchParameterOpen,
    mem_switchParameterOpen, map_switchParameterPolynomial, hx, Ideal.mem_comap,
    CommRingCat.hom_ofHom, coe_mapRingHom]

/-- **The points of the switch parameter open are the switch parameters**: for a field `F` over
`R` of characteristic other than `2`, the `F`-point `t` of the affine line lies in the switch
parameter open of `E` exactly when `t` is a switch parameter of `E⁄F`. -/
theorem SpecMap_aeval_apply_mem_switchParameterOpen_iff {F : Type u} [Field F] [DecidableEq F]
    [NeZero (2 : F)] [Algebra R F] {t : F} (p : Spec (.of F)) :
    Spec.map (CommRingCat.ofHom (aeval (R := R) t).toRingHom) p ∈ E.switchParameterOpen n ↔
      t ∈ (E.baseChange F).switchParameterSet n := by
  have hp : p.asIdeal = ⊥ := (Ideal.eq_bot_or_top _).resolve_right p.isPrime.ne_top
  have hp' := (congrArg PrimeSpectrum.asIdeal
    (Spec.map_apply (CommRingCat.ofHom (aeval (R := R) t).toRingHom) p)).trans
      (PrimeSpectrum.comap_asIdeal _ p)
  rw [mem_switchParameterSet_iff_eval_ne_zero, mem_switchParameterOpen, hp', Ideal.mem_comap, hp,
    Ideal.mem_bot, CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    eval_baseChange_switchParameterPolynomial]

/-- **The switch parameter open is nonempty**, for `E` an elliptic curve over a field and
`n ≥ 2`. -/
theorem nonempty_switchParameterOpen {K : Type u} [Field K] {E : WeierstrassCurve K} [E.IsElliptic]
    (hn : 2 ≤ n) : (E.switchParameterOpen n : Set (Spec (.of K[X]))).Nonempty :=
  ⟨(⊥ : PrimeSpectrum K[X]), mem_switchParameterOpen.mpr <| by
    rw [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
    exact switchParameterPolynomial_ne_zero hn⟩

end Open

end WeierstrassCurve
