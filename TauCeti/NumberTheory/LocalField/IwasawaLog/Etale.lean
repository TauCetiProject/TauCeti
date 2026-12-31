/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.LocalField.IwasawaLog.Basic
public import TauCeti.RingTheory.Artinian.EquivPi
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import TauCeti.NumberTheory.Padics.Complex.IwasawaLog
import TauCeti.NumberTheory.LocalField.RingHom.Padic
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# The Iwasawa logarithm of a finite étale `ℚ_[p]`-algebra

A finite étale `ℚ_[p]`-algebra `Q`, such as `K ⊗[ℚ] ℚ_[p]` for a number field `K`, is a finite
product of finite field extensions of `ℚ_[p]`. Since `ℚ_[p]` has characteristic zero these are
exactly the finite reduced `ℚ_[p]`-algebras, which are the hypotheses used here. The logarithm
`TauCeti.etaleIwasawaLog p Q` is the Iwasawa logarithm (the branch with `log p = 0`) applied in
each residue field `Q ⧸ m`, the components of `IsArtinianRing.equivPi`. The quotient `Q ⧸ m`
comes with no norm instance, so the construction uses its spectral norm, the unique multiplicative
norm extending that of `ℚ_[p]`. Every `ℚ_[p]`-algebra homomorphism from `Q` to a normed field with
an Iwasawa logarithm carries `TauCeti.etaleIwasawaLog` to that logarithm, and the homomorphisms
into `ℂ_[p]` determine it.

Because it is computed componentwise, `TauCeti.etaleIwasawaLog` is additive on units only: an
element of a product algebra can be nonzero without being a unit.

The main theorem is the semilocal norm–trace identity: for finite étale `ℚ_[p]`-algebras `A` and
`B` with `B` an `A`-algebra, `log (N_{B/A} u) = Tr_{B/A} (log u)` for every unit `u` of `B`. The
content is the case where `B` is free over `A`. Otherwise `Algebra.norm` is `1` and
`Algebra.trace` is `0`, so both sides vanish, and the norm of a locally free algebra of nonconstant
rank is not covered. The free case reduces, through the base change of `B` to each residue field of
`A`, to the case of a field `A`, and then to the case of fields,
`TauCeti.localIwasawaLog_norm_eq_trace`.

## Main definitions

* `TauCeti.etaleIwasawaLog`: the componentwise Iwasawa logarithm of a finite étale
  `ℚ_[p]`-algebra.
* `TauCeti.etaleIwasawaLogHom`: its restriction to the units, as a homomorphism to the additive
  group.

## Main results

* `TauCeti.IsIwasawaLog.map_algHom_etaleIwasawaLog` and `TauCeti.eq_etaleIwasawaLog_iff`:
  compatibility with embeddings into normed fields, and the characterization by the embeddings
  into `ℂ_[p]`.
* `TauCeti.etaleIwasawaLog_eq_localIwasawaLog` and
  `TauCeti.etaleIwasawaLog_eq_finiteExtensionIwasawaLog`: on a field it is the Iwasawa logarithm
  already defined there.
* `TauCeti.map_etaleIwasawaLog`, `TauCeti.etaleIwasawaLog_pi_apply` and
  `TauCeti.etaleIwasawaLog_prodMk`: it commutes with ring homomorphisms, in particular with the
  projections of a finite product.
* `TauCeti.etaleIwasawaLog_mul`, `TauCeti.etaleIwasawaLog_neg`, `TauCeti.etaleIwasawaLog_pow`,
  `TauCeti.etaleIwasawaLog_inv`, `TauCeti.etaleIwasawaLog_natCast_p` and
  `TauCeti.etaleIwasawaLog_eq_zero_of_pow_eq_one`: it is additive on units, even, turns powers into
  multiples and inverses of units into negatives, and vanishes at `p` and on roots of unity.
* `TauCeti.etaleIwasawaLog_norm_eq_trace`: the logarithm takes norms to traces.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  [arXiv:2412.04241v2](https://arxiv.org/abs/2412.04241v2), §3.1, for the componentwise
  logarithm on `K ⊗ ℚ_p`.
* A. Besser, R. de Jeu, *The syntomic regulator for the K-theory of fields*, Ann. Sci. École
  Norm. Sup. (4) 36 (2003), §1, for the Galois equivariance of the logarithm.
-/

public section

open IsArtinianRing

namespace TauCeti

attribute [local instance] Ideal.Quotient.field

variable (p : ℕ) [Fact p.Prime]

section Def

variable (Q : Type*) [CommRing Q] [Algebra ℚ_[p] Q] [Module.Finite ℚ_[p] Q] [IsReduced Q]

/-- The Iwasawa logarithm of a finite étale `ℚ_[p]`-algebra `Q`, given as a finite reduced
`ℚ_[p]`-algebra: the element whose component in each residue field `Q ⧸ m` is the Iwasawa
logarithm of the component of `x`. A component equal to `0` has logarithm `0`. -/
noncomputable def etaleIwasawaLog (x : Q) : Q :=
  have : IsArtinianRing Q := .of_finite ℚ_[p] Q
  (equivPi Q).symm fun m ↦
    let _ := spectralNorm.normedField ℚ_[p] (Q ⧸ m.asIdeal)
    localIwasawaLog p (Q ⧸ m.asIdeal) (Ideal.Quotient.mk m.asIdeal x)

variable {Q}

variable {p} in
/-- An Iwasawa logarithm `L` of a normed extension `E` of `ℚ_[p]` restricts along every
`ℚ_[p]`-algebra homomorphism `f : Q → E` to the logarithm of `Q`. -/
theorem IsIwasawaLog.map_algHom_etaleIwasawaLog {E : Type*} [NormedField E]
    [NormedAlgebra ℚ_[p] E] {L : E → E} (hL : IsIwasawaLog p L) (f : Q →ₐ[ℚ_[p]] E) (x : Q) :
    f (etaleIwasawaLog p Q x) = L (f x) := by
  have : IsArtinianRing Q := .of_finite ℚ_[p] Q
  have := RingHom.ker_isPrime (f : Q →+* E)
  -- `f` factors through the residue field of its kernel, a finite extension of `ℚ_[p]`.
  let m : MaximalSpectrum Q := ⟨RingHom.ker (f : Q →+* E), isMaximal_of_isPrime _⟩
  let g : Q ⧸ m.asIdeal →ₐ[ℚ_[p]] E :=
    Ideal.Quotient.liftₐ m.asIdeal f fun _ h ↦ (RingHom.mem_ker).1 h
  have hg (y : Q) : g (Ideal.Quotient.mk m.asIdeal y) = f y := Ideal.Quotient.lift_mk _ _ _
  let _ := spectralNorm.normedField ℚ_[p] (Q ⧸ m.asIdeal)
  let _ := spectralNorm.normedAlgebra ℚ_[p] (Q ⧸ m.asIdeal)
  rw [← hg, ← hg, etaleIwasawaLog, mk_equivPi_symm]
  exact hL.map_algHom_of_finiteDimensional g _

/-- The logarithm is characterized by its values under the `ℚ_[p]`-embeddings into `ℂ_[p]`:
`y` is the logarithm of `x` exactly when each embedding carries `y` to the Iwasawa logarithm of
the image of `x`. -/
theorem eq_etaleIwasawaLog_iff {x y : Q} :
    y = etaleIwasawaLog p Q x ↔
      ∀ f : Q →ₐ[ℚ_[p]] ℂ_[p], f y = localIwasawaLog p ℂ_[p] (f x) := by
  have hL := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padicComplex p)
  refine ⟨fun h f ↦ h ▸ hL.map_algHom_etaleIwasawaLog f x, fun h ↦ ?_⟩
  have : IsArtinianRing Q := .of_finite ℚ_[p] Q
  refine (equivPi Q).injective (funext fun m ↦ ?_)
  simp only [equivPi_apply]
  -- Inferring torsion-freeness through the completion exhausts instance search.
  have : Module.IsTorsionFree ℚ_[p] ℂ_[p] := DivisionSemiring.to_moduleIsTorsionFree
  -- Each residue field embeds in `ℂ_[p]`, and these embeddings separate the components.
  let ι : Q ⧸ m.asIdeal →ₐ[ℚ_[p]] ℂ_[p] := IsAlgClosed.lift
  let f := ι.comp (Ideal.Quotient.mkₐ ℚ_[p] m.asIdeal)
  refine ι.toRingHom.injective ?_
  exact (h f).trans (hL.map_algHom_etaleIwasawaLog f x).symm

/-- On a finite normed extension of `ℚ_[p]`, the étale logarithm is `localIwasawaLog`. -/
theorem etaleIwasawaLog_eq_localIwasawaLog {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (x : K) : etaleIwasawaLog p K x = localIwasawaLog p K x :=
  (isIwasawaLog_localIwasawaLog_of_finiteDimensional p K).map_algHom_etaleIwasawaLog
    (AlgHom.id ℚ_[p] K) x

/-- On a finite extension of `ℚ_[p]` that is a nonarchimedean local field, the étale logarithm is
`finiteExtensionIwasawaLog`. -/
theorem etaleIwasawaLog_eq_finiteExtensionIwasawaLog {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FinitePadicExtension K p] (x : K) :
    etaleIwasawaLog p K x = finiteExtensionIwasawaLog K p x := by
  let _ := padicNormedField K p
  let _ := padicNormedAlgebra K p
  rw [finiteExtensionIwasawaLog_def]
  exact etaleIwasawaLog_eq_localIwasawaLog p x

/-- The logarithm commutes with ring homomorphisms of finite reduced `ℚ_[p]`-algebras. Such
homomorphisms are automatically `ℚ_[p]`-linear. -/
theorem map_etaleIwasawaLog {Q' : Type*} [CommRing Q'] [Algebra ℚ_[p] Q']
    [Module.Finite ℚ_[p] Q'] [IsReduced Q'] (g : Q →+* Q') (x : Q) :
    g (etaleIwasawaLog p Q x) = etaleIwasawaLog p Q' (g x) := by
  have := subsingleton_ringHom_padic_of_isReduced p Q'
  let g' : Q →ₐ[ℚ_[p]] Q' :=
    { g with commutes' := RingHom.congr_fun (Subsingleton.elim (g.comp (algebraMap ℚ_[p] Q))
        (algebraMap ℚ_[p] Q')) }
  have hL := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padicComplex p)
  exact (eq_etaleIwasawaLog_iff p).2 fun f ↦ hL.map_algHom_etaleIwasawaLog (f.comp g') x

/-- The logarithm of a finite product of finite reduced `ℚ_[p]`-algebras is computed
componentwise. -/
@[simp]
theorem etaleIwasawaLog_pi_apply {ι : Type*} [Finite ι] {Q : ι → Type*} [∀ i, CommRing (Q i)]
    [∀ i, Algebra ℚ_[p] (Q i)] [∀ i, Module.Finite ℚ_[p] (Q i)] [∀ i, IsReduced (Q i)]
    (x : ∀ i, Q i) (i : ι) :
    etaleIwasawaLog p (∀ i, Q i) x i = etaleIwasawaLog p (Q i) (x i) :=
  map_etaleIwasawaLog p (Pi.evalRingHom Q i) x

/-- The logarithm of a product of two finite reduced `ℚ_[p]`-algebras is computed
componentwise. -/
@[simp]
theorem etaleIwasawaLog_prodMk {Q' : Type*} [CommRing Q'] [Algebra ℚ_[p] Q']
    [Module.Finite ℚ_[p] Q'] [IsReduced Q'] (x : Q) (y : Q') :
    etaleIwasawaLog p (Q × Q') (x, y) = (etaleIwasawaLog p Q x, etaleIwasawaLog p Q' y) :=
  Prod.ext (map_etaleIwasawaLog p (RingHom.fst Q Q') (x, y))
    (map_etaleIwasawaLog p (RingHom.snd Q Q') (x, y))

/-- The logarithm is additive on units. -/
theorem etaleIwasawaLog_mul {x y : Q} (hx : IsUnit x) (hy : IsUnit y) :
    etaleIwasawaLog p Q (x * y) = etaleIwasawaLog p Q x + etaleIwasawaLog p Q y := by
  have hL := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padicComplex p)
  refine ((eq_etaleIwasawaLog_iff p).2 fun f ↦ ?_).symm
  rw [map_add, map_mul, hL.map_algHom_etaleIwasawaLog, hL.map_algHom_etaleIwasawaLog,
    hL.map_mul (hx.map f).ne_zero (hy.map f).ne_zero]

variable (Q) in
/-- The logarithm of `1` is `0`. -/
@[simp]
theorem etaleIwasawaLog_one : etaleIwasawaLog p Q 1 = 0 := by
  have hL := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padicComplex p)
  exact ((eq_etaleIwasawaLog_iff p).2 fun f ↦ by rw [map_zero, map_one, hL.map_one]).symm

variable (Q) in
/-- The logarithm takes the junk value `0` at `0`. -/
@[simp]
theorem etaleIwasawaLog_zero : etaleIwasawaLog p Q 0 = 0 := by
  have hL := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padicComplex p)
  exact ((eq_etaleIwasawaLog_iff p).2 fun f ↦ by rw [map_zero, hL.map_zero]).symm

variable (Q) in
/-- The logarithm is normalized by `log p = 0`. -/
@[simp]
theorem etaleIwasawaLog_natCast_p : etaleIwasawaLog p Q p = 0 := by
  have hL := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padicComplex p)
  exact ((eq_etaleIwasawaLog_iff p).2 fun f ↦ by rw [map_zero, map_natCast, hL.map_p]).symm

/-- The logarithm is even. The element need not be a unit. -/
@[simp]
theorem etaleIwasawaLog_neg (x : Q) : etaleIwasawaLog p Q (-x) = etaleIwasawaLog p Q x := by
  have hL := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padicComplex p)
  refine ((eq_etaleIwasawaLog_iff p).2 fun f ↦ ?_).symm
  rw [map_neg, hL.map_neg_eq_map, hL.map_algHom_etaleIwasawaLog]

/-- The logarithm turns powers into multiples. The element need not be a unit. -/
@[simp]
theorem etaleIwasawaLog_pow (x : Q) (n : ℕ) :
    etaleIwasawaLog p Q (x ^ n) = n * etaleIwasawaLog p Q x := by
  have hL := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padicComplex p)
  refine ((eq_etaleIwasawaLog_iff p).2 fun f ↦ ?_).symm
  rw [map_mul, map_natCast, map_pow, hL.map_algHom_etaleIwasawaLog]
  rcases eq_or_ne (f x) 0 with hx | hx
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.cast_zero, zero_mul, pow_zero, hL.map_one]
    · rw [hx, zero_pow hn, hL.map_zero, mul_zero]
  · rw [hL.map_pow hx]

/-- The logarithm vanishes on roots of unity. -/
theorem etaleIwasawaLog_eq_zero_of_pow_eq_one {ζ : Q} {n : ℕ} (hn : 0 < n) (h : ζ ^ n = 1) :
    etaleIwasawaLog p Q ζ = 0 := by
  have hL := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padicComplex p)
  refine ((eq_etaleIwasawaLog_iff p).2 fun f ↦ ?_).symm
  rw [map_zero, hL.eq_zero_of_pow_eq_one hn (by rw [← map_pow, h, map_one])]

variable (Q) in
/-- The Iwasawa logarithm on the unit group of a finite étale `ℚ_[p]`-algebra, as a homomorphism
to the additive group of the algebra. -/
noncomputable def etaleIwasawaLogHom : Qˣ →* Multiplicative Q where
  toFun u := Multiplicative.ofAdd (etaleIwasawaLog p Q (u : Q))
  map_one' := congrArg Multiplicative.ofAdd (etaleIwasawaLog_one p Q)
  map_mul' u v := congrArg Multiplicative.ofAdd (etaleIwasawaLog_mul p u.isUnit v.isUnit)

/-- Evaluation of the bundled logarithm on a unit. -/
@[simp]
theorem etaleIwasawaLogHom_apply (u : Qˣ) :
    etaleIwasawaLogHom p Q u = Multiplicative.ofAdd (etaleIwasawaLog p Q (u : Q)) :=
  (rfl)

/-- The logarithm turns inverses of units into negatives. -/
@[simp]
theorem etaleIwasawaLog_inv (u : Qˣ) :
    etaleIwasawaLog p Q ((u⁻¹ : Qˣ) : Q) = -etaleIwasawaLog p Q (u : Q) :=
  congrArg Multiplicative.toAdd (map_inv (etaleIwasawaLogHom p Q) u)

end Def

section NormTrace

variable {p}

/-- For a finite reduced algebra `Q` over a finite extension `K` of `ℚ_[p]`, the logarithm of the
norm to `K` of a unit is the trace of its logarithm. -/
private theorem etaleIwasawaLog_norm_eq_trace_of_field (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] {Q : Type*} [CommRing Q] [Algebra ℚ_[p] Q]
    [Module.Finite ℚ_[p] Q] [IsReduced Q] [Algebra K Q] (u : Qˣ) :
    etaleIwasawaLog p K (Algebra.norm K (u : Q)) = Algebra.trace K Q (etaleIwasawaLog p Q u) := by
  classical
  have : IsArtinianRing Q := .of_finite ℚ_[p] Q
  have := subsingleton_ringHom_padic_of_isReduced p Q
  have : IsScalarTower ℚ_[p] K Q := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite K Q := .of_restrictScalars_finite ℚ_[p] K Q
  have : Fintype (MaximalSpectrum Q) := Fintype.ofFinite _
  let _ := spectralNorm.normedField ℚ_[p] K
  let _ := spectralNorm.normedAlgebra ℚ_[p] K
  -- The norm is the product of the norms of the components, and the field case carries each of
  -- those to a trace.
  rw [norm_eq_prod_norm_quotient K, trace_eq_sum_trace_quotient K,
    etaleIwasawaLog_eq_localIwasawaLog,
    (isIwasawaLog_localIwasawaLog_of_finiteDimensional p K).map_prod _ fun m _ ↦
      Algebra.norm_ne_zero_iff.mpr (u.isUnit.map _).ne_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let _ := spectralNorm.normedField ℚ_[p] (Q ⧸ m.asIdeal)
  let _ := spectralNorm.normedAlgebra ℚ_[p] (Q ⧸ m.asIdeal)
  rw [localIwasawaLog_norm_eq_trace]
  exact congrArg _ ((isIwasawaLog_localIwasawaLog_of_finiteDimensional p _
    ).map_algHom_etaleIwasawaLog (Ideal.Quotient.mkₐ ℚ_[p] m.asIdeal) (u : Q)).symm

open TensorProduct in
/-- **The logarithm takes norms to traces.** For finite reduced `ℚ_[p]`-algebras `A` and `B`, with
`B` an `A`-algebra, the logarithm of the norm of a unit `u` of `B` is the trace of the logarithm
of `u`. The content is the case where `B` is free over `A`. Otherwise `Algebra.norm A` is `1` and
`Algebra.trace A B` is `0`, so both sides vanish, and the statement says nothing about the norm of
a locally free algebra of nonconstant rank. -/
theorem etaleIwasawaLog_norm_eq_trace {A B : Type*} [CommRing A] [Algebra ℚ_[p] A]
    [Module.Finite ℚ_[p] A] [IsReduced A] [CommRing B] [Algebra ℚ_[p] B]
    [Module.Finite ℚ_[p] B] [IsReduced B] [Algebra A B] (u : Bˣ) :
    etaleIwasawaLog p A (Algebra.norm A (u : B)) = Algebra.trace A B (etaleIwasawaLog p B u) := by
  by_cases hfree : Module.Free A B
  swap
  · -- Without a finite basis the norm is `1` and the trace is `0`.
    have hb : ¬∃ s : Finset B, Nonempty (Module.Basis s A B) :=
      fun ⟨_, ⟨b⟩⟩ ↦ hfree (.of_basis b)
    rw [Algebra.norm_eq_one_of_not_exists_basis A hb, etaleIwasawaLog_one,
      Algebra.trace_eq_zero_of_not_exists_basis A hb, LinearMap.zero_apply]
  have : IsArtinianRing A := .of_finite ℚ_[p] A
  have : IsArtinianRing B := .of_finite ℚ_[p] B
  have := subsingleton_ringHom_padic_of_isReduced p B
  have : IsScalarTower ℚ_[p] A B := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  -- Compare the components in each residue field `k` of `A`, after base change to `k ⊗[A] B`.
  refine (equivPi A).injective (funext fun m ↦ ?_)
  simp only [equivPi_apply]
  let k := A ⧸ m.asIdeal
  let ι : B →ₐ[A] k ⊗[A] B := Algebra.TensorProduct.includeRight
  have hι : Function.Surjective ι :=
    Algebra.TensorProduct.includeRight_surjective _ Ideal.Quotient.mk_surjective
  have : IsSemisimpleRing B := isSemisimpleRing_of_isReduced B
  have : IsSemisimpleRing (k ⊗[A] B) := (ι : B →+* k ⊗[A] B).isSemisimpleRing_of_surjective hι
  have : Module.Finite ℚ_[p] (k ⊗[A] B) :=
    .of_surjective ((ι.restrictScalars ℚ_[p]).toLinearMap) hι
  have hk : Ideal.Quotient.mk m.asIdeal = algebraMap A k := (Ideal.Quotient.algebraMap_eq _).symm
  have hlog := map_etaleIwasawaLog p (ι : B →+* k ⊗[A] B) (u : B)
  simp only [RingHom.coe_coe, ι, Algebra.TensorProduct.includeRight_apply] at hlog
  rw [map_etaleIwasawaLog p (Ideal.Quotient.mk m.asIdeal), hk,
    ← Algebra.norm_baseChange_tmul, ← Algebra.trace_baseChange_tmul, hlog]
  exact etaleIwasawaLog_norm_eq_trace_of_field k (Units.map (ι : B →* k ⊗[A] B) u)

end NormTrace

end TauCeti
