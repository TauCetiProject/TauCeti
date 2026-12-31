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
each residue field `Q ⧸ m`, the components of `IsArtinianRing.equivPi`. A residue field carries
no preferred norm, so the construction uses its spectral norm over `ℚ_[p]`; the result does not
depend on that choice. Indeed every `ℚ_[p]`-algebra homomorphism from `Q` to a normed field with
an Iwasawa logarithm carries `TauCeti.etaleIwasawaLog` to that logarithm, and the embeddings into
`ℂ_[p]` determine it.

Because it is computed componentwise, `TauCeti.etaleIwasawaLog` is additive on units only: an
element of a product algebra can be nonzero without being a unit.

The main theorem is the semilocal norm–trace identity: for finite étale `ℚ_[p]`-algebras `A` and
`B` with `B` an `A`-algebra, `log (N_{B/A} u) = Tr_{B/A} (log u)` for every unit `u` of `B`. It
reduces, through the base change of `B` to each residue field of `A`, to the case of a field
`A`, and then to the case of fields, `TauCeti.localIwasawaLog_norm_eq_trace`.

## Main definitions

* `TauCeti.etaleIwasawaLog`: the componentwise Iwasawa logarithm of a finite étale
  `ℚ_[p]`-algebra.

## Main results

* `TauCeti.IsIwasawaLog.map_algHom_etaleIwasawaLog` and `TauCeti.eq_etaleIwasawaLog_iff`:
  compatibility with embeddings into normed fields, and the characterization by the embeddings
  into `ℂ_[p]`.
* `TauCeti.etaleIwasawaLog_eq_localIwasawaLog` and
  `TauCeti.etaleIwasawaLog_eq_finiteExtensionIwasawaLog`: on a field it is the Iwasawa logarithm
  already defined there.
* `TauCeti.map_etaleIwasawaLog` and `TauCeti.etaleIwasawaLog_pi_apply`: it commutes with ring
  homomorphisms, in particular with the projections of a finite product.
* `TauCeti.etaleIwasawaLog_mul`, `TauCeti.etaleIwasawaLog_natCast_p` and
  `TauCeti.etaleIwasawaLog_eq_zero_of_pow_eq_one`: it is additive on units, vanishes at `p` and
  vanishes on roots of unity.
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

/-- The component of the logarithm in a residue field is the Iwasawa logarithm of that field
with its spectral norm. -/
private theorem mk_etaleIwasawaLog (x : Q) (m : MaximalSpectrum Q) :
    let _ := spectralNorm.normedField ℚ_[p] (Q ⧸ m.asIdeal)
    Ideal.Quotient.mk m.asIdeal (etaleIwasawaLog p Q x) =
      localIwasawaLog p (Q ⧸ m.asIdeal) (Ideal.Quotient.mk m.asIdeal x) := by
  have : IsArtinianRing Q := .of_finite ℚ_[p] Q
  rw [etaleIwasawaLog, mk_equivPi_symm]

/-- The spectral norm makes `localIwasawaLog` an Iwasawa logarithm on a finite extension. -/
private theorem isIwasawaLog_spectral (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] :
    let _ := spectralNorm.normedField ℚ_[p] K
    IsIwasawaLog p (localIwasawaLog p K) := by
  let _ := spectralNorm.normedField ℚ_[p] K
  let _ := spectralNorm.normedAlgebra ℚ_[p] K
  have := FiniteDimensional.completeSpace ℚ_[p] K
  exact isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_finiteDimensional p K)

/-- On a finite normed extension of `ℚ_[p]`, the étale logarithm is `localIwasawaLog`. -/
theorem etaleIwasawaLog_eq_localIwasawaLog {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (x : K) : etaleIwasawaLog p K x = localIwasawaLog p K x := by
  have := FiniteDimensional.completeSpace ℚ_[p] K
  exact IsIwasawaLog.map_algHom_etaleIwasawaLog
    (isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_finiteDimensional p K))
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
  have : IsArtinianRing Q' := .of_finite ℚ_[p] Q'
  have := subsingleton_ringHom_padic_of_isReduced p Q'
  let g' : Q →ₐ[ℚ_[p]] Q' :=
    { g with commutes' := RingHom.congr_fun (Subsingleton.elim (g.comp (algebraMap ℚ_[p] Q))
        (algebraMap ℚ_[p] Q')) }
  refine (equivPi Q').injective (funext fun m ↦ ?_)
  simp only [equivPi_apply]
  let _ := spectralNorm.normedField ℚ_[p] (Q' ⧸ m.asIdeal)
  let _ := spectralNorm.normedAlgebra ℚ_[p] (Q' ⧸ m.asIdeal)
  rw [mk_etaleIwasawaLog]
  exact (isIwasawaLog_spectral p _).map_algHom_etaleIwasawaLog
    ((Ideal.Quotient.mkₐ ℚ_[p] m.asIdeal).comp g') x

/-- The logarithm of a finite product of finite reduced `ℚ_[p]`-algebras is computed
componentwise. -/
@[simp]
theorem etaleIwasawaLog_pi_apply {ι : Type*} [Finite ι] {Q : ι → Type*} [∀ i, CommRing (Q i)]
    [∀ i, Algebra ℚ_[p] (Q i)] [∀ i, Module.Finite ℚ_[p] (Q i)] [∀ i, IsReduced (Q i)]
    (x : ∀ i, Q i) (i : ι) :
    etaleIwasawaLog p (∀ i, Q i) x i = etaleIwasawaLog p (Q i) (x i) :=
  map_etaleIwasawaLog p (Pi.evalRingHom Q i) x

/-- The logarithm is additive on units. -/
theorem etaleIwasawaLog_mul {x y : Q} (hx : IsUnit x) (hy : IsUnit y) :
    etaleIwasawaLog p Q (x * y) = etaleIwasawaLog p Q x + etaleIwasawaLog p Q y := by
  have : IsArtinianRing Q := .of_finite ℚ_[p] Q
  refine (equivPi Q).injective (funext fun m ↦ ?_)
  simp only [equivPi_apply, map_add]
  let _ := spectralNorm.normedField ℚ_[p] (Q ⧸ m.asIdeal)
  rw [mk_etaleIwasawaLog, mk_etaleIwasawaLog, mk_etaleIwasawaLog, map_mul]
  exact (isIwasawaLog_spectral p _).map_mul ((hx.map _).ne_zero) ((hy.map _).ne_zero)

variable (Q) in
/-- The logarithm of `1` is `0`. -/
@[simp]
theorem etaleIwasawaLog_one : etaleIwasawaLog p Q 1 = 0 := by
  have : IsArtinianRing Q := .of_finite ℚ_[p] Q
  refine (equivPi Q).injective (funext fun m ↦ ?_)
  simp only [equivPi_apply, map_zero]
  let _ := spectralNorm.normedField ℚ_[p] (Q ⧸ m.asIdeal)
  rw [mk_etaleIwasawaLog, map_one]
  exact (isIwasawaLog_spectral p _).map_one

variable (Q) in
/-- The logarithm takes the junk value `0` at `0`. -/
@[simp]
theorem etaleIwasawaLog_zero : etaleIwasawaLog p Q 0 = 0 := by
  have : IsArtinianRing Q := .of_finite ℚ_[p] Q
  refine (equivPi Q).injective (funext fun m ↦ ?_)
  simp only [equivPi_apply, map_zero]
  let _ := spectralNorm.normedField ℚ_[p] (Q ⧸ m.asIdeal)
  rw [mk_etaleIwasawaLog, map_zero]
  exact (isIwasawaLog_spectral p _).map_zero

variable (Q) in
/-- The logarithm is normalized by `log p = 0`. -/
@[simp]
theorem etaleIwasawaLog_natCast_p : etaleIwasawaLog p Q p = 0 := by
  have : IsArtinianRing Q := .of_finite ℚ_[p] Q
  refine (equivPi Q).injective (funext fun m ↦ ?_)
  simp only [equivPi_apply, map_zero]
  let _ := spectralNorm.normedField ℚ_[p] (Q ⧸ m.asIdeal)
  rw [mk_etaleIwasawaLog, map_natCast]
  exact (isIwasawaLog_spectral p _).map_p

/-- The logarithm vanishes on roots of unity. -/
theorem etaleIwasawaLog_eq_zero_of_pow_eq_one {ζ : Q} {n : ℕ} (hn : 0 < n) (h : ζ ^ n = 1) :
    etaleIwasawaLog p Q ζ = 0 := by
  have : IsArtinianRing Q := .of_finite ℚ_[p] Q
  refine (equivPi Q).injective (funext fun m ↦ ?_)
  simp only [equivPi_apply, map_zero]
  let _ := spectralNorm.normedField ℚ_[p] (Q ⧸ m.asIdeal)
  rw [mk_etaleIwasawaLog]
  exact (isIwasawaLog_spectral p _).eq_zero_of_pow_eq_one hn (by rw [← map_pow, h, map_one])

end Def

section NormTrace

variable {p}

/-- The norm–trace identity over a field base: the norm of a unit of a finite reduced algebra over
a finite extension `K` of `ℚ_[p]` is the product of the norms of its components, and each of those
is carried to a trace by the field case `localIwasawaLog_norm_eq_trace`. -/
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
  rw [norm_eq_prod_norm_quotient K, trace_eq_sum_trace_quotient K,
    etaleIwasawaLog_eq_localIwasawaLog,
    (isIwasawaLog_spectral p K).map_prod _ fun m _ ↦
      Algebra.norm_ne_zero_iff.mpr (u.isUnit.map _).ne_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let _ := spectralNorm.normedField ℚ_[p] (Q ⧸ m.asIdeal)
  let _ := spectralNorm.normedAlgebra ℚ_[p] (Q ⧸ m.asIdeal)
  rw [localIwasawaLog_norm_eq_trace, mk_etaleIwasawaLog]

open TensorProduct in
/-- **The logarithm takes norms to traces.** For finite reduced `ℚ_[p]`-algebras `A` and `B`, with
`B` an `A`-algebra, the logarithm of the norm of a unit `u` of `B` is the trace of the logarithm
of `u`. -/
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
