/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.ScalarAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Flip
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.PointMass
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair

/-!
# Kernels modulo an ideal under the flip of a dual pair

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, with Weil
data `(j, α, υ)`, `V` and `T` hermitian spaces with adelic frames of signs `s` and `s′` on `n` and
`n′`, `c` a unit of `Ô` with `conj c · c = -1`, `V^♭` the flipped space of `V` and `V′`, `l` with
`V′ · l = V^♭`. Let `𝔪` be a conjugation-free modulus with support `S`, `t` a finite idele with
`t Ô = 𝔪_f Ô` and `t_v = 1` off `S`, and `σ ∈ G_f(n)` the scalar `z`, trivial off `S ∪ conj S`,
with `z = t` above `S`.

The kernels modulo `𝔪` (`TauCeti.WeilData.modKernel`) of `(V, T)` and `(T, V′)` are related by a
discrete Fourier transform: there is `C` with `|C|² · #(R_𝔪^{n′ × n}) = 1`, where
`R_𝔪 = Ô / 𝔪 Ô`, such that
`θ^𝔪_{a,b}[Ψ, P](g, h) = C θ′^𝔪_{b⁻¹ υ₁^{|n′|}, a⁻¹ υ₁^{|n|}}[Ψ̂, P′](h, l (g σ⁻¹)⁻)` for all `a`,
`Ψ`, `P`, `g`, `h` (`TauCeti.WeilData.exists_modKernel_eq_mul_modKernel_pairFlip`). Here
`Ψ̂(y) = Σ_x Ψ(x) ψ_𝔪(y · x^♭)` with `x^♭(i, j) = conj c · x(j, i)` and `ψ_𝔪` the primitive
character of `R_𝔪`, `P′` is the signed transpose of `P` (`TauCeti.Fock.pairFlipPoly`), and
`g⁻ ∈ G(-s)` has the matrices of `g`.

For a point mass the scalar `(σ, 1)` moves the datum to `κ` times a translate of the vacuum
(`TauCeti.WeilData.pairWeilRep_ofFinite_scalar_modDatum_single`), the flip carries that translate to
the datum of a character, and `|κ|² = #(R_𝔪^{n′ × n})⁻¹` because `χ_𝔸 = υ |·|^{-1/2}`
(`TauCeti.WeilData.norm_sq_adelicChar_finitePart_det_cutGL_mul_card`).

## Main results

* `TauCeti.WeilData.exists_modKernel_single_eq_mul_modKernel_pairFlip`: the flip of the kernel of
  a point mass.
* `TauCeti.WeilData.exists_modKernel_eq_mul_modKernel_pairFlip`: the flip of the kernels modulo
  `𝔪`.

## Attribution

Adapted from `New.Modulus.modKernel_flip_single` and `New.Modulus.exists_modKernel_flip` in
`src/Lib/Weil/DualPair/Flip.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the theta functionals are those fixed by the spaces and `σ` is a chosen
scalar; here they are parameters.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.IsCMField Matrix Matrix.GeneralLinearGroup TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter MeasureTheory
open MulOpposite (op)
open scoped NumberField.AdeleRing ComplexConjugate nonZeroDivisors Kronecker

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)] {c : (integralAdeles (𝓞 E) E)ˣ}
  (hc : star c * c = -1)

/-- The real part of the flip carries the polynomial vector of `P` to that of its signed transpose
`X_{τ,i,j} ↦ s_i s′_j X_{τ,j,i}` (`TauCeti.Fock.pairFlipPoly`). -/
theorem pairFlip_realMap_polyVector (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    (W.pairFlip hc s s').realMap (Fock.polyVector _ P) =
      Fock.polyVector _ (Fock.pairFlipPoly s' s (InfinitePlace E) ℂ P) := by
  rw [← Fock.pairFlip_polyVector]
  refine ReproducingModel.ext fun y ↦ ?_
  rw [CoordChange.realMap_apply, pairFlip_realEquiv_apply, Fock.pairFlip_apply, RingHom.id_apply]

/-- The flip carries the translate of the vacuum by `finVec(c · y′*)` to the translate by
`finVec(y′)`. -/
theorem pairFlip_map_dataHeisenbergRep_finVec_dataVacuum (y : n × n' → 𝔸ᶠ[E]) :
    (W.pairFlip hc s s').map (W.dataHeisenbergRep (pairSigns s' s)
        (W.finVec ((W.pairFlip hc s s').finEquiv y)) (W.dataVacuum _)) =
      W.dataHeisenbergRep (pairSigns (-s) s') (W.finVec y) (W.dataVacuum _) := by
  rw [← CoordChange.equiv_finVec, CoordChange.map_dataHeisenbergRep, CoordChange.map_dataVacuum]

variable {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree) {t : (𝔸ᶠ[E])ˣ}
  (ht : toFractionalIdeal t = FractionalIdeal.mk0 E
    ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)

include hc in
/-- The translate of the vacuum by `-e_S (t⁻¹ w)` above the support `S` of `𝔪` is, under the
flip, the translate by `(e_S (t⁻¹ u))*` with `u(i, j) = conj c · w(j, i)`. -/
theorem pairFlip_map_dataHeisenbergRep_neg_projectPlaces (w : n' × n → integralAdeles (𝓞 E) E) :
    (W.pairFlip hc s s').map (W.dataHeisenbergRep (pairSigns s' s)
        (W.finVec (-projectPlaces (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
          fun p ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w p : 𝔸ᶠ[E]))) (W.dataVacuum _)) =
      W.dataHeisenbergRep (pairSigns (-s) s')
        (W.finVec (star (projectPlaces (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
          fun q ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) *
            ((star (c : integralAdeles (𝓞 E) E) * w q.swap : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]))))
        (W.dataVacuum _) := by
  have hy : (-projectPlaces (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
      fun p ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w p : 𝔸ᶠ[E])) =
      (W.pairFlip hc s s').finEquiv (star (projectPlaces (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
        fun q ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) *
          ((star (c : integralAdeles (𝓞 E) E) * w q.swap : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]))) := by
    funext p
    have h := coe_star_mul_self_eq_neg_one hc
    rw [pairFlip_finEquiv_apply, Pi.star_apply, star_star, Pi.neg_apply, projectPlaces_eq_smul,
      projectPlaces_eq_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Prod.swap_swap]
    push_cast
    linear_combination (-(indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) *
      ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w p : 𝔸ᶠ[E]))) * h
  rw [hy, W.pairFlip_map_dataHeisenbergRep_finVec_dataVacuum hc]

variable (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (ht1 : ∀ v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 E))), (t : 𝔸ᶠ[E]) v = 1)

omit [DecidableEq (InfinitePlace E)] in
/-- On `Hom(V, T)` the finite point `(σ, 1)` with `σ` the scalar `z` acts by the scalar `z⁻¹`. -/
theorem finitePart_onHom_ofFinite_scalar {σ : finiteAdelicUnitaryGroup E n} {z : (𝔸ᶠ[E])ˣ}
    (hσ : (σ : GL n 𝔸ᶠ[E]) = GeneralLinearGroup.scalar n z) :
    (adelicUnitaryGroup.finitePart E (pairSigns s' s) (adelicUnitaryGroup.onHom E s s'
      (adelicUnitaryGroup.ofFinite E s σ, adelicUnitaryGroup.ofFinite E s' 1)) :
        GL (n' × n) 𝔸ᶠ[E]) = GeneralLinearGroup.scalar (n' × n) z⁻¹ := by
  refine Units.ext ?_
  rw [adelicUnitaryGroup.coe_finitePart_onHom_ofFinite, InvMemClass.coe_inv, hσ,
    ← map_inv, OneMemClass.coe_one, Units.val_one, GeneralLinearGroup.coe_scalar,
    GeneralLinearGroup.coe_scalar, scalar_apply, scalar_apply, diagonal_transpose,
    ← diagonal_one, diagonal_kronecker_diagonal]
  simp only [one_mul]

omit [DecidableEq (InfinitePlace E)] in
include ht ht1 in
/-- **The size of the constant of a scalar above `𝔪`.** For the scalar `z⁻¹` on `ι`, with `z = t`
above the support `S` of `𝔪` and `t` trivial off `S`,
`|χ_𝔸(det g_S)|² · #(R_𝔪^ι) = 1`, where `R_𝔪 = Ô / 𝔪 Ô`. -/
theorem norm_sq_adelicChar_finitePart_det_cutGL_mul_card {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : GL ι 𝔸ᶠ[E]} {z : (𝔸ᶠ[E])ˣ}
    (hgz : g = GeneralLinearGroup.scalar ι z⁻¹)
    (hzt : indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (z : 𝔸ᶠ[E]) =
      indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (t : 𝔸ᶠ[E]))
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)] :
    ‖(W.adelicChar.finitePart (det ((isIdempotentElem_indicatorOne
      (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))).cutGL g)) : ℂ)‖ ^ 2 *
        Fintype.card (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) = 1 := by
  set e := indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
  -- `e_S z⁻¹ + (1 - e_S) = t⁻¹`: `z = t` above `S`, and `t = 1` off `S`
  have hinv : e * ((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) + (1 - e) = ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) := by
    have h1 : (1 - e) * (t : 𝔸ᶠ[E]) = 1 - e := by
      refine FiniteAdeleRing.ext E fun v ↦ ?_
      rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply]
      by_cases hv : v ∈ (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
      · rw [indicatorOne_apply_of_mem hv, sub_self, zero_mul]
      · rw [indicatorOne_apply_of_notMem hv, sub_zero, one_mul, ht1 v hv]
    have hz : (z : 𝔸ᶠ[E]) * ((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) = 1 := z.mul_inv
    have ht' : (t : 𝔸ᶠ[E]) * ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) = 1 := t.mul_inv
    linear_combination (-(((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]))) * hzt +
      (e * ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) * hz - (e * ((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) * ht' +
      ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * h1 - (1 - e) * ht'
  have hdet : ((det ((isIdempotentElem_indicatorOne
      (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))).cutGL g) : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) =
        ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) ^ Fintype.card ι := by
    have hm : e • (diagonal fun _ : ι ↦ ((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) + (1 - e) • (1 : Matrix ι ι _) =
        diagonal fun _ ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) := by
      rw [← hinv, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add]
      congr 1
      funext i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_one]
    rw [val_det_apply, IsIdempotentElem.val_cutGL, hgz, GeneralLinearGroup.coe_scalar,
      scalar_apply, hm, det_diagonal, Finset.prod_const, Finset.card_univ]
  have hgen : NumberField.FiniteAdeleRing.genIndex E ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) *
      (Ideal.absNorm 𝔪.finitePart : ℚ) = 1 := by
    have h := NumberField.FiniteAdeleRing.genIndex_units t
    rw [ht, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm] at h
    rw [← h, ← map_mul, Units.inv_mul, map_one]
  have hgenR := congrArg (Rat.cast : ℚ → ℝ) hgen
  push_cast at hgenR
  rw [adelicChar_def, W.isSplitting.norm_finitePart_mul_normPow_neg_half_sq, hdet, map_pow,
    Fintype.card_fun, ← Nat.card_eq_fintype_card
      (α := integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
    natCard_quotient_completedIdeal E 𝔪.finitePart_ne_bot]
  push_cast
  rw [← mul_pow, hgenR, one_pow]

include ht ht1 in
/-- **A scalar above `𝔪` on the datum of a point mass.** Let `σ ∈ G_f(n)` be the scalar `z`,
trivial off `S ∪ conj S` for the support `S` of `𝔪`, with `z = t` at the places of `S`. Then
`ω_{a,b}((1, σ), 1)` carries the datum modulo `𝔪` of the point mass at the residue of `w` and of
`v` to a constant times `v ⊗ ϱ(finVec(-e_S (t⁻¹ w))) vac`. -/
theorem pairWeilRep_ofFinite_scalar_modDatum_single
    {σ : finiteAdelicUnitaryGroup E n} {z : (𝔸ᶠ[E])ˣ}
    (hσ : (σ : GL n 𝔸ᶠ[E]) = GeneralLinearGroup.scalar n z)
    (hz1 : ∀ v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (𝔪.support : Set (HeightOneSpectrum (𝓞 E))),
        FiniteAdeleRing.unitsProj E v z = 1)
    (hzt : indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (z : 𝔸ᶠ[E]) =
      indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (t : 𝔸ᶠ[E]))
    [DecidableEq (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    (w : n' × n → integralAdeles (𝓞 E) E)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    W.pairWeilRep s s' a b h₄ h₇ (adelicUnitaryGroup.ofFinite E s σ, 1)
        (W.modDatum (ε := pairSigns s' s) h𝔪 (Pi.single (Ideal.Quotient.mk _ ∘ w) 1) v) =
      ((pairCharacter s s' a b (adelicUnitaryGroup.ofFinite E s σ, 1) : ℂ) *
        conj (W.adelicChar.finitePart (det ((isIdempotentElem_indicatorOne
          (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (adelicUnitaryGroup.finitePart E (pairSigns s' s) (adelicUnitaryGroup.onHom E s s'
            (adelicUnitaryGroup.ofFinite E s σ, adelicUnitaryGroup.ofFinite E s' 1)) :
              GL (n' × n) 𝔸ᶠ[E]))) : ℂ)) •
        W.realIntegrated (pairSigns s' s) v (W.dataHeisenbergRep (pairSigns s' s)
          (W.finVec (-projectPlaces (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
            fun p ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w p : 𝔸ᶠ[E]))) (W.dataVacuum _)) := by
  set g := adelicUnitaryGroup.finitePart E (pairSigns s' s) (adelicUnitaryGroup.onHom E s s'
    (adelicUnitaryGroup.ofFinite E s σ, adelicUnitaryGroup.ofFinite E s' 1)) with hg_def
  -- `x ↦ x σ⁻¹` is the scalar `z⁻¹` on `n′ × n`
  have hgz : (g : GL (n' × n) 𝔸ᶠ[E]) = GeneralLinearGroup.scalar (n' × n) z⁻¹ :=
    finitePart_onHom_ofFinite_scalar hσ
  have hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E (n' × n)
      ((𝔪.support : Set (HeightOneSpectrum (𝓞 E))) ∪
        conjPlace ⁻¹' (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))) :=
    finiteAdelicUnitaryGroup.scalar_mem_supportedOn hgz fun v hv ↦ by
      rw [map_inv, hz1 v hv, inv_one]
  have hzt' : indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) *
      (((z⁻¹)⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) =
        indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (t : 𝔸ᶠ[E]) := by
    rw [inv_inv, hzt]
  rw [modDatum_def, ← map_one (adelicUnitaryGroup.ofFinite E s'),
    pairWeilRep_ofFinite_realIntegrated, pairWeilRep_apply, map_smul,
    ← adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite, ← hg_def,
    W.dataWeilRep_ofFinite_schrodingerOp_single (pairSigns s' s) h₄ h₇ h𝔪 ht ht1 hgz hg hzt' w,
    projOn_dataVacuum, map_smul, smul_smul]


variable (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

include hc ht ht1 in
/-- **The kernel of a point mass under the flip.** Let `σ ∈ G_f(n)` be the scalar `z`, trivial off
`S ∪ conj S` for the support `S` of `𝔪`, with `z = t` on `S`, and let `V′`, `l` move the frame of
the flipped space `V^♭`. There is `C` with `|C|² · #(R_𝔪^{n′ × n}) = 1`, not depending on `a`,
such that the kernel modulo `𝔪` of `(V, T)` of the point mass at the residue of `w` is `C` times
the kernel of `(T, V′)` of the character `x ↦ ψ_𝔪(x · u)`, `u(i, j) = conj c · w(j, i)`, at
`(h, l (g σ⁻¹)⁻)`. -/
theorem exists_modKernel_single_eq_mul_modKernel_pairFlip
    {V' : FramedHermitianSpace E (-s)} {l : adelicUnitaryGroup E (-s)}
    (hl : op l • V' = W.pairFlipSpace hc V)
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν' : Measure (((n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E])) ⧸
      (T.hom V').rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns (-s) s') →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional (T.hom V').rationalVectors ν' θ')
    {σ : finiteAdelicUnitaryGroup E n} {z : (𝔸ᶠ[E])ˣ}
    (hσ : (σ : GL n 𝔸ᶠ[E]) = GeneralLinearGroup.scalar n z)
    (hz1 : ∀ v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (𝔪.support : Set (HeightOneSpectrum (𝓞 E))),
        FiniteAdeleRing.unitsProj E v z = 1)
    (hzt : indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (z : 𝔸ᶠ[E]) =
      indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (t : 𝔸ᶠ[E]))
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    [DecidableEq (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)] :
    ∃ C : ℂ, ‖C‖ ^ 2 * Fintype.card (n' × n → integralAdeles (𝓞 E) E ⧸
      completedIdeal E 𝔪.finitePart) = 1 ∧ ∀ (a : normOneAutomorphicCharacters E)
      (w : n' × n → integralAdeles (𝓞 E) E)
      (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : adelicUnitaryGroup E s)
      (h : adelicUnitaryGroup E s'),
        W.modKernel a b h₄ h₇ θ h𝔪 (Pi.single (Ideal.Quotient.mk _ ∘ w) 1) P (g, h) =
          C * W.modKernel (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')
            (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n) h₄ h₇ θ' h𝔪
            (fun x ↦ (completedIdealAddChar W.selfDualAddChar
              W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht
              (x ⬝ᵥ (Ideal.Quotient.mk _ ∘ fun q ↦ star (c : integralAdeles (𝓞 E) E) * w q.swap))
                : ℂ))
            (Fock.pairFlipPoly s' s (InfinitePlace E) ℂ P)
            (h, l * adelicUnitaryGroup.negEquiv E s
              (g * (adelicUnitaryGroup.ofFinite E s σ)⁻¹)) := by
  obtain ⟨z₁, hz₁, hflip₁⟩ :=
    W.exists_norm_eq_one_pairTheta_pairFlip_map_of_smul_eq hc V T h₄ h₇ hl hθ hθ'
  -- For this `b` the phase absorbs the character `(b⁻¹ υ₁^{|n′|})(det l)`.
  have hz₀ : ‖z₁ * ((b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n').val
      (adelicUnitaryGroup.det E (-s) l) : ℂ)‖ = 1 := by
    rw [norm_mul, hz₁, norm_val_apply_normOneAutomorphicCharacters, mul_one]
  have hflip (a f g h) := (hflip₁ a b f g h).trans (mul_assoc _ _ _).symm
  generalize z₁ * ((b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n').val
    (adelicUnitaryGroup.det E (-s) l) : ℂ) = z₀ at hz₀ hflip
  have hz₀' : z₀ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hz₀
    exact zero_ne_one hz₀
  -- the constant of the scalar: the character of the pair at `(σ, 1)` does not involve `a`
  set κ : ℂ := (pairCharacter s s' 1 b (adelicUnitaryGroup.ofFinite E s σ, 1) : ℂ) *
    conj (W.adelicChar.finitePart (det ((isIdempotentElem_indicatorOne
      (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))).cutGL
      (adelicUnitaryGroup.finitePart E (pairSigns s' s) (adelicUnitaryGroup.onHom E s s'
        (adelicUnitaryGroup.ofFinite E s σ, adelicUnitaryGroup.ofFinite E s' 1)) :
          GL (n' × n) 𝔸ᶠ[E]))) : ℂ)
  have hκ (a : normOneAutomorphicCharacters E) :
      (pairCharacter s s' a b (adelicUnitaryGroup.ofFinite E s σ, 1) : ℂ) =
        pairCharacter s s' 1 b (adelicUnitaryGroup.ofFinite E s σ, 1) := by
    simp only [pairCharacter_apply, map_one]
  have hpc : ‖(pairCharacter s s' 1 b (adelicUnitaryGroup.ofFinite E s σ, 1) : ℂ)‖ = 1 := by
    rw [pairCharacter_apply, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      norm_val_apply_normOneAutomorphicCharacters, norm_val_apply_normOneAutomorphicCharacters,
      inv_one, one_mul]
  refine ⟨z₀⁻¹ * κ, ?_, fun a w P g h ↦ ?_⟩
  · rw [norm_mul, norm_inv, hz₀, inv_one, one_mul, norm_mul, hpc, one_mul, Complex.norm_conj]
    exact W.norm_sq_adelicChar_finitePart_det_cutGL_mul_card ht ht1
      (finitePart_onHom_ofFinite_scalar hσ) hzt
  have hgh : ((g, h) : adelicUnitaryGroup E s × adelicUnitaryGroup E s') =
      (g * (adelicUnitaryGroup.ofFinite E s σ)⁻¹, h) * (adelicUnitaryGroup.ofFinite E s σ, 1) := by
    rw [Prod.mk_mul_mk, inv_mul_cancel_right, mul_one]
  have h_flip := hflip a (W.realIntegrated (pairSigns s' s) (Fock.polyVector _ P)
    (W.dataHeisenbergRep (pairSigns s' s)
      (W.finVec (-projectPlaces (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
        fun p ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w p : 𝔸ᶠ[E]))) (W.dataVacuum _)))
    (g * (adelicUnitaryGroup.ofFinite E s σ)⁻¹) h
  rw [← inv_mul_eq_iff_eq_mul₀ hz₀'] at h_flip
  rw [hgh, modKernel_mul,
    W.pairWeilRep_ofFinite_scalar_modDatum_single h𝔪 ht a b h₄ h₇ ht1 hσ hz1 hzt w,
    pairTheta_smul, ← h_flip, CoordChange.map_realIntegrated, pairFlip_realMap_polyVector,
    W.pairFlip_map_dataHeisenbergRep_neg_projectPlaces hc,
    ← W.modDatum_completedIdealAddChar_dotProduct _ h𝔪 ht, ← modKernel_apply, hκ a]
  ring

include hc ht ht1 in
/-- **Kernels modulo `𝔪` under the flip of a dual pair.** Let `σ ∈ G_f(n)` be the scalar `z`,
trivial off `S ∪ conj S` for the support `S` of `𝔪`, with `z = t` on `S`, and let `V′`, `l` move
the frame of the flipped space `V^♭`. There is `C` with `|C|² · #(R_𝔪^{n′ × n}) = 1`, not
depending on `a`, such that for every function `Ψ` of residues and every polynomial `P` the
kernel modulo `𝔪` of `(V, T)` at `(g, h)` is `C` times the kernel of `(T, V′)` at
`(h, l (g σ⁻¹)⁻)` of the transform `Ψ̂(y) = Σ_x Ψ(x) ψ_𝔪(y · x^♭)`, `x^♭(i, j) = conj c · x(j, i)`,
and of the signed transpose of `P`. -/
theorem exists_modKernel_eq_mul_modKernel_pairFlip
    {V' : FramedHermitianSpace E (-s)} {l : adelicUnitaryGroup E (-s)}
    (hl : op l • V' = W.pairFlipSpace hc V)
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν' : Measure (((n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E])) ⧸
      (T.hom V').rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns (-s) s') →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional (T.hom V').rationalVectors ν' θ')
    {σ : finiteAdelicUnitaryGroup E n} {z : (𝔸ᶠ[E])ˣ}
    (hσ : (σ : GL n 𝔸ᶠ[E]) = GeneralLinearGroup.scalar n z)
    (hz1 : ∀ v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (𝔪.support : Set (HeightOneSpectrum (𝓞 E))),
        FiniteAdeleRing.unitsProj E v z = 1)
    (hzt : indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (z : 𝔸ᶠ[E]) =
      indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (t : 𝔸ᶠ[E]))
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)] :
    ∃ C : ℂ, ‖C‖ ^ 2 * Fintype.card (n' × n → integralAdeles (𝓞 E) E ⧸
      completedIdeal E 𝔪.finitePart) = 1 ∧ ∀ (a : normOneAutomorphicCharacters E)
      (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
      (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : adelicUnitaryGroup E s)
      (h : adelicUnitaryGroup E s'),
        W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h) =
          C * W.modKernel (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')
            (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n) h₄ h₇ θ' h𝔪
            (fun y ↦ ∑ x, Ψ x * (completedIdealAddChar W.selfDualAddChar
              W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht
              (y ⬝ᵥ fun q : n × n' ↦
                Ideal.Quotient.mk _ (star (c : integralAdeles (𝓞 E) E)) * x q.swap)
                : ℂ))
            (Fock.pairFlipPoly s' s (InfinitePlace E) ℂ P)
            (h, l * adelicUnitaryGroup.negEquiv E s
              (g * (adelicUnitaryGroup.ofFinite E s σ)⁻¹)) := by
  classical
  obtain ⟨C, hC, hsingle⟩ := W.exists_modKernel_single_eq_mul_modKernel_pairFlip hc h𝔪 ht b
    h₄ h₇ ht1 V T hl hθ hθ' hσ hz1 hzt
  refine ⟨C, hC, fun a Ψ P g h ↦ ?_⟩
  -- expand `Ψ` in point masses, and each point mass in a lift `w`
  have hΨ : Ψ = ∑ x, Ψ x • Pi.single x 1 := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hΨ, modKernel_sum_smul_left, ← hΨ]
  have hF : (fun y ↦ ∑ x, Ψ x * (completedIdealAddChar W.selfDualAddChar
      W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht
      (y ⬝ᵥ fun q : n × n' ↦
        Ideal.Quotient.mk _ (star (c : integralAdeles (𝓞 E) E)) * x q.swap) : ℂ)) =
      ∑ x, Ψ x • fun y ↦ (completedIdealAddChar W.selfDualAddChar
        W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht
        (y ⬝ᵥ fun q : n × n' ↦
          Ideal.Quotient.mk _ (star (c : integralAdeles (𝓞 E) E)) * x q.swap) : ℂ) := by
    funext y
    simp [Finset.sum_apply]
  rw [hF, modKernel_sum_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left x
  rw [hsingle a w P g h, mul_left_comm]
  simp only [Function.comp_def, map_mul]

end TauCeti.WeilData
