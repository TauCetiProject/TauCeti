/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AddChar.Gram
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian.SplitWeil
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Transversal
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Zero terms along the line Lagrangians of a hyperbolic plane

Let `E` be a CM field with Weil data `W`, containing a primitive fourth and a primitive seventh root
of unity, and let `P` be a complete splitting of a framed hermitian space `V` into `p` hyperbolic
planes, with isotropic columns `l`, `k`. For `β ∈ E⁺` the span `Λ_β` of the columns of
`l + j⁻¹ β k` is a Lagrangian of `V`, the **line Lagrangian** of `β`; when `p` has one element
these are, with the Lagrangian of `P`, all the Lagrangians of `V`. This file computes the zero
terms along the `Λ_β` of the data twisted by the unipotent radical of `P`, the input of the Fourier
coefficients of the Siegel–Weil formula for one vector.

Let `T` be a framed hermitian space of rank `n′` with trivial signs, such as the standard definite
space, and `f` a datum of `Hom(V, T)`. For a self-adjoint adele `z = (z_∞, z_f) ∈ ℝ^{∞} × 𝔸_f⁺`,
read as a scalar `p × p` matrix, the unipotent element `n(0, z)` acts in the model of `P` by
multiplication by the **Gram phase**
`ψ(½ tr(z X* X))` (`TauCeti.gramChar`), a phase quadratic in `X` and, for fixed `X`, an additive
character of `z`. The twist of `f` at `α ∈ E⁺` is `ψ(-zα/2) ω(n(0, z), 1) f`, for the split Weil
representation `ω`.

## Main definitions

* `Matrix.CompleteSplitting.lineLagrangian`: the line Lagrangian `Λ_β` of `β ∈ E⁺`.
* `Matrix.CompleteSplitting.twist`: the twist `ψ(-zα/2) ω(n(0, z), 1) f`.

## Main results

* `Matrix.CompleteSplitting.lineLagrangian_injective`, `lineLagrangian_val_ne`,
  `exists_lineLagrangian_eq_of_ne`: when `p` is nonempty the line Lagrangians are distinct and
  differ from the Lagrangian of `P`; when `p` has one element they are all the others.
* `Matrix.CompleteSplitting.zeroTerm_twist`: the zero term along `Λ_β` of the twist of `f` at `z`
  is `∫ f[x] ψ((β + z)(x* x − α)/2) dx`, where the values `f[x]` are taken with the invariant
  probability measure on the adelic quotient `𝔸^{n′ × p} / E^{n′ × p}`.
* `Matrix.CompleteSplitting.continuous_twist`: the twist is continuous in `z`.
* `TauCeti.IsotropicSplitting.unipotentSlicePhase_smul_one`: the phase of `n(0, β)` along a
  transversal is the Gram phase at the image of `β ∈ E⁺`.

## Attribution

Adapted from `New.SiegelWeil.siegel_weil_one_vector` and the Fourier coefficient computation of
`integral_gaussian_fourierCoeff_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There the
lines and the twist are written for the one-vector case in a product of copies of `ℂ`; here they
are stated for any complete splitting, with adelic matrices.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField NumberField.IsCMField IsDedekindDomain
open IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing ComplexConjugate
open TauCeti.GlobalNumberFields

namespace TauCeti.IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n' p : Type*} [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p]

/-- The phase of `n(0, β)` along a transversal is the Gram phase at the image of `β ∈ E⁺`. -/
theorem unipotentSlicePhase_smul_one (β : maximalRealSubfield E)
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    unipotentSlicePhase (1 : n' → ℤˣ) ((β : E) • (1 : Matrix p p E)) X =
      gramChar (selfAdjointAdeleEmbedding E β) X := by
  rw [unipotentSlicePhase_def, gramChar_def]
  simp only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, Matrix.mul_one]
  rw [Matrix.map_smul_one, Matrix.map_smul_one, coe_selfAdjointAdeleEmbedding_snd,
    infiniteAdeleAddChar_half_trace_smul_one
      (infiniteAdeleToComplex_algebraMap_maximalRealSubfield β),
    infiniteAdeleAddChar_half_trace_smul_one (fun v ↦
      (infiniteAdeleToComplex_infiniteAdeleOfReals v _).trans (by
        rw [selfAdjointAdeleEmbedding_fst]))]

end TauCeti.IsotropicSplitting

namespace Matrix.CompleteSplitting

open TauCeti TauCeti.ReproducingModel TauCeti.WeilData TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' p : Type*}
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {V : FramedHermitianSpace E s} (P : CompleteSplitting V.gram p)
  {Φ : CMType E} (W : WeilData Φ)

section Lines

/-- **The line `Λ_β`**: for `β ∈ E⁺`, the span of the columns of `l + j⁻¹ β k` is a Lagrangian. -/
theorem isLagrangian_range_l_add_inv_j_mul_smul_k (β : maximalRealSubfield E) :
    V.gram.IsLagrangian (LinearMap.range (P.l + (W.j⁻¹ * (β : E)) • P.k).mulVecLin) := by
  refine P.isLagrangian_range_l_add_smul_k ?_
  rw [star_mul', star_inv₀, W.star_j, star_eq_complexConj (β : E), complexConj_apply_eq_self,
    inv_neg, neg_mul]

/-- The **line Lagrangians** `Λ_β = span(l + j⁻¹ β k)` for `β ∈ E⁺`, as points of the type of
Lagrangians of `V`. -/
def lineLagrangian (β : maximalRealSubfield E) :
    {L : Submodule E (n → E) // V.gram.IsLagrangian L} :=
  ⟨_, P.isLagrangian_range_l_add_inv_j_mul_smul_k W β⟩

/-- The line Lagrangian `Λ_β` is the span of the columns of `l + j⁻¹ β k`. -/
theorem lineLagrangian_val (β : maximalRealSubfield E) :
    (P.lineLagrangian W β).val = LinearMap.range (P.l + (W.j⁻¹ * (β : E)) • P.k).mulVecLin :=
  (rfl)

/-- When `p` is nonempty, distinct `β` give distinct line Lagrangians. -/
theorem lineLagrangian_injective [Nonempty p] : Function.Injective (P.lineLagrangian W) := by
  intro β β' h
  have h' := CompleteSplitting.range_l_add_smul_k_inj.1 (congrArg Subtype.val h)
  exact Subtype.ext (mul_left_cancel₀ (inv_ne_zero W.j_ne_zero) h')

/-- When `p` is nonempty, no line Lagrangian is the Lagrangian of `P`. -/
theorem lineLagrangian_val_ne [Nonempty p] (β : maximalRealSubfield E) :
    (P.lineLagrangian W β).val ≠ P.lagrangian := by
  intro h
  have h_disj : Disjoint (P.lineLagrangian W β).val (P.lineLagrangian W β).val := by
    have := P.disjoint_range_l_add_k_mul_lagrangian ((W.j⁻¹ * (β : E)) • (1 : Matrix p p E))
    rw [Matrix.mul_smul, Matrix.mul_one] at this
    nth_rewrite 2 [h]
    exact this
  obtain ⟨i⟩ := ‹Nonempty p›
  have hv : (P.l + (W.j⁻¹ * (β : E)) • P.k) *ᵥ Pi.single i 1 ∈
      (P.lineLagrangian W β).val := LinearMap.mem_range_self _ _
  rw [disjoint_self.1 h_disj, Submodule.mem_bot] at hv
  have := congrArg (P.lCoord *ᵥ ·) hv
  rw [mulVec_mulVec, Matrix.mul_add, Matrix.mul_smul, P.lCoord_mul_l, P.lCoord_mul_k, smul_zero,
    add_zero, one_mulVec] at this
  simp at this

/-- Every Lagrangian of `V` other than the Lagrangian of `P` is a line Lagrangian, when `p` has
one element. -/
theorem exists_lineLagrangian_eq_of_ne [Unique p]
    {L : {L : Submodule E (n → E) // V.gram.IsLagrangian L}}
    (hL : L.val ≠ P.lagrangian) : ∃ β, P.lineLagrangian W β = L := by
  rcases P.eq_lagrangian_or_exists_range_l_add_smul_k_eq W.star_j W.j_ne_zero L.property with
    h | ⟨β, hβ, h⟩
  · exact (hL h).elim
  · exact ⟨⟨β, (complexConj_eq_self_iff (K := E) β).1 (by rw [← star_eq_complexConj, hβ])⟩,
      Subtype.ext h⟩

end Lines

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))

section Twist

variable {T : FramedHermitianSpace E (1 : n' → ℤˣ)}
  {θ : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)

/-- The **twist** `ψ(-zα/2) ω(n(0, z), 1) f` of a datum `f` for the signs `(1, s)`, such as a
datum of `Hom(V, T)` for `T` of rank `n′` with trivial signs, by the unipotent element of the
self-adjoint adele `z`, read as a scalar matrix, where `ω` is the split Weil representation. -/
def twist (α : maximalRealSubfield E) (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s))
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns (1 : n' → ℤˣ) s) :=
  (selfAdjointAdeleAddChar E (-α) z : ℂ) • W.splitWeilRep s 1 h₄ h₇
    ((P.copy rfl gram_standard).adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j 0
      (infiniteAdeleOfReals E z.1 • (1 : Matrix p p _), (z.2 : 𝔸ᶠ[E]) • (1 : Matrix p p _)), 1) f

/-- The defining formula of `Matrix.CompleteSplitting.twist`. -/
theorem twist_def (α : maximalRealSubfield E) (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s))
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    P.twist W h₄ h₇ α f z = (selfAdjointAdeleAddChar E (-α) z : ℂ) • W.splitWeilRep s 1 h₄ h₇
      ((P.copy rfl gram_standard).adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j 0
        (infiniteAdeleOfReals E z.1 • (1 : Matrix p p _), (z.2 : 𝔸ᶠ[E]) • (1 : Matrix p p _)),
          1) f :=
  (rfl)

/-- The twist at the zero adele is the identity. -/
@[simp]
theorem twist_zero (α : maximalRealSubfield E) (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s)) :
    P.twist W h₄ h₇ α f 0 = f := by
  simp only [twist_def, AddChar.map_zero_eq_one, Circle.coe_one, one_smul, Prod.fst_zero,
    Prod.snd_zero, map_zero, ZeroMemClass.coe_zero, zero_smul, ← Prod.zero_eq_mk]
  rw [(P.copy rfl gram_standard).adelicUnipotent_zero_zero (j := Units.mk0 W.j W.j_ne_zero)
      W.star_j, ← Prod.one_eq_mk, map_one, one_apply_eq_self]

include hθ in
/-- The values of the twist: `(twist f z)[X] = ψ(-zα/2) ψ(½ tr(z X* X)) f[X]`. -/
theorem mixedValue_twist [μ.IsAddRightInvariant] (α : maximalRealSubfield E)
    (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s))
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    P.mixedValue T W μ θ X (P.twist W h₄ h₇ α f z) =
      selfAdjointAdeleAddChar E (-α) z * gramChar z X *
        P.mixedValue T W μ θ X f := by
  rw [twist_def, map_smul, P.mixedValue_splitWeilRep_adelicUnipotent _ W μ hθ h₄ h₇,
    smul_eq_mul]
  simp only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, Matrix.mul_one,
    gramChar_def]
  ring

open Classical in
include hθ in
/-- **The zero terms of the twist**: for a framed hermitian space `T` of rank `n′` with trivial
signs and a datum `f` of `Hom(V, T)`, along the line Lagrangian `Λ_β` of `β ∈ E⁺`, the zero term of
the twist of `f` at `z` is `∫ f[x] ψ((β + z)(x* x − α)/2) dx`, for the Haar measure of `𝔸^{n′ × p}`
in which the rational vectors have covolume one, where the values `f[x]` are taken with a Haar
probability measure `μ` on the adelic quotient `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem zeroTerm_twist [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] (α : maximalRealSubfield E)
    (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s)) (β : maximalRealSubfield E)
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    (P.lineLagrangian W β).property.zeroTerm T W θ
        (P.twist W h₄ h₇ α f z) =
      ∫ x, P.mixedValue T W μ θ
          ((adelicUncurry E n' p).symm x) f *
        normPhase (α : E) (selfAdjointAdeleEmbedding E β + z) x
        ∂(Measure.pi fun _ : n' × p ↦
          volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).prod
            (Measure.pi fun _ : n' × p ↦ standardFiniteAdeleHaar E) := by
  set ν := (Measure.pi fun _ : n' × p ↦
    volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).prod
      (Measure.pi fun _ : n' × p ↦ standardFiniteAdeleHaar E)
  have : (volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).IsAddHaarMeasure :=
    InfiniteAdeleRing.isAddHaarMeasure_map_ringEquiv_mixedSpace_symm E
  have : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hF := isAddFundamentalDomain_frameCoords_preimage_pi_adeleFundamentalDomain
    (FramedHermitianSpace.standard E (n' × p)) ν
  have hν : ν.real ((FramedHermitianSpace.standard E (n' × p)).frameCoords ⁻¹'
      Set.univ.pi fun _ ↦ adeleFundamentalDomain E) = 1 := by
    rw [measureReal_def, measure_frameCoords_preimage_pi_adeleFundamentalDomain_eq_one,
      ENNReal.toReal_one]
  have hLb : LinearMap.range (P.l + P.k * (W.j⁻¹ • ((β : E) • (1 : Matrix p p E)))).mulVecLin =
      (P.lineLagrangian W β).val := by
    rw [smul_smul, Matrix.mul_smul, Matrix.mul_one, lineLagrangian_val]
  have h := Matrix.IsLagrangian.measureReal_smul_zeroTerm_eq_integral_of_range_l_add_k_mul_eq
    T W μ hθ h₄ h₇ P (P.lineLagrangian W β).property ν hLb hF
    (P.twist W h₄ h₇ α f z)
  rw [hν, one_smul] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, P.mixedValue_twist W h₄ h₇ μ hθ,
    IsotropicSplitting.unipotentSlicePhase_smul_one, normPhase_eq_gramChar_mul,
    gramChar_add, AddChar.map_add_eq_mul, Circle.coe_mul,
    selfAdjointAdeleAddChar_selfAdjointAdeleEmbedding, Circle.coe_one]
  ring

/-- The twist is continuous in the self-adjoint adele. -/
theorem continuous_twist (α : maximalRealSubfield E)
    (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s)) : Continuous (P.twist W h₄ h₇ α f) := by
  have h₁ : Continuous fun z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E] ↦
      (P.copy rfl gram_standard).adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j 0
        (infiniteAdeleOfReals E z.1 • (1 : Matrix p p (InfiniteAdeleRing E)),
          (z.2 : 𝔸ᶠ[E]) • (1 : Matrix p p 𝔸ᶠ[E])) :=
    ((P.copy rfl gram_standard).continuous_adelicUnipotent W.star_j).comp
      (continuous_const.prodMk (((continuous_infiniteAdeleOfReals.comp continuous_fst).smul
        continuous_const).prodMk ((continuous_subtypeVal.comp continuous_snd).smul
          continuous_const)))
  exact (continuous_selfAdjointAdeleAddChar (-α)).smul
    (((W.splitWeilRep s 1 h₄ h₇).continuous_orbit f).comp (h₁.prodMk continuous_const))

end Twist

end Matrix.CompleteSplitting
