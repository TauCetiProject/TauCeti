/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NegSourceTheta
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.SplitWeil
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.OrthogonalSum.Basic

/-!
# The doubled datum

Let `E` be a CM field with Weil data `W`, `V` and `T` hermitian spaces with adelic frames of signs
`s` on `n` and `s′` on `n′`, and `u` a unit of `Ô` with `conj u · u = -1`. Write `V⁻` for the
negative of `V` (`TauCeti.FramedHermitianSpace.neg`, the finite frame multiplied by `u`) and `D`
for the antilinear transport `𝒮(Hom(V, T)) → 𝒮(Hom(V⁻, T))` along `x ↦ (x_∞, u⁻¹ x_f)`
(`TauCeti.WeilData.negSource`). The maps `V ⊕ V⁻ → T` are the pairs of maps `V → T` and
`V⁻ → T`, so the data on `Hom(V ⊕ V⁻, T)` contain the products `f ⊠ f₂` of data on `Hom(V, T)` and
on `Hom(V⁻, T)` (`TauCeti.WeilData.boxProd`), along `(n′ × n) ⊕ (n′ × n) ≃ n′ × (n ⊕ n)`.

The **doubled datum** of `f′` and `f` at a constant `c` is `f ⊠ c D f′`
(`TauCeti.WeilData.doubledDatum`): antilinear in `f′` and linear in `f`. For theta functionals `θ`
of `Hom(V, T)` and `Θ` of `Hom(V ⊕ V⁻, T)` there is a constant `c` of modulus one with
`Θ(f ⊠ c D f′) = conj θ(f′) · θ(f)`: both `Θ` on products and `D` change theta functionals only by
a phase. The split Weil representation of `G(V ⊕ V⁻) × G(T)` acts on doubled data at `(1, x)` by
the pair representation `ω_{a,b}(1, x)` of `V` in each argument, for all characters `a`, `b`: the
character `υ₁(det x)^{|n|}` of the split representation is absorbed by the characters that negation
of the source introduces (`TauCeti.WeilData.pairWeilRep_negSource`).

## Main definitions

* `TauCeti.WeilData.doubledDatum`: the datum `f ⊠ c D f′` on `Hom(V ⊕ V⁻, T)`.

## Main results

* `TauCeti.WeilData.dataHeisenbergRep_fromCols_zero_doubledDatum`: the Heisenberg operator of a
  map `(Y, 0)` vanishing on `V⁻` acts on the doubled datum by `ϱ(Y)` on `f`.
* `TauCeti.WeilData.exists_norm_eq_one_apply_doubledDatum`: there is `c` with `‖c‖ = 1` and
  `Θ(f ⊠ c D f′) = conj θ(f′) · θ(f)`.
* `TauCeti.WeilData.isLatticeInvariant_of_apply_doubledDatum`: a form with
  `Θ(f ⊠ c D f′) = conj θ(f′) · θ(f)` for a lattice invariant form `θ` and `c ≠ 0` is invariant
  under the rational vectors of `Hom(V ⊕ V⁻, T)`.
* `TauCeti.WeilData.splitWeilRep_doubledDatum`: the split Weil representation at `(1, x)` acts on
  doubled data by `ω_{a,b}(1, x)` in each argument.
* `TauCeti.WeilData.apply_splitWeilRep_doubledDatum`: `Θ` at the split Weil translate by `(1, x)` of
  the doubled datum of `ω_{a,b}(g′, 1) f′` and `ω_{a,b}(g, 1) f` is
  `conj θ(ω_{a,b}(g′, x) f′) · θ(ω_{a,b}(g, x) f)`.

## Attribution

Adapted from `New.SiegelWeil.doubleDatum`, `New.SiegelWeil.doubleDatum_apply`,
`New.SiegelWeil.theta_doubleDatum` and `New.SiegelWeil.theta_splitWeil_doubleDatum` in
`src/Lib/SiegelWeil/RallisInner/Doubling.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the constant is the canonical
`New.SiegelWeil.negSourceFactor` and the theta functionals are the canonical ones; here the theta
functionals are parameters, the constant `c` is an argument of the doubled datum, and its
existence is a separate statement.

`TauCeti.WeilData.dataHeisenbergRep_fromCols_zero_doubledDatum` is adapted from
`New.SiegelWeil.rho_fromCols_zero_doubleDatum` in `grh/src/Lib/SiegelWeil/RallisInner/Doubling.lean`
of https://github.com/lsernau/grh-lean at commit `72fead1` (Apache 2.0).
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField MeasureTheory
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace WeilData

open ReproducingModel FramedHermitianSpace

section ThetaFunctional

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)]
  {u : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1)

/-- The **doubled datum** `f ⊠ c D f′` on `Hom(V ⊕ V⁻, T)` of data `f′` and `f` on `Hom(V, T)`,
where `D` is the antilinear transport along `x ↦ (x_∞, u⁻¹ x_f)` to `Hom(V⁻, T)`
(`TauCeti.WeilData.negSource`) and `c` is a constant. It is antilinear in `f′` and linear in `f`.
For a suitable `c` of modulus one, theta functionals take it to `conj θ(f′) · θ(f)`
(`TauCeti.WeilData.exists_norm_eq_one_apply_doubledDatum`). -/
def doubledDatum (c : ℂ) :
    W.spaceOfData (pairSigns s' s) →L⋆[ℂ] W.spaceOfData (pairSigns s' s) →L[ℂ]
      W.spaceOfData (pairSigns s' (Sum.elim s (-s))) :=
  (W.boxProd (pairSigns_comp_prodSumDistrib s' (ε₁ := s) (ε₂ := -s) (e := Equiv.refl _)
      (by simp))).flip.comp
    (c • (W.negSource hu (pairSigns_neg_right s' s)).map)

/-- The doubled datum of `f′` and `f` is `f ⊠ c D f′`. -/
theorem doubledDatum_apply (c : ℂ) (f' f : W.spaceOfData (pairSigns s' s)) :
    W.doubledDatum hu c f' f =
      W.boxProd (pairSigns_comp_prodSumDistrib s' (ε₁ := s) (ε₂ := -s) (e := Equiv.refl _)
          (by simp)) f
        (c • (W.negSource hu (pairSigns_neg_right s' s)).map f') :=
  (rfl)

/-- **Heisenberg operators supported on `V` at doubled data.** The Heisenberg operator of a map on
`V ⊕ V⁻` that vanishes on `V⁻` moves only the factor `f` of the doubled datum:
`ϱ(Y, 0)(f ⊠ c D f′) = ϱ(Y) f ⊠ c D f′`. -/
theorem dataHeisenbergRep_fromCols_zero_doubledDatum (c : ℂ)
    (Y : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E])
    (f' f : W.spaceOfData (pairSigns s' s)) :
    W.dataHeisenbergRep (pairSigns s' (Sum.elim s (-s))) (adelicUncurry E n' (n ⊕ n)
        (fromCols Y.1 0, fromCols Y.2 0)) (W.doubledDatum hu c f' f) =
      W.doubledDatum hu c f' (W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n Y) f) := by
  have h := adelicSplitEquiv_adelicUncurry (e := Equiv.refl (n ⊕ n)) (A := Y)
    (C := (0 : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]))
  simp only [Equiv.refl_symm, Equiv.coe_refl, submatrix_id_id, Prod.fst_zero, Prod.snd_zero,
    map_zero] at h
  rw [doubledDatum_apply, doubledDatum_apply, dataHeisenbergRep_boxProd, ← h,
    ContinuousAddEquiv.symm_apply_apply]
  simp

/-- **Theta functionals at doubled data**: for theta functionals `θ` of `Hom(V, T)` and `Θ` of
`Hom(V ⊕ V⁻, T)`, for right-invariant probability measures on the quotients, there is a constant
`c` of modulus one with `Θ(f ⊠ c D f′) = conj θ(f′) · θ(f)` for all data `f′`, `f`. -/
theorem exists_norm_eq_one_apply_doubledDatum (V : FramedHermitianSpace E s)
    (T : FramedHermitianSpace E s')
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν₂ : Measure (((n' × (n ⊕ n) → InfiniteAdeleRing E) × (n' × (n ⊕ n) → 𝔸ᶠ[E])) ⧸
      ((V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).hom T).rationalVectors.range)}
    [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {Θ : W.spaceOfData (pairSigns s' (Sum.elim s (-s))) →L[ℂ] ℂ}
    (hΘ : IsThetaFunctional
      ((V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).hom T).rationalVectors ν₂ Θ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f' f, Θ (W.doubledDatum hu c f' f) = conj (θ f') * θ f := by
  obtain ⟨ν', θ', _, _, hθ'⟩ := W.exists_isProbabilityMeasure_isThetaFunctional
    ((V.neg (coe_star_mul_self_eq_neg_one hu)).hom T)
  -- `θ⁻(c₂ D f) = conj θ(f)`, and `Θ(f₁ ⊠ f₂) = c₁ θ(f₁) θ⁻(f₂)`.
  obtain ⟨c₂, hc₂, h₂⟩ := W.exists_norm_eq_one_apply_smul_negSource_map_eq_conj hu V T hθ hθ'
  obtain ⟨c₁, hc₁, h₁⟩ := hΘ.exists_norm_eq_one_apply_boxProd_of_blocks
    (pairSigns_comp_prodSumDistrib s' (ε₁ := s) (ε₂ := -s) (e := Equiv.refl _) (by simp))
    (frame_hom_of_source_blocks T (S₁ := V) (S₂ := V.neg (coe_star_mul_self_eq_neg_one hu))
      (e := Equiv.refl _) (by simp)) hθ hθ'
  refine ⟨conj c₁ * c₂, by simp [hc₁, hc₂], fun f' f ↦ ?_⟩
  have hc : c₁ * conj c₁ = 1 := by
    rw [RCLike.mul_conj, hc₁]
    simp
  rw [doubledDatum_apply, h₁, mul_smul, map_smul, h₂, smul_eq_mul]
  linear_combination (θ f * conj (θ f')) * hc

/-- **Forms matching lattice invariant forms on doubled data are lattice invariant**: if `θ` is a
form on the data of `Hom(V, T)` invariant under its rational vectors, such as a theta functional,
and a form `Θ` on the data of `Hom(V ⊕ V⁻, T)` satisfies `Θ(f ⊠ c D f′) = conj θ(f′) · θ(f)` for
all data and a constant `c ≠ 0`, then `Θ` is invariant under the rational vectors
of `Hom(V ⊕ V⁻, T)`. -/
theorem isLatticeInvariant_of_apply_doubledDatum (V : FramedHermitianSpace E s)
    (T : FramedHermitianSpace E s') {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    {Θ : W.spaceOfData (pairSigns s' (Sum.elim s (-s))) →L[ℂ] ℂ} {c : ℂ} (hc₀ : c ≠ 0)
    (hc : ∀ f' f, Θ (W.doubledDatum hu c f' f) = conj (θ f') * θ f) :
    IsLatticeInvariant
      ((V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).hom T).rationalVectors Θ := by
  -- `θ = r θ₀` for a theta functional `θ₀`, and `Θ` is a multiple of a theta functional
  -- `Θ₀`: both are determined by their values on products `f ⊠ D f′`.
  obtain ⟨ν, θ₀, _, _, hθ'⟩ := W.exists_isProbabilityMeasure_isThetaFunctional (V.hom T)
  obtain ⟨r, rfl⟩ : ∃ r : ℂ, θ = r • θ₀ :=
    ⟨_, hθ'.eq_smul (W.isSelfDualLattice_rationalVectors _) hθ⟩
  obtain ⟨ν₂, Θ₀, _, _, hΘ₀⟩ := W.exists_isProbabilityMeasure_isThetaFunctional
    ((V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).hom T)
  obtain ⟨c₀, -, h₀⟩ := W.exists_norm_eq_one_apply_doubledDatum hu V T hθ' hΘ₀
  -- The doubled datum is `c • (f ⊠ D f′)`.
  have hbox (c' : ℂ) (f' f : W.spaceOfData (pairSigns s' s)) : W.doubledDatum hu c' f' f =
      c' • W.boxProd (pairSigns_comp_prodSumDistrib s' (ε₁ := s) (ε₂ := -s) (e := Equiv.refl _)
        (by simp)) f ((W.negSource hu (pairSigns_neg_right s' s)).map f') := by
    rw [doubledDatum_apply, map_smul]
  -- `Θ = (conj r · r c₀ / c) • Θ₀` on the translates `ϱ(y) vac = ϱ(y₁) vac ⊠ ϱ(y₂) vac`, with
  -- `ϱ(y₂) vac = D f′` for some `f′`.
  have hΘ : Θ = (conj r * r * c₀ / c) • Θ₀ := by
    refine ReproducingModel.hom_ext fun y ↦ ?_
    rw [← dataVacuum_eq, ← dataHeisenbergRep_eq,
      ← W.boxProd_dataVacuum (pairSigns_comp_prodSumDistrib s' (ε₁ := s) (ε₂ := -s)
        (e := Equiv.refl _) (by simp)), dataHeisenbergRep_boxProd]
    let e := (Equiv.prodSumDistrib n' n n).symm.trans
      ((Equiv.refl n').prodCongr (Equiv.refl (n ⊕ n)))
    obtain ⟨f', hf'⟩ := (W.negSource hu (pairSigns_neg_right s' s)).map_bijective.2
      (W.dataHeisenbergRep _ ((adelicSplitEquiv E e).symm y).2 (W.dataVacuum _))
    rw [← hf']
    have h₁ := hc f' (W.dataHeisenbergRep _ ((adelicSplitEquiv E e).symm y).1 (W.dataVacuum _))
    have h₂ := h₀ f' (W.dataHeisenbergRep _ ((adelicSplitEquiv E e).symm y).1 (W.dataVacuum _))
    rw [hbox, map_smul, smul_eq_mul] at h₁ h₂
    simp only [_root_.smul_apply, smul_eq_mul, map_mul] at h₁
    rw [_root_.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc₀]
    linear_combination h₁ - conj r * r * h₂
  rw [hΘ]
  exact hΘ₀.isLatticeInvariant.smul _

end ThetaFunctional

section WeilRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)]
  {u : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **The split Weil representation on doubled data**: the split Weil representation of
`G(V ⊕ V⁻) × G(T)` at `(1, x)` acts on the doubled datum of `f′` and `f` by the pair
representation `ω_{a,b}(1, x)` of `V` in each argument, for all characters `a`, `b`. -/
theorem splitWeilRep_doubledDatum (a b : normOneAutomorphicCharacters E) (c : ℂ)
    (x : adelicUnitaryGroup E s') (f' f : W.spaceOfData (pairSigns s' s)) :
    W.splitWeilRep (Sum.elim s (-s)) s' h₄ h₇ (1, x) (W.doubledDatum hu c f' f) =
      W.doubledDatum hu c (W.pairWeilRep s s' a b h₄ h₇ (1, x) f')
        (W.pairWeilRep s s' a b h₄ h₇ (1, x) f) := by
  -- At `(1, x)` the operator `ω_{χ,η}(1, x)` does not depend on `η`.
  have hη {m : Type _} [Fintype m] [DecidableEq m] {t : m → ℤˣ}
      (χ η η' : normOneAutomorphicCharacters E) :
      W.pairWeilRep t s' χ η h₄ h₇ (1, x) = W.pairWeilRep t s' χ η' h₄ h₇ (1, x) := by
    ext1 v
    simp only [pairWeilRep_apply, pairCharacter_apply, map_one]
  have hs : Sum.elim s (-s) ∘ Equiv.refl (n ⊕ n) = Sum.elim s (-s) := by simp
  have hcard : Fintype.card (n ⊕ n) / 2 = Fintype.card n := by
    rw [Fintype.card_sum, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
  -- `υ₁^{|n|} = a · a⁻¹ υ₁^{|n|}`, and `a⁻¹ υ₁^{|n|}` is the first character of `V⁻`.
  rw [splitWeilRep_def, hcard, ← mul_inv_cancel_left a (normOneAutomorphicRestriction W.υ ^ _),
    hη _ 1 b, doubledDatum_apply, doubledDatum_apply,
    W.pairWeilRep_boxProd_of_source_blocks h₄ h₇ hs a _ b x (g₁ := 1) (g₂ := 1)
      (by rw [Prod.mk_one_one, map_one, map_one, OneMemClass.coe_one, OneMemClass.coe_one]),
    map_smul, hη (a⁻¹ * _) b (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n'),
    ← pairWeilRep_negSource, map_one]

/-- **Theta functionals at split Weil translates of doubled data**: if
`Θ(f ⊠ c D f′) = conj θ(f′) · θ(f)` for all data, then `Θ` at the split Weil translate by `(1, x)`
of the doubled datum of `ω_{a,b}(g′, 1) f′` and `ω_{a,b}(g, 1) f` is
`conj θ(ω_{a,b}(g′, x) f′) · θ(ω_{a,b}(g, x) f)`. -/
theorem apply_splitWeilRep_doubledDatum {c : ℂ}
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    {Θ : W.spaceOfData (pairSigns s' (Sum.elim s (-s))) →L[ℂ] ℂ}
    (hc : ∀ f' f, Θ (W.doubledDatum hu c f' f) = conj (θ f') * θ f)
    (a b : normOneAutomorphicCharacters E) (f' f : W.spaceOfData (pairSigns s' s))
    (g' g : adelicUnitaryGroup E s) (x : adelicUnitaryGroup E s') :
    Θ (W.splitWeilRep (Sum.elim s (-s)) s' h₄ h₇ (1, x)
        (W.doubledDatum hu c (W.pairWeilRep s s' a b h₄ h₇ (g', 1) f')
          (W.pairWeilRep s s' a b h₄ h₇ (g, 1) f))) =
      conj (θ (W.pairWeilRep s s' a b h₄ h₇ (g', x) f')) *
        θ (W.pairWeilRep s s' a b h₄ h₇ (g, x) f) := by
  have h (k : adelicUnitaryGroup E s) (v : W.spaceOfData (pairSigns s' s)) :
      W.pairWeilRep s s' a b h₄ h₇ (1, x) (W.pairWeilRep s s' a b h₄ h₇ (k, 1) v) =
        W.pairWeilRep s s' a b h₄ h₇ (k, x) v := by
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  rw [W.splitWeilRep_doubledDatum hu h₄ h₇ a b, h, h, hc]

end WeilRep

end WeilData

end TauCeti
