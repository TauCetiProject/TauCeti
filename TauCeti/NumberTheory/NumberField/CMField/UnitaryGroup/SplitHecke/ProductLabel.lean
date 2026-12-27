/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Iwahori.Parahoric.LabelSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Label
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Product labels at a split place

Let `E` be a CM field, `ρ` a representation of the finite adelic unitary group on `W` and `w` a
place of `E` split over the maximal totally real subfield. The data `(d, c, x, t)` is a
**product label** of `v ∈ W` at `w` when `c` is a label of degree `d`
(`SecondMoment.IsLabel`), the polynomial `c * ∏ l, (X - x l)` is separable, `d + ∑ l, t l` is the
rank, and `v` has the split label (`Representation.HasSplitLabelAt`) given by the Hall-algebra
product of `labelChar T c` and the characters `θ_T(x l) ∘ det` in the sizes `t l`.

A vector of parahoric type at `w` has a product label: the label of the type, with its roots scaled
by the parameter of the character `ψ` of block `0`, and the parameters of the characters of the
other blocks (`Representation.HasParahoricType.hasSplitProductLabelAt`).

## Main definitions

* `Representation.HasSplitProductLabelAt`: `v` has the product label `(d, c, x, t)` at `w`.

## Main results

* `Representation.hasSplitProductLabelAt_iff`: the five conditions of a product label.
* `Representation.HasParahoricType.hasSplitProductLabelAt`: a parahoric type gives a product
  label.

## References

Adapted from `New.HasProductLabel` and `New.HasParahoricType.hasProductLabel` in
`src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There the characters are given by name through a chosen faithful character; here they are
`θ_T(u)` and `θ_T(x l)` for a character `T` of an algebraically closed field.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Matrix IsLocalRing Polynomial
open TauCeti TauCeti.finiteAdelicUnitaryGroup TauCeti.HallAlgebra

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (finiteAdelicUnitaryGroup E ι) W) (w : HeightOneSpectrum (𝓞 E))
  (hw : w.conjPlace ≠ w) {K : Type*} [Field K]
  [Algebra (ResidueField (w.adicCompletionIntegers E)) K]

/-- `v` has the **product label** `(d, c, x, t)` at the split place `w`: `c` is a label of
degree `d`, `c * ∏ l, (X - x l)` is separable, `d + ∑ l, t l` is the rank, and `v` has the split
label given by the Hall-algebra product of `labelChar T c` and the `θ_T(x l) ∘ det` in the sizes
`t l`. -/
def HasSplitProductLabelAt (v : W) (T : MulChar K ℂ) {s : ℕ} (d : ℕ)
    (c : (ResidueField (w.adicCompletionIntegers E))[X])
    (x : Fin s → (ResidueField (w.adicCompletionIntegers E))ˣ) (t : Fin s → ℕ) : Prop :=
  SecondMoment.IsLabel c ∧ c.natDegree = d ∧
    (c * ∏ l, (X - C (x l : ResidueField (w.adicCompletionIntegers E)))).Separable ∧
    d + ∑ l, t l = Fintype.card ι ∧
    ρ.HasSplitLabelAt w hw v ((labelChar T c *
      ∏ l, rankPart (t l) (T.thetaCharHom (x l)).detChar).toClassFunction ι).val

/-- The five conditions of a product label `(d, c, x, t)` at `w`. -/
theorem hasSplitProductLabelAt_iff {v : W} {T : MulChar K ℂ} {s : ℕ} {d : ℕ}
    {c : (ResidueField (w.adicCompletionIntegers E))[X]}
    {x : Fin s → (ResidueField (w.adicCompletionIntegers E))ˣ} {t : Fin s → ℕ} :
    ρ.HasSplitProductLabelAt w hw v T d c x t ↔
      SecondMoment.IsLabel c ∧ c.natDegree = d ∧
        (c * ∏ l, (X - C (x l : ResidueField (w.adicCompletionIntegers E)))).Separable ∧
        d + ∑ l, t l = Fintype.card ι ∧
        ρ.HasSplitLabelAt w hw v ((labelChar T c *
          ∏ l, rankPart (t l) (T.thetaCharHom (x l)).detChar).toClassFunction ι).val :=
  Iff.rfl

variable [IsAlgClosed K]

/-- **A parahoric type gives a product label.** Let `v` have, at the split place `w`, the
parahoric type `(ψ, χ, g ↦ L (τ g y))` with `L` injective and `y` not killed by the idempotent of
`c`. Let `T` be injective on `{z : K | z ^ (|k| ^ deg P - 1) = 1}` for every irreducible factor
`P ∣ c`, and let `ψ = θ_T(u)` and `χ l = θ_T(x l)` with the `x l` distinct and not roots of `c`
with its roots scaled by `u`. Then `v` has the product label `(|r|, c.scaleRoots u, x, t)`, where
`t l` is the size of the block `l + 1`. -/
theorem HasParahoricType.hasSplitProductLabelAt {r : Type*} [Fintype r] [DecidableEq r] {s : ℕ}
    {v : W} {e : r ↪ ι} {b : ι → Fin (s + 1)}
    {ψ : MulChar (ResidueField (w.adicCompletionIntegers E)) ℂ}
    {χ : Fin s → MulChar (ResidueField (w.adicCompletionIntegers E)) ℂ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (T : MulChar K ℂ)
    {c : (ResidueField (w.adicCompletionIntegers E))[X]}
    (hT : ∀ P : (ResidueField (w.adicCompletionIntegers E))[X], Irreducible P → P ∣ c →
      Set.InjOn T {z | z ^ (Nat.card (ResidueField (w.adicCompletionIntegers E)) ^
        P.natDegree - 1) = 1})
    (u : (ResidueField (w.adicCompletionIntegers E))ˣ) (hψ : ψ = T.thetaCharHom u)
    (x : Fin s → (ResidueField (w.adicCompletionIntegers E))ˣ)
    (hχ : ∀ l, χ l = T.thetaCharHom (x l)) (hx : Function.Injective x)
    (hroot : ∀ l, ¬(c.scaleRoots (u : ResidueField (w.adicCompletionIntegers E))).IsRoot (x l))
    (τ : Representation ℂ (GL r (ResidueField (w.adicCompletionIntegers E))) V)
    (L : V →ₗ[ℂ] W) (hL : Function.Injective L) {y : V}
    (hy : τ.asAlgebraHom (labelIdempotent T r c) y ≠ 0)
    (h : Representation.HasParahoricType (ρ.comp ((ofSplitPlace E ι w hw).comp
      (GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)))))
        v e b ψ χ fun g ↦ L (τ g y)) :
    ρ.HasSplitProductLabelAt w hw v T (Fintype.card r)
      (c.scaleRoots (u : ResidueField (w.adicCompletionIntegers E))) x
      fun l ↦ Fintype.card {i // b i = l.succ} := by
  obtain ⟨hc, hcr⟩ := isLabel_and_natDegree_eq_of_labelIdempotent_ne_zero (n := r) (c := c) T
    fun h0 ↦ hy (by simp [h0])
  obtain ⟨hmon, hsq, hc0⟩ := SecondMoment.isLabel_iff.mp hc
  have hsep : (c.scaleRoots (u : ResidueField (w.adicCompletionIntegers E))).Separable :=
    (PerfectField.separable_iff_squarefree.mpr hsq).scaleRoots u.isUnit
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) →
      GL ι (w.adicCompletionIntegers E), ∀ g, GeneralLinearGroup.map (residue _) (ℓ g) = g :=
    ⟨_, Function.surjInv_eq (GeneralLinearGroup.map_surjective _ residue_surjective)⟩
  refine (hasSplitProductLabelAt_iff ρ w hw).mpr ⟨SecondMoment.isLabel_iff.mpr
    ⟨(monic_scaleRoots_iff _).mpr hmon, hsep.squarefree, ?_⟩, by rw [natDegree_scaleRoots, hcr],
    ?_, ?_, ?_⟩
  · rw [coeff_scaleRoots, Nat.sub_zero]
    exact mul_ne_zero hc0 (pow_ne_zero _ u.ne_zero)
  · refine hsep.mul (separable_prod_X_sub_C_iff.mpr (Units.val_injective.comp hx))
      (IsCoprime.prod_right fun l _ ↦ ?_)
    exact ((prime_X_sub_C _).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp (hroot l))).symm
  · rw [← Fintype.card_congr (Equiv.subtypeEquivRight h.eq_zero_iff_mem_range |>.trans
      e.toEquivRange.symm), ← Fin.sum_univ_succ (f := fun i ↦ Fintype.card {j // b j = i}),
      ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv b)]
  · refine (hasSplitLabelAt_iff hℓ).mpr
      ⟨fun g hg ↦ h.apply_eq_self_of_map_residue_eq_one hg, ?_⟩
    rw [splitLabelSum_def]
    simp only [← hχ]
    exact h.finsum_star_smul_ne_zero T hT u hψ τ L hL hy hℓ

end Representation
