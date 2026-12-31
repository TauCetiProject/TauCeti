/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Twisted.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Degree

/-!
# The degree balance for twisted shtukas

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m ≅ (τE₀)⟦δ⟧` be a twisted shtuka over `S`, along divisors `Dᵢ` of `S × X`
permuted by Frobenius, with at most one leg in each step, and let `X` be proper. The step at a leg
`x_i` changes the degree of the bundles on the fibres `s × X` by the sign `μ_i`, the Frobenius twist
preserves it up to the change of the index, and the fractional twist by `δ` raises it by
`∑ᵢ δᵢ · deg_s Dᵢ`. Hence

`∑ᵢ μ_i = ∑ᵢ δᵢ · deg_s Dᵢ`,

which is `n · deg D_∞` for `D_∞ = ∑ᵢ (δᵢ/n) Dᵢ`. If `D_∞` is supported on graphs of points, the
degrees `deg_s Dᵢ` which occur are one, and the number of legs has the parity of `∑ᵢ δᵢ`. For rank
`n = 2` and `D_∞` the sum of the divisors `(1/2) Γ`, for one graph `Γ` over each closed point at
infinity, this says that the number of legs has the parity of the number of closed points at
infinity, whatever their degrees are.

## Main declarations

* `TwistedShtuka.fiberDegree_bundle`, `TwistedShtuka.fiberDegree_bundle_last`: the degrees of the
  bundles;
* `TwistedShtuka.sum_eq_sum_mul_finrank`: the degree balance;
* `TwistedShtuka.sum_eq_sum`, `TwistedShtuka.even_card_iff`: the case that `D_∞` is supported on
  divisors of degree one;
* `TwistedShtuka.sum_eq_zero`: the case `δ = 0`;
* `TwistedShtuka.isEmpty_of_sum_ne`: there are no shtukas with unbalanced signs.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.2.
-/

public section

open CategoryTheory Limits

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {ha : Nat.card k = p ^ a} {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {σ : Type w} {I : Type w'} [Fintype I] {m : ℕ}

namespace TwistedShtuka

open FiniteLocallyFreeSheaf.FixedRank (fiberDegree fiberDegree_congr fiberDegree_frobeniusTwist)

variable {𝔇 : FrobeniusDivisors ha f S σ} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}
  {μ : I → ℤˣ} {δ : σ →₀ ℤ}

/-- **The degree of the last bundle of a twisted shtuka.** For `X` quasi-compact and quasi-separated
over `k`, the degree of `E_m(d)` on every fibre `s × X` is that of `E₀(ψ_* (d + δ))`, since `E_m(d)`
is isomorphic to the pullback of the latter along `Frob_S × id_X`. -/
theorem fiberDegree_bundle_last [QuasiCompact f] [QuasiSeparated f] (E : TwistedShtuka 𝔇 c n x μ δ)
    (d : σ →₀ ℤ) (s : S.left) :
    fiberDegree (pullback.fst S.hom f)
        ((IwahoriBundle.toFixedRank _ n d).obj (E.bundle (Fin.last m))) s =
      fiberDegree (pullback.fst S.hom f)
        ((IwahoriBundle.toFixedRank _ n ((d + δ).mapDomain 𝔇.index)).obj (E.bundle 0)) s :=
  -- `(τE₀)⟦δ⟧(d)` is `(τE₀)(d + δ)`, and the members of `τE₀` are pullbacks, by definition.
  (fiberDegree_congr _ ((ObjectProperty.ι _).mapIso
    ((𝔇.frobeniusTwistCompToFixedRank n (d + δ)).symm.app _ ≪≫
      (IwahoriBundle.toFixedRank _ n d).mapIso E.frobeniusIso)) s).symm.trans
    (fiberDegree_frobeniusTwist _ s)

variable [IsProper f]

/-- **The degrees of the bundles of a twisted shtuka.** If `X` is proper and there is at most one
leg in each step, the degree of `E_j(d)` on every fibre `s × X` is that of `E₀(d)` plus the sum of
the signs of the legs in the steps before `j`. -/
theorem fiberDegree_bundle (hc : c.Injective) (E : TwistedShtuka 𝔇 c n x μ δ) (d : σ →₀ ℤ)
    (s : S.left) (j : Fin (m + 1)) :
    fiberDegree (pullback.fst S.hom f) ((IwahoriBundle.toFixedRank _ n d).obj (E.bundle j)) s =
      fiberDegree (pullback.fst S.hom f) ((IwahoriBundle.toFixedRank _ n d).obj (E.bundle 0)) s +
        ∑ i with (c i).castSucc < j, (μ i : ℤ) := by
  rw [IwahoriHeckeChain.toFixedRank_obj_bundleFunctor_obj,
    IwahoriHeckeChain.toFixedRank_obj_bundleFunctor_obj]
  exact (E.chain.property.isElementaryOfSign d).fiberDegree_bundle
    (fun i ↦ graphSection_fst (x i)) hc (fun _ ↦ legsCompl_eq_top x) s j

/-- **Degree balance.** Let `X` be proper, let the `Dᵢ` with `δᵢ ≠ 0` be finite over `S`, and let
there be at most one leg in each step. If there is a twisted shtuka over `S` with signs `μ` and
coefficients `δ`, then `∑ᵢ μ_i = ∑ᵢ δᵢ · deg_s Dᵢ` for every point `s` of `S`. -/
theorem sum_eq_sum_mul_finrank (hc : c.Injective)
    (hδ : ∀ i ∈ δ.support, IsFinite ((𝔇.divisor i).subschemeι ≫ pullback.fst S.hom f))
    (E : TwistedShtuka 𝔇 c n x μ δ) (s : S.left) :
    ∑ i, (μ i : ℤ) =
      δ.sum fun i b ↦ b * (((𝔇.divisor i).subschemeι ≫ pullback.fst S.hom f).finrank s : ℤ) := by
  -- Both sides are the difference of the degrees of `E_m(0)` and `E_m(-δ)`, since the latter has
  -- the degree of `E₀(0)`.
  have h₁ := E.fiberDegree_bundle hc 0 s (Fin.last m)
  have h₂ := (E.bundle (Fin.last m)).fiberDegree_toFixedRank_obj (g := pullback.fst S.hom f) (-δ) δ
    hδ (fun i _ ↦ 𝔇.flat i) s
  rw [neg_add_cancel, h₁, E.fiberDegree_bundle_last, neg_add_cancel, Finsupp.mapDomain_zero] at h₂
  simpa [Fin.castSucc_lt_last] using h₂

/-- **Degree balance for divisors of degree one.** Let `X` be proper, let `S` be nonempty, and let
there be at most one leg in each step. If `D_∞` is supported on divisors `Dᵢ` which map
isomorphically to `S`, for instance on graphs of points, then the signs of the legs of a twisted
shtuka add up to `∑ᵢ δᵢ`. There is no condition on the other `Dᵢ`. -/
theorem sum_eq_sum [Nonempty S.left] (hc : c.Injective)
    (hδ : ∀ i ∈ δ.support, IsIso ((𝔇.divisor i).subschemeι ≫ pullback.fst S.hom f))
    (E : TwistedShtuka 𝔇 c n x μ δ) : ∑ i, (μ i : ℤ) = δ.sum fun _ b ↦ b := by
  obtain ⟨s⟩ := ‹Nonempty S.left›
  refine (E.sum_eq_sum_mul_finrank hc (fun i hi ↦ have := hδ i hi; inferInstance) s).trans
    (Finsupp.sum_congr fun i hi ↦ ?_)
  have := hδ i hi
  simp [Scheme.Hom.finrank_eq_one_of_isIso]

/-- **Parity of the number of legs.** Let `X` be proper, let `S` be nonempty, and let there be at
most one leg in each step. If `D_∞` is supported on divisors `Dᵢ` which map isomorphically to `S`,
for instance on graphs of points, the number of legs of a twisted shtuka has the parity of
`∑ᵢ δᵢ`. -/
theorem even_card_iff [Nonempty S.left] (hc : c.Injective)
    (hδ : ∀ i ∈ δ.support, IsIso ((𝔇.divisor i).subschemeι ≫ pullback.fst S.hom f))
    (E : TwistedShtuka 𝔇 c n x μ δ) :
    Even (Fintype.card I) ↔ Even (δ.sum fun _ b ↦ b) := by
  have hμ (i : I) : ((μ i : ℤ) : ZMod 2) = 1 := by
    obtain h | h := Int.units_eq_one_or (μ i) <;> simp [h]
  have h := congrArg (Int.cast : ℤ → ZMod 2) (E.sum_eq_sum hc hδ)
  rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.intCast_eq_zero_iff_even, ← h]
  simp [hμ]

/-- **Without fractional twist the signs add up to zero**, as for shtukas without level structure,
if `X` is proper, `S` is nonempty and there is at most one leg in each step. There is no condition
on the divisors `Dᵢ`. -/
theorem sum_eq_zero [Nonempty S.left] (hc : c.Injective) (E : TwistedShtuka 𝔇 c n x μ 0) :
    ∑ i, (μ i : ℤ) = 0 := by
  simpa using E.sum_eq_sum hc (by simp)

/-- **There are no twisted shtukas with unbalanced signs.** Let `X` be proper, let the `Dᵢ` with
`δᵢ ≠ 0` be finite over `S`, and let there be at most one leg in each step. If
`∑ᵢ μ_i ≠ ∑ᵢ δᵢ · deg_s Dᵢ` at a point `s` of `S`, no twisted shtuka over `S` has these signs and
coefficients. -/
theorem isEmpty_of_sum_ne (hc : c.Injective)
    (hδ : ∀ i ∈ δ.support, IsFinite ((𝔇.divisor i).subschemeι ≫ pullback.fst S.hom f)) (s : S.left)
    (h : ∑ i, (μ i : ℤ) ≠
      δ.sum fun i b ↦ b * (((𝔇.divisor i).subschemeι ≫ pullback.fst S.hom f).finrank s : ℤ)) :
    IsEmpty (TwistedShtuka 𝔇 c n x μ δ) :=
  ⟨fun E ↦ h (E.sum_eq_sum_mul_finrank hc hδ s)⟩

end TwistedShtuka

end

end TauCeti.AlgebraicGeometry
