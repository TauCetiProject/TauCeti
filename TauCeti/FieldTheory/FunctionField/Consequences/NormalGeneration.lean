/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.BasePointFree
public import TauCeti.FieldTheory.FunctionField.Consequences.Nonspecial
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Pencil
import TauCeti.FieldTheory.FunctionField.RiemannRoch.SectionRing.Basic

/-!
# Normal generation of linear systems of degree at least `3g`

Let `F / k` be a function field of genus `g` with exact constants. A divisor `D` is *normally
generated* when every section of `nD` is a sum of products of `n` sections of `D`, that is,
`L(nD) ⊆ L(D)ⁿ` for every `n`; equivalently, the section ring `⨁ₙ L(nD)` is generated in degree one.
For a divisor of positive degree this is the condition under which the complete linear system of
`D` embeds the curve of `F` as a closed subscheme of the projective space of `L(D)`
(`TauCeti.AlgebraicGeometry.twoChartModel.isClosedImmersion_toProjSymmetricAlgebra`, for pole
divisors of transcendental functions); the zero divisor is normally generated, but its linear
system maps the curve to a point. This file proves that, over an infinite field `k` and when `F`
has at least `g` rational places (for instance over an algebraically closed `k`), **every divisor
of degree at least `3g` is normally generated** (`TauCeti.riemannRochSpace_nsmul_le_pow`). In genus
at least two this applies to the tricanonical divisor `3W`, of degree `6g - 6 ≥ 3g`.

Castelnuovo and Mumford proved normal generation in degree at least `2g + 1`, the optimal bound,
by an argument that needs more than Riemann–Roch. The range `deg D ≥ 3g` follows from Riemann–Roch
and the base-point-free pencil calculation alone:

* **Sums of Riemann–Roch spaces.** If `X ⊓ Y` is nonspecial, then
  `L(X ⊔ Y) = L(X) + L(Y)`: both sides have dimension `deg (X ⊔ Y) + 1 - g`
  (`TauCeti.riemannRochSpace_sup_of_indexOfSpecialty_inf_eq_zero`).
* **The base-point-free pencil trick.** If `s₀, s₁ ∈ L(A)` have no common zero, which reads
  `div s₀ ⊓ div s₁ = -A`, and `E - A` is nonspecial, then
  `L(A + E) = s₀ L(E) + s₁ L(E)` (`TauCeti.riemannRochSpace_add_eq_sup_of_principal_inf_eq_neg`).
  For the sections `1, z` of a pole divisor `A = (z)_∞` this is
  `TauCeti.riemannRochSpace_add_poles_eq_sup`, there with a degree bound in place of
  nonspeciality. Over an infinite field every base-point-free divisor carries two such sections
  (`TauCeti.Divisor.IsBasePointFree.exists_principal_inf_principal_eq_neg`), so the products
  `L(A) L(E)` span `L(A + E)`.
* **Adding back rational places.** Choose an effective nonspecial divisor `G` of degree `g`
  supported on rational places (Stichtenoth, Proposition 1.6.12). The pencil trick for
  `A = D - G`, which has degree at least `2g` and so is base-point-free, gives
  `L(2D - G) ⊆ L(D) L(D)`. Adding the places of `G` back one at a time raises `ℓ` by at most one,
  and a product of sections attaining their pole orders at the added place accounts for it
  (`TauCeti.riemannRochSpace_add_le_mul`).

In degrees `n ≥ 3` the pencil trick applies directly with `A = D`, `E = (n - 1) D`, since
`(n - 2) D` is nonspecial.

Two sections `s₀, s₁` with no common zero also rewrite `D` as the pole divisor of the function
`s₁ / s₀`, up to a principal divisor
(`TauCeti.Divisor.IsBasePointFree.exists_poles_eq_add_principal`).
So in genus at least two, under the same hypotheses on `k` and the rational places, the
tricanonical class contains the pole divisor of a function whose section ring is generated in
degree one
(`TauCeti.Divisor.IsRiemannRochDivisor.exists_poles_eq_three_nsmul_add_principal_and_le_pow`):
this is the hypothesis of the projective embedding of the two-chart model by the sections of a pole
divisor.

## Main results

* `TauCeti.riemannRochSpace_add_le_mul`: `L(D + E) ⊆ L(D) L(E)`, using an effective divisor `G`
  supported on rational places with `E - D + G` nonspecial.
* `TauCeti.riemannRochSpace_nsmul_le_pow`: **divisors of degree at least `3g` are normally
  generated**, and `TauCeti.riemannRochSpace_nsmul_le_pow_of_isAlgClosed` over an algebraically
  closed field.
* `TauCeti.exists_poles_eq_add_principal_and_le_pow`: every divisor of degree at least `3g`
  is linearly equivalent to a normally generated pole divisor.
* `TauCeti.Divisor.IsRiemannRochDivisor.riemannRochSpace_nsmul_three_nsmul_le_pow`,
  `TauCeti.Divisor.IsRiemannRochDivisor.exists_poles_eq_three_nsmul_add_principal_and_le_pow`: in
  genus at least two the tricanonical divisor, and a pole divisor in its class, are normally
  generated.

The general ingredients live with their subjects: the sum formula and the monotonicity of the index
of specialty in `TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus`, the pencil trick in
`TauCeti.FieldTheory.FunctionField.RiemannRoch.Pencil`, the sections of base-point-free divisors
in `TauCeti.FieldTheory.FunctionField.Consequences.BasePointFree`, and the one-place step
`TauCeti.riemannRochSpace_le_of_sub_ofPoint_le` in
`TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic`.

The hypotheses that `k` be infinite and that `F` have `g` rational places serve the proof, to find
base-point-free pencils and to add back places one at a time; this file does not prove normal
generation without them.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section IV.3, for the
  base-point-free pencil argument and embeddings by complete linear systems.
* D. Mumford, *Varieties defined by quadratic equations*, in *Questions on Algebraic Varieties*
  (C.I.M.E., Varenna, 1969), Cremonese, Rome, 1970, 29–100, for normal generation of linear
  systems of degree at least `2g + 1` on curves.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Definition 1.5.1 and Proposition 1.6.12.
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

open Divisor

/-- Adding back one rational place `Q`: if `G` is effective, `deg (D - G) ≥ 2g`, `deg E ≥ 2g` and
the products `L(D) L(E)` contain `L(D - G - Q + E)`, then they contain `L(D - G + E)`. A product of
sections of `L(D - G)` and of `L(E)` attaining their pole orders at `Q` accounts for the
difference. -/
private theorem riemannRochSpace_sub_add_le_mul_of_sub_ofPoint (hF : IsFunctionField k F)
    {D E G : Divisor k F} {Q : Place k F} (hQ : Q.degree = 1)
    (hG : 0 ≤ G) (hDG : 2 * (genus k F : ℤ) ≤ degree (D - G))
    (hE : 2 * (genus k F : ℤ) ≤ degree E)
    (hle : riemannRochSpace (D - G - WeilDivisor.ofPoint Q + E) ≤
      riemannRochSpace D * riemannRochSpace E) :
    riemannRochSpace (D - G + E) ≤ riemannRochSpace D * riemannRochSpace E := by
  -- A rational place makes `k` the exact constant field.
  have hex := Q.isIntegrallyClosedIn_of_degree_eq_one hQ
  obtain ⟨s, hsL, hs0, hsQ⟩ := (isBasePointFree_iff_forall_exists_ord_eq hF).mp
    (isBasePointFree_of_two_mul_genus_le hF hex hDG) Q
  obtain ⟨t, htL, ht0, htQ⟩ := (isBasePointFree_iff_forall_exists_ord_eq hF).mp
    (isBasePointFree_of_two_mul_genus_le hF hex hE) Q
  refine riemannRochSpace_le_of_sub_ofPoint_le hF hQ ?_
    (Submodule.mul_mem_mul (riemannRochSpace_mono (sub_le_self D hG) hsL) htL)
    (mul_mem_riemannRochSpace_add hsL htL) (mul_ne_zero hs0 ht0) ?_
  · rwa [show D - G + E - WeilDivisor.ofPoint Q = D - G - WeilDivisor.ofPoint Q + E by abel]
  · rw [Q.ord_mul hs0 ht0, hsQ, htQ, WeilDivisor.coeff_add]
    ring

/-- Adding back the rational places of an effective divisor `G` of degree `n`, one at a time: if
`deg (D - G) ≥ 2g`, `deg E ≥ 2g` and the products `L(D) L(E)` contain `L(D - G + E)`, then they
contain `L(D + E)`. -/
private theorem riemannRochSpace_add_le_mul_of_sub_add_le (hF : IsFunctionField k F)
    {D E : Divisor k F}
    (hE : 2 * (genus k F : ℤ) ≤ degree E) (n : ℕ) :
    ∀ G : Divisor k F, 0 ≤ G → (∀ P ∈ G.support, P.degree = 1) → degree G = n →
      2 * (genus k F : ℤ) ≤ degree (D - G) →
      riemannRochSpace (D - G + E) ≤ riemannRochSpace D * riemannRochSpace E →
      riemannRochSpace (D + E) ≤ riemannRochSpace D * riemannRochSpace E := by
  induction n with
  | zero =>
    intro G hG _ hdeg _ hle
    rwa [(degree_eq_zero_iff hF hG).mp (by exact_mod_cast hdeg), sub_zero] at hle
  | succ n ih =>
    intro G hG hrat hdeg hDG hle
    -- Remove one place `Q` of `G`, and apply the induction hypothesis to `G - Q`.
    obtain ⟨Q, hQ⟩ := WeilDivisor.exists_pos_coeff_of_ne_zero hG
      (fun h : G = 0 ↦ by simp [h] at hdeg; omega)
    have hQ1 := hrat Q (WeilDivisor.mem_support_iff.mpr hQ.ne')
    have hG' : 0 ≤ G - WeilDivisor.ofPoint Q := WeilDivisor.sub_ofPoint_nonneg hG hQ
    have hDG' : 2 * (genus k F : ℤ) ≤ degree (D - (G - WeilDivisor.ofPoint Q)) := by
      simp only [degree_sub, degree_ofPoint, hQ1] at hDG ⊢
      omega
    refine ih _ hG' (fun P hP ↦ ?_) ?_ hDG' ?_
    · by_cases hPQ : P = Q
      · exact hPQ ▸ hQ1
      · refine hrat P (WeilDivisor.mem_support_iff.mpr ?_)
        simpa [WeilDivisor.coeff_ofPoint_of_ne hPQ] using WeilDivisor.mem_support_iff.mp hP
    · simp only [degree_sub, degree_ofPoint, hQ1, hdeg]
      push_cast
      ring
    · refine riemannRochSpace_sub_add_le_mul_of_sub_ofPoint hF hQ1 hG' hDG' hE ?_
      rwa [show D - (G - WeilDivisor.ofPoint Q) - WeilDivisor.ofPoint Q = D - G by abel]

/-- **Products of linear systems, adding back rational places.** Over an infinite exact constant
field, let `G` be an effective divisor supported on rational places, with `deg (D - G) ≥ 2g`,
`deg E ≥ 2g` and `E - D + G` nonspecial. Then every section of `D + E` is a
sum of products of a section of `D` with a section of `E`. -/
theorem riemannRochSpace_add_le_mul [Infinite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D E G : Divisor k F} (hG : 0 ≤ G)
    (hrat : ∀ P ∈ G.support, P.degree = 1) (hDG : 2 * (genus k F : ℤ) ≤ degree (D - G))
    (hE : 2 * (genus k F : ℤ) ≤ degree E) (hspec : indexOfSpecialty (E - D + G) = 0) :
    riemannRochSpace (D + E) ≤ riemannRochSpace D * riemannRochSpace E := by
  obtain ⟨s₀, s₁, hs⟩ :=
    (isBasePointFree_of_two_mul_genus_le hF hex hDG).exists_principal_inf_principal_eq_neg hF
  have hdegG : 0 ≤ degree G := degree_nonneg hG
  refine riemannRochSpace_add_le_mul_of_sub_add_le hF hE (degree G).toNat G hG hrat
    (Int.toNat_of_nonneg hdegG).symm hDG ?_
  refine (riemannRochSpace_add_le_mul_of_principal_inf_eq_neg hF hs ?_).trans
    (mul_le_mul_left (riemannRochSpace_mono (sub_le_self D hG)) _)
  rwa [show E - (D - G) = E - D + G by abel]

/-- **Divisors of degree at least `3g` are normally generated.** Let `F / k` have exact constants
and genus `g`, over an infinite field `k`, with at least `g` rational places. If
`deg D ≥ 3g`, then for every `n` every section of `nD` is a sum of products of `n` sections of
`D`: the section ring of `D` is generated in degree one. -/
theorem riemannRochSpace_nsmul_le_pow [Infinite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F)
    (hrat : (genus k F : ℕ∞) ≤ {P : Place k F | P.degree = 1}.encard) {D : Divisor k F}
    (hD : 3 * (genus k F : ℤ) ≤ degree D) (n : ℕ) :
    riemannRochSpace (n • D) ≤ riemannRochSpace D ^ n := by
  refine Divisor.riemannRochSpace_nsmul_le_pow_of_forall_succ_nsmul_le_mul hF hex
    (fun m hm ↦ ?_) n
  rw [succ_nsmul']
  rcases eq_or_ne m 1 with rfl | hm1
  · -- `L(2D) ⊆ L(D) L(D)`, through a nonspecial divisor of degree `g` on rational places.
    obtain ⟨G, hG, hGT, hGdeg, -, hGspec⟩ := exists_degree_eq_genus_dim_eq_one hF hex
      (T := {P : Place k F | P.degree = 1}) (fun _ h ↦ h) hrat
    rw [one_nsmul]
    refine riemannRochSpace_add_le_mul hF hex hG (fun P hP ↦ hGT hP) ?_ (by omega) ?_
    · rw [degree_sub, hGdeg]
      omega
    · rwa [sub_self, zero_add]
  · -- In degree `m + 1 ≥ 3` the pencil trick applies directly: `(m - 1) D` is nonspecial.
    have hm2 : 2 ≤ m := by omega
    have hdeg : degree (m • D) = m * degree D := by rw [map_nsmul, nsmul_eq_mul]
    refine riemannRochSpace_add_le_mul hF hex le_rfl (by simp) (by rw [sub_zero]; omega)
      (by rw [hdeg]; nlinarith) ?_
    refine indexOfSpecialty_eq_zero_of_two_mul_genus_sub_one_le_degree hF hex ?_
    rw [add_zero, degree_sub, hdeg]
    have : (2 : ℤ) ≤ m := by exact_mod_cast hm2
    nlinarith

/-- **Divisors of degree at least `3g` are normally generated over an algebraically closed
field**: every section of `nD` is a sum of products of `n` sections of `D`. -/
theorem riemannRochSpace_nsmul_le_pow_of_isAlgClosed [IsAlgClosed k] (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : 3 * (genus k F : ℤ) ≤ degree D) (n : ℕ) :
    riemannRochSpace (n • D) ≤ riemannRochSpace D ^ n := by
  refine riemannRochSpace_nsmul_le_pow hF isIntegrallyClosedIn_of_isAlgClosed ?_ hD n
  rw [(Place.infinite_setOf_degree_eq_one hF).encard_eq]
  exact le_top

/-- **Every divisor of degree at least `3g` is linearly equivalent to a normally generated pole
divisor**, over an infinite exact constant field with at least `g` rational places: some function
`z` has pole divisor `D + div s`, and every section of `n (z)_∞` is a sum of products of `n`
sections of `(z)_∞`. -/
theorem exists_poles_eq_add_principal_and_le_pow [Infinite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F)
    (hrat : (genus k F : ℕ∞) ≤ {P : Place k F | P.degree = 1}.encard) {D : Divisor k F}
    (hD : 3 * (genus k F : ℤ) ≤ degree D) :
    ∃ z s : Fˣ, poles hF z = D + principal hF s ∧
      ∀ n : ℕ, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n := by
  obtain ⟨z, s, hz⟩ := (isBasePointFree_of_two_mul_genus_le hF hex
    (D := D) (by omega)).exists_poles_eq_add_principal hF
  refine ⟨z, s, hz, riemannRochSpace_nsmul_le_pow hF hex hrat ?_⟩
  rwa [hz, degree_add, degree_principal, add_zero]

namespace Divisor

/-- The shared prelude of the tricanonical corollaries: in genus at least two with at least `g`
rational places, `k` is the exact constant field of `F` (a rational place exists), and the
tricanonical divisor has degree at least `3g`. -/
private theorem IsRiemannRochDivisor.isIntegrallyClosedIn_and_three_mul_genus_le_degree
    (hF : IsFunctionField k F)
    (hrat : (genus k F : ℕ∞) ≤ {P : Place k F | P.degree = 1}.encard) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hg : 2 ≤ genus k F) :
    IsIntegrallyClosedIn k F ∧ 3 * (genus k F : ℤ) ≤ degree (3 • W) := by
  obtain ⟨P, hP⟩ := Set.one_le_encard_iff_nonempty.mp
    (hrat.trans' (by exact_mod_cast (show 1 ≤ genus k F by omega)))
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  refine ⟨hex, ?_⟩
  rw [map_nsmul, nsmul_eq_mul, hW.degree_eq hF hex]
  push_cast
  omega

/-- **The tricanonical divisor is normally generated** in genus at least two, over an infinite
field when `F` has at least `g` rational places (for instance over an algebraically
closed field): for a canonical divisor `W`, every section of `n (3W)` is a sum of products of `n`
sections of `3W`, since `deg 3W = 6g - 6 ≥ 3g`. -/
theorem IsRiemannRochDivisor.riemannRochSpace_nsmul_three_nsmul_le_pow [Infinite k]
    (hF : IsFunctionField k F)
    (hrat : (genus k F : ℕ∞) ≤ {P : Place k F | P.degree = 1}.encard) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hg : 2 ≤ genus k F) (n : ℕ) :
    riemannRochSpace (n • 3 • W) ≤ riemannRochSpace (3 • W) ^ n := by
  obtain ⟨hex, hdeg⟩ := hW.isIntegrallyClosedIn_and_three_mul_genus_le_degree hF hrat hg
  exact riemannRochSpace_nsmul_le_pow hF hex hrat hdeg n

/-- **The tricanonical class contains a normally generated pole divisor** in genus at least two,
over an infinite field when `F` has at least `g` rational places (for instance over
an algebraically closed field): some function `z` has pole divisor `3W + div s` for a function
`s`, and every section of `n (z)_∞` is a sum of products of `n` sections of `(z)_∞`. This is the
hypothesis under which the sections of `(z)_∞` embed the two-chart model built from `z` as a closed
subscheme of the projective space of `L((z)_∞) ≅ L(3W)`. -/
theorem IsRiemannRochDivisor.exists_poles_eq_three_nsmul_add_principal_and_le_pow [Infinite k]
    (hF : IsFunctionField k F)
    (hrat : (genus k F : ℕ∞) ≤ {P : Place k F | P.degree = 1}.encard) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hg : 2 ≤ genus k F) :
    ∃ z s : Fˣ, poles hF z = 3 • W + principal hF s ∧
      ∀ n : ℕ, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n := by
  obtain ⟨hex, hdeg⟩ := hW.isIntegrallyClosedIn_and_three_mul_genus_le_degree hF hrat hg
  exact exists_poles_eq_add_principal_and_le_pow hF hex hrat hdeg

end Divisor

end TauCeti
