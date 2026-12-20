/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.BasePointFree
public import TauCeti.FieldTheory.FunctionField.Consequences.Nonspecial
import Mathlib.GroupTheory.CosetCover
import TauCeti.FieldTheory.FunctionField.RiemannRoch.SectionRing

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

In degrees `n ≥ 2` the pencil trick applies directly, since `(n - 1) D` is nonspecial.

Two sections `s₀, s₁` with no common zero also rewrite `D` as the pole divisor of the function
`s₁ / s₀`, up to a principal divisor
(`TauCeti.Divisor.IsBasePointFree.exists_poles_eq_add_principal`).
So in genus at least two, over an algebraically closed field, the tricanonical class contains the
pole divisor of a function whose section ring is generated in degree one
(`TauCeti.Divisor.IsRiemannRochDivisor.exists_poles_eq_three_nsmul_add_principal_and_le_pow`):
this is the hypothesis of the projective embedding of the two-chart model by the sections of a pole
divisor.

## Main results

* `TauCeti.Divisor.indexOfSpecialty_antitone`: enlarging a divisor does not raise its index of
  specialty.
* `TauCeti.riemannRochSpace_sup_of_indexOfSpecialty_inf_eq_zero`: `L(X ⊔ Y) = L(X) + L(Y)` when
  `X ⊓ Y` is nonspecial.
* `TauCeti.riemannRochSpace_add_eq_sup_of_principal_inf_eq_neg`,
  `TauCeti.riemannRochSpace_add_le_mul_of_principal_inf_eq_neg`: the base-point-free pencil trick.
* `TauCeti.Divisor.IsBasePointFree.exists_forall_ord_eq`: over an infinite field, a
  base-point-free linear system has a section attaining its pole order at finitely many given
  places.
* `TauCeti.Divisor.IsBasePointFree.exists_principal_inf_principal_eq_neg`: a base-point-free
  divisor has two sections with no common zero over an infinite field, and
  `TauCeti.Divisor.IsBasePointFree.exists_poles_eq_add_principal`: it is linearly equivalent to a
  pole divisor.
* `TauCeti.riemannRochSpace_add_le_mul`: `L(D + E) ⊆ L(D) L(E)` from a nonspecial divisor on
  rational places.
* `TauCeti.riemannRochSpace_nsmul_le_pow`: **divisors of degree at least `3g` are normally
  generated**, and `TauCeti.riemannRochSpace_nsmul_le_pow_of_isAlgClosed` over an algebraically
  closed field.
* `TauCeti.Divisor.IsRiemannRochDivisor.riemannRochSpace_nsmul_three_nsmul_le_pow`,
  `TauCeti.Divisor.IsRiemannRochDivisor.exists_poles_eq_three_nsmul_add_principal_and_le_pow`: in
  genus at least two the tricanonical divisor, and a pole divisor in its class, are normally
  generated.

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

namespace Divisor

/-- **Enlarging a divisor does not raise its index of specialty**: for `X ≤ Y`,
`i(Y) ≤ i(X)`, since `ℓ` grows by at most the increase in degree. -/
theorem indexOfSpecialty_antitone (hF : IsFunctionField k F) :
    Antitone (indexOfSpecialty : Divisor k F → ℤ) := by
  intro X Y h
  have := dim_le_dim_add_degree_sub hF h
  rw [indexOfSpecialty_def, indexOfSpecialty_def]
  omega

/-- A divisor above a nonspecial divisor is nonspecial. -/
theorem indexOfSpecialty_eq_zero_of_le (hF : IsFunctionField k F) {X Y : Divisor k F}
    (h : X ≤ Y) (hX : indexOfSpecialty X = 0) : indexOfSpecialty Y = 0 :=
  le_antisymm (hX ▸ indexOfSpecialty_antitone hF h) (indexOfSpecialty_nonneg hF Y)

end Divisor

open Divisor

/-- **Sums of Riemann–Roch spaces**: if `X ⊓ Y` is nonspecial, then
`L(X ⊔ Y) = L(X) + L(Y)`. All four divisors are nonspecial, and
`deg (X ⊔ Y) + deg (X ⊓ Y) = deg X + deg Y`, so both sides have the same dimension. -/
theorem riemannRochSpace_sup_of_indexOfSpecialty_inf_eq_zero (hF : IsFunctionField k F)
    {X Y : Divisor k F} (h : indexOfSpecialty (X ⊓ Y) = 0) :
    riemannRochSpace (X ⊔ Y) = riemannRochSpace X ⊔ riemannRochSpace Y := by
  have hX := indexOfSpecialty_eq_zero_of_le hF inf_le_left h
  have hY := indexOfSpecialty_eq_zero_of_le hF inf_le_right h
  have hXY := indexOfSpecialty_eq_zero_of_le hF (Y := X ⊔ Y) (inf_le_left.trans le_sup_left) h
  have hdeg : degree (X ⊔ Y) + degree (X ⊓ Y) = degree X + degree Y := by
    rw [← degree_add, ← degree_add]
    congr 1
    ext P
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sup, WeilDivisor.coeff_inf]
    omega
  have := finiteDimensional_riemannRochSpace hF X
  have := finiteDimensional_riemannRochSpace hF Y
  have := finiteDimensional_riemannRochSpace hF (X ⊔ Y)
  refine (Submodule.eq_of_le_of_finrank_eq
    (sup_le (riemannRochSpace_mono le_sup_left) (riemannRochSpace_mono le_sup_right)) ?_).symm
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (riemannRochSpace X) (riemannRochSpace Y)
  rw [← riemannRochSpace_inf, ← dim_def, ← dim_def, ← dim_def] at hdim
  rw [← dim_def]
  rw [indexOfSpecialty_def] at h hX hY hXY
  omega

/-- **The base-point-free pencil trick.** Let `s₀, s₁` be sections of `L(A)` with no common zero,
which is the condition `div s₀ ⊓ div s₁ = -A`. If `E - A` is nonspecial, then
`L(A + E) = s₀ L(E) + s₁ L(E)`, where `sᵢ L(E) = L(E - div sᵢ)`. -/
theorem riemannRochSpace_add_eq_sup_of_principal_inf_eq_neg (hF : IsFunctionField k F)
    {A E : Divisor k F} {s₀ s₁ : Fˣ} (hs : principal hF s₀ ⊓ principal hF s₁ = -A)
    (hE : indexOfSpecialty (E - A) = 0) :
    riemannRochSpace (A + E) =
      riemannRochSpace (E - principal hF s₀) ⊔ riemannRochSpace (E - principal hF s₁) := by
  have hcoeff (P : Place k F) := congrArg (WeilDivisor.coeff · P) hs
  simp only [WeilDivisor.coeff_inf, WeilDivisor.coeff_neg, coeff_principal] at hcoeff
  have hsup : (E - principal hF s₀) ⊔ (E - principal hF s₁) = A + E := by
    ext P
    have := hcoeff P
    simp only [WeilDivisor.coeff_sup, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
      coeff_principal]
    omega
  -- The intersection `s₀ L(E) ∩ s₁ L(E)` is `s₀ s₁ L(E - A)`.
  have hinf : (E - principal hF s₀) ⊓ (E - principal hF s₁) =
      E - A - principal hF (s₀ * s₁) := by
    ext P
    have := hcoeff P
    simp only [WeilDivisor.coeff_inf, WeilDivisor.coeff_sub, principal_mul,
      WeilDivisor.coeff_add, coeff_principal]
    omega
  rw [← hsup, riemannRochSpace_sup_of_indexOfSpecialty_inf_eq_zero hF]
  rwa [hinf, indexOfSpecialty_sub_principal]

/-- **The base-point-free pencil trick, product form.** If `L(A)` contains two sections with no
common zero, `div s₀ ⊓ div s₁ = -A`, and `E - A` is nonspecial, then every section of `A + E` is a
sum of products of a section of `A` with a section of `E`. -/
theorem riemannRochSpace_add_le_mul_of_principal_inf_eq_neg (hF : IsFunctionField k F)
    {A E : Divisor k F} {s₀ s₁ : Fˣ} (hs : principal hF s₀ ⊓ principal hF s₁ = -A)
    (hE : indexOfSpecialty (E - A) = 0) :
    riemannRochSpace (A + E) ≤ riemannRochSpace A * riemannRochSpace E := by
  rw [riemannRochSpace_add_eq_sup_of_principal_inf_eq_neg hF hs hE]
  -- A section `s` of `A` moves `L(E)` onto `L(E - div s)`.
  have key (s : Fˣ) (hsA : -A ≤ principal hF s) :
      riemannRochSpace (E - principal hF s) ≤ riemannRochSpace A * riemannRochSpace E := by
    intro f hf
    have hs : (s : F) ∈ riemannRochSpace A := by
      rw [mem_riemannRochSpace_units_iff hF, ← neg_add_cancel A]
      exact add_le_add_left hsA A
    have hf' := mul_mem_riemannRochSpace_sub_principal hF s⁻¹ hf
    rw [principal_inv, sub_neg_eq_add, sub_add_cancel] at hf'
    simpa using Submodule.mul_mem_mul hs hf'
  exact sup_le (key s₀ (hs ▸ inf_le_left)) (key s₁ (hs ▸ inf_le_right))

namespace Divisor

/-- **A base-point-free linear system has a section nonvanishing at finitely many given places**,
over an infinite field: for a finite set `S` of places there is a nonzero `f ∈ L(D)` with the exact
pole order `D(P)` at every `P ∈ S`. Over a finite field this can fail, for instance when `S`
contains every rational place. -/
theorem IsBasePointFree.exists_forall_ord_eq [Infinite k] (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : IsBasePointFree D) (S : Finset (Place k F)) :
    ∃ f ∈ riemannRochSpace D, f ≠ 0 ∧ ∀ P ∈ S, P.ord f = -D.coeff P := by
  -- The subspaces of `L(D)` to avoid: `0`, and `L(D - P)` for each `P ∈ S`.
  let p : Option S → Submodule k (riemannRochSpace D)
    | none => ⊥
    | some P => (riemannRochSpace (D - WeilDivisor.ofPoint (P : Place k F))).comap
        (riemannRochSpace D).subtype
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | P) h
    · have h0 : riemannRochSpace D = ⊥ := by
        rw [eq_bot_iff]
        intro g hg
        have : (⟨g, hg⟩ : riemannRochSpace D) ∈ p none := h ▸ Submodule.mem_top
        simpa [p] using this
      have := hD.dim_pos hF
      rw [(dim_eq_zero_iff_riemannRochSpace_eq_bot hF D).mpr h0] at this
      omega
    · obtain ⟨g, hgD, hgP⟩ := exists_mem_notMem_of_lt <|
        (dim_lt_dim_iff_riemannRochSpace_lt hF
          (riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg _)))).mp
          (isBasePointFree_iff.mp hD P)
      have : (⟨g, hgD⟩ : riemannRochSpace D) ∈ p (some P) := h ▸ Submodule.mem_top
      exact hgP (by simpa [p] using this)
  obtain ⟨⟨f, hfD⟩, hf⟩ : ∃ x, x ∉ ⋃ i, (p i : Set (riemannRochSpace D)) := by
    by_contra! h
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (Set.eq_univ_of_forall h)
    exact hp i hi
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at hf
  refine ⟨f, hfD, fun h ↦ hf none (by simp [p, h]), fun P hP ↦ ?_⟩
  exact ord_eq_neg_coeff_of_not_mem_sub_ofPoint hfD fun h ↦ hf (some ⟨P, hP⟩) (by simpa [p] using h)

/-- **A base-point-free divisor has two sections with no common zero** over an infinite field:
there are `s₀, s₁` in `L(D)` with `div s₀ ⊓ div s₁ = -D`. They need not be linearly independent:
for `D = 0` they are constants. When `D` has positive degree they are independent, since
proportional sections would have `div s₀ = div s₁ = -D` of degree zero, so they span a
base-point-free pencil. -/
theorem IsBasePointFree.exists_principal_inf_principal_eq_neg [Infinite k]
    (hF : IsFunctionField k F) {D : Divisor k F} (hD : IsBasePointFree D) :
    ∃ s₀ s₁ : Fˣ, principal hF s₀ ⊓ principal hF s₁ = -D := by
  obtain ⟨f, hfD, hf0, -⟩ := hD.exists_forall_ord_eq hF ∅
  -- `g` attains its pole order at every zero of `f`, relative to `D`.
  obtain ⟨g, hgD, hg0, hg⟩ :=
    hD.exists_forall_ord_eq hF (principal hF (Units.mk0 f hf0) + D).support
  refine ⟨Units.mk0 f hf0, Units.mk0 g hg0, ?_⟩
  ext P
  have hfP := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfD P
  have hgP := (mem_riemannRochSpace_iff_neg_le_ord hg0).mp hgD P
  have hZ : P ∈ (principal hF (Units.mk0 f hf0) + D).support ∨
      (principal hF (Units.mk0 f hf0) + D).coeff P = 0 := by
    by_cases h : (principal hF (Units.mk0 f hf0) + D).coeff P = 0
    · exact .inr h
    · exact .inl (WeilDivisor.mem_support_iff.mpr h)
  simp only [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at hZ
  simp only [WeilDivisor.coeff_inf, WeilDivisor.coeff_neg, coeff_principal, Units.val_mk0]
  rcases hZ with hZ | hZ
  · rw [hg P hZ]
    omega
  · omega

/-- **A base-point-free divisor is linearly equivalent to a pole divisor** over an infinite field:
for sections `s₀, s₁` of `D` with no common zero, the function `z = s₁ / s₀` has pole divisor
`D + div s₀`. -/
theorem IsBasePointFree.exists_poles_eq_add_principal [Infinite k] (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : IsBasePointFree D) :
    ∃ z s : Fˣ, poles hF z = D + principal hF s := by
  obtain ⟨s₀, s₁, hs⟩ := hD.exists_principal_inf_principal_eq_neg hF
  refine ⟨s₁ / s₀, s₀, ?_⟩
  ext P
  have := congrArg (WeilDivisor.coeff · P) hs
  simp only [WeilDivisor.coeff_inf, WeilDivisor.coeff_neg, coeff_principal] at this
  simp only [coeff_poles, Units.val_div_eq_div_val, WeilDivisor.coeff_add, coeff_principal,
    P.ord_div s₁.ne_zero s₀.ne_zero]
  omega

end Divisor

/-- Adding back a rational place `Q`: if the products in `M` contain `L(X - Q)` and a section of
`L(X)` attaining its pole order `X(Q)` at `Q`, then they contain `L(X)`, since `L(X - Q)` has
codimension at most one in `L(X)`. -/
private theorem riemannRochSpace_le_of_sub_ofPoint_le (hF : IsFunctionField k F)
    {M : Submodule k F} {X : Divisor k F} {Q : Place k F} (hQ : Q.degree = 1)
    (hM : riemannRochSpace (X - WeilDivisor.ofPoint Q) ≤ M) {x : F} (hxM : x ∈ M)
    (hxX : x ∈ riemannRochSpace X) (hx0 : x ≠ 0) (hxQ : Q.ord x = -X.coeff Q) :
    riemannRochSpace X ≤ M := by
  have hxQ' : x ∉ riemannRochSpace (X - WeilDivisor.ofPoint Q) := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hx0]
    intro h
    have := h Q
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at this
    omega
  set N := riemannRochSpace (X - WeilDivisor.ofPoint Q) ⊔ Submodule.span k {x}
  have hNX : N ≤ riemannRochSpace X :=
    sup_le (riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg Q)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxX))
  have hlt : riemannRochSpace (X - WeilDivisor.ofPoint Q) < N :=
    lt_of_le_of_ne le_sup_left fun h ↦
      hxQ' (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  -- `ℓ(X - Q) < dim N ≤ ℓ(X) ≤ ℓ(X - Q) + 1`, so `N = L(X)`.
  have := finiteDimensional_riemannRochSpace hF X
  have : FiniteDimensional k N := Submodule.finiteDimensional_of_le hNX
  have hle := dim_le_dim_add_degree_sub hF (sub_le_self X (WeilDivisor.ofPoint_nonneg Q))
  rw [degree_sub, degree_ofPoint, hQ] at hle
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_mono hNX
  rw [← dim_def] at h1 h2
  have hN : N = riemannRochSpace X :=
    Submodule.eq_of_le_of_finrank_eq hNX (by rw [← dim_def]; push_cast at hle; omega)
  exact hN ▸ sup_le hM (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxM))

/-- Adding back one rational place `Q`: if `G` is effective, `deg (D - G) ≥ 2g`, `deg E ≥ 2g` and
the products `L(D) L(E)` contain `L(D - G - Q + E)`, then they contain `L(D - G + E)`. A product of
sections of `L(D - G)` and of `L(E)` attaining their pole orders at `Q` accounts for the
difference. -/
private theorem riemannRochSpace_sub_add_le_mul_of_sub_ofPoint (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D E G : Divisor k F} {Q : Place k F} (hQ : Q.degree = 1)
    (hG : 0 ≤ G) (hDG : 2 * (genus k F : ℤ) ≤ degree (D - G))
    (hE : 2 * (genus k F : ℤ) ≤ degree E)
    (hle : riemannRochSpace (D - G - WeilDivisor.ofPoint Q + E) ≤
      riemannRochSpace D * riemannRochSpace E) :
    riemannRochSpace (D - G + E) ≤ riemannRochSpace D * riemannRochSpace E := by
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
    (hex : IsIntegrallyClosedIn k F) {D E : Divisor k F}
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
    obtain ⟨Q, hQ⟩ := Finsupp.ne_iff.mp (fun h : G = 0 ↦ by simp [h] at hdeg; omega)
    have hQ1 := hrat Q (WeilDivisor.mem_support_iff.mpr hQ)
    have hG' : 0 ≤ G - WeilDivisor.ofPoint Q := WeilDivisor.sub_ofPoint_nonneg hG
      (lt_of_le_of_ne (by simpa using WeilDivisor.coeff_le_coeff hG Q) (Ne.symm hQ))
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
    · refine riemannRochSpace_sub_add_le_mul_of_sub_ofPoint hF hex hQ1 hG' hDG' hE ?_
      rwa [show D - (G - WeilDivisor.ofPoint Q) - WeilDivisor.ofPoint Q = D - G by abel]

/-- **Products of linear systems from a nonspecial divisor on rational places.** Over an infinite
exact constant field, let `G` be an effective divisor supported on rational places, with
`deg (D - G) ≥ 2g`, `deg E ≥ 2g` and `E - D + G` nonspecial. Then every section of `D + E` is a
sum of products of a section of `D` with a section of `E`. -/
theorem riemannRochSpace_add_le_mul [Infinite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D E G : Divisor k F} (hG : 0 ≤ G)
    (hrat : ∀ P ∈ G.support, P.degree = 1) (hDG : 2 * (genus k F : ℤ) ≤ degree (D - G))
    (hE : 2 * (genus k F : ℤ) ≤ degree E) (hspec : indexOfSpecialty (E - D + G) = 0) :
    riemannRochSpace (D + E) ≤ riemannRochSpace D * riemannRochSpace E := by
  obtain ⟨s₀, s₁, hs⟩ :=
    (isBasePointFree_of_two_mul_genus_le hF hex hDG).exists_principal_inf_principal_eq_neg hF
  have hdegG : 0 ≤ degree G := degree_nonneg hG
  refine riemannRochSpace_add_le_mul_of_sub_add_le hF hex hE (degree G).toNat G hG hrat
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
  refine adjoin_sectionRingGrade_one_eq_top_iff.mp
    (adjoin_sectionRingGrade_one_eq_top hF hex fun m hm ↦ ?_) n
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
  · -- In degree `m ≥ 2` the pencil trick applies directly: `(m - 1) D` is nonspecial.
    have hm2 : 2 ≤ m := by omega
    have hdeg : degree (m • D) = m * degree D := by rw [map_nsmul, nsmul_eq_mul]
    refine riemannRochSpace_add_le_mul hF hex le_rfl (by simp) (by rw [sub_zero]; omega)
      (by rw [hdeg]; nlinarith) ?_
    have hdim := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (D := m • D - D + 0) (by
        rw [add_zero, degree_sub, hdeg]
        have : (2 : ℤ) ≤ m := by exact_mod_cast hm2
        nlinarith)
    rw [indexOfSpecialty_def, hdim]
    ring

/-- **Divisors of degree at least `3g` are normally generated over an algebraically closed
field**: every section of `nD` is a sum of products of `n` sections of `D`. -/
theorem riemannRochSpace_nsmul_le_pow_of_isAlgClosed [IsAlgClosed k] (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : 3 * (genus k F : ℤ) ≤ degree D) (n : ℕ) :
    riemannRochSpace (n • D) ≤ riemannRochSpace D ^ n := by
  refine riemannRochSpace_nsmul_le_pow hF isIntegrallyClosedIn_of_isAlgClosed ?_ hD n
  rw [(Place.infinite_setOf_degree_eq_one hF).encard_eq]
  exact le_top

namespace Divisor

/-- **The tricanonical divisor is normally generated** in genus at least two, over an
algebraically closed field: for a canonical divisor `W`, every section of `n (3W)` is a sum of
products of `n` sections of `3W`, since `deg 3W = 6g - 6 ≥ 3g`. -/
theorem IsRiemannRochDivisor.riemannRochSpace_nsmul_three_nsmul_le_pow [IsAlgClosed k]
    (hF : IsFunctionField k F) {W : Divisor k F} (hW : W.IsRiemannRochDivisor (genus k F))
    (hg : 2 ≤ genus k F) (n : ℕ) :
    riemannRochSpace (n • 3 • W) ≤ riemannRochSpace (3 • W) ^ n := by
  have hdeg := hW.degree_eq hF isIntegrallyClosedIn_of_isAlgClosed
  refine riemannRochSpace_nsmul_le_pow_of_isAlgClosed hF ?_ n
  rw [map_nsmul, nsmul_eq_mul, hdeg]
  push_cast
  omega

/-- **The tricanonical class contains a normally generated pole divisor** in genus at least two,
over an algebraically closed field: some function `z` has pole divisor `3W + div s` for a function
`s`, and every section of `n (z)_∞` is a sum of products of `n` sections of `(z)_∞`. This is the
hypothesis under which the sections of `(z)_∞` embed the two-chart model built from `z` as a closed
subscheme of the projective space of `L((z)_∞) ≅ L(3W)`. -/
theorem IsRiemannRochDivisor.exists_poles_eq_three_nsmul_add_principal_and_le_pow
    [IsAlgClosed k] (hF : IsFunctionField k F) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hg : 2 ≤ genus k F) :
    ∃ z s : Fˣ, poles hF z = 3 • W + principal hF s ∧
      ∀ n : ℕ, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have hdeg : degree (3 • W) = 3 * (2 * (genus k F : ℤ) - 2) := by
    rw [map_nsmul, nsmul_eq_mul, hW.degree_eq hF hex]
    push_cast
    ring
  obtain ⟨z, s, hz⟩ := (isBasePointFree_of_two_mul_genus_le hF hex
    (D := 3 • W) (by rw [hdeg]; omega)).exists_poles_eq_add_principal hF
  refine ⟨z, s, hz, riemannRochSpace_nsmul_le_pow_of_isAlgClosed hF ?_⟩
  rw [hz, degree_add, degree_principal, add_zero, hdeg]
  omega

end Divisor

end TauCeti
