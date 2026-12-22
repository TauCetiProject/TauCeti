/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Polynomial.Laurent.RatFunc
public import TauCeti.FieldTheory.RatFunc.RegularAlgebra
import TauCeti.FieldTheory.RatFunc.LatticeApproximation

/-!
# Balanced triples

Let `V` be a vector space over `K(T)`. Let `Q` be a submodule of `V` over the Laurent polynomials
`K[T, T⁻¹]`, let `L₀` be a submodule over the ring `A₀` of functions regular at `T = 0`, and let
`L_∞` be a submodule over the ring `A_∞` of functions regular at `T = ∞`. Put
`E = Q ∩ L₀ ∩ L_∞`, a `K`-vector space. The triple `(Q, L₀, L_∞)` is *balanced* if each of the
three spans `V` over `K(T)` and the map `E → L₀ / T L₀` is an isomorphism. The inverse of this map
is the *global basis map*: it lifts a basis at `T = 0` to a basis of `E`. In a balanced triple `E`
generates `Q`.

If the three submodules span `V`, then the triple is balanced exactly when `E → L_∞ / T⁻¹ L_∞` is an
isomorphism, and exactly when `Q` is the direct sum of `Q ∩ L₀` and `Q ∩ T⁻¹ L_∞`. No finiteness or
freeness is assumed.

In geometric terms the triple is a quasi-coherent sheaf on `ℙ¹`, and `E` is its space of global
sections. The sum of `Q ∩ L₀` and `Q ∩ T⁻¹ L_∞` computes the cohomology of the twist by `𝒪(-1)`, and
the triple is balanced when that cohomology vanishes.

## Main definitions

* `TauCeti.latticeSections`: the intersection `E`.
* `TauCeti.IsBalancedTriple`: balanced triples.
* `TauCeti.IsBalancedTriple.globalBasis`: the inverse of `E → L₀ / T L₀`.

## Main results

* `TauCeti.isBalancedTriple_iff_disjoint_and_sup_eq`: the criterion by the decomposition of `Q`.
* `TauCeti.isBalancedTriple_iff_bijective_latticeSectionsToInfty`: the criterion at infinity.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §2.1.
* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16
  (1995), 155–197, §12.
-/

public section

open scoped Pointwise

namespace TauCeti

open RationalSpecialization

/-! ### Two lattices exchanged by an automorphism

The comparison between zero and infinity is symmetric under `T ↦ T⁻¹`. We prove it for a
`K`-vector space with an automorphism `τ`, which is multiplication by `T`. -/

section Core

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- What is used of `τ = T`, `Q`, `L₀` and `L_∞`. The statement is symmetric under exchanging
`(τ, L, M)` with `(τ⁻¹, M, L)`. -/
private structure IsLatticePair (τ : V ≃ₗ[K] V) (Q L M : Submodule K V) : Prop where
  form : ∀ x ∈ Q, τ x ∈ Q
  form_symm : ∀ x ∈ Q, τ.symm x ∈ Q
  zero : ∀ x ∈ L, τ x ∈ L
  infty : ∀ x ∈ M, τ.symm x ∈ M
  exists_zero : ∀ x ∈ Q, ∃ n : ℕ, τ^[n] x ∈ L
  exists_infty : ∀ x ∈ Q, ∃ n : ℕ, τ.symm^[n] x ∈ M
  approx_zero : ∀ x ∈ L, ∃ a ∈ Q, ∃ w ∈ L, x = a + τ w
  approx_infty : ∀ x ∈ M, ∃ a ∈ Q, ∃ w ∈ M, x = a + τ.symm w

/-- The map from `Q ∩ L ∩ M` to `L / τ L` is bijective. -/
private def IsBalancedAt (τ : V ≃ₗ[K] V) (Q L M : Submodule K V) : Prop :=
  (∀ e ∈ Q, e ∈ L → e ∈ M → ∀ w ∈ L, e = τ w → e = 0) ∧
    ∀ x ∈ L, ∃ e ∈ Q, e ∈ L ∧ e ∈ M ∧ ∃ w ∈ L, x = e + τ w

/-- `Q` is the direct sum of `Q ∩ L` and `Q ∩ τ⁻¹ M`. -/
private def IsSplit (τ : V ≃ₗ[K] V) (Q L M : Submodule K V) : Prop :=
  (∀ x ∈ Q, x ∈ L → τ x ∈ M → x = 0) ∧ ∀ x ∈ Q, ∃ a ∈ Q, ∃ b ∈ Q, a ∈ L ∧ τ b ∈ M ∧ x = a + b

variable {τ : V ≃ₗ[K] V} {Q L M : Submodule K V}

private theorem IsLatticePair.symm (h : IsLatticePair τ Q L M) : IsLatticePair τ.symm Q M L where
  form := h.form_symm
  form_symm := h.form
  zero := h.infty
  infty := h.zero
  exists_zero := h.exists_infty
  exists_infty := h.exists_zero
  approx_zero := h.approx_infty
  approx_infty := h.approx_zero

private theorem IsLatticePair.iterate_symm_mem_form (h : IsLatticePair τ Q L M) (n : ℕ) {x : V}
    (hx : x ∈ Q) : τ.symm^[n] x ∈ Q := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.form_symm _ ih

private theorem IsLatticePair.iterate_symm_mem_infty (h : IsLatticePair τ Q L M) (n : ℕ) {x : V}
    (hx : x ∈ M) : τ.symm^[n] x ∈ M := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.infty _ ih

private theorem iterate_symm_iterate (n : ℕ) (x : V) : τ.symm^[n] (τ^[n] x) = x :=
  Function.LeftInverse.iterate τ.symm_apply_apply n x

private theorem iterate_iterate_symm (n : ℕ) (x : V) : τ^[n] (τ.symm^[n] x) = x :=
  Function.LeftInverse.iterate τ.apply_symm_apply n x

private theorem iterate_symm_add (n : ℕ) (x y : V) :
    τ.symm^[n] (x + y) = τ.symm^[n] x + τ.symm^[n] y :=
  iterate_map_add τ.symm n x y

private theorem IsSplit.isBalancedAt (h : IsLatticePair τ Q L M) (hs : IsSplit τ Q L M) :
    IsBalancedAt τ Q L M := by
  refine ⟨fun e heQ _ heM w hw he => ?_, fun x hx => ?_⟩
  · have hwQ : w ∈ Q := by simpa [he] using h.form_symm e heQ
    rw [he, hs.1 w hwQ hw (he ▸ heM), map_zero]
  · obtain ⟨a, ha, w, hw, rfl⟩ := h.approx_zero x hx
    obtain ⟨m, _, b, hb, hmL, hbM, hab⟩ := hs.2 _ (h.form_symm a ha)
    have ha' : a = τ m + τ b := by rw [← map_add, ← hab, τ.apply_symm_apply]
    refine ⟨τ b, h.form b hb, ?_, hbM, m + w, L.add_mem hmL hw, by rw [ha', map_add]; abel⟩
    have : τ b = (a + τ w) - τ w - τ m := by rw [ha']; abel
    rw [this]
    exact L.sub_mem (L.sub_mem hx (h.zero w hw)) (h.zero m hmL)

private theorem IsBalancedAt.isSplit (h : IsLatticePair τ Q L M) (hb : IsBalancedAt τ Q L M) :
    IsSplit τ Q L M := by
  refine ⟨fun x hxQ hxL hxM => ?_, fun x hx => ?_⟩
  · simpa using hb.1 (τ x) (h.form x hxQ) (h.zero x hxL) hxM x hxL rfl
  -- Induct on the power of `τ` which moves `x` into `L`.
  obtain ⟨n, hn⟩ := h.exists_zero x hx
  induction n generalizing x with
  | zero => exact ⟨x, hx, 0, Q.zero_mem, hn, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨e, heQ, _, heM, w, hw, hy⟩ := hb.2 _ hn
    have hx' : x = τ.symm^[n + 1] e + τ.symm^[n] w := by
      rw [← iterate_symm_iterate (τ := τ) (n + 1) x, hy, iterate_symm_add,
        Function.iterate_succ_apply _ _ (τ w), τ.symm_apply_apply]
    have hzQ : τ.symm^[n + 1] e ∈ Q := h.iterate_symm_mem_form _ heQ
    have hwQ : τ.symm^[n] w ∈ Q := by
      rw [show τ.symm^[n] w = x - τ.symm^[n + 1] e by rw [hx']; abel]
      exact Q.sub_mem hx hzQ
    obtain ⟨a, ha, b, hb', haL, hbM, hab⟩ := ih _ hwQ (by rwa [iterate_iterate_symm])
    refine ⟨a, ha, τ.symm^[n + 1] e + b, Q.add_mem hzQ hb', haL, ?_, by rw [hx', hab]; abel⟩
    rw [map_add, Function.iterate_succ_apply', τ.apply_symm_apply]
    exact M.add_mem (h.iterate_symm_mem_infty n heM) hbM

private theorem IsSplit.symm (h : IsLatticePair τ Q L M) (hs : IsSplit τ Q L M) :
    IsSplit τ.symm Q M L := by
  refine ⟨fun x hxQ hxM hxL => ?_, fun x hx => ?_⟩
  · simpa using hs.1 _ (h.form_symm x hxQ) hxL (by simpa using hxM)
  · obtain ⟨a, ha, b, hb, haL, hbM, hab⟩ := hs.2 _ (h.form_symm x hx)
    refine ⟨τ b, h.form b hb, τ a, h.form a ha, hbM, by simpa using haL, ?_⟩
    rw [add_comm, ← map_add, ← hab, τ.apply_symm_apply]

private theorem isBalancedAt_iff_isSplit (h : IsLatticePair τ Q L M) :
    IsBalancedAt τ Q L M ↔ IsSplit τ Q L M :=
  ⟨IsBalancedAt.isSplit h, IsSplit.isBalancedAt h⟩

private theorem isBalancedAt_symm_iff (h : IsLatticePair τ Q L M) :
    IsBalancedAt τ.symm Q M L ↔ IsBalancedAt τ Q L M := by
  rw [isBalancedAt_iff_isSplit h, isBalancedAt_iff_isSplit h.symm]
  exact ⟨IsSplit.symm h.symm, IsSplit.symm h⟩

/-- In a balanced triple, `Q` is generated by `Q ∩ L ∩ M` under `τ` and `τ⁻¹`. -/
private theorem IsBalancedAt.form_le (h : IsLatticePair τ Q L M) (hb : IsBalancedAt τ Q L M)
    {S : Submodule K V} (hS : ∀ x ∈ S, τ x ∈ S) (hS' : ∀ x ∈ S, τ.symm x ∈ S)
    (hE : ∀ x ∈ Q, x ∈ L → x ∈ M → x ∈ S) : Q ≤ S := by
  have key : ∀ (n : ℕ), ∀ x ∈ Q, x ∈ L → τ.symm^[n] x ∈ M → x ∈ S := by
    intro n
    induction n with
    | zero => exact hE
    | succ n ih =>
      intro x hx hxL hn
      obtain ⟨e, heQ, heL, heM, w, hw, rfl⟩ := hb.2 x hxL
      refine S.add_mem (hE e heQ heL heM) (hS w (ih w ?_ hw ?_))
      · simpa using h.form_symm _ ((Q.add_mem_iff_right heQ).1 hx)
      · rw [iterate_symm_add, Function.iterate_succ_apply _ _ (τ w), τ.symm_apply_apply] at hn
        exact (M.add_mem_iff_right (h.iterate_symm_mem_infty _ heM)).1 hn
  intro x hx
  obtain ⟨a, ha⟩ := h.exists_zero x hx
  have hQ : τ^[a] x ∈ Q := by
    simpa using (IsLatticePair.symm h).iterate_symm_mem_form a hx
  obtain ⟨n, hn⟩ := h.exists_infty _ hQ
  have hy := key n _ hQ ha hn
  rw [← iterate_symm_iterate (τ := τ) a x]
  generalize τ^[a] x = y at hy
  clear ha hQ hn
  induction a with
  | zero => exact hy
  | succ a ih => rw [Function.iterate_succ_apply']; exact hS' _ ih

end Core

variable {K V : Type*} [Field K] [AddCommGroup V] [Module (RatFunc K) V] [Module K V]
  [IsScalarTower K (RatFunc K) V]

/-! ### Balanced triples -/

section Defs

variable (Q : Submodule (laurentToRatFunc K).range V) (L₀ : Submodule (regularSubring (0 : K)) V)
  (L_inf : Submodule (Place.infty K).integers V)

/-- The `K`-vector space `E = Q ∩ L₀ ∩ L_∞`. -/
noncomputable def latticeSections : Submodule K V :=
  Q.restrictScalars K ⊓ L₀.restrictScalars K ⊓ L_inf.restrictScalars K

variable {Q L₀ L_inf} in
@[simp]
theorem mem_latticeSections {x : V} :
    x ∈ latticeSections Q L₀ L_inf ↔ x ∈ Q ∧ x ∈ L₀ ∧ x ∈ L_inf := by
  simp [latticeSections, and_assoc]

/-- The inclusion of `E = Q ∩ L₀ ∩ L_∞` in `Q`. -/
noncomputable def latticeSectionsInclForm : latticeSections Q L₀ L_inf →ₗ[K] Q :=
  Submodule.inclusion (show latticeSections Q L₀ L_inf ≤ Q.restrictScalars K from
    fun _ hx => (mem_latticeSections.1 hx).1)

/-- The inclusion of `E = Q ∩ L₀ ∩ L_∞` in `L₀`. -/
noncomputable def latticeSectionsInclZero : latticeSections Q L₀ L_inf →ₗ[K] L₀ :=
  Submodule.inclusion (show latticeSections Q L₀ L_inf ≤ L₀.restrictScalars K from
    fun _ hx => (mem_latticeSections.1 hx).2.1)

/-- The inclusion of `E = Q ∩ L₀ ∩ L_∞` in `L_∞`. -/
noncomputable def latticeSectionsInclInfty : latticeSections Q L₀ L_inf →ₗ[K] L_inf :=
  Submodule.inclusion (show latticeSections Q L₀ L_inf ≤ L_inf.restrictScalars K from
    fun _ hx => (mem_latticeSections.1 hx).2.2)

@[simp]
theorem coe_latticeSectionsInclForm (x : latticeSections Q L₀ L_inf) :
    (latticeSectionsInclForm Q L₀ L_inf x : V) = x := by
  rw [latticeSectionsInclForm]
  rfl

@[simp]
theorem coe_latticeSectionsInclZero (x : latticeSections Q L₀ L_inf) :
    (latticeSectionsInclZero Q L₀ L_inf x : V) = x := by
  rw [latticeSectionsInclZero]
  rfl

@[simp]
theorem coe_latticeSectionsInclInfty (x : latticeSections Q L₀ L_inf) :
    (latticeSectionsInclInfty Q L₀ L_inf x : V) = x := by
  rw [latticeSectionsInclInfty]
  rfl

/-- The map `E → L₀ / T L₀`, for `E = Q ∩ L₀ ∩ L_∞`. -/
noncomputable def latticeSectionsToZero :
    latticeSections Q L₀ L_inf →ₗ[K] QuotSMulTop (zeroUniformizer K) L₀ :=
  ((zeroUniformizer K • (⊤ : Submodule (regularSubring (0 : K)) L₀)).mkQ.restrictScalars K).comp
    (latticeSectionsInclZero Q L₀ L_inf)

/-- The map `E → L_∞ / T⁻¹ L_∞`, for `E = Q ∩ L₀ ∩ L_∞`. -/
noncomputable def latticeSectionsToInfty :
    latticeSections Q L₀ L_inf →ₗ[K] QuotSMulTop (inftyUniformizer K) L_inf :=
  ((inftyUniformizer K • (⊤ : Submodule (Place.infty K).integers L_inf)).mkQ.restrictScalars K).comp
    (latticeSectionsInclInfty Q L₀ L_inf)

theorem latticeSectionsToZero_apply (x : latticeSections Q L₀ L_inf) :
    latticeSectionsToZero Q L₀ L_inf x =
      Submodule.Quotient.mk (latticeSectionsInclZero Q L₀ L_inf x) := by
  simp [latticeSectionsToZero]

theorem latticeSectionsToInfty_apply (x : latticeSections Q L₀ L_inf) :
    latticeSectionsToInfty Q L₀ L_inf x =
      Submodule.Quotient.mk (latticeSectionsInclInfty Q L₀ L_inf x) := by
  simp [latticeSectionsToInfty]

/-- **Balanced triples** (Kashiwara). The triple `(Q, L₀, L_∞)` is balanced if each of its members
spans `V` over `K(T)` and the map from `Q ∩ L₀ ∩ L_∞` to `L₀ / T L₀` is bijective.

The spanning conditions do not follow from the bijectivity: the map is bijective for `Q = 0` and
`L₀ = 0`, with any `L_∞`. -/
structure IsBalancedTriple : Prop where
  /-- `Q` spans `V`. -/
  span_form : Submodule.span (RatFunc K) (Q : Set V) = ⊤
  /-- `L₀` spans `V`. -/
  span_zero : Submodule.span (RatFunc K) (L₀ : Set V) = ⊤
  /-- `L_∞` spans `V`. -/
  span_infty : Submodule.span (RatFunc K) (L_inf : Set V) = ⊤
  /-- The map from `Q ∩ L₀ ∩ L_∞` to `L₀ / T L₀` is bijective. -/
  bijective_latticeSectionsToZero : Function.Bijective (latticeSectionsToZero Q L₀ L_inf)

end Defs

variable {Q : Submodule (laurentToRatFunc K).range V} {L₀ : Submodule (regularSubring (0 : K)) V}
  {L_inf : Submodule (Place.infty K).integers V}

omit [Module K V] [IsScalarTower K (RatFunc K) V] in
/-- Two elements of `L₀` agree in `L₀ / T L₀` when they differ by `T` times an element of `L₀`. -/
theorem quotSMulTop_zeroUniformizer_mk_eq_iff {x y : L₀} :
    (Submodule.Quotient.mk x : QuotSMulTop (zeroUniformizer K) L₀) = Submodule.Quotient.mk y ↔
      ∃ w ∈ L₀, (x : V) = y + (RatFunc.X : RatFunc K) • w := by
  rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, -, hw⟩
    refine ⟨w, w.property, ?_⟩
    rw [← coe_zeroUniformizer, ← Subring.smul_def, ← Submodule.coe_smul, hw]
    simp
  · rintro ⟨w, hw, h⟩
    refine ⟨⟨w, hw⟩, Submodule.mem_top, Subtype.ext ?_⟩
    simp [h, Subring.smul_def]

omit [Module K V] [IsScalarTower K (RatFunc K) V] in
/-- Two elements of `L_∞` agree in `L_∞ / T⁻¹ L_∞` when they differ by `T⁻¹` times an element of
`L_∞`. -/
theorem quotSMulTop_inftyUniformizer_mk_eq_iff {x y : L_inf} :
    (Submodule.Quotient.mk x : QuotSMulTop (inftyUniformizer K) L_inf) =
        Submodule.Quotient.mk y ↔
      ∃ w ∈ L_inf, (x : V) = y + (RatFunc.X : RatFunc K)⁻¹ • w := by
  have hX (w : V) : inftyUniformizer K • w = (RatFunc.X : RatFunc K)⁻¹ • w := by
    rw [← algebraMap_smul (RatFunc K), ValuationSubring.algebraMap_apply, coe_inftyUniformizer]
  rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, -, hw⟩
    refine ⟨w, w.property, ?_⟩
    rw [← hX, ← Submodule.coe_smul, hw]
    simp
  · rintro ⟨w, hw, h⟩
    refine ⟨⟨w, hw⟩, Submodule.mem_top, Subtype.ext ?_⟩
    simp [h, hX]

/-! ### The criteria -/

variable (K V) in
/-- Multiplication by `T` on a vector space over `K(T)`. -/
private noncomputable def mulX : V ≃ₗ[K] V :=
  (LinearEquiv.smulOfNeZero (RatFunc K) V RatFunc.X RatFunc.X_ne_zero).restrictScalars K

private theorem mulX_apply (x : V) : mulX K V x = (RatFunc.X : RatFunc K) • x := rfl

private theorem mulX_symm_apply (x : V) :
    (mulX K V).symm x = (RatFunc.X : RatFunc K)⁻¹ • x := by
  rw [LinearEquiv.symm_apply_eq, mulX_apply, smul_inv_smul₀ RatFunc.X_ne_zero]

private theorem iterate_mulX (n : ℕ) (x : V) :
    (mulX K V)^[n] x = (RatFunc.X : RatFunc K) ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, mulX_apply, smul_smul, pow_succ']

private theorem iterate_mulX_symm (n : ℕ) (x : V) :
    (mulX K V).symm^[n] x = (RatFunc.X : RatFunc K)⁻¹ ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, mulX_symm_apply, smul_smul, pow_succ']

omit [Module K V] [IsScalarTower K (RatFunc K) V] in
theorem X_smul_mem_form {x : V} (hx : x ∈ Q) : (RatFunc.X : RatFunc K) • x ∈ Q :=
  Q.smul_mem (⟨_, LaurentPolynomial.T 1, by simp⟩ : (laurentToRatFunc K).range) hx

omit [Module K V] [IsScalarTower K (RatFunc K) V] in
theorem X_inv_smul_mem_form {x : V} (hx : x ∈ Q) : (RatFunc.X : RatFunc K)⁻¹ • x ∈ Q :=
  Q.smul_mem (⟨_, LaurentPolynomial.T (-1), by simp⟩ : (laurentToRatFunc K).range) hx

omit [Module K V] [IsScalarTower K (RatFunc K) V] in
theorem X_smul_mem_zero {x : V} (hx : x ∈ L₀) : (RatFunc.X : RatFunc K) • x ∈ L₀ :=
  L₀.smul_mem (⟨_, X_mem_regularSubring_zero⟩ : regularSubring (0 : K)) hx

omit [Module K V] [IsScalarTower K (RatFunc K) V] in
theorem X_inv_smul_mem_infty {x : V} (hx : x ∈ L_inf) : (RatFunc.X : RatFunc K)⁻¹ • x ∈ L_inf :=
  L_inf.smul_mem (⟨_, X_inv_mem_integers_infty⟩ : (Place.infty K).integers) hx

private theorem isLatticePair (hQ : Submodule.span (RatFunc K) (Q : Set V) = ⊤)
    (h₀ : Submodule.span (RatFunc K) (L₀ : Set V) = ⊤)
    (h_inf : Submodule.span (RatFunc K) (L_inf : Set V) = ⊤) :
    IsLatticePair (mulX K V) (Q.restrictScalars K) (L₀.restrictScalars K)
      (L_inf.restrictScalars K) where
  form _ hx := X_smul_mem_form hx
  form_symm _ hx := by rw [mulX_symm_apply]; exact X_inv_smul_mem_form hx
  zero _ hx := X_smul_mem_zero hx
  infty _ hx := by rw [mulX_symm_apply]; exact X_inv_smul_mem_infty hx
  exists_zero x _ := by
    simpa only [iterate_mulX, Submodule.restrictScalars_mem] using
      L₀.exists_ratFunc_X_pow_smul_mem h₀ x
  exists_infty x _ := by
    simpa only [iterate_mulX_symm, Submodule.restrictScalars_mem] using
      L_inf.exists_ratFunc_X_inv_pow_smul_mem h_inf x
  approx_zero x _ := by
    obtain ⟨a, ha, w, hw, h⟩ := Q.exists_sub_eq_ratFunc_X_zpow_smul L₀ hQ h₀ x 1
    exact ⟨a, ha, w, hw, by rw [mulX_apply, ← zpow_one RatFunc.X, ← h, add_sub_cancel]⟩
  approx_infty x _ := by
    obtain ⟨a, ha, w, hw, h⟩ := Q.exists_sub_eq_ratFunc_X_zpow_smul_infty L_inf hQ h_inf x (-1)
    exact ⟨a, ha, w, hw, by rw [mulX_symm_apply, ← zpow_neg_one, ← h, add_sub_cancel]⟩

/-- The map `E → L₀ / T L₀` is bijective when no nonzero element of `E = Q ∩ L₀ ∩ L_∞` lies in
`T L₀`, and `L₀ = E + T L₀`. -/
theorem bijective_latticeSectionsToZero_iff :
    Function.Bijective (latticeSectionsToZero Q L₀ L_inf) ↔
      (∀ e ∈ latticeSections Q L₀ L_inf, ∀ w ∈ L₀, e = (RatFunc.X : RatFunc K) • w → e = 0) ∧
        ∀ x ∈ L₀, ∃ e ∈ latticeSections Q L₀ L_inf, ∃ w ∈ L₀,
          x = e + (RatFunc.X : RatFunc K) • w := by
  refine and_congr ?_ ?_
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    simp only [latticeSectionsToZero_apply, ← Submodule.Quotient.mk_zero,
      quotSMulTop_zeroUniformizer_mk_eq_iff, Subtype.forall, coe_latticeSectionsInclZero,
      Submodule.coe_zero, zero_add, Submodule.mk_eq_zero, forall_exists_index, and_imp]
  · simp only [Function.Surjective, (Submodule.Quotient.mk_surjective _).forall,
      latticeSectionsToZero_apply, Subtype.forall, Subtype.exists]
    refine forall₂_congr fun x hx => exists_congr fun e => ?_
    rw [← exists_prop]
    refine exists_congr fun he => ?_
    rw [eq_comm, quotSMulTop_zeroUniformizer_mk_eq_iff, coe_latticeSectionsInclZero]

/-- The map `E → L_∞ / T⁻¹ L_∞` is bijective when no nonzero element of `E = Q ∩ L₀ ∩ L_∞` lies in
`T⁻¹ L_∞`, and `L_∞ = E + T⁻¹ L_∞`. -/
theorem bijective_latticeSectionsToInfty_iff :
    Function.Bijective (latticeSectionsToInfty Q L₀ L_inf) ↔
      (∀ e ∈ latticeSections Q L₀ L_inf, ∀ w ∈ L_inf,
        e = (RatFunc.X : RatFunc K)⁻¹ • w → e = 0) ∧
        ∀ x ∈ L_inf, ∃ e ∈ latticeSections Q L₀ L_inf, ∃ w ∈ L_inf,
          x = e + (RatFunc.X : RatFunc K)⁻¹ • w := by
  refine and_congr ?_ ?_
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    simp only [latticeSectionsToInfty_apply, ← Submodule.Quotient.mk_zero,
      quotSMulTop_inftyUniformizer_mk_eq_iff, Subtype.forall, coe_latticeSectionsInclInfty,
      Submodule.coe_zero, zero_add, Submodule.mk_eq_zero, forall_exists_index, and_imp]
  · simp only [Function.Surjective, (Submodule.Quotient.mk_surjective _).forall,
      latticeSectionsToInfty_apply, Subtype.forall, Subtype.exists]
    refine forall₂_congr fun x hx => exists_congr fun e => ?_
    rw [← exists_prop]
    refine exists_congr fun he => ?_
    rw [eq_comm, quotSMulTop_inftyUniformizer_mk_eq_iff, coe_latticeSectionsInclInfty]

private theorem bijective_latticeSectionsToZero_iff_isBalancedAt :
    Function.Bijective (latticeSectionsToZero Q L₀ L_inf) ↔ IsBalancedAt (mulX K V)
      (Q.restrictScalars K) (L₀.restrictScalars K) (L_inf.restrictScalars K) := by
  simp [bijective_latticeSectionsToZero_iff, IsBalancedAt, mulX_apply, and_assoc]

private theorem bijective_latticeSectionsToInfty_iff_isBalancedAt :
    Function.Bijective (latticeSectionsToInfty Q L₀ L_inf) ↔ IsBalancedAt (mulX K V).symm
      (Q.restrictScalars K) (L_inf.restrictScalars K) (L₀.restrictScalars K) := by
  simp only [bijective_latticeSectionsToInfty_iff, IsBalancedAt, mulX_symm_apply,
    mem_latticeSections, Submodule.restrictScalars_mem, and_assoc, and_imp]
  exact and_congr (forall₂_congr fun e _ => forall_comm)
    (forall₂_congr fun x _ => exists_congr fun e => and_congr_right fun _ => and_left_comm)

section Criteria

variable (hQ : Submodule.span (RatFunc K) (Q : Set V) = ⊤)
  (h₀ : Submodule.span (RatFunc K) (L₀ : Set V) = ⊤)
  (h_inf : Submodule.span (RatFunc K) (L_inf : Set V) = ⊤)

include hQ h₀ h_inf

/-- If `Q`, `L₀` and `L_∞` span `V`, then the triple is balanced exactly when
`Q ∩ L₀ ∩ L_∞ → L₀ / T L₀` is bijective. -/
theorem isBalancedTriple_iff_bijective_latticeSectionsToZero :
    IsBalancedTriple Q L₀ L_inf ↔ Function.Bijective (latticeSectionsToZero Q L₀ L_inf) :=
  ⟨fun h => h.bijective_latticeSectionsToZero, fun h => ⟨hQ, h₀, h_inf, h⟩⟩

/-- **The criterion at infinity.** If `Q`, `L₀` and `L_∞` span `V`, then the triple is balanced
exactly when `Q ∩ L₀ ∩ L_∞ → L_∞ / T⁻¹ L_∞` is bijective. -/
theorem isBalancedTriple_iff_bijective_latticeSectionsToInfty :
    IsBalancedTriple Q L₀ L_inf ↔ Function.Bijective (latticeSectionsToInfty Q L₀ L_inf) := by
  rw [isBalancedTriple_iff_bijective_latticeSectionsToZero hQ h₀ h_inf,
    bijective_latticeSectionsToZero_iff_isBalancedAt,
    bijective_latticeSectionsToInfty_iff_isBalancedAt,
    isBalancedAt_symm_iff (isLatticePair hQ h₀ h_inf)]

/-- **The cohomological criterion, on elements.** If `Q`, `L₀` and `L_∞` span `V`, then the triple
is balanced exactly when every element of `Q` is in a unique way the sum of an element of `Q ∩ L₀`
and one of `Q ∩ T⁻¹ L_∞`. -/
theorem isBalancedTriple_iff_forall_exists_add :
    IsBalancedTriple Q L₀ L_inf ↔
      (∀ x ∈ Q, x ∈ L₀ → (RatFunc.X : RatFunc K) • x ∈ L_inf → x = 0) ∧
        ∀ x ∈ Q, ∃ a ∈ Q, ∃ b ∈ Q,
          a ∈ L₀ ∧ (RatFunc.X : RatFunc K) • b ∈ L_inf ∧ x = a + b := by
  rw [isBalancedTriple_iff_bijective_latticeSectionsToZero hQ h₀ h_inf,
    bijective_latticeSectionsToZero_iff_isBalancedAt,
    isBalancedAt_iff_isSplit (isLatticePair hQ h₀ h_inf)]
  rfl

/-- **The cohomological criterion.** If `Q`, `L₀` and `L_∞` span `V`, then the triple is balanced
exactly when `Q` is the direct sum of `Q ∩ L₀` and `Q ∩ T⁻¹ L_∞`. -/
theorem isBalancedTriple_iff_disjoint_and_sup_eq :
    IsBalancedTriple Q L₀ L_inf ↔
      Disjoint (Q.restrictScalars K ⊓ L₀.restrictScalars K)
          (Q.restrictScalars K ⊓ (RatFunc.X : RatFunc K)⁻¹ • L_inf.restrictScalars K) ∧
        (Q.restrictScalars K ⊓ L₀.restrictScalars K) ⊔
          (Q.restrictScalars K ⊓ (RatFunc.X : RatFunc K)⁻¹ • L_inf.restrictScalars K) =
            Q.restrictScalars K := by
  have hM (x : V) : x ∈ (RatFunc.X : RatFunc K)⁻¹ • L_inf.restrictScalars K ↔
      (RatFunc.X : RatFunc K) • x ∈ L_inf := by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [smul_inv_smul₀ RatFunc.X_ne_zero],
      fun h => ⟨_, h, inv_smul_smul₀ RatFunc.X_ne_zero _⟩⟩
  rw [isBalancedTriple_iff_forall_exists_add hQ h₀ h_inf, Submodule.disjoint_def, le_antisymm_iff,
    and_iff_right (sup_le inf_le_left inf_le_left)]
  simp only [IsMemLE.le_iff_mem_imp_mem, Submodule.mem_sup, Submodule.mem_inf, hM,
    Submodule.restrictScalars_mem]
  refine and_congr ⟨fun h x hx hx' => h x hx.1 hx.2 hx'.2, fun h x hx hx₀ hx' =>
    h x ⟨hx, hx₀⟩ ⟨hx, hx'⟩⟩ (forall₂_congr fun x _ => ?_)
  constructor
  · rintro ⟨a, ha, b, hb, ha', hb', rfl⟩
    exact ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, rfl⟩
  · rintro ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, rfl⟩
    exact ⟨a, ha, b, hb, ha', hb', rfl⟩

end Criteria

/-- In a balanced triple, the form `Q` is generated by `E = Q ∩ L₀ ∩ L_∞` over the Laurent
polynomials. -/
theorem IsBalancedTriple.span_latticeSections_form (h : IsBalancedTriple Q L₀ L_inf) :
    Submodule.span (laurentToRatFunc K).range (latticeSections Q L₀ L_inf : Set V) = Q := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => (mem_latticeSections.1 hx).1) ?_
  refine (bijective_latticeSectionsToZero_iff_isBalancedAt.1
    h.bijective_latticeSectionsToZero).form_le
    (isLatticePair h.span_form h.span_zero h.span_infty)
    (S := (Submodule.span (laurentToRatFunc K).range
      (latticeSections Q L₀ L_inf : Set V)).restrictScalars K)
    (fun x hx => X_smul_mem_form hx)
    (fun x hx => by rw [mulX_symm_apply]; exact X_inv_smul_mem_form hx)
    fun x hx hx₀ hx' => Submodule.subset_span (mem_latticeSections.2 ⟨hx, hx₀, hx'⟩)

/-! ### The global basis map -/

/-- **The global basis map** of a balanced triple: the inverse of the isomorphism from
`Q ∩ L₀ ∩ L_∞` to `L₀ / T L₀`. -/
noncomputable def IsBalancedTriple.globalBasis (h : IsBalancedTriple Q L₀ L_inf) :
    QuotSMulTop (zeroUniformizer K) L₀ ≃ₗ[K] latticeSections Q L₀ L_inf :=
  (LinearEquiv.ofBijective _ h.bijective_latticeSectionsToZero).symm

@[simp]
theorem IsBalancedTriple.latticeSectionsToZero_globalBasis (h : IsBalancedTriple Q L₀ L_inf)
    (x : QuotSMulTop (zeroUniformizer K) L₀) :
    latticeSectionsToZero Q L₀ L_inf (h.globalBasis x) = x :=
  (LinearEquiv.ofBijective _ h.bijective_latticeSectionsToZero).apply_symm_apply x

@[simp]
theorem IsBalancedTriple.globalBasis_latticeSectionsToZero (h : IsBalancedTriple Q L₀ L_inf)
    (x : latticeSections Q L₀ L_inf) :
    h.globalBasis (latticeSectionsToZero Q L₀ L_inf x) = x :=
  (LinearEquiv.ofBijective _ h.bijective_latticeSectionsToZero).symm_apply_apply x

/-- `G(x)` is the only element of `Q ∩ L₀ ∩ L_∞` whose class in `L₀ / T L₀` is `x`. -/
theorem IsBalancedTriple.globalBasis_eq_iff (h : IsBalancedTriple Q L₀ L_inf)
    {x : QuotSMulTop (zeroUniformizer K) L₀} {y : latticeSections Q L₀ L_inf} :
    h.globalBasis x = y ↔ latticeSectionsToZero Q L₀ L_inf y = x := by
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp

end TauCeti
