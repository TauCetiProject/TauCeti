/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IntegralHermitianLattice.Invariants
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import TauCeti.Algebra.Module.Lattice.LengthIndex

/-!
# Integral overlattices of an integral Hermitian lattice

An **integral overlattice** of an integral Hermitian lattice `L`
(`TauCeti.IntegralHermitianLattice`) is an integral Hermitian lattice `L'` for the same form whose
carrier contains that of `L`. Since `L ⊆ L' ⊆ L'^∨ ⊆ L^∨`, every integral overlattice lies
between `L` and its dual, so over a discrete valuation ring with finite residue field, for a
nondegenerate form, there are only finitely many of them. Sums over the integral overlattices of
`L`, weighted by the length of `L' / L` and by invariants of `L'`, express the local
representation densities of `L` and their derivatives in Kudla–Rapoport theory.

In rank one, if `L = R e` with `H e e = u ϖ ^ a` for a uniformizer `ϖ` and a unit `u`, the
integral overlattices of `L` are the lattices `R (ϖ ^ j)⁻¹ e` with `2 j ≤ a`; the overlattice
`R (ϖ ^ j)⁻¹ e` has index `j` over `L` and the single fundamental invariant `a - 2 j`.

## Main definitions

* `TauCeti.IntegralHermitianLattice.overlattices`: the set of integral overlattices of `L`.

## Main statements

* `TauCeti.IntegralHermitianLattice.carrier_le_dual_of_mem_overlattices`: an integral overlattice
  of `L` lies in `L^∨`.
* `TauCeti.IntegralHermitianLattice.IsSelfDual.overlattices_eq`: a self-dual lattice is its only
  integral overlattice.
* `TauCeti.IntegralHermitianLattice.overlattices_map`: transport along an isometry maps the
  integral overlattices of `L` onto those of the transported lattice.
* `TauCeti.IntegralHermitianLattice.finite_overlattices`: over a discrete valuation ring with
  finite residue field, a lattice for a nondegenerate form has finitely many integral overlattices.
* `TauCeti.IntegralHermitianLattice.mem_overlattices_iff_of_carrier_eq_span_singleton`: the
  integral overlattices of a lattice of rank one.

## References

* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer.
  Math. Soc. 35 (2022), §3.5.
-/

public section

open IsLocalRing Module

namespace TauCeti

namespace IntegralHermitianLattice

section CommRing

variable {K V W : Type*} [CommRing K] [StarRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {R : Subring K} {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K}
  {G : W →ₛₗ[starRingEnd K] W →ₗ[K] K}

/-- The **integral overlattices** of `L`: the integral Hermitian lattices for the same subring and
form whose carrier contains that of `L`. The lattice `L` is one of them. -/
def overlattices (L : IntegralHermitianLattice R H) : Set (IntegralHermitianLattice R H) :=
  {L' | L.carrier ≤ L'.carrier}

/-- `L'` is an integral overlattice of `L` exactly when its carrier contains that of `L`. -/
@[simp]
theorem mem_overlattices_iff {L L' : IntegralHermitianLattice R H} :
    L' ∈ L.overlattices ↔ L.carrier ≤ L'.carrier :=
  Iff.rfl

/-- A lattice is one of its own integral overlattices. -/
theorem self_mem_overlattices (L : IntegralHermitianLattice R H) : L ∈ L.overlattices :=
  mem_overlattices_iff.2 le_rfl

/-- An integral overlattice of `L` lies in the dual of `L`: `L' ⊆ L'^∨ ⊆ L^∨`. -/
theorem carrier_le_dual_of_mem_overlattices {L L' : IntegralHermitianLattice R H}
    (h : L' ∈ L.overlattices) : L'.carrier ≤ L.dual :=
  L'.carrier_le_dual.trans (dual_le_dual h)

/-- A self-dual lattice is its only integral overlattice. -/
theorem IsSelfDual.overlattices_eq {L : IntegralHermitianLattice R H} (hL : L.IsSelfDual) :
    L.overlattices = {L} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨L.self_mem_overlattices, fun _ hL' ↦
    IntegralHermitianLattice.ext <| le_antisymm
      ((carrier_le_dual_of_mem_overlattices hL').trans (L.isSelfDual_iff.1 hL).le) hL'⟩

/-- Transport along an isometric linear equivalence is injective on lattices. -/
theorem map_injective (e : V ≃ₗ[K] W) (he : ∀ x y, G (e x) (e y) = H x y) :
    Function.Injective fun L : IntegralHermitianLattice R H ↦ L.map e he := by
  intro L₁ L₂ h
  refine IntegralHermitianLattice.ext <| SetLike.ext fun x ↦ ?_
  simpa using congrArg (fun L ↦ e x ∈ L.carrier) h

/-- **Transport of overlattices.** The integral overlattices of the transport of `L` along an
isometry `e` are the transports of the integral overlattices of `L`. -/
theorem overlattices_map (L : IntegralHermitianLattice R H) (e : V ≃ₗ[K] W)
    (he : ∀ x y, G (e x) (e y) = H x y) :
    (L.map e he).overlattices = (fun L' ↦ L'.map e he) '' L.overlattices := by
  have he' (x y : W) : H (e.symm x) (e.symm y) = G x y := by
    simpa using (he (e.symm x) (e.symm y)).symm
  ext M
  refine ⟨fun hM ↦ ⟨M.map e.symm he', fun x hx ↦ ?_, ?_⟩, ?_⟩
  · rw [mem_carrier_map_iff, LinearEquiv.symm_symm]
    exact hM ((L.mem_carrier_map_iff e he).2 (by simpa using hx))
  · refine IntegralHermitianLattice.ext <| SetLike.ext fun x ↦ ?_
    simp
  · rintro ⟨L', hL', rfl⟩
    rw [mem_overlattices_iff, carrier_map, carrier_map]
    exact Submodule.map_mono hL'

end CommRing

section DiscreteValuationRing

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {R : Subring K} [IsDiscreteValuationRing R] [IsFractionRing R K]
  {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K}

/-- **Finiteness of the integral overlattices.** Over a discrete valuation ring with finite residue
field, a lattice for a nondegenerate form has finitely many integral overlattices: they lie
between `L` and `L^∨`, and `L^∨ / L` is finite. -/
theorem finite_overlattices [Finite (R ⧸ maximalIdeal R)] (L : IntegralHermitianLattice R H)
    (hH : H.SeparatingLeft) : L.overlattices.Finite := by
  have : Finite L.DiscriminantModule := Nat.finite_of_card_ne_zero <| by
    rw [natCard_discriminantModule (L := L) hH]
    exact pow_ne_zero _ Nat.card_pos.ne'
  -- An integral overlattice `L'` is determined by the image of `L'` in `L^∨ / L`.
  let f (L' : IntegralHermitianLattice R H) : Set L.DiscriminantModule :=
    Submodule.Quotient.mk '' {x : L.dual | (x : V) ∈ L'.carrier}
  have key {L₁ L₂ : IntegralHermitianLattice R H} (h₁ : L₁ ∈ L.overlattices)
      (h₂ : L₂ ∈ L.overlattices) (h : f L₁ = f L₂) : L₁.carrier ≤ L₂.carrier := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ : Submodule.Quotient.mk ⟨x, carrier_le_dual_of_mem_overlattices h₁ hx⟩ ∈
        f L₂ := h ▸ ⟨_, hx, rfl⟩
    rw [Submodule.Quotient.eq, Submodule.mem_submoduleOf] at hxy
    simpa using L₂.carrier.sub_mem hy (h₂ hxy)
  exact Set.Finite.of_finite_image (Set.toFinite _) fun L₁ h₁ L₂ h₂ h ↦
    IntegralHermitianLattice.ext (le_antisymm (key h₁ h₂ h) (key h₂ h₁ h.symm))

/-! ### Lattices of rank one -/

variable {L : IntegralHermitianLattice R H} {e : V} {ϖ : R}

omit [IsFractionRing R K] in
/-- The involution maps a uniformizer of `R` to a unit multiple of itself. -/
private theorem exists_unit_star_eq (L : IntegralHermitianLattice R H) (hϖ : Irreducible ϖ) :
    ∃ w : Rˣ, star (ϖ : K) = ((w * ϖ : R) : K) := by
  let σ : R ≃* R :=
    { toFun r := ⟨star (r : K), L.star_mem r.property⟩
      invFun r := ⟨star (r : K), L.star_mem r.property⟩
      left_inv r := Subtype.ext (star_star (r : K))
      right_inv r := Subtype.ext (star_star (r : K))
      map_mul' x y := Subtype.ext (by simp) }
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ (hϖ.map σ)
  refine ⟨w, ?_⟩
  rw [mul_comm]
  exact (congrArg Subtype.val hw).symm

omit [IsFractionRing R K] in
/-- The norm of `(ϖ ^ j)⁻¹ e`, cleared of denominators: for a unit `w` with `star ϖ = w ϖ`,
`H ((ϖ ^ j)⁻¹ e) ((ϖ ^ j)⁻¹ e) · w ^ j ϖ ^ (2 j) = H e e`. -/
private theorem exists_form_inv_pow_smul_mul (L : IntegralHermitianLattice R H)
    (hϖ : Irreducible ϖ) (j : ℕ) :
    ∃ w : Rˣ, H (((ϖ : K) ^ j)⁻¹ • e) (((ϖ : K) ^ j)⁻¹ • e) * ((w ^ j * ϖ ^ (2 * j) : R) : K) =
      H e e := by
  obtain ⟨w, hw⟩ := L.exists_unit_star_eq hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := by simpa using hϖ.ne_zero
  have hw0 : ((w : R) : K) ≠ 0 := by simp
  refine ⟨w, ?_⟩
  simp only [LinearMap.map_smulₛₗ₂, LinearMap.map_smul, map_inv₀, map_pow, starRingEnd_apply, hw,
    smul_eq_mul, Subring.coe_mul, Subring.coe_pow]
  field_simp
  ring

omit [IsFractionRing R K] in
/-- If `2 j ≤ a`, the vector `(ϖ ^ j)⁻¹ e` has norm `v ϖ ^ (a - 2 j)` for a unit `v`. -/
private theorem exists_form_inv_pow_smul_eq (L : IntegralHermitianLattice R H)
    (hϖ : Irreducible ϖ) (u : Rˣ) {a : ℕ} (hee : H e e = ((u * ϖ ^ a : R) : K)) {j : ℕ}
    (hj : 2 * j ≤ a) :
    ∃ v : Rˣ, H (((ϖ : K) ^ j)⁻¹ • e) (((ϖ : K) ^ j)⁻¹ • e) = ((v * ϖ ^ (a - 2 * j) : R) : K) := by
  obtain ⟨w, hw⟩ := L.exists_form_inv_pow_smul_mul (e := e) hϖ j
  refine ⟨w⁻¹ ^ j * u, mul_right_cancel₀ (b := ((w ^ j * ϖ ^ (2 * j) : R) : K)) ?_ ?_⟩
  · simpa using mul_ne_zero (pow_ne_zero j w.ne_zero) (pow_ne_zero _ hϖ.ne_zero)
  · rw [hw, hee, ← Subring.coe_mul]
    congr 1
    have hwu : w⁻¹ ^ j * u * w ^ j = u := by
      rw [mul_right_comm, ← mul_pow, inv_mul_cancel, one_pow, one_mul]
    calc (u : R) * ϖ ^ a = ((w⁻¹ ^ j * u * w ^ j : Rˣ) : R) * ϖ ^ (a - 2 * j + 2 * j) := by
          rw [hwu, Nat.sub_add_cancel hj]
      _ = _ := by simp only [Units.val_mul, Units.val_pow_eq_pow_val, pow_add]; ring

omit [StarRing K] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- `R e ⊆ R (ϖ ^ j)⁻¹ e`, since `e = ϖ ^ j (ϖ ^ j)⁻¹ e`. -/
private theorem span_singleton_le_span_singleton_inv_pow_smul (hϖ : Irreducible ϖ) (e : V)
    (j : ℕ) : R ∙ e ≤ R ∙ ((ϖ : K) ^ j)⁻¹ • e := by
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  refine ⟨ϖ ^ j, ?_⟩
  rw [Subring.smul_def, smul_smul, Subring.coe_pow, mul_inv_cancel₀ (pow_ne_zero _ (by
    simpa using hϖ.ne_zero)), one_smul]

/-- **Integral rescalings of a line.** If `L = R e` with `H e e = u ϖ ^ a`, then `R (ϖ ^ j)⁻¹ e`
is the carrier of an integral Hermitian lattice exactly when `2 j ≤ a`. -/
theorem exists_carrier_eq_span_singleton_inv_pow_smul_iff (hL : L.carrier = R ∙ e)
    (hϖ : Irreducible ϖ) (u : Rˣ) {a : ℕ} (hee : H e e = ((u * ϖ ^ a : R) : K)) (j : ℕ) :
    (∃ L' : IntegralHermitianLattice R H, L'.carrier = R ∙ ((ϖ : K) ^ j)⁻¹ • e) ↔ 2 * j ≤ a := by
  set x := ((ϖ : K) ^ j)⁻¹ • e
  constructor
  · rintro ⟨L', hL'⟩
    by_contra! hlt
    have hx : x ∈ L'.carrier := hL' ▸ Submodule.mem_span_singleton_self x
    obtain ⟨w, hw⟩ := L.exists_form_inv_pow_smul_mul (e := e) hϖ j
    -- `r = H x x ∈ R` satisfies `r w ^ j ϖ ^ (2 j) = u ϖ ^ a` with `2 j > a`, so `ϖ ∣ u`.
    set r : R := ⟨H x x, L'.integral x hx x hx⟩
    obtain ⟨k, hk⟩ : ∃ k, 2 * j = a + (k + 1) := ⟨2 * j - a - 1, by omega⟩
    have hr : r * w ^ j * ϖ ^ (k + 1) * ϖ ^ a = u * ϖ ^ a := by
      apply Subtype.ext
      rw [← hee, ← hw, hk]
      simp only [Subring.coe_mul, Subring.coe_pow, pow_add]
      ring
    have hu := mul_right_cancel₀ (pow_ne_zero a hϖ.ne_zero) hr
    exact hϖ.not_isUnit (isUnit_of_dvd_unit ⟨r * w ^ j * ϖ ^ k, by rw [← hu]; ring⟩ u.isUnit)
  · intro hj
    obtain ⟨v, hv⟩ := L.exists_form_inv_pow_smul_eq hϖ u hee hj
    have hle : L.carrier ≤ R ∙ x := hL ▸ span_singleton_le_span_singleton_inv_pow_smul hϖ e j
    have := Submodule.IsFullLattice.of_le_of_fg K hle (Submodule.fg_span_singleton x)
    refine ⟨ofCarrier (R ∙ x) L.star_mem L.isSymm ?_, rfl⟩
    rintro y hy z hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [Subring.smul_def, Subring.smul_def, LinearMap.map_smulₛₗ₂, LinearMap.map_smul, hv,
      starRingEnd_apply, smul_eq_mul, smul_eq_mul]
    exact R.mul_mem (L.star_mem r.property) (R.mul_mem s.property (Subtype.prop _))

omit [IsFractionRing R K] in
/-- An integral overlattice of `L = R e` with `H e e = u ϖ ^ a` lies in `L^∨ = R (u ϖ ^ a)⁻¹ e`,
so it is `R (ϖ ^ j)⁻¹ e` for some `j ≤ a`. -/
private theorem exists_carrier_eq_span_singleton_of_mem_overlattices (hL : L.carrier = R ∙ e)
    (hϖ : Irreducible ϖ) (u : Rˣ) {a : ℕ} (hee : H e e = ((u * ϖ ^ a : R) : K))
    {L' : IntegralHermitianLattice R H} (h : L' ∈ L.overlattices) :
    ∃ j, L'.carrier = R ∙ ((ϖ : K) ^ j)⁻¹ • e := by
  have hϖ0 : (ϖ : K) ≠ 0 := by simpa using hϖ.ne_zero
  have he : K ∙ e = ⊤ := by
    rw [← Submodule.IsFullLattice.span_eq_top (A := K) (M := L.carrier), hL,
      Submodule.span_span_of_tower]
  have hc0 : H e e ≠ 0 := by
    rw [hee, Subring.coe_mul, Subring.coe_pow]
    exact mul_ne_zero (by simp) (pow_ne_zero a hϖ0)
  set y := (H e e)⁻¹ • e
  -- `L'` lies in `L^∨ = R y`, so it is the image of an ideal `I = (ϖ ^ i)` of `R` under
  -- `r ↦ r y`; it contains `e = u ϖ ^ a y`, so `i ≤ a`.
  let f := LinearMap.toSpanSingleton R V y
  let I : Ideal R := L'.carrier.comap f
  have hI : (u * ϖ ^ a : R) ∈ I := by
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Subring.smul_def, smul_smul, ← hee,
      mul_inv_cancel₀ hc0, one_smul]
    exact h (hL ▸ Submodule.mem_span_singleton_self e)
  have hI0 : I ≠ ⊥ := fun h0 ↦ (mul_ne_zero u.ne_zero (pow_ne_zero a hϖ.ne_zero))
    ((Submodule.mem_bot R).1 (h0 ▸ hI))
  obtain ⟨i, hi⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI0 hϖ
  have hia : i ≤ a := by
    rw [hi, Ideal.mem_span_singleton, Units.dvd_mul_left] at hI
    exact (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).1 hI
  have hle : L'.carrier ≤ LinearMap.range f := by
    rw [LinearMap.range_toSpanSingleton, ← L.dual_eq_span_singleton hL he hc0]
    exact carrier_le_dual_of_mem_overlattices h
  -- `L' = R ϖ ^ i y = R u⁻¹ (ϖ ^ (a - i))⁻¹ e`.
  refine ⟨a - i, ?_⟩
  rw [show L'.carrier = Submodule.map f I from (Submodule.map_comap_eq_of_le hle).symm, hi,
    ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton,
    LinearMap.toSpanSingleton_apply,
    ← Submodule.span_singleton_smul_eq (u⁻¹).isUnit (((ϖ : K) ^ (a - i))⁻¹ • e)]
  congr 2
  rw [Subring.smul_def, Subring.smul_def, smul_smul, smul_smul, hee]
  refine congrArg (· • e) ?_
  have hinv : (((u⁻¹ : Rˣ) : R) : K) = ((u : R) : K)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one])
  have hpow : (ϖ : K) ^ a = (ϖ : K) ^ (a - i) * (ϖ : K) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hia]
  simp only [Subring.coe_mul, Subring.coe_pow, hpow, hinv]
  field_simp

/-- **The integral overlattices of a line.** If `L = R e` with `H e e = u ϖ ^ a` for a uniformizer
`ϖ` and a unit `u`, the integral overlattices of `L` are the lattices `R (ϖ ^ j)⁻¹ e` with
`2 j ≤ a`. -/
theorem mem_overlattices_iff_of_carrier_eq_span_singleton (hL : L.carrier = R ∙ e)
    (hϖ : Irreducible ϖ) (u : Rˣ) {a : ℕ} (hee : H e e = ((u * ϖ ^ a : R) : K))
    {L' : IntegralHermitianLattice R H} :
    L' ∈ L.overlattices ↔ ∃ j, 2 * j ≤ a ∧ L'.carrier = R ∙ ((ϖ : K) ^ j)⁻¹ • e := by
  refine ⟨fun h ↦ ?_, fun ⟨j, _, hj⟩ ↦ ?_⟩
  · obtain ⟨j, hj⟩ := exists_carrier_eq_span_singleton_of_mem_overlattices hL hϖ u hee h
    exact ⟨j, (exists_carrier_eq_span_singleton_inv_pow_smul_iff hL hϖ u hee j).1 ⟨L', hj⟩, hj⟩
  · rw [mem_overlattices_iff, hL, hj]
    exact span_singleton_le_span_singleton_inv_pow_smul hϖ e j

/-- The overlattice `R (ϖ ^ j)⁻¹ e` of `L = R e` with `H e e = u ϖ ^ a` has the single fundamental
invariant `a - 2 j`. -/
theorem fundamentalInvariants_of_carrier_eq_span_singleton (hL : L.carrier = R ∙ e)
    (hϖ : Irreducible ϖ) (u : Rˣ) {a : ℕ} (hee : H e e = ((u * ϖ ^ a : R) : K))
    {L' : IntegralHermitianLattice R H} {j : ℕ} (hL' : L'.carrier = R ∙ ((ϖ : K) ^ j)⁻¹ • e) :
    L'.fundamentalInvariants = {a - 2 * j} := by
  have hj := (exists_carrier_eq_span_singleton_inv_pow_smul_iff hL hϖ u hee j).1 ⟨L', hL'⟩
  obtain ⟨v, hv⟩ := L.exists_form_inv_pow_smul_eq hϖ u hee hj
  exact L'.fundamentalInvariants_eq_singleton hL' hϖ v _ hv

/-- The overlattice `R (ϖ ^ j)⁻¹ e` of `L = R e`, for `e ≠ 0`, has index `j`: the quotient
`R (ϖ ^ j)⁻¹ e / R e` has length `j`. -/
theorem length_quotient_of_carrier_eq_span_singleton (hL : L.carrier = R ∙ e) (he0 : e ≠ 0)
    (hϖ : Irreducible ϖ) {L' : IntegralHermitianLattice R H} {j : ℕ}
    (hL' : L'.carrier = R ∙ ((ϖ : K) ^ j)⁻¹ • e) :
    (length R (L'.carrier ⧸ L.carrier.comap L'.carrier.subtype)).toNat = j := by
  have hϖ0 : (ϖ : K) ^ j ≠ 0 := pow_ne_zero _ (by simpa using hϖ.ne_zero)
  have he : K ∙ e = ⊤ := by
    rw [← Submodule.IsFullLattice.span_eq_top (A := K) (M := L.carrier), hL,
      Submodule.span_span_of_tower]
  have hrank : finrank K V = 1 := by rw [← finrank_top K V, ← he, finrank_span_singleton he0]
  -- `L = g L'` for the homothety `g = ϖ ^ j`, whose index is `v(det g) = v(ϖ ^ j) = j`.
  set g : V →ₗ[K] V := (ϖ : K) ^ j • LinearMap.id
  have hLL' : L.carrier = L'.carrier.map (g.restrictScalars R) := by
    rw [hL, hL', Submodule.map_span, Set.image_singleton, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply, LinearMap.id_apply, smul_inv_smul₀ hϖ0]
  have hle : L.carrier ≤ L'.carrier := by
    rw [hL, hL']
    exact span_singleton_le_span_singleton_inv_pow_smul hϖ e j
  have h := Submodule.lengthIndex_map_right_self_eq_log_ordFrac_det K L'.carrier
    (g := g) (by rw [LinearMap.det_smul, LinearMap.det_id, mul_one, hrank, pow_one]; exact hϖ0)
  rw [← hLL', Submodule.lengthIndex_of_le hle, LinearMap.det_smul, LinearMap.det_id, mul_one,
    hrank, pow_one, ← Subring.coe_pow, ← Algebra.algebraMap_ofSubsemiring_apply, map_pow,
    map_pow, Ring.ordFrac_irreducible hϖ, ← WithZero.exp_nsmul, WithZero.log_exp, nsmul_one] at h
  exact_mod_cast h

end DiscreteValuationRing

end IntegralHermitianLattice

end TauCeti
