/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IntegralHermitianLattice.Invariants
import Mathlib.Data.SetLike.Fintype
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Dual.LengthIndex
import TauCeti.RingTheory.DiscreteValuationRing.Length
import TauCeti.RingTheory.DiscreteValuationRing.Uniformizer
import TauCeti.RingTheory.Length

/-!
# Integral overlattices of an integral Hermitian lattice

An **integral overlattice** of an integral Hermitian lattice `L`
(`TauCeti.IntegralHermitianLattice`) is an integral Hermitian lattice `L'` for the same form whose
carrier contains that of `L`. Since `L ⊆ L' ⊆ L'^∨ ⊆ L^∨`, every integral overlattice lies
between `L` and its dual, so over a noetherian local domain `R` of dimension at most one with
finite residue field and fraction field `K`, for instance a discrete valuation ring, and for a
nondegenerate form, there are only finitely many of them. Sums over the integral overlattices of
`L`, weighted by the length of `L' / L` and by invariants of `L'`, express the local
representation densities of `L` and their derivatives in Kudla–Rapoport theory.

In rank one, if `L = R e` with `H e e = u ϖ ^ a` for a uniformizer `ϖ` and a unit `u`, the
integral overlattices of `L` are the lattices `R (ϖ ^ j)⁻¹ e` with `2 j ≤ a`; the overlattice
`R (ϖ ^ j)⁻¹ e` has index `j` over `L` and the single fundamental invariant `a - 2 j`.

## Main definitions

* `TauCeti.IntegralHermitianLattice.overlattices`: the set of integral overlattices of `L`.

## Main statements

* `TauCeti.IntegralHermitianLattice.inter_overlattices_eq`: when the cross-pairings are integral
  and the sum is a lattice, the common overlattices are the overlattices of the sum.
* `TauCeti.IntegralHermitianLattice.carrier_le_dual_of_mem_overlattices`: an integral overlattice
  of `L` lies in `L^∨`.
* `TauCeti.IntegralHermitianLattice.IsSelfDual.overlattices_eq`: a self-dual lattice is its only
  integral overlattice.
* `TauCeti.IntegralHermitianLattice.overlattices_map`: transport along an isometry maps the
  integral overlattices of `L` onto those of the transported lattice.
* `TauCeti.IntegralHermitianLattice.finite_overlattices_of_finite_submodule_discriminantModule`: a
  lattice whose discriminant module has finitely many submodules, for instance a finite one, has
  finitely many integral overlattices.
* `TauCeti.IntegralHermitianLattice.finite_overlattices`: over a noetherian local domain of
  dimension at most one with finite residue field and fraction field `K`, for instance a discrete
  valuation ring, a lattice for a nondegenerate form has finitely many integral overlattices.
* `TauCeti.IntegralHermitianLattice.valuation_eq_add_of_mem_overlattices`: over a discrete
  valuation ring with fraction field `K` and for a nondegenerate form,
  `val(L) = val(L') + 2 length(L' / L)` for an integral overlattice `L'` of `L`; so if `val(L)` is
  odd, no integral overlattice of `L` is self-dual
  (`TauCeti.IntegralHermitianLattice.not_isSelfDual_of_odd_of_mem_overlattices`).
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

/-- The integral overlattices of `L` are the lattices whose carrier contains that of `L`. -/
theorem overlattices_def (L : IntegralHermitianLattice R H) :
    L.overlattices = {L' | L.carrier ≤ L'.carrier} :=
  (rfl)

/-- `L'` is an integral overlattice of `L` exactly when its carrier contains that of `L`. -/
@[simp]
theorem mem_overlattices_iff {L L' : IntegralHermitianLattice R H} :
    L' ∈ L.overlattices ↔ L.carrier ≤ L'.carrier :=
  Iff.rfl

/-- The sum of two integral lattices whose cross-pairings are integral. -/
def supOfLeDual (L M : IntegralHermitianLattice R H)
    [Submodule.IsLattice K (L.carrier ⊔ M.carrier)] (h : M.carrier ≤ L.dual) :
    IntegralHermitianLattice R H :=
  haveI := Submodule.IsFullLattice.of_le K (le_sup_left (a := L.carrier) (b := M.carrier))
  ofCarrier (L.carrier ⊔ M.carrier) L.star_mem L.isSymm fun x hx y hy ↦ by
    have hxL := sup_le L.carrier_le_dual h hx
    have hxM := sup_le (carrier_le_dual_iff.mp h) M.carrier_le_dual hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact R.add_mem (L.mem_dual_iff.mp hxL u hu) (M.mem_dual_iff.mp hxM v hv)

section Sum

variable {L M : IntegralHermitianLattice R H} [Submodule.IsLattice K (L.carrier ⊔ M.carrier)]

/-- The carrier of the integral sum is the sum of the carriers. -/
@[simp]
theorem carrier_supOfLeDual (h : M.carrier ≤ L.dual) :
    (L.supOfLeDual M h).carrier = L.carrier ⊔ M.carrier := (rfl)

/-- Dualizing the integral sum intersects the duals. -/
@[simp]
theorem dual_supOfLeDual (h : M.carrier ≤ L.dual) :
    (L.supOfLeDual M h).dual = L.dual ⊓ M.dual := by
  rw [dual_def, carrier_supOfLeDual, LinearMap.dualSubmodule_sup, L.dual_def, M.dual_def]

/-- The common integral overlattices are precisely the overlattices of the sum. -/
theorem inter_overlattices_eq (h : M.carrier ≤ L.dual) :
    L.overlattices ∩ M.overlattices = (L.supOfLeDual M h).overlattices := by
  ext
  simp [sup_le_iff]

end Sum

/-- A lattice is one of its own integral overlattices. -/
theorem self_mem_overlattices (L : IntegralHermitianLattice R H) : L ∈ L.overlattices :=
  mem_overlattices_iff.2 le_rfl

/-- An integral overlattice of `L` lies in the dual of `L`: `L' ⊆ L'^∨ ⊆ L^∨`. -/
theorem carrier_le_dual_of_mem_overlattices {L L' : IntegralHermitianLattice R H}
    (h : L' ∈ L.overlattices) : L'.carrier ≤ L.dual :=
  L'.carrier_le_dual.trans (dual_le_dual h)

/-- Two integral lattices admit a common integral overlattice exactly when they pair integrally. -/
theorem inter_overlattices_nonempty_iff {L M : IntegralHermitianLattice R H}
    [Submodule.IsLattice K (L.carrier ⊔ M.carrier)] :
    (L.overlattices ∩ M.overlattices).Nonempty ↔ M.carrier ≤ L.dual := by
  constructor
  · rintro ⟨N, hL, hM⟩
    exact (mem_overlattices_iff.mp hM).trans (carrier_le_dual_of_mem_overlattices hL)
  · intro h
    rw [inter_overlattices_eq h]
    exact ⟨_, self_mem_overlattices _⟩

/-- A self-dual lattice is its only integral overlattice. -/
theorem IsSelfDual.overlattices_eq {L : IntegralHermitianLattice R H} (hL : L.IsSelfDual) :
    L.overlattices = {L} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨L.self_mem_overlattices, fun _ hL' ↦
    IntegralHermitianLattice.ext <| le_antisymm
      ((carrier_le_dual_of_mem_overlattices hL').trans (L.isSelfDual_iff.1 hL).le) hL'⟩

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

/-- **Finiteness from the discriminant module.** If `L^∨ / L` has finitely many submodules, for
instance if it is finite, then `L` has finitely many integral overlattices: their carriers lie in
the interval `[L, L^∨]`, which corresponds to the submodules of `L^∨ / L`. -/
theorem finite_overlattices_of_finite_submodule_discriminantModule
    (L : IntegralHermitianLattice R H) [Finite (Submodule R L.DiscriminantModule)] :
    L.overlattices.Finite := by
  have hr : (L.carrier.submoduleOf L.dual).map L.dual.subtype = L.carrier := by
    rw [Submodule.map_subtype_submoduleOf, inf_eq_left.2 L.carrier_le_dual]
  have : Finite (Set.Icc L.carrier L.dual) :=
    Finite.of_equiv _ (Submodule.iccOrderIsoQuotientOfMapEq _ hr).symm.toEquiv
  refine Set.Finite.of_finite_image (f := carrier)
    ((Set.toFinite (Set.Icc L.carrier L.dual)).subset ?_) fun _ _ _ _ h ↦
      IntegralHermitianLattice.ext h
  rintro _ ⟨L', hL', rfl⟩
  exact ⟨hL', carrier_le_dual_of_mem_overlattices hL'⟩

end CommRing

section Field

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {R : Subring K} {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K}

/-- **Finiteness of the integral overlattices.** If `R` is a noetherian local domain of dimension
at most one with finite residue field and fraction field `K`, for instance a discrete valuation
ring with finite residue field, then a lattice for a nondegenerate form has finitely many integral
overlattices: they lie between `L` and `L^∨`, and `L^∨ / L` has finite length, hence is finite. -/
theorem finite_overlattices [IsLocalRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [IsFractionRing R K] [Finite (R ⧸ maximalIdeal R)] (L : IntegralHermitianLattice R H)
    (hH : H.SeparatingLeft) : L.overlattices.Finite := by
  have hL := Module.length_ne_top_iff.2 (L.isFiniteLength_discriminantModule hH)
  have : Finite L.DiscriminantModule := Nat.finite_of_card_ne_zero <| by
    rw [natCard_eq_pow_of_length_eq (ENat.natCast_toNat hL).symm]
    exact pow_ne_zero _ (Nat.card_pos (α := R ⧸ maximalIdeal R)).ne'
  exact L.finite_overlattices_of_finite_submodule_discriminantModule

end Field

section Valuation

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {R : Subring K} [IsDiscreteValuationRing R] [IsFractionRing R K]
  {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K} {L L' : IntegralHermitianLattice R H}

/-- The signed index measures the valuation difference even for incomparable lattices.
In particular, valuation parity depends only on the ambient nondegenerate space. -/
theorem valuation_sub_valuation_eq_two_mul_lengthIndex (hH : H.SeparatingLeft)
    (L L' : IntegralHermitianLattice R H) :
    (L.valuation : ℤ) - L'.valuation = 2 * Submodule.lengthIndex L'.carrier L.carrier := by
  have := L.isFullLattice_dual hH
  have := L'.isFullLattice_dual hH
  have hdual :
      Submodule.lengthIndex L.dual L'.dual = Submodule.lengthIndex L'.carrier L.carrier := by
    rw [dual_def, dual_def]
    exact LinearMap.lengthIndex_dualSubmodule (ε := 1) (fun v w ↦ by rw [one_smul, L.isSymm.eq]) hH
      L.carrier L'.carrier
  have hsum := Submodule.lengthIndex_add_lengthIndex K L.dual L'.dual L.carrier
  have hsum' := Submodule.lengthIndex_add_lengthIndex K L'.dual L'.carrier L.carrier
  have hL := L.valuation_eq_lengthIndex
  have hL' := L'.valuation_eq_lengthIndex
  omega

/-- **The valuation of an integral overlattice.** If `L'` is an integral overlattice of `L` for a
nondegenerate form, then `val(L) = val(L') + 2 length(L' / L)`: in the chain
`L ⊆ L' ⊆ L'^∨ ⊆ L^∨`, the outer steps have the same length, since duality reverses the index. -/
theorem valuation_eq_add_of_mem_overlattices (hH : H.SeparatingLeft) (h : L' ∈ L.overlattices) :
    L.valuation =
      L'.valuation + 2 * (length R (L'.carrier ⧸ L.carrier.comap L'.carrier.subtype)).toNat := by
  have hidx := valuation_sub_valuation_eq_two_mul_lengthIndex hH L L'
  rw [Submodule.lengthIndex_of_le (mem_overlattices_iff.1 h)] at hidx
  omega

/-- **No self-dual overlattice in odd valuation.** If `L` has odd valuation for a nondegenerate
form, no integral overlattice of `L` is self-dual: a self-dual one would have valuation `0`, and
`val(L) - val(L')` is even. -/
theorem not_isSelfDual_of_odd_of_mem_overlattices (hH : H.SeparatingLeft)
    (hL : Odd L.valuation) (h : L' ∈ L.overlattices) : ¬L'.IsSelfDual := fun hL' ↦ by
  rw [valuation_eq_add_of_mem_overlattices hH h, (isSelfDual_iff_valuation_eq_zero hH).1 hL',
    zero_add] at hL
  exact Nat.not_odd_iff_even.2 (even_two_mul _) hL

end Valuation

section DiscreteValuationRing

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {R : Subring K} [IsDiscreteValuationRing R] {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K}

/-! ### Lattices of rank one -/

variable {L : IntegralHermitianLattice R H} {e : V} {ϖ : R}

/-- The norm of `(ϖ ^ j)⁻¹ e`, cleared of denominators: for a unit `w` with `star ϖ = w ϖ`,
`H ((ϖ ^ j)⁻¹ e) ((ϖ ^ j)⁻¹ e) · w ^ j ϖ ^ (2 j) = H e e`. -/
private theorem exists_form_inv_pow_smul_mul (L : IntegralHermitianLattice R H)
    (hϖ : Irreducible ϖ) (j : ℕ) :
    ∃ w : Rˣ, H (((ϖ : K) ^ j)⁻¹ • e) (((ϖ : K) ^ j)⁻¹ • e) * ((w ^ j * ϖ ^ (2 * j) : R) : K) =
      H e e := by
  obtain ⟨w, hw⟩ := exists_unit_star_coe_eq_of_irreducible L.star_mem hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := by simpa using hϖ.ne_zero
  have hw0 : ((w : R) : K) ≠ 0 := by simp
  refine ⟨w, ?_⟩
  simp only [LinearMap.map_smulₛₗ₂, LinearMap.map_smul, map_inv₀, map_pow, starRingEnd_apply, hw,
    smul_eq_mul, Subring.coe_mul, Subring.coe_pow]
  field_simp
  ring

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

/-- If `R (ϖ ^ j)⁻¹ e` is the carrier of an integral Hermitian lattice and `H e e = u ϖ ^ a`, then
`2 j ≤ a`. -/
private theorem two_mul_le_of_carrier_eq_span_singleton {L' : IntegralHermitianLattice R H}
    {j : ℕ} (hL' : L'.carrier = R ∙ ((ϖ : K) ^ j)⁻¹ • e) (hϖ : Irreducible ϖ) (u : Rˣ) {a : ℕ}
    (hee : H e e = ((u * ϖ ^ a : R) : K)) : 2 * j ≤ a := by
  set x := ((ϖ : K) ^ j)⁻¹ • e
  have hx : x ∈ L'.carrier := hL' ▸ Submodule.mem_span_singleton_self x
  obtain ⟨w, hw⟩ := L'.exists_form_inv_pow_smul_mul (e := e) hϖ j
  -- `H x x ∈ R` and `H x x · w ^ j ϖ ^ (2 j) = u ϖ ^ a`, so `ϖ ^ (2 j) ∣ ϖ ^ a`.
  have hdvd : ϖ ^ (2 * j) ∣ (u : R) * ϖ ^ a :=
    ⟨⟨H x x, L'.integral x hx x hx⟩ * w ^ j, Subtype.ext <| by
      rw [← hee, ← hw]
      simp only [Subring.coe_mul, Subring.coe_pow]
      ring⟩
  rwa [Units.dvd_mul_left, pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit] at hdvd

/-- **Integral rescalings of a line.** If `L = R e` with `H e e = u ϖ ^ a`, then `R (ϖ ^ j)⁻¹ e`
is the carrier of an integral Hermitian lattice exactly when `2 j ≤ a`. -/
theorem exists_carrier_eq_span_singleton_inv_pow_smul_iff (hL : L.carrier = R ∙ e)
    (hϖ : Irreducible ϖ) (u : Rˣ) {a : ℕ} (hee : H e e = ((u * ϖ ^ a : R) : K)) (j : ℕ) :
    (∃ L' : IntegralHermitianLattice R H, L'.carrier = R ∙ ((ϖ : K) ^ j)⁻¹ • e) ↔ 2 * j ≤ a := by
  set x := ((ϖ : K) ^ j)⁻¹ • e
  refine ⟨fun ⟨_, hL'⟩ ↦ two_mul_le_of_carrier_eq_span_singleton hL' hϖ u hee, fun hj ↦ ?_⟩
  obtain ⟨v, hv⟩ := L.exists_form_inv_pow_smul_eq hϖ u hee hj
  -- `R x` is the image of the full lattice `L = R e` under the homothety `(ϖ ^ j)⁻¹`.
  have hϖ0 : ((ϖ : K) ^ j)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by simpa using hϖ.ne_zero))
  have : (R ∙ x).IsFullLattice K := by
    have := Submodule.IsFullLattice.map L.carrier (LinearEquiv.smulOfNeZero K V _ hϖ0)
    rwa [hL, Submodule.map_span_singleton, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.smulOfNeZero_apply] at this
  refine ⟨ofCarrier (R ∙ x) L.star_mem L.isSymm ?_, rfl⟩
  rintro y hy z hz
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [Subring.smul_def, Subring.smul_def, LinearMap.map_smulₛₗ₂, LinearMap.map_smul, hv,
    starRingEnd_apply, smul_eq_mul, smul_eq_mul]
  exact R.mul_mem (L.star_mem r.property) (R.mul_mem s.property (Subtype.prop _))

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
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Subring.smul_def, ← hee,
      smul_inv_smul₀ hc0]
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
    ← Ideal.submodule_span_eq, Submodule.map_span_singleton, LinearMap.toSpanSingleton_apply,
    ← Submodule.span_singleton_smul_eq (u⁻¹).isUnit (((ϖ : K) ^ (a - i))⁻¹ • e)]
  congr 2
  rw [Subring.smul_def, Subring.smul_def, smul_smul, smul_smul, hee]
  refine congrArg (· • e) ?_
  have hinv : (((u⁻¹ : Rˣ) : R) : K) = ((u : R) : K)⁻¹ := map_units_inv R.subtype u
  simp only [Subring.coe_mul, Subring.coe_pow, ← pow_sub_mul_pow (ϖ : K) hia, hinv]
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
    refine (Submodule.span_singleton_smul_le R (ϖ ^ j) _).trans_eq' ?_
    rw [Subring.smul_def, Subring.coe_pow, smul_inv_smul₀ (pow_ne_zero _ (by
      simpa using hϖ.ne_zero))]

/-- If `H e e = u ϖ ^ a`, an integral Hermitian lattice `L' = R (ϖ ^ j)⁻¹ e` has the single
fundamental invariant `a - 2 j`. -/
theorem fundamentalInvariants_of_carrier_eq_span_singleton (hϖ : Irreducible ϖ) (u : Rˣ) {a : ℕ}
    (hee : H e e = ((u * ϖ ^ a : R) : K)) {L' : IntegralHermitianLattice R H} {j : ℕ}
    (hL' : L'.carrier = R ∙ ((ϖ : K) ^ j)⁻¹ • e) :
    L'.fundamentalInvariants = {a - 2 * j} := by
  obtain ⟨v, hv⟩ :=
    L'.exists_form_inv_pow_smul_eq hϖ u hee (two_mul_le_of_carrier_eq_span_singleton hL' hϖ u hee)
  exact L'.fundamentalInvariants_eq_singleton hL' hϖ v _ hv

/-- The overlattice `R (ϖ ^ j)⁻¹ e` of `L = R e`, for `e ≠ 0`, has index `j`: the quotient
`R (ϖ ^ j)⁻¹ e / R e` has length `j`. -/
theorem length_quotient_of_carrier_eq_span_singleton (hL : L.carrier = R ∙ e) (he0 : e ≠ 0)
    (hϖ : Irreducible ϖ) {L' : IntegralHermitianLattice R H} {j : ℕ}
    (hL' : L'.carrier = R ∙ ((ϖ : K) ^ j)⁻¹ • e) :
    (length R (L'.carrier ⧸ L.carrier.comap L'.carrier.subtype)).toNat = j := by
  set x := ((ϖ : K) ^ j)⁻¹ • e
  have hx0 : x ≠ 0 := smul_ne_zero (inv_ne_zero (pow_ne_zero _ (by simpa using hϖ.ne_zero))) he0
  -- `L = R (ϖ ^ j x)` inside `L' = R x`, and `r ↦ r x` is injective.
  have hx : Function.Injective (LinearMap.toSpanSingleton R V x) := fun r s h ↦
    Subtype.ext (smul_left_injective K hx0 (by simpa [Subring.smul_def] using h))
  have hLx : L.carrier = R ∙ (ϖ ^ j • x) := by
    rw [hL, Subring.smul_def, Subring.coe_pow, smul_inv_smul₀ (pow_ne_zero _ (by
      simpa using hϖ.ne_zero))]
  rw [hL', hLx, TauCeti.IsDiscreteValuationRing.length_quotient_span_singleton_smul hx,
    AddValuation.map_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one,
    ENat.toNat_natCast]

end DiscreteValuationRing

end IntegralHermitianLattice

end TauCeti
