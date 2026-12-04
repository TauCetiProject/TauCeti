/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.MetricSpace.Polish.OpenCover

/-!
# The projective unitary group in the strong operator topology

For a complex Hilbert space `H`, the scalar unitaries `z • 1` with `z` in the circle `𝕋` form a
closed central subgroup of the strong unitary group `U(H)_s = TauCeti.StrongUnitary ℂ H`
(`TauCeti.StrongUnitary.scalarHom`). The **projective unitary group** is the quotient

`PU(H) = U(H)_s ⧸ 𝕋`

(`TauCeti.ProjectiveUnitary H`) with the quotient topology. It is a Hausdorff topological group, and
two unitaries have the same class exactly when they differ by a phase `z ∈ 𝕋`. Projective unitary
representations of a group are homomorphisms into `PU(H)`, and lifting them to unitary operators
is the source of the multipliers `U_g U_h = ω(g, h) U_{gh}`.

## The local section

For `ξ : H`, the coefficient `⟪ξ, U ξ⟫` of a unitary `U` is multiplied by `z` when `U` is replaced
by `z • U`, so the set `W_ξ` of classes `[U]` with `⟪ξ, U ξ⟫ ≠ 0`
(`TauCeti.ProjectiveUnitary.localSectionDomain ξ`) is well defined; it is open and, for `ξ ≠ 0`, a
neighbourhood of the identity. On it the formula

`s_ξ [U] = (conj ⟪ξ, U ξ⟫ / ‖⟪ξ, U ξ⟫‖) • U`

is independent of the representative, because replacing `U` by `z • U` multiplies the prefactor by
`conj z`. It defines a continuous section `TauCeti.ProjectiveUnitary.localSection ξ` of the quotient
map over `W_ξ`, normalized by `s_ξ 1 = 1` and by `0 < ⟪ξ, s_ξ [U] ξ⟫`. It is a homeomorphism from
`W_ξ` onto the set of unitaries `U` with `0 < ⟪ξ, U ξ⟫`
(`TauCeti.ProjectiveUnitary.localSectionHomeomorph`). In general no single continuous section
exists: for `H = ℂ²` it would make `U(2)` homeomorphic to `𝕋 × PU(2)`, which is excluded by their
fundamental groups `ℤ` and `ℤ × ℤ/2`.

The phase is written `Circle.exp (-arg ⟪ξ, U ξ⟫)`, whose value in `ℂ` is
`conj ⟪ξ, U ξ⟫ / ‖⟪ξ, U ξ⟫‖` when `⟪ξ, U ξ⟫ ≠ 0`; outside `W_ξ` the section takes the junk value
`1`.

## Polishness

For separable `H`, `U(H)_s` is Polish, the set of unitaries with `0 < ⟪ξ, U ξ⟫` is a Gδ subset of
it, and the sets `W_ξ` cover `PU(H)` (for nonzero `H`, a nonzero unitary has a nonzero diagonal
coefficient by polarization). Hence every point of the metrizable second-countable group `PU(H)`
has a completely metrizable open neighbourhood, and `PU(H)` is Polish
(`TauCeti.ProjectiveUnitary.instPolishSpace`). Its quotient Borel structure is then its Borel
structure, by Mathlib's `QuotientGroup.borelSpace`, once `U(H)_s` carries its Borel σ-algebra
`TauCeti.StrongUnitary.instMeasurableSpace`.

## Main definitions

* `TauCeti.StrongUnitary.scalarHom`: the scalar unitaries `𝕋 →* U(H)_s`.
* `TauCeti.ProjectiveUnitary H`: the projective unitary group `PU(H) = U(H)_s ⧸ 𝕋`.
* `TauCeti.ProjectiveUnitary.localSectionDomain ξ`: the open set `W_ξ`.
* `TauCeti.ProjectiveUnitary.localSection ξ`: the local section `s_ξ`.
* `TauCeti.ProjectiveUnitary.localSectionHomeomorph ξ`: `s_ξ` as a homeomorphism from `W_ξ` onto
  `{U | 0 < ⟪ξ, U ξ⟫}`.

## Main statements

* `TauCeti.ProjectiveUnitary.mk_eq_mk_iff`: two unitaries have the same class exactly when they
  differ by a phase.
* `TauCeti.ProjectiveUnitary.continuousOn_localSection`,
  `TauCeti.ProjectiveUnitary.mk_localSection`, `TauCeti.ProjectiveUnitary.localSection_one`,
  `TauCeti.ProjectiveUnitary.inner_localSection_pos`:
  `s_ξ` is a continuous section over `W_ξ`, normalized at the identity and by positivity of the
  diagonal coefficient at `ξ`.
* `TauCeti.ProjectiveUnitary.iUnion_localSectionDomain`: the sets `W_ξ` cover `PU(H)` when
  `H ≠ 0`.
* `TauCeti.ProjectiveUnitary.instPolishSpace`: `PU(H)` is Polish for separable `H`.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Theorem 3.11.
-/

public noncomputable section

open Filter Set Topology TopologicalSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace StrongUnitary

/-! ### The scalar circle -/

/-- The scalar unitaries `z • 1`, for `z` in the circle `𝕋`, as a group morphism into the strong
unitary group. -/
def scalarHom : Circle →* StrongUnitary ℂ H where
  toFun z := z • 1
  map_one' := one_smul _ _
  map_mul' z w := ext fun ξ => by simpa [mul_smul] using smul_comm (z : ℂ) (w : ℂ) ξ

@[simp]
theorem scalarHom_apply (z : Circle) (ξ : H) : scalarHom z ξ = (z : ℂ) • ξ := by
  simp [scalarHom]

/-- Multiplying by a scalar unitary is the scalar action of the circle. -/
@[simp]
theorem scalarHom_mul (z : Circle) (u : StrongUnitary ℂ H) : scalarHom z * u = z • u :=
  ext fun ξ => by simp

/-- The scalar unitaries are central. -/
theorem commute_scalarHom (z : Circle) (u : StrongUnitary ℂ H) : Commute (scalarHom z) u :=
  ext fun ξ => by simp

@[fun_prop]
theorem continuous_scalarHom : Continuous (scalarHom (H := H)) :=
  continuous_id.smul continuous_const

/-- The scalar circle is a closed subgroup of the strong unitary group. -/
instance isClosed_range_scalarHom :
    IsClosed ((scalarHom (H := H)).range : Set (StrongUnitary ℂ H)) :=
  (isCompact_range continuous_scalarHom).isClosed

instance normal_range_scalarHom : (scalarHom (H := H)).range.Normal :=
  ⟨by
    rintro _ ⟨z, rfl⟩ g
    exact ⟨z, by rw [← (commute_scalarHom z g).eq, mul_inv_cancel_right]⟩⟩

end StrongUnitary

/-! ### The projective unitary group -/

variable (H) in
/-- The **projective unitary group** `PU(H) = U(H)_s ⧸ 𝕋` of a complex Hilbert space: the quotient
of the strong unitary group by the scalar circle, with the quotient topology. -/
abbrev ProjectiveUnitary : Type _ :=
  StrongUnitary ℂ H ⧸ (StrongUnitary.scalarHom (H := H)).range

namespace ProjectiveUnitary

open StrongUnitary

/-- A phase does not change the class in the projective unitary group. -/
@[simp]
theorem mk_circle_smul (z : Circle) (u : StrongUnitary ℂ H) :
    ((z • u : StrongUnitary ℂ H) : ProjectiveUnitary H) = u := by
  rw [← scalarHom_mul, (commute_scalarHom z u).eq, QuotientGroup.eq, mul_inv_rev,
    inv_mul_cancel_right]
  exact ⟨z⁻¹, map_inv _ _⟩

/-- Two unitaries have the same class in the projective unitary group exactly when they differ by
a phase. -/
theorem mk_eq_mk_iff {u v : StrongUnitary ℂ H} :
    (u : ProjectiveUnitary H) = v ↔ ∃ z : Circle, v = z • u := by
  refine ⟨fun h => ?_, fun ⟨z, hz⟩ => hz ▸ (mk_circle_smul z u).symm⟩
  obtain ⟨z, hz⟩ := QuotientGroup.eq.1 h
  refine ⟨z, ?_⟩
  rw [← scalarHom_mul, (commute_scalarHom z u).eq, hz, mul_inv_cancel_left]

/-! ### The domain of the local section -/

/-- The open set `W_ξ` of classes `[U]` with `⟪ξ, U ξ⟫ ≠ 0`, the domain of the local section
`TauCeti.ProjectiveUnitary.localSection ξ`. -/
def localSectionDomain (ξ : H) : Set (ProjectiveUnitary H) :=
  (↑) '' {u : StrongUnitary ℂ H | ⟪ξ, u ξ⟫_ℂ ≠ 0}

@[simp]
theorem mk_mem_localSectionDomain_iff {ξ : H} {u : StrongUnitary ℂ H} :
    (u : ProjectiveUnitary H) ∈ localSectionDomain ξ ↔ ⟪ξ, u ξ⟫_ℂ ≠ 0 := by
  refine ⟨?_, fun h => ⟨u, h, rfl⟩⟩
  rintro ⟨v, hv, hvu⟩
  obtain ⟨z, rfl⟩ := mk_eq_mk_iff.1 hvu
  simpa [inner_smul_right] using hv

theorem isOpen_localSectionDomain (ξ : H) : IsOpen (localSectionDomain ξ) :=
  QuotientGroup.isOpenMap_coe _ <|
    (continuous_iff_forall_continuous_inner.1 continuous_id ξ ξ).isOpen_preimage _ isOpen_ne

/-- For `ξ ≠ 0`, the identity lies in `W_ξ`, so `W_ξ` is an identity neighbourhood. -/
theorem one_mem_localSectionDomain {ξ : H} (hξ : ξ ≠ 0) : 1 ∈ localSectionDomain ξ := by
  rw [← QuotientGroup.mk_one, mk_mem_localSectionDomain_iff]
  simpa using hξ

/-- For `H ≠ 0` the sets `W_ξ` cover the projective unitary group. -/
theorem iUnion_localSectionDomain [Nontrivial H] :
    ⋃ ξ : H, localSectionDomain ξ = univ := by
  refine eq_univ_of_forall fun p => ?_
  induction p using QuotientGroup.induction_on with | H u => ?_
  by_contra hp
  simp only [mem_iUnion, mk_mem_localSectionDomain_iff, not_exists, not_not] at hp
  have h0 : (u.toCLM : H →ₗ[ℂ] H) = 0 :=
    (inner_map_self_eq_zero _).1 fun ξ => by rw [← inner_conj_symm]; simp [hp ξ]
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  have hu : u ξ = 0 := by simpa using congr($h0 ξ)
  exact hξ (by rw [← u.inv_apply_self ξ, hu, map_zero])

/-! ### The local section -/

/-- The phase-normalized representative `(conj c / ‖c‖) • u` for `c = ⟪ξ, u ξ⟫ ≠ 0`, and `1` when
`c = 0`. -/
private def normalize (ξ : H) (u : StrongUnitary ℂ H) : StrongUnitary ℂ H :=
  if ⟪ξ, u ξ⟫_ℂ = 0 then 1 else Circle.exp (-Complex.arg ⟪ξ, u ξ⟫_ℂ) • u

/-- The phase `Circle.exp (-arg c)` of the coefficient is `‖c‖ / c` for `c ≠ 0`. -/
private theorem coe_exp_neg_arg {c : ℂ} (hc : c ≠ 0) :
    (Circle.exp (-Complex.arg c) : ℂ) = ‖c‖ / c := by
  rw [eq_div_iff hc, Circle.exp_neg_arg_mul_self]

private theorem normalize_circle_smul (ξ : H) (z : Circle) (u : StrongUnitary ℂ H) :
    normalize ξ (z • u) = normalize ξ u := by
  have hc : ⟪ξ, (z • u) ξ⟫_ℂ = z * ⟪ξ, u ξ⟫_ℂ := by simp [inner_smul_right]
  by_cases h : ⟪ξ, u ξ⟫_ℂ = 0
  · simp only [normalize, hc, h, mul_zero, ↓reduceIte]
  simp only [normalize, hc, mul_eq_zero, Circle.coe_ne_zero, false_or, h, ↓reduceIte, smul_smul]
  congr 1
  ext
  rw [Circle.coe_mul, coe_exp_neg_arg (mul_ne_zero z.coe_ne_zero h), coe_exp_neg_arg h,
    norm_mul, Circle.norm_coe, one_mul]
  field_simp [z.coe_ne_zero]

/-- The **local section** `s_ξ [U] = (conj ⟪ξ, U ξ⟫ / ‖⟪ξ, U ξ⟫‖) • U` of the quotient map
`U(H)_s → PU(H)` over `W_ξ = TauCeti.ProjectiveUnitary.localSectionDomain ξ`. The phase is written
`Circle.exp (-arg ⟪ξ, U ξ⟫)`; outside `W_ξ` the section takes the junk value `1`. -/
def localSection (ξ : H) (p : ProjectiveUnitary H) : StrongUnitary ℂ H :=
  Quotient.liftOn' p (normalize ξ) fun u v h => by
    obtain ⟨z, rfl⟩ := mk_eq_mk_iff.1 (Quotient.sound' h)
    exact (normalize_circle_smul ξ z u).symm

private theorem localSection_mk (ξ : H) (u : StrongUnitary ℂ H) :
    localSection ξ u = normalize ξ u :=
  (rfl)

theorem localSection_mk_of_inner_ne_zero {ξ : H} {u : StrongUnitary ℂ H}
    (h : ⟪ξ, u ξ⟫_ℂ ≠ 0) :
    localSection ξ u = Circle.exp (-Complex.arg ⟪ξ, u ξ⟫_ℂ) • u := by
  simp [localSection_mk, normalize, h]

theorem localSection_of_notMem {ξ : H} {p : ProjectiveUnitary H}
    (hp : p ∉ localSectionDomain ξ) : localSection ξ p = 1 := by
  induction p using QuotientGroup.induction_on with | H u => ?_
  simp_all [localSection_mk, normalize]

/-- The diagonal coefficient of the local section at `ξ` is the modulus of that of any
representative. -/
theorem inner_localSection_mk {ξ : H} {u : StrongUnitary ℂ H} (h : ⟪ξ, u ξ⟫_ℂ ≠ 0) :
    ⟪ξ, localSection ξ u ξ⟫_ℂ = ‖⟪ξ, u ξ⟫_ℂ‖ := by
  rw [localSection_mk_of_inner_ne_zero h, circle_smul_apply, inner_smul_right,
    Circle.exp_neg_arg_mul_self]

/-- On a unitary whose diagonal coefficient at `ξ` is already positive, the local section is the
identity. -/
theorem localSection_mk_of_pos {ξ : H} {u : StrongUnitary ℂ H} (h : 0 < ⟪ξ, u ξ⟫_ℂ) :
    localSection ξ u = u := by
  obtain ⟨hre, him⟩ := Complex.pos_iff.1 h
  rw [localSection_mk_of_inner_ne_zero h.ne', Complex.arg_eq_zero_iff.2 ⟨hre.le, him.symm⟩]
  simp

/-- `s_ξ` is a section of the quotient map over `W_ξ`. -/
@[simp]
theorem mk_localSection {ξ : H} {p : ProjectiveUnitary H} (hp : p ∈ localSectionDomain ξ) :
    (localSection ξ p : ProjectiveUnitary H) = p := by
  induction p using QuotientGroup.induction_on with | H u => ?_
  rw [localSection_mk_of_inner_ne_zero (mk_mem_localSectionDomain_iff.1 hp), mk_circle_smul]

/-- `s_ξ` is normalized: it sends the identity class to the identity. -/
@[simp]
theorem localSection_one (ξ : H) : localSection ξ (1 : ProjectiveUnitary H) = 1 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · exact localSection_of_notMem (by simp [← QuotientGroup.mk_one])
  rw [← QuotientGroup.mk_one, localSection_mk_of_pos]
  rw [StrongUnitary.one_apply, inner_self_eq_norm_sq_to_K]
  simpa [← Complex.ofReal_pow] using Complex.zero_lt_real.2 (pow_pos (norm_pos_iff.2 hξ) 2)

/-- The diagonal coefficient at `ξ` of the local section is positive on `W_ξ`. -/
theorem inner_localSection_pos {ξ : H} {p : ProjectiveUnitary H}
    (hp : p ∈ localSectionDomain ξ) : 0 < ⟪ξ, localSection ξ p ξ⟫_ℂ := by
  induction p using QuotientGroup.induction_on with | H u => ?_
  have h := mk_mem_localSectionDomain_iff.1 hp
  rw [inner_localSection_mk h]
  exact_mod_cast norm_pos_iff.2 h

/-- `s_ξ` is continuous on `W_ξ`. -/
theorem continuousOn_localSection (ξ : H) :
    ContinuousOn (localSection ξ) (localSectionDomain ξ) := by
  refine (isOpen_localSectionDomain ξ).continuousOn_iff.2 fun p hp => ?_
  induction p using QuotientGroup.induction_on with | H u => ?_
  have h := mk_mem_localSectionDomain_iff.1 hp
  rw [ContinuousAt, QuotientGroup.nhds_eq, tendsto_map'_iff]
  have hc : Continuous fun v : StrongUnitary ℂ H => ⟪ξ, v ξ⟫_ℂ :=
    continuous_iff_forall_continuous_inner.1 continuous_id ξ ξ
  -- Near `u` the coefficient stays nonzero, where the section is the phase-normalized unitary.
  have heq : (fun v : StrongUnitary ℂ H => Circle.exp (-Complex.arg ⟪ξ, v ξ⟫_ℂ) • v) =ᶠ[𝓝 u]
      localSection ξ ∘ (↑) :=
    (hc.continuousAt.eventually_ne h).mono fun v hv =>
      (localSection_mk_of_inner_ne_zero hv).symm
  -- The phase `‖c‖ / c` is continuous at `c ≠ 0`.
  have hphase : ContinuousAt (fun c : ℂ => Circle.exp (-Complex.arg c)) ⟪ξ, u ξ⟫_ℂ := by
    refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine ((Complex.continuous_ofReal.comp continuous_norm).continuousAt.div continuousAt_id
      h).congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with c hc
    exact (coe_exp_neg_arg hc).symm
  exact ((hphase.comp_of_eq hc.continuousAt rfl).smul continuousAt_id).congr heq

/-- The image of `W_ξ` under the local section is the set of unitaries whose diagonal coefficient
at `ξ` is positive. -/
theorem image_localSection_localSectionDomain (ξ : H) :
    localSection ξ '' localSectionDomain ξ = {u : StrongUnitary ℂ H | 0 < ⟪ξ, u ξ⟫_ℂ} := by
  refine Subset.antisymm ?_ fun u hu => ⟨u, ?_, localSection_mk_of_pos hu⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact inner_localSection_pos hp
  · exact mk_mem_localSectionDomain_iff.2 (ne_of_gt hu)

/-- The local section `s_ξ` as a homeomorphism from `W_ξ` onto the unitaries with positive diagonal
coefficient at `ξ`, with inverse the quotient map. -/
def localSectionHomeomorph (ξ : H) :
    localSectionDomain ξ ≃ₜ {u : StrongUnitary ℂ H // 0 < ⟪ξ, u ξ⟫_ℂ} where
  toFun p := ⟨localSection ξ p, inner_localSection_pos p.property⟩
  invFun u := ⟨u, mk_mem_localSectionDomain_iff.2 (ne_of_gt u.property)⟩
  left_inv p := Subtype.ext (mk_localSection p.property)
  right_inv u := Subtype.ext (localSection_mk_of_pos u.property)
  continuous_toFun :=
    (continuousOn_localSection ξ).domRestrict.subtype_mk _
  continuous_invFun := (QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_localSectionHomeomorph_apply (ξ : H) (p : localSectionDomain ξ) :
    (localSectionHomeomorph ξ p : StrongUnitary ℂ H) = localSection ξ p :=
  (rfl)

@[simp]
theorem coe_localSectionHomeomorph_symm_apply (ξ : H)
    (u : {u : StrongUnitary ℂ H // 0 < ⟪ξ, u ξ⟫_ℂ}) :
    ((localSectionHomeomorph ξ).symm u : ProjectiveUnitary H) = u :=
  (rfl)

/-! ### Polishness -/

/-- The set of unitaries with positive diagonal coefficient at `ξ` is a Gδ subset of `U(H)_s`. -/
theorem isGδ_setOf_inner_pos (ξ : H) : IsGδ {u : StrongUnitary ℂ H | 0 < ⟪ξ, u ξ⟫_ℂ} := by
  have hpos : IsGδ {z : ℂ | 0 < z} := by
    simp_rw [Complex.pos_iff]
    exact (isOpen_lt continuous_const Complex.continuous_re).isGδ.inter
      (isClosed_eq continuous_const Complex.continuous_im).isGδ
  exact hpos.preimage (continuous_iff_forall_continuous_inner.1 continuous_id ξ ξ)

/-- For separable `H` the projective unitary group `PU(H)` is a Polish space, hence, being a
topological group, a Polish group. -/
instance instPolishSpace [SeparableSpace H] : PolishSpace (ProjectiveUnitary H) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have : Subsingleton (ProjectiveUnitary H) := Quotient.instSubsingletonQuotient _
    infer_instance
  refine polishSpace_of_forall_exists_isOpen fun p => ?_
  obtain ⟨ξ, hp⟩ := mem_iUnion.1 (iUnion_localSectionDomain (H := H) ▸ mem_univ p)
  have := (isGδ_setOf_inner_pos ξ).isCompletelyMetrizableSpace
  exact ⟨_, isOpen_localSectionDomain ξ, hp,
    (localSectionHomeomorph ξ).isClosedEmbedding.IsCompletelyMetrizableSpace⟩

end ProjectiveUnitary

end TauCeti
