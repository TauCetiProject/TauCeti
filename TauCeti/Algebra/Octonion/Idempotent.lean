/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.Algebra.Octonion.Stabilizer
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# The automorphisms of `𝕆` act transitively on its idempotents of trace one

An idempotent `e` of the split octonions `𝕆 = TauCeti.Octonion R` satisfies
`e = e * e = trace e • e - norm e • 1`. Over a ring without zero divisors this forces `e` to be `0`,
`1`, or of trace one and norm zero, and an idempotent of trace one spans with `1 - e` a copy of the
split quadratic algebra `R × R`. This file shows that over a local ring all idempotents of trace
one form a single orbit of `Aut(𝕆) = TauCeti.automorphismGroup R (Octonion R)`, the orbit of the
diagonal idempotent `⟨1, 0, 0, 0⟩`. Consequently the stabilizer of each of them is a conjugate of
the long-root `SL₃`, the stabilizer of `⟨1, 0, 0, 0⟩`
(`TauCeti.Octonion.range_specialLinearAut_eq_stabilizer_diagIdempotent`).

The automorphism is explicit. Write `e = ⟨a, b, v, w⟩`, so `a + b = 1` and `a * b = v ⬝ᵥ w`. The
upper vector automorphism `TauCeti.Octonion.upperAut v` sends `⟨1, 0, 0, 0⟩` to `⟨1, 0, v, 0⟩`,
and when `a` is a unit the lower vector automorphism `TauCeti.Octonion.lowerAut (a⁻¹ • w)` sends
that to `e`. Over a local ring `a` or `b` is a unit, and when `b` is one the same construction for
`1 - e` is composed with a product of three vector automorphisms exchanging
`⟨1, 0, 0, 0⟩` and `1 - ⟨1, 0, 0, 0⟩`.

When `2` is a unit, an imaginary octonion `x` with `norm x = -s ^ 2` for a unit `s` is
`s • (2 • e - 1)` for the idempotent `e = ⅟2 • (1 + s⁻¹ • x)` of trace one. So `Aut(𝕆)` acts
transitively on such `x`, and the stabilizer of `x` is a conjugate of the long-root `SL₃`. Over an
algebraically closed field in which `2 ≠ 0` every nonzero norm is of this form: `Aut(𝕆)` acts
transitively on the imaginary octonions of a given nonzero norm, and the stabilizer of a
nonisotropic imaginary octonion is a conjugate of the long-root `SL₃`. Over `ℂ` this is the
statement that the stabilizer in `G₂(ℂ)` of a nonisotropic vector of its seven-dimensional
representation is a conjugate of `SL₃(ℂ)`.

## Main results

* `TauCeti.Octonion.eq_top_of_specialLinearAut_of_forall_upperAut_of_forall_lowerAut`:
  the long-root SL₃ together with the two vector families generates the automorphism group
  over a local ring.
* `TauCeti.Octonion.trace_eq_one_of_isIdempotentElem`: over a ring without zero divisors an
  idempotent other than `0` and `1` has trace one.
* `TauCeti.Octonion.exists_map_diagIdempotent_eq` and `TauCeti.Octonion.orbit_diagIdempotent`:
  over a local ring the idempotents of trace one form the orbit of `⟨1, 0, 0, 0⟩`.
* `TauCeti.Octonion.exists_stabilizer_eq_map_range_specialLinearAut`: the stabilizer of an
  idempotent of trace one is a conjugate of the long-root `SL₃`.
* `TauCeti.Octonion.exists_map_eq_of_norm_eq_neg_sq` and
  `TauCeti.Octonion.exists_map_eq_of_norm_eq`: transitivity on imaginary octonions of a given
  norm `-s ^ 2`, respectively of a given nonzero norm over an algebraically closed field.
* `TauCeti.Octonion.exists_stabilizer_eq_map_range_specialLinearAut_of_norm_eq_neg_sq` and
  `TauCeti.Octonion.exists_stabilizer_eq_map_range_specialLinearAut_of_norm_ne_zero`: the
  stabilizer of such an imaginary octonion is a conjugate of the long-root `SL₃`.

## References

* T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  Springer (2000), §1.7, for the extension of isomorphisms between composition subalgebras of an
  octonion algebra to automorphisms, of which this is the case of the split quadratic subalgebra.
* W. T. Gan and G. Savin, *Howe duality and dichotomy for exceptional theta correspondences*,
  arXiv:2102.00372, §2.5, for the stabilizers of the quadratic subalgebras of `𝕆` in `G₂`.
-/

public section

namespace TauCeti

namespace Octonion

open Matrix

variable {R : Type*} [CommRing R]

/-- The stabilizer of the image of `x` under an automorphism `g` is the conjugate of the stabilizer
of `x` by `g`. -/
private theorem stabilizer_apply_eq_map_conj (g : automorphismGroup R (Octonion R))
    (x : Octonion R) :
    MulAction.stabilizer (automorphismGroup R (Octonion R))
        ((g : Octonion R ≃ₗ[R] Octonion R) x) =
      (MulAction.stabilizer (automorphismGroup R (Octonion R)) x).map
        (MulAut.conj g).toMonoidHom := by
  rw [← LinearEquiv.smul_def, ← Subgroup.smul_def,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj]

/-! ### Idempotents of trace one -/

/-- **An idempotent of trace one has norm zero**, by the rank-two equation
`e * e = trace e • e - norm e • 1`. -/
theorem norm_eq_zero_of_isIdempotentElem {e : Octonion R} (he : IsIdempotentElem e)
    (ht : trace e = 1) : norm e = 0 := by
  have h := congrArg Octonion.a (mul_self e)
  rw [he.eq, ht, one_smul] at h
  simp only [sub_a, smul_a, one_a, smul_eq_mul, mul_one] at h
  linear_combination h

/-- **An idempotent other than `0` and `1` has trace one**, over a ring without zero divisors. By
the rank-two equation `(1 - trace e) • e = -norm e • 1`, so if `trace e ≠ 1` then `e` is a scalar,
and the only idempotent scalars are `0` and `1`. -/
theorem trace_eq_one_of_isIdempotentElem [NoZeroDivisors R] {e : Octonion R}
    (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) : trace e = 1 := by
  by_contra hne
  have hc : 1 - trace e ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have key : (1 - trace e) • e = -norm e • (1 : Octonion R) := by
    have h := mul_self e
    rw [he.eq] at h
    linear_combination (norm := module) h
  have hv : e.v = 0 := by
    have h := congrArg Octonion.v key
    simp only [smul_v, one_v, smul_zero] at h
    exact (smul_eq_zero.1 h).resolve_left hc
  have hw : e.w = 0 := by
    have h := congrArg Octonion.w key
    simp only [smul_w, one_w, smul_zero] at h
    exact (smul_eq_zero.1 h).resolve_left hc
  have hab : e.a = e.b := by
    have ha := congrArg Octonion.a key
    have hb := congrArg Octonion.b key
    simp only [smul_a, smul_b, one_a, one_b, smul_eq_mul] at ha hb
    exact mul_left_cancel₀ hc (ha.trans hb.symm)
  have ha : IsIdempotentElem e.a := by
    simpa [hv, IsIdempotentElem] using congrArg Octonion.a he.eq
  rcases ha.eq_zero_or_one with ha | ha
  · exact h0 (Octonion.ext ha (hab ▸ ha) hv hw)
  · exact h1 (Octonion.ext ha (hab ▸ ha) hv hw)

/-- An idempotent of trace one whose diagonal entry `a` is a unit is the image of `⟨1, 0, 0, 0⟩`
under `lowerAut (a⁻¹ • w) * upperAut v`. -/
private theorem exists_map_diagIdempotent_eq_of_isUnit
    {H : Subgroup (automorphismGroup R (Octonion R))}
    (hu : ∀ u, upperAut u ∈ H) (hl : ∀ t, lowerAut t ∈ H) {e : Octonion R}
    (he : IsIdempotentElem e) (ht : trace e = 1) (ha : IsUnit e.a) :
    ∃ g ∈ H,
      (g : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩ = e := by
  have hab : e.a + e.b = 1 := by simpa using ht
  have hn : e.a * e.b = e.v ⬝ᵥ e.w := by
    simpa [norm_def, sub_eq_zero] using norm_eq_zero_of_isIdempotentElem he ht
  set c : R := ↑ha.unit⁻¹
  have hc : c * e.a = 1 := ha.val_inv_mul
  -- `t ⬝ᵥ v = a⁻¹ * (a * b) = b` for `t = a⁻¹ • w`.
  have hdot : (c • e.w) ⬝ᵥ e.v = e.b := by
    rw [smul_dotProduct, dotProduct_comm, ← hn, smul_eq_mul]
    linear_combination e.b * hc
  refine ⟨lowerAut (c • e.w) * upperAut e.v, H.mul_mem (hl _) (hu _), ?_⟩
  rw [Subgroup.coe_mul, mul_apply_eq_comp, upperAut_apply_diagIdempotent]
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp only [lowerAut_apply_a, hdot]
    linear_combination -hab
  · simp [hdot]
  · simp
  · simp only [lowerAut_apply_w, hdot]
    linear_combination (norm := module) (-hab) • (c • e.w) + hc • e.w

private theorem exists_mem_map_diagIdempotent_eq [IsLocalRing R]
    {H : Subgroup (automorphismGroup R (Octonion R))}
    (hu : ∀ u, upperAut u ∈ H) (hl : ∀ t, lowerAut t ∈ H)
    {e : Octonion R} (he : IsIdempotentElem e) (ht : trace e = 1) :
    ∃ g ∈ H, (g : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩ = e := by
  have hab : e.a + e.b = 1 := by simpa using ht
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with ha | hb
  · exact exists_map_diagIdempotent_eq_of_isUnit hu hl he ht ha
  -- Pass to the complementary idempotent and exchange the two diagonal idempotents.
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  have ht' : trace (1 - e) = 1 := by
    rw [map_sub, ht, trace_one]
    norm_num
  have hb' : (1 - e).a = e.b := by
    rw [sub_a, one_a, ← hab, add_sub_cancel_left]
  obtain ⟨g, hgH, hg⟩ := exists_map_diagIdempotent_eq_of_isUnit hu hl he' ht' (hb' ▸ hb)
  let v : Fin 3 → R := Pi.single 0 1
  let w := upperAut v * lowerAut v * upperAut v
  have hw : w ∈ H := H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  have hew : (w : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩ = 1 - ⟨1, 0, 0, 0⟩ := by
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [w, v]
  refine ⟨g * w, H.mul_mem hgH hw, ?_⟩
  simp [hew, map_one_of_mem_automorphismGroup g.property, hg]

/-- **`Aut(𝕆)` acts transitively on the idempotents of trace one**, over a local ring: each of
them is the image of `⟨1, 0, 0, 0⟩` under an automorphism. -/
theorem exists_map_diagIdempotent_eq [IsLocalRing R] {e : Octonion R} (he : IsIdempotentElem e)
    (ht : trace e = 1) :
    ∃ g : automorphismGroup R (Octonion R),
      (g : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩ = e := by
  obtain ⟨g, -, hg⟩ := exists_mem_map_diagIdempotent_eq (H := ⊤)
    (fun _ => Subgroup.mem_top _) (fun _ => Subgroup.mem_top _) he ht
  exact ⟨g, hg⟩

/-- **The orbit of `⟨1, 0, 0, 0⟩` under `Aut(𝕆)` is the set of idempotents of trace one**, over a
local ring. -/
theorem orbit_diagIdempotent [IsLocalRing R] :
    MulAction.orbit (automorphismGroup R (Octonion R)) (⟨1, 0, 0, 0⟩ : Octonion R) =
      {e | IsIdempotentElem e ∧ trace e = 1} := by
  ext e
  refine ⟨?_, fun ⟨he, ht⟩ => exists_map_diagIdempotent_eq he ht⟩
  rw [MulAction.mem_orbit_iff]
  rintro ⟨g, rfl⟩
  rw [Subgroup.smul_def, LinearEquiv.smul_def, Set.mem_ofPred_eq, IsIdempotentElem,
    ← map_mul_of_mem_automorphismGroup g.property]
  refine ⟨congrArg _ ?_, by simp [trace_map_of_mem_automorphismGroup g.property]⟩
  ext <;> simp

/-- In a subgroup containing the long-root SL₃, membership of an automorphism depends only
on the image of the first diagonal idempotent. -/
theorem mem_of_map_diagIdempotent_eq {H : Subgroup (automorphismGroup R (Octonion R))}
    (hs : (specialLinearAut (R := R)).range ≤ H)
    {g k : automorphismGroup R (Octonion R)} (hg : g ∈ H)
    (he : (g : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩ =
      (k : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩) : k ∈ H := by
  apply (H.mul_mem_cancel_left (H.inv_mem hg)).mp
  rw [range_specialLinearAut_eq_stabilizer_diagIdempotent] at hs
  apply hs
  rw [← TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer]
  simpa only [Subgroup.smul_def, LinearEquiv.smul_def] using he

/-- Over a local ring the long-root SL₃ and the upper and lower vector automorphisms
generate the full automorphism group of the split octonions. -/
theorem eq_top_of_specialLinearAut_of_forall_upperAut_of_forall_lowerAut [IsLocalRing R]
    {H : Subgroup (automorphismGroup R (Octonion R))}
    (hs : (specialLinearAut (R := R)).range ≤ H)
    (hu : ∀ u, upperAut u ∈ H) (hl : ∀ t, lowerAut t ∈ H) : H = ⊤ := by
  let e : Octonion R := ⟨1, 0, 0, 0⟩
  rw [range_specialLinearAut_eq_stabilizer_diagIdempotent] at hs
  refine Subgroup.eq_top_of_stabilizer_le (x := e) hs fun g ↦ ?_
  have horb : g • e ∈ MulAction.orbit (automorphismGroup R (Octonion R)) e :=
    MulAction.mem_orbit _ _
  rw [orbit_diagIdempotent] at horb
  obtain ⟨k, hk, hke⟩ := exists_mem_map_diagIdempotent_eq hu hl horb.1 horb.2
  refine ⟨k, hk, ?_⟩
  simpa only [Subgroup.smul_def, LinearEquiv.smul_def] using hke

/-- **The stabilizer of an idempotent of trace one is a conjugate of the long-root `SL₃`**, over a
local ring: it is the conjugate of `TauCeti.Octonion.specialLinearAut`'s range by some
automorphism. -/
theorem exists_stabilizer_eq_map_range_specialLinearAut [IsLocalRing R] {e : Octonion R}
    (he : IsIdempotentElem e) (ht : trace e = 1) :
    ∃ g : automorphismGroup R (Octonion R),
      MulAction.stabilizer (automorphismGroup R (Octonion R)) e =
        (specialLinearAut (R := R)).range.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, rfl⟩ := exists_map_diagIdempotent_eq he ht
  refine ⟨g, ?_⟩
  rw [stabilizer_apply_eq_map_conj, range_specialLinearAut_eq_stabilizer_diagIdempotent]

/-! ### Imaginary octonions of split norm -/

section Imaginary

variable [IsLocalRing R] [Invertible (2 : R)]

/-- **An imaginary octonion of norm `-s ^ 2`, for a unit `s`, is a conjugate of `⟨s, -s, 0, 0⟩`**,
over a local ring in which `2` is a unit. It is `s • (2 • e - 1)` for the idempotent
`e = ⅟2 • (1 + s⁻¹ • x)` of trace one, and `⟨s, -s, 0, 0⟩ = s • (2 • ⟨1, 0, 0, 0⟩ - 1)`. -/
theorem exists_map_diag_eq_of_norm_eq_neg_sq {x : Octonion R} (hx : x ∈ imaginary R) {s : R}
    (hs : IsUnit s) (hn : norm x = -s ^ 2) :
    ∃ g : automorphismGroup R (Octonion R),
      (g : Octonion R ≃ₗ[R] Octonion R) ⟨s, -s, 0, 0⟩ = x := by
  rw [mem_imaginary] at hx
  set c : R := ↑hs.unit⁻¹
  have hc : s * c = 1 := hs.mul_val_inv
  have h2 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  -- `y = s⁻¹ • x` squares to `1`, so `e = ⅟2 • (1 + y)` is an idempotent of trace one.
  have hy : (c • x) * (c • x) = 1 := by
    rw [smul_mul_smul_comm, mul_self, hx, hn]
    linear_combination (norm := module) ((c * s + 1) * hc) • (1 : Octonion R)
  have he : IsIdempotentElem (⅟(2 : R) • (1 + c • x)) := by
    simp only [IsIdempotentElem, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hy]
    linear_combination (norm := module) (⅟(2 : R) * h2) • (1 + c • x)
  have ht : trace (⅟(2 : R) • (1 + c • x)) = 1 := by
    simp only [_root_.map_smul, map_add, hx, trace_one, smul_eq_mul, mul_zero, add_zero,
      invOf_mul_self]
  obtain ⟨g, hg⟩ := exists_map_diagIdempotent_eq he ht
  refine ⟨g, ?_⟩
  have hdiag : (⟨s, -s, 0, 0⟩ : Octonion R) = (2 * s) • ⟨1, 0, 0, 0⟩ - s • 1 := by
    ext <;> simp
    ring
  simp only [hdiag, map_sub, _root_.map_smul, hg, map_one_of_mem_automorphismGroup g.property]
  linear_combination (norm := module) (s * h2) • (1 + c • x) + hc • x

/-- **`Aut(𝕆)` acts transitively on the imaginary octonions of norm `-s ^ 2`**, for a unit `s`,
over a local ring in which `2` is a unit. -/
theorem exists_map_eq_of_norm_eq_neg_sq {x y : Octonion R} (hx : x ∈ imaginary R)
    (hy : y ∈ imaginary R) {s : R} (hs : IsUnit s) (hnx : norm x = -s ^ 2)
    (hny : norm y = -s ^ 2) :
    ∃ g : automorphismGroup R (Octonion R), (g : Octonion R ≃ₗ[R] Octonion R) x = y := by
  obtain ⟨g, rfl⟩ := exists_map_diag_eq_of_norm_eq_neg_sq hx hs hnx
  obtain ⟨g', rfl⟩ := exists_map_diag_eq_of_norm_eq_neg_sq hy hs hny
  refine ⟨g' * g⁻¹, ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_apply_eq_comp, LinearEquiv.coe_inv,
    LinearEquiv.symm_apply_apply]

/-- **The stabilizer of an imaginary octonion of norm `-s ^ 2` is a conjugate of the long-root
`SL₃`**, for a unit `s`, over a local ring in which `2` is a unit. -/
theorem exists_stabilizer_eq_map_range_specialLinearAut_of_norm_eq_neg_sq {x : Octonion R}
    (hx : x ∈ imaginary R) {s : R} (hs : IsUnit s) (hn : norm x = -s ^ 2) :
    ∃ g : automorphismGroup R (Octonion R),
      MulAction.stabilizer (automorphismGroup R (Octonion R)) x =
        (specialLinearAut (R := R)).range.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, rfl⟩ := exists_map_diag_eq_of_norm_eq_neg_sq hx hs hn
  refine ⟨g, ?_⟩
  have hunit : IsUnit (s - -s) := by
    rw [sub_neg_eq_add, ← two_mul]
    exact (isUnit_of_invertible 2).mul hs
  rw [stabilizer_apply_eq_map_conj, range_specialLinearAut_eq_stabilizer_diag hunit]

end Imaginary

/-! ### Algebraically closed fields -/

section IsAlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, a nonzero norm is `-s ^ 2` for a unit `s`. -/
private theorem exists_isUnit_norm_eq_neg_sq {x : Octonion K} (h0 : norm x ≠ 0) :
    ∃ s : K, IsUnit s ∧ norm x = -s ^ 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (-norm x)
  refine ⟨s, isUnit_iff_ne_zero.2 fun hs0 => h0 ?_, ?_⟩
  · simpa [hs0] using hs
  · rw [sq, ← hs, neg_neg]

/-- **`Aut(𝕆)` acts transitively on the imaginary octonions of a given nonzero norm**, over an
algebraically closed field in which `2 ≠ 0`. -/
theorem exists_map_eq_of_norm_eq [NeZero (2 : K)] {x y : Octonion K} (hx : x ∈ imaginary K)
    (hy : y ∈ imaginary K) (hxy : norm x = norm y) (h0 : norm x ≠ 0) :
    ∃ g : automorphismGroup K (Octonion K), (g : Octonion K ≃ₗ[K] Octonion K) x = y := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨s, hs, hn⟩ := exists_isUnit_norm_eq_neg_sq h0
  exact exists_map_eq_of_norm_eq_neg_sq hx hy hs hn (hxy ▸ hn)

/-- **The stabilizer of a nonisotropic imaginary octonion is a conjugate of the long-root `SL₃`**,
over an algebraically closed field in which `2 ≠ 0`. -/
theorem exists_stabilizer_eq_map_range_specialLinearAut_of_norm_ne_zero [NeZero (2 : K)]
    {x : Octonion K} (hx : x ∈ imaginary K) (h0 : norm x ≠ 0) :
    ∃ g : automorphismGroup K (Octonion K),
      MulAction.stabilizer (automorphismGroup K (Octonion K)) x =
        (specialLinearAut (R := K)).range.map (MulAut.conj g).toMonoidHom := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨s, hs, hn⟩ := exists_isUnit_norm_eq_neg_sq h0
  exact exists_stabilizer_eq_map_range_specialLinearAut_of_norm_eq_neg_sq hx hs hn

end IsAlgClosed

end Octonion

end TauCeti
