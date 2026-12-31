/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Algebra.Octonion.Automorphism
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.GraphAutomorphism
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.CrossProduct
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# The stabilizers of the split quadratic subalgebra of `𝕆`

The diagonal Zorn matrices `⟨a, b, 0, 0⟩` form a subalgebra `R × R` of the split octonions
`𝕆 = TauCeti.Octonion R`, spanned by the two diagonal idempotents `⟨1, 0, 0, 0⟩` and
`⟨0, 1, 0, 0⟩`: the split quadratic subalgebra. This file computes its pointwise and setwise
stabilizers in the automorphism group `Aut(𝕆) = TauCeti.automorphismGroup R (Octonion R)`.

**The pointwise stabilizer is the long-root `SL₃`.** Over every commutative ring, an automorphism
of `𝕆` fixing the idempotent `e = ⟨1, 0, 0, 0⟩` is `TauCeti.Octonion.specialLinearAut A` for some
`A ∈ SL₃(R)`. It preserves the Peirce spaces of `e`: the upper vector matrices `⟨0, 0, v, 0⟩`
(on which `e` acts by `1` on the left and `0` on the right) and the lower ones `⟨0, 0, 0, w⟩`, so
it acts on them by matrices `M` and `N`. The products `⟨0, 0, v, 0⟩ * ⟨0, 0, 0, w⟩ = (v ⬝ᵥ w) • e`
force `Mᵀ * N = 1`, and the products `⟨0, 0, v, 0⟩ * ⟨0, 0, v', 0⟩ = ⟨0, 0, 0, v ⨯₃ v'⟩` together
with the Cauchy--Binet identity `(M v) ⨯₃ (M v') = (adj M)ᵀ (v ⨯₃ v')` force `det M = 1`.

**The setwise stabilizer is `SL₃ ⋊ C₂`.** The linear map
`⟨a, b, v, w⟩ ↦ ⟨b, a, -(Q w), -(Q v)⟩`, where `Q` is the signed reversal matrix
`TauCeti.typeAGraphConjugator 2 R`, is an involutive automorphism `TauCeti.Octonion.graphAut`
exchanging the two idempotents. Conjugation by it induces on the long-root `SL₃` the pinned graph
automorphism `A ↦ Q (A⁻¹)ᵀ Q⁻¹` (`Matrix.SpecialLinearGroup.typeAGraphAutomorphism 2 R`). When
`R` has no zero divisors, its only idempotents are `0` and `1`, so an automorphism preserving
`R × R` fixes `e` or exchanges it with `1 - e`; hence `SL₃(R) ⋊ C₂`, with `C₂` acting by the pinned
graph automorphism, maps onto the setwise stabilizer, isomorphically when `R` is moreover
nontrivial. The restriction of `graphAut` to `R × R` is its conjugation `(a, b) ↦ (b, a)`, so the
`C₂` factor is the component group, split by `graphAut`.

## Main definitions

* `TauCeti.Octonion.diagonalSubalgebra R`: the split quadratic subalgebra `R × R` of `𝕆`.
* `TauCeti.Octonion.graphAut`: the pinned involution exchanging the two diagonal idempotents.
* `TauCeti.Octonion.specialLinearSemidirectAut`: the homomorphism `SL₃(R) ⋊ C₂ → Aut(𝕆)`.
* `TauCeti.Octonion.specialLinearSemidirectEquivStabilizer`: over a domain, its corestriction
  `SL₃(R) ⋊ C₂ ≃* Stab(R × R)` onto the setwise stabilizer.

## Main results

* `TauCeti.Octonion.mem_range_specialLinearAut_iff`: an automorphism lies in the long-root `SL₃`
  exactly when it fixes `⟨1, 0, 0, 0⟩`.
* `TauCeti.Octonion.mem_of_map_diagIdempotent_eq`: membership in a subgroup containing SL₃
  depends only on the image of the first diagonal idempotent.
* `TauCeti.Octonion.upperAut_mem_and_lowerAut_mem_of_single`: given SL₃, the coordinate
  subgroups generate both vector families.
* `TauCeti.Octonion.lowerAut_mem_of_forall_upperAut`: together with SL₃, the upper family
  generates all lower vector automorphisms.
* `TauCeti.Octonion.range_specialLinearAut_eq_stabilizer_diag`: the long-root `SL₃` is the
  stabilizer of `⟨c, d, 0, 0⟩` whenever `c - d` is a unit.
* `TauCeti.Octonion.range_specialLinearAut_eq_fixingSubgroup`: the long-root `SL₃` is the
  pointwise stabilizer of `R × R`, over every commutative ring.
* `TauCeti.Octonion.graphAut_mul_specialLinearAut_mul_graphAut`: conjugation by `graphAut`
  induces the pinned graph automorphism of `SL₃`.
* `TauCeti.Octonion.graphAut_mul_specialLinearAut`: moving `graphAut` past the long-root `SL₃`
  applies the pinned graph automorphism.
* `TauCeti.Octonion.graphAut_notMem_range_specialLinearAut`: over a nontrivial ring, `graphAut`
  lies outside the long-root `SL₃`.
* `TauCeti.Octonion.range_specialLinearSemidirectAut_le_stabilizer`: over every commutative ring,
  the image of `SL₃(R) ⋊ C₂` preserves `R × R`.
* `TauCeti.Octonion.range_specialLinearSemidirectAut_eq_stabilizer`: over a ring without zero
  divisors, the image of `SL₃(R) ⋊ C₂` is the setwise stabilizer of `R × R`.
* `TauCeti.Octonion.specialLinearSemidirectAut_injective`: over a nontrivial ring the
  homomorphism `SL₃(R) ⋊ C₂ → Aut(𝕆)` is injective.

## References

* W. T. Gan and G. Savin, *Howe duality and dichotomy for exceptional theta correspondences*,
  arXiv:2102.00372, §2.5, for the long-root `SL₃` as the stabilizer of the split quadratic
  subalgebra and its normalizer `SL₃ ⋊ C₂`.
-/

public section

namespace TauCeti

namespace Octonion

open Matrix Pointwise

variable {R : Type*} [CommRing R]

/-! ### The split quadratic subalgebra -/

variable (R) in
/-- **The split quadratic subalgebra `R × R` of `𝕆`**: the diagonal Zorn matrices `⟨a, b, 0, 0⟩`,
spanned by the two diagonal idempotents `⟨1, 0, 0, 0⟩` and `⟨0, 1, 0, 0⟩`. It contains `1`
(`TauCeti.Octonion.one_mem_diagonalSubalgebra`); it is bundled as a `NonUnitalSubalgebra` because
`𝕆` is not associative. -/
def diagonalSubalgebra : NonUnitalSubalgebra R (Octonion R) where
  carrier := {x | x.v = 0 ∧ x.w = 0}
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩
  mul_mem' hx hy := ⟨by simp [hx.1, hx.2, hy.1, hy.2], by simp [hx.1, hx.2, hy.1, hy.2]⟩

@[simp]
theorem mem_diagonalSubalgebra {x : Octonion R} :
    x ∈ diagonalSubalgebra R ↔ x.v = 0 ∧ x.w = 0 :=
  Iff.rfl

theorem one_mem_diagonalSubalgebra : (1 : Octonion R) ∈ diagonalSubalgebra R := by
  simp

/-! ### The pointwise stabilizer -/

/-- The decomposition of an octonion along the idempotent `e = ⟨1, 0, 0, 0⟩`, its complement
`1 - e` and the two off-diagonal Peirce spaces of `e`. -/
private theorem eq_peirce_decomposition (x : Octonion R) :
    x = x.a • ⟨1, 0, 0, 0⟩ + x.b • (1 - ⟨1, 0, 0, 0⟩) + ⟨0, 0, x.v, 0⟩ + ⟨0, 0, 0, x.w⟩ := by
  ext <;> simp

variable {g : Octonion R ≃ₗ[R] Octonion R}

/-- An automorphism fixing `⟨1, 0, 0, 0⟩` maps the upper vector matrices to upper vector
matrices, by the matrix of its upper entry. -/
private theorem map_upper_of_map_eq (hg : g ∈ automorphismGroup R (Octonion R))
    (he : g ⟨1, 0, 0, 0⟩ = ⟨1, 0, 0, 0⟩) (v : Fin 3 → R) :
    g ⟨0, 0, v, 0⟩ =
      ⟨0, 0, LinearMap.toMatrix' (vₗ R ∘ₗ g.toLinearMap ∘ₗ upperₗ R) *ᵥ v, 0⟩ := by
  -- `u = ⟨0, 0, v, 0⟩` satisfies `e * u = u` and `u * e = 0`, and so does `g u`.
  have hl := map_mul_of_mem_automorphismGroup hg ⟨1, 0, 0, 0⟩ ⟨0, 0, v, 0⟩
  have hr := map_mul_of_mem_automorphismGroup hg ⟨0, 0, v, 0⟩ ⟨1, 0, 0, 0⟩
  rw [diag_mul_upper, one_smul, he] at hl
  rw [upper_mul_diag, zero_smul, he, map_zero] at hr
  have hb := congrArg Octonion.b hl
  have ha := congrArg Octonion.a hr
  have hw := congrArg Octonion.w hr
  simp at hb ha hw
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simpa using ha.symm
  · simpa using hb
  · simp
  · simpa using hw.symm

/-- An automorphism fixing `⟨1, 0, 0, 0⟩` maps the lower vector matrices to lower vector
matrices, by the matrix of its lower entry. -/
private theorem map_lower_of_map_eq (hg : g ∈ automorphismGroup R (Octonion R))
    (he : g ⟨1, 0, 0, 0⟩ = ⟨1, 0, 0, 0⟩) (w : Fin 3 → R) :
    g ⟨0, 0, 0, w⟩ =
      ⟨0, 0, 0, LinearMap.toMatrix' (wₗ R ∘ₗ g.toLinearMap ∘ₗ lowerₗ R) *ᵥ w⟩ := by
  -- `l = ⟨0, 0, 0, w⟩` satisfies `e * l = 0` and `l * e = l`, and so does `g l`.
  have hl := map_mul_of_mem_automorphismGroup hg ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, w⟩
  have hr := map_mul_of_mem_automorphismGroup hg ⟨0, 0, 0, w⟩ ⟨1, 0, 0, 0⟩
  rw [diag_mul_lower, zero_smul, he, map_zero] at hl
  rw [lower_mul_diag, one_smul, he] at hr
  have ha := congrArg Octonion.a hl
  have hv := congrArg Octonion.v hl
  have hb := congrArg Octonion.b hr
  simp at ha hv hb
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simpa using ha.symm
  · simpa using hb
  · simpa using hv.symm
  · simp

/-- **An automorphism of `𝕆` fixing `⟨1, 0, 0, 0⟩` lies in the long-root `SL₃`.** -/
private theorem exists_specialLinearAut_eq (hg : g ∈ automorphismGroup R (Octonion R))
    (he : g ⟨1, 0, 0, 0⟩ = ⟨1, 0, 0, 0⟩) :
    ∃ A, (specialLinearAut A).val = g := by
  obtain ⟨M, hu⟩ : ∃ M : Matrix (Fin 3) (Fin 3) R, ∀ v, g ⟨0, 0, v, 0⟩ = ⟨0, 0, M *ᵥ v, 0⟩ :=
    ⟨_, map_upper_of_map_eq hg he⟩
  obtain ⟨N, hl⟩ : ∃ N : Matrix (Fin 3) (Fin 3) R, ∀ w, g ⟨0, 0, 0, w⟩ = ⟨0, 0, 0, N *ᵥ w⟩ :=
    ⟨_, map_lower_of_map_eq hg he⟩
  -- The dot product pairing: `⟨0, 0, v, 0⟩ * ⟨0, 0, 0, w⟩ = (v ⬝ᵥ w) • e` gives `Mᵀ * N = 1`.
  have hMN : Mᵀ * N = 1 := by
    have hdot (v w : Fin 3 → R) : v ⬝ᵥ w = (M *ᵥ v) ⬝ᵥ (N *ᵥ w) := by
      have h := congrArg Octonion.a (map_mul_of_mem_automorphismGroup hg ⟨0, 0, v, 0⟩
        ⟨0, 0, 0, w⟩)
      rw [upper_mul_lower, _root_.map_smul, he, hu, hl] at h
      simpa using h
    refine Matrix.ext fun i j => ?_
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using
      hdot (Pi.single i 1) (Pi.single j 1)
  -- The cross product: `⟨0, 0, v, 0⟩ * ⟨0, 0, v', 0⟩ = ⟨0, 0, 0, v ⨯₃ v'⟩` gives
  -- `N = (adj M)ᵀ` on cross products.
  have hcross (v v' : Fin 3 → R) : N *ᵥ (v ⨯₃ v') = M.adjugateᵀ *ᵥ (v ⨯₃ v') := by
    have h := congrArg Octonion.w (map_mul_of_mem_automorphismGroup hg ⟨0, 0, v, 0⟩
      ⟨0, 0, v', 0⟩)
    rw [upper_mul_upper, hu, hu, hl, mul_w] at h
    simp only [zero_smul, zero_add] at h
    rw [h, mulVec_cross_mulVec]
  -- Applying `Mᵀ` to the cross product of the first two basis vectors gives `det M = 1`.
  have hdet : M.det = 1 := by
    have h := congrArg (Mᵀ *ᵥ ·) (hcross (Pi.single 0 1) (Pi.single 1 1))
    simp only [mulVec_mulVec, hMN, one_mulVec, ← transpose_mul, adjugate_mul,
      transpose_smul, transpose_one, smul_mulVec, one_mulVec] at h
    have h2 := congrFun h 2
    simp [cross_apply] at h2
    exact h2.symm
  have hN : N = M.adjugateᵀ := by
    calc N = (M * M.adjugate)ᵀ * N := by rw [mul_adjugate, hdet, one_smul, transpose_one, one_mul]
      _ = M.adjugateᵀ := by rw [transpose_mul, Matrix.mul_assoc, hMN, Matrix.mul_one]
  refine ⟨.mk M hdet, LinearEquiv.ext fun x => ?_⟩
  conv_rhs => rw [eq_peirce_decomposition x]
  ext <;> simp [map_sub, he, map_one_of_mem_automorphismGroup hg, hu, hl, hN]

/-- **The long-root `SL₃` is the stabilizer of the idempotent `⟨1, 0, 0, 0⟩`**: an automorphism of
`𝕆` lies in the image of `TauCeti.Octonion.specialLinearAut` exactly when it fixes
`⟨1, 0, 0, 0⟩`, over every commutative ring. -/
theorem mem_range_specialLinearAut_iff {g : automorphismGroup R (Octonion R)} :
    g ∈ (specialLinearAut (R := R)).range ↔
      (g : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩ = ⟨1, 0, 0, 0⟩ := by
  refine ⟨?_, fun he => ?_⟩
  · rintro ⟨A, rfl⟩
    ext <;> simp
  · obtain ⟨A, hA⟩ := exists_specialLinearAut_eq g.property he
    exact ⟨A, Subtype.ext hA⟩

/-- The long-root `SL₃` is the stabilizer of the idempotent `⟨1, 0, 0, 0⟩` in `Aut(𝕆)`. -/
theorem range_specialLinearAut_eq_stabilizer_diagIdempotent :
    (specialLinearAut (R := R)).range =
      MulAction.stabilizer (automorphismGroup R (Octonion R)) (⟨1, 0, 0, 0⟩ : Octonion R) := by
  ext g
  rw [mem_range_specialLinearAut_iff, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    LinearEquiv.smul_def]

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

section Generation

variable {H : Subgroup (automorphismGroup R (Octonion R))}

/-- Vector parameters can be added in both families if the cross term is available in both.
The products agree on the diagonal idempotent after correcting the opposite entry. -/
private theorem vector_mem_add (hs : (specialLinearAut (R := R)).range ≤ H)
    {u v : Fin 3 → R} (hu : upperAut u ∈ H ∧ lowerAut u ∈ H)
    (hv : upperAut v ∈ H ∧ lowerAut v ∈ H)
    (hc : upperAut (u ⨯₃ v) ∈ H ∧ lowerAut (u ⨯₃ v) ∈ H) :
    upperAut (u + v) ∈ H ∧ lowerAut (u + v) ∈ H := by
  have hd : (u ⨯₃ v) ⬝ᵥ (u + v) = 0 := by
    rw [dotProduct_comm, add_dotProduct, dot_self_cross, dot_cross_self, add_zero]
  constructor
  · apply (H.mul_mem_cancel_left hc.2).mp
    apply mem_of_map_diagIdempotent_eq hs (H.mul_mem hu.1 hv.1)
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [hd, add_comm]
  · apply (H.mul_mem_cancel_left hc.1).mp
    apply mem_of_map_diagIdempotent_eq hs (H.mul_mem hu.2 hv.2)
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [hd, add_comm]

/-- In a subgroup containing SL₃, membership of both vector families on the coordinate
axes implies membership for every vector. -/
theorem upperAut_mem_and_lowerAut_mem_of_single
    (hs : (specialLinearAut (R := R)).range ≤ H)
    (h : ∀ (i : Fin 3) (a : R), upperAut (Pi.single i a) ∈ H ∧ lowerAut (Pi.single i a) ∈ H)
    (u : Fin 3 → R) : upperAut u ∈ H ∧ lowerAut u ∈ H := by
  -- Crossing two vectors in the first coordinate plane only needs the third root pair.
  have plane (a b : R) :
      upperAut ![a, b, 0] ∈ H ∧ lowerAut ![a, b, 0] ∈ H := by
    have hab : ![a, b, 0] = Pi.single 0 a + Pi.single 1 b := by
      ext i
      fin_cases i <;> simp
    rw [hab]
    apply vector_mem_add hs (h _ _) (h _ _)
    have hc : (Pi.single 0 a : Fin 3 → R) ⨯₃ Pi.single 1 b = Pi.single 2 (a * b) := by
      ext i
      fin_cases i <;> simp [cross_apply]
    rw [hc]
    exact h _ _
  have hu : u = ![u 0, u 1, 0] + Pi.single 2 (u 2) := by
    ext i
    fin_cases i <;> simp
  rw [hu]
  apply vector_mem_add hs (plane _ _) (h _ _)
  have hc : ![u 0, u 1, 0] ⨯₃ Pi.single 2 (u 2) = ![u 1 * u 2, -(u 0 * u 2), 0] := by
    simp [cross_apply]
  rw [hc]
  exact plane _ _

/-- A subgroup containing the long-root SL₃ and every upper vector automorphism also
contains every lower vector automorphism. -/
theorem lowerAut_mem_of_forall_upperAut (hs : (specialLinearAut (R := R)).range ≤ H)
    (hu : ∀ u, upperAut u ∈ H) (t : Fin 3 → R) : lowerAut t ∈ H := by
  -- Two upper factors produce the lower cross term modulo the stabilizer.
  have cross (u v : Fin 3 → R) : lowerAut (u ⨯₃ v) ∈ H := by
    apply (H.mul_mem_cancel_left (hu (u + v))).mp
    apply mem_of_map_diagIdempotent_eq hs (H.mul_mem (hu u) (hu v))
    have hd : (u + v) ⬝ᵥ u ⨯₃ v = 0 := by
      rw [add_dotProduct, dot_self_cross, dot_cross_self, add_zero]
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [hd, add_comm]
  refine (upperAut_mem_and_lowerAut_mem_of_single hs (fun i a => ⟨hu _, ?_⟩) t).2
  have hsingle : ∃ u v : Fin 3 → R, u ⨯₃ v = Pi.single i a := by
    fin_cases i
    · exact ⟨![0, a, 0], ![0, 0, 1], by ext j; fin_cases j <;> simp [cross_apply]⟩
    · exact ⟨![0, 0, a], ![1, 0, 0], by ext j; fin_cases j <;> simp [cross_apply]⟩
    · exact ⟨![a, 0, 0], ![0, 1, 0], by ext j; fin_cases j <;> simp [cross_apply]⟩
  obtain ⟨u, v, huv⟩ := hsingle
  rw [← huv]
  exact cross u v

end Generation

/-- **The long-root `SL₃` is the stabilizer of every regular diagonal element**: when `c - d` is a
unit, an automorphism of `𝕆` fixes `⟨c, d, 0, 0⟩ = (c - d) • ⟨1, 0, 0, 0⟩ + d • 1` exactly when it
fixes `⟨1, 0, 0, 0⟩`. For `c = 1` and `d = -1` this is the imaginary octonion `⟨1, -1, 0, 0⟩`, when
`2` is a unit. -/
theorem range_specialLinearAut_eq_stabilizer_diag {c d : R} (h : IsUnit (c - d)) :
    (specialLinearAut (R := R)).range =
      MulAction.stabilizer (automorphismGroup R (Octonion R)) (⟨c, d, 0, 0⟩ : Octonion R) := by
  have hcd : (⟨c, d, 0, 0⟩ : Octonion R) = (c - d) • ⟨1, 0, 0, 0⟩ + d • 1 := by
    ext <;> simp
  ext g
  rw [mem_range_specialLinearAut_iff, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    LinearEquiv.smul_def, hcd]
  simp [map_one_of_mem_automorphismGroup g.property, h.smul_left_cancel]

/-- **The long-root `SL₃` is the pointwise stabilizer of the split quadratic subalgebra
`R × R`**, over every commutative ring. -/
theorem range_specialLinearAut_eq_fixingSubgroup :
    (specialLinearAut (R := R)).range =
      fixingSubgroup (automorphismGroup R (Octonion R))
        (diagonalSubalgebra R : Set (Octonion R)) := by
  ext g
  rw [mem_fixingSubgroup_iff, mem_range_specialLinearAut_iff]
  refine ⟨fun he x hx => ?_, fun h => h _ (by simp)⟩
  -- `x = x.a • e + x.b • (1 - e)`, and `g` fixes `e` and `1`.
  rw [SetLike.mem_coe, mem_diagonalSubalgebra] at hx
  rw [Subgroup.smul_def, LinearEquiv.smul_def, eq_peirce_decomposition x]
  simp [hx, map_sub, he, map_one_of_mem_automorphismGroup g.property, mk_zero]

/-! ### The pinned involution -/

/-- The pinned involution `⟨a, b, v, w⟩ ↦ ⟨b, a, -(Q w), -(Q v)⟩`, as a linear equivalence. -/
private def graphEquiv : Octonion R ≃ₗ[R] Octonion R where
  toFun x := ⟨x.b, x.a, -((typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R) *ᵥ x.w),
    -((typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R) *ᵥ x.v)⟩
  invFun x := ⟨x.b, x.a, -((typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R) *ᵥ x.w),
    -((typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R) *ᵥ x.v)⟩
  map_add' x y := by
    ext <;> simp [mulVec_add, add_comm]
  map_smul' r x := by
    ext <;> simp [mulVec_smul]
  left_inv x := by
    ext <;> simp [mulVec_neg, mulVec_mulVec, ← GeneralLinearGroup.coe_mul]
  right_inv x := by
    ext <;> simp [mulVec_neg, mulVec_mulVec, ← GeneralLinearGroup.coe_mul]

private theorem graphEquiv_mem_automorphismGroup :
    graphEquiv ∈ automorphismGroup R (Octonion R) := by
  refine mem_automorphismGroup_iff_map_mul.2 fun x y => ?_
  ext i
  · simp [graphEquiv, coe_typeAGraphConjugator_two_mulVec, vec3_dotProduct]
    ring
  · simp [graphEquiv, coe_typeAGraphConjugator_two_mulVec, vec3_dotProduct]
    ring
  all_goals fin_cases i <;>
    simp [graphEquiv, coe_typeAGraphConjugator_two_mulVec, vec3_dotProduct, cross_apply] <;> ring

/-- **The pinned involution of `𝕆`** exchanging the two diagonal idempotents:
`⟨a, b, v, w⟩ ↦ ⟨b, a, -(Q w), -(Q v)⟩`, where `Q` is the signed reversal matrix
`TauCeti.typeAGraphConjugator 2 R`. It preserves the split quadratic subalgebra `R × R`, acting on
it by `(a, b) ↦ (b, a)`, and conjugation by it induces the pinned graph automorphism of the
long-root `SL₃` (`TauCeti.Octonion.graphAut_mul_specialLinearAut_mul_graphAut`). -/
def graphAut : automorphismGroup R (Octonion R) :=
  ⟨graphEquiv, graphEquiv_mem_automorphismGroup⟩

section graphAut

variable (x : Octonion R)

@[simp]
theorem graphAut_apply_a :
    (((graphAut : automorphismGroup R (Octonion R)) : Octonion R ≃ₗ[R] Octonion R) x).a = x.b :=
  (rfl)

@[simp]
theorem graphAut_apply_b :
    (((graphAut : automorphismGroup R (Octonion R)) : Octonion R ≃ₗ[R] Octonion R) x).b = x.a :=
  (rfl)

@[simp]
theorem graphAut_apply_v :
    (((graphAut : automorphismGroup R (Octonion R)) : Octonion R ≃ₗ[R] Octonion R) x).v =
    -((typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R) *ᵥ x.w) :=
  (rfl)

@[simp]
theorem graphAut_apply_w :
    (((graphAut : automorphismGroup R (Octonion R)) : Octonion R ≃ₗ[R] Octonion R) x).w =
    -((typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R) *ᵥ x.v) :=
  (rfl)

end graphAut

/-- The pinned involution is an involution. -/
@[simp]
theorem graphAut_mul_self : (graphAut : automorphismGroup R (Octonion R)) * graphAut = 1 := by
  ext x : 2
  ext <;> simp [mulVec_neg, mulVec_mulVec, ← GeneralLinearGroup.coe_mul]

@[simp]
theorem graphAut_inv : (graphAut : automorphismGroup R (Octonion R))⁻¹ = graphAut :=
  inv_eq_of_mul_eq_one_right graphAut_mul_self

/-- **Conjugation by the pinned involution induces the pinned graph automorphism** of the
long-root `SL₃`: `graphAut * specialLinearAut A * graphAut = specialLinearAut (θ A)`, where
`θ A = Q (A⁻¹)ᵀ Q⁻¹` is `Matrix.SpecialLinearGroup.typeAGraphAutomorphism 2 R A`. -/
theorem graphAut_mul_specialLinearAut_mul_graphAut (A : SpecialLinearGroup (Fin 3) R) :
    graphAut * specialLinearAut A * graphAut =
      specialLinearAut (SpecialLinearGroup.typeAGraphAutomorphism 2 R A) := by
  -- `Q` is symmetric.
  have hQt :
      (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R)ᵀ = typeAGraphConjugator 2 R := by
    simpa using transpose_typeAGraphConjugator (A := R) 2
  -- The adjugate of `θ A` is the matrix of `θ (A⁻¹)`, which is `Q Aᵀ Q`.
  have hadj : (SpecialLinearGroup.typeAGraphAutomorphism 2 R A : Matrix (Fin 3) (Fin 3) R).adjugate
      = (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R) * (A : Matrix (Fin 3) (Fin 3) R)ᵀ *
        typeAGraphConjugator 2 R := by
    rw [← SpecialLinearGroup.coe_inv, ← map_inv, SpecialLinearGroup.coe_typeAGraphAutomorphism,
      hQt, SpecialLinearGroup.coe_inv, adjugate_adjugate _ (by simp), A.prop, one_pow, one_smul]
  ext x : 2
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [SpecialLinearGroup.coe_typeAGraphAutomorphism, hQt, ← mulVec_mulVec, mulVec_neg]
  · simp [hadj, ← mulVec_mulVec, transpose_mul, hQt, mulVec_neg]

/-- Moving the pinned involution past the long-root `SL₃` applies the pinned graph automorphism:
`graphAut * specialLinearAut A = specialLinearAut (θ A) * graphAut`. -/
theorem graphAut_mul_specialLinearAut (A : SpecialLinearGroup (Fin 3) R) :
    graphAut * specialLinearAut A =
      specialLinearAut (SpecialLinearGroup.typeAGraphAutomorphism 2 R A) * graphAut := by
  rw [← graphAut_mul_specialLinearAut_mul_graphAut, mul_assoc, graphAut_mul_self, mul_one]

/-- **The pinned involution lies outside the long-root `SL₃`**: it exchanges the diagonal entries
`a` and `b`, which the long-root `SL₃` fixes. -/
theorem graphAut_notMem_range_specialLinearAut [Nontrivial R] :
    (graphAut : automorphismGroup R (Octonion R)) ∉ (specialLinearAut (R := R)).range := by
  rintro ⟨A, hA⟩
  have := congrArg Octonion.a
    (LinearEquiv.congr_fun (congrArg Subtype.val hA) (⟨0, 1, 0, 0⟩ : Octonion R))
  simp at this

/-! ### The setwise stabilizer -/

/-- The homomorphism `C₂ → Aut(𝕆)` sending the generator to the pinned involution. -/
private noncomputable def graphAutHom :
    Multiplicative (ZMod 2) →* automorphismGroup R (Octonion R) :=
  (zmodMonoidHomEquiv 2 _).symm ⟨graphAut, by rw [sq, graphAut_mul_self]⟩

private theorem graphAutHom_ofAdd_one :
    graphAutHom (.ofAdd 1) = (graphAut : automorphismGroup R (Octonion R)) :=
  zmodMonoidHomEquiv_symm_apply_ofAdd_one _

private theorem graphAutHom_eq_one_or (c : Multiplicative (ZMod 2)) :
    (c = 1 ∧ graphAutHom c = (1 : automorphismGroup R (Octonion R))) ∨
      (c = .ofAdd 1 ∧ graphAutHom c = (graphAut : automorphismGroup R (Octonion R))) := by
  rcases Multiplicative.eq_one_or_eq_ofAdd_one c with rfl | rfl
  · exact .inl ⟨rfl, map_one _⟩
  · exact .inr ⟨rfl, graphAutHom_ofAdd_one⟩

/-- **The homomorphism `SL₃(R) ⋊ C₂ → Aut(𝕆)`**, `(A, c) ↦ specialLinearAut A * graphAut ^ c`,
with `C₂` acting on `SL₃` by the pinned graph automorphism
(`Matrix.SpecialLinearGroup.typeAGraphAction`). Its image is the setwise stabilizer of the split
quadratic subalgebra over a ring without zero divisors
(`TauCeti.Octonion.range_specialLinearSemidirectAut_eq_stabilizer`), and it is injective over a
nontrivial ring (`TauCeti.Octonion.specialLinearSemidirectAut_injective`). -/
noncomputable def specialLinearSemidirectAut :
    SpecialLinearGroup (Fin 3) R ⋊[SpecialLinearGroup.typeAGraphAction 2 R]
      Multiplicative (ZMod 2) →* automorphismGroup R (Octonion R) :=
  SemidirectProduct.lift specialLinearAut graphAutHom fun c => by
    refine MonoidHom.ext fun A => ?_
    rcases Multiplicative.eq_one_or_eq_ofAdd_one c with rfl | rfl
    · simp
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        SpecialLinearGroup.typeAGraphAction_ofAdd_one, graphAutHom_ofAdd_one,
        ← graphAut_mul_specialLinearAut_mul_graphAut]
      rw [graphAut_inv, mul_assoc]

private theorem specialLinearSemidirectAut_apply
    (x : SpecialLinearGroup (Fin 3) R ⋊[SpecialLinearGroup.typeAGraphAction 2 R]
      Multiplicative (ZMod 2)) :
    specialLinearSemidirectAut x = specialLinearAut x.left * graphAutHom x.right :=
  (rfl)

@[simp]
theorem specialLinearSemidirectAut_inl (A : SpecialLinearGroup (Fin 3) R) :
    specialLinearSemidirectAut (.inl A) = specialLinearAut A := by
  rw [specialLinearSemidirectAut, SemidirectProduct.lift_inl]

@[simp]
theorem specialLinearSemidirectAut_inr_ofAdd_one :
    specialLinearSemidirectAut (R := R) (.inr (.ofAdd 1)) = graphAut := by
  rw [specialLinearSemidirectAut, SemidirectProduct.lift_inr, graphAutHom_ofAdd_one]

/-- `TauCeti.Octonion.specialLinearSemidirectAut` on an element `(A, 1)` of `SL₃(R) ⋊ C₂`. This is
not `@[simp]`: `simp` rewrites `⟨A, c⟩` to `inl A * inr c` (`SemidirectProduct.mk_eq_inl_mul_inr`)
and evaluates it through `specialLinearSemidirectAut_inl`. -/
theorem specialLinearSemidirectAut_mk_one (A : SpecialLinearGroup (Fin 3) R) :
    specialLinearSemidirectAut ⟨A, 1⟩ = specialLinearAut A := by
  simp

/-- `TauCeti.Octonion.specialLinearSemidirectAut` on an element `(A, σ)` of `SL₃(R) ⋊ C₂`, where
`σ` generates `C₂`. This is not `@[simp]`, for the same reason as
`TauCeti.Octonion.specialLinearSemidirectAut_mk_one`. -/
theorem specialLinearSemidirectAut_mk_ofAdd_one (A : SpecialLinearGroup (Fin 3) R) :
    specialLinearSemidirectAut ⟨A, .ofAdd 1⟩ = specialLinearAut A * graphAut := by
  simp

/-- The two diagonal idempotents `⟨1, 0, 0, 0⟩` and `1 - ⟨1, 0, 0, 0⟩` are exchanged by the pinned
involution. -/
theorem graphAut_apply_diagIdempotent :
    ((graphAut : automorphismGroup R (Octonion R)) : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩ =
      1 - ⟨1, 0, 0, 0⟩ := by
  ext <;> simp

/-- **`SL₃(R) ⋊ C₂` embeds in `Aut(𝕆)`** over every nontrivial commutative ring: the pinned
involution moves `⟨1, 0, 0, 0⟩`, which the long-root `SL₃` fixes. -/
theorem specialLinearSemidirectAut_injective [Nontrivial R] :
    Function.Injective (specialLinearSemidirectAut (R := R)) := by
  refine (injective_iff_map_eq_one _).2 fun ⟨A, c⟩ h => ?_
  have h' : specialLinearAut A * graphAutHom c = 1 :=
    (specialLinearSemidirectAut_apply _).symm.trans h
  rcases graphAutHom_eq_one_or (R := R) c with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · rw [hc, mul_one] at h'
    rw [specialLinearAut_injective (h'.trans (map_one (specialLinearAut (R := R))).symm)]
    ext <;> simp
  · -- `specialLinearAut A * graphAut` sends `⟨1, 0, 0, 0⟩` to `⟨0, 1, 0, 0⟩`.
    rw [hc] at h'
    have := congrArg Octonion.a
      (LinearEquiv.congr_fun (congrArg Subtype.val h') (⟨1, 0, 0, 0⟩ : Octonion R))
    simp [graphAut_apply_diagIdempotent] at this

/-- The pinned involution preserves the split quadratic subalgebra `R × R` setwise. -/
theorem graphAut_mem_stabilizer_diagonalSubalgebra :
    (graphAut : automorphismGroup R (Octonion R)) ∈
      MulAction.stabilizer (automorphismGroup R (Octonion R))
        (diagonalSubalgebra R : Set (Octonion R)) := by
  rw [MulAction.mem_stabilizer_iff]
  ext x
  rw [Set.mem_smul_set]
  refine ⟨?_, fun hx => ⟨(graphAut : automorphismGroup R (Octonion R)) • x, ?_, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    simp_all [Subgroup.smul_def]
  · simp_all [Subgroup.smul_def]
  · rw [smul_smul, graphAut_mul_self, one_smul]

/-- **The image of `SL₃(R) ⋊ C₂` lies in the setwise stabilizer of the split quadratic
subalgebra**, over every commutative ring: the long-root `SL₃` fixes it pointwise and the pinned
involution preserves it. Over a ring without zero divisors this is an equality
(`TauCeti.Octonion.range_specialLinearSemidirectAut_eq_stabilizer`). -/
theorem range_specialLinearSemidirectAut_le_stabilizer :
    (specialLinearSemidirectAut (R := R)).range ≤
      MulAction.stabilizer (automorphismGroup R (Octonion R))
        (diagonalSubalgebra R : Set (Octonion R)) := by
  rintro _ ⟨⟨A, c⟩, rfl⟩
  have hA : specialLinearAut A ∈ MulAction.stabilizer (automorphismGroup R (Octonion R))
      (diagonalSubalgebra R : Set (Octonion R)) := by
    have := MulAction.fixingSubgroup_le_stabilizer (automorphismGroup R (Octonion R))
      (diagonalSubalgebra R : Set (Octonion R))
    exact this (range_specialLinearAut_eq_fixingSubgroup (R := R) ▸ ⟨A, rfl⟩)
  rw [specialLinearSemidirectAut_apply]
  rcases graphAutHom_eq_one_or (R := R) c with ⟨-, hc⟩ | ⟨-, hc⟩ <;> rw [hc]
  · rwa [mul_one]
  · exact mul_mem hA graphAut_mem_stabilizer_diagonalSubalgebra

/-- An automorphism preserving the split quadratic subalgebra over a ring without zero divisors
fixes `⟨1, 0, 0, 0⟩` or sends it to `⟨0, 1, 0, 0⟩`: its image is an idempotent of `R × R`
different from `0` and `1`. -/
private theorem map_idempotent_eq_or [NoZeroDivisors R] {g : automorphismGroup R (Octonion R)}
    (hg : g ∈ MulAction.stabilizer (automorphismGroup R (Octonion R))
      (diagonalSubalgebra R : Set (Octonion R))) :
    g.val ⟨1, 0, 0, 0⟩ = ⟨1, 0, 0, 0⟩ ∨ g.val ⟨1, 0, 0, 0⟩ = 1 - ⟨1, 0, 0, 0⟩ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact .inl (Octonion.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have hmem : g • (⟨1, 0, 0, 0⟩ : Octonion R) ∈ diagonalSubalgebra R := by
    rw [MulAction.mem_stabilizer_iff] at hg
    rw [← SetLike.mem_coe, ← hg]
    exact Set.smul_mem_smul_set (by simp)
  set y := g.val ⟨1, 0, 0, 0⟩ with hy
  have hv : y.v = 0 := hmem.1
  have hw : y.w = 0 := hmem.2
  -- `y` is idempotent, so its diagonal entries are `0` or `1`.
  have hidem : y * y = y := by
    rw [hy, ← map_mul_of_mem_automorphismGroup g.property]
    congr 1
    ext <;> simp
  have ha : IsIdempotentElem y.a := by
    simpa [hv, hw, IsIdempotentElem] using congrArg Octonion.a hidem
  have hb : IsIdempotentElem y.b := by
    simpa [hv, hw, IsIdempotentElem] using congrArg Octonion.b hidem
  -- `y` is neither `0 = g 0` nor `1 = g 1`.
  have hy0 : y ≠ 0 := by
    rw [hy, ← map_zero g.val, Ne, g.val.injective.eq_iff]
    intro h
    exact one_ne_zero (by simpa using congrArg Octonion.a h : (1 : R) = 0)
  have hy1 : y ≠ 1 := by
    rw [hy, ← map_one_of_mem_automorphismGroup g.property, Ne, g.val.injective.eq_iff]
    intro h
    exact zero_ne_one (by simpa using congrArg Octonion.b h : (0 : R) = 1)
  rcases ha.eq_zero_or_one with ha | ha <;> rcases hb.eq_zero_or_one with hb | hb
  · exact absurd (Octonion.ext ha hb hv hw) hy0
  · exact .inr (Octonion.ext (by simp [ha]) (by simp [hb]) (by simp [hv]) (by simp [hw]))
  · exact .inl (Octonion.ext ha hb hv hw)
  · exact absurd (Octonion.ext ha hb hv hw) hy1

/-- **The setwise stabilizer of the split quadratic subalgebra is the image of `SL₃(R) ⋊ C₂`**
over every commutative ring without zero divisors: an automorphism preserving `R × R` either fixes
it pointwise, and then lies in the long-root `SL₃`, or exchanges its two idempotents, and then
becomes one after composing with the pinned involution. -/
theorem range_specialLinearSemidirectAut_eq_stabilizer [NoZeroDivisors R] :
    (specialLinearSemidirectAut (R := R)).range =
      MulAction.stabilizer (automorphismGroup R (Octonion R))
        (diagonalSubalgebra R : Set (Octonion R)) := by
  refine le_antisymm range_specialLinearSemidirectAut_le_stabilizer fun g hg => ?_
  rcases map_idempotent_eq_or hg with he | he
  · obtain ⟨A, hA⟩ := mem_range_specialLinearAut_iff.2 he
    exact ⟨.inl A, by rw [specialLinearSemidirectAut_inl, hA]⟩
  · -- `g * graphAut` fixes `⟨1, 0, 0, 0⟩`, since `graphAut` exchanges the two idempotents.
    have he' : (g * graphAut).val ⟨1, 0, 0, 0⟩ = ⟨1, 0, 0, 0⟩ := by
      simp [graphAut_apply_diagIdempotent, map_sub, map_one_of_mem_automorphismGroup g.property, he]
    obtain ⟨A, hA⟩ := mem_range_specialLinearAut_iff.2 he'
    refine ⟨⟨A, .ofAdd 1⟩, ?_⟩
    rw [specialLinearSemidirectAut_apply, hA, graphAutHom_ofAdd_one, mul_assoc, graphAut_mul_self,
      mul_one]

/-- **The setwise stabilizer of the split quadratic subalgebra is `SL₃ ⋊ C₂`** over every domain,
with `C₂` acting on the long-root `SL₃` by the pinned graph automorphism. -/
noncomputable def specialLinearSemidirectEquivStabilizer [IsDomain R] :
    SpecialLinearGroup (Fin 3) R ⋊[SpecialLinearGroup.typeAGraphAction 2 R]
      Multiplicative (ZMod 2) ≃*
      MulAction.stabilizer (automorphismGroup R (Octonion R))
        (diagonalSubalgebra R : Set (Octonion R)) :=
  (MonoidHom.ofInjective specialLinearSemidirectAut_injective).trans
    (MulEquiv.subgroupCongr range_specialLinearSemidirectAut_eq_stabilizer)

@[simp]
theorem coe_specialLinearSemidirectEquivStabilizer_apply [IsDomain R]
    (x : SpecialLinearGroup (Fin 3) R ⋊[SpecialLinearGroup.typeAGraphAction 2 R]
      Multiplicative (ZMod 2)) :
    (specialLinearSemidirectEquivStabilizer x : automorphismGroup R (Octonion R)) =
      specialLinearSemidirectAut x := by
  simp [specialLinearSemidirectEquivStabilizer, MonoidHom.ofInjective_apply]

/-! ### Examples -/

/-- The diagonal element `diag(2, 1/2, 1)` of `SL₃(ℚ)` fixes the split quadratic subalgebra
pointwise, while scaling by `2` does not even fix `1`. -/
example :
    let A : SpecialLinearGroup (Fin 3) ℚ :=
      ⟨diagonal ![2, 1 / 2, 1], by rw [det_diagonal, Fin.prod_univ_three]; norm_num⟩
    specialLinearAut A ∈
      fixingSubgroup (automorphismGroup ℚ (Octonion ℚ)) (diagonalSubalgebra ℚ : Set (Octonion ℚ)) ∧
    (2 : ℚ) • (1 : Octonion ℚ) ≠ 1 := by
  refine ⟨range_specialLinearAut_eq_fixingSubgroup (R := ℚ) ▸ ⟨_, rfl⟩, fun h => ?_⟩
  have := congrArg Octonion.a h
  norm_num at this

/-- The pinned involution preserves the split quadratic subalgebra setwise but does not fix it
pointwise: it exchanges the two diagonal idempotents. -/
example [Nontrivial R] :
    (graphAut : automorphismGroup R (Octonion R)) ∈
        MulAction.stabilizer (automorphismGroup R (Octonion R))
          (diagonalSubalgebra R : Set (Octonion R)) ∧
      (graphAut : automorphismGroup R (Octonion R)) ∉
        fixingSubgroup (automorphismGroup R (Octonion R))
          (diagonalSubalgebra R : Set (Octonion R)) := by
  refine ⟨graphAut_mem_stabilizer_diagonalSubalgebra, fun h => ?_⟩
  have := congrArg Octonion.a ((mem_fixingSubgroup_iff _).1 h ⟨1, 0, 0, 0⟩ (by simp))
  simp [Subgroup.smul_def] at this

end Octonion

end TauCeti
