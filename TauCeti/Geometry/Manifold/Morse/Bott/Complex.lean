/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import TauCeti.Algebra.Homology.Homotopy

/-!
# The signs of the Bott complex and its total differential

Let `f` be a Morse–Bott function whose critical components `C` have negative-normal ranks `λ_C`
and dimensions `dim C`. The Bott complex has, for each component, a chain complex of geometric
chains on `C` with coefficients in the orientation line of the negative normal bundle, placed in
total degree `chain degree + λ_C`. Its differential has two kinds of terms: the internal boundary
`(-1)^λ_C ∂` of each component, and, for each ordered pair `(C, D)`, the trajectory
correspondence `F_CD`, which sends a chain `σ` on `C` to the endpoint pushforward of the fibre
product `𝓜(C, D) ×_C σ` with the space of Bott trajectories from `C` to `D`. This file isolates
the sign calculation behind `D² = 0`, which Hutchings's account suppresses, and proves the
resulting algebraic statement.

**Dimensions.** The trajectory space `𝓜(C, D)` has dimension
`m_CD = λ_C - λ_D + dim C - 1` (`TauCeti.bottTrajectoryDim`). A broken stratum through `E` has
dimension `m_CE + m_ED - dim E = m_CD - 1`, so it is a codimension-one face
(`TauCeti.bottTrajectoryDim_add_bottTrajectoryDim_sub`). The correspondence changes the chain
degree by `d_CD = m_CD - dim C = λ_C - λ_D - 1` (`TauCeti.bottDegreeShift`,
`TauCeti.bottDegreeShift_eq_bottTrajectoryDim_sub`), hence the total degree by `-1`.

**Signs.** The correspondence is the endpoint pushforward `P_CD` twisted by the sign
`(-1)^g_CD`, with `g_CD = (λ_D + 1) m_CD` (`TauCeti.bottCorrespondenceExponent`). The boundary of
`P_CD σ` has two kinds of faces. The input-boundary face is `(-1)^d_CD P_CD (∂σ)`, and the internal
cross-terms of `D²` cancel because `(-1)^λ_D (-1)^d_CD + (-1)^λ_C = 0`
(`TauCeti.negOnePow_rank_mul_negOnePow_bottDegreeShift`), including when `λ_C = λ_D`. The broken
face through `E` carries the outward-first sign `(-1)^(a + e λ_E)` of the compactified trajectory
space, where `a = m_CE`, `b = m_ED` and `e = dim E`. Comparing `𝓜(C, E) ×_E 𝓜(E, D)` with the
trajectory-first composite `𝓜(E, D) ×_E (𝓜(C, E) ×_C σ)` exchanges two fibre product factors,
which costs the sign `(-1)^(a b + e (a + b) + e)` of exchanging the factors of a fibre product
(`Orientation.map_fiberProduct_comm`). The total broken-face exponent is
`TauCeti.bottBrokenFaceExponent`, and the parity identity

`g_CD + λ_D + a + e λ_E ≡ g_CE + g_ED + a b + e (a + b) + e + 1 (mod 2)`

(`TauCeti.bottCorrespondenceExponent_add_modEq`) says exactly that the broken terms of `D²`
cancel the composites `F_ED F_CE` (`TauCeti.negOnePow_bottCorrespondenceExponent_mul`). Both
identities hold for all integer ranks and dimensions.

**The total differential.** `TauCeti.BottChainData` records the algebraic output of the geometry:
a module `M C` with a square-zero boundary for each component of a finite set, and maps
`P_CD : M C → M D` satisfying the face relation
`∂ P_CD = (-1)^d_CD P_CD ∂ + ∑_E (-1)^s_CED P_ED P_CE`, with `s_CED` the broken-face exponent.
Its total differential `D` on `∏_C M C` has component `(-1)^λ_D ∂ + ∑_C F_CD` in `D`, so its
diagonal entry is `(-1)^λ_D ∂ + F_DD` (with `F_DD = 0` for geometric data, since `𝓜(D, D)` is
empty) and `F_CD` off it (`TauCeti.BottChainData.differential`), and `D² = 0`
(`TauCeti.BottChainData.differential_comp_differential`). Conversely, the two sign identities
can be solved for the degree-shift and broken-face signs, so a square-zero endomorphism of this
shape satisfies the face relation and defines Bott data
(`TauCeti.BottChainData.boundary_comp_pushforward_of_comp_eq_zero`,
`TauCeti.BottChainData.ofDifferential`); this is how a differential transferred to smaller chains
is recognised as a Bott differential. If each `M C` is graded so that `∂`
lowers degree by one and `P_CD` shifts it by `d_CD`, then `D` lowers the total degree
`chain degree + λ_C` by one (`TauCeti.BottChainData.differential_mem_totalDegree`), and the
total-degree pieces form a chain complex (`TauCeti.BottChainData.chainComplex`). In finite models,
where the chains on a component of dimension `d` are its homology `Fin (d + 1) → R`, the grading is
by coordinates (`TauCeti.coordinateGrading`,
`TauCeti.BottChainData.mem_totalDegree_coordinateGrading_iff`). A linear equivalence of the chains
that preserves the total degree and intertwines two Bott differentials is an isomorphism of their
Bott chain complexes (`TauCeti.BottChainData.chainComplexIsoOfLinearEquiv`). More generally, a
linear map of the chains that preserves the total degree and intertwines two Bott differentials is
a chain map of Bott chain complexes (`TauCeti.BottChainData.chainComplexHom`), and a map of chains
raising the total degree by one is a homotopy between two such chain maps whenever their
difference is `D' h + h D` (`TauCeti.BottChainData.chainComplexHomotopy`).

**Orientations.** The chains on `C` have coefficients in the orientation line of its negative
normal bundle, so reversing that orientation negates them. Reversing the orientations of the
components with `ε C = -1`, for signs `ε : ι → ℤˣ`, keeps the boundaries and multiplies `P_CD` by
`ε C ε D` (`TauCeti.BottChainData.reorient`). Negating the chains on those components intertwines
the two Bott differentials (`TauCeti.BottChainData.differential_reorient_apply`) and is an
isomorphism of Bott chain complexes (`TauCeti.BottChainData.chainComplexReorientIso`).

## Main definitions

* `TauCeti.bottTrajectoryDim`, `TauCeti.bottDegreeShift`: the dimension `m_CD` of the trajectory
  space and the chain-degree shift `d_CD` of the correspondence.
* `TauCeti.bottCorrespondenceExponent`, `TauCeti.bottBrokenFaceExponent`: the exponents `g_CD` and
  `s_CED` of the correspondence sign and of the broken-face sign.
* `TauCeti.BottChainData`: components with square-zero boundaries and pushforwards satisfying the
  face relation.
* `TauCeti.BottChainData.correspondence`, `TauCeti.BottChainData.differential`: the signed
  correspondences and the total differential.
* `TauCeti.BottChainData.totalDegree`, `TauCeti.BottChainData.chainComplex`: the total-degree
  pieces and the Bott chain complex.
* `TauCeti.BottChainData.chainComplexIsoOfLinearEquiv`: the isomorphism of Bott chain complexes
  given by a change of chains that preserves the total degree and intertwines the differentials.
* `TauCeti.BottChainData.chainComplexHom`, `TauCeti.BottChainData.chainComplexHomotopy`: the
  chain map of Bott chain complexes given by a map of chains that preserves the total degree and
  intertwines the differentials, and the homotopy given by a map of chains of degree one.
* `TauCeti.coordinateGrading`: the grading of `Fin (d + 1) → R` by coordinates, and
  `TauCeti.coordinateGradingEquiv`: its piece of degree `i` is `R`, by the coordinate `i`.
* `TauCeti.sphereCellGrading`: the grading of the cellular chains `V × E` of a sphere `Sᵈ`,
  vertices in degree `0` and top cells in degree `d`; for `d = 1`, that of a circle, vertices in
  degree `0` and edges in degree `1`.
* `TauCeti.BottChainData.ofBoundary`: components without trajectories between them, as for a
  constant function, whose Bott differential is the internal boundary
  (`TauCeti.BottChainData.differential_ofBoundary_apply`). More generally the Bott differential is
  the internal boundary on a component into which every pushforward vanishes, and the boundary
  itself when moreover its negative-normal rank is even
  (`TauCeti.BottChainData.differential_apply_of_forall_pushforward_eq_zero_of_even`).
* `TauCeti.BottChainData.ofDifferential`: the Bott data of a square-zero endomorphism of
  `∏_C M C` of the shape of a Bott differential, whose Bott differential it is
  (`TauCeti.BottChainData.differential_ofDifferential`).
* `TauCeti.BottChainData.reorient`: the Bott data after reversing some negative-normal
  orientations.

## Main results

* `TauCeti.negOnePow_rank_mul_negOnePow_bottDegreeShift`: the cross-term coefficient vanishes.
* `TauCeti.bottCorrespondenceExponent_add_modEq`: the broken-face parity identity.
* `TauCeti.negOnePow_rank_mul_negOnePow_rank`,
  `TauCeti.negOnePow_rank_mul_negOnePow_bottCorrespondenceExponent_mul`: the two sign identities
  solved for the degree-shift and broken-face signs.
* `TauCeti.BottChainData.boundary_comp_correspondence_add_eq_zero`: the component identity of
  `D² = 0`.
* `TauCeti.BottChainData.differential_comp_differential`: `D² = 0`.
* `TauCeti.BottChainData.boundary_comp_pushforward_of_comp_eq_zero`: conversely, a square-zero
  endomorphism of the shape of a Bott differential satisfies the face relation.
* `TauCeti.BottChainData.differential_mem_totalDegree`: `D` has total degree `-1`.
* `TauCeti.BottChainData.differential_reorient_apply`,
  `TauCeti.BottChainData.chainComplexReorientIso`: the Bott complex does not depend on the
  negative-normal orientations.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4, Lemma 6.2 (the Morse–Bott complex of geometric
  chains), and §6.2.5, Theorem 6.5 (its homology).
-/

public section

open CategoryTheory

namespace TauCeti

variable {ι : Type*}

/-! ### Dimensions and signs -/

section Signs

variable (rank dim : ι → ℕ)

/-- **The dimension of the space of Bott trajectories** from the critical component `C` to the
critical component `D`, `m_CD = λ_C - λ_D + dim C - 1`, for negative-normal ranks `λ = rank`
and component dimensions `dim`. -/
def bottTrajectoryDim (C D : ι) : ℤ := rank C - rank D + dim C - 1

theorem bottTrajectoryDim_def (C D : ι) :
    bottTrajectoryDim rank dim C D = rank C - rank D + dim C - 1 :=
  (rfl)

/-- **The chain-degree shift of the Bott correspondence** from `C` to `D`,
`d_CD = λ_C - λ_D - 1`: the fibre product `𝓜(C, D) ×_C σ` of a chain `σ` on `C` has dimension
`dim σ + d_CD`. -/
def bottDegreeShift (C D : ι) : ℤ := rank C - rank D - 1

theorem bottDegreeShift_def (C D : ι) : bottDegreeShift rank C D = rank C - rank D - 1 :=
  (rfl)

/-- **The exponent of the sign of the Bott correspondence** from `C` to `D`,
`g_CD = (λ_D + 1) m_CD`: the signed correspondence is `(-1)^g_CD` times the endpoint pushforward
of the trajectory-first fibre product. -/
def bottCorrespondenceExponent (C D : ι) : ℤ := (rank D + 1) * bottTrajectoryDim rank dim C D

theorem bottCorrespondenceExponent_def (C D : ι) :
    bottCorrespondenceExponent rank dim C D = (rank D + 1) * bottTrajectoryDim rank dim C D :=
  (rfl)

/-- **The exponent of the sign of the broken face** through `E` of the correspondence from `C` to
`D`, `a + e λ_E + a b + e (a + b) + e`, with `a = m_CE`, `b = m_ED` and `e = dim E`. It is the
outward-first sign `a + e λ_E` of the face `𝓜(C, E) ×_E 𝓜(E, D)` of the compactified trajectory
space, plus the sign `a b + e (a + b) + e` of exchanging the two trajectory factors. -/
def bottBrokenFaceExponent (C E D : ι) : ℤ :=
  bottTrajectoryDim rank dim C E + dim E * rank E +
    bottTrajectoryDim rank dim C E * bottTrajectoryDim rank dim E D +
    dim E * (bottTrajectoryDim rank dim C E + bottTrajectoryDim rank dim E D) + dim E

theorem bottBrokenFaceExponent_def (C E D : ι) :
    bottBrokenFaceExponent rank dim C E D =
      bottTrajectoryDim rank dim C E + dim E * rank E +
        bottTrajectoryDim rank dim C E * bottTrajectoryDim rank dim E D +
        dim E * (bottTrajectoryDim rank dim C E + bottTrajectoryDim rank dim E D) + dim E :=
  (rfl)

/-- A broken stratum through `E` of the Bott trajectories from `C` to `D` has codimension one:
`m_CE + m_ED - dim E = m_CD - 1`. -/
theorem bottTrajectoryDim_add_bottTrajectoryDim_sub (C E D : ι) :
    bottTrajectoryDim rank dim C E + bottTrajectoryDim rank dim E D - dim E =
      bottTrajectoryDim rank dim C D - 1 := by
  simp only [bottTrajectoryDim]
  ring

/-- The chain-degree shift of the correspondence is the dimension of the trajectory space minus
that of its source component, `d_CD = m_CD - dim C`. -/
theorem bottDegreeShift_eq_bottTrajectoryDim_sub (C D : ι) :
    bottDegreeShift rank C D = bottTrajectoryDim rank dim C D - dim C := by
  simp only [bottDegreeShift, bottTrajectoryDim]
  ring

/-- The chain-degree shifts of two consecutive correspondences add up to that of the direct one,
less the codimension of the broken face: `d_CE + d_ED + 1 = d_CD`. -/
theorem bottDegreeShift_add_bottDegreeShift (C E D : ι) :
    bottDegreeShift rank C E + bottDegreeShift rank E D + 1 = bottDegreeShift rank C D := by
  simp only [bottDegreeShift]
  ring

/-- **The cross-term coefficient of the Bott differential vanishes**:
`(-1)^λ_D (-1)^d_CD + (-1)^λ_C = 0`, including when `λ_C = λ_D`. -/
theorem negOnePow_rank_mul_negOnePow_bottDegreeShift (C D : ι) :
    (rank D : ℤ).negOnePow * (bottDegreeShift rank C D).negOnePow = -(rank C : ℤ).negOnePow := by
  rw [← Int.negOnePow_add,
    show (rank D : ℤ) + bottDegreeShift rank C D = rank C - 1 by rw [bottDegreeShift]; ring,
    Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]

/-- The polynomial identity behind the broken-face parity, on `ZMod 2`. -/
private theorem broken_face_parity :
    ∀ lC lE lD c e : ZMod 2,
      (lD + 1) * (lC - lD + c - 1) + lD + (lC - lE + c - 1) + e * lE =
        (lE + 1) * (lC - lE + c - 1) + (lD + 1) * (lE - lD + e - 1) +
          (lC - lE + c - 1) * (lE - lD + e - 1) +
          e * ((lC - lE + c - 1) + (lE - lD + e - 1)) + e + 1 := by
  decide

/-- **The broken-face parity identity of the Bott complex**: with `a = m_CE`, `b = m_ED` and
`e = dim E`,
`g_CD + λ_D + a + e λ_E ≡ g_CE + g_ED + a b + e (a + b) + e + 1 (mod 2)`.
It compares the outward-first sign of the broken face through `E` with the exchange of the two
trajectory factors, and makes the broken terms of `D²` cancel the composites `F_ED F_CE`. -/
theorem bottCorrespondenceExponent_add_modEq (C E D : ι) :
    bottCorrespondenceExponent rank dim C D + rank D + bottTrajectoryDim rank dim C E +
        dim E * rank E ≡
      bottCorrespondenceExponent rank dim C E + bottCorrespondenceExponent rank dim E D +
          bottTrajectoryDim rank dim C E * bottTrajectoryDim rank dim E D +
          dim E * (bottTrajectoryDim rank dim C E + bottTrajectoryDim rank dim E D) + dim E + 1
        [ZMOD 2] := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 2).1 ?_
  simp only [bottCorrespondenceExponent, bottTrajectoryDim]
  push_cast
  exact broken_face_parity _ _ _ _ _

/-- **The broken terms of `D²` cancel**, in the form of signs:
`(-1)^g_CD (-1)^λ_D (-1)^s_CED = -(-1)^g_CE (-1)^g_ED`. -/
theorem negOnePow_bottCorrespondenceExponent_mul (C E D : ι) :
    (bottCorrespondenceExponent rank dim C D).negOnePow * (rank D : ℤ).negOnePow *
        (bottBrokenFaceExponent rank dim C E D).negOnePow =
      -((bottCorrespondenceExponent rank dim C E).negOnePow *
        (bottCorrespondenceExponent rank dim E D).negOnePow) := by
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_succ,
    Int.negOnePow_eq_iff]
  -- the exponents differ from the two sides of the parity identity by an even number
  set a := bottTrajectoryDim rank dim C E
  set b := bottTrajectoryDim rank dim E D
  have h := (even_iff_two_dvd.2 (bottCorrespondenceExponent_add_modEq rank dim C E D).symm.dvd).add
    (even_two_mul (a * b + dim E * (a + b) + dim E))
  convert h using 1
  simp only [bottBrokenFaceExponent]
  ring

/-- The cross-term coefficient identity solved for the degree-shift sign:
`(-1)^λ_D (-1)^λ_C = -(-1)^d_CD`. -/
theorem negOnePow_rank_mul_negOnePow_rank (C D : ι) :
    (rank D : ℤ).negOnePow * (rank C : ℤ).negOnePow = -(bottDegreeShift rank C D).negOnePow := by
  -- every unit of `ℤ` is its own inverse, so writing products as quotients lets `simp` cancel
  rw [← neg_eq_iff_eq_neg.2 (negOnePow_rank_mul_negOnePow_bottDegreeShift rank C D)]
  simp [← Int.units_div_eq_mul]

/-- The broken-face identity solved for the broken-face sign:
`(-1)^λ_D (-1)^g_CD (-1)^g_CE (-1)^g_ED = -(-1)^s_CED`. -/
theorem negOnePow_rank_mul_negOnePow_bottCorrespondenceExponent_mul (C E D : ι) :
    (rank D : ℤ).negOnePow * (bottCorrespondenceExponent rank dim C D).negOnePow *
        ((bottCorrespondenceExponent rank dim C E).negOnePow *
          (bottCorrespondenceExponent rank dim E D).negOnePow) =
      -(bottBrokenFaceExponent rank dim C E D).negOnePow := by
  -- every unit of `ℤ` is its own inverse, so writing products as quotients lets `simp` cancel
  rw [← neg_eq_iff_eq_neg.2 (negOnePow_bottCorrespondenceExponent_mul rank dim C E D)]
  simp [mul_comm, ← Int.units_div_eq_mul]

/-- The chain-degree shift of a correspondence between components whose negative-normal ranks
differ by one vanishes. -/
theorem bottDegreeShift_eq_zero_of_eq_add_one {C D : ι} (h : rank C = rank D + 1) :
    bottDegreeShift rank C D = 0 := by
  rw [bottDegreeShift_def, h]
  push_cast
  ring

/-- Between components whose negative-normal ranks differ by one, the trajectory space has the
dimension of its source component, so the correspondence exponent is `g_CD = (λ_D + 1) dim C`. -/
theorem bottCorrespondenceExponent_of_eq_add_one {C D : ι} (h : rank C = rank D + 1) :
    bottCorrespondenceExponent rank dim C D = (rank D + 1) * dim C := by
  rw [bottCorrespondenceExponent_def, bottTrajectoryDim_def, h]
  push_cast
  ring

/-- **The broken-face sign at a single rank drop.** If the negative-normal rank drops by one from
`C` to `E` and the two components have the same dimension `e`, the sign of the broken face
through `E` is `(-1)^(e λ_C)`, whatever the target `D`. -/
theorem negOnePow_bottBrokenFaceExponent_of_eq_add_one {C E D : ι} (hrank : rank C = rank E + 1)
    (hdim : dim C = dim E) :
    (bottBrokenFaceExponent rank dim C E D).negOnePow = ((dim E : ℤ) * rank C).negOnePow := by
  have ha : bottTrajectoryDim rank dim C E = dim E := by
    rw [bottTrajectoryDim_def, hrank, hdim]
    push_cast
    ring
  rw [Int.negOnePow_eq_iff, bottBrokenFaceExponent_def, ha, hrank]
  -- the difference is `e (e + 1) + 2 e b`, with `b = m_ED`
  convert (Int.even_mul_succ_self (dim E : ℤ)).add
    (even_two_mul ((dim E : ℤ) * bottTrajectoryDim rank dim E D)) using 1
  push_cast
  ring

end Signs

/-! ### The coordinate grading -/

section CoordinateGrading

variable (R : Type*) [Semiring R]

/-- **The grading of `Fin (d + 1) → R` by coordinates**: the elements of degree `j` are those
supported on the coordinate `j`. It grades the chains of finite Bott models whose chains on a
component are its homology, free of rank one in each degree `0, …, d`. -/
def coordinateGrading (d : ℕ) (j : ℤ) : Submodule R (Fin (d + 1) → R) :=
  Submodule.pi {i | (i : ℤ) ≠ j} fun _ ↦ ⊥

variable {R}

/-- An element of `Fin (d + 1) → R` has degree `j` exactly when it vanishes off the coordinate
`j`. -/
@[simp]
theorem mem_coordinateGrading_iff {d : ℕ} {j : ℤ} {x : Fin (d + 1) → R} :
    x ∈ coordinateGrading R d j ↔ ∀ i : Fin (d + 1), (i : ℤ) ≠ j → x i = 0 := by
  simp [coordinateGrading]

/-- The map moving the coordinate `a` to the coordinate `b` shifts the coordinate grading by
`b - a`. -/
theorem single_comp_proj_mem_coordinateGrading {d e : ℕ} {j : ℤ} (a : Fin (d + 1))
    (b : Fin (e + 1)) {x : Fin (d + 1) → R} (hx : x ∈ coordinateGrading R d j) :
    (LinearMap.single R (fun _ ↦ R) b ∘ₗ LinearMap.proj a) x ∈
      coordinateGrading R e (j + (b - a)) := by
  rw [mem_coordinateGrading_iff] at hx ⊢
  intro i hi
  by_cases ha : (a : ℤ) = j
  · have : i ≠ b := fun h ↦ hi (by rw [h]; omega)
    simp [this]
  · simp [hx a ha]

/-- **The piece of degree `j` of the coordinate grading is `R`.** For `j = i`, the elements of
`Fin (d + 1) → R` of degree `j` are the multiples of the coordinate `i`, and the coefficient of that
coordinate is a linear isomorphism onto `R`. -/
def coordinateGradingEquiv {d : ℕ} (i : Fin (d + 1)) {j : ℤ} (h : (i : ℤ) = j) :
    coordinateGrading R d j ≃ₗ[R] R where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨Pi.single i r, mem_coordinateGrading_iff.2 fun k hk ↦
    Pi.single_eq_of_ne (M := fun _ ↦ R) (fun hki : k = i ↦ hk (hki ▸ h)) r⟩
  left_inv x := Subtype.ext (funext fun k ↦ by
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk, mem_coordinateGrading_iff.1 x.property k fun hkj ↦ hk (Fin.ext (by omega))])
  right_inv r := by simp

@[simp]
theorem coordinateGradingEquiv_apply {d : ℕ} (i : Fin (d + 1)) {j : ℤ} (h : (i : ℤ) = j)
    (x : coordinateGrading R d j) : coordinateGradingEquiv i h x = x.val i :=
  (rfl)

@[simp]
theorem coordinateGradingEquiv_symm_apply_coe {d : ℕ} (i : Fin (d + 1)) {j : ℤ} (h : (i : ℤ) = j)
    (r : R) : ((coordinateGradingEquiv i h).symm r).val = Pi.single i r :=
  (rfl)

end CoordinateGrading

/-! ### The cellular grading of a sphere -/

section SphereCellGrading

variable (R : Type*) [Semiring R] (V E : Type*) [AddCommMonoid V] [Module R V] [AddCommMonoid E]
  [Module R E]

/-- **The grading of the cellular chains of the sphere `Sᵈ`**: in `V × E`, the first factor, the
coefficients of the vertices, has degree `0`, and the second, the coefficients of the `d`-cells, has
degree `d`. For `d = 1` this is the grading of the cellular chains of a circle, vertices in degree
`0` and edges in degree `1`. For the cell structure with one vertex and one `d`-cell and `d ≥ 2`,
the cellular boundary with trivial coefficients vanishes, so these chains are also the homology
of `Sᵈ`. -/
def sphereCellGrading (d j : ℤ) : Submodule R (V × E) :=
  (if j = 0 then ⊤ else ⊥ : Submodule R V).prod (if j = d then ⊤ else ⊥)

variable {R V E}

/-- A cellular chain of the sphere `Sᵈ` has degree `j` exactly when its vertex coefficients vanish
unless `j = 0`, and its top-cell coefficients vanish unless `j = d`. -/
theorem mem_sphereCellGrading_iff {d j : ℤ} {x : V × E} :
    x ∈ sphereCellGrading R V E d j ↔ (j ≠ 0 → x.1 = 0) ∧ (j ≠ d → x.2 = 0) := by
  rw [sphereCellGrading, Submodule.mem_prod]
  split_ifs <;> simp_all

/-- The cellular chains of the sphere `Sᵈ` vanish in degrees other than `0` and `d`. -/
theorem sphereCellGrading_eq_bot {d j : ℤ} (h₀ : j ≠ 0) (hd : j ≠ d) :
    sphereCellGrading R V E d j = ⊥ := by
  simp [sphereCellGrading, h₀, hd]

/-- **A graded map between cellular chains of spheres vanishes when it cannot reach a cell.** If a
linear map from the chains of `Sᵈ` to those of `Sᵈ'` shifts the degree by `s`, and neither the
vertex, in degree `s`, nor the top cell, in degree `d + s`, lands in the degree `0` or `d'` of a
cell of `Sᵈ'`, then the map is zero. -/
theorem eq_zero_of_map_mem_sphereCellGrading {V' E' : Type*} [AddCommMonoid V'] [Module R V']
    [AddCommMonoid E'] [Module R E'] {f : V × E →ₗ[R] V' × E'} {d d' s : ℤ}
    (hf : ∀ j, ∀ x ∈ sphereCellGrading R V E d j, f x ∈ sphereCellGrading R V' E' d' (j + s))
    (h₀ : s ≠ 0) (h₀' : s ≠ d') (hd : d + s ≠ 0) (hd' : d + s ≠ d') : f = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  have hv := hf 0 (x.1, 0) (mem_sphereCellGrading_iff.2 (by simp))
  have ht := hf d (0, x.2) (mem_sphereCellGrading_iff.2 (by simp))
  rw [zero_add, sphereCellGrading_eq_bot h₀ h₀', Submodule.mem_bot] at hv
  rw [sphereCellGrading_eq_bot hd hd', Submodule.mem_bot] at ht
  rw [show x = (x.1, 0) + (0, x.2) by simp, map_add, hv, ht, add_zero, LinearMap.zero_apply]

end SphereCellGrading

/-! ### The total differential -/

/-- **The algebraic data of a Bott complex** over the finite set `ι` of critical components. Each
component `C` has a negative-normal rank `rank C`, a dimension `dim C` and a module `M C` of chains
with a square-zero boundary. For each ordered pair `(C, D)` the pushforward `P_CD` along the
Bott trajectories from `C` to `D` satisfies the face relation of the compactified trajectory
spaces: the boundary of `P_CD σ` consists of the input-boundary face `(-1)^d_CD P_CD (∂σ)` and the
broken faces `(-1)^s_CED P_ED P_CE σ` through the components `E`. The sum runs over all
components, including `E = C` and `E = D`; for geometric data the self-pushforwards `P_CC` vanish,
so only the intermediate components contribute. -/
@[ext]
structure BottChainData (R : Type*) [Semiring R] (ι : Type*) [Fintype ι] (M : ι → Type*)
    [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)] where
  /-- The negative-normal rank `λ_C` of each critical component. -/
  rank : ι → ℕ
  /-- The dimension of each critical component. -/
  dim : ι → ℕ
  /-- The boundary of the chains on each critical component. -/
  boundary : ∀ C, M C →ₗ[R] M C
  boundary_comp_boundary : ∀ C, boundary C ∘ₗ boundary C = 0
  /-- The endpoint pushforward along the Bott trajectories from `C` to `D`. -/
  pushforward : ∀ C D, M C →ₗ[R] M D
  boundary_comp_pushforward : ∀ C D, boundary D ∘ₗ pushforward C D =
    (bottDegreeShift rank C D).negOnePow • (pushforward C D ∘ₗ boundary C) +
      ∑ E, (bottBrokenFaceExponent rank dim C E D).negOnePow •
        (pushforward E D ∘ₗ pushforward C E)

namespace BottChainData

variable {R : Type*} [Semiring R] [Fintype ι] {M : ι → Type*} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] (B : BottChainData R ι M)

/-- **The signed Bott correspondence** `F_CD = (-1)^g_CD P_CD` from `C` to `D`. -/
def correspondence (C D : ι) : M C →ₗ[R] M D :=
  (bottCorrespondenceExponent B.rank B.dim C D).negOnePow • B.pushforward C D

theorem correspondence_def (C D : ι) :
    B.correspondence C D =
      (bottCorrespondenceExponent B.rank B.dim C D).negOnePow • B.pushforward C D :=
  (rfl)

theorem correspondence_apply (C D : ι) (x : M C) :
    B.correspondence C D x =
      (bottCorrespondenceExponent B.rank B.dim C D).negOnePow • B.pushforward C D x := by
  rw [correspondence, LinearMap.smul_apply]

/-- **The total differential of the Bott complex** on `∏_C M C`: its component in `D` is
`(-1)^λ_D ∂` applied to the `D`-component plus the correspondences `F_CD` applied to the
`C`-components. -/
def differential : (∀ C, M C) →ₗ[R] (∀ C, M C) :=
  LinearMap.pi fun D ↦ (B.rank D : ℤ).negOnePow • (B.boundary D ∘ₗ LinearMap.proj D) +
    ∑ C, B.correspondence C D ∘ₗ LinearMap.proj C

@[simp]
theorem differential_apply (x : ∀ C, M C) (D : ι) :
    B.differential x D =
      (B.rank D : ℤ).negOnePow • B.boundary D (x D) + ∑ C, B.correspondence C D (x C) := by
  simp [differential, LinearMap.sum_apply]

/-- **The component identity of `D² = 0`**: for every ordered pair of components,
`(-1)^λ_D ∂ F_CD + (-1)^λ_C F_CD ∂ + ∑_E F_ED F_CE = 0`. -/
theorem boundary_comp_correspondence_add_eq_zero (C D : ι) :
    (B.rank D : ℤ).negOnePow • (B.boundary D ∘ₗ B.correspondence C D) +
        (B.rank C : ℤ).negOnePow • (B.correspondence C D ∘ₗ B.boundary C) +
      ∑ E, B.correspondence E D ∘ₗ B.correspondence C E = 0 := by
  simp only [correspondence, LinearMap.comp_smul, LinearMap.smul_comp, B.boundary_comp_pushforward,
    smul_add, Finset.smul_sum, smul_smul]
  have hX : (B.rank D : ℤ).negOnePow * ((bottCorrespondenceExponent B.rank B.dim C D).negOnePow *
      (bottDegreeShift B.rank C D).negOnePow) =
        -((B.rank C : ℤ).negOnePow * (bottCorrespondenceExponent B.rank B.dim C D).negOnePow) := by
    rw [← mul_assoc, mul_right_comm, negOnePow_rank_mul_negOnePow_bottDegreeShift, neg_mul]
  have hY : ∀ E, (B.rank D : ℤ).negOnePow *
      ((bottCorrespondenceExponent B.rank B.dim C D).negOnePow *
        (bottBrokenFaceExponent B.rank B.dim C E D).negOnePow) =
      -((bottCorrespondenceExponent B.rank B.dim C E).negOnePow *
        (bottCorrespondenceExponent B.rank B.dim E D).negOnePow) := fun E ↦ by
    rw [← mul_assoc, mul_comm (B.rank D : ℤ).negOnePow, negOnePow_bottCorrespondenceExponent_mul]
  simp only [hX, hY, Units.neg_smul, Finset.sum_neg_distrib]
  abel

/-- The component identity of `D² = 0`, applied to a chain `x` on `C`. -/
theorem boundary_comp_correspondence_add_eq_zero_apply (C D : ι) (x : M C) :
    (B.rank D : ℤ).negOnePow • B.boundary D (B.correspondence C D x) +
        (B.rank C : ℤ).negOnePow • B.correspondence C D (B.boundary C x) +
      ∑ E, B.correspondence E D (B.correspondence C E x) = 0 := by
  simpa [LinearMap.sum_apply] using
    LinearMap.congr_fun (B.boundary_comp_correspondence_add_eq_zero C D) x

/-- **The Bott differential squares to zero.** -/
theorem differential_comp_differential : B.differential ∘ₗ B.differential = 0 := by
  ext x : 1
  funext D
  have hsq : B.boundary D (B.boundary D (x D)) = 0 :=
    LinearMap.congr_fun (B.boundary_comp_boundary D) (x D)
  -- sum the component identity over the components `C` carrying the chains `x C`
  have h := Finset.sum_eq_zero (s := Finset.univ) fun C _ ↦
    B.boundary_comp_correspondence_add_eq_zero_apply C D (x C)
  -- exchange the double sum to `∑_E ∑_C F_ED F_CE x_C`, the order in which `D (D x)` produces it
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun C E ↦ B.correspondence E D (B.correspondence C E (x C)))] at h
  simp only [Units.smul_def] at h
  simp only [LinearMap.comp_apply, differential_apply, Units.smul_def, map_add, map_zsmul, map_sum,
    hsq, smul_zero, zero_add, Finset.smul_sum, Finset.sum_add_distrib, LinearMap.zero_apply,
    Pi.zero_apply]
  rw [← h]
  abel

/-- The differential applied twice vanishes. -/
@[simp]
theorem differential_differential (x : ∀ C, M C) : B.differential (B.differential x) = 0 :=
  LinearMap.congr_fun B.differential_comp_differential x


/-! ### The total degree -/

section Grading

variable {R : Type*} [Ring R] {M : ι → Type*} [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)]
  (B : BottChainData R ι M) (S : ∀ C, ℤ → Submodule R (M C))

/-- **The total-degree pieces of the Bott complex**: the elements of `∏_C M C` whose `C`-component
has chain degree `k - λ_C` for the gradings `S C` of the chains on the components. -/
def totalDegree (k : ℤ) : Submodule R (∀ C, M C) :=
  Submodule.pi Set.univ fun C ↦ S C (k - B.rank C)

@[simp]
theorem mem_totalDegree_iff {k : ℤ} {x : ∀ C, M C} :
    x ∈ B.totalDegree S k ↔ ∀ C, x C ∈ S C (k - B.rank C) := by
  simp [totalDegree]

/-- For Bott data whose chains on `C` are `Fin (d C + 1) → R`, graded by coordinates, a chain has
total degree `k` exactly when its coordinate `i` on `C` vanishes unless `i = k - λ_C`. -/
theorem mem_totalDegree_coordinateGrading_iff {d : ι → ℕ}
    {B : BottChainData R ι fun C ↦ Fin (d C + 1) → R} {k : ℤ} {x : ∀ C, Fin (d C + 1) → R} :
    x ∈ B.totalDegree (fun C ↦ coordinateGrading R (d C)) k ↔
      ∀ C (i : Fin (d C + 1)), (i : ℤ) ≠ k - B.rank C → x C i = 0 := by
  simp only [mem_totalDegree_iff, mem_coordinateGrading_iff]

/-- For Bott data graded by coordinates, a chain of total degree `k` vanishes when no coordinate
`i` on any component `C` has chain degree `k - λ_C`. -/
theorem eq_zero_of_mem_totalDegree_coordinateGrading {d : ι → ℕ}
    {B : BottChainData R ι fun C ↦ Fin (d C + 1) → R} {k : ℤ} {x : ∀ C, Fin (d C + 1) → R}
    (hx : x ∈ B.totalDegree (fun C ↦ coordinateGrading R (d C)) k)
    (h : ∀ C (i : Fin (d C + 1)), (i : ℤ) ≠ k - B.rank C) : x = 0 :=
  funext fun C ↦ funext fun i ↦ mem_totalDegree_coordinateGrading_iff.1 hx C i (h C i)

/-- For Bott data graded by coordinates, every chain of negative total degree vanishes. -/
theorem eq_zero_of_mem_totalDegree_coordinateGrading_of_neg {d : ι → ℕ}
    {B : BottChainData R ι fun C ↦ Fin (d C + 1) → R} {k : ℤ} {x : ∀ C, Fin (d C + 1) → R}
    (hx : x ∈ B.totalDegree (fun C ↦ coordinateGrading R (d C)) k) (hk : k < 0) : x = 0 :=
  eq_zero_of_mem_totalDegree_coordinateGrading hx fun _ _ ↦ by omega

variable {S}

/-- **The Bott differential has total degree `-1`**: if the boundary of each component lowers the
chain degree by one and the pushforward from `C` to `D` shifts it by `d_CD = λ_C - λ_D - 1`,
then the differential lowers the total degree `chain degree + λ_C` by one. -/
theorem differential_mem_totalDegree
    (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
    (hpushforward : ∀ C D j, ∀ x ∈ S C j,
      B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
    {k : ℤ} {x : ∀ C, M C} (hx : x ∈ B.totalDegree S k) :
    B.differential x ∈ B.totalDegree S (k - 1) := by
  rw [mem_totalDegree_iff] at hx ⊢
  intro D
  rw [differential_apply, Units.smul_def]
  refine add_mem (zsmul_mem ?_ _) (sum_mem fun C _ ↦ ?_)
  · convert hboundary D _ _ (hx D) using 2
    ring
  · rw [correspondence_apply, Units.smul_def]
    refine zsmul_mem ?_ _
    convert hpushforward C D _ _ (hx C) using 2
    simp only [bottDegreeShift]
    ring

/-- **The Bott chain complex**: the total-degree pieces of `∏_C M C` with the restrictions of the
Bott differential, for gradings of the components in which the boundary lowers the chain degree
by one and the pushforward from `C` to `D` shifts it by `d_CD`. -/
@[expose] noncomputable def chainComplex
    (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
    (hpushforward : ∀ C D j, ∀ x ∈ S C j,
      B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D)) :
    ChainComplex (ModuleCat R) ℤ :=
  ChainComplex.of (fun k ↦ ModuleCat.of R (B.totalDegree S k))
    (fun k ↦ ModuleCat.ofHom (B.differential.restrict fun _ hx ↦ by
      simpa using B.differential_mem_totalDegree hboundary hpushforward hx))
    (fun k ↦ by
      ext x : 2
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply]
      refine Subtype.ext ?_
      rw [LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply, B.differential_differential,
        Submodule.coe_zero])

/-- The differential of the Bott chain complex from total degree `k + 1` to total degree `k` is
the Bott differential. -/
@[simp]
theorem chainComplex_d_apply
    (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
    (hpushforward : ∀ C D j, ∀ x ∈ S C j,
      B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
    (k : ℤ) (x : B.totalDegree S (k + 1)) :
    (((B.chainComplex hboundary hpushforward).d (k + 1) k).hom x : B.totalDegree S k).val =
      B.differential x.val := by
  simp only [chainComplex, ChainComplex.of_d, ModuleCat.hom_ofHom]
  exact LinearMap.coe_restrict_apply _ _

/-- The differential of the Bott chain complex from total degree `i` to total degree `j`, for
`i = j + 1`, is the Bott differential. -/
theorem chainComplex_d_apply_of_eq_add_one
    (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
    (hpushforward : ∀ C D j, ∀ x ∈ S C j,
      B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
    {i j : ℤ} (hij : i = j + 1) (x : B.totalDegree S i) :
    (((B.chainComplex hboundary hpushforward).d i j).hom x : B.totalDegree S j).val =
      B.differential x.val := by
  subst hij
  exact B.chainComplex_d_apply hboundary hpushforward j x

/-- A chain of total degree `i = j + 1` lies in the kernel of the differential of the Bott chain
complex to total degree `j` exactly when its Bott differential vanishes. -/
theorem mem_ker_chainComplex_d_iff
    (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
    (hpushforward : ∀ C D j, ∀ x ∈ S C j,
      B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
    {i j : ℤ} (hij : i = j + 1) (x : (B.chainComplex hboundary hpushforward).X i) :
    x ∈ LinearMap.ker ((B.chainComplex hboundary hpushforward).d i j).hom ↔
      B.differential (x : B.totalDegree S i).val = 0 := by
  rw [LinearMap.mem_ker, ← B.chainComplex_d_apply_of_eq_add_one hboundary hpushforward hij x]
  exact Subtype.ext_iff

/-- The object of the Bott chain complex in total degree `k` is the total-degree piece. -/
@[simp]
theorem chainComplex_X
    (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
    (hpushforward : ∀ C D j, ∀ x ∈ S C j,
      B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
    (k : ℤ) :
    (B.chainComplex hboundary hpushforward).X k = ModuleCat.of R (B.totalDegree S k) :=
  (rfl)

end Grading

/-! ### Chain maps and homotopies of Bott chain complexes -/

section Hom

universe u v

variable {ι ι' ι'' : Type u} [Fintype ι] [Fintype ι'] [Fintype ι''] {R : Type*} [Ring R]
  {M : ι → Type v} {M' : ι' → Type v} {M'' : ι'' → Type v} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] [∀ C, AddCommGroup (M' C)] [∀ C, Module R (M' C)]
  [∀ C, AddCommGroup (M'' C)] [∀ C, Module R (M'' C)]
  (B : BottChainData R ι M) (B' : BottChainData R ι' M') (B'' : BottChainData R ι'' M'')
  {S : ∀ C, ℤ → Submodule R (M C)} {S' : ∀ C, ℤ → Submodule R (M' C)}
  {S'' : ∀ C, ℤ → Submodule R (M'' C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hboundary' : ∀ C j, ∀ x ∈ S' C j, B'.boundary C x ∈ S' C (j - 1))
  (hpushforward' : ∀ C D j, ∀ x ∈ S' C j,
    B'.pushforward C D x ∈ S' D (j + bottDegreeShift B'.rank C D))
  (hboundary'' : ∀ C j, ∀ x ∈ S'' C j, B''.boundary C x ∈ S'' C (j - 1))
  (hpushforward'' : ∀ C D j, ∀ x ∈ S'' C j,
    B''.pushforward C D x ∈ S'' D (j + bottDegreeShift B''.rank C D))

/-- **A chain map of Bott chain complexes from a map of chains**: a linear map `g` of the chains
that preserves the total degree and intertwines the two Bott differentials on chains of each total
degree is a morphism from the Bott chain complex of `B` to that of `B'`. -/
noncomputable def chainComplexHom (g : (∀ C, M C) →ₗ[R] ∀ C, M' C)
    (hg : ∀ k, ∀ x ∈ B.totalDegree S k, g x ∈ B'.totalDegree S' k)
    (hd : ∀ k, ∀ x ∈ B.totalDegree S k, B'.differential (g x) = g (B.differential x)) :
    B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward' :=
  ChainComplex.ofHom (fun k ↦ ModuleCat.ofHom (g.restrict (hg k))) fun k ↦ by
    ext x : 2
    -- the objects of the Bott chain complexes are their total-degree pieces only by definition,
    -- so the two composites are evaluated on the underlying chains by `chainComplex_d_apply`
    exact Subtype.ext ((B'.chainComplex_d_apply hboundary' hpushforward' k _).trans
      ((hd _ x.val x.property).trans
        (congrArg g (B.chainComplex_d_apply hboundary hpushforward k x).symm)))

/-- The chain map of Bott chain complexes induced by `g` is `g` on chains. -/
@[simp]
theorem chainComplexHom_f_apply (g : (∀ C, M C) →ₗ[R] ∀ C, M' C)
    (hg : ∀ k, ∀ x ∈ B.totalDegree S k, g x ∈ B'.totalDegree S' k)
    (hd : ∀ k, ∀ x ∈ B.totalDegree S k, B'.differential (g x) = g (B.differential x)) (k : ℤ)
    (x : B.totalDegree S k) :
    (((B.chainComplexHom B' hboundary hpushforward hboundary' hpushforward' g hg hd).f k).hom x :
      B'.totalDegree S' k).val = g x.val :=
  (rfl)

/-- The identity of the chains induces the identity of the Bott chain complex. -/
@[simp]
theorem chainComplexHom_id :
    B.chainComplexHom B hboundary hpushforward hboundary hpushforward LinearMap.id
      (fun _ _ hx ↦ hx) (fun _ _ _ ↦ rfl) = 𝟙 _ := by
  ext k x : 3
  exact Subtype.ext (B.chainComplexHom_f_apply B hboundary hpushforward hboundary hpushforward _
    _ _ k x)

/-- The chain map induced by a composite of maps of chains is the composite of the chain maps. -/
@[simp]
theorem chainComplexHom_comp_chainComplexHom (g : (∀ C, M C) →ₗ[R] ∀ C, M' C)
    (hg : ∀ k, ∀ x ∈ B.totalDegree S k, g x ∈ B'.totalDegree S' k)
    (hd : ∀ k, ∀ x ∈ B.totalDegree S k, B'.differential (g x) = g (B.differential x))
    (g' : (∀ C, M' C) →ₗ[R] ∀ C, M'' C)
    (hg' : ∀ k, ∀ x ∈ B'.totalDegree S' k, g' x ∈ B''.totalDegree S'' k)
    (hd' : ∀ k, ∀ x ∈ B'.totalDegree S' k, B''.differential (g' x) = g' (B'.differential x)) :
    B.chainComplexHom B' hboundary hpushforward hboundary' hpushforward' g hg hd ≫
        B'.chainComplexHom B'' hboundary' hpushforward' hboundary'' hpushforward'' g' hg' hd' =
      B.chainComplexHom B'' hboundary hpushforward hboundary'' hpushforward'' (g' ∘ₗ g)
        (fun k x hx ↦ hg' k _ (hg k x hx))
        (fun k x hx ↦ by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, hd' k _ (hg k x hx), hd k x hx]) := by
  ext k x : 3
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- evaluate both chain maps on the underlying chains with `chainComplexHom_f_apply`
  exact Subtype.ext ((B'.chainComplexHom_f_apply B'' hboundary' hpushforward' hboundary''
    hpushforward'' g' hg' hd' k _).trans ((congrArg g' (B.chainComplexHom_f_apply B' hboundary
      hpushforward hboundary' hpushforward' g hg hd k x)).trans (B.chainComplexHom_f_apply B''
        hboundary hpushforward hboundary'' hpushforward'' (g' ∘ₗ g) _ _ k x).symm))

/-- The components of the null-homotopic map of a map of chains `h` raising the total degree by
one: the restriction of `h` from total degree `i` to total degree `j = i + 1`. -/
private noncomputable def chainComplexHomotopyComponent (h : (∀ C, M C) →ₗ[R] ∀ C, M' C)
    (hh : ∀ k, ∀ x ∈ B.totalDegree S k, h x ∈ B'.totalDegree S' (k + 1)) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    (B.chainComplex hboundary hpushforward).X i ⟶ (B'.chainComplex hboundary' hpushforward').X j :=
  ModuleCat.ofHom (h.restrict fun x hx ↦ by
    obtain rfl : i + 1 = j := hij
    exact hh i x hx)

section Homotopy

variable {f g : (∀ C, M C) →ₗ[R] ∀ C, M' C} (h : (∀ C, M C) →ₗ[R] ∀ C, M' C)
  (hg : ∀ k, ∀ x ∈ B.totalDegree S k, g x ∈ B'.totalDegree S' k)
  (hdg : ∀ k, ∀ x ∈ B.totalDegree S k, B'.differential (g x) = g (B.differential x))
  (hh : ∀ k, ∀ x ∈ B.totalDegree S k, h x ∈ B'.totalDegree S' (k + 1))
  (hfg : ∀ k, ∀ x ∈ B.totalDegree S k, f x = B'.differential (h x) + h (B.differential x) + g x)

include hboundary hpushforward hboundary' hpushforward' hg hh hfg in
/-- If `f = D' h + h D + g` on chains of each total degree, for a map of chains `h` raising the
total degree by one and a map of chains `g` preserving it, then `f` preserves the total degree. -/
theorem mem_totalDegree_of_eq_differential_add (k : ℤ) (x : ∀ C, M C)
    (hx : x ∈ B.totalDegree S k) : f x ∈ B'.totalDegree S' k := by
  rw [hfg k x hx]
  refine add_mem (add_mem ?_ ?_) (hg k x hx)
  · simpa using B'.differential_mem_totalDegree hboundary' hpushforward' (hh k x hx)
  · simpa using hh _ _ (B.differential_mem_totalDegree hboundary hpushforward hx)

include hboundary hpushforward hdg hfg in
/-- If `f = D' h + h D + g` and `g` intertwines the Bott differentials `D` of `B` and `D'` of `B'`
on chains of each total degree, then so does `f`. -/
theorem differential_apply_eq_of_eq_differential_add (k : ℤ) (x : ∀ C, M C)
    (hx : x ∈ B.totalDegree S k) : B'.differential (f x) = f (B.differential x) := by
  simp [hfg k x hx, hfg (k - 1) _ (B.differential_mem_totalDegree hboundary hpushforward hx),
    hdg k x hx, differential_differential]

/-- **A homotopy of chain maps of Bott chain complexes**: if a map of chains `h` raises the total
degree by one and `f = D' h + h D + g` on chains of each total degree, for the Bott differentials
`D` of `B` and `D'` of `B'`, where `g` preserves the total degree and intertwines the differentials
there, then so does `f`, and the chain maps induced by `f` and `g` are homotopic. -/
noncomputable def chainComplexHomotopy :
    Homotopy (B.chainComplexHom B' hboundary hpushforward hboundary' hpushforward' f
        (B.mem_totalDegree_of_eq_differential_add B' hboundary hpushforward hboundary'
          hpushforward' h hg hh hfg)
        (B.differential_apply_eq_of_eq_differential_add B' hboundary hpushforward h hdg hfg))
      (B.chainComplexHom B' hboundary hpushforward hboundary' hpushforward' g hg hdg) :=
  Homotopy.equivSubZero.symm <| (Homotopy.ofEq <| by
    ext k x : 3
    rw [Homotopy.nullHomotopicMap'_f (k₂ := k + 1) (k₀ := k - 1) (by simp) (by simp)]
    refine Subtype.ext ?_
    -- the objects of the Bott chain complexes are their total-degree pieces only by definition,
    -- so the components are evaluated on the underlying chains, where they are `f - g`, `h D` and
    -- `D' h`
    calc _ = f x.val - g x.val := (rfl)
      _ = h (B.differential x.val) + B'.differential (h x.val) := by
        rw [hfg k x.val x.property]; abel
      _ = _ := by
        rw [← B.chainComplex_d_apply_of_eq_add_one hboundary hpushforward (j := k - 1) (by ring) x,
          ← B'.chainComplex_d_apply hboundary' hpushforward' k ⟨h x.val, hh k x.val x.property⟩]
        rfl).trans
    (Homotopy.nullHomotopy' (B.chainComplexHomotopyComponent B' hboundary hpushforward hboundary'
      hpushforward' h hh))

/-- The homotopy from total degree `i` to total degree `j = i + 1` is `h` on chains. -/
theorem chainComplexHomotopy_hom_apply {i j : ℤ} (hij : i + 1 = j)
    (x : (B.chainComplex hboundary hpushforward).X i) :
    ((((B.chainComplexHomotopy B' hboundary hpushforward hboundary' hpushforward' h hg hdg hh
        hfg).hom i j).hom x : B'.totalDegree S' j)).val = h (x : B.totalDegree S i).val := by
  have hhom : (B.chainComplexHomotopy B' hboundary hpushforward hboundary' hpushforward' h hg hdg
      hh hfg).hom i j =
      B.chainComplexHomotopyComponent B' hboundary hpushforward hboundary' hpushforward' h hh i j
        hij := by
    rw [chainComplexHomotopy, ← Homotopy.equivSubZero_apply_hom (Homotopy.equivSubZero.symm _),
      Equiv.apply_symm_apply]
    simp only [Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.nullHomotopy'_hom, Pi.zero_apply,
      ComplexShape.down_Rel, hij, ↓reduceDIte, zero_add]
  rw [hhom]
  exact LinearMap.coe_restrict_apply (fun _ hx ↦ hij ▸ hh i _ hx) x

end Homotopy

end Hom

/-! ### Isomorphisms of Bott chain complexes -/

section IsoOfLinearEquiv

universe v

variable {R : Type*} [Ring R] {M M' : ι → Type v} [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)]
  [∀ C, AddCommGroup (M' C)] [∀ C, Module R (M' C)]
  (B : BottChainData R ι M) (B' : BottChainData R ι M') {S : ∀ C, ℤ → Submodule R (M C)}
  {S' : ∀ C, ℤ → Submodule R (M' C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hboundary' : ∀ C j, ∀ x ∈ S' C j, B'.boundary C x ∈ S' C (j - 1))
  (hpushforward' : ∀ C D j, ∀ x ∈ S' C j,
    B'.pushforward C D x ∈ S' D (j + bottDegreeShift B'.rank C D))
  (e : (∀ C, M C) ≃ₗ[R] ∀ C, M' C)
  (he : ∀ k, (B.totalDegree S k).map (e : (∀ C, M C) →ₗ[R] ∀ C, M' C) = B'.totalDegree S' k)
  (hd : ∀ x, B'.differential (e x) = e (B.differential x))

/-- **An isomorphism of Bott chain complexes from a change of chains**: a linear equivalence `e`
of the chains that maps the total-degree pieces of `B` onto those of `B'` and intertwines the two
Bott differentials is an isomorphism from the Bott chain complex of `B` to that of `B'`. -/
noncomputable def chainComplexIsoOfLinearEquiv :
    B.chainComplex hboundary hpushforward ≅ B'.chainComplex hboundary' hpushforward' where
  hom := B.chainComplexHom B' hboundary hpushforward hboundary' hpushforward' e
    (fun k x hx ↦ he k ▸ Submodule.mem_map_of_mem hx) fun _ x _ ↦ hd x
  inv := B'.chainComplexHom B hboundary' hpushforward' hboundary hpushforward e.symm
    (fun k x hx ↦ by
      rw [← he k, Submodule.map_equiv_eq_comap_symm] at hx
      exact hx)
    (fun _ x _ ↦ e.injective (by
      simp only [LinearEquiv.coe_toLinearMap]
      rw [← hd, e.apply_symm_apply, e.apply_symm_apply]))
  hom_inv_id := by
    rw [chainComplexHom_comp_chainComplexHom]
    simp only [LinearEquiv.symm_comp, chainComplexHom_id]
  inv_hom_id := by
    rw [chainComplexHom_comp_chainComplexHom]
    simp only [LinearEquiv.comp_symm, chainComplexHom_id]

/-- The isomorphism of Bott chain complexes is `e` on chains. -/
@[simp]
theorem chainComplexIsoOfLinearEquiv_hom_f_apply (k : ℤ) (x : B.totalDegree S k) :
    (((B.chainComplexIsoOfLinearEquiv B' hboundary hpushforward hboundary' hpushforward' e he
        hd).hom.f k).hom x : B'.totalDegree S' k).val = e x.val :=
  (rfl)

/-- The inverse of the isomorphism of Bott chain complexes is `e.symm` on chains. -/
@[simp]
theorem chainComplexIsoOfLinearEquiv_inv_f_apply (k : ℤ) (x : B'.totalDegree S' k) :
    (((B.chainComplexIsoOfLinearEquiv B' hboundary hpushforward hboundary' hpushforward' e he
        hd).inv.f k).hom x : B.totalDegree S k).val = e.symm x.val :=
  (rfl)

end IsoOfLinearEquiv

/-! ### Reversing the orientations of the negative-normal lines -/

section Reorient

variable (ε : ι → ℤˣ)

/-- **Bott data with reversed negative-normal orientations.** The chains on a component `C` have
coefficients in the orientation line of its negative normal bundle, so reversing that orientation
negates them. For signs `ε C = ±1`, reversing the orientations of the components with `ε C = -1`
keeps the boundaries and multiplies the pushforward from `C` to `D` by `ε C ε D`. -/
def reorient : BottChainData R ι M where
  rank := B.rank
  dim := B.dim
  boundary := B.boundary
  boundary_comp_boundary := B.boundary_comp_boundary
  pushforward C D := (ε C * ε D) • B.pushforward C D
  boundary_comp_pushforward C D := by
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, B.boundary_comp_pushforward, smul_add,
      Finset.smul_sum, smul_smul]
    -- the sign `ε E` of the intermediate component appears twice in each broken term
    refine congrArg₂ (· + ·) (by rw [mul_comm]) (Finset.sum_congr rfl fun E _ ↦ ?_)
    rw [show ε C * ε E * (ε E * ε D) = ε C * ε D by
      rw [mul_assoc, ← mul_assoc (ε E), Int.units_mul_self, one_mul], mul_comm]

@[simp]
theorem reorient_rank : (B.reorient ε).rank = B.rank :=
  (rfl)

@[simp]
theorem reorient_dim : (B.reorient ε).dim = B.dim :=
  (rfl)

@[simp]
theorem reorient_boundary : (B.reorient ε).boundary = B.boundary :=
  (rfl)

@[simp]
theorem reorient_pushforward (C D : ι) :
    (B.reorient ε).pushforward C D = (ε C * ε D) • B.pushforward C D :=
  (rfl)

/-- A reoriented pushforward vanishes exactly when the original one does. -/
theorem reorient_pushforward_eq_zero_iff (C D : ι) :
    (B.reorient ε).pushforward C D = 0 ↔ B.pushforward C D = 0 := by
  rw [reorient_pushforward, smul_eq_zero_iff_eq]

/-- The signed correspondences of the reoriented data are multiplied by `ε C ε D`. -/
@[simp]
theorem correspondence_reorient (C D : ι) :
    (B.reorient ε).correspondence C D = (ε C * ε D) • B.correspondence C D := by
  ext x
  simp only [correspondence_apply, reorient_pushforward, reorient_rank, reorient_dim,
    LinearMap.smul_apply, smul_comm (ε C * ε D)]

/-- Reversing the orientations twice restores the Bott data. -/
@[simp]
theorem reorient_reorient : (B.reorient ε).reorient ε = B := by
  cases B
  simp only [reorient, mk.injEq, true_and]
  funext C D
  rw [smul_smul, Int.units_mul_self, one_smul]

/-- **The Bott differential under a change of orientations**: negating the chains on the
components with `ε C = -1` intertwines the Bott differentials of `B` and of `B.reorient ε`. -/
theorem differential_reorient_apply (x : ∀ C, M C) (D : ι) :
    (B.reorient ε).differential (fun C ↦ ε C • x C) D = ε D • B.differential x D := by
  simp [differential_apply, smul_add, Finset.smul_sum, smul_smul, ← mul_assoc, mul_comm (ε D)]

end Reorient

section ReorientGrading

variable {R : Type*} [Ring R] {M : ι → Type*} [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)]
  (B : BottChainData R ι M) (ε : ι → ℤˣ) {S : ∀ C, ℤ → Submodule R (M C)}

@[simp]
theorem totalDegree_reorient : (B.reorient ε).totalDegree S = B.totalDegree S :=
  (rfl)

variable {B} in
/-- The reoriented pushforwards still shift the chain degree by `d_CD`, as `chainComplex`
requires. -/
theorem reorient_pushforward_mem
    (hpushforward : ∀ C D j, ∀ x ∈ S C j,
      B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
    (C D : ι) (j : ℤ) (x : M C) (hx : x ∈ S C j) :
    (B.reorient ε).pushforward C D x ∈ S D (j + bottDegreeShift (B.reorient ε).rank C D) := by
  rw [reorient_pushforward, LinearMap.smul_apply, reorient_rank]
  exact (S D _).smul_of_tower_mem _ (hpushforward C D j x hx)

/-- Multiplying the chain on each component `C` by the sign `ε C` maps every total-degree piece
onto itself. -/
theorem map_totalDegree_piCongrRight (k : ℤ) :
    (B.totalDegree S k).map
        (LinearEquiv.piCongrRight fun C ↦ DistribMulAction.toLinearEquiv R (M C) (ε C) :
          (∀ C, M C) →ₗ[R] ∀ C, M C) =
      B.totalDegree S k := by
  ext x
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap]
  simp [mem_totalDegree_iff, Submodule.smul_mem_iff']

variable (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))

/-- **The Bott chain complex does not depend on the orientations of the negative-normal lines**:
negating the chains on the components with `ε C = -1` is an isomorphism from the Bott chain
complex of `B` to that of `B.reorient ε`. -/
noncomputable def chainComplexReorientIso :
    B.chainComplex hboundary hpushforward ≅
      (B.reorient ε).chainComplex (by simpa only [reorient_boundary] using hboundary)
        (reorient_pushforward_mem ε hpushforward) :=
  B.chainComplexIsoOfLinearEquiv (B.reorient ε) hboundary hpushforward _ _
    (LinearEquiv.piCongrRight fun C ↦ DistribMulAction.toLinearEquiv R (M C) (ε C))
    (fun k ↦ by rw [totalDegree_reorient, map_totalDegree_piCongrRight])
    (fun x ↦ funext fun D ↦ B.differential_reorient_apply ε x D)

/-- The orientation-change isomorphism negates the chains on the components with `ε C = -1`. -/
@[simp]
theorem chainComplexReorientIso_hom_f_apply (k : ℤ) (x : B.totalDegree S k) :
    (((B.chainComplexReorientIso ε hboundary hpushforward).hom.f k).hom x :
        (B.reorient ε).totalDegree S k).val = fun C ↦ ε C • x.val C :=
  funext fun C ↦ by simp [chainComplexReorientIso]

/-- The inverse of the orientation-change isomorphism also negates the chains on the components
with `ε C = -1`. -/
@[simp]
theorem chainComplexReorientIso_inv_f_apply (k : ℤ) (x : (B.reorient ε).totalDegree S k) :
    (((B.chainComplexReorientIso ε hboundary hpushforward).inv.f k).hom x :
        B.totalDegree S k).val = fun C ↦ ε C • x.val C :=
  funext fun C ↦ by
    simp [chainComplexReorientIso, LinearEquiv.piCongrRight_symm, Int.units_inv_eq_self]

end ReorientGrading

/-! ### Components without trajectories -/

/-- **Bott data without trajectories**: components with square-zero boundaries and no
trajectories between them, as for a constant function, whose only critical component is the
whole manifold. -/
def ofBoundary (rank dim : ι → ℕ) (boundary : ∀ C, M C →ₗ[R] M C)
    (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0) : BottChainData R ι M where
  rank := rank
  dim := dim
  boundary := boundary
  boundary_comp_boundary := hboundary
  pushforward _ _ := 0
  boundary_comp_pushforward _ _ := by simp

section ofBoundary

variable (rank dim : ι → ℕ) (boundary : ∀ C, M C →ₗ[R] M C)
  (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0)

@[simp]
theorem ofBoundary_rank : (ofBoundary rank dim boundary hboundary).rank = rank :=
  (rfl)

@[simp]
theorem ofBoundary_dim : (ofBoundary rank dim boundary hboundary).dim = dim :=
  (rfl)

@[simp]
theorem ofBoundary_boundary : (ofBoundary rank dim boundary hboundary).boundary = boundary :=
  (rfl)

@[simp]
theorem ofBoundary_pushforward (C D : ι) :
    (ofBoundary rank dim boundary hboundary).pushforward C D = 0 :=
  (rfl)

@[simp]
theorem correspondence_ofBoundary (C D : ι) :
    (ofBoundary rank dim boundary hboundary).correspondence C D = 0 := by
  simp [correspondence]

end ofBoundary

/-! ### Bott data from a square-zero differential -/

section OfDifferential

variable {rank dim : ι → ℕ} {boundary : ∀ C, M C →ₗ[R] M C}
  {pushforward : ∀ C D, M C →ₗ[R] M D} {d : Module.End R (∀ C, M C)}

/-- A differential of the shape of the Bott differential, evaluated on a chain supported on the
single component `C`. -/
private theorem apply_single_of_forall_apply_eq [DecidableEq ι]
    (hd : ∀ x D, d x D = (rank D : ℤ).negOnePow • boundary D (x D) +
      ∑ C, (bottCorrespondenceExponent rank dim C D).negOnePow • pushforward C D (x C))
    (C D : ι) (y : M C) :
    d (Pi.single C y) D = (rank D : ℤ).negOnePow • boundary D (Pi.single C y D) +
      (bottCorrespondenceExponent rank dim C D).negOnePow • pushforward C D y := by
  rw [hd, Fintype.sum_eq_single C fun C' hC' ↦ by rw [Pi.single_eq_of_ne hC', map_zero,
    smul_zero], Pi.single_eq_same]

/-- For a square-zero differential `d` of the shape of the Bott differential and `y` supported
on `C`, the component in `D` of `d (d y) = 0` reads
`(-1)^λ_D (-1)^g_CD ∂ P_CD y + (-1)^g_CD (-1)^λ_C P_CD ∂ y`
`+ ∑_E (-1)^g_ED (-1)^g_CE P_ED P_CE y = 0`. -/
private theorem component_eq_zero_of_comp_eq_zero
    (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0)
    (hd : ∀ x D, d x D = (rank D : ℤ).negOnePow • boundary D (x D) +
      ∑ C, (bottCorrespondenceExponent rank dim C D).negOnePow • pushforward C D (x C))
    (hdd : d ∘ₗ d = 0) (C D : ι) (y : M C) :
    ((rank D : ℤ).negOnePow * (bottCorrespondenceExponent rank dim C D).negOnePow) •
        boundary D (pushforward C D y) +
      ((bottCorrespondenceExponent rank dim C D).negOnePow * (rank C : ℤ).negOnePow) •
        pushforward C D (boundary C y) +
      ∑ E, ((bottCorrespondenceExponent rank dim E D).negOnePow *
        (bottCorrespondenceExponent rank dim C E).negOnePow) •
          pushforward E D (pushforward C E y) = 0 := by
  classical
  have hbb (E : ι) (z : M E) : boundary E (boundary E z) = 0 := LinearMap.congr_fun (hboundary E) z
  -- `d` applied to `y` supported on `C` is `(-1)^λ_C ∂ y` on `C` plus `(-1)^g_CE P_CE y` on `E`.
  have hs : d (Pi.single C y) = Pi.single C ((rank C : ℤ).negOnePow • boundary C y) +
      fun E ↦ (bottCorrespondenceExponent rank dim C E).negOnePow • pushforward C E y := by
    funext E
    rw [apply_single_of_forall_apply_eq hd, Pi.add_apply]
    exact congrArg (· + _) (Pi.apply_single (fun E z ↦ (rank E : ℤ).negOnePow • boundary E z)
      (fun E ↦ by rw [map_zero, smul_zero]) C y E)
  have h := congr_fun (LinearMap.congr_fun hdd (Pi.single C y)) D
  rw [LinearMap.comp_apply, hs, map_add, Pi.add_apply, apply_single_of_forall_apply_eq hd, hd] at h
  simp only [Pi.apply_single (fun E ↦ ⇑(boundary E)) (fun _ ↦ map_zero _),
    LinearMapClass.map_smul_of_tower, hbb, smul_zero, Pi.single_zero, Pi.zero_apply, zero_add,
    smul_smul, LinearMap.zero_apply] at h
  refine Eq.trans ?_ h
  abel

/-- **The face relation from a square-zero differential.** If a square-zero endomorphism `d` of
`∏_C M C` has the shape of the Bott differential, `d x` having component
`(-1)^λ_D ∂ (x D) + ∑_C (-1)^g_CD P_CD (x C)` in `D`, and the boundaries square to zero, then the
maps `P_CD` satisfy the face relation of Bott data. This is the converse of
`TauCeti.BottChainData.differential_comp_differential`. -/
theorem boundary_comp_pushforward_of_comp_eq_zero
    (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0)
    (hd : ∀ x D, d x D = (rank D : ℤ).negOnePow • boundary D (x D) +
      ∑ C, (bottCorrespondenceExponent rank dim C D).negOnePow • pushforward C D (x C))
    (hdd : d ∘ₗ d = 0) (C D : ι) :
    boundary D ∘ₗ pushforward C D =
      (bottDegreeShift rank C D).negOnePow • (pushforward C D ∘ₗ boundary C) +
        ∑ E, (bottBrokenFaceExponent rank dim C E D).negOnePow •
          (pushforward E D ∘ₗ pushforward C E) := by
  refine LinearMap.ext fun y ↦ ?_
  -- Multiply the component identity by the sign `(-1)^λ_D (-1)^g_CD` and use the two sign
  -- identities.
  have h := congr_arg
    (((rank D : ℤ).negOnePow * (bottCorrespondenceExponent rank dim C D).negOnePow) • ·)
    (component_eq_zero_of_comp_eq_zero hboundary hd hdd C D y)
  have e₂ : (rank D : ℤ).negOnePow * (bottCorrespondenceExponent rank dim C D).negOnePow *
      ((bottCorrespondenceExponent rank dim C D).negOnePow * (rank C : ℤ).negOnePow) =
        -(bottDegreeShift rank C D).negOnePow := by
    rw [← negOnePow_rank_mul_negOnePow_rank]
    simp [← Int.units_div_eq_mul]
  have e₃ (E : ι) : (rank D : ℤ).negOnePow * (bottCorrespondenceExponent rank dim C D).negOnePow *
      ((bottCorrespondenceExponent rank dim E D).negOnePow *
        (bottCorrespondenceExponent rank dim C E).negOnePow) =
        -(bottBrokenFaceExponent rank dim C E D).negOnePow := by
    rw [← negOnePow_rank_mul_negOnePow_bottCorrespondenceExponent_mul]
    simp [mul_comm]
  simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero, Int.units_mul_self, one_smul, e₂,
    e₃, Units.neg_smul, Finset.sum_neg_distrib] at h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  rw [← sub_eq_zero, ← h]
  abel

variable (rank dim boundary pushforward d)

/-- **Bott data from a square-zero differential.** Square-zero boundaries `∂_C` and maps
`P_CD : M C → M D` whose Bott-shaped total differential, with component
`(-1)^λ_D ∂ (x D) + ∑_C (-1)^g_CD P_CD (x C)` in `D`, squares to zero satisfy the face relation, so
they are Bott data (`TauCeti.BottChainData.boundary_comp_pushforward_of_comp_eq_zero`), with that
total differential (`TauCeti.BottChainData.differential_ofDifferential`). -/
def ofDifferential (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0)
    (hd : ∀ x D, d x D = (rank D : ℤ).negOnePow • boundary D (x D) +
      ∑ C, (bottCorrespondenceExponent rank dim C D).negOnePow • pushforward C D (x C))
    (hdd : d ∘ₗ d = 0) : BottChainData R ι M where
  rank := rank
  dim := dim
  boundary := boundary
  boundary_comp_boundary := hboundary
  pushforward := pushforward
  boundary_comp_pushforward := boundary_comp_pushforward_of_comp_eq_zero hboundary hd hdd

variable (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0)
  (hd : ∀ x D, d x D = (rank D : ℤ).negOnePow • boundary D (x D) +
    ∑ C, (bottCorrespondenceExponent rank dim C D).negOnePow • pushforward C D (x C))
  (hdd : d ∘ₗ d = 0)

@[simp]
theorem ofDifferential_rank :
    (ofDifferential rank dim boundary pushforward d hboundary hd hdd).rank = rank :=
  (rfl)

@[simp]
theorem ofDifferential_dim :
    (ofDifferential rank dim boundary pushforward d hboundary hd hdd).dim = dim :=
  (rfl)

@[simp]
theorem ofDifferential_boundary :
    (ofDifferential rank dim boundary pushforward d hboundary hd hdd).boundary = boundary :=
  (rfl)

@[simp]
theorem ofDifferential_pushforward :
    (ofDifferential rank dim boundary pushforward d hboundary hd hdd).pushforward = pushforward :=
  (rfl)

/-- The Bott differential of the Bott data of a square-zero differential is that differential. -/
@[simp]
theorem differential_ofDifferential :
    (ofDifferential rank dim boundary pushforward d hboundary hd hdd).differential = d := by
  refine LinearMap.ext fun x ↦ funext fun D ↦ ?_
  simp [hd, correspondence_apply]

end OfDifferential

/-- Without trajectories, the Bott differential is the internal boundary `(-1)^λ_C ∂` of each
component. -/
theorem differential_ofBoundary_apply (rank dim : ι → ℕ) (boundary : ∀ C, M C →ₗ[R] M C)
    (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0) (x : ∀ C, M C) (D : ι) :
    (ofBoundary rank dim boundary hboundary).differential x D =
      (rank D : ℤ).negOnePow • boundary D (x D) := by
  simp

/-- If every pushforward into `D` vanishes, the `D`-component of the Bott differential is the
internal boundary `(-1)^λ_D ∂` of `D`. -/
theorem differential_apply_of_forall_pushforward_eq_zero {D : ι}
    (h : ∀ C, B.pushforward C D = 0) (x : ∀ C, M C) :
    B.differential x D = (B.rank D : ℤ).negOnePow • B.boundary D (x D) := by
  simp [correspondence_apply, h]

/-- If every pushforward into `D` vanishes and the negative-normal rank of `D` is even, the
`D`-component of the Bott differential is the boundary `∂` of `D`: the internal sign `(-1)^λ_D` is
`1`. -/
theorem differential_apply_of_forall_pushforward_eq_zero_of_even {D : ι}
    (h : ∀ C, B.pushforward C D = 0) (heven : Even (B.rank D)) (x : ∀ C, M C) :
    B.differential x D = B.boundary D (x D) := by
  rw [B.differential_apply_of_forall_pushforward_eq_zero h,
    Int.negOnePow_even _ (by exact_mod_cast heven), one_smul]

end BottChainData

end TauCeti
