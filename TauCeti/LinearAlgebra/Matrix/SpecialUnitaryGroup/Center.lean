/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# The center of the special unitary group `SU(n)`

Over `𝕜 = ℝ` or `ℂ`, every `card n`-th root of unity `c` yields a central scalar matrix
`Matrix.specialUnitaryGroup.scalarCenter` in `SU(n, 𝕜)`. Over `ℂ`, these are all the central
elements (`Matrix.specialUnitaryGroup.mem_center_iff`): testing against diagonal matrices with
entries `I, -I, 1, …` forces a central matrix to be diagonal, and testing against signed swap
matrices forces all diagonal entries to be equal, hence a scalar `c` satisfying `c ^ card n = 1`
from `det = 1`.

When `n` is nonempty, `Matrix.specialUnitaryGroup.centerEquivRootsOfUnity` identifies the center
`Z(SU(n, ℂ))` multiplicatively with `rootsOfUnity (Fintype.card n) ℂ`.

## Main declarations

* `Matrix.specialUnitaryGroup.scalarCenter` and `Matrix.specialUnitaryGroup.coe_scalarCenter`:
  over `ℝ` or `ℂ`, construct a central element of `SU(n)` from a `card n`-th root of unity.
* `Matrix.specialUnitaryGroup.mem_center_iff`: over `ℂ`, a special unitary matrix is central in
  `SU(n)` if and only if it is a scalar matrix whose scalar is a `card n`-th root of unity.
* `Matrix.specialUnitaryGroup.commute_coe_of_mem_center`,
  `Matrix.specialUnitaryGroup.mul_mul_star_of_mem_center`, and
  `Matrix.specialUnitaryGroup.star_mul_mul_of_mem_center`: over `ℂ`, a central element commutes
  with every matrix, so it drops out of conjugations by `z * a`.
* `Matrix.specialUnitaryGroup.centerEquivRootsOfUnity`,
  `Matrix.specialUnitaryGroup.scalar_centerEquivRootsOfUnity`,
  `Matrix.specialUnitaryGroup.diagonal_centerEquivRootsOfUnity`,
  `Matrix.specialUnitaryGroup.coe_centerEquivRootsOfUnity_eq_diag`,
  `Matrix.specialUnitaryGroup.coe_centerEquivRootsOfUnity_symm`, and
  `Matrix.specialUnitaryGroup.centerEquivRootsOfUnity_eq_iff`: over `ℂ` with nonempty index
  type `n`, multiplicative identification of `Z(SU(n))` with `rootsOfUnity (card n) ℂ` and its
  scalar-matrix evaluation lemmas.
* `Matrix.specialUnitaryGroup.natCard_center`: over `ℂ` with nonempty index type `n`, the center
  has order `Fintype.card n`.
* `Matrix.specialUnitaryGroup.finite_center`: over `ℂ`, the center of `SU(n)` is finite.
-/

public section

namespace Matrix

namespace specialUnitaryGroup

variable {n : Type*} [DecidableEq n] [Fintype n]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Construct a central special unitary matrix over `ℝ` or `ℂ` from a `card n`-th root of
unity `c`. -/
def scalarCenter {c : 𝕜} (hc : c ^ Fintype.card n = 1) :
    Subgroup.center (specialUnitaryGroup n 𝕜) :=
  ⟨⟨scalar n c, mem_specialUnitaryGroup_iff.mpr ⟨by
      rcases isEmpty_or_nonempty n with hn | hn
      · exact mem_unitaryGroup_iff'.mpr (Subsingleton.elim _ _)
      · have hnorm : ‖c‖ = 1 := by
          rw [← pow_eq_one_iff_of_nonneg (norm_nonneg c) (Fintype.card_ne_zero (α := n)),
            ← norm_pow, hc, norm_one]
        rw [scalar_apply, diagonal_mem_unitary, Pi.mem_unitary_iff]
        exact fun _ => TauCeti.RCLike.mem_unitary_iff_norm_eq_one.mpr hnorm,
      by simpa [scalar_apply, det_diagonal] using hc⟩⟩,
    Subgroup.mem_center_iff.mpr fun B => Subtype.ext <| by
      simpa [Submonoid.coe_mul, scalar_apply] using
        (scalar_commute c (Commute.all c) (B : Matrix n n 𝕜)).symm.eq⟩

/-- Coercing `scalarCenter hc` to a matrix yields the scalar matrix `scalar n c`. -/
@[simp]
theorem coe_scalarCenter {c : 𝕜} (hc : c ^ Fintype.card n = 1) :
    ((scalarCenter hc : specialUnitaryGroup n 𝕜) : Matrix n n 𝕜) = scalar n c :=
  (rfl)

end RCLike

section Complex

/-- A diagonal test matrix in `SU(n, ℂ)` with `I` at `i`, `-I` at `j`, and `1` elsewhere. -/
private def diagITest {i j : n} (hij : i ≠ j) : specialUnitaryGroup n ℂ :=
  let d : n → ℂ := Function.update (Function.update (1 : n → ℂ) i Complex.I) j (-Complex.I)
  ⟨diagonal d, mem_specialUnitaryGroup_iff.mpr ⟨by
    rw [diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro k
    by_cases hkj : k = j
    · subst hkj; simp [d, Unitary.mem_iff]
    · by_cases hki : k = i
      · subst hki; simp [d, hkj, Unitary.mem_iff]
      · simp [d, hkj, hki], by
    rw [det_diagonal]
    have h1 := Finset.prod_update_of_mem (Finset.mem_univ j)
      (Function.update (1 : n → ℂ) i Complex.I) (-Complex.I)
    have h2 := Finset.prod_update_of_mem
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_singleton.mpr hij⟩)
      (1 : n → ℂ) Complex.I
    simp [d, h1, h2]⟩⟩

/-- A signed-swap test matrix in `SU(n, ℂ)` swapping `i` and `j` with a sign at `j`. -/
private def signedSwapTest {i j : n} (hij : i ≠ j) : specialUnitaryGroup n ℂ :=
  let Rmat : Matrix n n ℂ :=
    (Equiv.swap i j).permMatrix ℂ * diagonal (Function.update (1 : n → ℂ) j (-1))
  ⟨Rmat, mem_specialUnitaryGroup_iff.mpr ⟨
    Submonoid.mul_mem _ (permMatrix_mem_unitary _)
      (diagonal_update_one_mem_unitary_iff.mpr (by simp [Unitary.mem_iff])), by
    rw [det_mul, det_permutation, Equiv.Perm.sign_swap hij, det_diagonal,
      Finset.prod_update_of_mem (Finset.mem_univ j)]
    simp⟩⟩

/-- **The center of `SU(n, ℂ)`.** A special unitary matrix over `ℂ` is central in `SU(n)` exactly
when it is a scalar matrix whose scalar is a `card n`-th root of unity. -/
theorem mem_center_iff {A : specialUnitaryGroup n ℂ} :
    A ∈ Subgroup.center (specialUnitaryGroup n ℂ) ↔
      ∃ c : ℂ, c ^ Fintype.card n = 1 ∧ scalar n c = (A : Matrix n n ℂ) := by
  refine ⟨fun hA => ?_, fun ⟨c, hc, hscalar⟩ => ?_⟩
  · rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
    · exact ⟨1, by simp, Subsingleton.elim _ _⟩
    have hdiag : (A : Matrix n n ℂ).IsDiag := fun i j hij => by
      have hcomm : Commute ((diagITest hij : specialUnitaryGroup n ℂ) : Matrix n n ℂ) A :=
        congrArg Subtype.val (Subgroup.mem_center_iff.mp hA (diagITest hij))
      refine TauCeti.apply_eq_zero_of_commute_diagonal hcomm ?_
      norm_num [hij, Complex.ext_iff]
    have hconst : ∀ i : n, (A : Matrix n n ℂ) i i = (A : Matrix n n ℂ) i₀ i₀ := fun i => by
      by_cases hi : i = i₀
      · rw [hi]
      have hcomm : ((signedSwapTest hi : specialUnitaryGroup n ℂ) : Matrix n n ℂ) * A =
          A * ((signedSwapTest hi : specialUnitaryGroup n ℂ) : Matrix n n ℂ) :=
        congrArg Subtype.val (Subgroup.mem_center_iff.mp hA (signedSwapTest hi))
      have hentry := congr_fun₂ hcomm i i₀
      rw [← hdiag.diagonal_diag] at hentry
      have hR : ((signedSwapTest hi : specialUnitaryGroup n ℂ) : Matrix n n ℂ) i i₀ = -1 := by
        simp [signedSwapTest, mul_diagonal]
      simpa [mul_diagonal, diagonal_mul, hR] using hentry.symm
    have hscalar : scalar n ((A : Matrix n n ℂ) i₀ i₀) = (A : Matrix n n ℂ) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [scalar_apply, hconst a]
      · simp [scalar_apply, hab, hdiag hab]
    refine ⟨(A : Matrix n n ℂ) i₀ i₀, ?_, hscalar⟩
    have hdet := congrArg Matrix.det hscalar
    simpa [scalar_apply, det_diagonal, (mem_specialUnitaryGroup_iff.mp A.property).2] using hdet
  · have h : A = (scalarCenter hc : specialUnitaryGroup n ℂ) := Subtype.ext hscalar.symm
    exact h ▸ (scalarCenter hc).property

/-- A central element of `SU(n, ℂ)`, being a scalar matrix, commutes with every matrix. -/
theorem commute_coe_of_mem_center {z : specialUnitaryGroup n ℂ}
    (hz : z ∈ Subgroup.center (specialUnitaryGroup n ℂ)) (M : Matrix n n ℂ) :
    Commute (z : Matrix n n ℂ) M := by
  obtain ⟨c, -, hc⟩ := mem_center_iff.mp hz
  exact hc ▸ scalar_commute c (Commute.all c) M

/-- Conjugating a matrix by `z * a`, with `z` central in `SU(n, ℂ)`, is conjugating it by `a`. -/
theorem mul_mul_star_of_mem_center {z : specialUnitaryGroup n ℂ}
    (hz : z ∈ Subgroup.center (specialUnitaryGroup n ℂ)) (a : specialUnitaryGroup n ℂ)
    (M : Matrix n n ℂ) :
    ((z * a : specialUnitaryGroup n ℂ) : Matrix n n ℂ) * M *
        star ((z * a : specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      (a : Matrix n n ℂ) * M * star (a : Matrix n n ℂ) := by
  calc _ = (z : Matrix n n ℂ) * ((a : Matrix n n ℂ) * M * star (a : Matrix n n ℂ)) *
        star (z : Matrix n n ℂ) := by simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [(commute_coe_of_mem_center hz _).eq, Matrix.mul_assoc,
        Unitary.mul_star_self_of_mem (specialUnitaryGroup_le_unitaryGroup z.property),
        Matrix.mul_one]

/-- Conjugating a matrix by `(z * a)⁻¹`, with `z` central in `SU(n, ℂ)`, is conjugating it by
`a⁻¹`. -/
theorem star_mul_mul_of_mem_center {z : specialUnitaryGroup n ℂ}
    (hz : z ∈ Subgroup.center (specialUnitaryGroup n ℂ)) (a : specialUnitaryGroup n ℂ)
    (M : Matrix n n ℂ) :
    star ((z * a : specialUnitaryGroup n ℂ) : Matrix n n ℂ) * M *
        ((z * a : specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      star (a : Matrix n n ℂ) * M * (a : Matrix n n ℂ) := by
  calc _ = star (a : Matrix n n ℂ) * (star (z : Matrix n n ℂ) * (M * (z : Matrix n n ℂ))) *
        (a : Matrix n n ℂ) := by simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [← (commute_coe_of_mem_center hz _).eq, ← Matrix.mul_assoc (star (z : Matrix n n ℂ)),
        Unitary.star_mul_self_of_mem (specialUnitaryGroup_le_unitaryGroup z.property),
        Matrix.one_mul]

/-- Over `ℂ` with a nonempty index type `n`, the center of `SU(n, ℂ)` is multiplicatively
equivalent to the group `rootsOfUnity (Fintype.card n) ℂ` of `card n`-th roots of unity. -/
noncomputable def centerEquivRootsOfUnity [Nonempty n] :
    Subgroup.center (specialUnitaryGroup n ℂ) ≃* rootsOfUnity (Fintype.card n) ℂ where
  toFun A :=
    rootsOfUnity.mkOfPowEq
      ((A : Matrix n n ℂ) (Classical.arbitrary n) (Classical.arbitrary n)) <| by
        obtain ⟨c, hc, hscal⟩ := mem_center_iff.mp A.property
        simpa [← hscal, scalar_apply] using hc
  invFun ζ := scalarCenter (n := n) <| by
    simpa [Units.ext_iff] using (mem_rootsOfUnity (Fintype.card n) (ζ : ℂˣ)).mp ζ.property
  left_inv A := Subtype.ext <| Subtype.ext <| by
    obtain ⟨c, _, hscal⟩ := mem_center_iff.mp A.property
    simp [coe_scalarCenter, ← hscal, scalar_apply]
  right_inv ζ := by
    ext
    simp [coe_scalarCenter, scalar_apply]
  map_mul' A B := by
    obtain ⟨a, _, ha⟩ := mem_center_iff.mp A.property
    obtain ⟨b, _, hb⟩ := mem_center_iff.mp B.property
    ext
    simp [← ha, ← hb, scalar_apply]

/-- An element of `Z(SU(n, ℂ))` (with `n` nonempty) is the scalar matrix determined by its image
under `centerEquivRootsOfUnity`. -/
theorem scalar_centerEquivRootsOfUnity [Nonempty n]
    (A : Subgroup.center (specialUnitaryGroup n ℂ)) :
    scalar n ((centerEquivRootsOfUnity A : ℂˣ) : ℂ) =
      ((A : specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
  obtain ⟨c, _, hscal⟩ := mem_center_iff.mp A.property
  simp [centerEquivRootsOfUnity, ← hscal, scalar_apply]

/-- Reconstructing a diagonal scalar matrix from a central element's `centerEquivRootsOfUnity`
coordinate recovers the underlying matrix (so `simp` reduces `scalar n _` via
`Matrix.scalar_apply`). -/
@[simp]
theorem diagonal_centerEquivRootsOfUnity [Nonempty n]
    (A : Subgroup.center (specialUnitaryGroup n ℂ)) :
    diagonal (fun _ : n => ((centerEquivRootsOfUnity A : ℂˣ) : ℂ)) =
      ((A : specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
  rw [← Matrix.scalar_apply, scalar_centerEquivRootsOfUnity]

/-- The diagonal entries of a central element of `SU(n, ℂ)` equal its `centerEquivRootsOfUnity`
coordinate. -/
theorem coe_centerEquivRootsOfUnity_eq_diag [Nonempty n]
    (A : Subgroup.center (specialUnitaryGroup n ℂ)) (i : n) :
    ((centerEquivRootsOfUnity A : ℂˣ) : ℂ) =
      ((A : specialUnitaryGroup n ℂ) : Matrix n n ℂ) i i := by
  have h := congr_fun₂ (scalar_centerEquivRootsOfUnity A) i i
  simpa [scalar_apply] using h

/-- Evaluating `centerEquivRootsOfUnity.symm ζ` as a matrix yields `scalar n ((ζ : ℂˣ) : ℂ)`. -/
@[simp]
theorem coe_centerEquivRootsOfUnity_symm [Nonempty n]
    (ζ : rootsOfUnity (Fintype.card n) ℂ) :
    ((centerEquivRootsOfUnity.symm ζ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      scalar n ((ζ : ℂˣ) : ℂ) := by
  simp [centerEquivRootsOfUnity]

/-- A central element of `SU(n, ℂ)` corresponds to `ζ : rootsOfUnity (Fintype.card n) ℂ` under
`centerEquivRootsOfUnity` if and only if its matrix is `scalar n ((ζ : ℂˣ) : ℂ)`. -/
theorem centerEquivRootsOfUnity_eq_iff [Nonempty n]
    {A : Subgroup.center (specialUnitaryGroup n ℂ)} {ζ : rootsOfUnity (Fintype.card n) ℂ} :
    centerEquivRootsOfUnity A = ζ ↔
      ((A : specialUnitaryGroup n ℂ) : Matrix n n ℂ) = scalar n ((ζ : ℂˣ) : ℂ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    exact (scalar_centerEquivRootsOfUnity A).symm
  · rw [← MulEquiv.eq_symm_apply]
    exact Subtype.ext <| Subtype.ext <| by rw [h, coe_centerEquivRootsOfUnity_symm]

/-- For nonempty index type `n`, the center of `SU(n, ℂ)` has order `Fintype.card n`. -/
theorem natCard_center [Nonempty n] :
    Nat.card (Subgroup.center (specialUnitaryGroup n ℂ)) = Fintype.card n := by
  rw [Nat.card_congr (centerEquivRootsOfUnity (n := n)).toEquiv, Complex.card_rootsOfUnity]

/-- Over `ℂ`, the center of `SU(n)` is finite: it is trivial when `n` is empty, and the group of
`card n`-th roots of unity otherwise. -/
instance finite_center : Finite (Subgroup.center (specialUnitaryGroup n ℂ)) := by
  cases isEmpty_or_nonempty n
  · infer_instance
  · exact Finite.of_equiv _ centerEquivRootsOfUnity.toEquiv.symm

end Complex

end specialUnitaryGroup

end Matrix
