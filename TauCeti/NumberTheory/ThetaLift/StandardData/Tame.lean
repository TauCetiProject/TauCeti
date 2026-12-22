/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
public import TauCeti.Topology.LocallyConstant.CompactSupport
import TauCeti.Topology.Algebra.Support.Extend
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix.LocallyConstant

/-!
# Local constancy and compact support of standard data

Let `O` be a subring of a commutative topological ring `A`, such as the integers of a finite
product of non-archimedean local fields. The standard row and column data of an integral matrix
`s` are extended by zero from integral matrices. They are locally constant when `O` is open and
the character `χ` of `O` is locally constant, and compactly supported when `O` is compact. Over an
open compact subring, for a locally constant `χ`, they are packaged as compactly supported locally
constant functions (`LocallyConstant.compactlySupported`) of the matrix entries. There the columns
of `s` have any index set `n`, with a splitting `σ : b ⊕ a ≃ n` for the row datum, and the column
datum of the identity matrix is the determinant datum `x ↦ χ(det x)⁻¹`.

A tame character is locally constant: its inverse on units is inflated from a character of the
residue ring along the reduction modulo a uniformizer, which is locally constant
(`MulChar.isLocallyConstant_of_comp_eq_inv`, `TauCeti.isLocallyConstant_of_ker_eq_span`).

## Main definitions

* `Subring.standardRowSchwartzBruhat`, `Subring.standardColSchwartzBruhat`: over an open compact
  subring, the standard data of a locally constant character, as compactly supported
  locally constant functions of the entries `(i, j) ↦ x i j` of a matrix `x`.
* `Subring.detSchwartzBruhat`: the determinant datum `x ↦ χ(det x)⁻¹` of square matrices.

## Main results

* `Subring.isLocallyConstant_standardRowDatum`, `Subring.isLocallyConstant_standardColDatum`:
  the standard data of a locally constant character over an open subring are locally constant.
* `Subring.hasCompactSupport_standardRowDatum`, `Subring.hasCompactSupport_standardColDatum`:
  over a compact subring the standard data have compact support.
* `Subring.standardRowSchwartzBruhat_apply_coe`, `Subring.standardColSchwartzBruhat_apply_coe`,
  `Subring.detSchwartzBruhat_apply_coe`: the values `χ(det (s; x))⁻¹`, `χ(det (s y))⁻¹` and
  `χ(det x)⁻¹` at integral matrices.
* `Subring.standardRowSchwartzBruhat_emptySum`: the row datum of a matrix without rows is the
  determinant datum.

The support of the column datum consists of matrices with an integral left inverse by
`Subring.exists_leftInverse_of_standardColDatum_ne_zero`.

## References

These results follow [ShortProof] and `New.stdColDatum_mem_schwartzBruhat`,
`New.stdRowDatum_mem` in grh-lean @72fead1, `grh/src/Lib/SiegelWeil/Tower/LineGaussSums.lean`
(Apache 2.0). Here the primitivity of the residue character is not needed. The splitting `σ` and the
determinant datum follow `New.stdRowDatum` and `New.stdColDatum`, the latter at the identity matrix
in `New.Exchange.equalRankThetaRatio`, in `src/Lib/SiegelWeil/Tower/LineGaussSums.lean` and
`src/New/Determinant/Exchange/LargeTriple.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open Matrix Set Topology

namespace Subring

variable {A C b a : Type*} [CommRing A] [TopologicalSpace A] [CommGroupWithZero C]
  [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a] {m : Type*} [Fintype m]
  (O : Subring A) (χ : MulChar O C) (s : Matrix b (b ⊕ a) O) (r : Matrix b m O)

/-- Over an open subring, the standard row datum of a locally constant character is locally
constant. -/
theorem isLocallyConstant_standardRowDatum [IsTopologicalRing A] (hO : IsOpen (O : Set A))
    (hχ : IsLocallyConstant χ) : IsLocallyConstant (O.standardRowDatum χ s) := by
  rw [standardRowDatum_def]
  -- An open additive subgroup is closed, so the integral matrices are open and closed.
  refine hO.isOpenEmbedding_subtypeVal.isLocallyConstant_extend_matrix_map
    (O.toAddSubgroup.isClosed_of_isOpen hO).isClosedEmbedding_subtypeVal.isClosed_range
    ((hχ.comp_continuous ?_).comp (·⁻¹))
  refine (continuous_matrix fun i j ↦ ?_).matrix_det
  cases i <;> simp only [fromRows_apply_inl, fromRows_apply_inr] <;> fun_prop

/-- Over an open subring, the standard column datum of a locally constant character is locally
constant. -/
theorem isLocallyConstant_standardColDatum [IsTopologicalRing A] (hO : IsOpen (O : Set A))
    (hχ : IsLocallyConstant χ) : IsLocallyConstant (O.standardColDatum χ r) := by
  rw [standardColDatum_def]
  refine hO.isOpenEmbedding_subtypeVal.isLocallyConstant_extend_matrix_map
    (O.toAddSubgroup.isClosed_of_isOpen hO).isClosedEmbedding_subtypeVal.isClosed_range
    ((hχ.comp_continuous ?_).comp (·⁻¹))
  exact (continuous_const.matrix_mul continuous_id).matrix_det

/-- Over a compact subring, the standard row datum has compact support. -/
theorem hasCompactSupport_standardRowDatum [R1Space A] (hO : IsCompact (O : Set A)) :
    HasCompactSupport (O.standardRowDatum χ s) := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hO
  rw [standardRowDatum_def]
  exact Continuous.hasCompactSupport_extend_zero_of_compactSpace
    (continuous_id.matrix_map continuous_subtypeVal) _

/-- Over a compact subring, the standard column datum has compact support. -/
theorem hasCompactSupport_standardColDatum [R1Space A] (hO : IsCompact (O : Set A)) :
    HasCompactSupport (O.standardColDatum χ r) := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hO
  rw [standardColDatum_def]
  exact Continuous.hasCompactSupport_extend_zero_of_compactSpace
    (continuous_id.matrix_map continuous_subtypeVal) _

end Subring

namespace Subring

variable {A C b a n : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [Semifield C]
  [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a] (O : Subring A)
  (hO : IsOpen (O : Set A)) (hOc : IsCompact (O : Set A)) (χ : MulChar O C)
  (hχ : IsLocallyConstant χ) (σ : b ⊕ a ≃ n) (s : Matrix b n O)

/-- Over an open compact subring `O`, the standard row datum of a locally constant character `χ`
as a compactly supported locally constant function of the entries `(i, j) ↦ x i j` of an `a × n`
matrix `x`, for a splitting `σ : b ⊕ a ≃ n`: it sends `x` to `χ(det (s; x))⁻¹` if `x` is
integral, and to `0` otherwise. The columns of the square matrix `(s; x)` are ordered by `σ`. -/
noncomputable def standardRowSchwartzBruhat :
    LocallyConstant.compactlySupported C (a × n → A) C :=
  LocallyConstant.compactlySupported.congrLeftₗ C C
    ((Homeomorph.piCurry.symm : Matrix a (b ⊕ a) A ≃ₜ (a × (b ⊕ a) → A)).trans
      (Homeomorph.piCongrLeft (Y := fun _ ↦ A) ((Equiv.refl a).prodCongr σ)))
    ⟨⟨O.standardRowDatum χ (s.submatrix id σ),
        O.isLocallyConstant_standardRowDatum χ _ hO hχ⟩,
      LocallyConstant.mem_compactlySupported.2 (O.hasCompactSupport_standardRowDatum χ _ hOc)⟩

/-- The standard row datum, read on the entries of a matrix. -/
theorem standardRowSchwartzBruhat_apply (x : a × n → A) :
    (O.standardRowSchwartzBruhat hO hOc χ hχ σ s : LocallyConstant (a × n → A) C) x =
      O.standardRowDatum χ (s.submatrix id σ) (Matrix.of fun i j ↦ x (i, σ j)) := by
  rw [standardRowSchwartzBruhat, LocallyConstant.compactlySupported.congrLeftₗ_apply]
  -- `Homeomorph.piCurry` curries `x`, and `Homeomorph.piCongrLeft` reindexes its columns by `σ`
  rfl

/-- At an integral matrix `x` the standard row datum is `χ(det (s; x))⁻¹`, with the columns
ordered by `σ`. -/
@[simp]
theorem standardRowSchwartzBruhat_apply_coe (x : Matrix a n O) :
    (O.standardRowSchwartzBruhat hO hOc χ hχ σ s : LocallyConstant (a × n → A) C)
        (fun p ↦ (x p.1 p.2 : A)) =
      (χ ((fromRows s x).submatrix id σ).det)⁻¹ := by
  have hx : (Matrix.of fun i j ↦ (x i (σ j) : A)) = (x.submatrix id σ).map Subtype.val := by
    ext
    simp
  have hs : fromRows (s.submatrix id σ) (x.submatrix id σ) = (fromRows s x).submatrix id σ := by
    ext (_ | _) _ <;> simp
  rw [standardRowSchwartzBruhat_apply, hx, standardRowDatum_map, hs]

/-- The standard row datum vanishes at a matrix with an entry outside `O`. -/
theorem standardRowSchwartzBruhat_eq_zero_of_notMem {x : a × n → A} {p : a × n} (hp : x p ∉ O) :
    (O.standardRowSchwartzBruhat hO hOc χ hχ σ s : LocallyConstant (a × n → A) C) x = 0 := by
  rw [standardRowSchwartzBruhat_apply]
  refine O.standardRowDatum_eq_zero_of_not_integral χ _ fun ⟨x₀, hx₀⟩ ↦ hp ?_
  have h := congrFun₂ hx₀ p.1 (σ.symm p.2)
  simp only [map_apply, of_apply, Equiv.apply_symm_apply, Prod.mk.eta] at h
  exact h ▸ (x₀ _ _).property

variable [Fintype n]

/-- Over an open compact subring `O`, the standard column datum of a locally constant character
`χ` as a compactly supported locally constant function of the entries `(i, j) ↦ y i j` of an
`n × b` matrix `y`: it sends `y` to `χ(det (s y))⁻¹` if `y` is integral, and to `0` otherwise. -/
noncomputable def standardColSchwartzBruhat :
    LocallyConstant.compactlySupported C (n × b → A) C :=
  LocallyConstant.compactlySupported.congrLeftₗ C C
    (Homeomorph.piCurry.symm : Matrix n b A ≃ₜ (n × b → A))
    ⟨⟨O.standardColDatum χ s, O.isLocallyConstant_standardColDatum χ s hO hχ⟩,
      LocallyConstant.mem_compactlySupported.2 (O.hasCompactSupport_standardColDatum χ s hOc)⟩

/-- The standard column datum, read on the entries of a matrix. -/
theorem standardColSchwartzBruhat_apply (y : n × b → A) :
    (O.standardColSchwartzBruhat hO hOc χ hχ s : LocallyConstant (n × b → A) C) y =
      O.standardColDatum χ s (Matrix.of fun i j ↦ y (i, j)) := by
  rw [standardColSchwartzBruhat, LocallyConstant.compactlySupported.congrLeftₗ_apply]
  -- `Homeomorph.piCurry` curries `y`
  rfl

/-- At an integral matrix `y` the standard column datum is `χ(det (s y))⁻¹`. -/
@[simp]
theorem standardColSchwartzBruhat_apply_coe (y : Matrix n b O) :
    (O.standardColSchwartzBruhat hO hOc χ hχ s : LocallyConstant (n × b → A) C)
        (fun p ↦ (y p.1 p.2 : A)) = (χ (s * y).det)⁻¹ := by
  have hy : (Matrix.of fun i j ↦ (y i j : A)) = y.map Subtype.val := by
    ext
    simp
  rw [standardColSchwartzBruhat_apply, hy, standardColDatum_map]

/-- The standard column datum vanishes at a matrix with an entry outside `O`. -/
theorem standardColSchwartzBruhat_eq_zero_of_notMem {y : n × b → A} {p : n × b} (hp : y p ∉ O) :
    (O.standardColSchwartzBruhat hO hOc χ hχ s : LocallyConstant (n × b → A) C) y = 0 := by
  rw [standardColSchwartzBruhat_apply]
  refine O.standardColDatum_eq_zero_of_not_integral χ _ fun ⟨y₀, hy₀⟩ ↦ hp ?_
  have h := congrFun₂ hy₀ p.1 p.2
  simp only [map_apply, of_apply, Prod.mk.eta] at h
  exact h ▸ (y₀ _ _).property

variable (n) [DecidableEq n]

/-- Over an open compact subring `O`, the **determinant datum** of a locally constant character
`χ`: the compactly supported locally constant function of the entries of an `n × n` matrix `x`
that is `χ(det x)⁻¹` if `x` is integral, and `0` otherwise. It is the standard column datum of the
identity matrix. -/
noncomputable def detSchwartzBruhat : LocallyConstant.compactlySupported C (n × n → A) C :=
  O.standardColSchwartzBruhat hO hOc χ hχ (1 : Matrix n n O)

/-- The determinant datum is the standard column datum of the identity matrix. -/
theorem detSchwartzBruhat_def :
    O.detSchwartzBruhat n hO hOc χ hχ =
      O.standardColSchwartzBruhat hO hOc χ hχ (1 : Matrix n n O) :=
  (rfl)

variable {n}

/-- At an integral matrix `x` the determinant datum is `χ(det x)⁻¹`. -/
@[simp]
theorem detSchwartzBruhat_apply_coe (x : Matrix n n O) :
    (O.detSchwartzBruhat n hO hOc χ hχ : LocallyConstant (n × n → A) C)
        (fun p ↦ (x p.1 p.2 : A)) = (χ x.det)⁻¹ := by
  rw [detSchwartzBruhat_def, standardColSchwartzBruhat_apply_coe, Matrix.one_mul]

/-- The determinant datum vanishes at a matrix with an entry outside `O`. -/
theorem detSchwartzBruhat_eq_zero_of_notMem {x : n × n → A} {p : n × n} (hp : x p ∉ O) :
    (O.detSchwartzBruhat n hO hOc χ hχ : LocallyConstant (n × n → A) C) x = 0 := by
  rw [detSchwartzBruhat_def, O.standardColSchwartzBruhat_eq_zero_of_notMem hO hOc χ hχ _ hp]

/-- The standard row datum of a matrix without rows is the determinant datum: with no rows on top,
`(s; x)` is `x`. -/
@[simp]
theorem standardRowSchwartzBruhat_emptySum [IsEmpty b] :
    O.standardRowSchwartzBruhat hO hOc χ hχ (Equiv.emptySum b n) s =
      O.detSchwartzBruhat n hO hOc χ hχ := by
  refine Subtype.ext (LocallyConstant.ext fun x ↦ ?_)
  by_cases hx : ∀ p, x p ∈ O
  · let x₀ : Matrix n n O := of fun i j ↦ ⟨x (i, j), hx (i, j)⟩
    have h_det : ((fromRows s x₀).submatrix id (Equiv.emptySum b n)).det = x₀.det := by
      rw [← det_submatrix_equiv_self (Equiv.emptySum b n) x₀]
      congr 1
      ext (i | i) j
      · exact isEmptyElim i
      · simp
    exact (O.standardRowSchwartzBruhat_apply_coe hO hOc χ hχ _ s x₀).trans
      ((congrArg (fun d ↦ (χ d)⁻¹) h_det).trans
        (O.detSchwartzBruhat_apply_coe hO hOc χ hχ x₀).symm)
  · obtain ⟨p, hp⟩ := not_forall.1 hx
    rw [O.standardRowSchwartzBruhat_eq_zero_of_notMem hO hOc χ hχ _ s hp,
      O.detSchwartzBruhat_eq_zero_of_notMem hO hOc χ hχ hp]

end Subring
