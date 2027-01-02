/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LineHyperplane
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing

import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.DotProduct.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The stabiliser of a line modulo the maximal ideal

Let `R` be a local ring with maximal ideal `𝔪` and residue field `k`, `K` a nontrivial `R`-algebra,
`ι` a finite index type with `n` elements and `i ∈ ι`. The **stabiliser of a line modulo `𝔪`**,
the parahoric subgroup `J ⊆ GL_ι(R) ⊆ GL_ι(K)` (`HeckeRing.GLn.lineParahoric`), is the image of the
parahoric subgroup `TauCeti.parahoricSubgroup τ 𝔪` of `GL_ι(R)` for the labelling `τ` that is `1`
at `i` and `0` elsewhere. It consists of the `g ∈ GL_ι(R)` whose `i`th column is congruent to a
multiple of `eᵢ`, that is whose reduction lies in the stabiliser `TauCeti.lineStabilizer k i` of
the line `k eᵢ`. As reduction maps `GL_ι(R)` onto `GL_ι(k)`, the index `[GL_ι(R) : J]` is that of
`TauCeti.lineStabilizer k i`, the number of lines in `kⁿ` when `k` is finite.

Now let `R` be a discrete valuation ring with uniformizer `ϖ`, `K` a field containing `R` in which
`ϖ` maps to `π`, and `t = diag(1, …, π, …, 1)` with `π` in position `i`. This file describes the
double cosets `J t J` and `J t⁻¹ J` and counts the cosets of `J t J` and of its inverse through a
given coset, which is the product `1_{J t J} ⋆ 1_{J t⁻¹ J}` in the Hecke algebra of `J`.

The conjugate `t J t⁻¹` is the preimage of the stabiliser `TauCeti.hyperplaneStabilizer k i` of the
hyperplane `xᵢ = 0`, and inverse transpose exchanges it with `J`, as it exchanges the two
stabilisers over `k` (`TauCeti.map_inverseTranspose_lineStabilizer`); hence
`[J : J ∩ d J d⁻¹] = [J : J ∩ d⁻¹ J d]` for every invertible diagonal matrix `d`, and
`[J : J ∩ t J t⁻¹] = [J : J ∩ t⁻¹ J t] = |k|^{n-1}`. The left cosets in `J t J` are the `u t J`
for the matrices `u` that are the identity off the `i`th row, whose `i`th row is a vector `w` of
residues with `wᵢ = 1`. A coset `t⁻¹ z` lies in `J t⁻¹ J` exactly when `z ∈ GL_ι(R)` and its
`(i, i)` entry is a unit. So the coefficient of `x` in `1_{J t J} ⋆ 1_{J t⁻¹ J}` counts the `w`
with `(u x)ᵢᵢ = ∑_b w_b x_{b i}` a unit. When `k` is finite with `q` elements, `J t J` and
`J t⁻¹ J` are unions of `q^{n-1}` left cosets of `J`, and the count is all `q^{n-1}` of the `w` if
`x ∈ J`, and `q^{n-1} - q^{n-2}` if `x ∈ GL_ι(R) ∖ J`, since then the residues of the `x_{b i}`,
`b ≠ i`, do not all vanish (`TauCeti.natCard_apply_eq_dotProduct_ne_zero`).

The indices here are natural numbers, `Subgroup.relIndex` and `Nat.card`, which are `0` for an
infinite quotient or set; so for an infinite residue field the formulas `|k|^{n-1}` and
`[GL_ι(R) : J] (|k| - 1) = |k|ⁿ - 1` are identities between such zero values (for `n ≥ 2`), not
counts.

## Main definitions

* `HeckeRing.GLn.lineParahoric R K i`: the stabiliser `J` of the line `k eᵢ` modulo the maximal
  ideal, as a subgroup of `GL_ι(K)`.

## Main results

* `HeckeRing.GLn.lineParahoric_le_integralGL`: `J` is contained in `GL_ι(R)`.
* `HeckeRing.GLn.mem_lineParahoric_iff`, `HeckeRing.GLn.map_mem_lineParahoric_iff`: `J` is the set
  of `g ∈ GL_ι(R)` with `g_{a i}` in the maximal ideal for `a ≠ i`.
* `HeckeRing.GLn.map_residue_mem_lineStabilizer_iff`,
  `HeckeRing.GLn.map_residue_mem_hyperplaneStabilizer_iff`: the reduction of `γ ∈ GL_ι(R)`
  stabilises the line `k eᵢ`, or the hyperplane `xᵢ = 0`, exactly when the entries `γ_{a i}`, or
  `γ_{i b}`, off the diagonal lie in the maximal ideal.
* `HeckeRing.GLn.relIndex_lineParahoric`, `HeckeRing.GLn.relIndex_lineParahoric_mul`: the index of
  `J` in `GL_ι(R)` is that of `TauCeti.lineStabilizer k i` in `GL_ι(k)`, and
  `[GL_ι(R) : J] (|k| - 1) = |k|ⁿ - 1`; for `k` finite with `q` elements, `[GL_ι(R) : J]` is the
  number `(qⁿ - 1) / (q - 1)` of lines in `kⁿ`.
* `HeckeRing.GLn.conjAct_smul_lineParahoric`, `HeckeRing.GLn.mem_conjAct_lineParahoric_iff`,
  `HeckeRing.GLn.map_mem_conjAct_lineParahoric_iff`: `t J t⁻¹` is the image of the parahoric
  subgroup for the reverse labelling, the set of `g ∈ GL_ι(R)` with `g_{i b}` in the maximal ideal
  for `b ≠ i`.
* `HeckeRing.GLn.map_inverseTranspose_lineParahoric`: inverse transpose carries `J` to `t J t⁻¹`.
* `HeckeRing.GLn.relIndex_conjAct_inv_lineParahoric_eq`: for every invertible diagonal matrix
  `d`, `[J : J ∩ d⁻¹ J d] = [J : J ∩ d J d⁻¹]`.
* `HeckeRing.GLn.relIndex_conjAct_lineParahoric`,
  `HeckeRing.GLn.relIndex_conjAct_inv_lineParahoric`: `[J : J ∩ t J t⁻¹] = [J : J ∩ t⁻¹ J t]` is
  `|k|^{n-1}`; for `k` finite with `q` elements, `J t J` and `J t⁻¹ J` are unions of `q^{n-1}` left
  cosets of `J`.
* `HeckeRing.GLn.inv_mul_mem_doubleCoset_inv_lineParahoric_iff`: `t⁻¹ z ∈ J t⁻¹ J` exactly when
  `z ∈ GL_ι(R)` has a unit `(i, i)` entry.
* `HeckeRing.GLn.sum_indicator_doubleCoset_inv_lineParahoric`: for `n ≥ 2` and representatives
  `g` of the finitely many cosets in `J t J`, the residue field is finite, with `q` elements say,
  and `∑_g 1_{J t⁻¹ J}(g⁻¹ x) = q^{n-2} (1_J(x) + (q - 1) 1_{GL_ι(R)}(x))`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), ch. 3, for double cosets and their decomposition into cosets.

The method, counting the cosets of `J t J` and of its inverse through a given coset with the
counts of linear forms over the residue field, follows grh-lean
(<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic PBC),
`Lib/Adelic/TraceFormula/LineStabiliser.lean` and `Lib/Adelic/TraceFormula/LineCount.lean`
(`New.lineStabilizer`, `New.lineRaise_lineLower`, `New.card_forms_missing_line`).
-/

public section

open Matrix IsLocalRing TauCeti Function
open scoped Pointwise

namespace HeckeRing.GLn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Matrices over the residue field -/

section Field

variable {k : Type*} [Field k] {i : ι}

/-- For `w` with `wᵢ = 1`, the matrix `1 - eᵢ (eᵢ - w)ᵀ` (`TauCeti.oneSubVecMulVecGL`), which
agrees with the identity off the `i`th row and whose `i`th row is `w`. Its determinant is `1`. -/
private noncomputable def rowUnipotent (w : {w : ι → k // w i = 1}) : GL ι k :=
  oneSubVecMulVecGL (-1) (Pi.single i 1) (Pi.single i 1 - (w : ι → k)) (by simp [w.property])

private theorem rowUnipotent_apply (w : {w : ι → k // w i = 1}) (a b : ι) :
    (rowUnipotent w : Matrix ι ι k) a b =
      if a = i then (w : ι → k) b else (1 : Matrix ι ι k) a b := by
  rw [rowUnipotent, coe_oneSubVecMulVecGL, Matrix.sub_apply, vecMulVec_apply]
  split_ifs with ha
  · subst ha
    by_cases hb : b = a
    · subst hb
      simp [w.property]
    · simp [one_apply_ne (Ne.symm hb), Pi.single_eq_of_ne hb]
  · simp [Pi.single_eq_of_ne ha]

/-- The `i`th row of `rowUnipotent w` is `w`. -/
private theorem single_vecMul_rowUnipotent (w : {w : ι → k // w i = 1}) :
    Pi.single i 1 ᵥ* (rowUnipotent w : Matrix ι ι k) = w := by
  ext b
  rw [single_one_vecMul, row_apply, rowUnipotent_apply, ite_eq_left rfl]

/-- `rowUnipotent w` fixes `eᵢ`. -/
private theorem rowUnipotent_mem_lineStabilizer (w : {w : ι → k // w i = 1}) :
    rowUnipotent w ∈ lineStabilizer k i :=
  mem_lineStabilizer_iff.mpr fun a ha ↦ by rw [rowUnipotent_apply, ite_eq_right ha, one_apply_ne ha]

/-- **Distinct `w` give distinct cosets.** If `rowUnipotent w * (rowUnipotent w')⁻¹` stabilises the
hyperplane `xᵢ = 0`, then `w = w'`. -/
private theorem eq_of_rowUnipotent_mul_inv_mem {w w' : {w : ι → k // w i = 1}}
    (h : rowUnipotent w * (rowUnipotent w')⁻¹ ∈ hyperplaneStabilizer k i) : w = w' := by
  set M := rowUnipotent w * (rowUnipotent w')⁻¹
  have hM : (rowUnipotent w : Matrix ι ι k) = (M : Matrix ι ι k) * rowUnipotent w' := by
    rw [← Units.val_mul, inv_mul_cancel_right]
  -- the `i`th rows satisfy `w = Mᵢᵢ w'`, and comparing `i`th entries gives `Mᵢᵢ = 1`
  have hrow : (w : ι → k) = (M : Matrix ι ι k) i i • (w' : ι → k) := by
    rw [← single_vecMul_rowUnipotent w, hM, ← vecMul_vecMul,
      single_vecMul_eq_of_mem_hyperplaneStabilizer h, smul_vecMul, single_vecMul_rowUnipotent]
  have hii : (M : Matrix ι ι k) i i = 1 := by
    simpa [w.property, w'.property] using (congrFun hrow i).symm
  rw [hii, one_smul] at hrow
  exact Subtype.ext hrow

/-- **Every coset is reached.** For `p` stabilising the line `k eᵢ`, some `rowUnipotent w * p`
stabilises the hyperplane `xᵢ = 0`. -/
private theorem exists_rowUnipotent_mul_mem {p : GL ι k} (hp : p ∈ lineStabilizer k i) :
    ∃ w : {w : ι → k // w i = 1}, rowUnipotent w * p ∈ hyperplaneStabilizer k i := by
  -- `w` is the `i`th row `φ` of `p⁻¹`, normalised to have `i`th entry `1`
  set d := ((p⁻¹ : GL ι k) : Matrix ι ι k) i i
  have hd : d ≠ 0 := apply_self_ne_zero_of_mem_lineStabilizer (inv_mem hp)
  set φ := Pi.single i 1 ᵥ* ((p⁻¹ : GL ι k) : Matrix ι ι k)
  have hφi : φ i = d := by simp only [φ, d, single_one_vecMul, row_apply]
  have hφ : φ ᵥ* (p : Matrix ι ι k) = Pi.single i 1 := by
    rw [vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]
  set w : {w : ι → k // w i = 1} :=
    ⟨d⁻¹ • φ, by rw [Pi.smul_apply, hφi, smul_eq_mul, inv_mul_cancel₀ hd]⟩
  refine ⟨w, mem_hyperplaneStabilizer_iff.mpr fun b hb ↦ ?_⟩
  have h : Pi.single i 1 ᵥ* ((rowUnipotent w * p : GL ι k) : Matrix ι ι k) =
      d⁻¹ • Pi.single i 1 := by
    rw [Units.val_mul, ← vecMul_vecMul, single_vecMul_rowUnipotent, smul_vecMul, hφ]
  have := congrFun h b
  rwa [single_one_vecMul, row_apply, Pi.smul_apply, Pi.single_eq_of_ne hb, smul_zero] at this

/-- The `(i, i)` entry of `rowUnipotent w * M` is `w ⬝ Mᵢ`, with `Mᵢ` the `i`th column. -/
private theorem rowUnipotent_mul_apply_self (w : {w : ι → k // w i = 1}) (M : Matrix ι ι k) :
    ((rowUnipotent w : Matrix ι ι k) * M) i i = (w : ι → k) ⬝ᵥ fun a ↦ M a i := by
  simp [Matrix.mul_apply, dotProduct, rowUnipotent_apply]

end Field

/-! ### The stabiliser of a line modulo the maximal ideal -/

section Defs

variable (R K : Type*) [CommRing R] [IsLocalRing R] [CommRing K] [Algebra R K] (i : ι)

/-- **The stabiliser `J` of the line `k eᵢ` modulo the maximal ideal**, as a subgroup of
`GL_ι(K)`: the image of the parahoric subgroup `TauCeti.parahoricSubgroup τ 𝔪` of `GL_ι(R)` for
the labelling `τ` that is `1` at `i` and `0` elsewhere. It consists of the `g ∈ GL_ι(R)` whose
`i`th column is congruent to a multiple of `eᵢ` (`HeckeRing.GLn.mem_lineParahoric_iff`), that is
whose reduction to the residue field `k` lies in the stabiliser `TauCeti.lineStabilizer k i` of the
line through `eᵢ` (`HeckeRing.GLn.map_residue_mem_lineStabilizer_iff`). It is the parahoric
subgroup of the lattice chain `Rⁿ ⊃ R eᵢ + 𝔪 Rⁿ`. -/
noncomputable def lineParahoric : Subgroup (GL ι K) :=
  (parahoricSubgroup (fun a ↦ if a = i then 1 else 0 : ι → ℕ) (maximalIdeal R)).map
    (GeneralLinearGroup.map (algebraMap R K))

/-- The defining equation of `lineParahoric`, for modules that import it: the definition is not
exposed. -/
theorem lineParahoric_def :
    lineParahoric R K i =
      (parahoricSubgroup (fun a ↦ if a = i then 1 else 0 : ι → ℕ) (maximalIdeal R)).map
        (GeneralLinearGroup.map (algebraMap R K)) :=
  (rfl)

variable {R K i}

/-- The stabiliser `J` of a line modulo the maximal ideal is contained in `GL_ι(R)`. -/
theorem lineParahoric_le_integralGL : lineParahoric R K i ≤ integralGL R K ι :=
  Subgroup.map_le_range _ _

/-- Membership in the parahoric subgroup of the labelling that is `1` at `i` and `0` elsewhere:
the entries `γ_{a i}`, `a ≠ i`, lie in the maximal ideal. -/
private theorem mem_parahoricSubgroup_column {γ : GL ι R} :
    γ ∈ parahoricSubgroup (fun a ↦ if a = i then 1 else 0 : ι → ℕ) (maximalIdeal R) ↔
      ∀ a, a ≠ i → (γ : Matrix ι ι R) a i ∈ maximalIdeal R := by
  rw [mem_parahoricSubgroup]
  refine ⟨fun h a ha ↦ h a i (by simp [ha]), fun h a b hab ↦ ?_⟩
  by_cases hb : b = i
  · subst hb
    exact h a fun ha ↦ by simp [ha] at hab
  · simp [hb] at hab

/-- Membership in the parahoric subgroup of the labelling that is `0` at `i` and `1` elsewhere:
the entries `γ_{i b}`, `b ≠ i`, lie in the maximal ideal. -/
private theorem mem_parahoricSubgroup_row {γ : GL ι R} :
    γ ∈ parahoricSubgroup (fun a ↦ if a = i then 0 else 1 : ι → ℕ) (maximalIdeal R) ↔
      ∀ b, b ≠ i → (γ : Matrix ι ι R) i b ∈ maximalIdeal R := by
  rw [mem_parahoricSubgroup]
  refine ⟨fun h b hb ↦ h i b (by simp [hb]), fun h a b hab ↦ ?_⟩
  by_cases ha : a = i
  · subst ha
    exact h b fun hb ↦ by simp [hb] at hab
  · simp only [ha, ↓reduceIte] at hab
    split_ifs at hab <;> omega

/-- **Membership in `J`**: `g ∈ J` exactly when `g` is the image of some
`γ ∈ GL_ι(R)` whose entries `γ_{a i}` with `a ≠ i` lie in the maximal ideal. -/
theorem mem_lineParahoric_iff {g : GL ι K} :
    g ∈ lineParahoric R K i ↔ ∃ γ : GL ι R, GeneralLinearGroup.map (algebraMap R K) γ = g ∧
      ∀ a, a ≠ i → (γ : Matrix ι ι R) a i ∈ maximalIdeal R := by
  simp only [lineParahoric, Subgroup.mem_map, mem_parahoricSubgroup_column]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨γ, h, hγ⟩, fun ⟨γ, h, hγ⟩ ↦ ⟨γ, hγ, h⟩⟩

/-- **Reduction stabilises the line `k eᵢ`** exactly when the entries `γ_{a i}`, `a ≠ i`, lie in
the maximal ideal. -/
theorem map_residue_mem_lineStabilizer_iff (γ : GL ι R) :
    GeneralLinearGroup.map (residue R) γ ∈ lineStabilizer (ResidueField R) i ↔
      ∀ a, a ≠ i → (γ : Matrix ι ι R) a i ∈ maximalIdeal R := by
  simp only [mem_lineStabilizer_iff, GeneralLinearGroup.map_apply, residue_eq_zero_iff]

/-- **Reduction stabilises the hyperplane `xᵢ = 0`** exactly when the entries `γ_{i b}`, `b ≠ i`,
lie in the maximal ideal. -/
theorem map_residue_mem_hyperplaneStabilizer_iff (γ : GL ι R) :
    GeneralLinearGroup.map (residue R) γ ∈ hyperplaneStabilizer (ResidueField R) i ↔
      ∀ b, b ≠ i → (γ : Matrix ι ι R) i b ∈ maximalIdeal R := by
  simp only [mem_hyperplaneStabilizer_iff, GeneralLinearGroup.map_apply, residue_eq_zero_iff]

/-- The parahoric subgroup underlying `J` is the preimage of `TauCeti.lineStabilizer k i` under
reduction. -/
private theorem parahoricSubgroup_eq_comap :
    parahoricSubgroup (fun a ↦ if a = i then 1 else 0 : ι → ℕ) (maximalIdeal R) =
      (lineStabilizer (ResidueField R) i).comap (GeneralLinearGroup.map (residue R)) := by
  ext γ
  rw [mem_parahoricSubgroup_column, Subgroup.mem_comap, map_residue_mem_lineStabilizer_iff]

variable [Nontrivial K]

/-- As `K` is nontrivial, the kernel of `R → K` is a proper ideal, so it lies in the maximal ideal;
hence the kernel of `GL_ι(R) → GL_ι(K)` lies in the parahoric subgroup underlying `J`. -/
private theorem ker_map_le_parahoricSubgroup :
    (GeneralLinearGroup.map (n := ι) (algebraMap R K)).ker ≤
      parahoricSubgroup (fun a ↦ if a = i then 1 else 0 : ι → ℕ) (maximalIdeal R) := by
  intro γ hγ
  refine mem_parahoricSubgroup_column.mpr fun a ha ↦ ?_
  have h := congrArg (fun g : GL ι K ↦ (g : Matrix ι ι K) a i) (MonoidHom.mem_ker.mp hγ)
  simp only [GeneralLinearGroup.map_apply, Units.val_one, one_apply_ne ha] at h
  exact le_maximalIdeal (RingHom.ker_ne_top _) (RingHom.mem_ker.mpr h)

/-- **Membership of an integral matrix in `J`**: the image of `γ ∈ GL_ι(R)` lies in `J` exactly
when the entries `γ_{a i}` with `a ≠ i` lie in the maximal ideal. The map `R → K` need not be
injective: its kernel lies in the maximal ideal. -/
@[simp]
theorem map_mem_lineParahoric_iff (γ : GL ι R) :
    GeneralLinearGroup.map (algebraMap R K) γ ∈ lineParahoric R K i ↔
      ∀ a, a ≠ i → (γ : Matrix ι ι R) a i ∈ maximalIdeal R := by
  rw [← Subgroup.mem_comap, lineParahoric, Subgroup.comap_map_eq,
    sup_eq_left.mpr ker_map_le_parahoricSubgroup, mem_parahoricSubgroup_column]

/-- The index of `J` in `GL_ι(R)` is the index of the stabiliser of the line `k eᵢ` in `GL_ι(k)`.
-/
theorem relIndex_lineParahoric :
    (lineParahoric R K i).relIndex (integralGL R K ι) =
      (lineStabilizer (ResidueField R) i).index := by
  rw [lineParahoric, integralGL, MonoidHom.range_eq_map, Subgroup.relIndex_map_map,
    sup_eq_left.mpr ker_map_le_parahoricSubgroup, top_sup_eq, Subgroup.relIndex_top_right,
    parahoricSubgroup_eq_comap, Subgroup.index_comap_of_surjective _
      (GeneralLinearGroup.map_surjective (residue R) residue_surjective)]

/-- **The index of `J`** in `GL_ι(R)`, stated without division:
`[GL_ι(R) : J] (|k| - 1) = |k|ⁿ - 1`. For `k` finite with `q` elements, `[GL_ι(R) : J]` is the
number `(qⁿ - 1) / (q - 1)` of lines in `kⁿ`; for `k` infinite both sides are `0`. -/
theorem relIndex_lineParahoric_mul :
    (lineParahoric R K i).relIndex (integralGL R K ι) * (Nat.card (ResidueField R) - 1) =
      Nat.card (ResidueField R) ^ Fintype.card ι - 1 := by
  rw [relIndex_lineParahoric, index_lineStabilizer_mul i]

omit [Nontrivial K] in
variable (R K i) in
/-- For a finite residue field, `J` has finite index in `GL_ι(R)`. -/
theorem isFiniteRelIndex_lineParahoric [Finite (ResidueField R)] :
    (lineParahoric R K i).IsFiniteRelIndex (integralGL R K ι) := by
  cases subsingleton_or_nontrivial K
  · -- over the zero ring `GL_ι(K)` is trivial
    have : Subsingleton (Matrix ι ι K) := inferInstanceAs (Subsingleton (ι → ι → K))
    exact ⟨Subgroup.index_ne_zero_of_finite⟩
  · exact ⟨by rw [relIndex_lineParahoric]; exact Subgroup.index_ne_zero_of_finite⟩

end Defs

section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K]
  [Algebra R K] {ϖ : R} {π : Kˣ} {i : ι}

omit [Fintype ι] in
/-- `t = diag(1, …, π, …, 1)` is the diagonal matrix that is `π` at `i` and `1` elsewhere. -/
private theorem mulSingle_eq_ite : (Pi.mulSingle i π : ι → Kˣ) = fun a ↦ if a = i then π else 1 :=
  funext fun a ↦ Pi.mulSingle_apply i π a

/-- Conjugating `γ ∈ GL_ι(R)` by `t⁻¹` divides the entries `γ_{i b}` by `π` and multiplies the
entries `γ_{a i}` by `π`; if the `γ_{i b}`, `b ≠ i`, lie in the maximal ideal, the result lies in
`J`. -/
private theorem inv_mul_map_mul_mem_lineParahoric (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {γ : GL ι R}
    (hrow : ∀ b, b ≠ i → (γ : Matrix ι ι R) i b ∈ maximalIdeal R) :
    (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ *
      GeneralLinearGroup.diagonal (Pi.mulSingle i π) ∈ lineParahoric R K i := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ
  have hint : (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹ *
      GeneralLinearGroup.map (algebraMap R K) γ * GeneralLinearGroup.diagonal (Pi.mulSingle i π) ∈
        integralGL R K ι := by
    rw [mulSingle_eq_ite]
    exact diagGL_inv_mul_map_mul_mem_integralGL hπ (· = i) fun a b ha hb ↦ by
      subst ha
      exact Ideal.mem_span_singleton.1 (hϖ.maximalIdeal_eq ▸ hrow b hb)
  obtain ⟨γ', hγ'⟩ := hint
  rw [← hγ', map_mem_lineParahoric_iff]
  -- the entry `(a, i)` of `t⁻¹ γ t` is `γ_{a i} π`
  intro a ha
  have h := congrArg (fun g : GL ι K ↦ (g : Matrix ι ι K) a i) hγ'
  simp only [GeneralLinearGroup.map_apply, diagGL_inv_mul_mul_apply, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne ha, inv_one, Units.val_one, one_mul, ← hπ, ← map_mul] at h
  rw [hinj h]
  exact Ideal.mul_mem_left _ _ (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ)

/-- Conjugating `γ ∈ GL_ι(R)` by `t` multiplies the entries `γ_{i b}` by `π` and divides the
entries `γ_{a i}` by `π`; if the `γ_{a i}`, `a ≠ i`, lie in the maximal ideal, the result lies in
`GL_ι(R)` with its entries `(i, b)`, `b ≠ i`, in the maximal ideal. Up to the scalar `π`, `t⁻¹` is
the diagonal matrix that is `1` at `i` and `π` elsewhere, and the scalar cancels. -/
private theorem exists_map_eq_mul_map_mul_inv (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {γ : GL ι R} (hcol : ∀ a, a ≠ i → (γ : Matrix ι ι R) a i ∈ maximalIdeal R) :
    ∃ γ' : GL ι R, GeneralLinearGroup.map (algebraMap R K) γ' =
      GeneralLinearGroup.diagonal (Pi.mulSingle i π) * GeneralLinearGroup.map (algebraMap R K) γ *
        (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹ ∧
      ∀ b, b ≠ i → (γ' : Matrix ι ι R) i b ∈ maximalIdeal R := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ
  set t := GeneralLinearGroup.diagonal (Pi.mulSingle i π) with ht
  -- the diagonal matrix that is `1` at `i` and `π` elsewhere is the scalar `π` times `t⁻¹`
  have hs : GeneralLinearGroup.diagonal (fun a ↦ if a ≠ i then π else 1) =
      GeneralLinearGroup.scalar ι π * t⁻¹ := by
    rw [← map_inv, ← diagGL_const_mul]
    congr 1
    funext a
    by_cases ha : a = i <;> simp [ha]
  -- so conjugating by it is conjugating by `t⁻¹`, as the scalar is central
  have hconj : t * GeneralLinearGroup.map (algebraMap R K) γ * t⁻¹ =
      (GeneralLinearGroup.diagonal fun a ↦ if a ≠ i then π else 1)⁻¹ *
        GeneralLinearGroup.map (algebraMap R K) γ *
          GeneralLinearGroup.diagonal (fun a ↦ if a ≠ i then π else 1) := by
    rw [hs, _root_.mul_inv_rev, inv_inv]
    simp only [mul_assoc]
    rw [← mul_assoc _ (GeneralLinearGroup.scalar ι π), ← GeneralLinearGroup.scalar_commute,
      mul_assoc, inv_mul_cancel_left]
  have hint : t * GeneralLinearGroup.map (algebraMap R K) γ * t⁻¹ ∈ integralGL R K ι := by
    rw [hconj]
    exact diagGL_inv_mul_map_mul_mem_integralGL hπ (· ≠ i) fun a b ha hb ↦ by
      rw [not_not] at hb
      subst hb
      exact Ideal.mem_span_singleton.1 (hϖ.maximalIdeal_eq ▸ hcol a ha)
  obtain ⟨γ', hγ'⟩ := hint
  refine ⟨γ', hγ', fun b hb ↦ ?_⟩
  -- the entry `(i, b)` of `t γ t⁻¹` is `π γ_{i b}`
  have h := congrArg (fun g : GL ι K ↦ (g : Matrix ι ι K) i b) hγ'
  simp only [ht, GeneralLinearGroup.map_apply, diagGL_mul_mul_inv_apply, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne hb, inv_one, Units.val_one, mul_one, ← hπ, ← map_mul] at h
  rw [hinj h]
  exact Ideal.mul_mem_right _ _ (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ)

/-- **The conjugate `t J t⁻¹`**, for `t = diag(1, …, π, …, 1)` with `π` in position `i`, is the
image of the parahoric subgroup `TauCeti.parahoricSubgroup τ 𝔪` of `GL_ι(R)` for the labelling `τ`
that is `0` at `i` and `1` elsewhere: the set of `g ∈ GL_ι(R)` whose entries `g_{i b}`, `b ≠ i`,
lie in the maximal ideal, the stabiliser of the hyperplane `xᵢ = 0` modulo the maximal ideal. -/
theorem conjAct_smul_lineParahoric (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) • lineParahoric R K i =
      (parahoricSubgroup (fun a ↦ if a = i then 0 else 1 : ι → ℕ) (maximalIdeal R)).map
        (GeneralLinearGroup.map (algebraMap R K)) := by
  ext g
  rw [Subgroup.mem_conjAct_smul_iff, Subgroup.mem_map]
  simp_rw [mem_parahoricSubgroup_row]
  constructor
  · intro h
    obtain ⟨γ, hγ, hcol⟩ := mem_lineParahoric_iff.mp h
    obtain ⟨γ', hγ'g, hrow⟩ := exists_map_eq_mul_map_mul_inv hϖ hπ hcol
    exact ⟨γ', hrow, by rw [hγ'g, hγ]; group⟩
  · rintro ⟨γ, hrow, rfl⟩
    exact inv_mul_map_mul_mem_lineParahoric hϖ hπ hrow

/-- **Membership in `t J t⁻¹`**: `g ∈ t J t⁻¹` exactly when `g` is the image of some
`γ ∈ GL_ι(R)` whose entries `γ_{i b}` with `b ≠ i` lie in the maximal ideal. -/
theorem mem_conjAct_lineParahoric_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {g : GL ι K} :
    g ∈ ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) • lineParahoric R K i ↔
      ∃ γ : GL ι R, GeneralLinearGroup.map (algebraMap R K) γ = g ∧
        ∀ b, b ≠ i → (γ : Matrix ι ι R) i b ∈ maximalIdeal R := by
  simp only [conjAct_smul_lineParahoric hϖ hπ, Subgroup.mem_map, mem_parahoricSubgroup_row]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨γ, h, hγ⟩, fun ⟨γ, h, hγ⟩ ↦ ⟨γ, hγ, h⟩⟩

/-- **Membership of an integral matrix in `t J t⁻¹`**: the image of `γ ∈ GL_ι(R)` lies in
`t J t⁻¹` exactly when the entries `γ_{i b}` with `b ≠ i` lie in the maximal ideal. -/
theorem map_mem_conjAct_lineParahoric_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (γ : GL ι R) :
    GeneralLinearGroup.map (algebraMap R K) γ ∈
        ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) • lineParahoric R K i ↔
      ∀ b, b ≠ i → (γ : Matrix ι ι R) i b ∈ maximalIdeal R := by
  rw [conjAct_smul_lineParahoric hϖ hπ, Subgroup.mem_map_iff_mem (GeneralLinearGroup.map_injective
    (IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ)), mem_parahoricSubgroup_row]

/-- Inverse transpose carries the stabiliser of the line `k eᵢ` modulo the maximal ideal onto its
conjugate `t J t⁻¹`, the stabiliser of the hyperplane `xᵢ = 0`. -/
theorem map_inverseTranspose_lineParahoric (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (lineParahoric R K i).map
        (GeneralLinearGroup.inverseTranspose : GL ι K ≃* GL ι K).toMonoidHom =
      ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) • lineParahoric R K i := by
  ext g
  rw [Subgroup.mem_map_equiv, GeneralLinearGroup.inverseTranspose_symm, mem_lineParahoric_iff,
    mem_conjAct_lineParahoric_iff hϖ hπ]
  have hmap (γ : GL ι R) :
      GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.inverseTranspose γ) =
        GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map (algebraMap R K) γ) :=
    Matrix.GeneralLinearGroup.map_inverseTranspose (algebraMap R K) γ
  have hred (γ : GL ι R) :
      GeneralLinearGroup.map (residue R) (GeneralLinearGroup.inverseTranspose γ) =
        GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map (residue R) γ) :=
    Matrix.GeneralLinearGroup.map_inverseTranspose (residue R) γ
  -- over the residue field, inverse transpose exchanges the line and the hyperplane stabilisers
  have hPQ := map_inverseTranspose_lineStabilizer (K := ResidueField R) i
  constructor
  · rintro ⟨γ, hγ, hcol⟩
    refine ⟨GeneralLinearGroup.inverseTranspose γ, by
      rw [hmap, hγ, GeneralLinearGroup.inverseTranspose_inverseTranspose],
      (map_residue_mem_hyperplaneStabilizer_iff _).mp ?_⟩
    rw [hred, ← hPQ]
    exact Subgroup.mem_map_of_mem _ ((map_residue_mem_lineStabilizer_iff γ).mpr hcol)
  · rintro ⟨γ, rfl, hrow⟩
    refine ⟨GeneralLinearGroup.inverseTranspose γ, hmap γ,
      (map_residue_mem_lineStabilizer_iff _).mp ?_⟩
    have hQ := (map_residue_mem_hyperplaneStabilizer_iff γ).mpr hrow
    rw [← hPQ, Subgroup.mem_map_equiv, GeneralLinearGroup.inverseTranspose_symm] at hQ
    rwa [hred]

/-- **`J d J` and `J d⁻¹ J` have the same degree** for every invertible diagonal matrix `d`:
`[J : J ∩ d⁻¹ J d] = [J : J ∩ d J d⁻¹]`. Inverse transpose sends `d` to `d⁻¹` and `J` to `t J t⁻¹`
(`HeckeRing.GLn.map_inverseTranspose_lineParahoric`), so it carries `[J : J ∩ d J d⁻¹]` to
`[t J t⁻¹ : t J t⁻¹ ∩ d⁻¹ t J t⁻¹ d]`, which is `[J : J ∩ d⁻¹ J d]` after conjugating by `t⁻¹`, as
`t` commutes with `d`. The uniformizer enters only through `t`; for `d = t` this is the equality of
the degrees of `J t J` and `J t⁻¹ J`. -/
theorem relIndex_conjAct_inv_lineParahoric_eq (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (d : ι → Kˣ) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal d)⁻¹ •
        lineParahoric R K i).relIndex (lineParahoric R K i) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal d) •
          lineParahoric R K i).relIndex (lineParahoric R K i) := by
  have hσJ := map_inverseTranspose_lineParahoric (i := i) hϖ hπ
  -- inverse transpose carries `d J d⁻¹` to `d⁻¹ (t J t⁻¹) d`
  have hσ : (ConjAct.toConjAct (GeneralLinearGroup.diagonal d) • lineParahoric R K i).map
        (GeneralLinearGroup.inverseTranspose : GL ι K ≃* GL ι K).toMonoidHom =
      ConjAct.toConjAct (GeneralLinearGroup.diagonal d)⁻¹ •
        ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) •
          lineParahoric R K i := by
    have hd : GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.diagonal d) =
        (GeneralLinearGroup.diagonal d)⁻¹ := by
      rw [inverseTranspose_diagGL, ← map_inv, Pi.inv_def]
    ext g
    rw [← hσJ, Subgroup.mem_map_equiv, Subgroup.mem_conjAct_smul_iff,
      Subgroup.mem_conjAct_smul_iff, Subgroup.mem_map_equiv,
      GeneralLinearGroup.inverseTranspose_symm, inv_inv, map_mul, map_mul, map_inv, hd, inv_inv]
  -- `t` commutes with `d`
  have hcomm : (GeneralLinearGroup.diagonal d)⁻¹ * GeneralLinearGroup.diagonal (Pi.mulSingle i π) =
      GeneralLinearGroup.diagonal (Pi.mulSingle i π) * (GeneralLinearGroup.diagonal d)⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, mul_comm]
  rw [← Subgroup.relIndex_map_map_of_injective
      (f := (GeneralLinearGroup.inverseTranspose : GL ι K ≃* GL ι K).toMonoidHom)
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal d) • lineParahoric R K i)
      (lineParahoric R K i) (GeneralLinearGroup.inverseTranspose (n := ι) (A := K)).injective,
    hσ, hσJ, smul_smul, ← ConjAct.toConjAct_mul, hcomm, ConjAct.toConjAct_mul, ← smul_smul,
    Subgroup.relIndex_pointwise_smul]

variable (R) in
/-- A lift to `GL_ι(R)` of an element of `GL_ι(k)`. -/
private noncomputable def liftGL : GL ι (ResidueField R) → GL ι R :=
  surjInv (GeneralLinearGroup.map_surjective (residue R) residue_surjective)

private theorem map_residue_liftGL (p : GL ι (ResidueField R)) :
    GeneralLinearGroup.map (residue R) (liftGL R p) = p :=
  surjInv_eq _ p

variable (R) in
/-- The representatives `u t` of the left cosets of `J` in `J t J`, for `u` lifting the inverse
of `rowUnipotent w`. -/
private noncomputable def cosetRep (π : Kˣ) (i : ι)
    (w : {w : ι → ResidueField R // w i = 1}) : GL ι K :=
  GeneralLinearGroup.map (algebraMap R K) (liftGL R (rowUnipotent w)⁻¹) *
    GeneralLinearGroup.diagonal (Pi.mulSingle i π)

private theorem map_liftGL_inv_rowUnipotent_mem (w : {w : ι → ResidueField R // w i = 1}) :
    GeneralLinearGroup.map (algebraMap R K) (liftGL R (rowUnipotent w)⁻¹) ∈
      lineParahoric R K i :=
  mem_lineParahoric_iff.mpr ⟨_, rfl, (map_residue_mem_lineStabilizer_iff _).mp (by
    rw [map_residue_liftGL]
    exact inv_mem (rowUnipotent_mem_lineStabilizer w))⟩

/-- **The coset decomposition of `J t J`**: the `cosetRep w` are representatives of the distinct
left cosets of `J` in `J t J`. -/
private theorem isCosetSystem_cosetRep (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    Subgroup.IsCosetSystem (lineParahoric R K i) (lineParahoric R K i)
      (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) (cosetRep R π i) := by
  set J := lineParahoric R K i
  set t := GeneralLinearGroup.diagonal (Pi.mulSingle i π) with ht
  refine ⟨fun w ↦ DoubleCoset.mem_doubleCoset.mpr ⟨_, map_liftGL_inv_rowUnipotent_mem w, 1,
    J.one_mem, by rw [cosetRep, mul_one]⟩, fun x hx ↦ ?_, fun w w' h ↦ ?_⟩
  · -- `x = a t b`; choose `w` with `rowUnipotent w` straightening the reduction of `a`
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    obtain ⟨γ, rfl, hcol⟩ := mem_lineParahoric_iff.mp ha
    obtain ⟨w, hw⟩ := exists_rowUnipotent_mul_mem ((map_residue_mem_lineStabilizer_iff γ).mpr hcol)
    have hconj : (GeneralLinearGroup.map (algebraMap R K) (liftGL R (rowUnipotent w)⁻¹))⁻¹ *
        GeneralLinearGroup.map (algebraMap R K) γ ∈ ConjAct.toConjAct t • J := by
      refine (mem_conjAct_lineParahoric_iff hϖ hπ).mpr
        ⟨(liftGL R (rowUnipotent w)⁻¹)⁻¹ * γ, by rw [map_mul, map_inv], ?_⟩
      refine (map_residue_mem_hyperplaneStabilizer_iff _).mp ?_
      rwa [map_mul, map_inv, map_residue_liftGL, inv_inv]
    rw [Subgroup.mem_conjAct_smul_iff] at hconj
    refine Set.mem_iUnion.mpr ⟨w, mem_leftCoset_iff _ |>.mpr ?_⟩
    have heq : (cosetRep R π i w)⁻¹ * (GeneralLinearGroup.map (algebraMap R K) γ * t * b) =
        t⁻¹ * ((GeneralLinearGroup.map (algebraMap R K) (liftGL R (rowUnipotent w)⁻¹))⁻¹ *
          GeneralLinearGroup.map (algebraMap R K) γ) * t * b := by
      rw [cosetRep, ← ht]
      group
    rw [SetLike.mem_coe, heq]
    exact J.mul_mem hconj hb
  · -- equal cosets force `rowUnipotent w (rowUnipotent w')⁻¹` to fix the hyperplane `xᵢ = 0`
    have h' := QuotientGroup.eq.mp h
    have hconj : (GeneralLinearGroup.map (algebraMap R K) (liftGL R (rowUnipotent w)⁻¹))⁻¹ *
        GeneralLinearGroup.map (algebraMap R K) (liftGL R (rowUnipotent w')⁻¹) ∈
          ConjAct.toConjAct t • J := by
      have heq : (cosetRep R π i w)⁻¹ * cosetRep R π i w' = t⁻¹ *
          ((GeneralLinearGroup.map (algebraMap R K) (liftGL R (rowUnipotent w)⁻¹))⁻¹ *
            GeneralLinearGroup.map (algebraMap R K) (liftGL R (rowUnipotent w')⁻¹)) * t := by
        rw [cosetRep, cosetRep, ← ht]
        group
      rw [Subgroup.mem_conjAct_smul_iff, ← heq]
      exact h'
    rw [← map_inv, ← map_mul, map_mem_conjAct_lineParahoric_iff hϖ hπ] at hconj
    refine eq_of_rowUnipotent_mul_inv_mem ?_
    have := (map_residue_mem_hyperplaneStabilizer_iff _).mpr hconj
    rwa [map_mul, map_inv, map_residue_liftGL, map_residue_liftGL, inv_inv] at this

/-- **`[J : J ∩ t J t⁻¹] = |k|^{n-1}`**, where `k` is the residue field and `n = |ι|`. For `k`
finite with `q` elements, `J t J` is the union of `q^{n-1}` left cosets of `J`, one for each
vector `w` of residues with `wᵢ = 1`; for `k` infinite and `n ≥ 2` both sides are `0`. -/
theorem relIndex_conjAct_lineParahoric (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) •
        lineParahoric R K i).relIndex (lineParahoric R K i) =
      Nat.card (ResidueField R) ^ (Fintype.card ι - 1) := by
  rw [← (isCosetSystem_cosetRep hϖ hπ).natCard_eq_relIndex, natCard_apply_eq]

/-- **`[J : J ∩ t⁻¹ J t] = |k|^{n-1}`**: for `k` finite with `q` elements, `J t⁻¹ J` is the union
of `q^{n-1}` left cosets of `J`. -/
theorem relIndex_conjAct_inv_lineParahoric (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹ •
        lineParahoric R K i).relIndex (lineParahoric R K i) =
      Nat.card (ResidueField R) ^ (Fintype.card ι - 1) := by
  rw [relIndex_conjAct_inv_lineParahoric_eq hϖ hπ, relIndex_conjAct_lineParahoric hϖ hπ]

/-- **The double coset `J t⁻¹ J`**: `t⁻¹ z ∈ J t⁻¹ J` exactly when `z ∈ GL_ι(R)` and its `(i, i)`
entry is a unit. -/
theorem inv_mul_mem_doubleCoset_inv_lineParahoric_iff (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {z : GL ι K} :
    (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹ * z ∈
        DoubleCoset.doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹
          (lineParahoric R K i) (lineParahoric R K i) ↔
      ∃ ξ : GL ι R, GeneralLinearGroup.map (algebraMap R K) ξ = z ∧
        IsUnit ((ξ : Matrix ι ι R) i i) := by
  set J := lineParahoric R K i
  set t := GeneralLinearGroup.diagonal (Pi.mulSingle i π)
  constructor
  · -- `z = (t a t⁻¹) b`, a product of a matrix with `i`th row and one with `i`th column
    -- vanishing off the diagonal modulo the maximal ideal
    rintro hz
    obtain ⟨a, ha, b, hb, h⟩ := DoubleCoset.mem_doubleCoset.mp hz
    have hta : t * a * t⁻¹ ∈ ConjAct.toConjAct t • J := by
      rw [Subgroup.mem_conjAct_smul_iff]
      simpa [mul_assoc] using ha
    obtain ⟨γ₁, hγ₁, hrow⟩ := (mem_conjAct_lineParahoric_iff hϖ hπ).mp hta
    obtain ⟨γ₂, hγ₂, hcol⟩ := mem_lineParahoric_iff.mp hb
    refine ⟨γ₁ * γ₂, ?_, ?_⟩
    · rw [map_mul, hγ₁, hγ₂, ← inv_mul_eq_iff_eq_mul.mpr h.symm]
      group
    · rw [← residue_ne_zero_iff_isUnit, ← GeneralLinearGroup.map_apply, map_mul]
      exact mul_apply_self_ne_zero_of_mem_hyperplaneStabilizer
        ((map_residue_mem_hyperplaneStabilizer_iff γ₁).mpr hrow)
        ((map_residue_mem_lineStabilizer_iff γ₂).mpr hcol)
  · -- conversely `z = u (u⁻¹ z)`, with `u` lifting a matrix stabilising the hyperplane `xᵢ = 0`
    rintro ⟨ξ, rfl, hξ⟩
    rw [← residue_ne_zero_iff_isUnit, ← GeneralLinearGroup.map_apply] at hξ
    obtain ⟨p', hp', hp'ξ⟩ := exists_mem_hyperplaneStabilizer_inv_mul_mem hξ
    have hu : GeneralLinearGroup.map (algebraMap R K) (liftGL R p') ∈ ConjAct.toConjAct t • J :=
      (map_mem_conjAct_lineParahoric_iff hϖ hπ _).mpr
        ((map_residue_mem_hyperplaneStabilizer_iff _).mp (by rw [map_residue_liftGL]; exact hp'))
    rw [Subgroup.mem_conjAct_smul_iff] at hu
    have hv : GeneralLinearGroup.map (algebraMap R K) ((liftGL R p')⁻¹ * ξ) ∈ J :=
      mem_lineParahoric_iff.mpr ⟨_, rfl, (map_residue_mem_lineStabilizer_iff _).mp
        (by rw [map_mul, map_inv, map_residue_liftGL]; exact hp'ξ)⟩
    refine DoubleCoset.mem_doubleCoset.mpr ⟨_, hu, _, hv, ?_⟩
    rw [map_mul, map_inv]
    group

/-- **The coset criterion.** For `x ∈ GL_ι(R)` with `i`th column `v` of residues,
`(u t)⁻¹ x ∈ J t⁻¹ J` for the representative `u t = cosetRep w` exactly when `w ⬝ v ≠ 0`. -/
private theorem cosetRep_inv_mul_mem_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (ξ₀ : GL ι R) (w : {w : ι → ResidueField R // w i = 1}) :
    (cosetRep R π i w)⁻¹ * GeneralLinearGroup.map (algebraMap R K) ξ₀ ∈
        DoubleCoset.doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹
          (lineParahoric R K i) (lineParahoric R K i) ↔
      ((w : ι → ResidueField R) ⬝ᵥ fun a ↦ residue R ((ξ₀ : Matrix ι ι R) a i)) ≠ 0 := by
  have hinj : Injective (GeneralLinearGroup.map (n := ι) (algebraMap R K)) :=
    GeneralLinearGroup.map_injective
      (IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ)
  -- `(u t)⁻¹ x = t⁻¹ (u⁻¹ x)` with `u⁻¹ x ∈ GL_ι(R)`, whose reduction is `rowUnipotent w * x`
  have hred : GeneralLinearGroup.map (residue R) ((liftGL R (rowUnipotent w)⁻¹)⁻¹ * ξ₀) =
      rowUnipotent w * GeneralLinearGroup.map (residue R) ξ₀ := by
    rw [map_mul, map_inv, map_residue_liftGL, inv_inv]
  rw [cosetRep, _root_.mul_inv_rev, mul_assoc, inv_mul_mem_doubleCoset_inv_lineParahoric_iff hϖ hπ]
  constructor
  · rintro ⟨ξ, hξ, hunit⟩
    rw [← map_inv, ← map_mul] at hξ
    rw [hinj hξ, ← residue_ne_zero_iff_isUnit, ← GeneralLinearGroup.map_apply, hred, Units.val_mul,
      rowUnipotent_mul_apply_self] at hunit
    simpa [GeneralLinearGroup.map_apply] using hunit
  · intro h
    refine ⟨(liftGL R (rowUnipotent w)⁻¹)⁻¹ * ξ₀, by rw [map_mul, map_inv], ?_⟩
    rw [← residue_ne_zero_iff_isUnit, ← GeneralLinearGroup.map_apply, hred, Units.val_mul,
      rowUnipotent_mul_apply_self]
    simpa [GeneralLinearGroup.map_apply] using h

open Classical in
/-- **The count of cosets.** For a residue field with `q` elements, the number of representatives
`u t` of the cosets in `J t J` with `(u t)⁻¹ x ∈ J t⁻¹ J` is `q^{n-1}` for `x ∈ J`,
`q^{n-1} - q^{n-2}` for `x ∈ GL_ι(R) ∖ J` and `0` for `x ∉ GL_ι(R)`, with the `Nat.card`
conventions if the residue field is infinite. -/
private theorem natCard_cosetRep_inv_mul_mem (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (x : GL ι K) :
    Nat.card {w // (cosetRep R π i w)⁻¹ * x ∈ DoubleCoset.doubleCoset
        (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹ (lineParahoric R K i)
          (lineParahoric R K i)} =
      if x ∈ lineParahoric R K i then Nat.card (ResidueField R) ^ (Fintype.card ι - 1)
      else if x ∈ integralGL R K ι then
        Nat.card (ResidueField R) ^ (Fintype.card ι - 1) -
          Nat.card (ResidueField R) ^ (Fintype.card ι - 2)
      else 0 := by
  by_cases hx : x ∈ integralGL R K ι
  · obtain ⟨ξ₀, rfl⟩ := hx
    set v : ι → ResidueField R := fun a ↦ residue R ((ξ₀ : Matrix ι ι R) a i)
    rw [Nat.card_congr ((Equiv.subtypeEquivRight (cosetRep_inv_mul_mem_iff hϖ hπ ξ₀)).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (fun w : ι → ResidueField R ↦ w i = 1)
          fun w ↦ w ⬝ᵥ v ≠ 0)),
      ite_eq_left (c := GeneralLinearGroup.map (algebraMap R K) ξ₀ ∈ integralGL R K ι) ⟨ξ₀, rfl⟩]
    have hJ : GeneralLinearGroup.map (algebraMap R K) ξ₀ ∈ lineParahoric R K i ↔
        ∀ a, a ≠ i → v a = 0 := by
      simp only [map_mem_lineParahoric_iff, v, residue_eq_zero_iff]
    split_ifs with hxJ
    · have hv := hJ.mp hxJ
      refine natCard_apply_eq_dotProduct_ne_zero_of_forall ?_ hv one_ne_zero
      have := apply_self_ne_zero_of_mem_lineStabilizer
        (g := GeneralLinearGroup.map (residue R) ξ₀) (i := i)
        (mem_lineStabilizer_iff.mpr fun a ha ↦ by rw [GeneralLinearGroup.map_apply]; exact hv a ha)
      simpa [v, GeneralLinearGroup.map_apply] using this
    · rw [hJ] at hxJ
      push Not at hxJ
      exact natCard_apply_eq_dotProduct_ne_zero hxJ 1
  · -- off `GL_ι(R)` no coset qualifies: `(u t)⁻¹ x ∈ J t⁻¹ J` forces `x ∈ u t J t⁻¹ J ⊆ GL_ι(R)`
    rw [ite_eq_right (fun h ↦ hx (lineParahoric_le_integralGL h)), ite_eq_right hx,
      Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨w, hw⟩ ↦ hx ?_⟩
    rw [cosetRep, _root_.mul_inv_rev, mul_assoc,
      inv_mul_mem_doubleCoset_inv_lineParahoric_iff hϖ hπ] at hw
    obtain ⟨ξ, hξ, -⟩ := hw
    exact ⟨liftGL R (rowUnipotent w)⁻¹ * ξ, by rw [map_mul, hξ, mul_inv_cancel_left]⟩

/-- **The coset count in the Hecke algebra of `J`**:
`1_{J t J} ⋆ 1_{J t⁻¹ J} = q^{n-2} (1_J + (q - 1) 1_{GL_ι(R)})`. For representatives `r c` of the
finitely many left cosets of `J` in `J t J`, the residue field is finite, with `q` elements say,
and the number of `c` with `(r c)⁻¹ x ∈ J t⁻¹ J` is `q^{n-1}` for `x ∈ J`, `q^{n-1} - q^{n-2}` for
`x ∈ GL_ι(R) ∖ J` and `0` otherwise, where `n = |ι| ≥ 2`. -/
theorem sum_indicator_doubleCoset_inv_lineParahoric {A : Type*} [Semiring A]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hn : 2 ≤ Fintype.card ι) {κ : Type*} [Fintype κ] {r : κ → GL ι K}
    (hr : Subgroup.IsCosetSystem (lineParahoric R K i) (lineParahoric R K i)
      (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) r) (x : GL ι K) :
    ∑ c, (DoubleCoset.doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹
        (lineParahoric R K i) (lineParahoric R K i)).indicator (1 : GL ι K → A) ((r c)⁻¹ * x) =
      ((Nat.card (ResidueField R) ^ (Fintype.card ι - 2) : ℕ) : A) *
          (lineParahoric R K i : Set (GL ι K)).indicator 1 x +
        ((Nat.card (ResidueField R) ^ (Fintype.card ι - 2) * (Nat.card (ResidueField R) - 1) :
          ℕ) : A) * (integralGL R K ι : Set (GL ι K)).indicator 1 x := by
  classical
  -- pass to the coset system `cosetRep`, whose members lie in the same cosets
  obtain ⟨e, he⟩ := hr.exists_equiv (isCosetSystem_cosetRep (i := i) hϖ hπ)
  -- the residue field is finite, since `J t J` has `|κ| = q^{n-1}` left cosets
  have : Nonempty κ := ⟨e.symm ⟨Pi.single i 1, Pi.single_eq_same i 1⟩⟩
  have : Finite (ResidueField R) := by
    refine Nat.finite_of_card_ne_zero fun h ↦ ?_
    have hκ := hr.natCard_eq_relIndex
    rw [relIndex_conjAct_lineParahoric hϖ hπ, h, zero_pow (by omega)] at hκ
    exact Nat.card_pos.ne' hκ
  have := Fintype.ofFinite (ResidueField R)
  have hq : 1 ≤ Nat.card (ResidueField R) := Nat.card_pos
  have hn' : Fintype.card ι - 1 = Fintype.card ι - 2 + 1 := by omega
  have hle : Nat.card (ResidueField R) ^ (Fintype.card ι - 2) ≤
      Nat.card (ResidueField R) ^ (Fintype.card ι - 2) * Nat.card (ResidueField R) :=
    Nat.le_mul_of_pos_right _ hq
  set D := DoubleCoset.doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹
    (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i) with hD
  have hmem (c : κ) : (r c)⁻¹ * x ∈ D ↔ (cosetRep R π i (e c))⁻¹ * x ∈ D :=
    DoubleCoset.inv_mul_mem_doubleCoset_iff_of_mem (QuotientGroup.eq.mp (he c).symm)
  simp only [Set.indicator_apply, Pi.one_apply, SetLike.mem_coe, hmem]
  rw [e.sum_comp (fun w ↦ if (cosetRep R π i w)⁻¹ * x ∈ D then (1 : A) else 0),
    Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hD,
    natCard_cosetRep_inv_mul_mem hϖ hπ x]
  by_cases hJ : x ∈ lineParahoric R K i
  · simp only [hJ, lineParahoric_le_integralGL hJ, ↓reduceIte, mul_one, ← Nat.cast_add]
    rw [hn', pow_succ, Nat.mul_sub_one, Nat.add_sub_cancel' hle]
  · by_cases hK : x ∈ integralGL R K ι
    · simp only [hJ, hK, ↓reduceIte, mul_zero, mul_one, zero_add]
      rw [hn', pow_succ, Nat.mul_sub_one]
    · simp [hJ, hK]

/-- `J ∩ t J t⁻¹` has finite index in `J`. -/
theorem isFiniteRelIndex_conjAct_lineParahoric [Finite (ResidueField R)] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) •
        lineParahoric R K i).IsFiniteRelIndex (lineParahoric R K i) :=
  ⟨by rw [relIndex_conjAct_lineParahoric hϖ hπ]; exact pow_ne_zero _ Nat.card_pos.ne'⟩

/-- `J ∩ t⁻¹ J t` has finite index in `J`. -/
theorem isFiniteRelIndex_conjAct_inv_lineParahoric [Finite (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹ •
        lineParahoric R K i).IsFiniteRelIndex (lineParahoric R K i) :=
  ⟨by rw [relIndex_conjAct_inv_lineParahoric hϖ hπ]; exact pow_ne_zero _ Nat.card_pos.ne'⟩

end DVR

end HeckeRing.GLn
