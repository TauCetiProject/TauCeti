/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Projectivization.PSL.Stabilizer
-- `Subgroup.strictPeriods`, the translation parameters at `∞` of a subgroup of `GL₂`.
public import Mathlib.NumberTheory.ModularForms.Cusps
-- Non-public: `Matrix.GeneralLinearGroup.fin_two_smul` computes the action on `K²` entrywise.
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
-- Non-public: `TauCeti.mem_span_singleton_iff_fin_two` tests membership in a line of `K²`.
import TauCeti.LinearAlgebra.Span.Basic

/-!
# The unipotent radical of a subspace, in `GL(ι, K)`

Mathlib's `Matrix.SpecialLinearGroup.lineStab L` is the unipotent radical attached to a subspace
`L ⊆ Kⁿ`: the matrices `A ∈ SL(n, K)` with `A w - w ∈ L` for every vector `w`. For a point `c` of
the projective line `ℙ¹(K) = ℙ K (Fin 2 → K)`, its image `(lineStab c.submodule).map toGL` in
`GL₂(K)` is the **translation subgroup** at `c`, the conjugate `σ N(K) σ⁻¹` of the upper unipotent
group `N(K)` by any `σ` with `σ ∞ = c`. For a discrete subgroup `Γ ≤ GL₂(K)` and a cusp `c` of `Γ`,
its intersection with `Γ` is the translation lattice of the cusp.

This file describes the translation subgroup inside `GL(ι, K)`. An element lies in the image of
`lineStab L` iff it has determinant one and moves every vector by an element of `L`; for the line
`L` of a point `c` of `ℙ K (ι → K)` it fixes `c` (by Mathlib's
`Matrix.SpecialLinearGroup.lineStab_fix_of_span`), and moving `L` by any `g ∈ GL(ι, K)` conjugates
it by `g` (Mathlib's `Matrix.SpecialLinearGroup.lineStab_smul`
does this for `g ∈ SL(ι, K)`). In `GL₂(K)` an element lies in the translation subgroup at the line
through `v ≠ 0` iff it fixes `v` and has determinant one, and at `∞ = [1 : 0]` the translation
subgroup consists of the translations `!![1, b; 0, 1]`.

Moving `∞` to `c = σ ∞` by `σ ∈ GL₂(K)`, the translation subgroup at `c` consists of the conjugates
`σ !![1, b; 0, 1] σ⁻¹`, so the translations of a subgroup `Γ ≤ GL₂(K)` at `c` are parametrized by
the additive group of those `b` with `σ !![1, b; 0, 1] σ⁻¹ ∈ Γ`. These are Mathlib's strict periods
`Subgroup.strictPeriods` of the conjugate `σ⁻¹ Γ σ`, its translation parameters at `∞`.

## Main results

* `Matrix.SpecialLinearGroup.mem_map_toGL_lineStab_iff`: an element of `GL(ι, K)` comes from
  `lineStab L` iff it has determinant one and moves every vector by an element of `L`.
* `Matrix.SpecialLinearGroup.mem_map_toGL_lineStab_span_singleton_iff`: for `v ≠ 0`, an element of
  `GL₂(K)` comes from `lineStab (K ∙ v)` iff it fixes `v` and has determinant one.
* `Matrix.SpecialLinearGroup.map_toGL_lineStab_le_stabilizer` and
  `Matrix.SpecialLinearGroup.map_toGL_lineStab_subgroupOf_le_stabilizer`: the translations at a
  point `c` of `ℙ K (ι → K)` fix `c`.
* `Matrix.SpecialLinearGroup.mem_map_toGL_lineStab_infty_iff`: at `∞ = [1 : 0]` the translation
  subgroup is the image of `Matrix.GeneralLinearGroup.upperRightHom`.
* `Matrix.SpecialLinearGroup.map_toGL_lineStab_smul`: the translation subgroup at `g • L` is the
  conjugate by `g ∈ GL(ι, K)` of the translation subgroup at `L`.
* `Matrix.SpecialLinearGroup.mem_map_toGL_lineStab_iff_exists_conj`: for `σ ∞ = c`, the
  translation subgroup at `c` consists of the conjugates `σ !![1, b; 0, 1] σ⁻¹`.
* `Subgroup.mem_strictPeriods_conjAct_inv_iff`: `b` is a strict period of `σ⁻¹ Γ σ` iff
  `σ !![1, b; 0, 1] σ⁻¹ ∈ Γ`.
* `Subgroup.strictPeriodsConjEquiv`: for `σ ∞ = c`, the translations of `Γ` at `c` are isomorphic
  to the strict periods of `σ⁻¹ Γ σ`.
-/

public section

open MulAction Projectivization
open scoped LinearAlgebra.Projectivization Pointwise

namespace Matrix.SpecialLinearGroup

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- An element of `GL(ι, K)` comes from `lineStab L` iff it has determinant one and moves every
vector by an element of `L`. -/
theorem mem_map_toGL_lineStab_iff {L : Submodule K (ι → K)} {g : GL ι K} :
    g ∈ (lineStab L).map toGL ↔ GeneralLinearGroup.det g = 1 ∧ ∀ w, g • w - w ∈ L := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨coeToGL_det A, hA⟩
  · rintro ⟨hdet, hL⟩
    obtain ⟨A, rfl⟩ : g ∈ toGL.range := by rw [range_toGL_eq_ker_det]; exact hdet
    exact ⟨A, hL, rfl⟩

/-- **The translations at the line through `v`**: for a nonzero `v ∈ K²`, an element of `GL₂(K)`
comes from the unipotent radical `lineStab (K ∙ v)` iff it fixes `v` and has determinant one. -/
theorem mem_map_toGL_lineStab_span_singleton_iff {v : Fin 2 → K} (hv : v ≠ 0)
    {g : GL (Fin 2) K} :
    g ∈ (lineStab (K ∙ v)).map toGL ↔ g • v = v ∧ GeneralLinearGroup.det g = 1 := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨lineStab_fix_of_span v A hA, coeToGL_det A⟩
  · rintro ⟨hgv, hdet⟩
    obtain ⟨A, rfl⟩ : g ∈ toGL.range := by rw [range_toGL_eq_ker_det]; exact hdet
    refine ⟨A, (mem_lineStab_iff _ _).2 fun w ↦ ?_, rfl⟩
    have hdet' : (A : Matrix (Fin 2) (Fin 2) K).det = 1 := A.det_coe
    have e0 := congrFun hgv 0
    have e1 := congrFun hgv 1
    simp only [GeneralLinearGroup.fin_two_smul, coe_GL_coe_matrix, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e0 e1
    rw [det_fin_two] at hdet'
    -- `A - 1` kills `v ≠ 0`, so its determinant vanishes and `tr A = 2`.
    have hD : (A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0 = 0 := by
      by_contra hD
      refine hv (funext (Fin.forall_fin_two.2 ⟨(mul_eq_zero.1 ?_).resolve_left hD,
        (mul_eq_zero.1 ?_).resolve_left hD⟩))
      · linear_combination (A 1 1 - 1) * e0 - A 0 1 * e1
      · linear_combination (A 0 0 - 1) * e1 - A 1 0 * e0
    rw [SpecialLinearGroup.smul_def, smul_eq_mulVec, TauCeti.mem_span_singleton_iff_fin_two hv]
    simp only [mulVec_fin_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (w 0 * v 1 - w 1 * v 0) * (hdet' - hD) - w 0 * e1 + w 1 * e0

/-- The translations at `c` fix `c`. -/
theorem map_toGL_lineStab_le_stabilizer (c : ℙ K (ι → K)) :
    (lineStab c.submodule).map toGL ≤ stabilizer (GL ι K) c := by
  induction c with | h v hv =>
  rintro _ ⟨A, hA, rfl⟩
  rw [submodule_mk] at hA
  rw [mem_stabilizer_iff, smul_mk]
  exact (mk_eq_mk_iff K _ _ _ hv).2 ⟨1, by rw [one_smul]; exact (lineStab_fix_of_span v A hA).symm⟩

/-- The translations of a subgroup `Γ ≤ GL(ι, K)` at `c` lie in the stabilizer of `c` in `Γ`. -/
theorem map_toGL_lineStab_subgroupOf_le_stabilizer (Γ : Subgroup (GL ι K))
    (c : ℙ K (ι → K)) :
    ((lineStab c.submodule).map toGL).subgroupOf Γ ≤ stabilizer Γ c := by
  rw [← stabilizer_subgroupOf]
  exact Subgroup.subgroupOf_mono Γ (map_toGL_lineStab_le_stabilizer c)

/-- **The translations at `∞ = [1 : 0]`** are the matrices `!![1, b; 0, 1]`. -/
theorem mem_map_toGL_lineStab_infty_iff {g : GL (Fin 2) K} :
    g ∈ (lineStab (K ∙ ![(1 : K), 0])).map toGL ↔
      ∃ b : K, GeneralLinearGroup.upperRightHom b = g := by
  rw [mem_map_toGL_lineStab_span_singleton_iff (by simp), GeneralLinearGroup.fin_two_smul,
    Units.ext_iff, GeneralLinearGroup.val_det_apply, Units.val_one, det_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
    Matrix.vecCons_inj, and_true]
  constructor
  · rintro ⟨⟨h00, h10⟩, hdet⟩
    rw [h00, h10, mul_zero, sub_zero, one_mul] at hdet
    refine ⟨(g : Matrix (Fin 2) (Fin 2) K) 0 1, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, hdet]
  · rintro ⟨b, rfl⟩
    simp

/-- **Conjugation moves the translations with the subspace**: for `g ∈ GL(ι, K)`, the image in
`GL(ι, K)` of `lineStab (g • L)` is the conjugate by `g` of the image of `lineStab L`. This is
Mathlib's `Matrix.SpecialLinearGroup.lineStab_smul` for `g` in `GL` rather than `SL`. -/
theorem map_toGL_lineStab_smul (g : GL ι K) (L : Submodule K (ι → K)) :
    (lineStab (g • L)).map toGL = MulAut.conj g • (lineStab L).map toGL := by
  ext h
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.inv_apply,
    MulAut.conj_symm_apply, mem_map_toGL_lineStab_iff, mem_map_toGL_lineStab_iff]
  refine and_congr (by simp [mul_comm])
    ((MulAction.toPerm (α := GL ι K) (β := ι → K) g⁻¹).forall_congr fun {w} ↦ ?_)
  rw [MulAction.toPerm_apply, mul_smul, mul_smul, smul_inv_smul, ← smul_sub]
  exact Set.mem_smul_set_iff_inv_smul_mem (a := g) (A := (L : Set (ι → K)))

/-- **The translations at `c = σ ∞`** are the conjugates `σ !![1, b; 0, 1] σ⁻¹` of the
translations at `∞`. -/
theorem mem_map_toGL_lineStab_iff_exists_conj {c : ℙ K (Fin 2 → K)} {σ : GL (Fin 2) K}
    (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) {g : GL (Fin 2) K} :
    g ∈ (lineStab c.submodule).map toGL ↔
      ∃ b : K, σ * GeneralLinearGroup.upperRightHom b * σ⁻¹ = g := by
  subst hσ
  have hc : (σ • mk K ![(1 : K), 0] (by simp)).submodule = σ • (K ∙ ![(1 : K), 0]) := by
    rw [smul_mk, submodule_mk]
    exact (Submodule.smul_span_singleton σ _).symm
  rw [hc, map_toGL_lineStab_smul, Subgroup.mem_smul_pointwise_iff_exists]
  simp only [mem_map_toGL_lineStab_infty_iff, MulAut.smul_def, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, ⟨b, rfl⟩, rfl⟩

end Matrix.SpecialLinearGroup

namespace Subgroup

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup

/-- The strict periods of the conjugate `g⁻¹ G g` are the `x` with `g !![1, x; 0, 1] g⁻¹ ∈ G`: they
are the translation parameters of `G` at the point `g ∞`. -/
theorem mem_strictPeriods_conjAct_inv_iff {R : Type*} [Ring R] {G : Subgroup (GL (Fin 2) R)}
    {g : GL (Fin 2) R} {x : R} :
    x ∈ ((ConjAct.toConjAct g)⁻¹ • G).strictPeriods ↔ g * upperRightHom x * g⁻¹ ∈ G := by
  rw [mem_strictPeriods_iff, mem_pointwise_smul_iff_inv_smul_mem]
  simp [ConjAct.smul_def]

variable {K : Type*} [Field K]

/-- **The translations of `Γ` at `c = σ ∞`** are isomorphic to the strict periods of `σ⁻¹ Γ σ`:
the strict period `b` corresponds to the translation `σ !![1, b; 0, 1] σ⁻¹`. -/
noncomputable def strictPeriodsConjEquiv (Γ : Subgroup (GL (Fin 2) K)) {c : ℙ K (Fin 2 → K)}
    (σ : GL (Fin 2) K) (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c) :
    Multiplicative ((ConjAct.toConjAct σ)⁻¹ • Γ).strictPeriods ≃*
      ((lineStab c.submodule).map toGL).subgroupOf Γ :=
  MulEquiv.ofBijective (M := Multiplicative ((ConjAct.toConjAct σ)⁻¹ • Γ).strictPeriods)
    (N := ((lineStab c.submodule).map toGL).subgroupOf Γ)
    (F := _ →* _)
    { toFun b := ⟨⟨σ * upperRightHom (b.toAdd : K) * σ⁻¹,
          mem_strictPeriods_conjAct_inv_iff.mp b.toAdd.property⟩,
        (mem_map_toGL_lineStab_iff_exists_conj hσ).mpr ⟨_, rfl⟩⟩
      map_one' := Subtype.ext <| Subtype.ext <| by
        simp only [toAdd_one, ZeroMemClass.coe_zero, AddChar.map_zero_eq_one, mul_one,
          mul_inv_cancel, Subgroup.coe_one]
      map_mul' a b := Subtype.ext <| Subtype.ext <| by
        simp only [toAdd_mul, AddSubgroup.coe_add, AddChar.map_add_eq_mul, Subgroup.coe_mul]
        group }
    ⟨fun a b h ↦ by
      have h' : σ * upperRightHom (a.toAdd : K) * σ⁻¹ = σ * upperRightHom (b.toAdd : K) * σ⁻¹ :=
        congrArg
          (fun x : ((lineStab c.submodule).map toGL).subgroupOf Γ ↦ ((x : Γ) : GL (Fin 2) K)) h
      exact Multiplicative.toAdd.injective <| Subtype.ext <|
        injective_upperRightHom (mul_left_cancel (mul_right_cancel h')),
    fun ⟨⟨g, hgΓ⟩, hg⟩ ↦ by
      obtain ⟨b, rfl⟩ := (mem_map_toGL_lineStab_iff_exists_conj hσ).mp (mem_subgroupOf.mp hg)
      exact ⟨Multiplicative.ofAdd ⟨b, mem_strictPeriods_conjAct_inv_iff.mpr hgΓ⟩, rfl⟩⟩

@[simp]
theorem coe_strictPeriodsConjEquiv_apply (Γ : Subgroup (GL (Fin 2) K)) {c : ℙ K (Fin 2 → K)}
    (σ : GL (Fin 2) K) (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c)
    (b : Multiplicative ((ConjAct.toConjAct σ)⁻¹ • Γ).strictPeriods) :
    ((strictPeriodsConjEquiv Γ σ hσ b : Γ) : GL (Fin 2) K) =
      σ * upperRightHom (b.toAdd : K) * σ⁻¹ :=
  (rfl)

end Subgroup
