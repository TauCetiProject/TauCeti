/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Module.Submodule
public import TauCeti.LinearAlgebra.LinearIndependent.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.NumberTheory.ModularForms.Derivative.ValueSpan
public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian

/-!
# The representation on a slash-stable span

Let `F = (f_i)` be a finite family of functions on the upper half-plane. A matrix `A` is a
*slash matrix* of `F` for `γ ∈ SL(2, ℤ)` in weight `k` when
`f_i ∣[k] γ = ∑ₗ A i l • f_l` for all `i`. When the family is linearly independent, these
matrices define a representation of the group of those `γ` whose slash preserves the span of
`F`. That group need not be all of `SL(2, ℤ)`.

* The slash action is a right action, `f ∣[k] (γ * δ) = (f ∣[k] γ) ∣[k] δ`. A slash matrix of
  `γ * δ` is therefore the product `A * B` in this order, with `A` for `γ` and `B` for `δ`
  (`IsSlashMatrix.mul`). The identity has slash matrix `1`.
* For a linearly independent family the slash matrix is unique (`IsSlashMatrix.unique`) and
  invertible (`IsSlashMatrix.isUnit`), and `A⁻¹` is a slash matrix of `γ⁻¹`
  (`IsSlashMatrix.inv`).
* The elements preserving the finite-dimensional span form `slashStabilizer k F`, independently
  of the generators' linear independence, and
  `slashRep k hF : slashStabilizer k F →* Matrix ι ι ℂ` is a monoid homomorphism with
  invertible values.
* Under a constant change of basis `g_i = ∑ⱼ P i j • f_j` with `P` invertible, slash matrices
  are conjugated: `A` becomes `P * A * P⁻¹` (`IsSlashMatrix.conj`). In particular the stabilizer
  depends only on the span (`slashStabilizer_eq_of_span_eq`), and the representation changes by
  conjugation (`slashRep_sum_smul`).

For a vector-valued function `X` transforming by a given representation `ρ` of a subgroup `Γ`,
the coordinates in a basis of its actual value span are linearly independent. Their slash
matrices are the matrices of the existing `valueSpanRepresentation`, the restriction of `ρ`
to that span. Thus `Γ` maps into the coordinate family's slash stabilizer, and `slashRep`
recovers the restricted representation in these coordinates. For holomorphic coordinates,
`modularWronskian_valueSpan_slash` gives the Wronskian multiplier as the determinant of this
restricted representation, including when the actual span is proper or zero. Passing to the
actual span is what makes this unconditional: no ambient spanning, full-rank or
irreducibility hypothesis on `X` is needed. Holomorphy of the coordinates is an input only
to the Wronskian law; no differential equation is assumed, and nothing is asserted about the
behaviour of `X` at the cusps.

## References

* T. Gannon, [*The theory of vector-valued modular forms for the modular
  group*](https://arxiv.org/abs/1310.4458v1), Definition 2.2, equation (11), p. 6, and
  Lemma 2.2(a), p. 7. The transformation and Wronskian laws motivate the application;
  the actual-span coordinate identification below is derived from the existing value-span
  and finite-dimensional linear-algebra APIs. Gannon's admissibility, holomorphy and cusp
  hypotheses are not conclusions of the algebraic stabilizer construction.
-/

public noncomputable section

open Matrix UpperHalfPlane
open scoped MatrixGroups Manifold ModularForm

namespace TauCeti

variable {ι : Type*} [Fintype ι] {k : ℤ} {F : ι → ℍ → ℂ}

/-- `A` is a weight-`k` slash matrix of the family `F` for `γ`:
`F i ∣[k] γ = ∑ₗ A i l • F l`. -/
def IsSlashMatrix (k : ℤ) (F : ι → ℍ → ℂ) (γ : SL(2, ℤ)) (A : Matrix ι ι ℂ) : Prop :=
  ∀ i, F i ∣[k] γ = ∑ l, A i l • F l

theorem isSlashMatrix_iff {γ : SL(2, ℤ)} {A : Matrix ι ι ℂ} :
    IsSlashMatrix k F γ A ↔ ∀ i, F i ∣[k] γ = ∑ l, A i l • F l :=
  Iff.rfl

/-- **Composition order.** Since the slash action is a right action, if `A` is a slash matrix
for `γ` and `B` one for `δ`, then `A * B` is a slash matrix for `γ * δ`. -/
theorem IsSlashMatrix.mul {γ δ : SL(2, ℤ)} {A B : Matrix ι ι ℂ}
    (hA : IsSlashMatrix k F γ A) (hB : IsSlashMatrix k F δ B) :
    IsSlashMatrix k F (γ * δ) (A * B) := fun i ↦ by
  rw [SlashAction.slash_mul, hA i, sum_smul_slash Finset.univ, Matrix.sum_mul_apply_smul]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hB l]

/-- A slash matrix of a linearly independent family is unique. -/
theorem IsSlashMatrix.unique (hF : LinearIndependent ℂ F) {γ : SL(2, ℤ)}
    {A B : Matrix ι ι ℂ} (hA : IsSlashMatrix k F γ A) (hB : IsSlashMatrix k F γ B) : A = B := by
  ext i l
  have h := Fintype.linearIndependent_iff.mp hF (fun l ↦ A i l - B i l) (by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hA i, ← hB i, sub_self])
  exact sub_eq_zero.mp (h l)

variable [DecidableEq ι]

/-- The identity has slash matrix `1`. -/
theorem isSlashMatrix_one : IsSlashMatrix k F 1 1 := fun i ↦ by
  simp [Matrix.one_apply]

/-- A slash matrix of a linearly independent family is invertible. -/
theorem IsSlashMatrix.isUnit (hF : LinearIndependent ℂ F) {γ : SL(2, ℤ)}
    {A : Matrix ι ι ℂ} (hA : IsSlashMatrix k F γ A) : IsUnit A := by
  apply Matrix.linearIndependent_row_iff_isUnit.mp
  apply LinearIndependent.row_of_sum_smul (x := F)
  have hrows : ∀ i, (∑ j, A i j • F j) = F i ∣[k] γ := fun i ↦ (hA i).symm
  simp_rw [hrows]
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  exact Fintype.linearIndependent_iff.mp hF c
    ((SlashAction.slash_eq_zero_iff k γ _).mp (by rwa [sum_smul_slash Finset.univ]))

/-- If `A` is a slash matrix of a linearly independent family for `γ`, then `A⁻¹` is one for
`γ⁻¹`. -/
theorem IsSlashMatrix.inv (hF : LinearIndependent ℂ F) {γ : SL(2, ℤ)}
    {A : Matrix ι ι ℂ} (hA : IsSlashMatrix k F γ A) : IsSlashMatrix k F γ⁻¹ A⁻¹ := fun j ↦ by
  have hF' : ∀ i, F i = ∑ l, A i l • F l ∣[k] γ⁻¹ := fun i ↦ by
    rw [← sum_smul_slash Finset.univ, ← hA i, ← SlashAction.slash_mul, mul_inv_cancel,
      SlashAction.slash_one]
  conv_rhs => enter [2, l]; rw [hF' l]
  exact (Matrix.nonsing_inv_sum_smul ((Matrix.isUnit_iff_isUnit_det A).mp (hA.isUnit hF))
    (fun l ↦ F l ∣[k] γ⁻¹) j).symm

/-- **Change of basis.** If `G i = ∑ⱼ P i j • F j` with `P` invertible and `A` is a slash
matrix of `F` for `γ`, then `P * A * P⁻¹` is a slash matrix of `G` for `γ`. -/
theorem IsSlashMatrix.conj {γ : SL(2, ℤ)} {A P : Matrix ι ι ℂ} (hP : IsUnit P)
    (hA : IsSlashMatrix k F γ A) :
    IsSlashMatrix k (fun i ↦ ∑ j, P i j • F j) γ (P * A * P⁻¹) := fun i ↦ by
  rw [sum_smul_slash Finset.univ]
  conv_lhs => enter [2, j]; rw [hA j]
  rw [← Matrix.sum_mul_apply_smul]
  conv_lhs =>
    enter [2, l]
    rw [← Matrix.nonsing_inv_sum_smul ((Matrix.isUnit_iff_isUnit_det P).mp hP) F l]
  rw [← Matrix.sum_mul_apply_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- A slash that preserves a finite-dimensional span has its inverse preserve that span. -/
private theorem slash_inv_mem_span [Finite ι] {γ : SL(2, ℤ)}
    (h : ∀ f ∈ Submodule.span ℂ (Set.range F),
      f ∣[k] γ ∈ Submodule.span ℂ (Set.range F))
    {f : ℍ → ℂ} (hf : f ∈ Submodule.span ℂ (Set.range F)) :
    f ∣[k] γ⁻¹ ∈ Submodule.span ℂ (Set.range F) := by
  let L : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := fun f ↦ f ∣[k] γ
      map_add' := SlashAction.add_slash k γ
      map_smul' := fun c f ↦ ModularForm.SL_smul_slash k γ f c }
  let := FiniteDimensional.span_of_finite ℂ (Set.finite_range F)
  have hker : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr (SlashAction.slash_injective k γ)
  have hcomap : (Submodule.span ℂ (Set.range F)).comap L =
      Submodule.span ℂ (Set.range F) := by
    simpa [hker] using LinearMap.comap_eq_sup_ker_of_disjoint (f := L)
      (p := Submodule.span ℂ (Set.range F)) h (by simp [hker])
  rw [← hcomap]
  -- Membership in the comap is membership of the slashed function in the original span.
  change (f ∣[k] γ⁻¹) ∣[k] γ ∈ Submodule.span ℂ (Set.range F)
  simpa [← SlashAction.slash_mul] using hf

omit [Fintype ι] [DecidableEq ι] in
/-- The elements of `SL(2, ℤ)` whose weight-`k` slash preserves the span of `F`,
without any independence hypothesis on the generators. -/
def slashStabilizer (k : ℤ) (F : ι → ℍ → ℂ) [Finite ι] : Subgroup SL(2, ℤ) where
  carrier := {γ | ∀ f ∈ Submodule.span ℂ (Set.range F),
    f ∣[k] γ ∈ Submodule.span ℂ (Set.range F)}
  one_mem' := fun _ hf ↦ by simpa using hf
  mul_mem' := fun hγ hδ f hf ↦ by rw [SlashAction.slash_mul]; exact hδ _ (hγ f hf)
  inv_mem' := fun hγ _ hf ↦ slash_inv_mem_span hγ hf

omit [Fintype ι] [DecidableEq ι] in
/-- Membership means that slash maps the whole span into itself. -/
theorem mem_slashStabilizer_iff_maps_span [Finite ι] {γ : SL(2, ℤ)} :
    γ ∈ slashStabilizer k F ↔
      ∀ f ∈ Submodule.span ℂ (Set.range F), f ∣[k] γ ∈ Submodule.span ℂ (Set.range F) :=
  Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Membership means that every generator is slashed into the span. -/
theorem mem_slashStabilizer_iff_forall_mem_span [Finite ι] {γ : SL(2, ℤ)} :
    γ ∈ slashStabilizer k F ↔ ∀ i, F i ∣[k] γ ∈ Submodule.span ℂ (Set.range F) := by
  classical
  let := Fintype.ofFinite ι
  constructor
  · intro h i
    exact h (F i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro h f hf
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
    rw [sum_smul_slash Finset.univ]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (h i)

omit [DecidableEq ι] in
/-- Membership in the stabilizer is equivalent to existence of a slash matrix. -/
theorem mem_slashStabilizer {γ : SL(2, ℤ)} :
    γ ∈ slashStabilizer k F ↔ ∃ A, IsSlashMatrix k F γ A := by
  classical
  rw [mem_slashStabilizer_iff_forall_mem_span]
  constructor
  · intro h
    choose A hA using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h i)
    exact ⟨A, fun i ↦ (hA i).symm⟩
  · rintro ⟨A, hA⟩ i
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨A i, (hA i).symm⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Two finite families with the same span have the same slash stabilizer. -/
theorem slashStabilizer_eq_of_span_eq [Finite ι] {κ : Type*} [Finite κ] {G : κ → ℍ → ℂ}
    (h : Submodule.span ℂ (Set.range G) = Submodule.span ℂ (Set.range F)) :
    slashStabilizer k G = slashStabilizer k F := by
  ext γ
  simp only [mem_slashStabilizer_iff_maps_span, h]

/-- The representation of the slash stabilizer of a linearly independent family on its span,
by the unique slash matrices. -/
def slashRep (k : ℤ) (hF : LinearIndependent ℂ F) : slashStabilizer k F →* Matrix ι ι ℂ where
  toFun γ := Classical.choose (mem_slashStabilizer.mp γ.property)
  map_one' := (Classical.choose_spec
    (mem_slashStabilizer.mp (slashStabilizer k F).one_mem)).unique hF isSlashMatrix_one
  map_mul' γ δ := (Classical.choose_spec (mem_slashStabilizer.mp (γ * δ).property)).unique hF
    ((Classical.choose_spec (mem_slashStabilizer.mp γ.property)).mul
      (Classical.choose_spec (mem_slashStabilizer.mp δ.property)))

/-- The value of `slashRep` at `γ` is a slash matrix for `γ`. -/
theorem isSlashMatrix_slashRep (hF : LinearIndependent ℂ F) (γ : slashStabilizer k F) :
    IsSlashMatrix k F γ (slashRep k hF γ) :=
  Classical.choose_spec (mem_slashStabilizer.mp γ.property)

/-- `slashRep` is characterized by its slash-matrix property. -/
theorem slashRep_eq_iff (hF : LinearIndependent ℂ F) (γ : slashStabilizer k F)
    (A : Matrix ι ι ℂ) : slashRep k hF γ = A ↔ IsSlashMatrix k F γ A :=
  ⟨fun h ↦ h ▸ isSlashMatrix_slashRep hF γ, (isSlashMatrix_slashRep hF γ).unique hF⟩

/-- The values of `slashRep` are invertible. -/
theorem isUnit_slashRep (hF : LinearIndependent ℂ F) (γ : slashStabilizer k F) :
    IsUnit (slashRep k hF γ) :=
  (isSlashMatrix_slashRep hF γ).isUnit hF

/-- The slash representation sends inverse group elements to nonsingular inverses. -/
@[simp]
theorem slashRep_inv (hF : LinearIndependent ℂ F) (γ : slashStabilizer k F) :
    slashRep k hF γ⁻¹ = (slashRep k hF γ)⁻¹ :=
  (slashRep_eq_iff hF γ⁻¹ _).mpr ((isSlashMatrix_slashRep hF γ).inv hF)

/-- An invertible constant change of generators does not change the slash stabilizer. -/
theorem slashStabilizer_sum_smul {P : Matrix ι ι ℂ} (hP : IsUnit P) :
    slashStabilizer k (fun i ↦ ∑ j, P i j • F j) = slashStabilizer k F := by
  apply slashStabilizer_eq_of_span_eq
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Matrix.mem_of_forall_sum_smul_mem (y := F)
      (N := Submodule.span ℂ (Set.range fun l ↦ ∑ j, P l j • F j))
      ((Matrix.isUnit_iff_isUnit_det P).mp hP) (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) i

/-- Under a constant change of basis `G = P F`, the representation is conjugated by `P`.
Invertibility of `P` follows from linear independence of `G`. -/
theorem slashRep_sum_smul {P : Matrix ι ι ℂ} (hF : LinearIndependent ℂ F)
    (hG : LinearIndependent ℂ fun i ↦ ∑ j, P i j • F j)
    (γ : slashStabilizer k (fun i ↦ ∑ j, P i j • F j)) :
    slashRep k hG γ =
      P * slashRep k hF ⟨γ, by
        rw [← slashStabilizer_sum_smul
          (Matrix.linearIndependent_row_iff_isUnit.mp hG.row_of_sum_smul)]
        exact γ.property⟩ * P⁻¹ := by
  have hP := Matrix.linearIndependent_row_iff_isUnit.mp hG.row_of_sum_smul
  exact (slashRep_eq_iff hG γ _).mpr ((isSlashMatrix_slashRep (k := k) hF
    ⟨γ, by rw [← slashStabilizer_sum_smul hP]; exact γ.property⟩).conj hP)

section ValueSpan

variable {V : Type*} [AddCommMonoid V] [Module ℂ V] {Γ : Subgroup SL(2, ℤ)}
  (X : ℍ → V) (ρ : Representation ℂ Γ V)
  (hX : ∀ (γ : Γ) (τ : ℍ),
    ρ γ (X τ) = (denom (γ : SL(2, ℤ)) τ ^ (-k)) • X ((γ : SL(2, ℤ)) • τ))
  (b : Module.Basis ι ℂ (valueSpan X))

/-- The coordinate slash matrix on the actual value span is the matrix of the given
representation restricted to that span. No ambient spanning hypothesis is needed. -/
theorem isSlashMatrix_valueSpanRepresentation (γ : Γ) :
    IsSlashMatrix k (fun i τ ↦ b.coord i (toValueSpan X τ)) (γ : SL(2, ℤ))
      (LinearMap.toMatrix b b
        (valueSpanRepresentation X ρ (fun γ τ ↦ ⟨_, hX γ τ⟩) γ)) := by
  intro i
  ext τ
  have haction :
      valueSpanRepresentation X ρ (fun γ τ ↦ ⟨_, hX γ τ⟩) γ (toValueSpan X τ) =
        (denom (γ : SL(2, ℤ)) τ ^ (-k)) •
          toValueSpan X ((γ : SL(2, ℤ)) • τ) := by
    apply Subtype.ext
    simpa only [valueSpanRepresentation_apply, coe_toValueSpan, Submodule.coe_smul] using
      hX γ τ
  have h := congrFun
    (LinearMap.toMatrix_mulVec_repr b b
      (valueSpanRepresentation X ρ (fun γ τ ↦ ⟨_, hX γ τ⟩) γ) (toValueSpan X τ)) i
  rw [haction] at h
  simpa only [ModularForm.SL_slash_apply, Module.Basis.coord_apply, map_smul,
    smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Pi.smul_apply, mul_comm] using h.symm

include ρ hX in
/-- The original subgroup acts inside the slash stabilizer of the actual-span coordinates.
The coordinates' independence is supplied by `linearIndependent_coord_toValueSpan`. -/
theorem le_slashStabilizer_coord_valueSpan {κ : Type*} [Finite κ]
    (b : Module.Basis κ ℂ (valueSpan X)) :
    Γ ≤ slashStabilizer k (fun i τ ↦ b.coord i (toValueSpan X τ)) := by
  classical
  let := Fintype.ofFinite κ
  intro γ hγ
  exact mem_slashStabilizer.mpr
    ⟨_, isSlashMatrix_valueSpanRepresentation X ρ hX b ⟨γ, hγ⟩⟩

/-- On the original subgroup, the coordinate representation constructed by `slashRep` is
exactly the matrix of the representation restricted to the actual value span. -/
theorem slashRep_valueSpanRepresentation (γ : Γ) :
    slashRep k (linearIndependent_coord_toValueSpan X b)
        (Subgroup.inclusion (le_slashStabilizer_coord_valueSpan X ρ hX b) γ) =
      LinearMap.toMatrix b b
        (valueSpanRepresentation X ρ (fun γ τ ↦ ⟨_, hX γ τ⟩) γ) := by
  apply (slashRep_eq_iff (linearIndependent_coord_toValueSpan X b) _ _).mpr
  exact isSlashMatrix_valueSpanRepresentation X ρ hX b γ

/-- The Wronskian of holomorphic coordinates in a basis of the actual value span has
multiplier the determinant of the given representation restricted to that span. Its order
is the dimension of the actual span, with no positivity or ambient full-rank assumption. -/
theorem modularWronskian_valueSpan_slash {s : ℕ}
    (b : Module.Basis (Fin s) ℂ (valueSpan X))
    (hhol : ∀ i, MDiff (fun τ ↦ b.coord i (toValueSpan X τ))) (γ : Γ) :
    modularWronskian k (fun i τ ↦ b.coord i (toValueSpan X τ)) ∣[s * (k + s - 1)]
        (γ : SL(2, ℤ)) =
      fun τ ↦ (LinearMap.toMatrix b b
        (valueSpanRepresentation X ρ (fun γ τ ↦ ⟨_, hX γ τ⟩) γ)).det *
          modularWronskian k (fun i τ ↦ b.coord i (toValueSpan X τ)) τ :=
  modularWronskian_slash hhol (isSlashMatrix_valueSpanRepresentation X ρ hX b γ)

end ValueSpan

end TauCeti
