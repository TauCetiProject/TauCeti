/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Character.Isotypic.Basic
public import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.Basic
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
public import TauCeti.RingTheory.Idempotented.Basic
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# The compact-type idempotents of the Hecke algebra of a compact group

Let `G` be a compact group and `R(G)` its Hecke algebra (`TauCeti.CompactHeckeAlgebra`). A
finite-dimensional continuous representation `σ` of `G` defines the element

`e_σ = dim(σ) · conj(χ_σ)`

of `R(G)`. It is central, and depends on `σ` only up to equivalence. Over `ℝ` and over `ℂ`,
`e_σ * e_τ = 0` for inequivalent irreducible `σ` and `τ`.

The other results need an algebraically closed field. Then `e_σ` is idempotent for irreducible `σ`,
and for a finite set `S` of pairwise inequivalent irreducible models the sum
`e_S = ∑_{σ ∈ S} e_σ` is an idempotent with `e_S * e_T = e_{S ∩ T}`. When the models run through a
skeleton of the unitary dual, every element of `R(G)` is fixed by some `e_S`. So `R(G)` is an
idempotented algebra, with the `e_S` as local units.

## Main definitions

* `ContRepresentation.compactTypeIdempotent σ hσ`: the element `e_σ`.
* `TauCeti.CompactHeckeAlgebra.finiteTypeIdempotent models S`: the element `e_S`.

## Main statements

* `ContRepresentation.mul_compactTypeIdempotent_of_integratedOperator_eq_smul`: if `a` acts
  on `σ` by the scalar `c`, then `a * e_σ = c • e_σ`.
* `ContRepresentation.compactTypeIdempotent_mul_compactTypeIdempotent_eq_zero`: `e_σ * e_τ = 0` for
  inequivalent irreducible `σ` and `τ`.

Over an algebraically closed field:

* `ContRepresentation.isIdempotentElem_compactTypeIdempotent`: `e_σ` is idempotent for irreducible
  `σ`.
* `ContRepresentation.compactTypeIdempotent_mul_matrixCoeff`: `e_σ` fixes the matrix coefficients of
  an irreducible `σ`.
* `TauCeti.CompactHeckeAlgebra.finiteTypeIdempotent_mul_finiteTypeIdempotent`:
  `e_S * e_T = e_{S ∩ T}` for pairwise inequivalent models.
* `TauCeti.CompactHeckeAlgebra.exists_finiteTypeIdempotent_mul_eq_of_subset`: `e_S` is a right
  multiple of `e_T` for `S ⊆ T`.
* `TauCeti.CompactHeckeAlgebra.exists_finiteTypeIdempotent_mul_eq_self`: every element has a local
  unit `e_S`.
* `TauCeti.CompactHeckeAlgebra.instIsIdempotented`: `R(G)` is idempotented.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33.1
  (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

open MeasureTheory TauCeti

namespace ContRepresentation

open CompactHeckeAlgebra WithConv

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]

variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  [NormedAddCommGroup W'] [NormedSpace 𝕜 W'] [FiniteDimensional 𝕜 W']

/-- The element `e_σ = dim(σ) · conj(χ_σ)` of the Hecke algebra of a compact group, for a
finite-dimensional continuous representation `σ`. For irreducible `σ` over an algebraically closed
field it is an idempotent (`ContRepresentation.isIdempotentElem_compactTypeIdempotent`). -/
noncomputable def compactTypeIdempotent (σ : ContRepresentation 𝕜 G W) (hσ : Continuous σ) :
    CompactHeckeAlgebra 𝕜 G :=
  toConv ⟨isotypicKernel σ hσ, isotypicKernel_mem_representativeSubmodule σ hσ⟩

@[simp]
theorem toContinuousMap_compactTypeIdempotent (σ : ContRepresentation 𝕜 G W) (hσ : Continuous σ) :
    toContinuousMap 𝕜 G (compactTypeIdempotent σ hσ) = isotypicKernel σ hσ :=
  toContinuousMap_toConv _

/-- The value `e_σ g = dim(σ) · conj(χ_σ g)`. -/
@[simp]
theorem compactTypeIdempotent_apply (σ : ContRepresentation 𝕜 G W) (hσ : Continuous σ) (g : G) :
    compactTypeIdempotent σ hσ g = (Module.finrank 𝕜 W : 𝕜) * star (character σ hσ g) := by
  rw [← coe_toContinuousMap, toContinuousMap_compactTypeIdempotent, isotypicKernel_apply]

/-- The element `e_σ` depends on `σ` only up to equivalence. -/
theorem compactTypeIdempotent_eq_of_equiv {σ : ContRepresentation 𝕜 G W} (hσ : Continuous σ)
    {τ : ContRepresentation 𝕜 G W'} (hτ : Continuous τ)
    (e : σ.toRepresentation.Equiv τ.toRepresentation) :
    compactTypeIdempotent σ hσ = compactTypeIdempotent τ hτ :=
  toContinuousMap_injective <| by simp [isotypicKernel_eq_of_equiv hσ hτ e]

/-- The element `e_σ` is nonzero when `σ` is, since its value at `1` is `dim(σ)²`. -/
theorem compactTypeIdempotent_ne_zero [Nontrivial W] (σ : ContRepresentation 𝕜 G W)
    (hσ : Continuous σ) : compactTypeIdempotent σ hσ ≠ 0 := fun h ↦ by
  have h1 := DFunLike.congr_fun h 1
  simp [Module.finrank_pos.ne'] at h1

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The element `e_σ` is central. -/
theorem commute_compactTypeIdempotent (σ : ContRepresentation 𝕜 G W) (hσ : Continuous σ)
    (a : CompactHeckeAlgebra 𝕜 G) : Commute (compactTypeIdempotent σ hσ) a :=
  commute_of_forall_conj (fun g h ↦ by
    simpa only [← coe_toContinuousMap, toContinuousMap_compactTypeIdempotent] using
      isotypicKernel_conj σ hσ g h) a

/-- The unitary case of `mul_compactTypeIdempotent_of_integratedOperator_eq_smul`: expand
`conj(χ_σ)` into diagonal matrix coefficients. -/
private theorem mul_compactTypeIdempotent_of_isUnitary {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
    {σ : ContRepresentation 𝕜 G V} (hσ : Continuous σ) (hu : σ.IsUnitary)
    {a : CompactHeckeAlgebra 𝕜 G} {c : 𝕜}
    (h : ∀ v, σ.integratedOperator hσ (toContinuousMap 𝕜 G a) v = c • v) :
    a * compactTypeIdempotent σ hσ = c • compactTypeIdempotent σ hσ := by
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  refine toContinuousMap_injective ?_
  rw [toContinuousMap_mul, map_smul, toContinuousMap_compactTypeIdempotent,
    isotypicKernel_eq_smul_star_character,
    star_character σ hσ (stdOrthonormalBasis 𝕜 V)]
  simp only [map_smul, map_sum, convolutionCLM_toLp_matrixCoeff hσ hu, h, matrixCoeff_smul_right,
    ← Finset.smul_sum]
  rw [smul_comm]

/-- **If `a` acts on `σ` by the scalar `c`, then `a * e_σ = c • e_σ`.** -/
theorem mul_compactTypeIdempotent_of_integratedOperator_eq_smul [NormedSpace ℝ W]
    [SMulCommClass ℝ 𝕜 W] {σ : ContRepresentation 𝕜 G W} (hσ : Continuous σ)
    {a : CompactHeckeAlgebra 𝕜 G} {c : 𝕜}
    (h : ∀ v, σ.integratedOperator hσ (toContinuousMap 𝕜 G a) v = c • v) :
    a * compactTypeIdempotent σ hσ = c • compactTypeIdempotent σ hσ := by
  have : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  obtain ⟨e, hu⟩ := exists_isUnitary_congr_euclideanSpace σ hσ
  have hσ' := ContinuousLinearEquiv.continuous_congr e hσ
  obtain ⟨φ⟩ := ContRepresentation.nonempty_equiv_iff.1 ⟨σ.congrEquiv e⟩
  rw [compactTypeIdempotent_eq_of_equiv hσ hσ' φ]
  refine mul_compactTypeIdempotent_of_isUnitary hσ' hu fun v ↦ ?_
  have hnat := congr($(comp_integratedOperator σ hσ _ hσ' (σ.congrEquiv e).toContIntertwiningMap
    (toContinuousMap 𝕜 G a)) (e.symm v))
  simpa [h] using hnat.symm

section Irreducible

/-- **Orthogonality**: `e_σ * e_τ = 0` for inequivalent irreducible `σ` and `τ`. -/
theorem compactTypeIdempotent_mul_compactTypeIdempotent_eq_zero {σ : ContRepresentation 𝕜 G W}
    (hσ : Continuous σ) (hσirr : σ.toRepresentation.IsIrreducible)
    {τ : ContRepresentation 𝕜 G W'} (hτ : Continuous τ) (hτirr : τ.toRepresentation.IsIrreducible)
    (hne : IsEmpty (_root_.ContRepresentation.Equiv σ τ)) :
    compactTypeIdempotent σ hσ * compactTypeIdempotent τ hτ = 0 := by
  let : NormedSpace ℝ W' := NormedSpace.restrictScalars ℝ 𝕜 W'
  have : IsScalarTower ℝ 𝕜 W' := .restrictScalars _ _ _
  have h0 := integratedOperator_isotypicKernel_eq_zero τ hτ hτirr σ hσ hσirr
    ⟨fun e ↦ hne.false e.symm⟩
  simpa using mul_compactTypeIdempotent_of_integratedOperator_eq_smul hτ
    (a := compactTypeIdempotent σ hσ) (c := 0) fun v ↦ by simp [h0]

variable [IsAlgClosed 𝕜]

/-- **The element `e_σ` is idempotent** for irreducible `σ`, over an algebraically closed field. -/
theorem isIdempotentElem_compactTypeIdempotent {σ : ContRepresentation 𝕜 G W} (hσ : Continuous σ)
    (hσirr : σ.toRepresentation.IsIrreducible) : IsIdempotentElem (compactTypeIdempotent σ hσ) := by
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  have : IsScalarTower ℝ 𝕜 W := .restrictScalars _ _ _
  have h1 := integratedOperator_isotypicKernel_self σ hσ hσirr
  simpa [IsIdempotentElem] using mul_compactTypeIdempotent_of_integratedOperator_eq_smul hσ
    (a := compactTypeIdempotent σ hσ) (c := 1) fun v ↦ by simp [h1]

/-- **The element `e_σ` fixes the matrix coefficients of `σ`**, for an irreducible `σ` over an
algebraically closed field. -/
theorem compactTypeIdempotent_mul_matrixCoeff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] {σ : ContRepresentation 𝕜 G V}
    (hσ : Continuous σ) (hσirr : σ.toRepresentation.IsIrreducible) (v w : V) :
    compactTypeIdempotent σ hσ *
        toConv ⟨matrixCoeff σ hσ v w, matrixCoeff_mem_representativeSubmodule σ hσ v w⟩ =
      toConv
        ⟨matrixCoeff σ hσ v w, matrixCoeff_mem_representativeSubmodule σ hσ v w⟩ := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : IsScalarTower ℝ 𝕜 V := .restrictScalars _ _ _
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  -- Replace `σ` by an equivalent unitary representation.
  obtain ⟨e, hu⟩ := exists_isUnitary_congr σ hσ
  have hσ' := ContinuousLinearEquiv.continuous_congr e hσ
  obtain ⟨φ⟩ := nonempty_equiv_iff.1 ⟨σ.congrEquiv e⟩
  refine toContinuousMap_injective ?_
  rw [toContinuousMap_mul, compactTypeIdempotent_eq_of_equiv hσ hσ' φ,
    toContinuousMap_compactTypeIdempotent, toContinuousMap_toConv, Submodule.coe_mk,
    ← ContinuousLinearEquiv.matrixCoeff_congr_adjoint e hσ', convolutionCLM_toLp_matrixCoeff hσ' hu,
    integratedOperator_isotypicKernel_self _ hσ'
      (ContinuousLinearEquiv.isIrreducible_congr e hσirr),
    ContinuousLinearMap.id_apply]

end Irreducible

end ContRepresentation

/-! ### Finite sets of types -/

namespace TauCeti.CompactHeckeAlgebra

open _root_.ContRepresentation WithConv

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]

variable {ι : Type*} (models : ι → IrrepModel 𝕜 G)

/-- The element `e_S = ∑_{i ∈ S} e_{σ_i}` of the Hecke algebra, for a finite set `S` of members of a
family of irreducible models `σ_i`. For pairwise inequivalent models over an algebraically closed
field it is an idempotent (`TauCeti.CompactHeckeAlgebra.isIdempotentElem_finiteTypeIdempotent`). -/
noncomputable def finiteTypeIdempotent (S : Finset ι) : CompactHeckeAlgebra 𝕜 G :=
  ∑ i ∈ S, compactTypeIdempotent (models i).rep (models i).continuous_rep

theorem finiteTypeIdempotent_def (S : Finset ι) :
    finiteTypeIdempotent models S =
      ∑ i ∈ S, compactTypeIdempotent (models i).rep (models i).continuous_rep :=
  (rfl)

@[simp]
theorem finiteTypeIdempotent_empty : finiteTypeIdempotent models ∅ = 0 := by
  simp [finiteTypeIdempotent_def]

@[simp]
theorem finiteTypeIdempotent_singleton (i : ι) :
    finiteTypeIdempotent models {i} =
      compactTypeIdempotent (models i).rep (models i).continuous_rep := by
  simp [finiteTypeIdempotent_def]

/-- The value `e_S g = ∑_{i ∈ S} dim(σ_i) · conj(χ_{σ_i} g)`. -/
@[simp]
theorem finiteTypeIdempotent_apply (S : Finset ι) (g : G) :
    finiteTypeIdempotent models S g =
      ∑ i ∈ S, ((models i).dim : 𝕜) *
        star (character (models i).rep (models i).continuous_rep g) := by
  simp only [finiteTypeIdempotent_def, sum_apply, compactTypeIdempotent_apply,
    finrank_euclideanSpace_fin]

/-- Inverting the argument of `e_S` conjugates its value, since the models are unitary. -/
theorem finiteTypeIdempotent_apply_inv (S : Finset ι) (g : G) :
    finiteTypeIdempotent models S g⁻¹ = star (finiteTypeIdempotent models S g) := by
  simp [character_apply_inv _ _ (models _).isUnitary]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The element `e_S` is central. -/
theorem commute_finiteTypeIdempotent (S : Finset ι) (a : CompactHeckeAlgebra 𝕜 G) :
    Commute (finiteTypeIdempotent models S) a :=
  .sum_left _ _ _ fun _ _ ↦ commute_compactTypeIdempotent _ _ a

variable [IsAlgClosed 𝕜] {models}

/-- **The product of two finite-type idempotents**: `e_S * e_T = e_{S ∩ T}`, for pairwise
inequivalent models over an algebraically closed field. -/
theorem finiteTypeIdempotent_mul_finiteTypeIdempotent [DecidableEq ι]
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (S T : Finset ι) :
    finiteTypeIdempotent models S * finiteTypeIdempotent models T =
      finiteTypeIdempotent models (S ∩ T) := by
  have hij (i j : ι) : compactTypeIdempotent (models i).rep (models i).continuous_rep *
      compactTypeIdempotent (models j).rep (models j).continuous_rep =
        if i = j then compactTypeIdempotent (models i).rep (models i).continuous_rep else 0 := by
    split_ifs with hij
    · subst hij
      exact isIdempotentElem_compactTypeIdempotent _ (models i).isIrreducible
    · exact compactTypeIdempotent_mul_compactTypeIdempotent_eq_zero _ (models i).isIrreducible _
        (models j).isIrreducible (h hij)
  simp only [finiteTypeIdempotent_def, Finset.sum_mul_sum, hij, Finset.sum_ite_eq,
    Finset.sum_ite_mem]

/-- `e_S * e_T = e_S` for `S ⊆ T`, for pairwise inequivalent models over an algebraically closed
field. -/
theorem finiteTypeIdempotent_mul_finiteTypeIdempotent_of_subset
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S T : Finset ι} (hST : S ⊆ T) :
    finiteTypeIdempotent models S * finiteTypeIdempotent models T =
      finiteTypeIdempotent models S := by
  classical
  rw [finiteTypeIdempotent_mul_finiteTypeIdempotent h, Finset.inter_eq_left.2 hST]

/-- The element `e_S` is idempotent, for pairwise inequivalent models over an algebraically closed
field. -/
theorem isIdempotentElem_finiteTypeIdempotent
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (S : Finset ι) : IsIdempotentElem (finiteTypeIdempotent models S) :=
  finiteTypeIdempotent_mul_finiteTypeIdempotent_of_subset h subset_rfl

variable (models) in
/-- **The right ideals generated by the `e_S` grow with `S`**: for `S ⊆ T`, `e_S = e_T * a` for some
`a`, over an algebraically closed field. No inequivalence of the models is assumed: if `n` members
of `T` are equivalent to `σ_i`, then `e_T * e_{σ_i} = n • e_{σ_i}`. -/
theorem exists_finiteTypeIdempotent_mul_eq_of_subset {S T : Finset ι} (hST : S ⊆ T) :
    ∃ a, finiteTypeIdempotent models T * a = finiteTypeIdempotent models S := by
  classical
  have h (i) (hi : i ∈ S) : ∃ a, finiteTypeIdempotent models T * a =
      compactTypeIdempotent (models i).rep (models i).continuous_rep := by
    let R := T.filter fun j ↦ Nonempty (_root_.ContRepresentation.Equiv (models j).rep
      (models i).rep)
    have hR : (R.card : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨hST hi, ⟨.refl _⟩⟩))
    have key : finiteTypeIdempotent models T *
        compactTypeIdempotent (models i).rep (models i).continuous_rep =
          (R.card : 𝕜) • compactTypeIdempotent (models i).rep (models i).continuous_rep := by
      rw [finiteTypeIdempotent_def, Finset.sum_mul, Nat.cast_smul_eq_nsmul, ← Finset.sum_const,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [compactTypeIdempotent_eq_of_equiv (models j).continuous_rep (models i).continuous_rep
          (nonempty_equiv_iff.1 hj).some]
        exact isIdempotentElem_compactTypeIdempotent _ (models i).isIrreducible
      · exact compactTypeIdempotent_mul_compactTypeIdempotent_eq_zero _ (models j).isIrreducible _
          (models i).isIrreducible (not_nonempty_iff.1 hj)
    exact ⟨(R.card : 𝕜)⁻¹ • compactTypeIdempotent (models i).rep (models i).continuous_rep, by
      rw [mul_smul_comm, key, inv_smul_smul₀ hR]⟩
  choose! a ha using h
  exact ⟨∑ i ∈ S, a i, by
    rw [Finset.mul_sum, Finset.sum_congr rfl ha, finiteTypeIdempotent_def models S]⟩

/-- Over an algebraically closed field, for every finite `S` there is a finite `T` such that `e_T`
fixes `e_{σ_i}` for all `i ∈ S`. No inequivalence of the models is assumed: `T` has one index for
each class met by `S`. -/
private theorem exists_forall_finiteTypeIdempotent_mul_eq (models : ι → IrrepModel 𝕜 G)
    (S : Finset ι) : ∃ T, ∀ i ∈ S,
      finiteTypeIdempotent models T *
          compactTypeIdempotent (models i).rep (models i).continuous_rep =
        compactTypeIdempotent (models i).rep (models i).continuous_rep := by
  classical
  let r : Setoid ι :=
    { r i j := Nonempty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep)
      iseqv := ⟨fun _ ↦ ⟨.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩ }
  -- The chosen representatives of the classes are pairwise inequivalent.
  have hp : Pairwise fun a b : Quotient r ↦ IsEmpty
      (_root_.ContRepresentation.Equiv (models a.out).rep (models b.out).rep) := fun a b hab ↦
    ⟨fun e ↦ hab (Quotient.out_equiv_out.1 ⟨e⟩)⟩
  let R : Finset (Quotient r) := S.image (Quotient.mk r)
  refine ⟨R.map ⟨Quotient.out, Quotient.out_injective⟩, fun i hi ↦ ?_⟩
  obtain ⟨e⟩ : Nonempty (_root_.ContRepresentation.Equiv (models i).rep
      (models (Quotient.mk r i).out).rep) := Setoid.symm (Quotient.mk_out (s := r) i)
  have hR : finiteTypeIdempotent models (R.map ⟨Quotient.out, Quotient.out_injective⟩) =
      finiteTypeIdempotent (fun a : Quotient r ↦ models a.out) R := by
    simp [finiteTypeIdempotent_def]
  rw [compactTypeIdempotent_eq_of_equiv _ (models (Quotient.mk r i).out).continuous_rep
    (nonempty_equiv_iff.1 ⟨e⟩).some, hR, ← finiteTypeIdempotent_singleton
      (fun a : Quotient r ↦ models a.out) (Quotient.mk r i),
    (commute_finiteTypeIdempotent _ R _).eq,
    finiteTypeIdempotent_mul_finiteTypeIdempotent_of_subset hp
      (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hi))]

/-- **Vectors of finitely many types are fixed by some `e_S`.** Let the Hecke algebra over an
algebraically closed field act on a module `M` through `φ`. A sum of vectors in the images of the
`e_{σ_i}` is fixed by `e_S` for some finite `S`. -/
theorem exists_finiteTypeIdempotent_apply_eq_self_of_mem_iSup
    {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    (φ : CompactHeckeAlgebra 𝕜 G →ₙₐ[𝕜] Module.End 𝕜 M) {m : M}
    (hm : m ∈ ⨆ i, LinearMap.range
      (φ (compactTypeIdempotent (models i).rep (models i).continuous_rep))) :
    ∃ S, φ (finiteTypeIdempotent models S) m = m := by
  obtain ⟨S, hS⟩ := (Submodule.mem_iSup_iff_exists_finset).1 hm
  obtain ⟨T, hT⟩ := exists_forall_finiteTypeIdempotent_mul_eq models S
  refine ⟨T, ?_⟩
  have hle : ⨆ i ∈ S, LinearMap.range
      (φ (compactTypeIdempotent (models i).rep (models i).continuous_rep)) ≤
        LinearMap.eqLocus (φ (finiteTypeIdempotent models T)) .id := by
    refine iSup₂_le fun i hi ↦ ?_
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_eqLocus, ← mul_apply_eq_comp, ← map_mul, hT i hi, LinearMap.id_apply]
  exact LinearMap.mem_eqLocus.1 (hle hS)

/-- **The finite-type idempotents are local units**: over an algebraically closed field, for a
skeleton of the unitary dual, every element of the Hecke algebra is fixed by some `e_S`. -/
theorem exists_finiteTypeIdempotent_mul_eq_self (h : IsIrrepSkeleton models)
    (a : CompactHeckeAlgebra 𝕜 G) : ∃ S, finiteTypeIdempotent models S * a = a := by
  let φ : CompactHeckeAlgebra 𝕜 G →ₙₐ[𝕜] Module.End 𝕜 (CompactHeckeAlgebra 𝕜 G) :=
    .lmul 𝕜 (CompactHeckeAlgebra 𝕜 G)
  have hφ (b c : CompactHeckeAlgebra 𝕜 G) : φ b c = b * c := by simp [φ]
  simp only [← hφ]
  refine exists_finiteTypeIdempotent_apply_eq_self_of_mem_iSup φ ?_
  -- The span of the ideals `e_{σ_i} * R(G)` contains the matrix coefficients of the models.
  have hle : modelSubmodule models ≤ (⨆ i, LinearMap.range
      (φ (compactTypeIdempotent (models i).rep (models i).continuous_rep))).map
        (toContinuousMap 𝕜 G) := by
    refine modelSubmodule_le_iff.2 fun i v w ↦ Submodule.mem_map.2 ⟨toConv ⟨_,
      matrixCoeff_mem_representativeSubmodule _ (models i).continuous_rep v w⟩,
      Submodule.mem_iSup_of_mem i ?_, toContinuousMap_toConv _⟩
    exact LinearMap.mem_range.2 ⟨_, (hφ _ _).trans <|
      compactTypeIdempotent_mul_matrixCoeff _ (models i).isIrreducible v w⟩
  rw [h.modelSubmodule_eq_representativeSubmodule] at hle
  obtain ⟨b, hb, hba⟩ := hle a.toContinuousMap_mem
  rwa [toContinuousMap_injective hba] at hb

/-- Over an algebraically closed field, for a skeleton of the unitary dual, finitely many elements
of the Hecke algebra have a common local unit `e_S`. -/
theorem exists_finiteTypeIdempotent_forall_mul_eq_self (h : IsIrrepSkeleton models)
    (s : Finset (CompactHeckeAlgebra 𝕜 G)) :
    ∃ S, ∀ a ∈ s, finiteTypeIdempotent models S * a = a := by
  classical
  choose F hF using exists_finiteTypeIdempotent_mul_eq_self h
  refine ⟨s.biUnion F, fun a ha ↦ ?_⟩
  rw [← hF a, ← mul_assoc, (commute_finiteTypeIdempotent models _ _).eq,
    finiteTypeIdempotent_mul_finiteTypeIdempotent_of_subset h.pairwise_isEmpty_equiv
      (Finset.subset_biUnion_of_mem F ha)]

/-- **The Hecke algebra of a compact group is idempotented**, over an algebraically closed field. -/
instance instIsIdempotented : IsIdempotented (CompactHeckeAlgebra 𝕜 G) where
  exists_isIdempotentElem s := by
    have h := isIrrepSkeleton_model 𝕜 G
    obtain ⟨S, hS⟩ := exists_finiteTypeIdempotent_forall_mul_eq_self h s
    exact ⟨_, isIdempotentElem_finiteTypeIdempotent h.pairwise_isEmpty_equiv S, fun a ha ↦
      ⟨hS a ha, (commute_finiteTypeIdempotent _ S a).eq.symm.trans (hS a ha)⟩⟩

end TauCeti.CompactHeckeAlgebra
