/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple left ideals of tableau path idempotents

In the split Hecke algebra, the left ideal `H e_t` of a tableau path idempotent is a concrete
copy of the seminormal module of its shape. The equivalence takes the column indexed by `t`
in the split matrix block. Its inverse inserts that column and sets every other column and
block to zero. Thus the regular algebra contains a tableau basis of each simple module.

The equivalence intertwines left multiplication with the seminormal action. In particular,
the range of right multiplication by `e_t` is simple and has dimension `standardCount`.
The construction works over any field satisfying the quantum-integer criterion, including
the group-algebra fibre `q² = 1`.

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau Matrix

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
  (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))

/-- An element of `H e_t` has zero entries outside the column `t` of the block of its shape. -/
theorem seminormalPiEquiv_apply_of_mem_pathIdeal
    {x : TypeAHeckeAlgebra K q n} (hx : x ∈ Ideal.span {seminormalPathIdempotent hn t})
    (μ : n.Partition) (U V : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    seminormalPiEquiv hn x μ U V =
      if h : μ = t.1 then
        if h ▸ V = t.2 then seminormalPiEquiv hn x t.1 (h ▸ U) t.2 else 0
      else 0 := by
  have hfixed : x * seminormalPathIdempotent hn t = x := by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mul_assoc, seminormalPathIdempotent_mul, ite_eq_left rfl]
  have hx' := congrArg (fun y => seminormalPiEquiv hn y μ U V) hfixed
  simp only [map_mul, Pi.mul_apply, seminormalPiEquiv_seminormalPathIdempotent,
    mul_diagonal] at hx'
  by_cases h : μ = t.1
  · subst μ
    by_cases hV : V = t.2
    · subst V
      simp
    · have hs : (⟨t.1, V⟩ : Σ μ : n.Partition,
          StandardYoungTableau (YoungDiagram.ofPartition μ)) ≠ t := by
        intro he
        exact hV (eq_of_heq (Sigma.mk.inj_iff.mp (he.trans (Sigma.eta t).symm)).2)
      simpa only [dite_true, ite_eq_right hV, ite_eq_right hs, mul_zero] using hx'.symm
  · have hs : (⟨μ, V⟩ : Σ μ : n.Partition,
        StandardYoungTableau (YoungDiagram.ofPartition μ)) ≠ t := by
      intro he
      exact h (congrArg Sigma.fst he)
    simpa only [dite_eq_right h, ite_eq_right hs, mul_zero] using hx'.symm

/-- The column map on the left ideal of a tableau path idempotent. -/
private noncomputable def seminormalPathIdealColumn :
    Ideal.span {seminormalPathIdempotent hn t} →ₗ[K]
      (StandardYoungTableau (YoungDiagram.ofPartition t.1) → K) where
  toFun x U := seminormalPiEquiv hn x.val t.1 U t.2
  map_add' x y := by
    ext U
    simp only [Submodule.coe_add, map_add, Pi.add_apply, Matrix.add_apply]
  map_smul' r x := by
    ext U
    simp only [Submodule.coe_smul_of_tower, map_smul, Pi.smul_apply, Matrix.smul_apply,
      RingHom.id_apply]

/-- The column map evaluates the split matrix block at the selected tableau column. -/
@[simp]
private theorem seminormalPathIdealColumn_apply
    (x : Ideal.span {seminormalPathIdempotent hn t})
    (U : StandardYoungTableau (YoungDiagram.ofPartition t.1)) :
    seminormalPathIdealColumn hn t x U = seminormalPiEquiv hn x.val t.1 U t.2 :=
  (rfl)

private theorem seminormalPathIdealColumn_bijective :
    Function.Bijective (seminormalPathIdealColumn hn t) := by
  classical
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply (seminormalPiEquiv hn).injective
    funext μ U V
    rw [seminormalPiEquiv_apply_of_mem_pathIdeal hn t x.property,
      seminormalPiEquiv_apply_of_mem_pathIdeal hn t y.property]
    split <;> rename_i h
    · split
      · exact congrFun hxy _
      · rfl
    · rfl
  · intro v
    let M : Matrix (StandardYoungTableau (YoungDiagram.ofPartition t.1))
        (StandardYoungTableau (YoungDiagram.ofPartition t.1)) K :=
      fun U V => if V = t.2 then v U else 0
    let a := (seminormalPiEquiv hn).symm (Pi.single t.1 M)
    refine ⟨⟨a * seminormalPathIdempotent hn t, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩, ?_⟩
    ext U
    simp only [seminormalPathIdealColumn_apply, map_mul, Pi.mul_apply,
      seminormalPiEquiv_seminormalPathIdempotent, mul_diagonal, Sigma.eta, ite_true, mul_one]
    simp only [a, AlgEquiv.apply_symm_apply]
    rw [Pi.single_eq_same]
    exact ite_eq_left rfl

/-- The left ideal of a path idempotent is linearly equivalent to the tableau space of its shape.
The map extracts column `t`; its inverse inserts that column in the single shape block. -/
noncomputable def seminormalPathIdealEquiv :
    Ideal.span {seminormalPathIdempotent hn t} ≃ₗ[K]
      (StandardYoungTableau (YoungDiagram.ofPartition t.1) → K) :=
  LinearEquiv.ofBijective (seminormalPathIdealColumn hn t)
    (seminormalPathIdealColumn_bijective hn t)

/-- The path-ideal equivalence extracts the selected column of the split matrix. -/
@[simp]
theorem seminormalPathIdealEquiv_apply
    (x : Ideal.span {seminormalPathIdempotent hn t})
    (U : StandardYoungTableau (YoungDiagram.ofPartition t.1)) :
    seminormalPathIdealEquiv hn t x U = seminormalPiEquiv hn x.val t.1 U t.2 :=
  (rfl)

/-- The inverse equivalence has only the prescribed column in the prescribed block. -/
@[simp high]
theorem seminormalPiEquiv_seminormalPathIdealEquiv_symm
    (v : StandardYoungTableau (YoungDiagram.ofPartition t.1) → K)
    (μ : n.Partition) (U V : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    seminormalPiEquiv hn ((seminormalPathIdealEquiv hn t).symm v).val μ U V =
      if h : μ = t.1 then if h ▸ V = t.2 then v (h ▸ U) else 0 else 0 := by
  rw [seminormalPiEquiv_apply_of_mem_pathIdeal hn t
    ((seminormalPathIdealEquiv hn t).symm v).property]
  split
  · split
    · exact congrFun ((seminormalPathIdealEquiv hn t).apply_symm_apply v) _
    · rfl
  · rfl

/-- Left multiplication in the path ideal is the seminormal matrix action on its column. -/
theorem seminormalPathIdealEquiv_smul (a : TypeAHeckeAlgebra K q n)
    (x : Ideal.span {seminormalPathIdempotent hn t}) :
    seminormalPathIdealEquiv hn t (a • x) =
      seminormalPiEquiv hn a t.1 *ᵥ seminormalPathIdealEquiv hn t x := by
  ext U
  simp only [seminormalPathIdealEquiv_apply, Submodule.coe_smul, smul_eq_mul, map_mul,
    Pi.mul_apply, Matrix.mul_apply, mulVec, dotProduct]

/-- The regular path ideal has a basis indexed by the standard tableaux of its shape. -/
noncomputable def seminormalPathIdealBasis :
    Module.Basis (StandardYoungTableau (YoungDiagram.ofPartition t.1)) K
      (Ideal.span {seminormalPathIdempotent hn t}) :=
  (Pi.basisFun K _).map (seminormalPathIdealEquiv hn t).symm

/-- In split coordinates, a path-ideal basis vector is the corresponding matrix unit. -/
@[simp high]
theorem seminormalPiEquiv_seminormalPathIdealBasis
    (W : StandardYoungTableau (YoungDiagram.ofPartition t.1))
    (μ : n.Partition) (U V : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    seminormalPiEquiv hn (seminormalPathIdealBasis hn t W).val μ U V =
      if h : μ = t.1 then
        if h ▸ V = t.2 then
          (Pi.single W (1 : K) : StandardYoungTableau (YoungDiagram.ofPartition t.1) → K)
            (h ▸ U)
        else 0
      else 0 := by
  classical
  rw [seminormalPathIdealBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    seminormalPiEquiv_seminormalPathIdealEquiv_symm]

/-- The left ideal `H e_t` is simple under left multiplication by the Hecke algebra. -/
theorem isSimpleModule_seminormalPathIdeal :
    IsSimpleModule (TypeAHeckeAlgebra K q n) (Ideal.span {seminormalPathIdempotent hn t}) := by
  classical
  let V := StandardYoungTableau (YoungDiagram.ofPartition t.1) → K
  let : Nonempty (StandardYoungTableau (YoungDiagram.ofPartition t.1)) := ⟨t.2⟩
  let σ : TypeAHeckeAlgebra K q n →ₐ[K] Module.End K V :=
    (Matrix.toLinAlgEquiv' : Matrix _ _ K ≃ₐ[K] Module.End K V).toAlgHom.comp
      ((Pi.evalAlgHom K (fun μ : n.Partition =>
        Matrix (StandardYoungTableau (YoungDiagram.ofPartition μ))
          (StandardYoungTableau (YoungDiagram.ofPartition μ)) K) t.1).comp
        (seminormalPiEquiv hn).toAlgHom)
  have hσ : Function.Surjective σ :=
    (Matrix.toLinAlgEquiv' : Matrix _ _ K ≃ₐ[K] Module.End K V).surjective.comp
      ((Function.surjective_eval t.1).comp (seminormalPiEquiv hn).surjective)
  let := Module.compHom V σ.toRingHom
  let : RingHomSurjective σ.toRingHom := ⟨hσ⟩
  -- The restricted scalar action is evaluation of σ, so the identity is σ-semilinear.
  let l : V →ₛₗ[σ.toRingHom] V :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hsimple : IsSimpleModule (TypeAHeckeAlgebra K q n) V :=
    (LinearMap.isSimpleModule_iff_of_bijective l Function.bijective_id).mpr inferInstance
  let e : Ideal.span {seminormalPathIdempotent hn t} →ₗ[TypeAHeckeAlgebra K q n] V :=
    { toFun := seminormalPathIdealEquiv hn t
      map_add' := (seminormalPathIdealEquiv hn t).map_add
      -- σ is the matrix action, whose evaluation is mulVec.
      map_smul' := fun a x => seminormalPathIdealEquiv_smul hn t a x }
  exact (LinearMap.isSimpleModule_iff_of_bijective e
    (seminormalPathIdealEquiv hn t).bijective).mpr hsimple

/-- The dimension of a regular path ideal is the number of standard tableaux of its shape. -/
theorem finrank_seminormalPathIdeal :
    Module.finrank K (Ideal.span {seminormalPathIdempotent hn t}) =
      standardCount (YoungDiagram.ofPartition t.1) := by
  rw [Module.finrank_eq_card_basis (seminormalPathIdealBasis hn t), standardCount_def]

end TauCeti.TypeAHeckeAlgebra
