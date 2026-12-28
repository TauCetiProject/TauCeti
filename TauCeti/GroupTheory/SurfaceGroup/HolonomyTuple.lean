/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.Basic

/-!
# The holonomy tuple of a representation of a closed surface group

Let `Γ` be a group with an isomorphism `e : S⁺(g, 0) ≃* Γ` from the group of the closed orientable
surface of genus `g`, for instance the fundamental group of such a surface. A homomorphism
`ρ : Γ →* G` is determined by the tuple of pairs

`x_j = ((ρ (e aⱼ))⁻¹, (ρ (e bⱼ))⁻¹)`, `j : Fin g`,

its **holonomy tuple** (`TauCeti.SurfaceGroup.holonomyTuple`), which solves the surface relation
`⁅x₁, y₁⁆ ⋯ ⁅x_g, y_g⁆ = 1`, and every solution arises
(`TauCeti.SurfaceGroup.holonomyTupleEquiv`). The inverses translate between the convention
`[x, y] = x⁻¹ y⁻¹ x y` of the surface relator and `⁅x, y⁆ = x y x⁻¹ y⁻¹`. Conjugating
`ρ` conjugates the tuple (`TauCeti.SurfaceGroup.holonomyTuple_conjAct_smul`), so the stabilizer of
the tuple under simultaneous conjugation is the centralizer of the image of `ρ`
(`TauCeti.SurfaceGroup.centralizerEquivStabilizerHolonomyTuple`).

## Main definitions

* `TauCeti.SurfaceGroup.holonomyTuple`: the holonomy tuple of a homomorphism `Γ →* G`.
* `TauCeti.SurfaceGroup.orientableSolutionsEquiv`: the solutions of the closed surface relation in
  the two commutator conventions, identified by inverting all entries.
* `TauCeti.SurfaceGroup.holonomyTupleEquiv`: the bijection of the homomorphisms `Γ →* G` with the
  solutions of the surface relation.
* `TauCeti.SurfaceGroup.centralizerEquivStabilizerHolonomyTuple`: the centralizer of the image of
  `ρ` as the stabilizer of its holonomy tuple.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1 (representations of a surface group as solutions of the surface relation).
-/

public section

open Function

namespace TauCeti.SurfaceGroup

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} (e : Orientable g 0 ≃* Γ)

/-- The **holonomy tuple** of a homomorphism `ρ : Γ →* G`, for a presentation
`e : S⁺(g, 0) ≃* Γ` of `Γ` as the group of the closed orientable surface of genus `g`: the pairs
`((ρ (e aⱼ))⁻¹, (ρ (e bⱼ))⁻¹)` for `j : Fin g`. -/
def holonomyTuple (ρ : Γ →* G) (j : Fin g) : G × G :=
  ((ρ (e (Orientable.a g 0 j)))⁻¹, (ρ (e (Orientable.b g 0 j)))⁻¹)

@[simp]
theorem holonomyTuple_apply (ρ : Γ →* G) (j : Fin g) :
    holonomyTuple e ρ j = ((ρ (e (Orientable.a g 0 j)))⁻¹, (ρ (e (Orientable.b g 0 j)))⁻¹) :=
  (rfl)

/-- The solutions `(α, β)` of the relation `[α₁, β₁] ⋯ [α_g, β_g] = 1` of the closed orientable
surface, in the convention `[x, y] = x⁻¹ y⁻¹ x y`, correspond to the solutions of
`⁅x₁, y₁⁆ ⋯ ⁅x_g, y_g⁆ = 1`, with `⁅x, y⁆ = x y x⁻¹ y⁻¹`, by inverting all entries. -/
def orientableSolutionsEquiv (g : ℕ) (G : Type*) [Group G] :
    {t : (Fin g → G) × (Fin g → G) × (Fin 0 → G) // orientableWord t.1 t.2.1 t.2.2 = 1} ≃
      {x : Fin g → G × G // commutatorProduct g x = 1} where
  toFun t := ⟨fun j ↦ ((t.val.1 j)⁻¹, (t.val.2.1 j)⁻¹), by
    rw [← orientableWord_inv_eq_commutatorProduct]
    simpa [Subsingleton.elim t.val.2.2 Fin.elim0] using t.property⟩
  invFun x := ⟨(fun j ↦ (x.val j).1⁻¹, fun j ↦ (x.val j).2⁻¹, Fin.elim0),
    (orientableWord_inv_eq_commutatorProduct _).trans x.property⟩
  left_inv t := Subtype.ext <| Prod.ext (by simp) <| Prod.ext (by simp) (Subsingleton.elim _ _)
  right_inv x := by ext <;> simp

@[simp]
theorem coe_orientableSolutionsEquiv_apply
    (t : {t : (Fin g → G) × (Fin g → G) × (Fin 0 → G) // orientableWord t.1 t.2.1 t.2.2 = 1})
    (j : Fin g) :
    (orientableSolutionsEquiv g G t : Fin g → G × G) j = ((t.val.1 j)⁻¹, (t.val.2.1 j)⁻¹) :=
  (rfl)

@[simp]
theorem coe_orientableSolutionsEquiv_symm_apply
    (x : {x : Fin g → G × G // commutatorProduct g x = 1}) :
    ((orientableSolutionsEquiv g G).symm x : (Fin g → G) × (Fin g → G) × (Fin 0 → G)) =
      (fun j ↦ (x.val j).1⁻¹, fun j ↦ (x.val j).2⁻¹, Fin.elim0) :=
  (rfl)

/-- **Representations of a closed surface group as solutions of the surface relation**: sending a
homomorphism `ρ : Γ →* G` to its holonomy tuple is a bijection onto the tuples of pairs with
`⁅x₁, y₁⁆ ⋯ ⁅x_g, y_g⁆ = 1`. It is evaluation at the generators
(`TauCeti.SurfaceGroup.Orientable.homEquiv`), read through `e` and with all entries inverted. -/
def holonomyTupleEquiv : (Γ →* G) ≃ {x : Fin g → G × G // commutatorProduct g x = 1} :=
  e.symm.monoidHomCongrLeftEquiv.trans <|
    Orientable.homEquiv.trans (orientableSolutionsEquiv g G)

@[simp]
theorem coe_holonomyTupleEquiv_apply (ρ : Γ →* G) :
    (holonomyTupleEquiv e ρ : Fin g → G × G) = holonomyTuple e ρ := by
  ext <;> simp [holonomyTupleEquiv]

/-- The holonomy tuple solves the surface relation. -/
theorem commutatorProduct_holonomyTuple (ρ : Γ →* G) :
    commutatorProduct g (holonomyTuple e ρ) = 1 :=
  coe_holonomyTupleEquiv_apply e ρ ▸ (holonomyTupleEquiv e ρ).property

@[simp]
theorem holonomyTupleEquiv_symm_apply_a (x : {x : Fin g → G × G // commutatorProduct g x = 1})
    (j : Fin g) :
    (holonomyTupleEquiv e).symm x (e (Orientable.a g 0 j)) = (x.val j).1⁻¹ := by
  simp [holonomyTupleEquiv]

@[simp]
theorem holonomyTupleEquiv_symm_apply_b (x : {x : Fin g → G × G // commutatorProduct g x = 1})
    (j : Fin g) :
    (holonomyTupleEquiv e).symm x (e (Orientable.b g 0 j)) = (x.val j).2⁻¹ := by
  simp [holonomyTupleEquiv]

/-- A homomorphism is determined by its holonomy tuple. -/
theorem holonomyTuple_injective : Injective (holonomyTuple e : (Γ →* G) → Fin g → G × G) :=
  fun ρ σ h ↦ (holonomyTupleEquiv e).injective <| Subtype.ext <| by
    rw [coe_holonomyTupleEquiv_apply, coe_holonomyTupleEquiv_apply, h]

/-- Conjugating a homomorphism conjugates its holonomy tuple. -/
theorem holonomyTuple_conjAct_smul (k : ConjAct G) (ρ : Γ →* G) :
    holonomyTuple e (k • ρ) = k • holonomyTuple e ρ := by
  have h := Orientable.homEquiv_conjAct_smul k (ρ.comp e.toMonoidHom)
  simp only [Orientable.homEquiv_apply, Prod.smul_mk, Prod.mk.injEq] at h
  funext j
  rw [Pi.smul_apply, holonomyTuple_apply, holonomyTuple_apply, Prod.smul_mk, smul_inv', smul_inv']
  exact Prod.ext (congrArg (·⁻¹) (congrFun h.1 j)) (congrArg (·⁻¹) (congrFun h.2.1 j))

/-- The elements fixing the holonomy tuple of `ρ` under simultaneous conjugation are those which
commute with the values of `ρ`. -/
theorem toConjAct_mem_stabilizer_holonomyTuple_iff {ρ : Γ →* G} {u : G} :
    ConjAct.toConjAct u ∈ MulAction.stabilizer (ConjAct G) (holonomyTuple e ρ) ↔
      u ∈ Subgroup.centralizer (Set.range ρ) := by
  rw [MulAction.mem_stabilizer_iff, ← holonomyTuple_conjAct_smul,
    (holonomyTuple_injective e).eq_iff, Subgroup.mem_centralizer_iff, Set.forall_mem_range,
    DFunLike.ext_iff]
  refine forall_congr' fun γ ↦ ?_
  rw [MonoidHom.conjAct_smul_def, ConjAct.ofConjAct_toConjAct, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_eq_iff_eq_mul, eq_comm]

/-- The centralizer of the values of `ρ` is the stabilizer of its holonomy tuple under
simultaneous conjugation. -/
def centralizerEquivStabilizerHolonomyTuple (ρ : Γ →* G) :
    Subgroup.centralizer (Set.range ρ) ≃*
      MulAction.stabilizer (ConjAct G) (holonomyTuple e ρ) where
  toEquiv := ConjAct.toConjAct.toEquiv.subtypeEquiv fun _ ↦
    (toConjAct_mem_stabilizer_holonomyTuple_iff e).symm
  map_mul' u v := Subtype.ext (map_mul ConjAct.toConjAct u.val v.val)

@[simp]
theorem coe_centralizerEquivStabilizerHolonomyTuple_apply (ρ : Γ →* G)
    (u : Subgroup.centralizer (Set.range ρ)) :
    (centralizerEquivStabilizerHolonomyTuple e ρ u : ConjAct G) = ConjAct.toConjAct (u : G) :=
  (rfl)

@[simp]
theorem coe_centralizerEquivStabilizerHolonomyTuple_symm_apply (ρ : Γ →* G)
    (k : MulAction.stabilizer (ConjAct G) (holonomyTuple e ρ)) :
    ((centralizerEquivStabilizerHolonomyTuple e ρ).symm k : G) =
      ConjAct.ofConjAct (k : ConjAct G) :=
  (rfl)

end TauCeti.SurfaceGroup
