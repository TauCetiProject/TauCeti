/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.GroupTheory.Coxeter.Reye.ModTwo
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Polar.Quotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Projective
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Transvection.Basic
import TauCeti.GroupTheory.GroupExtension.Splitting
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# The isometries of the Reye quadratic form fixing its polar radical

Let `q` be the quadratic form `TauCeti.reyeQuadratic` on `H = F₂¹⁰`, the reduction modulo `2` of
half the norm of the Reye lattice, and `b` its polar form. The radical of `b` is the plane spanned
by `u = e₀ + e₅ + e₇ + e₉` and `z = e₁ + e₃ + e₅ + e₇ + e₉`, with `q(u) = 0` and `q(z) = 1`, so `q`
does not descend to the eight-dimensional symplectic space `H / rad(b)`
(`TauCeti.ReyeSymplecticQuotient`). The reflection group of the Reye lattice acts on `H` through
the group `O_rad` of isometries of `q` fixing `rad(b)` pointwise
(`TauCeti.reyeRadicalFixingSubgroup`, defined in `TauCeti.GroupTheory.Coxeter.Reye.ModTwo`). This
file determines the structure of that group: it is a split extension

`1 → (H / rad(b))* → O_rad → Sp(H / rad(b)) → 1`.

* The map to the symplectic group `Sp(H / rad(b))` of the induced alternating form
  (`TauCeti.reyeSymplecticReduction`) is the action on the quotient. Composed with the action
  `TauCeti.reyeRadicalFixingAction` of the T246 Coxeter group, it gives the action of that group
  on `H / rad(b)` (`TauCeti.reyeSymplecticAction`), where the simple generators act by symplectic
  transvections. Since the T246 diagram is connected and the induced form is nondegenerate, a
  nonzero subspace of the dual `(H / rad(b))*` stable under precomposition with them is
  everything (`TauCeti.eq_top_of_comp_reyeSymplecticAction_simple_mem`).
* Its kernel consists of the **shears** `T_ℓ(x) = x + ℓ([x]) u` for linear forms `ℓ` on
  `H / rad(b)`, where `[x]` is the class of `x` (`TauCeti.reyeShear`,
  `TauCeti.range_reyeShear`). Conjugation acts on them through the dual action
  `g · ℓ = ℓ ∘ [g]⁻¹`, where `[g]` is the induced map on `H / rad(b)`
  (`TauCeti.mul_reyeShear_mul_inv`).
* A linear section `σ` of `H → H / rad(b)` (equivalently, a complement `V = range σ` of the
  radical) gives a splitting `g ↦ S_g` (`TauCeti.reyeSymplecticSection`), where in the
  decomposition `x = σ([x]) + r` with `r ∈ rad(b)`,

  `S_g(x) = σ(g [x]) + r + (q(σ(g [x])) + q(σ([x]))) z`.

  The correction term along `z` is what makes `S_g` an isometry of `q`: `q` is additive along
  `rad(b)` and `q(c z) = c`, so the correction compensates the change of `q` from `σ([x])` to
  `σ(g [x])`.

These are assembled into the group extension `TauCeti.reyeRadicalFixingExtension` and its
splitting `TauCeti.reyeRadicalFixingSplitting`, so that Mathlib's
`GroupExtension.Splitting.semidirectProductMulEquiv` identifies `O_rad` with the semidirect
product `(H / rad(b))* ⋊ Sp(H / rad(b))`. Consequently a subgroup of `O_rad` containing every shear
and mapping onto `Sp(H / rad(b))` is all of `O_rad` (`TauCeti.eq_top_of_range_reyeShear_le`); this
is the criterion for identifying the image of the T246 reflection group modulo `2`.

## Main definitions

* `TauCeti.ReyeSymplecticQuotient`: the quotient `H / rad(b)`.
* `TauCeti.reyeSymplecticReduction`: the action of `O_rad` (`TauCeti.reyeRadicalFixingSubgroup`)
  on `H / rad(b)`, as isometries of the induced alternating form.
* `TauCeti.reyeSymplecticAction`: the induced action of the T246 Coxeter group on `H / rad(b)`.
* `TauCeti.reyeShear`: the shears `x ↦ x + ℓ([x]) u`.
* `TauCeti.reyeSymplecticSection`: the splitting determined by a linear section of the quotient
  map.
* `TauCeti.reyeRadicalFixingExtension`, `TauCeti.reyeRadicalFixingSplitting`: the split extension.

## Main results

* `TauCeti.eq_smul_reyeRadicalU_of_mem_ker`: the isotropic vectors of the radical are the multiples
  of `u`.
* `TauCeti.finrank_reyeSymplecticQuotient`: `H / rad(b)` is eight-dimensional.
* `TauCeti.mem_ker_reyeSymplecticReduction_iff`: an isometry acts trivially on `H / rad(b)` exactly
  when all its displacements `g x - x` lie in the polar radical; likewise for an element of the
  T246 Coxeter group (`TauCeti.mem_ker_reyeSymplecticAction_iff`).
* `TauCeti.reyeSymplecticAction_simple_apply`: the simple generator `sᵢ` acts on `H / rad(b)` as
  the symplectic transvection along `[eᵢ]`.
* `TauCeti.ker_reyeReductionAction_le_ker_reyeSymplecticAction`: the kernel of the action on `H`
  is contained in the kernel of the action on `H / rad(b)`.
* `TauCeti.eq_top_of_comp_reyeSymplecticAction_simple_mem`: a nonzero subspace of the dual of
  `H / rad(b)` stable under precomposition with the action of the simple generators is all of it.
* `TauCeti.reyeShear_injective`, `TauCeti.range_reyeShear`: the shears form the kernel of the
  symplectic reduction, freely parametrized by the dual of `H / rad(b)`.
* `TauCeti.mul_reyeShear_mul_inv`: conjugating a shear by `g` precomposes its linear form with
  the inverse of the induced symplectic map.
* `TauCeti.reyeSymplecticReduction_reyeSymplecticSection`,
  `TauCeti.reyeSymplecticReduction_surjective`: the section is a right inverse of the reduction,
  which is therefore surjective.
* `TauCeti.reyeSymplecticSection_eq_reyeShear_mul_mul_inv`: changing the section `σ` conjugates
  the splitting by the shear of the `u`-coordinate of the change.
* `TauCeti.reyeRadicalFixingExtension_conjAct_apply`,
  `TauCeti.reyeRadicalFixingSplitting_conjAct_apply`: in the semidirect product decomposition the
  symplectic group acts on the dual of `H / rad(b)` by `g · ℓ = ℓ ∘ g⁻¹`.
* `TauCeti.reyeRadicalFixingSplitting_semidirectProductMulEquiv_symm_left_apply`: the dual
  coordinate of an isometry in the semidirect product decomposition.
* `TauCeti.eq_top_of_range_reyeShear_le`: a subgroup containing the shears and mapping onto the
  symplectic group is all of `O_rad`.

## References

* F. Cossec, I. Dolgachev, *On automorphisms of nodal Enriques surfaces*, Bull. Amer. Math. Soc.
  12 (1985), 247–249, §2 and Proposition 1.
-/

public section

open QuadraticMap
open TauCeti.QuadraticMap (orthogonalGroup)

namespace TauCeti

/-- The quotient `H / rad(b)` of `F₂¹⁰` by the radical of the polar form of `reyeQuadratic`. The
polar form descends to it as the nondegenerate alternating form
`QuadraticMap.polarQuotientBilin reyeQuadratic`, but `reyeQuadratic` itself does not. -/
abbrev ReyeSymplecticQuotient : Type := ReyeReduction ⧸ LinearMap.ker (polarBilin reyeQuadratic)

/-- The symplectic quotient `H / rad(b)` is eight-dimensional. -/
@[simp]
theorem finrank_reyeSymplecticQuotient : Module.finrank (ZMod 2) ReyeSymplecticQuotient = 8 := by
  rw [Submodule.finrank_quotient, finrank_ker_polarBilin_reyeQuadratic, Module.finrank_fin_fun]

/-! ### The radical and the isotropic vectors in it -/

/-- The isotropic vectors of the polar radical are the multiples of `u = e₀ + e₅ + e₇ + e₉`; the
multiple is read off from the coordinate `y₀`. -/
theorem eq_smul_reyeRadicalU_of_mem_ker {y : ReyeReduction}
    (hy : y ∈ LinearMap.ker (polarBilin reyeQuadratic)) (hq : reyeQuadratic y = 0) :
    y = y 0 • reyeRadicalU := by
  rw [ker_polarBilin_reyeQuadratic, Submodule.mem_span_pair] at hy
  obtain ⟨a, b, rfl⟩ := hy
  rw [reyeQuadratic_smul_add_smul] at hq
  subst hq
  revert a
  decide

/-- A vector of the polar radical is `v₀ u + b z` for some `b`. -/
private theorem exists_eq_smul_add_smul_of_mem_ker {v : ReyeReduction}
    (hv : v ∈ LinearMap.ker (polarBilin reyeQuadratic)) :
    ∃ b : ZMod 2, v = v 0 • reyeRadicalU + b • reyeRadicalZ := by
  rw [ker_polarBilin_reyeQuadratic, Submodule.mem_span_pair] at hv
  obtain ⟨a, b, rfl⟩ := hv
  exact ⟨b, by simp [reyeRadicalU, reyeRadicalZ]⟩

/-- Adding `a u + b z` to a vector changes its value under `q` by `b`. -/
private theorem reyeQuadratic_add_smul_add_smul (x : ReyeReduction) (a b : ZMod 2) :
    reyeQuadratic (x + (a • reyeRadicalU + b • reyeRadicalZ)) = reyeQuadratic x + b := by
  rw [map_add_of_mem_ker_polarBilin reyeQuadratic _ (add_mem
    (Submodule.smul_mem _ _ reyeRadicalU_mem_ker_polarBilin)
    (Submodule.smul_mem _ _ reyeRadicalZ_mem_ker_polarBilin)), reyeQuadratic_smul_add_smul]

/-! ### The symplectic reduction -/

/-- **The symplectic reduction**: the action of an isometry fixing the radical on the symplectic
quotient `H / rad(b)`, as an isometry of the induced alternating form. -/
noncomputable def reyeSymplecticReduction :
    reyeRadicalFixingSubgroup →* (polarQuotientBilin reyeQuadratic).isometryGroup :=
  (orthogonalGroupToPolarQuotient reyeQuadratic).comp reyeRadicalFixingSubgroup.subtype

/-- The symplectic reduction sends the class of `x` to the class of `g x`. -/
@[simp]
theorem reyeSymplecticReduction_apply_mk (g : reyeRadicalFixingSubgroup) (x : ReyeReduction) :
    ((reyeSymplecticReduction g : (polarQuotientBilin reyeQuadratic).isometryGroup) :
        ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (((g : orthogonalGroup reyeQuadratic) : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x) :=
  orthogonalGroupToPolarQuotient_apply_mk _ _ _

/-- **The kernel of the symplectic reduction**: `g` acts trivially on `H / rad(b)` exactly when
every displacement `g x - x` lies in the polar radical. -/
theorem mem_ker_reyeSymplecticReduction_iff {g : reyeRadicalFixingSubgroup} :
    g ∈ reyeSymplecticReduction.ker ↔ ∀ x : ReyeReduction,
      ((g : orthogonalGroup reyeQuadratic) : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x - x ∈
        LinearMap.ker (polarBilin reyeQuadratic) := by
  rw [MonoidHom.mem_ker, reyeSymplecticReduction, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    mem_ker_orthogonalGroupToPolarQuotient_iff, Subgroup.coe_subtype]

/-- **The action of the T246 Coxeter group on the symplectic quotient** `H / rad(b)`, by isometries
of the alternating form induced by the polar form. -/
noncomputable def reyeSymplecticAction :
    reyeDiagram.Group →* (polarQuotientBilin reyeQuadratic).isometryGroup :=
  reyeSymplecticReduction.comp reyeRadicalFixingAction

/-- The symplectic action factors through the action on `H` by isometries fixing the polar radical
pointwise. -/
theorem reyeSymplecticAction_def :
    reyeSymplecticAction = reyeSymplecticReduction.comp reyeRadicalFixingAction :=
  (rfl)

/-- The symplectic action of `w` sends the class of `x` to the class of `w x`. -/
@[simp]
theorem reyeSymplecticAction_apply_mk (w : reyeDiagram.Group) (x : ReyeReduction) :
    ((reyeSymplecticAction w : (polarQuotientBilin reyeQuadratic).isometryGroup) :
        ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ((reyeReductionAction w : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x) := by
  rw [reyeSymplecticAction_def, MonoidHom.comp_apply, reyeSymplecticReduction_apply_mk,
    coe_reyeRadicalFixingAction]

/-- **The simple generators act on the symplectic quotient by transvections**: `sᵢ` acts as the
symplectic transvection `y ↦ y + b(y, [eᵢ]) [eᵢ]` of the induced alternating form `b`. -/
@[simp]
theorem reyeSymplecticAction_simple_apply (i : Fin 10) (y : ReyeSymplecticQuotient) :
    ((reyeSymplecticAction (reyeDiagram.simple i) :
        (polarQuotientBilin reyeQuadratic).isometryGroup) :
        ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient) y =
      y + polarQuotientBilin reyeQuadratic y (Submodule.Quotient.mk (Pi.single i 1)) •
        Submodule.Quotient.mk (Pi.single i 1) := by
  induction y using Submodule.Quotient.induction_on with | H x => ?_
  rw [reyeSymplecticAction_apply_mk, reyeReductionAction_simple_apply, polarQuotientBilin_mk,
    Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]

/-- **The kernel `Wbar(2)` of the symplectic action**: `w` acts trivially on `H / rad(b)` exactly
when every displacement `w x - x` lies in the polar radical. -/
theorem mem_ker_reyeSymplecticAction_iff {w : reyeDiagram.Group} :
    w ∈ reyeSymplecticAction.ker ↔ ∀ x : ReyeReduction,
      (reyeReductionAction w : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x - x ∈
        LinearMap.ker (polarBilin reyeQuadratic) := by
  rw [reyeSymplecticAction_def, ← MonoidHom.comap_ker, Subgroup.mem_comap,
    mem_ker_reyeSymplecticReduction_iff, coe_reyeRadicalFixingAction]

/-- **`W(2) ≤ Wbar(2)`**: an element of the T246 Coxeter group acting trivially on `H` acts
trivially on `H / rad(b)`. -/
theorem ker_reyeReductionAction_le_ker_reyeSymplecticAction :
    reyeReductionAction.ker ≤ reyeSymplecticAction.ker := by
  rw [reyeSymplecticAction_def, ← MonoidHom.comap_ker, ← ker_reyeRadicalFixingAction]
  exact MonoidHom.ker_le_comap _ _

/-! ### Subspaces of the dual stable under the simple generators -/

section Stable

variable {S : Submodule (ZMod 2) (Module.Dual (ZMod 2) ReyeSymplecticQuotient)}
  (hS : ∀ (i : Fin 10), ∀ ℓ ∈ S, ℓ ∘ₗ ((reyeSymplecticAction (reyeDiagram.simple i) :
    (polarQuotientBilin reyeQuadratic).isometryGroup) :
      ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient).toLinearMap ∈ S)
include hS

/-- If `S` contains a form `ℓ` with `ℓ([eᵢ]) = 1`, then it contains `b([eᵢ], ·)`, which is
`ℓ ∘ [sᵢ] - ℓ`. -/
private theorem polarQuotientBilin_mem_of_apply_eq_one
    {ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient} (hℓ : ℓ ∈ S) {i : Fin 10}
    (hi : ℓ (Submodule.Quotient.mk (Pi.single i 1)) = 1) :
    polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) ∈ S := by
  have h : polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) =
      ℓ ∘ₗ ((reyeSymplecticAction (reyeDiagram.simple i) :
        (polarQuotientBilin reyeQuadratic).isometryGroup) :
          ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient).toLinearMap - ℓ :=
    LinearMap.ext fun y ↦ by
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        reyeSymplecticAction_simple_apply, map_add, map_smul, hi, smul_eq_mul, mul_one,
        add_sub_cancel_left]
      -- The induced polar form is symmetric.
      induction y using Submodule.Quotient.induction_on with | H x => ?_
      rw [polarQuotientBilin_mk, polarQuotientBilin_mk, polar_comm]
  rw [h]
  exact sub_mem (hS i ℓ hℓ) hℓ

/-- Propagation of `S` along an edge `{i, j}` of the T246 diagram, where `b(eᵢ, eⱼ) = 1`. -/
private theorem polarQuotientBilin_mem_iff_of_mem_reyeEdges {i j : Fin 10}
    (hij : (i, j) ∈ reyeEdges) :
    polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) ∈ S ↔
      polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single j 1)) ∈ S := by
  have h : polar reyeQuadratic (Pi.single i 1) (Pi.single j 1) = 1 := by
    rw [polar_reyeQuadratic_single_single, CoxeterMatrix.integralGramMatrix_apply]
    revert i j
    decide
  exact ⟨fun hi ↦ polarQuotientBilin_mem_of_apply_eq_one hS hi (by rwa [polarQuotientBilin_mk]),
    fun hj ↦ polarQuotientBilin_mem_of_apply_eq_one hS hj
      (by rwa [polarQuotientBilin_mk, polar_comm])⟩

/-- **A nonzero subspace of the dual of `H / rad(b)` stable under the simple generators is
everything**: if `S` is stable under precomposition with the action of every simple generator on
`H / rad(b)` and contains a nonzero form, then `S` is the whole dual. -/
theorem eq_top_of_comp_reyeSymplecticAction_simple_mem (hne : S ≠ ⊥) : S = ⊤ := by
  -- Some form of `S` takes the value `1` at a class `[eᵢ₀]`.
  obtain ⟨ℓ, hℓ, hℓ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 10, ℓ (Submodule.Quotient.mk (Pi.single i 1)) = 1 := by
    by_contra! h
    refine hℓ0 (Submodule.linearMap_qext _ ((Pi.basisFun (ZMod 2) (Fin 10)).ext fun i ↦ ?_))
    have hz : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
    simpa using hz _ (h i)
  -- Walk along the T246 diagram to obtain every `b([eᵢ], ·)`.
  have e := fun i j h ↦ polarQuotientBilin_mem_iff_of_mem_reyeEdges hS (i := i) (j := j) h
  have key (i : Fin 10) :
      polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) ∈ S ↔
        polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single 8 1)) ∈ S := by
    fin_cases i <;>
      simp only [Fin.reduceFinMk, Fin.isValue, ← e 8 9 (by decide), e 7 8 (by decide),
        e 6 7 (by decide), e 5 6 (by decide), e 4 5 (by decide), e 3 4 (by decide),
        e 0 4 (by decide), e 2 3 (by decide), e 1 2 (by decide)]
  have hall (i : Fin 10) :=
    (key i).mpr ((key i₀).mp (polarQuotientBilin_mem_of_apply_eq_one hS hℓ hi₀))
  -- These forms span the dual, since the induced polar form is nondegenerate.
  have hrange : LinearMap.range ((LinearMap.BilinForm.toDual _
      (nondegenerate_polarQuotientBilin reyeQuadratic)).toLinearMap ∘ₗ
        (LinearMap.ker (polarBilin reyeQuadratic)).mkQ) = ⊤ := by
    rw [LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ _), LinearEquiv.range]
  rw [eq_top_iff, ← hrange, LinearMap.range_le_iff_comap,
    Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun (ZMod 2) (Fin 10))]
  intro i
  have h : LinearMap.BilinForm.toDual _ (nondegenerate_polarQuotientBilin reyeQuadratic)
      (Submodule.Quotient.mk (Pi.single i 1)) =
        polarQuotientBilin reyeQuadratic (Submodule.Quotient.mk (Pi.single i 1)) :=
    LinearMap.ext fun _ ↦ LinearMap.BilinForm.toDual_def _
  simpa [h] using hall i

end Stable

/-! ### Shears -/

/-- The linear form `x ↦ ℓ([x])` on `F₂¹⁰` vanishes on `u`. -/
private theorem dual_mkQ_reyeRadicalU (ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient) :
    (ℓ ∘ₗ (LinearMap.ker (polarBilin reyeQuadratic)).mkQ) reyeRadicalU = 0 := by
  simp [(Submodule.Quotient.mk_eq_zero _).mpr reyeRadicalU_mem_ker_polarBilin]

/-- The underlying transvection `x ↦ x + ℓ([x]) u` of a shear. -/
private noncomputable def reyeShearEquiv (ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient) :
    ReyeReduction ≃ₗ[ZMod 2] ReyeReduction :=
  LinearEquiv.transvection (dual_mkQ_reyeRadicalU ℓ)

private theorem reyeShearEquiv_apply (ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient)
    (x : ReyeReduction) :
    reyeShearEquiv ℓ x = x + ℓ (Submodule.Quotient.mk x) • reyeRadicalU :=
  (rfl)

private theorem reyeShearEquiv_mem_orthogonalGroup
    (ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient) :
    reyeShearEquiv ℓ ∈ orthogonalGroup reyeQuadratic :=
  TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x ↦ by
    rw [reyeShearEquiv_apply, map_add_of_mem_ker_polarBilin reyeQuadratic _
      (Submodule.smul_mem _ _ reyeRadicalU_mem_ker_polarBilin), QuadraticMap.map_smul,
      reyeQuadratic_reyeRadicalU, smul_zero, add_zero]

private theorem reyeShearEquiv_mem_reyeRadicalFixingSubgroup
    (ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient) :
    (⟨reyeShearEquiv ℓ, reyeShearEquiv_mem_orthogonalGroup ℓ⟩ : orthogonalGroup reyeQuadratic) ∈
      reyeRadicalFixingSubgroup :=
  mem_reyeRadicalFixingSubgroup_iff.mpr fun x hx ↦ by
    simp [reyeShearEquiv_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]

/-- **The shears** `T_ℓ(x) = x + ℓ([x]) u`, for `ℓ` a linear form on the symplectic quotient: they
are isometries of `q` fixing the polar radical, and `T_{ℓ + ℓ'} = T_ℓ T_{ℓ'}`. -/
noncomputable def reyeShear :
    Multiplicative (Module.Dual (ZMod 2) ReyeSymplecticQuotient) →* reyeRadicalFixingSubgroup where
  toFun ℓ := ⟨⟨reyeShearEquiv ℓ.toAdd, reyeShearEquiv_mem_orthogonalGroup ℓ.toAdd⟩,
    reyeShearEquiv_mem_reyeRadicalFixingSubgroup ℓ.toAdd⟩
  map_one' := Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun x ↦ by
    simp [reyeShearEquiv_apply]
  map_mul' ℓ ℓ' := Subtype.ext <| Subtype.ext <| by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_eq_trans]
    unfold reyeShearEquiv
    rw [LinearEquiv.transvection.trans_of_right_eq (dual_mkQ_reyeRadicalU _)
      (dual_mkQ_reyeRadicalU _) (dual_mkQ_reyeRadicalU (ℓ.toAdd + ℓ'.toAdd))]

/-- The shear `T_ℓ` acts by `x ↦ x + ℓ([x]) u`. -/
@[simp]
theorem reyeShear_apply (ℓ : Multiplicative (Module.Dual (ZMod 2) ReyeSymplecticQuotient))
    (x : ReyeReduction) :
    (((reyeShear ℓ : reyeRadicalFixingSubgroup) : orthogonalGroup reyeQuadratic) :
        ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x =
      x + ℓ.toAdd (Submodule.Quotient.mk x) • reyeRadicalU :=
  (rfl)

/-- Distinct linear forms give distinct shears. -/
theorem reyeShear_injective : Function.Injective reyeShear := by
  rw [injective_iff_map_eq_one]
  intro ℓ hℓ
  apply Multiplicative.toAdd.injective
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  have h := congr_arg (fun g : reyeRadicalFixingSubgroup ↦
    ((g : orthogonalGroup reyeQuadratic) : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x) hℓ
  simp only [reyeShear_apply, OneMemClass.coe_one, one_apply_eq_self, add_eq_left] at h
  simpa [reyeRadicalU] using congr_fun h 0

/-- **The shears form the kernel of the symplectic reduction**: an isometry of `q` fixing the polar
radical acts trivially on `H / rad(b)` exactly when it is a shear. -/
theorem range_reyeShear : reyeShear.range = reyeSymplecticReduction.ker := by
  ext g
  rw [mem_ker_reyeSymplecticReduction_iff]
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨ℓ, rfl⟩ x
    rw [reyeShear_apply, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ reyeRadicalU_mem_ker_polarBilin
  · set G : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction :=
    ((g : orthogonalGroup reyeQuadratic) : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction)
    -- The displacement `G x - x` is an isotropic vector of the radical, hence `(G x - x)₀ • u`.
    have hdisp (x : ReyeReduction) : G x - x = (G x - x) 0 • reyeRadicalU := by
      refine eq_smul_reyeRadicalU_of_mem_ker (hg x) ?_
      have h := TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup
        (g : orthogonalGroup reyeQuadratic).property x
      rw [← add_sub_cancel x (G x), map_add_of_mem_ker_polarBilin reyeQuadratic _ (hg x)] at h
      exact left_eq_add.mp h.symm
    let ℓ₀ : ReyeReduction →ₗ[ZMod 2] ZMod 2 :=
      LinearMap.proj 0 ∘ₗ (G.toLinearMap - LinearMap.id)
    have hℓ₀ : LinearMap.ker (polarBilin reyeQuadratic) ≤ LinearMap.ker ℓ₀ := fun x hx ↦ by
      simp [ℓ₀, G, reyeRadicalFixingSubgroup_apply_of_mem_ker g hx]
    refine ⟨Multiplicative.ofAdd ((LinearMap.ker (polarBilin reyeQuadratic)).liftQ ℓ₀ hℓ₀), ?_⟩
    refine Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun x ↦ ?_
    rw [reyeShear_apply, toAdd_ofAdd, Submodule.liftQ_apply]
    simp only [ℓ₀, LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.id_apply, LinearMap.proj_apply]
    rw [← hdisp, add_sub_cancel]

/-- A shear acts trivially on the symplectic quotient. -/
@[simp]
theorem reyeSymplecticReduction_reyeShear
    (ℓ : Multiplicative (Module.Dual (ZMod 2) ReyeSymplecticQuotient)) :
    reyeSymplecticReduction (reyeShear ℓ) = 1 := by
  rw [← MonoidHom.mem_ker, ← range_reyeShear]
  exact ⟨ℓ, rfl⟩

/-- **The action of the symplectic group on the shears**: conjugating the shear `T_ℓ` by `g`
gives the shear of `ℓ ∘ [g]⁻¹`, where `[g]` is the symplectic reduction of `g`. -/
theorem mul_reyeShear_mul_inv (g : reyeRadicalFixingSubgroup)
    (ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient) :
    g * reyeShear (Multiplicative.ofAdd ℓ) * g⁻¹ =
      reyeShear (Multiplicative.ofAdd (ℓ ∘ₗ
        (((reyeSymplecticReduction g)⁻¹ : (polarQuotientBilin reyeQuadratic).isometryGroup) :
          ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient).toLinearMap)) := by
  have hGu : ((g : orthogonalGroup reyeQuadratic) : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction)
      reyeRadicalU = reyeRadicalU :=
    reyeRadicalFixingSubgroup_apply_of_mem_ker g reyeRadicalU_mem_ker_polarBilin
  refine Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun x ↦ ?_
  rw [← map_inv, reyeShear_apply, toAdd_ofAdd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    reyeSymplecticReduction_apply_mk]
  simp [mul_apply_eq_comp, hGu]

/-! ### The splitting determined by a section of the quotient map -/

section Section

variable {σ : ReyeSymplecticQuotient →ₗ[ZMod 2] ReyeReduction}
  (hσ : (LinearMap.ker (polarBilin reyeQuadratic)).mkQ ∘ₗ σ = LinearMap.id)

include hσ

private theorem mk_section (y : ReyeSymplecticQuotient) :
    (Submodule.Quotient.mk (σ y) : ReyeSymplecticQuotient) = y :=
  LinearMap.congr_fun hσ y

/-- `x - σ([x])` lies in the radical. -/
private theorem sub_section_mem_ker (x : ReyeReduction) :
    x - σ (Submodule.Quotient.mk x) ∈ LinearMap.ker (polarBilin reyeQuadratic) := by
  rw [← Submodule.Quotient.eq, mk_section hσ]

/-- The polar form of two section values is the induced alternating form. -/
private theorem polar_section_section (y y' : ReyeSymplecticQuotient) :
    polar reyeQuadratic (σ y) (σ y') = polarQuotientBilin reyeQuadratic y y' := by
  rw [← polarQuotientBilin_mk, mk_section hσ, mk_section hσ]

/-- The correction coefficient `y ↦ q(σ(g y)) + q(σ(y))` of the section: it is linear because `g`
preserves the alternating form and `q` is additive up to that form in characteristic two. -/
private noncomputable def sectionCorrection (g : (polarQuotientBilin reyeQuadratic).isometryGroup) :
    Module.Dual (ZMod 2) ReyeSymplecticQuotient where
  toFun y := reyeQuadratic (σ ((g : ReyeSymplecticQuotient ≃ₗ[ZMod 2] _) y)) +
    reyeQuadratic (σ y)
  map_add' y y' := by
    have hg := LinearMap.isometryGroup_map_app _ g y y'
    simp only [map_add, QuadraticMap.map_add reyeQuadratic (σ _), polar_section_section hσ, hg]
    have h2 : polarQuotientBilin reyeQuadratic y y' + polarQuotientBilin reyeQuadratic y y' = 0 :=
      CharTwo.add_self_eq_zero _
    linear_combination h2
  map_smul' a y := by
    simp only [map_smul, QuadraticMap.map_smul, smul_eq_mul, ← pow_two, ZMod.pow_card,
      RingHom.id_apply]
    ring

private theorem sectionCorrection_apply (g : (polarQuotientBilin reyeQuadratic).isometryGroup)
    (y : ReyeSymplecticQuotient) :
    sectionCorrection hσ g y = reyeQuadratic (σ ((g : ReyeSymplecticQuotient ≃ₗ[ZMod 2] _) y)) +
      reyeQuadratic (σ y) :=
  (rfl)

/-- The linear map `S_g(x) = σ(g [x]) + (x - σ([x])) + c_g([x]) z` underlying the section. -/
private noncomputable def sectionMap (g : (polarQuotientBilin reyeQuadratic).isometryGroup) :
    ReyeReduction →ₗ[ZMod 2] ReyeReduction :=
  σ ∘ₗ (g : ReyeSymplecticQuotient ≃ₗ[ZMod 2] _).toLinearMap ∘ₗ
      (LinearMap.ker (polarBilin reyeQuadratic)).mkQ +
    (LinearMap.id - σ ∘ₗ (LinearMap.ker (polarBilin reyeQuadratic)).mkQ) +
    (sectionCorrection hσ g ∘ₗ (LinearMap.ker (polarBilin reyeQuadratic)).mkQ).smulRight
      reyeRadicalZ

private theorem sectionMap_apply (g : (polarQuotientBilin reyeQuadratic).isometryGroup)
    (x : ReyeReduction) :
    sectionMap hσ g x =
      σ ((g : ReyeSymplecticQuotient ≃ₗ[ZMod 2] _) (Submodule.Quotient.mk x)) +
        (x - σ (Submodule.Quotient.mk x)) +
        sectionCorrection hσ g (Submodule.Quotient.mk x) • reyeRadicalZ :=
  (rfl)

/-- The class of `S_g(x)` is `g [x]`. -/
private theorem mk_sectionMap (g : (polarQuotientBilin reyeQuadratic).isometryGroup)
    (x : ReyeReduction) :
    (Submodule.Quotient.mk (sectionMap hσ g x) : ReyeSymplecticQuotient) =
      (g : ReyeSymplecticQuotient ≃ₗ[ZMod 2] _) (Submodule.Quotient.mk x) := by
  rw [sectionMap_apply, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, mk_section hσ,
    (Submodule.Quotient.mk_eq_zero _).mpr (sub_section_mem_ker hσ x),
    (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem _ _ reyeRadicalZ_mem_ker_polarBilin), add_zero, add_zero]

private theorem sectionMap_mul (g h : (polarQuotientBilin reyeQuadratic).isometryGroup) :
    sectionMap hσ (g * h) = sectionMap hσ g ∘ₗ sectionMap hσ h := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, sectionMap_apply hσ g, mk_sectionMap, sectionMap_apply,
    sectionMap_apply, sectionCorrection_apply, sectionCorrection_apply, sectionCorrection_apply]
  simp only [Subgroup.coe_mul, mul_apply_eq_comp]
  have h2 := CharTwo.add_self_eq_zero
    (reyeQuadratic (σ ((h : ReyeSymplecticQuotient ≃ₗ[ZMod 2] _) (Submodule.Quotient.mk x))))
  linear_combination (norm := module) -(h2 • reyeRadicalZ)

private theorem sectionMap_one : sectionMap hσ 1 = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  simp [sectionMap_apply, sectionCorrection_apply, CharTwo.add_self_eq_zero]

/-- The section map is invertible, with inverse the section map of `g⁻¹`. -/
private noncomputable def sectionEquiv (g : (polarQuotientBilin reyeQuadratic).isometryGroup) :
    ReyeReduction ≃ₗ[ZMod 2] ReyeReduction :=
  LinearEquiv.ofLinearMap (sectionMap hσ g) (sectionMap hσ g⁻¹)
    (by rw [← sectionMap_mul, mul_inv_cancel, sectionMap_one])
    (by rw [← sectionMap_mul, inv_mul_cancel, sectionMap_one])

private theorem sectionEquiv_apply (g : (polarQuotientBilin reyeQuadratic).isometryGroup)
    (x : ReyeReduction) : sectionEquiv hσ g x = sectionMap hσ g x :=
  (rfl)

private theorem sectionEquiv_mem_orthogonalGroup
    (g : (polarQuotientBilin reyeQuadratic).isometryGroup) :
    sectionEquiv hσ g ∈ orthogonalGroup reyeQuadratic :=
  TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x ↦ by
    have hr := sub_section_mem_ker hσ x
    have hz := Submodule.smul_mem _ (sectionCorrection hσ g (Submodule.Quotient.mk x))
      reyeRadicalZ_mem_ker_polarBilin
    -- Both `x` and `S_g x` are a section value plus a vector of the radical, on which `q` is
    -- additive; the correction term `c • z` contributes `q(c • z) = c`.
    rw [sectionEquiv_apply, sectionMap_apply, add_assoc,
      map_add_of_mem_ker_polarBilin reyeQuadratic _ (add_mem hr hz),
      map_add_of_mem_ker_polarBilin reyeQuadratic _ hz, QuadraticMap.map_smul,
      reyeQuadratic_reyeRadicalZ, sectionCorrection_apply, smul_eq_mul, mul_one, ← pow_two,
      ZMod.pow_card]
    conv_rhs => rw [← add_sub_cancel (σ (Submodule.Quotient.mk x)) x,
      map_add_of_mem_ker_polarBilin reyeQuadratic _ hr]
    linear_combination CharTwo.add_self_eq_zero
      (reyeQuadratic (σ ((g : ReyeSymplecticQuotient ≃ₗ[ZMod 2] _) (Submodule.Quotient.mk x))))

private theorem sectionEquiv_mem_reyeRadicalFixingSubgroup
    (g : (polarQuotientBilin reyeQuadratic).isometryGroup) :
    (⟨sectionEquiv hσ g, sectionEquiv_mem_orthogonalGroup hσ g⟩ : orthogonalGroup reyeQuadratic) ∈
      reyeRadicalFixingSubgroup :=
  mem_reyeRadicalFixingSubgroup_iff.mpr fun x hx ↦ by
    simp [sectionEquiv_apply, sectionMap_apply, sectionCorrection_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hx]

/-- **The symplectic section** determined by a linear section `σ` of the quotient map
`H → H / rad(b)`: the isometry `S_g` of `q` fixing the polar radical that acts on
`x = σ([x]) + r` by `S_g(x) = σ(g [x]) + r + (q(σ(g [x])) + q(σ([x]))) z`. It is a group
homomorphism and a right inverse of the symplectic reduction
(`TauCeti.reyeSymplecticReduction_reyeSymplecticSection`). -/
noncomputable def reyeSymplecticSection :
    (polarQuotientBilin reyeQuadratic).isometryGroup →* reyeRadicalFixingSubgroup where
  toFun g := ⟨⟨sectionEquiv hσ g, sectionEquiv_mem_orthogonalGroup hσ g⟩,
    sectionEquiv_mem_reyeRadicalFixingSubgroup hσ g⟩
  map_one' := Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun x ↦ by
    simp [sectionEquiv_apply, sectionMap_one hσ]
  map_mul' g h := Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun x ↦ by
    simp [sectionEquiv_apply, sectionMap_mul hσ g h]

/-- The defining formula of the symplectic section. -/
@[simp]
theorem reyeSymplecticSection_apply (g : (polarQuotientBilin reyeQuadratic).isometryGroup)
    (x : ReyeReduction) :
    (((reyeSymplecticSection hσ g : reyeRadicalFixingSubgroup) : orthogonalGroup reyeQuadratic) :
        ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x =
      σ ((g : ReyeSymplecticQuotient ≃ₗ[ZMod 2] _) (Submodule.Quotient.mk x)) +
        (x - σ (Submodule.Quotient.mk x)) +
        (reyeQuadratic (σ ((g : ReyeSymplecticQuotient ≃ₗ[ZMod 2] _) (Submodule.Quotient.mk x))) +
          reyeQuadratic (σ (Submodule.Quotient.mk x))) • reyeRadicalZ :=
  (rfl)

/-- The symplectic section acts through its underlying section map. -/
private theorem reyeSymplecticSection_apply_eq_sectionMap
    (g : (polarQuotientBilin reyeQuadratic).isometryGroup) (x : ReyeReduction) :
    (((reyeSymplecticSection hσ g : reyeRadicalFixingSubgroup) : orthogonalGroup reyeQuadratic) :
        ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x = sectionMap hσ g x :=
  (rfl)

/-- The symplectic section is a right inverse of the symplectic reduction. -/
@[simp]
theorem reyeSymplecticReduction_reyeSymplecticSection
    (g : (polarQuotientBilin reyeQuadratic).isometryGroup) :
    reyeSymplecticReduction (reyeSymplecticSection hσ g) = g := by
  refine Subtype.ext <| LinearEquiv.ext fun y ↦ ?_
  induction y using Submodule.Quotient.induction_on with | H x => ?_
  rw [reyeSymplecticReduction_apply_mk]
  exact mk_sectionMap hσ g x

/-- Two linear sections of the quotient map differ by a vector of the radical, which is
`a u + b z` with `a` its coordinate `y₀`. -/
private theorem exists_section_eq_add {σ' : ReyeSymplecticQuotient →ₗ[ZMod 2] ReyeReduction}
    (hσ' : (LinearMap.ker (polarBilin reyeQuadratic)).mkQ ∘ₗ σ' = LinearMap.id)
    (y : ReyeSymplecticQuotient) :
    ∃ b : ZMod 2, σ' y = σ y + ((σ' y - σ y) 0 • reyeRadicalU + b • reyeRadicalZ) := by
  obtain ⟨b, hb⟩ := exists_eq_smul_add_smul_of_mem_ker (v := σ' y - σ y)
    (by rw [← Submodule.Quotient.eq, mk_section hσ', mk_section hσ])
  exact ⟨b, by rw [← hb, add_sub_cancel]⟩

/-- The section map of `σ'` differs from that of `σ` by a multiple of `u`. -/
private theorem sectionMap_eq_add {σ' : ReyeSymplecticQuotient →ₗ[ZMod 2] ReyeReduction}
    (hσ' : (LinearMap.ker (polarBilin reyeQuadratic)).mkQ ∘ₗ σ' = LinearMap.id)
    (g : (polarQuotientBilin reyeQuadratic).isometryGroup) (x : ReyeReduction) :
    sectionMap hσ' g x = sectionMap hσ g x +
      ((σ' ((g : ReyeSymplecticQuotient ≃ₗ[ZMod 2] _) (Submodule.Quotient.mk x)) -
          σ ((g : ReyeSymplecticQuotient ≃ₗ[ZMod 2] _) (Submodule.Quotient.mk x))) 0 -
        (σ' (Submodule.Quotient.mk x) - σ (Submodule.Quotient.mk x)) 0) • reyeRadicalU := by
  set y₁ : ReyeSymplecticQuotient :=
    (g : ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient) (Submodule.Quotient.mk x)
  set y₂ : ReyeSymplecticQuotient := Submodule.Quotient.mk x
  obtain ⟨b₁, h₁⟩ := exists_section_eq_add hσ hσ' y₁
  obtain ⟨b₂, h₂⟩ := exists_section_eq_add hσ hσ' y₂
  generalize (σ' y₁ - σ y₁) 0 = a₁ at h₁ ⊢
  generalize (σ' y₂ - σ y₂) 0 = a₂ at h₂ ⊢
  rw [sectionMap_apply, sectionMap_apply, sectionCorrection_apply, sectionCorrection_apply, h₁, h₂,
    reyeQuadratic_add_smul_add_smul, reyeQuadratic_add_smul_add_smul]
  linear_combination (norm := module) CharTwo.add_self_eq_zero b₁ • reyeRadicalZ

/-- **Changing the section conjugates the splitting by a shear**: if `σ'` is another linear section
of the quotient map, and `α = (σ' - σ)₀` is the coordinate of `σ' - σ` along `u`, then
`S'_g = T_α S_g T_α⁻¹`. -/
theorem reyeSymplecticSection_eq_reyeShear_mul_mul_inv
    {σ' : ReyeSymplecticQuotient →ₗ[ZMod 2] ReyeReduction}
    (hσ' : (LinearMap.ker (polarBilin reyeQuadratic)).mkQ ∘ₗ σ' = LinearMap.id)
    (g : (polarQuotientBilin reyeQuadratic).isometryGroup) :
    reyeSymplecticSection hσ' g =
      reyeShear (Multiplicative.ofAdd (LinearMap.proj 0 ∘ₗ (σ' - σ))) *
        reyeSymplecticSection hσ g *
        (reyeShear (Multiplicative.ofAdd (LinearMap.proj 0 ∘ₗ (σ' - σ))))⁻¹ := by
  refine Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun x ↦ ?_
  have hu := reyeRadicalFixingSubgroup_apply_of_mem_ker (reyeSymplecticSection hσ g)
    reyeRadicalU_mem_ker_polarBilin
  have hmk : (Submodule.Quotient.mk reyeRadicalU : ReyeSymplecticQuotient) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr reyeRadicalU_mem_ker_polarBilin
  rw [← map_inv, ← ofAdd_neg]
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, reyeShear_apply, toAdd_ofAdd]
  rw [map_add, map_smul, hu, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, hmk, smul_zero,
    add_zero, ← reyeSymplecticReduction_apply_mk, reyeSymplecticReduction_reyeSymplecticSection]
  -- Both sections act through their section maps; compare them with `sectionMap_eq_add`.
  rw [reyeSymplecticSection_apply_eq_sectionMap hσ', reyeSymplecticSection_apply_eq_sectionMap hσ,
    sectionMap_eq_add hσ hσ']
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.proj_apply]
  module

end Section

/-- **The symplectic reduction is surjective**: every isometry of the alternating form on
`H / rad(b)` lifts to an isometry of `q` fixing the polar radical. -/
theorem reyeSymplecticReduction_surjective : Function.Surjective reyeSymplecticReduction := by
  obtain ⟨σ, hσ⟩ := (LinearMap.ker (polarBilin reyeQuadratic)).mkQ.exists_rightInverse_of_surjective
    (Submodule.range_mkQ _)
  exact fun g ↦ ⟨reyeSymplecticSection hσ g, reyeSymplecticReduction_reyeSymplecticSection hσ g⟩

/-- **A subgroup containing every shear and mapping onto the symplectic group is everything.** This
is how a subgroup of `O_rad`, such as the image of the T246 reflection group, is shown to be all
of `O_rad`. -/
theorem eq_top_of_range_reyeShear_le {H : Subgroup reyeRadicalFixingSubgroup}
    (hshear : reyeShear.range ≤ H) (hsurj : H.map reyeSymplecticReduction = ⊤) : H = ⊤ := by
  rw [range_reyeShear] at hshear
  rw [← sup_eq_left.mpr hshear, ← Subgroup.comap_map_eq, hsurj, Subgroup.comap_top]

/-! ### The split extension -/

/-- **The isometries of `q` fixing the polar radical form a split extension**
`1 → (H / rad(b))* → O_rad → Sp(H / rad(b)) → 1`, with the shears as kernel and the symplectic
reduction as quotient map. -/
noncomputable def reyeRadicalFixingExtension :
    GroupExtension (Multiplicative (Module.Dual (ZMod 2) ReyeSymplecticQuotient))
      reyeRadicalFixingSubgroup (polarQuotientBilin reyeQuadratic).isometryGroup where
  inl := reyeShear
  rightHom := reyeSymplecticReduction
  inl_injective := reyeShear_injective
  range_inl_eq_ker_rightHom := range_reyeShear
  rightHom_surjective := reyeSymplecticReduction_surjective

@[simp]
theorem reyeRadicalFixingExtension_inl : reyeRadicalFixingExtension.inl = reyeShear :=
  (rfl)

@[simp]
theorem reyeRadicalFixingExtension_rightHom :
    reyeRadicalFixingExtension.rightHom = reyeSymplecticReduction :=
  (rfl)

/-- The splitting of `TauCeti.reyeRadicalFixingExtension` given by the symplectic section of a
linear section `σ` of the quotient map. -/
noncomputable def reyeRadicalFixingSplitting {σ : ReyeSymplecticQuotient →ₗ[ZMod 2] ReyeReduction}
    (hσ : (LinearMap.ker (polarBilin reyeQuadratic)).mkQ ∘ₗ σ = LinearMap.id) :
    reyeRadicalFixingExtension.Splitting :=
  ⟨reyeSymplecticSection hσ, reyeSymplecticReduction_reyeSymplecticSection hσ⟩

@[simp]
theorem coe_reyeRadicalFixingSplitting {σ : ReyeSymplecticQuotient →ₗ[ZMod 2] ReyeReduction}
    (hσ : (LinearMap.ker (polarBilin reyeQuadratic)).mkQ ∘ₗ σ = LinearMap.id) :
    ⇑(reyeRadicalFixingSplitting hσ) = reyeSymplecticSection hσ :=
  (rfl)

/-- The coordinate in the dual of `H / rad(b)` of `g` in the semidirect product decomposition,
evaluated at `[x]`: it is the `u`-coordinate `(k x - x)₀` of the displacement of
`k = g S_{[g]}⁻¹`, where `[g]` is the symplectic reduction of `g`. -/
@[simp]
theorem reyeRadicalFixingSplitting_semidirectProductMulEquiv_symm_left_apply
    {σ : ReyeSymplecticQuotient →ₗ[ZMod 2] ReyeReduction}
    (hσ : (LinearMap.ker (polarBilin reyeQuadratic)).mkQ ∘ₗ σ = LinearMap.id)
    (g : reyeRadicalFixingSubgroup) (x : ReyeReduction) :
    ((reyeRadicalFixingSplitting hσ).semidirectProductMulEquiv.symm g).left.toAdd
        (Submodule.Quotient.mk x) =
      ((((g * (reyeSymplecticSection hσ (reyeSymplecticReduction g))⁻¹ :
          reyeRadicalFixingSubgroup) : orthogonalGroup reyeQuadratic) :
          ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x - x) 0 := by
  have h := (reyeRadicalFixingSplitting hσ).inl_semidirectProductMulEquiv_symm_left g
  rw [reyeRadicalFixingExtension_inl, reyeRadicalFixingExtension_rightHom,
    coe_reyeRadicalFixingSplitting] at h
  rw [← h, reyeShear_apply, add_sub_cancel_left]
  simp [reyeRadicalU]

/-- Conjugation by `g` in `O_rad` acts on the dual of `H / rad(b)` by `ℓ ↦ ℓ ∘ [g]⁻¹`, where `[g]`
is the symplectic reduction of `g`. -/
@[simp]
theorem reyeRadicalFixingExtension_conjAct_apply (g : reyeRadicalFixingSubgroup)
    (ℓ : Multiplicative (Module.Dual (ZMod 2) ReyeSymplecticQuotient)) :
    reyeRadicalFixingExtension.conjAct g ℓ = Multiplicative.ofAdd (ℓ.toAdd ∘ₗ
      (((reyeSymplecticReduction g)⁻¹ : (polarQuotientBilin reyeQuadratic).isometryGroup) :
        ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient).toLinearMap) := by
  apply reyeShear_injective
  rw [← reyeRadicalFixingExtension_inl, GroupExtension.inl_conjAct_comm,
    reyeRadicalFixingExtension_inl]
  exact mul_reyeShear_mul_inv g ℓ.toAdd

/-- The action of the symplectic group on the shears in the semidirect product decomposition: it is
the dual action `g · ℓ = ℓ ∘ g⁻¹`, whatever the section. -/
theorem reyeRadicalFixingSplitting_conjAct_apply
    {σ : ReyeSymplecticQuotient →ₗ[ZMod 2] ReyeReduction}
    (hσ : (LinearMap.ker (polarBilin reyeQuadratic)).mkQ ∘ₗ σ = LinearMap.id)
    (g : (polarQuotientBilin reyeQuadratic).isometryGroup)
    (ℓ : Multiplicative (Module.Dual (ZMod 2) ReyeSymplecticQuotient)) :
    (reyeRadicalFixingSplitting hσ).conjAct g ℓ = Multiplicative.ofAdd (ℓ.toAdd ∘ₗ
      ((g⁻¹ : (polarQuotientBilin reyeQuadratic).isometryGroup) :
        ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient).toLinearMap) := by
  simp

end TauCeti
