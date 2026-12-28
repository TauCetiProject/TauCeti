/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.Hom.Symm
public import TauCeti.Geometry.Manifold.Multivector.Hamiltonian
public import TauCeti.Geometry.Manifold.Multivector.Koszul
public import TauCeti.Geometry.Manifold.Multivector.Sharp
public import TauCeti.RingTheory.Poisson.Cotangent
import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.Alternating.Basic

/-!
# The cotangent Lie algebroid of a Poisson manifold

Let `π` be a Poisson bivector field on a finite-dimensional Hausdorff real manifold `M`. The
cotangent bundle `T*M` is a Lie algebroid (`TauCeti.LieAlgebroid.cotangent`) with anchor the sharp
map `π♯`, the smooth bundle map `TauCeti.MultivectorField.sharpBundleMap`, and with bracket the
Koszul bracket `[α, β]_π = L_{π♯α} β - L_{π♯β} α - d(π(α, β))`
(`TauCeti.MultivectorField.koszulBracket`). It satisfies `[df, dg]_π = d{f, g}`
(`TauCeti.LieAlgebroid.cotangent_bracket_mvfderivDerivation`), and `f ↦ df` induces a morphism of
Lie–Rinehart algebras to its sections from the Kähler differentials of `C^∞(M)`, with the bracket
defined by the Poisson bracket of functions (`TauCeti.LieAlgebroid.cotangentLift`).

The cochains of degree `k` on `T*M` are the multivector fields of degree `k`. On a smooth function
`f`, the differential of the cotangent algebroid is `(d f)(α) = π(α, df)`
(`TauCeti.LieAlgebroid.evalAlternating_cotangent_extDeriv_zero`), that is, the vector field `-π♯df`
(`TauCeti.LieAlgebroid.cotangent_extDeriv_zero`).

When `π` is nondegenerate, so that every `π♯` is invertible, the cotangent algebroid is isomorphic
to the tangent algebroid by its anchor (`TauCeti.LieAlgebroid.tangentToCotangent`). When `π = 0`,
its anchor, its bracket and its differential all vanish
(`TauCeti.LieAlgebroid.cotangent_anchor_eq_zero_iff`,
`TauCeti.LieAlgebroid.cotangent_zero_bracket`, `TauCeti.LieAlgebroid.cotangent_zero_extDeriv`).

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021).
* K. C. H. Mackenzie, *General theory of Lie groupoids and Lie algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Chapter 10.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "Ω¹" => Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯

namespace LieAlgebroid

variable {π : MultivectorField I M 2}

/-! ### The cotangent Lie algebroid -/

/-- The **cotangent Lie algebroid** of a Poisson bivector field `π`: the cotangent bundle with
anchor the sharp map `π♯` and with the Koszul bracket
`[α, β]_π = L_{π♯α} β - L_{π♯β} α - d(π(α, β))` of covector fields. -/
def cotangent (hπ : π.IsPoisson) :
    LieAlgebroid I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) where
  anchor := π.sharpBundleMap
  bracket := π.koszulBracket
  bracket_self := π.koszulBracket_self
  bracket_bracket := hπ.koszulBracket_koszulBracket
  bracket_smul_apply α β f x := by simp

variable (hπ : π.IsPoisson)

/-- The anchor of the cotangent Lie algebroid is the sharp map. -/
@[simp]
theorem cotangent_anchor : (cotangent hπ).anchor = π.sharpBundleMap :=
  (rfl)

/-- The bracket of the cotangent Lie algebroid is the Koszul bracket. -/
@[simp]
theorem cotangent_bracket : (cotangent hπ).bracket = π.koszulBracket :=
  (rfl)

/-- The anchor of the cotangent Lie algebroid takes a covector field `α` to the vector field
`π♯α`. -/
@[simp]
theorem cotangent_anchorField (α : Ω¹) : (cotangent hπ).anchorField α = π.sharp α := by
  ext x
  simp

/-- A covector field `α` differentiates a smooth function `f` to `π(α, df)`. -/
theorem cotangent_anchorDeriv (α : Ω¹) (f : C^∞⟮I, M; ℝ⟯) :
    (cotangent hπ).anchorDeriv α f = π.evalAlternating ![α, mvfderivDerivation I M f] := by
  ext x
  rw [anchorDeriv_apply, cotangent_anchor, MultivectorField.apply_sharpBundleMap_apply,
    ContMDiffSection.evalAlternating_apply, ← mvfderivDerivation_apply]
  exact congrArg (π x) (Matrix.comp_vec2 (fun s : Ω¹ ↦ s x) α _).symm

/-- The covector field `df` differentiates a smooth function `g` to `{f, g}`. -/
@[simp]
theorem cotangent_anchorDeriv_mvfderivDerivation (f g : C^∞⟮I, M; ℝ⟯) :
    (cotangent hπ).anchorDeriv (mvfderivDerivation I M f) g = π.poissonBracket f g := by
  rw [cotangent_anchorDeriv, MultivectorField.poissonBracket_def]

/-- The bracket of exact covector fields is `[df, dg]_π = d{f, g}`. -/
theorem cotangent_bracket_mvfderivDerivation (f g : C^∞⟮I, M; ℝ⟯) :
    (cotangent hπ).bracket (mvfderivDerivation I M f) (mvfderivDerivation I M g) =
      mvfderivDerivation I M (π.poissonBracket f g) := by
  simp

/-- The morphism of Lie–Rinehart algebras from the Kähler differentials of `C^∞(M)`, with the
bracket and the anchor of the Poisson bracket `{f, g} = π(df, dg)`, to the sections of the cotangent
Lie algebroid. It sends the Kähler differential of `f` to the covector field `df`. -/
def cotangentLift : LieRinehartAlgebra.Hom (AlgHom.id ℝ C^∞⟮I, M; ℝ⟯)
    hπ.toPoissonBracket.Cotangent (cotangent hπ).Sections :=
  PoissonBracket.Cotangent.lift
    ((cotangent hπ).sectionsEquiv.symm.toLinearMap.compDer (mvfderivDerivation I M))
    (fun f g ↦ by simp [Sections.lie_def])
    (fun f g ↦ (cotangent hπ).sectionsEquiv.injective (by simp))

@[simp]
theorem sectionsEquiv_cotangentLift_d (f : C^∞⟮I, M; ℝ⟯) :
    (cotangent hπ).sectionsEquiv (cotangentLift hπ (hπ.toPoissonBracket.d f)) =
      mvfderivDerivation I M f := by
  simp [cotangentLift]

/-! ### The differential in degree zero -/

/-- In degree zero, the differential of the cotangent Lie algebroid is `(d f)(α) = π(α, df)`. -/
theorem evalAlternating_cotangent_extDeriv_zero (f : C^∞⟮I, M; ℝ⟯) (α : Ω¹) :
    ((cotangent hπ).extDeriv 0 (ContMDiffSection.constOfIsEmptyEquiv I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (Fin 0) f)).evalAlternating ![α] =
      π.evalAlternating ![α, mvfderivDerivation I M f] := by
  rw [evalAlternating_extDeriv_zero_constOfIsEmptyEquiv, cotangent_anchorDeriv]

/-- The differential of the cotangent Lie algebroid takes a smooth function `f` to the vector field
`-π♯df`, as a multivector field of degree one. -/
theorem cotangent_extDeriv_zero (f : C^∞⟮I, M; ℝ⟯) :
    (cotangent hπ).extDeriv 0 (ContMDiffSection.constOfIsEmptyEquiv I (E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (Fin 0) f) =
      (MultivectorField.degreeOneEquiv I M).symm (-π.sharp (mvfderivDerivation I M f)) := by
  ext x v
  rw [extDeriv_zero_apply, cotangent_anchor, MultivectorField.degreeOneEquiv_symm_apply,
    ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, MultivectorField.apply_sharp_apply]
  simp only [ContMDiffSection.constOfIsEmptyEquiv_apply,
    MultivectorField.apply_sharpBundleMap_apply, mvfderivDerivation_apply]
  exact (π x).toAlternatingMap.map_vecCons_swap _ _

/-! ### Nondegenerate Poisson bivector fields -/

/-- For a nondegenerate Poisson bivector field `π`, one whose sharp map is invertible at every
point, the tangent Lie algebroid is isomorphic to the cotangent Lie algebroid by the inverse of
`π♯`. The isomorphism in the other direction is `π♯`, the anchor
`(TauCeti.LieAlgebroid.cotangent hπ).anchorHom`. -/
def tangentToCotangent (h : ∀ x, (π.sharpBundleMap x).IsInvertible) :
    (tangent I M).Hom (cotangent hπ) :=
  (cotangent hπ).anchorHom.symm (by simpa using h)

section Nondegenerate

variable (h : ∀ x, (π.sharpBundleMap x).IsInvertible)

@[simp]
theorem tangentToCotangent_toBundleMap_apply (x : M) :
    (tangentToCotangent hπ h).toBundleMap x = (π.sharpBundleMap x).inverse := by
  simp [tangentToCotangent]

@[simp]
theorem tangentToCotangent_comp_anchorHom :
    (tangentToCotangent hπ h).comp (cotangent hπ).anchorHom = Hom.id (cotangent hπ) :=
  Hom.symm_comp_self _ _

@[simp]
theorem anchorHom_comp_tangentToCotangent :
    (cotangent hπ).anchorHom.comp (tangentToCotangent hπ h) = Hom.id (tangent I M) :=
  Hom.self_comp_symm _ _

end Nondegenerate

/-! ### The zero Poisson bivector field -/

/-- The anchor of the cotangent Lie algebroid vanishes exactly for the zero bivector field. -/
theorem cotangent_anchor_eq_zero_iff : (cotangent hπ).anchor = 0 ↔ π = 0 := by
  simp

/-- For the zero Poisson bivector field, the bracket of the cotangent Lie algebroid vanishes, so the
cotangent bundle is a bundle of abelian Lie algebras. -/
theorem cotangent_zero_bracket :
    (cotangent (MultivectorField.isPoisson_zero (I := I) (M := M))).bracket = 0 := by
  simp

/-- For the zero Poisson bivector field, the differential of the cotangent Lie algebroid vanishes:
every multivector field is a cocycle. -/
@[simp]
theorem cotangent_zero_extDeriv (k : ℕ) :
    (cotangent (MultivectorField.isPoisson_zero (I := I) (M := M))).extDeriv k = 0 := by
  have hd (α : Ω¹) (f : C^∞⟮I, M; ℝ⟯) :
      (cotangent (MultivectorField.isPoisson_zero (I := I) (M := M))).anchorDeriv α f = 0 := by
    rw [cotangent_anchorDeriv, ContMDiffSection.evalAlternating_zero, _root_.zero_apply]
  refine LinearMap.ext fun P ↦ ContMDiffSection.eq_of_evalAlternating_eq ?_
  ext s : 1
  cases k with
  | zero => simp [hd]
  | succ k =>
    rw [evalAlternating_extDeriv_succ]
    have h0 (t : Fin k → Ω¹) : P.evalAlternating (Matrix.vecCons 0 t) = 0 :=
      P.evalAlternating.map_coord_zero 0 (Matrix.cons_val_zero _ _)
    simp [hd, h0]

end LieAlgebroid

end TauCeti
