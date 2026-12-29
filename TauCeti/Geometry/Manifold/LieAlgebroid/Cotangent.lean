/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.Hom.Symm
public import TauCeti.Geometry.Manifold.Multivector.Koszul
public import TauCeti.Geometry.Manifold.Multivector.Sharp
import TauCeti.LinearAlgebra.Alternating.Basic

/-!
# The cotangent Lie algebroid of a Poisson manifold

Let `π` be a Poisson bivector field on a finite-dimensional Hausdorff real manifold `M`. The
cotangent bundle `T*M` is a Lie algebroid (`TauCeti.LieAlgebroid.cotangent`) with anchor the sharp
map `π♯`, the smooth bundle map `TauCeti.MultivectorField.sharpBundleMap`, and with bracket the
Koszul bracket `[α, β]_π = L_{π♯α} β - L_{π♯β} α - d(π(α, β))`
(`TauCeti.MultivectorField.koszulBracket`). It satisfies `[df, dg]_π = d{f, g}`
(`TauCeti.MultivectorField.koszulBracket_mvfderivDerivation`).

The cochains of degree `k` on `T*M` are the multivector fields of degree `k`. On a smooth function
`f`, the differential of the cotangent algebroid is `(d f)(α) = π(α, df)`
(`TauCeti.LieAlgebroid.evalAlternating_cotangent_extDeriv_zero`), that is, the vector field `-π♯df`
(`TauCeti.LieAlgebroid.cotangent_extDeriv_zero`).

When `π` is nondegenerate, so that every `π♯` is invertible, the anchor
`TauCeti.LieAlgebroid.anchorHom` is an isomorphism to the tangent algebroid, with inverse
`TauCeti.LieAlgebroid.Hom.symm`. When `π = 0`, the anchor, the bracket and the differential vanish
(`TauCeti.MultivectorField.zero_sharpBundleMap`, `TauCeti.MultivectorField.zero_koszulBracket`,
`TauCeti.LieAlgebroid.cotangent_zero_extDeriv`).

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
  rw [← MultivectorField.contractSection_sharp]
  ext x
  simp

/-- The covector field `df` differentiates a smooth function `g` to `{f, g}`. -/
@[simp]
theorem cotangent_anchorDeriv_mvfderivDerivation (f g : C^∞⟮I, M; ℝ⟯) :
    (cotangent hπ).anchorDeriv (mvfderivDerivation I M f) g = π.poissonBracket f g := by
  rw [cotangent_anchorDeriv, MultivectorField.poissonBracket_def]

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

/-! ### The zero Poisson bivector field -/

/-- For the zero Poisson bivector field, the differential of the cotangent Lie algebroid vanishes:
every multivector field is a cocycle. -/
@[simp]
theorem cotangent_zero_extDeriv (k : ℕ) :
    (cotangent (MultivectorField.isPoisson_zero (I := I) (M := M))).extDeriv k = 0 :=
  extDeriv_eq_zero _ (by simp) k

end LieAlgebroid

end TauCeti
