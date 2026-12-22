/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Bivector
public import TauCeti.Geometry.Manifold.Multivector.Prod

/-!
# Poisson maps

Let `π` be a bivector field on `M` and `π'` a bivector field on `N`. A smooth map `φ : M → N` is a
**Poisson map** from `(M, π)` to `(N, π')`, `TauCeti.MultivectorField.IsPoissonMap φ π π'`, when
`φ_* π_x = π'_{φ(x)}` for every `x`. Then it preserves brackets of functions,

`{f ∘ φ, g ∘ φ} = {f, g} ∘ φ`

(`TauCeti.MultivectorField.IsRelated.poissonBracket_comp`), and if `N` is Hausdorff with a
finite-dimensional model this characterises Poisson maps
(`TauCeti.MultivectorField.isPoissonMap_iff_poissonBracket_comp`).

The opposite of `(M, π)` is `(M, -π)`. A map is anti-Poisson, `{f ∘ φ, g ∘ φ} = -{f, g} ∘ φ`,
exactly when it is a Poisson map to the opposite of its target
(`TauCeti.MultivectorField.isPoissonMap_neg_right_iff_poissonBracket_comp`).

The product of `(M, π)` and `(N, π')` is `(M × N, π + π')`, with `TauCeti.MultivectorField.prod`.
Its projections are Poisson maps, and functions pulled back from different factors have bracket
zero (`TauCeti.MultivectorField.prod_poissonBracket_comp_fst_comp_snd`).

The inclusion of an open subset `U` of `M` is a Poisson map from the restriction of `π` to `U`
(`TauCeti.MultivectorField.isRelated_restrict`), and the inverse of a Poisson diffeomorphism is a
Poisson map (`TauCeti.MultivectorField.IsRelated.symm`).

No Jacobi identity is assumed: `π` and `π'` are arbitrary bivector fields.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), §1.1, §2.3, Proposition 2.16,
  and Problem 1.2 for products.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.MultivectorField

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A smooth map `φ : M → N` is a **Poisson map** from `(M, π)` to `(N, π')`, for bivector fields
`π` and `π'`, when it relates them: `φ_* π_x = π'_{φ(x)}` for every `x`. -/
abbrev IsPoissonMap (φ : C^∞⟮I, M; J, N⟯) (π : MultivectorField I M 2)
    (π' : MultivectorField J N 2) : Prop :=
  IsRelated φ π π'

variable {φ : C^∞⟮I, M; J, N⟯} {π : MultivectorField I M 2} {π' : MultivectorField J N 2}

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The chain rule for the differential of the pullback of a smooth function along `φ`, stated for a
function `φ₀` equal to the coercion of `φ`. -/
private theorem mvfderiv_contMDiffMap_comp (f : C^∞⟮J, N; ℝ⟯) {φ₀ : M → N} (hφ : ⇑φ = φ₀) (x : M) :
    mvfderiv I (f.comp φ) x = mvfderiv J f (φ₀ x) ∘L mfderiv I J φ₀ x := by
  subst hφ
  rw [ContMDiffMap.coe_comp]
  exact mvfderiv_comp x (f.contMDiff.mdifferentiableAt (by simp))
    (φ.contMDiff.mdifferentiableAt (by simp))

omit [IsManifold J ∞ N] in
/-- At `x`, the bracket of `f ∘ φ` and `g ∘ φ` is `φ_* π_x` evaluated on the differentials of `f`
and `g` at `φ x`. -/
theorem poissonBracket_comp_apply (φ : C^∞⟮I, M; J, N⟯) (π : MultivectorField I M 2)
    (f g : C^∞⟮J, N; ℝ⟯) (x : M) :
    π.poissonBracket (f.comp φ) (g.comp φ) x =
      π x (fun i ↦ ![mvfderiv J f (φ x), mvfderiv J g (φ x)] i ∘L mfderiv I J φ x) := by
  rw [poissonBracket_apply, mvfderiv_contMDiffMap_comp f rfl, mvfderiv_contMDiffMap_comp g rfl]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A Poisson map preserves brackets of functions: `{f ∘ φ, g ∘ φ} = {f, g} ∘ φ`. -/
theorem IsRelated.poissonBracket_comp (h : IsRelated φ π π') (f g : C^∞⟮J, N; ℝ⟯) :
    π.poissonBracket (f.comp φ) (g.comp φ) = (π'.poissonBracket f g).comp φ := by
  ext x
  rw [poissonBracket_comp_apply, ContMDiffMap.comp_apply, poissonBracket_apply,
    isRelated_iff.1 h]

/-- **The bracket criterion for Poisson maps.** A smooth map `φ` to a finite-dimensional Hausdorff
manifold satisfies `φ_* π_x = π'_{φ(x)}` at every `x` exactly when
`{f ∘ φ, g ∘ φ} = {f, g} ∘ φ` for all smooth functions `f`, `g`. -/
theorem isPoissonMap_iff_poissonBracket_comp [FiniteDimensional ℝ E'] [T2Space N] :
    IsPoissonMap φ π π' ↔ ∀ f g : C^∞⟮J, N; ℝ⟯,
      π.poissonBracket (f.comp φ) (g.comp φ) = (π'.poissonBracket f g).comp φ := by
  refine ⟨fun h ↦ h.poissonBracket_comp, fun h ↦ isRelated_iff.2 fun x α ↦ ?_⟩
  obtain ⟨f, g, hf, hg, -⟩ := π'.exists_poissonBracket_apply_eq (φ x) (α 0) (α 1)
  have hα : α = ![mvfderiv J f (φ x), mvfderiv J g (φ x)] := by
    funext i
    fin_cases i <;> simp [hf, hg]
  rw [hα, ← poissonBracket_comp_apply, h, ContMDiffMap.comp_apply, poissonBracket_apply]

/-! ### The opposite bivector field -/

/-- A map is a Poisson map to the opposite `(N, -π')` of `(N, π')` exactly when it is anti-Poisson:
`{f ∘ φ, g ∘ φ} = -{f, g} ∘ φ` for all smooth functions `f`, `g`. -/
theorem isPoissonMap_neg_right_iff_poissonBracket_comp [FiniteDimensional ℝ E'] [T2Space N] :
    IsPoissonMap φ π (-π') ↔ ∀ f g : C^∞⟮J, N; ℝ⟯,
      π.poissonBracket (f.comp φ) (g.comp φ) = -(π'.poissonBracket f g).comp φ := by
  rw [isPoissonMap_iff_poissonBracket_comp]
  refine forall₂_congr fun f g ↦ ?_
  rw [neg_poissonBracket]
  -- `(-h) ∘ φ` and `-(h ∘ φ)` are the same function by definition.
  rfl

/-! ### Products -/

/-- On `(M × N, π + π')`, functions pulled back from different factors have bracket zero. -/
theorem prod_poissonBracket_comp_fst_comp_snd (π : MultivectorField I M 2)
    (π' : MultivectorField J N 2) (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯) :
    (π.prod π').poissonBracket (f.comp ContMDiffMap.fst) (g.comp ContMDiffMap.snd) = 0 := by
  ext z
  have h := π.prod_apply_add π' z ![mvfderiv I f z.1, 0] ![0, mvfderiv J g z.2]
  rw [(π z.1).map_coord_zero 1 rfl, (π' z.2).map_coord_zero 0 rfl, add_zero] at h
  rw [poissonBracket_apply, mvfderiv_contMDiffMap_comp f (funext ContMDiffMap.fst_apply),
    mvfderiv_contMDiffMap_comp g (funext ContMDiffMap.snd_apply), ContMDiffMap.coe_zero,
    Pi.zero_apply, ← h]
  refine congrArg _ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · simp only [Matrix.cons_val_zero, ContinuousLinearMap.zero_comp, add_zero]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, ContinuousLinearMap.zero_comp,
      zero_add]

end TauCeti.MultivectorField
