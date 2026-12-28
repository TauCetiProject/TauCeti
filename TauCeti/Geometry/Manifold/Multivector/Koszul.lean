/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.ChevalleyEilenberg
public import TauCeti.Geometry.Manifold.Multivector.Schouten
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.Multivector.Sharp
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# The Koszul bracket of covector fields

A bivector field `π` on a finite-dimensional Hausdorff real manifold `M` defines the Koszul bracket
of smooth covector fields

`[α, β]_π = L_{π♯α} β - L_{π♯β} α - d(π(α, β))`

(`TauCeti.MultivectorField.koszulBracket`), where `π♯` is the sharp map
`TauCeti.MultivectorField.sharp` and `L` is the Lie derivative. It is `ℝ`-bilinear and alternating,
it satisfies `[df, dg]_π = d{f, g}` (`TauCeti.MultivectorField.koszulBracket_mvfderivDerivation`)
and the Leibniz rule `[α, u β]_π = u [α, β]_π + ((π♯α) u) β`
(`TauCeti.MultivectorField.koszulBracket_smul_right`). On covector fields `u df` and `v dg` this
gives the coordinate formula `TauCeti.MultivectorField.koszulBracket_smul_mvfderivDerivation`.

None of this needs `π` to be Poisson. The Schouten square `[π, π]` measures the failure of the sharp
map to intertwine the Koszul bracket with the Lie bracket of vector fields:

`[π, π](α, β, γ) = 2 (γ([π♯α, π♯β]) - γ(π♯[α, β]_π))`

(`TauCeti.MultivectorField.schoutenBracket_self_apply`). So `π` is Poisson exactly when `π♯`
intertwines the brackets (`TauCeti.MultivectorField.isPoisson_iff_sharp_koszulBracket`), and then
the Koszul bracket satisfies the Jacobi identity
(`TauCeti.MultivectorField.IsPoisson.koszulBracket_koszulBracket`). The resulting Lie algebroid is
`TauCeti.LieAlgebroid.cotangent`.

`TauCeti.PoissonBracket.koszulBracket` is the algebraic counterpart, on the Kähler differentials of
a commutative algebra with a Poisson bracket.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021).
* I. Vaisman, *Lectures on the Geometry of Poisson Manifolds*, Progress in Mathematics 118,
  Birkhäuser (1994), Chapter 4.
-/

public section

noncomputable section

open Manifold VectorField
open scoped ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "Ω¹" => Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯
local notation "𝔛" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
-- A covector field, read as a cochain of degree one on the tangent Lie algebroid.
local notation "toForm" =>
  ContMDiffSection.ofSubsingletonEquiv I E ∞ (TangentSpace I : M → Type _) (Fin 1) 0
-- A smooth function, read as a cochain of degree zero on the tangent Lie algebroid.
local notation "toForm₀" =>
  ContMDiffSection.constOfIsEmptyEquiv I E ∞ (TangentSpace I : M → Type _) (Fin 0)

/-- On the tangent Lie algebroid, the differential of a smooth function `f`, as a cochain of degree
zero, is the covector field `df`, as a cochain of degree one. -/
theorem LieAlgebroid.tangent_extDeriv_zero_constOfIsEmptyEquiv (f : C^∞⟮I, M; ℝ⟯) :
    (LieAlgebroid.tangent I M).extDeriv 0 (toForm₀ f) = toForm (mvfderivDerivation I M f) := by
  ext x v
  simp

namespace MultivectorField

/-! ### The Koszul bracket of a bivector field -/

/-- The **Koszul bracket** `[α, β]_π = L_{π♯α} β - L_{π♯β} α - d(π(α, β))` of smooth covector
fields defined by a bivector field `π`, as an `ℝ`-bilinear map. -/
def koszulBracket (π : MultivectorField I M 2) : Ω¹ →ₗ[ℝ] Ω¹ →ₗ[ℝ] Ω¹ :=
  let L : Ω¹ →ₗ[ℝ] Ω¹ →ₗ[ℝ] Ω¹ :=
    ((LieAlgebroid.tangent I M).lieDeriv 1).compl₁₂ (π.sharp.restrictScalars ℝ)
      ((toForm).restrictScalars ℝ).toLinearMap |>.compr₂
      ((toForm).symm.restrictScalars ℝ).toLinearMap
  L - L.flip - LinearMap.mk₂ ℝ (fun α β ↦ mvfderivDerivation I M (π.evalAlternating ![α, β]))
    (fun α α' β ↦ by rw [AlternatingMap.map_vecCons_add, map_add])
    (fun c α β ↦ by
      rw [← algebraMap_smul C^∞⟮I, M; ℝ⟯ c α, AlternatingMap.map_vecCons_smul, algebraMap_smul,
        Derivation.map_smul])
    (fun α β β' ↦ by rw [AlternatingMap.map_vecCons_add_right, map_add])
    (fun c α β ↦ by
      rw [← algebraMap_smul C^∞⟮I, M; ℝ⟯ c β, AlternatingMap.map_vecCons_smul_right,
        algebraMap_smul, Derivation.map_smul])

variable (π : MultivectorField I M 2)

/-- The defining formula `[α, β]_π = L_{π♯α} β - L_{π♯β} α - d(π(α, β))` of the Koszul bracket. The
Lie derivative is the one on cochains of degree one of the tangent Lie algebroid, which are the
covector fields by `ContMDiffSection.ofSubsingletonEquiv`. -/
theorem koszulBracket_def (α β : Ω¹) :
    π.koszulBracket α β =
      (toForm).symm ((LieAlgebroid.tangent I M).lieDeriv 1 (π.sharp α) (toForm β)) -
        (toForm).symm ((LieAlgebroid.tangent I M).lieDeriv 1 (π.sharp β) (toForm α)) -
        mvfderivDerivation I M (π.evalAlternating ![α, β]) :=
  (rfl)

omit [T2Space M] in
/-- Contracting a covector field `β` with `π♯α` gives `π(α, β)`. -/
private theorem interior_sharp (α β : Ω¹) :
    (toForm β).interior (π.sharp α) = toForm₀ (π.evalAlternating ![α, β]) := by
  ext x v
  simp only [ContMDiffSection.interior_apply, ContMDiffSection.ofSubsingletonEquiv_apply,
    Matrix.cons_val_zero, apply_sharp_apply, ContMDiffSection.constOfIsEmptyEquiv_apply,
    ContMDiffSection.evalAlternating_apply]
  exact congrArg (π x) (Matrix.comp_vec2 (fun s : Ω¹ ↦ s x) α β).symm

/-- By Cartan's formula, `[α, β]_π = L_{π♯α} β - ι_{π♯β} dα`. -/
private theorem toForm_koszulBracket (α β : Ω¹) :
    toForm (π.koszulBracket α β) =
      (LieAlgebroid.tangent I M).lieDeriv 1 (π.sharp α) (toForm β) -
        ((LieAlgebroid.tangent I M).extDeriv 1 (toForm α)).interior (π.sharp β) := by
  rw [koszulBracket_def, map_sub, map_sub, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, ← LieAlgebroid.tangent_extDeriv_zero_constOfIsEmptyEquiv,
    LieAlgebroid.interior_extDeriv_succ, interior_sharp, AlternatingMap.map_vecCons_swap _ β α,
    map_neg, map_neg]
  abel

/-- **The Koszul bracket on vector fields.** The covector field `[α, β]_π` takes a vector field `X`
to `(π♯α)(β(X)) - β([π♯α, X]) - ((π♯β)(α(X)) - α([π♯β, X])) - X(π(α, β))`. -/
theorem koszulBracket_apply (α β : Ω¹) (X : 𝔛) (x : M) :
    π.koszulBracket α β x (X x) =
      (mvfderiv I (contractSection β.contMDiff X) x (π.sharp α x) -
          β x (mlieBracket I (π.sharp α) X x)) -
        (mvfderiv I (contractSection α.contMDiff X) x (π.sharp β x) -
          α x (mlieBracket I (π.sharp β) X x)) -
        mvfderiv I (π.evalAlternating ![α, β]) x (X x) := by
  have key (Y : 𝔛) (γ : Ω¹) :
      (toForm).symm ((LieAlgebroid.tangent I M).lieDeriv 1 Y (toForm γ)) x (X x) =
        mvfderiv I (contractSection γ.contMDiff X) x (Y x) - γ x (mlieBracket I Y X x) := by
    have hγ : (toForm γ).evalAlternating (fun _ ↦ X) = contractSection γ.contMDiff X := by
      ext y
      simp
    rw [ContMDiffSection.ofSubsingletonEquiv_symm_apply,
      ← ContMDiffSection.evalAlternating_apply _ (fun _ ↦ X), LieAlgebroid.evalAlternating_lieDeriv,
      hγ]
    simp
  rw [koszulBracket_def]
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, _root_.sub_apply, key,
    mvfderivDerivation_apply]

/-- The Koszul bracket is alternating. -/
@[simp]
theorem koszulBracket_self (α : Ω¹) : π.koszulBracket α α = 0 := by
  simp [koszulBracket_def, AlternatingMap.map_vecCons_self]

/-- The Koszul bracket is skew-symmetric. -/
theorem koszulBracket_skew (α β : Ω¹) : -π.koszulBracket β α = π.koszulBracket α β := by
  rw [koszulBracket_def, koszulBracket_def, AlternatingMap.map_vecCons_swap _ β α, map_neg]
  abel

/-- The Leibniz rule `[α, u β]_π = u [α, β]_π + ((π♯α) u) β` for the Koszul bracket. -/
@[simp]
theorem koszulBracket_smul_right (α : Ω¹) (u : C^∞⟮I, M; ℝ⟯) (β : Ω¹) :
    π.koszulBracket α (u • β) =
      u • π.koszulBracket α β + (LieAlgebroid.tangent I M).anchorDeriv (π.sharp α) u • β := by
  refine (toForm).injective ?_
  rw [toForm_koszulBracket, map_add, LinearEquiv.map_smul, LinearEquiv.map_smul,
    LinearEquiv.map_smul, toForm_koszulBracket, π.sharp.map_smul, LieAlgebroid.lieDeriv_smul_right,
    ContMDiffSection.interior_smul_right, smul_sub]
  abel

/-- The Leibniz rule `[u α, β]_π = u [α, β]_π - ((π♯β) u) α` for the Koszul bracket. -/
@[simp]
theorem koszulBracket_smul_left (u : C^∞⟮I, M; ℝ⟯) (α β : Ω¹) :
    π.koszulBracket (u • α) β =
      u • π.koszulBracket α β - (LieAlgebroid.tangent I M).anchorDeriv (π.sharp β) u • α := by
  rw [← koszulBracket_skew, koszulBracket_smul_right, ← π.koszulBracket_skew α β]
  module

/-- The Koszul bracket of exact covector fields is `[df, dg]_π = d{f, g}`. -/
@[simp]
theorem koszulBracket_mvfderivDerivation (f g : C^∞⟮I, M; ℝ⟯) :
    π.koszulBracket (mvfderivDerivation I M f) (mvfderivDerivation I M g) =
      mvfderivDerivation I M (π.poissonBracket f g) := by
  refine (toForm).injective ?_
  rw [toForm_koszulBracket, ← LieAlgebroid.tangent_extDeriv_zero_constOfIsEmptyEquiv,
    ← LieAlgebroid.tangent_extDeriv_zero_constOfIsEmptyEquiv,
    ← LieAlgebroid.tangent_extDeriv_zero_constOfIsEmptyEquiv, LieAlgebroid.extDeriv_extDeriv,
    ContMDiffSection.interior_zero_left, sub_zero, LieAlgebroid.lieDeriv_extDeriv,
    ← LieAlgebroid.interior_extDeriv_zero, LieAlgebroid.tangent_extDeriv_zero_constOfIsEmptyEquiv,
    interior_sharp, poissonBracket_def]

/-- **The Koszul bracket in coordinates.** For smooth functions `u`, `v`, `f`, `g`,
`[u df, v dg]_π = u v d{f, g} + u {f, v} dg - v {g, u} df`. When `f` and `g` run through coordinate
functions, this computes the Koszul bracket of any two covector fields from the brackets of the
coordinates. -/
theorem koszulBracket_smul_mvfderivDerivation (u v f g : C^∞⟮I, M; ℝ⟯) :
    π.koszulBracket (u • mvfderivDerivation I M f) (v • mvfderivDerivation I M g) =
      (u * v) • mvfderivDerivation I M (π.poissonBracket f g) +
        (u * π.poissonBracket f v) • mvfderivDerivation I M g -
        (v * π.poissonBracket g u) • mvfderivDerivation I M f := by
  rw [koszulBracket_smul_right, koszulBracket_smul_left, koszulBracket_mvfderivDerivation,
    map_smul, LieAlgebroid.anchorDeriv_smul_left, anchorDeriv_sharp_mvfderivDerivation,
    anchorDeriv_sharp_mvfderivDerivation]
  module

/-- The Koszul bracket of the zero bivector field vanishes. -/
@[simp]
theorem zero_koszulBracket : (0 : MultivectorField I M 2).koszulBracket = 0 := by
  refine LinearMap.ext₂ fun α β ↦ ?_
  simp [koszulBracket_def]

/-! ### The Koszul bracket and the Schouten square -/

/-- **The Schouten square measures the failure of `π♯` to intertwine the brackets:**
`[π, π](α, β, γ) = 2 (γ([π♯α, π♯β]) - γ(π♯[α, β]_π))` for smooth covector fields `α`, `β`, `γ`. -/
theorem schoutenBracket_self_apply (α β γ : Ω¹) (x : M) :
    π.schoutenBracket π x ![α x, β x, γ x] =
      2 * (γ x (mlieBracket I (π.sharp α) (π.sharp β) x) -
        γ x (π.sharp (π.koszulBracket α β) x)) := by
  have hc (δ ε : Ω¹) :
      contractSection ε.contMDiff (π.sharp δ) = π.evalAlternating ![δ, ε] := by
    ext y
    rw [contractSection_apply, apply_sharp_apply, ContMDiffSection.evalAlternating_apply]
    exact congrArg (π y) (Matrix.comp_vec2 (fun s : Ω¹ ↦ s y) δ ε).symm
  -- `γ(π♯[α, β]) = -[α, β](π♯γ)`, which `koszulBracket_apply` expands.
  have hK : γ x (π.sharp (π.koszulBracket α β) x) = -π.koszulBracket α β x (π.sharp γ x) := by
    rw [apply_sharp_apply, apply_sharp_apply]
    exact (π x).toAlternatingMap.map_vecCons_swap _ _
  have hn (δ ε : Ω¹) (v : TangentSpace I x) : mvfderiv I (π.evalAlternating ![δ, ε]) x v =
      -mvfderiv I (π.evalAlternating ![ε, δ]) x v := by
    rw [← mvfderivDerivation_apply, AlternatingMap.map_vecCons_swap, map_neg,
      ContMDiffSection.coe_neg, Pi.neg_apply, _root_.neg_apply, mvfderivDerivation_apply]
  rw [schoutenBracket_apply, hK, koszulBracket_apply, hc, hc, hn γ β,
    mlieBracket_swap_apply (V := π.sharp γ) (W := π.sharp α)]
  simp only [map_add, map_neg]
  ring

/-- **Poisson bivector fields are those whose sharp map intertwines the brackets.** A bivector field
`π` is Poisson exactly when `π♯[α, β]_π = [π♯α, π♯β]` for all smooth covector fields `α`, `β`. -/
theorem isPoisson_iff_sharp_koszulBracket :
    π.IsPoisson ↔ ∀ α β : Ω¹, π.sharp (π.koszulBracket α β) =
      (LieAlgebroid.tangent I M).bracket (π.sharp α) (π.sharp β) := by
  rw [isPoisson_iff_schoutenBracket_self_eq_zero]
  refine ⟨fun hπ α β ↦ ContMDiffSection.ext fun x ↦ ?_, fun h ↦ ?_⟩
  · have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
    obtain ⟨γ, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ∞ x φ
    have hx := π.schoutenBracket_self_apply α β γ x
    rw [hπ, ContMDiffSection.coe_zero, Pi.zero_apply, _root_.zero_apply] at hx
    rw [ContMDiffSection.evalLinearMap_apply, LieAlgebroid.tangent_bracket_apply]
    linarith
  · ext x v
    choose s hs using fun i ↦ ContMDiffSection.evalLinearMap_surjective (I := I)
      (F := E →L[ℝ] ℝ) (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ∞ x (v i)
    have hv : v = ![s 0 x, s 1 x, s 2 x] := by
      ext i : 1
      fin_cases i <;> simp [← hs]
    have hx := π.schoutenBracket_self_apply (s 0) (s 1) (s 2) x
    rw [h, LieAlgebroid.tangent_bracket_apply, sub_self, mul_zero] at hx
    rw [hv, hx, ContMDiffSection.coe_zero, Pi.zero_apply, _root_.zero_apply]

namespace IsPoisson

variable {π}

/-- The sharp map of a Poisson bivector field takes the Koszul bracket to the Lie bracket of vector
fields: `π♯[α, β]_π = [π♯α, π♯β]`. -/
@[simp]
theorem sharp_koszulBracket (hπ : π.IsPoisson) (α β : Ω¹) :
    π.sharp (π.koszulBracket α β) =
      (LieAlgebroid.tangent I M).bracket (π.sharp α) (π.sharp β) :=
  (isPoisson_iff_sharp_koszulBracket π).1 hπ α β

/-- **The Jacobi identity for the Koszul bracket** of a Poisson bivector field, in the form of a
Leibniz rule: `[α, [β, γ]] = [[α, β], γ] + [β, [α, γ]]`. -/
theorem koszulBracket_koszulBracket (hπ : π.IsPoisson) (α β γ : Ω¹) :
    π.koszulBracket α (π.koszulBracket β γ) =
      π.koszulBracket (π.koszulBracket α β) γ + π.koszulBracket β (π.koszulBracket α γ) := by
  -- In terms of `[α, β] = L_{π♯α} β - ι_{π♯β} dα`, the identity follows from the commutation
  -- relations of the Cartan calculus, as `π♯` intertwines the brackets.
  let T := LieAlgebroid.tangent I M
  have h₁ : (T.extDeriv 1 (T.lieDeriv 1 (π.sharp α) (toForm β))).interior (π.sharp γ) =
      T.lieDeriv 1 (π.sharp α) ((T.extDeriv 1 (toForm β)).interior (π.sharp γ)) -
        (T.extDeriv 1 (toForm β)).interior (T.bracket (π.sharp α) (π.sharp γ)) := by
    rw [← T.lieDeriv_extDeriv, T.interior_lieDeriv]
  have h₂ : (T.extDeriv 1 ((T.extDeriv 1 (toForm α)).interior (π.sharp β))).interior (π.sharp γ) =
      T.lieDeriv 1 (π.sharp β) ((T.extDeriv 1 (toForm α)).interior (π.sharp γ)) -
        (T.extDeriv 1 (toForm α)).interior (T.bracket (π.sharp β) (π.sharp γ)) := by
    have h := T.lieDeriv_eq_interior_extDeriv_add_extDeriv_interior (π.sharp β)
      (T.extDeriv 1 (toForm α))
    rw [T.extDeriv_extDeriv, ContMDiffSection.interior_zero_left, zero_add] at h
    rw [← h, T.interior_lieDeriv]
  refine (toForm).injective ?_
  simp only [map_add, toForm_koszulBracket, map_sub, hπ.sharp_koszulBracket,
    LieAlgebroid.lieDeriv_bracket, ContMDiffSection.interior_sub_left]
  rw [h₁, h₂]
  abel

end IsPoisson

end MultivectorField

end TauCeti
