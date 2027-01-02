/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent.ChevalleyEilenberg
public import TauCeti.Geometry.Manifold.Multivector.Schouten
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

namespace MultivectorField

/-! ### The Koszul bracket of a bivector field -/

/-- The **Koszul bracket** `[α, β]_π = L_{π♯α} β - L_{π♯β} α - d(π(α, β))` of smooth covector
fields defined by a bivector field `π`, as an `ℝ`-bilinear map. -/
def koszulBracket (π : MultivectorField I M 2) : Ω¹ →ₗ[ℝ] Ω¹ →ₗ[ℝ] Ω¹ :=
  let L : Ω¹ →ₗ[ℝ] Ω¹ →ₗ[ℝ] Ω¹ :=
    ((LieAlgebroid.tangent I M).lieDeriv 1).compl₁₂ (π.sharp.restrictScalars ℝ)
      ((toForm).restrictScalars ℝ).toLinearMap |>.compr₂
      ((toForm).symm.restrictScalars ℝ).toLinearMap
  L - L.flip - (π.evalAlternating.restrictScalars ℝ).toMultilinearMap.toBilinMap.compr₂
    (mvfderivDerivation I M).toLinearMap

variable (π : MultivectorField I M 2)

/-- The defining formula `[α, β]_π = L_{π♯α} β - L_{π♯β} α - d(π(α, β))` of the Koszul bracket. The
Lie derivative is the one on cochains of degree one of the tangent Lie algebroid, which are the
covector fields by `ContMDiffSection.ofSubsingletonEquiv`. -/
theorem koszulBracket_def (α β : Ω¹) :
    π.koszulBracket α β =
      (toForm).symm ((LieAlgebroid.tangent I M).lieDeriv 1 (π.sharp α) (toForm β)) -
        (toForm).symm ((LieAlgebroid.tangent I M).lieDeriv 1 (π.sharp β) (toForm α)) -
        mvfderivDerivation I M (π.evalAlternating ![α, β]) := by
  simp [koszulBracket]

/-- By Cartan's formula, `[α, β]_π = L_{π♯α} β - ι_{π♯β} dα`, as cochains of degree one. -/
theorem ofSubsingletonEquiv_koszulBracket (α β : Ω¹) :
    toForm (π.koszulBracket α β) =
      (LieAlgebroid.tangent I M).lieDeriv 1 (π.sharp α) (toForm β) -
        ((LieAlgebroid.tangent I M).extDeriv 1 (toForm α)).interior (π.sharp β) := by
  -- `d(π(α, β)) = -d(ι_{π♯β} α)`, and `L_{π♯β} α = ι_{π♯β} dα + d(ι_{π♯β} α)`.
  have hd : toForm (mvfderivDerivation I M (π.evalAlternating ![α, β])) =
      -(LieAlgebroid.tangent I M).extDeriv 0 ((toForm α).interior (π.sharp β)) := by
    rw [interior_ofSubsingletonEquiv_sharp,
      ← ContMDiffMap.tangent_extDeriv_zero_constOfIsEmptyEquiv,
      AlternatingMap.map_vecCons_swap, map_neg, map_neg]
  simp only [koszulBracket_def, map_sub, LinearEquiv.apply_symm_apply, hd,
    LieAlgebroid.interior_extDeriv_succ]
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
  simp only [ofSubsingletonEquiv_koszulBracket, map_add, LinearEquiv.map_smul, LinearMap.map_smul,
    LieAlgebroid.lieDeriv_smul_right, ContMDiffSection.interior_smul_right, smul_sub]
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
  -- `L_{π♯df} dg = d(L_{π♯df} g)`, with `L_{π♯df} g = dg(π♯df) = {f, g}`, and `d(df) = 0`.
  have hL : (LieAlgebroid.tangent I M).lieDeriv 0 (π.sharp (mvfderivDerivation I M f))
      (toForm₀ g) = toForm₀ (π.poissonBracket f g) := by
    rw [← LieAlgebroid.interior_extDeriv_zero,
      ContMDiffMap.tangent_extDeriv_zero_constOfIsEmptyEquiv, interior_ofSubsingletonEquiv_sharp,
      poissonBracket_def]
  refine (toForm).injective ?_
  simp only [ofSubsingletonEquiv_koszulBracket,
    ← ContMDiffMap.tangent_extDeriv_zero_constOfIsEmptyEquiv, LieAlgebroid.extDeriv_extDeriv,
    ContMDiffSection.interior_zero_left, sub_zero, LieAlgebroid.lieDeriv_extDeriv, hL]

/-- **The Koszul bracket in coordinates.** For smooth functions `u`, `v`, `f`, `g`,
`[u df, v dg]_π = u v d{f, g} + u {f, v} dg - v {g, u} df`. When `f` and `g` run through coordinate
functions, this computes the Koszul bracket of any two covector fields from the brackets of the
coordinates. -/
theorem koszulBracket_smul_mvfderivDerivation (u v f g : C^∞⟮I, M; ℝ⟯) :
    π.koszulBracket (u • mvfderivDerivation I M f) (v • mvfderivDerivation I M g) =
      (u * v) • mvfderivDerivation I M (π.poissonBracket f g) +
        (u * π.poissonBracket f v) • mvfderivDerivation I M g -
        (v * π.poissonBracket g u) • mvfderivDerivation I M f := by
  simp only [koszulBracket_smul_right, koszulBracket_smul_left, koszulBracket_mvfderivDerivation,
    map_smul, LieAlgebroid.anchorDeriv_smul_left, anchorDeriv_sharp_mvfderivDerivation]
  module

/-- The Koszul bracket of the zero bivector field vanishes. -/
@[simp]
theorem zero_koszulBracket : (0 : MultivectorField I M 2).koszulBracket = 0 :=
  LinearMap.ext₂ fun α β ↦ by simp [koszulBracket_def]

@[simp]
theorem add_koszulBracket (π σ : MultivectorField I M 2) :
    (π + σ).koszulBracket = π.koszulBracket + σ.koszulBracket :=
  LinearMap.ext₂ fun α β ↦ by
    simp only [koszulBracket_def, add_sharp, ContMDiffSection.evalAlternating_add,
      LinearMap.add_apply, _root_.add_apply, map_add]
    abel

/-- Multiplying a bivector field by a real scalar multiplies its Koszul bracket by that scalar. For
a smooth function in place of the scalar this fails: the bracket differentiates `π`. -/
@[simp]
theorem const_smul_koszulBracket (c : ℝ) : (c • π).koszulBracket = c • π.koszulBracket :=
  LinearMap.ext₂ fun α β ↦ by
    simp only [koszulBracket_def, const_smul_sharp, ContMDiffSection.evalAlternating_const_smul,
      LinearMap.smul_apply, _root_.smul_apply, LinearMap.map_smul, Derivation.map_smul,
      smul_sub]
    rw [← LinearEquiv.coe_toLinearMap]
    simp only [LinearMap.map_smul_of_tower]

@[simp]
theorem neg_koszulBracket : (-π).koszulBracket = -π.koszulBracket := by
  rw [← neg_one_smul ℝ π, const_smul_koszulBracket]
  exact neg_one_smul ℝ π.koszulBracket

@[simp]
theorem sub_koszulBracket (π σ : MultivectorField I M 2) :
    (π - σ).koszulBracket = π.koszulBracket - σ.koszulBracket := by
  rw [sub_eq_add_neg π σ, add_koszulBracket, neg_koszulBracket, ← sub_eq_add_neg]

/-! ### The Koszul bracket and the Schouten square -/

/-- **The Schouten square measures the failure of `π♯` to intertwine the brackets:**
`[π, π](α, β, γ) = 2 (γ([π♯α, π♯β]) - γ(π♯[α, β]_π))` for smooth covector fields `α`, `β`, `γ`. -/
theorem schoutenBracket_self_apply (α β γ : Ω¹) (x : M) :
    π.schoutenBracket π x ![α x, β x, γ x] =
      2 * (γ x (mlieBracket I (π.sharp α) (π.sharp β) x) -
        γ x (π.sharp (π.koszulBracket α β) x)) := by
  -- `γ(π♯[α, β]) = -[α, β](π♯γ)`, which `koszulBracket_apply` expands.
  have hK : γ x (π.sharp (π.koszulBracket α β) x) = -π.koszulBracket α β x (π.sharp γ x) := by
    rw [apply_sharp_apply, apply_sharp_apply]
    exact (π x).toAlternatingMap.map_vecCons_swap _ _
  have hn (δ ε : Ω¹) (v : TangentSpace I x) : mvfderiv I (π.evalAlternating ![δ, ε]) x v =
      -mvfderiv I (π.evalAlternating ![ε, δ]) x v := by
    rw [← mvfderivDerivation_apply, AlternatingMap.map_vecCons_swap, map_neg,
      ContMDiffSection.coe_neg, Pi.neg_apply, _root_.neg_apply, mvfderivDerivation_apply]
  rw [schoutenBracket_apply, hK, koszulBracket_apply, contractSection_sharp,
    contractSection_sharp, hn γ β, mlieBracket_swap_apply (V := π.sharp γ) (W := π.sharp α)]
  simp only [map_add, map_neg]
  ring

/-- **Poisson bivector fields are those whose sharp map intertwines the brackets.** A bivector field
`π` is Poisson exactly when `π♯[α, β]_π = [π♯α, π♯β]` for all smooth covector fields `α`, `β`. -/
theorem isPoisson_iff_sharp_koszulBracket :
    π.IsPoisson ↔ ∀ α β : Ω¹, π.sharp (π.koszulBracket α β) =
      (LieAlgebroid.tangent I M).bracket (π.sharp α) (π.sharp β) := by
  rw [isPoisson_iff_schoutenBracket_self_eq_zero]
  refine ⟨fun hπ α β ↦ ContMDiffSection.ext fun x ↦ ?_, fun h ↦ ?_⟩
  · refine ContMDiffSection.eq_of_forall_oneForm_apply_eq (I := I) (n := ∞) (F := E) fun φ ↦ ?_
    obtain ⟨γ, rfl⟩ := (toForm).surjective φ
    have hx := π.schoutenBracket_self_apply α β γ x
    rw [hπ, ContMDiffSection.coe_zero, Pi.zero_apply, _root_.zero_apply] at hx
    simp only [ContMDiffSection.ofSubsingletonEquiv_apply, Matrix.cons_val_zero,
      LieAlgebroid.tangent_bracket_apply]
    linarith
  · refine ContMDiffSection.eq_of_evalAlternating_eq ?_
    ext s x
    have hs : (fun i ↦ s i x) = ![s 0 x, s 1 x, s 2 x] := (FinVec.etaExpand_eq _).symm
    rw [ContMDiffSection.evalAlternating_apply, hs, schoutenBracket_self_apply, h,
      LieAlgebroid.tangent_bracket_apply, sub_self, mul_zero, ContMDiffSection.evalAlternating_zero]
    simp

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
  simp only [map_add, ofSubsingletonEquiv_koszulBracket, map_sub, hπ.sharp_koszulBracket,
    LieAlgebroid.lieDeriv_bracket, ContMDiffSection.interior_sub_left]
  rw [h₁, h₂]
  abel

end IsPoisson

end MultivectorField

end TauCeti
