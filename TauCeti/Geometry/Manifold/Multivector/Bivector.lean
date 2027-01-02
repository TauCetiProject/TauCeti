/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Multiderivation
public import TauCeti.Geometry.Manifold.VectorField.Derivation
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Bivector fields and their brackets on functions

A smooth bivector field `π` on a real manifold `M`, a degree-two `TauCeti.MultivectorField`,
defines the bracket `{f, g} = π(df, dg)` of smooth functions
(`TauCeti.MultivectorField.poissonBracket`, `TauCeti.MultivectorField.poissonBracket_def`), the
alternating biderivation of Crainic–Fernandes–Marcut, equation (2.3).

The bracket is antisymmetric (`TauCeti.MultivectorField.poissonBracket_skew`), `ℝ`-bilinear, and a
derivation in each argument: `{f, ·}` is a Mathlib `Derivation`
(`TauCeti.MultivectorField.poissonBracketDerivation`), the differential followed by the
`C^∞(M)`-linear map `β ↦ π(df, β)`, so the bracket satisfies the Leibniz rules
`TauCeti.MultivectorField.poissonBracket_mul_right` and
`TauCeti.MultivectorField.poissonBracket_mul_left` and vanishes on constants. It is local: its value
at a point only depends on the germs of the two functions there
(`TauCeti.MultivectorField.poissonBracket_apply_eq_of_eventuallyEq`). It is the multiderivation of
`π` on pairs of functions (`TauCeti.MultivectorField.poissonBracket_eq_multiderivation`).

On a finite-dimensional model,

* the sharp map `π♯` takes smooth covector fields to smooth vector fields, characterised by
  `β(π♯α) = π(α, β)` for every covector `β` (`TauCeti.MultivectorField.sharp`,
  `TauCeti.MultivectorField.apply_sharp_apply`), and `{f, ·}` is the derivative along the vector
  field `π♯df` (`TauCeti.MultivectorField.poissonBracketDerivation_eq_vectorFieldDerivation`),
  which vanishes at the critical points of `f`
  (`TauCeti.MultivectorField.sharp_mvfderivDerivation_apply_eq_zero`). A single covector `α` at a
  point also has a vector `v` with `β v = π(α, β)` for every covector `β`
  (`TauCeti.MultivectorField.exists_forall_apply_eq`);
* on a Hausdorff base the bracket determines the bivector field: any two covectors at a point are
  the differentials there of smooth functions `f`, `g`, so `π(α, β) = {f, g}(x)`
  (`TauCeti.MultivectorField.exists_poissonBracket_apply_eq`), and bivector fields with the same
  bracket are equal (`TauCeti.MultivectorField.eq_of_poissonBracket_eq`,
  `TauCeti.MultivectorField.poissonBracket_injective`), the degree-two case of
  `TauCeti.MultivectorField.eq_of_evalAlternating_mvfderivDerivation_eq`;
* on a Hausdorff base, `π♯df = 0` exactly when `f` is a Casimir function, one whose bracket with
  every smooth function vanishes (`TauCeti.MultivectorField.sharp_mvfderivDerivation_eq_zero_iff`);
* on a Hausdorff, boundaryless base every alternating biderivation of `C^∞(M)` is the bracket of a
  bivector field (`TauCeti.MultivectorField.poissonBracket_toMultivectorField`), as in
  Crainic–Fernandes–Marcut, Theorem 2.8.

A bivector field is *nondegenerate* (`TauCeti.MultivectorField.IsNondegenerate`) when at every point
only the zero covector pairs to zero with every covector. In finite dimension, `π♯α` then vanishes
exactly where `α` does (`TauCeti.MultivectorField.IsNondegenerate.sharp_apply_eq_zero_iff`).

No Jacobi identity is assumed here: Poisson bivector fields, whose bracket satisfies it, are
`TauCeti.MultivectorField.IsPoisson`.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), §2.1, Proposition 2.1 and equation (2.3),
  and §2.2, equation (2.8) and Theorem 2.8.
-/

public section

noncomputable section

open Filter Manifold
open scoped ContDiff Topology

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

local notation "Ω¹" => Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯
local notation "𝔛" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-! ### The bracket of functions -/

/-- The bracket `{f, g} = π(df, dg)` of two smooth functions defined by a bivector field `π`. -/
def poissonBracket (π : MultivectorField I M 2) (f g : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  π.evalAlternating ![mvfderivDerivation I M f, mvfderivDerivation I M g]

/-- The bracket `{f, g}` is the bivector field evaluated on the differentials `df` and `dg`. -/
theorem poissonBracket_def (π : MultivectorField I M 2) (f g : C^∞⟮I, M; ℝ⟯) :
    π.poissonBracket f g =
      π.evalAlternating ![mvfderivDerivation I M f, mvfderivDerivation I M g] :=
  (rfl)

/-- The bracket `{f, g}` at `x` is `π` evaluated on the differentials of `f` and `g` at `x`. -/
@[simp]
theorem poissonBracket_apply (π : MultivectorField I M 2) (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    π.poissonBracket f g x = π x ![mvfderiv I f x, mvfderiv I g x] := by
  rw [poissonBracket, ContMDiffSection.evalAlternating_apply]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The bracket of a bivector field is its multiderivation on pairs of functions. -/
theorem poissonBracket_eq_multiderivation (π : MultivectorField I M 2) (f g : C^∞⟮I, M; ℝ⟯) :
    π.poissonBracket f g = π.multiderivation ![f, g] := by
  ext x
  rw [poissonBracket_apply, multiderivation_apply]
  exact congrArg (π x) (Matrix.comp_vec2 (fun u : C^∞⟮I, M; ℝ⟯ ↦ mvfderiv I u x) f g).symm

/-- The derivation `{f, ·}` of smooth functions defined by a bivector field `π`: the differential
`g ↦ dg` followed by the `C^∞(M)`-linear map `β ↦ π(df, β)` on covector fields. -/
def poissonBracketDerivation (π : MultivectorField I M 2) (f : C^∞⟮I, M; ℝ⟯) :
    Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ :=
  (π.evalAlternating.toMultilinearMap.toLinearMap ![mvfderivDerivation I M f, 0] 1).compDer
    (mvfderivDerivation I M)

@[simp]
theorem poissonBracketDerivation_apply (π : MultivectorField I M 2) (f g : C^∞⟮I, M; ℝ⟯) :
    π.poissonBracketDerivation f g = π.poissonBracket f g := by
  have hupd : Function.update ![mvfderivDerivation I M f, 0] 1 (mvfderivDerivation I M g) =
      ![mvfderivDerivation I M f, mvfderivDerivation I M g] := by
    funext i
    fin_cases i <;> rfl
  simp [poissonBracketDerivation, poissonBracket, hupd]

variable (π π' : MultivectorField I M 2) (f g h : C^∞⟮I, M; ℝ⟯)

/-- The bracket of a bivector field is antisymmetric. -/
theorem poissonBracket_skew : -π.poissonBracket g f = π.poissonBracket f g := by
  have hswap : ![mvfderivDerivation I M g, mvfderivDerivation I M f] =
      ![mvfderivDerivation I M f, mvfderivDerivation I M g] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    fin_cases i <;> rfl
  rw [poissonBracket, poissonBracket, hswap, AlternatingMap.map_swap _ _ (by decide), neg_neg]

@[simp]
theorem poissonBracket_self : π.poissonBracket f f = 0 :=
  π.evalAlternating.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

/-- The bracket is a derivation in its second argument. -/
theorem poissonBracket_mul_right :
    π.poissonBracket f (g * h) = g * π.poissonBracket f h + h * π.poissonBracket f g := by
  simp only [← poissonBracketDerivation_apply, Derivation.leibniz, smul_eq_mul]

/-- The bracket is a derivation in its first argument. -/
theorem poissonBracket_mul_left :
    π.poissonBracket (f * g) h = f * π.poissonBracket g h + g * π.poissonBracket f h := by
  rw [← poissonBracket_skew, poissonBracket_mul_right, ← poissonBracket_skew π h g,
    ← poissonBracket_skew π h f]
  ring

@[simp]
theorem poissonBracket_add_right :
    π.poissonBracket f (g + h) = π.poissonBracket f g + π.poissonBracket f h := by
  simp only [← poissonBracketDerivation_apply, map_add]

@[simp]
theorem poissonBracket_add_left :
    π.poissonBracket (f + g) h = π.poissonBracket f h + π.poissonBracket g h := by
  rw [← poissonBracket_skew, poissonBracket_add_right, neg_add, poissonBracket_skew,
    poissonBracket_skew]

@[simp]
theorem poissonBracket_smul_right (c : ℝ) :
    π.poissonBracket f (c • g) = c • π.poissonBracket f g := by
  simp only [← poissonBracketDerivation_apply, Derivation.map_smul]

@[simp]
theorem poissonBracket_smul_left (c : ℝ) :
    π.poissonBracket (c • f) g = c • π.poissonBracket f g := by
  rw [← poissonBracket_skew, poissonBracket_smul_right, ← smul_neg, poissonBracket_skew]

@[simp]
theorem poissonBracket_neg_right : π.poissonBracket f (-g) = -π.poissonBracket f g := by
  simp only [← poissonBracketDerivation_apply, map_neg]

@[simp]
theorem poissonBracket_neg_left : π.poissonBracket (-f) g = -π.poissonBracket f g := by
  rw [← poissonBracket_skew, poissonBracket_neg_right, poissonBracket_skew]

@[simp]
theorem poissonBracket_sub_right :
    π.poissonBracket f (g - h) = π.poissonBracket f g - π.poissonBracket f h := by
  simp only [← poissonBracketDerivation_apply, map_sub]

@[simp]
theorem poissonBracket_sub_left :
    π.poissonBracket (f - g) h = π.poissonBracket f h - π.poissonBracket g h := by
  rw [← poissonBracket_skew, poissonBracket_sub_right, neg_sub, ← poissonBracket_skew π h f,
    ← poissonBracket_skew π h g, neg_sub_neg]

@[simp]
theorem poissonBracket_zero_right : π.poissonBracket f 0 = 0 := by
  rw [← poissonBracketDerivation_apply, map_zero]

@[simp]
theorem poissonBracket_zero_left : π.poissonBracket 0 g = 0 := by
  rw [← poissonBracket_skew, poissonBracket_zero_right, neg_zero]

@[simp]
theorem poissonBracket_one_right : π.poissonBracket f 1 = 0 := by
  rw [← poissonBracketDerivation_apply, Derivation.map_one_eq_zero]

@[simp]
theorem poissonBracket_one_left : π.poissonBracket 1 g = 0 := by
  rw [← poissonBracket_skew, poissonBracket_one_right, neg_zero]

/-- The bracket with a constant function vanishes. -/
@[simp]
theorem poissonBracket_algebraMap_right (c : ℝ) :
    π.poissonBracket f (algebraMap ℝ C^∞⟮I, M; ℝ⟯ c) = 0 := by
  rw [← poissonBracketDerivation_apply, Derivation.map_algebraMap]

/-- The bracket with a constant function vanishes. -/
@[simp]
theorem poissonBracket_algebraMap_left (c : ℝ) :
    π.poissonBracket (algebraMap ℝ C^∞⟮I, M; ℝ⟯ c) g = 0 := by
  rw [← poissonBracket_skew, poissonBracket_algebraMap_right, neg_zero]

/-- The zero bivector field has the zero bracket. -/
@[simp]
theorem zero_poissonBracket : (0 : MultivectorField I M 2).poissonBracket f g = 0 := by
  rw [poissonBracket, ContMDiffSection.evalAlternating_zero, _root_.zero_apply]

@[simp]
theorem add_poissonBracket :
    (π + π').poissonBracket f g = π.poissonBracket f g + π'.poissonBracket f g := by
  simp only [poissonBracket, ContMDiffSection.evalAlternating_add, _root_.add_apply]

/-- Multiplying a bivector field by a smooth function multiplies its bracket by that function. -/
@[simp]
theorem smul_poissonBracket (u : C^∞⟮I, M; ℝ⟯) :
    (u • π).poissonBracket f g = u * π.poissonBracket f g := by
  simp only [poissonBracket, ContMDiffSection.evalAlternating_smul, _root_.smul_apply,
    smul_eq_mul]

/-- Multiplying a bivector field by a real scalar multiplies its bracket by that scalar. -/
@[simp]
theorem const_smul_poissonBracket (c : ℝ) :
    (c • π).poissonBracket f g = c • π.poissonBracket f g := by
  rw [poissonBracket_def, poissonBracket_def, ContMDiffSection.evalAlternating_const_smul,
    _root_.smul_apply]

@[simp]
theorem neg_poissonBracket : (-π).poissonBracket f g = -π.poissonBracket f g := by
  simp [poissonBracket]

@[simp]
theorem sub_poissonBracket :
    (π - π').poissonBracket f g = π.poissonBracket f g - π'.poissonBracket f g := by
  simp [poissonBracket]

/-- The bracket is local: its value at `x` only depends on the germs of the two functions at
`x`. -/
theorem poissonBracket_apply_eq_of_eventuallyEq {f f' g g' : C^∞⟮I, M; ℝ⟯} {x : M}
    (hf : (f : M → ℝ) =ᶠ[𝓝 x] f') (hg : (g : M → ℝ) =ᶠ[𝓝 x] g') :
    π.poissonBracket f g x = π.poissonBracket f' g' x := by
  rw [poissonBracket_apply, poissonBracket_apply, hf.mvfderiv_eq, hg.mvfderiv_eq]

/-- A bivector field `π` takes the differentials at `x` of two functions to the value at `x` of the
bracket of any two smooth functions on `M` with the same germs at `x`. -/
theorem apply_mvfderiv_eq_poissonBracket_apply {F G : C^∞⟮I, M; ℝ⟯} {f g : M → ℝ} {x : M}
    (hF : F =ᶠ[𝓝 x] f) (hG : G =ᶠ[𝓝 x] g) :
    π x ![mvfderiv I f x, mvfderiv I g x] = π.poissonBracket F G x := by
  rw [poissonBracket_apply, hF.mvfderiv_eq, hG.mvfderiv_eq]

/-! ### The sharp map -/

section Sharp

variable [FiniteDimensional ℝ E]

/-- The sharp map `π♯` of a bivector field `π`, from smooth covector fields to smooth vector
fields: `π♯α` is the vector field with `β(π♯α) = π(α, β)` for every covector `β`. -/
def sharp : Ω¹ →ₗ[C^∞⟮I, M; ℝ⟯] 𝔛 where
  toFun α := degreeOneEquiv I M (π.interior α)
  map_add' α β := by rw [ContMDiffSection.interior_add_right, map_add]
  map_smul' u α := by rw [ContMDiffSection.interior_smul_right, map_smul, RingHom.id_apply]

/-- A covector `β` takes `π♯α` to `π(α, β)`. -/
@[simp]
theorem apply_sharp_apply (α : Ω¹) (x : M) (β : TangentSpace I x →L[ℝ] ℝ) :
    β (π.sharp α x) = π x ![α x, β] := by
  rw [sharp, LinearMap.coe_mk, AddHom.coe_mk, apply_degreeOneEquiv_apply,
    ContMDiffSection.interior_apply]

/-- The bracket `{f, g}` is the derivative of `g` along the vector field `π♯df`. -/
theorem poissonBracket_apply_eq_mvfderiv_sharp (x : M) :
    π.poissonBracket f g x = mvfderiv I g x (π.sharp (mvfderivDerivation I M f) x) := by
  rw [apply_sharp_apply, poissonBracket_apply, mvfderivDerivation_apply]

/-- The vector field `π♯df` vanishes at the critical points of `f`. -/
theorem sharp_mvfderivDerivation_apply_eq_zero {f : C^∞⟮I, M; ℝ⟯} {x : M}
    (hf : mvfderiv I f x = 0) : π.sharp (mvfderivDerivation I M f) x = 0 := by
  have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).2 fun β ↦ ?_
  rw [apply_sharp_apply]
  exact (π x).map_coord_zero 0 (by simpa using hf)

/-- The derivation `{f, ·}` is the derivation of the vector field `π♯df`. -/
theorem poissonBracketDerivation_eq_vectorFieldDerivation :
    π.poissonBracketDerivation f = vectorFieldDerivation (π.sharp (mvfderivDerivation I M f)) := by
  ext g x
  rw [poissonBracketDerivation_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    poissonBracket_apply_eq_mvfderiv_sharp]

/-- At every point, each covector `α` has a vector `v` with `β v = π(α, β)` for every covector `β`.
For the value of a smooth covector field this is `π♯α`
(`TauCeti.MultivectorField.apply_sharp_apply`). -/
theorem exists_forall_apply_eq (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    ∃ v : TangentSpace I x, ∀ β, β v = π x ![α, β] :=
  -- `v` represents the functional `π(α, ·)` in the double dual. The cotangent space is the dual of
  -- the model space, over which `flatL` is typed.
  ⟨(bundleDoubleDualEquiv (𝕜 := ℝ) (F := E) (TangentSpace I : M → Type _) x).symm
    (ContinuousAlternatingMap.flatL ℝ (E →L[ℝ] ℝ) ℝ (π x) α), fun β ↦
      (apply_bundleDoubleDualEquiv_symm ..).trans
        (ContinuousAlternatingMap.flatL_apply_apply (E := E →L[ℝ] ℝ) (π x) α β)⟩

end Sharp

/-! ### Nondegenerate bivector fields -/

section Nondegenerate

omit [IsManifold I ∞ M] in
/-- A bivector field `π` is *nondegenerate* when at every point `x` the only covector `α` with
`π x (α, β) = 0` for every covector `β` is zero. -/
def IsNondegenerate [IsManifold I 1 M] (π : MultivectorField I M 2) : Prop :=
  ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ), (∀ β, π x ![α, β] = 0) → α = 0

omit [IsManifold I ∞ M] in
/-- The defining condition of a nondegenerate bivector field. -/
theorem isNondegenerate_iff [IsManifold I 1 M] {π : MultivectorField I M 2} :
    π.IsNondegenerate ↔
      ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ), (∀ β, π x ![α, β] = 0) → α = 0 :=
  Iff.rfl

/-- For a nondegenerate bivector field `π`, the vector field `π♯α` vanishes exactly where the
covector field `α` does. -/
theorem IsNondegenerate.sharp_apply_eq_zero_iff [FiniteDimensional ℝ E]
    {π : MultivectorField I M 2} (h : π.IsNondegenerate) {α : Ω¹} {x : M} :
    π.sharp α x = 0 ↔ α x = 0 := by
  refine ⟨fun hα ↦ h x _ fun β ↦ by rw [← apply_sharp_apply, hα, map_zero], fun hα ↦ ?_⟩
  have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).2 fun β ↦ ?_
  rw [apply_sharp_apply]
  exact (π x).map_coord_zero 0 hα

end Nondegenerate

/-! ### Recovery of the bivector field from its bracket -/

section Recovery

variable [FiniteDimensional ℝ E] [T2Space M]

/-- On a Hausdorff manifold, the value of a bivector field `π` on any two covectors at `x` is the
value at `x` of the bracket of two smooth functions with these covectors as differentials. -/
theorem exists_poissonBracket_apply_eq (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    ∃ f g : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = α ∧ mvfderiv I g x = β ∧
      π.poissonBracket f g x = π x ![α, β] := by
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) α
  obtain ⟨g, -, hg⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) β
  exact ⟨f, g, hf, hg, by rw [poissonBracket_apply, hf, hg]⟩

/-- On a Hausdorff manifold, a bivector field is determined by its bracket on smooth functions. -/
theorem eq_of_poissonBracket_eq {π π' : MultivectorField I M 2}
    (h : ∀ f g, π.poissonBracket f g = π'.poissonBracket f g) : π = π' :=
  eq_of_evalAlternating_mvfderivDerivation_eq fun v ↦ by
    have hv : (fun i ↦ mvfderivDerivation I M (v i)) =
        ![mvfderivDerivation I M (v 0), mvfderivDerivation I M (v 1)] :=
      (FinVec.etaExpand_eq _).symm
    rw [hv, ← poissonBracket_def, ← poissonBracket_def, h]

theorem poissonBracket_injective :
    Function.Injective (poissonBracket : MultivectorField I M 2 → _) :=
  fun _ _ h ↦ eq_of_poissonBracket_eq fun f g ↦ congr_fun₂ h f g

/-- On a Hausdorff manifold, the vector field `π♯df` vanishes exactly when `f` is a *Casimir
function* of `π`: its bracket with every smooth function vanishes. -/
theorem sharp_mvfderivDerivation_eq_zero_iff :
    π.sharp (mvfderivDerivation I M f) = 0 ↔ ∀ g, π.poissonBracket f g = 0 := by
  rw [← map_eq_zero_iff _ vectorFieldDerivation_injective,
    ← poissonBracketDerivation_eq_vectorFieldDerivation]
  exact ⟨fun h g ↦ by rw [← poissonBracketDerivation_apply, h, _root_.zero_apply],
    fun h ↦ Derivation.ext fun g ↦ by rw [poissonBracketDerivation_apply, h, _root_.zero_apply]⟩

end Recovery

section Biderivation

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

/-- An alternating biderivation `B` of `C^∞(M)` is the bracket of the bivector field it defines. -/
@[simp]
theorem poissonBracket_toMultivectorField {B : C^∞⟮I, M; ℝ⟯ [⋀^Fin 2]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B ∈ AlternatingMap.multiderivations ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ (Fin 2))
    (f g : C^∞⟮I, M; ℝ⟯) :
    (B.toMultivectorField hB).poissonBracket f g = B ![f, g] := by
  rw [poissonBracket_eq_multiderivation, multiderivation_toMultivectorField]

end Biderivation

end TauCeti.MultivectorField
