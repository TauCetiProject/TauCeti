/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.Multivector.Bivector
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Poisson bivector fields

A bivector field `π` on a real manifold `M` defines the bracket `{f, g} = π(df, dg)` of smooth
functions. On a finite-dimensional, Hausdorff, boundaryless manifold the left side of the Jacobi
identity `{f, {g, h}} + {g, {h, f}} + {h, {f, g}}` is an alternating multiderivation in
`(f, g, h)`, so it is given by a trivector field, the Jacobiator of `π`
(`TauCeti.MultivectorField.jacobiator`). The bivector field is *Poisson* when its Jacobiator
vanishes (`TauCeti.MultivectorField.IsPoisson`). This is the tensorial form of the Jacobi identity,
the condition `[π, π] = 0` of Crainic–Fernandes–Marcut, Corollary 2.6, as their equation (2.5)
reads `½ [π, π]` on `(df, dg, dh)` as the left side of the Jacobi identity. Equivalently, the
bracket satisfies the Jacobi identity `{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = 0`
(`TauCeti.MultivectorField.isPoisson_iff_jacobi`). The smooth functions then form a Lie algebra
under the bracket, which is a derivation in each argument: the Poisson algebra of `π`
(`TauCeti.MultivectorField.PoissonFunctions`).

As a trivector field on a manifold of dimension at most two vanishes, every bivector field there
is Poisson. Conversely, every
alternating biderivation of `C^∞(M)` is the bracket of a unique bivector field, which is Poisson
exactly when the biderivation satisfies the Jacobi identity: Poisson brackets and Poisson bivector
fields determine each other, as in Crainic–Fernandes–Marcut, Theorem 2.8.

## Main definitions

* `TauCeti.MultivectorField.jacobiator`: the trivector field taking `(df, dg, dh)` to
  `{f, {g, h}} + {g, {h, f}} + {h, {f, g}}`.
* `TauCeti.MultivectorField.IsPoisson`: the Jacobiator of a bivector field vanishes.
* `TauCeti.MultivectorField.PoissonFunctions`: the smooth functions with the bracket of a
  bivector field; a Lie algebra over `ℝ` when the bivector field is Poisson.

## Main results

* `TauCeti.MultivectorField.isPoisson_iff_jacobi`: a bivector field is Poisson if and only if its
  bracket satisfies the Jacobi identity.
* `TauCeti.MultivectorField.poissonBracket_ofMultiderivation`,
  `TauCeti.MultivectorField.isPoisson_ofMultiderivation_iff`: an alternating biderivation of
  `C^∞(M)` is the bracket of a bivector field, which is Poisson if and only if the biderivation
  satisfies the Jacobi identity.
* `TauCeti.MultivectorField.isPoisson_of_finrank_le_two`: every bivector field on a manifold of
  dimension at most two is Poisson.
* `TauCeti.MultivectorField.isPoisson_of_poissonBracket_eq_algebraMap`: a bivector field on a
  finite-dimensional vector space whose brackets of linear functions are constant is Poisson.
* `TauCeti.MultivectorField.PoissonFunctions.lie_mul`,
  `TauCeti.MultivectorField.PoissonFunctions.lieDerivation`: the Lie bracket of a Poisson algebra
  is a derivation of the product.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), §2.1 and §2.2: equation (2.5),
  Corollary 2.6, Definition 2.7 and Theorem 2.8.

## Implementation notes

`TauCeti.MultivectorField.IsPoisson` is the vanishing of the Jacobiator, a pointwise condition,
rather than the Jacobi identity on smooth functions on all of `M`. On a non-Hausdorff manifold the
global smooth functions can have too few differentials at a point to detect the Jacobiator there,
so the Jacobi identity on them would be a weaker condition.
-/

public section

noncomputable section

open Function Manifold
open scoped ContDiff

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

local notation "Der[" k "]" =>
  AlternatingMap.multiderivations ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ (Fin k)

variable (π : MultivectorField I M 2)

/-! ### The Jacobi identity -/

/-- The left side of the Jacobi identity vanishes when its first two arguments are equal. -/
private theorem jacobi_self_left (a c : C^∞⟮I, M; ℝ⟯) :
    π.poissonBracket a (π.poissonBracket a c) + π.poissonBracket a (π.poissonBracket c a) +
      π.poissonBracket c (π.poissonBracket a a) = 0 := by
  rw [← poissonBracket_skew π c a]
  simp

/-- The left side of the Jacobi identity vanishes when its first and last arguments are equal. -/
private theorem jacobi_self_mid (a b : C^∞⟮I, M; ℝ⟯) :
    π.poissonBracket a (π.poissonBracket b a) + π.poissonBracket b (π.poissonBracket a a) +
      π.poissonBracket a (π.poissonBracket a b) = 0 := by
  rw [← poissonBracket_skew π b a]
  simp

/-- The left side of the Jacobi identity vanishes when its last two arguments are equal. -/
private theorem jacobi_self_right (a b : C^∞⟮I, M; ℝ⟯) :
    π.poissonBracket a (π.poissonBracket b b) + π.poissonBracket b (π.poissonBracket b a) +
      π.poissonBracket b (π.poissonBracket a b) = 0 := by
  rw [← poissonBracket_skew π b a]
  simp

/-- The left side of the Jacobi identity, as an alternating map in its three arguments. -/
private def jacobiatorAux : C^∞⟮I, M; ℝ⟯ [⋀^Fin 3]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun f := π.poissonBracket (f 0) (π.poissonBracket (f 1) (f 2)) +
    π.poissonBracket (f 1) (π.poissonBracket (f 2) (f 0)) +
    π.poissonBracket (f 2) (π.poissonBracket (f 0) (f 1))
  -- The proofs evaluate `update` on `Fin 3` with the standard decidable equality.
  map_update_add' := by
    intro inst f i a b
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i <;> simp <;> abel
  map_update_smul' := by
    intro inst f i c a
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i <;> simp [smul_add]
  map_eq_zero_of_eq' f i j hf hij := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hf ⊢
    all_goals first
      | exact absurd rfl hij
      | (rw [hf]
         first
           | exact jacobi_self_left π _ _
           | exact jacobi_self_mid π _ _
           | exact jacobi_self_right π _ _)

private theorem jacobiatorAux_apply (f : Fin 3 → C^∞⟮I, M; ℝ⟯) :
    π.jacobiatorAux f = π.poissonBracket (f 0) (π.poissonBracket (f 1) (f 2)) +
      π.poissonBracket (f 1) (π.poissonBracket (f 2) (f 0)) +
      π.poissonBracket (f 2) (π.poissonBracket (f 0) (f 1)) :=
  (rfl)

/-- The left side of the Jacobi identity is a multiderivation: in its last argument it is the
derivation `⁅{f, ·}, {g, ·}⁆ - {{f, g}, ·}`. -/
private theorem jacobiatorAux_mem : π.jacobiatorAux ∈ Der[3] := by
  refine AlternatingMap.mem_multiderivations_of_leibniz 2 fun v a b ↦ ?_
  have hder (c : C^∞⟮I, M; ℝ⟯) : π.jacobiatorAux (update v 2 c) =
      (⁅π.poissonBracketDerivation (v 0), π.poissonBracketDerivation (v 1)⁆ -
        π.poissonBracketDerivation (π.poissonBracket (v 0) (v 1))) c := by
    rw [jacobiatorAux_apply, sub_apply, Derivation.commutator_apply]
    simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
      poissonBracketDerivation_apply]
    rw [← poissonBracket_skew π c (v 0), ← poissonBracket_skew π c (π.poissonBracket (v 0) (v 1)),
      poissonBracket_neg_right]
    abel
  rw [hder, hder, hder, Derivation.leibniz]

section Jacobiator

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

/-- The **Jacobiator** of a bivector field `π`: the trivector field taking `(df, dg, dh)` to
`{f, {g, h}} + {g, {h, f}} + {h, {f, g}}`. It is half the Schouten bracket `[π, π]`
(Crainic–Fernandes–Marcut, equation (2.5)). -/
def jacobiator : MultivectorField I M 3 :=
  ofMultiderivation π.jacobiatorAux π.jacobiatorAux_mem

/-- The multiderivation of the Jacobiator is the left side of the Jacobi identity. -/
@[simp]
theorem multiderivation_jacobiator (f : Fin 3 → C^∞⟮I, M; ℝ⟯) :
    π.jacobiator.multiderivation f = π.poissonBracket (f 0) (π.poissonBracket (f 1) (f 2)) +
      π.poissonBracket (f 1) (π.poissonBracket (f 2) (f 0)) +
      π.poissonBracket (f 2) (π.poissonBracket (f 0) (f 1)) := by
  rw [jacobiator, multiderivation_ofMultiderivation, jacobiatorAux_apply]

/-- A bivector field is **Poisson** when its Jacobiator vanishes: the condition `[π, π] = 0` of
Crainic–Fernandes–Marcut, Corollary 2.6, as the Jacobiator is half the Schouten bracket `[π, π]`.
Equivalently, its bracket satisfies the Jacobi identity
(`TauCeti.MultivectorField.isPoisson_iff_jacobi`). -/
def IsPoisson : Prop :=
  π.jacobiator = 0

theorem isPoisson_iff_jacobiator_eq_zero : π.IsPoisson ↔ π.jacobiator = 0 :=
  Iff.rfl

/-- **A bivector field is Poisson if and only if its bracket satisfies the Jacobi identity**
`{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = 0`. -/
theorem isPoisson_iff_jacobi : π.IsPoisson ↔ ∀ f g h : C^∞⟮I, M; ℝ⟯,
    π.poissonBracket f (π.poissonBracket g h) + π.poissonBracket g (π.poissonBracket h f) +
      π.poissonBracket h (π.poissonBracket f g) = 0 := by
  rw [isPoisson_iff_jacobiator_eq_zero, ← multiderivation_injective.eq_iff, multiderivation_zero]
  refine ⟨fun h f g k ↦ by simpa using congr($h ![f, g, k]),
    fun h ↦ AlternatingMap.ext fun f ↦ by simpa using h (f 0) (f 1) (f 2)⟩

/-- The zero bivector field is Poisson. -/
theorem isPoisson_zero : (0 : MultivectorField I M 2).IsPoisson :=
  (isPoisson_iff_jacobi _).2 fun f g h ↦ by simp

/-- **Every bivector field on a surface is Poisson.** On a manifold of dimension at most two, the
Jacobiator is a trivector field on cotangent spaces of dimension at most two, so it vanishes. -/
theorem isPoisson_of_finrank_le_two (hE : Module.finrank ℝ E ≤ 2) : π.IsPoisson := by
  rw [isPoisson_iff_jacobiator_eq_zero]
  ext x v
  refine (π.jacobiator x).map_linearDependent v fun hv ↦ ?_
  have hdual : Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = Module.finrank ℝ E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
      Subspace.dual_finrank_eq
  have := hv.fintype_card_le_finrank
  simp only [Fintype.card_fin, hdual] at this
  omega

/-- An alternating biderivation `B` of `C^∞(M)` is the bracket of the bivector field it defines. -/
@[simp]
theorem poissonBracket_ofMultiderivation {B : C^∞⟮I, M; ℝ⟯ [⋀^Fin 2]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B ∈ Der[2]) (f g : C^∞⟮I, M; ℝ⟯) :
    (ofMultiderivation B hB).poissonBracket f g = B ![f, g] := by
  rw [poissonBracket_eq_multiderivation, multiderivation_ofMultiderivation]

/-- **Poisson brackets are Poisson bivector fields.** The bivector field of an alternating
biderivation `B` of `C^∞(M)` is Poisson if and only if `B` satisfies the Jacobi identity. -/
theorem isPoisson_ofMultiderivation_iff {B : C^∞⟮I, M; ℝ⟯ [⋀^Fin 2]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B ∈ Der[2]) :
    (ofMultiderivation B hB).IsPoisson ↔
      ∀ f g h, B ![f, B ![g, h]] + B ![g, B ![h, f]] + B ![h, B ![f, g]] = 0 := by
  simp [isPoisson_iff_jacobi]

end Jacobiator

/-! ### Constant brackets on a vector space -/

section VectorSpace

variable [FiniteDimensional ℝ E]

/-- **Constant brackets are Poisson.** A bivector field on a finite-dimensional vector space whose
brackets of linear functions are constant is Poisson: its Jacobiator vanishes on the differentials
of linear functions, and these are all covectors. This covers the constant bivector fields. -/
theorem isPoisson_of_poissonBracket_eq_algebraMap (π : MultivectorField 𝓘(ℝ, E) E 2)
    (h : ∀ ℓ₁ ℓ₂ : E →L[ℝ] ℝ, ∃ c : ℝ,
      π.poissonBracket (.ofContDiff ℓ₁ ℓ₁.contDiff) (.ofContDiff ℓ₂ ℓ₂.contDiff) =
        algebraMap ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ c) :
    π.IsPoisson := by
  rw [isPoisson_iff_jacobiator_eq_zero]
  ext z v
  -- A covector at `z` is the differential of the linear function it defines.
  let w : Fin 3 → E →L[ℝ] ℝ := v
  let ℓ (i : Fin 3) : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := .ofContDiff (w i) (w i).contDiff
  have hv : v = fun i ↦ mvfderiv 𝓘(ℝ, E) (ℓ i) z := by
    funext i
    ext u
    simp only [ℓ, mvfderiv_eq_fderiv_apply, ContMDiffMap.coe_ofContDiff, ContinuousLinearMap.fderiv]
    -- `w` is `v`, read on the model space.
    rfl
  obtain ⟨c₀, hc₀⟩ := h (w 1) (w 2)
  obtain ⟨c₁, hc₁⟩ := h (w 2) (w 0)
  obtain ⟨c₂, hc₂⟩ := h (w 0) (w 1)
  rw [hv, ← multiderivation_apply, multiderivation_jacobiator]
  simp [ℓ, hc₀, hc₁, hc₂]

end VectorSpace

/-! ### The Poisson algebra -/

/-- The smooth functions with the bracket `{f, g}` of a bivector field `π`, a type synonym of
`C^∞(M)`. When `π` is Poisson (a `Fact π.IsPoisson` instance) they form a Lie algebra over `ℝ` whose
bracket is a derivation of the product (`TauCeti.MultivectorField.PoissonFunctions.lie_mul`): the
Poisson algebra of `π`. -/
def PoissonFunctions (_π : MultivectorField I M 2) : Type _ :=
  C^∞⟮I, M; ℝ⟯

namespace PoissonFunctions

instance : CommRing π.PoissonFunctions :=
  inferInstanceAs (CommRing C^∞⟮I, M; ℝ⟯)

instance : Algebra ℝ π.PoissonFunctions :=
  inferInstanceAs (Algebra ℝ C^∞⟮I, M; ℝ⟯)

/-- The identification of the smooth functions with the type synonym `π.PoissonFunctions`. -/
def ofFunctions : C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] π.PoissonFunctions :=
  AlgEquiv.refl

instance : Bracket π.PoissonFunctions π.PoissonFunctions where
  bracket f g := ofFunctions π
    (π.poissonBracket ((ofFunctions π).symm f) ((ofFunctions π).symm g))

theorem lie_def (f g : π.PoissonFunctions) :
    ⁅f, g⁆ = ofFunctions π (π.poissonBracket ((ofFunctions π).symm f) ((ofFunctions π).symm g)) :=
  (rfl)

@[simp]
theorem lie_ofFunctions (f g : C^∞⟮I, M; ℝ⟯) :
    ⁅ofFunctions π f, ofFunctions π g⁆ = ofFunctions π (π.poissonBracket f g) := by
  simp [lie_def]

@[simp]
theorem ofFunctions_symm_lie (f g : π.PoissonFunctions) :
    (ofFunctions π).symm ⁅f, g⁆ =
      π.poissonBracket ((ofFunctions π).symm f) ((ofFunctions π).symm g) := by
  simp [lie_def]

/-- The bracket of a bivector field is a derivation of the product in its second argument. -/
theorem lie_mul (f g h : π.PoissonFunctions) : ⁅f, g * h⁆ = ⁅f, g⁆ * h + g * ⁅f, h⁆ := by
  apply (ofFunctions π).symm.injective
  simp only [ofFunctions_symm_lie, map_mul, map_add, poissonBracket_mul_right]
  ring

section Lie

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

/-- **The Poisson algebra is a Lie ring.** The bracket of a Poisson bivector field satisfies the
Jacobi identity. -/
instance [Fact π.IsPoisson] : LieRing π.PoissonFunctions where
  add_lie f g h := by
    apply (ofFunctions π).symm.injective
    simp
  lie_add f g h := by
    apply (ofFunctions π).symm.injective
    simp
  lie_self f := by
    apply (ofFunctions π).symm.injective
    simp
  leibniz_lie f g h := by
    apply (ofFunctions π).symm.injective
    simp only [ofFunctions_symm_lie, map_add]
    set a := (ofFunctions π).symm f
    set b := (ofFunctions π).symm g
    set c := (ofFunctions π).symm h
    rw [← poissonBracket_skew π (π.poissonBracket a b) c, ← poissonBracket_skew π a c,
      poissonBracket_neg_right]
    linear_combination (π.isPoisson_iff_jacobi.1 Fact.out) a b c

instance [Fact π.IsPoisson] : LieAlgebra ℝ π.PoissonFunctions where
  lie_smul t f g := by
    apply (ofFunctions π).symm.injective
    simp

/-- **The Poisson algebra.** The bracket with `f` is a derivation of the product of the Poisson
algebra of a Poisson bivector field. -/
def lieDerivation [Fact π.IsPoisson] (f : π.PoissonFunctions) :
    Derivation ℝ π.PoissonFunctions π.PoissonFunctions :=
  Derivation.mk' (LieModule.toEnd ℝ π.PoissonFunctions π.PoissonFunctions f) fun g h ↦ by
    rw [LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply,
      lie_mul, smul_eq_mul, smul_eq_mul]
    ring

@[simp]
theorem lieDerivation_apply [Fact π.IsPoisson] (f g : π.PoissonFunctions) :
    lieDerivation π f g = ⁅f, g⁆ := by
  simp [lieDerivation]

end Lie

end PoissonFunctions

end TauCeti.MultivectorField
