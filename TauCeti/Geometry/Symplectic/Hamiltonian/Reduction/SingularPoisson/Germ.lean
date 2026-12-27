/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Algebra
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SingularPoisson.SmoothFunctions
import TauCeti.Geometry.Manifold.GroupAction.InvariantExtension

/-!
# Germs of smooth functions on a singular reduced space

Let a Lie group `G` act smoothly on a symplectic manifold `(M, σ)` by symplectomorphisms, with
coadjoint-equivariant momentum map `μ : M → 𝔤*`, and let `X = μ⁻¹(O) / G` be the singular reduced
space at the coadjoint orbit `O` of a value `c ∈ 𝔤*`, with its Poisson algebra `C^∞(X)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.reducedSmoothFunctions`). This file constructs the
Poisson algebra `C^∞_q(X)` of germs of smooth functions at an orbit `q ∈ X`:

* **The algebra.** `C^∞_q(X)` consists of the germs at `q` of the functions in `C^∞(X)`
  (`reducedSmoothGerms`), a quotient of `C^∞(X)` (`toReducedSmoothGerms`).
* **The bracket.** The reduced Poisson bracket is local
  (`reducedPoissonBracket_apply_eq_of_eventuallyEq`), so it descends to a bilinear bracket on
  `C^∞_q(X)` (`reducedGermBracket`), which is alternating, antisymmetric, a derivation in each
  argument and satisfies the Jacobi identity. So `C^∞_q(X)` is a Poisson algebra
  (`reducedSmoothGermsPoissonBracket`), and passing to germs is a homomorphism of Poisson algebras
  `C^∞(X) → C^∞_q(X)` (`isPoissonHom_toReducedSmoothGerms`).
* **Local lifts.** For a proper action, smoothness and the bracket are local on `M` as well: a
  function on `X` has a smooth germ at `[x]` as soon as it is induced near `x` by an invariant
  function smooth on an invariant open neighbourhood of `x`
  (`coe_mem_reducedSmoothGerms_iff_exists_contMDiffOn`), and such local lifts compute the reduced
  bracket (`reducedPoissonBracket_mk_of_contMDiffOn`). Both follow by extending invariant functions
  from invariant open sets (`ContMDiffOn.exists_contMDiff_smul_invariant_eventuallyEq`).

The germs are the setting in which the local charts of `X` are Poisson isomorphisms
(`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.Chart.Germ`).

## Main definitions

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `reducedSmoothGerms`: the algebra `C^∞_q(X)` of germs at `q` of smooth functions on `X`.
* `toReducedSmoothGerms`: the surjection `C^∞(X) → C^∞_q(X)`.
* `reducedGermBracket`: the bracket of germs, as a bilinear map, for a nondegenerate form.
* `reducedSmoothGermsPoissonBracket`: the bracket of germs as a Poisson bracket on the algebra
  `C^∞_q(X)`, for a symplectic form.

## Main results

* `reducedGermBracket_toReducedSmoothGerms`: the bracket of the germs of two smooth functions is the
  germ of their reduced bracket.
* `reducedGermBracket_self`, `neg_reducedGermBracket`, `reducedGermBracket_mul_left`,
  `reducedGermBracket_mul_right`, `reducedGermBracket_jacobi`: the laws of a Poisson algebra.
* `isPoissonHom_toReducedSmoothGerms`: passing to germs is a homomorphism of Poisson algebras.
* `coe_mem_reducedSmoothGerms_iff_exists_contMDiffOn`, `reducedPoissonBracket_mk_of_contMDiffOn`:
  for a proper action, smooth germs and their brackets are computed by local lifts.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Example 1.11 and Proposition 3.1.
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15 and its proof.
-/

public section

noncomputable section

open Filter Function MulAction Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} {c : Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ)

/-! ### Germs of smooth functions -/

variable (c) in
/-- **The germs of smooth functions on the singular reduced space** `X = μ⁻¹(O) / G` at an orbit
`q`: the germs at `q` of the functions in `C^∞(X)`, a subalgebra of the germs of all real functions
on `X`. -/
def reducedSmoothGerms (q : orbitRel.Quotient G (h.orbitPreimageSubMulAction c)) :
    Subalgebra ℝ (Germ (𝓝 q) ℝ) :=
  (h.reducedSmoothFunctions c).map (Germ.coeAlgHom ℝ (𝓝 q))

variable {q : orbitRel.Quotient G (h.orbitPreimageSubMulAction c)}

/-- A germ on the reduced space is smooth exactly when it is the germ of a smooth function. -/
theorem mem_reducedSmoothGerms_iff {φ : Germ (𝓝 q) ℝ} :
    φ ∈ h.reducedSmoothGerms c q ↔ ∃ F ∈ h.reducedSmoothFunctions c, (F : Germ (𝓝 q) ℝ) = φ :=
  Subalgebra.mem_map

/-- The germ of a smooth function on the reduced space is smooth. -/
theorem coe_mem_reducedSmoothGerms
    {F : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF : F ∈ h.reducedSmoothFunctions c) : (F : Germ (𝓝 q) ℝ) ∈ h.reducedSmoothGerms c q :=
  h.mem_reducedSmoothGerms_iff.2 ⟨F, hF, rfl⟩

variable (c q) in
/-- Passing to the germ at an orbit `q`, as an algebra homomorphism `C^∞(X) → C^∞_q(X)`. -/
def toReducedSmoothGerms : h.reducedSmoothFunctions c →ₐ[ℝ] h.reducedSmoothGerms c q :=
  ((Germ.coeAlgHom ℝ (𝓝 q)).comp (h.reducedSmoothFunctions c).val).codRestrict _
    fun F ↦ h.coe_mem_reducedSmoothGerms F.property

/-- The underlying germ of `toReducedSmoothGerms F` is the germ of `F`. -/
@[simp]
theorem coe_toReducedSmoothGerms (F : h.reducedSmoothFunctions c) :
    (h.toReducedSmoothGerms c q F : Germ (𝓝 q) ℝ) =
      ((F : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ) : Germ (𝓝 q) ℝ) :=
  (rfl)

/-- Two smooth functions have the same germ at `q` exactly when they agree near `q`. -/
theorem toReducedSmoothGerms_eq_iff {F₁ F₂ : h.reducedSmoothFunctions c} :
    h.toReducedSmoothGerms c q F₁ = h.toReducedSmoothGerms c q F₂ ↔
      (F₁ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ) =ᶠ[𝓝 q] F₂ := by
  rw [← Subtype.coe_inj, coe_toReducedSmoothGerms, coe_toReducedSmoothGerms, Germ.coe_eq]

variable (c q) in
/-- Every smooth germ is the germ of a smooth function on the whole reduced space. -/
theorem toReducedSmoothGerms_surjective : Surjective (h.toReducedSmoothGerms c q) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨F, hF, rfl⟩ := h.mem_reducedSmoothGerms_iff.1 hφ
  exact ⟨⟨F, hF⟩, Subtype.ext (h.coe_toReducedSmoothGerms _)⟩

/-! ### The bracket of germs -/

section Bracket

variable [BoundarylessManifold I' M] (hσ : σ.IsNondegenerate)
  (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)

/-- The germ at `q` of the reduced bracket of two smooth functions depends only on their germs. -/
private theorem toReducedSmoothGerms_bracket_congr {F₁ F₁' F₂ F₂' : h.reducedSmoothFunctions c}
    (h₁ : h.toReducedSmoothGerms c q F₁ = h.toReducedSmoothGerms c q F₁')
    (h₂ : h.toReducedSmoothGerms c q F₂ = h.toReducedSmoothGerms c q F₂') :
    h.toReducedSmoothGerms c q ⟨_, h.reducedPoissonBracket_mem hσ hσG F₁ F₂⟩ =
      h.toReducedSmoothGerms c q ⟨_, h.reducedPoissonBracket_mem hσ hσG F₁' F₂'⟩ := by
  rw [toReducedSmoothGerms_eq_iff] at h₁ h₂ ⊢
  filter_upwards [h₁.eventually_nhds, h₂.eventually_nhds] with q' h₁' h₂'
  exact h.reducedPoissonBracket_apply_eq_of_eventuallyEq hσ F₁.property F₁'.property F₂.property
    F₂'.property h₁' h₂'

variable (c q) in
/-- **The Poisson bracket of germs of smooth functions** on the singular reduced space
`X = μ⁻¹(O) / G` at an orbit `q`, as a bilinear map: the bracket of the germs of `F₁` and `F₂` is
the germ of `{F₁, F₂}` (`reducedGermBracket_toReducedSmoothGerms`). -/
def reducedGermBracket :
    h.reducedSmoothGerms c q →ₗ[ℝ] h.reducedSmoothGerms c q →ₗ[ℝ] h.reducedSmoothGerms c q :=
  let s := surjInv (h.toReducedSmoothGerms_surjective c q)
  have hs (φ) : h.toReducedSmoothGerms c q (s φ) = φ := surjInv_eq _ φ
  LinearMap.mk₂ ℝ (fun φ₁ φ₂ ↦ h.toReducedSmoothGerms c q
      ⟨_, h.reducedPoissonBracket_mem hσ hσG (s φ₁) (s φ₂)⟩)
    (fun φ₁ φ₂ φ ↦ by
      rw [← map_add, h.toReducedSmoothGerms_bracket_congr hσ hσG (F₁' := s φ₁ + s φ₂)
        (F₂' := s φ) (by rw [map_add, hs, hs, hs]) rfl]
      exact congrArg _ (Subtype.ext
        (h.reducedPoissonBracket_add_left hσ (s φ₁).property (s φ₂).property)))
    (fun r φ₁ φ ↦ by
      rw [← map_smul, h.toReducedSmoothGerms_bracket_congr hσ hσG (F₁' := r • s φ₁)
        (F₂' := s φ) (by rw [map_smul, hs, hs]) rfl]
      exact congrArg _ (Subtype.ext (h.reducedPoissonBracket_smul_left hσ r)))
    (fun φ φ₁ φ₂ ↦ by
      rw [← map_add, h.toReducedSmoothGerms_bracket_congr hσ hσG (F₁' := s φ)
        (F₂' := s φ₁ + s φ₂) rfl (by rw [map_add, hs, hs, hs])]
      exact congrArg _ (Subtype.ext
        (h.reducedPoissonBracket_add_right hσ (s φ₁).property (s φ₂).property)))
    (fun r φ φ₁ ↦ by
      rw [← map_smul, h.toReducedSmoothGerms_bracket_congr hσ hσG (F₁' := s φ)
        (F₂' := r • s φ₁) rfl (by rw [map_smul, hs, hs])]
      exact congrArg _ (Subtype.ext (h.reducedPoissonBracket_smul_right hσ r)))

/-- **The bracket of germs is the germ of the bracket**: for smooth functions `F₁`, `F₂` on the
reduced space, `{[F₁], [F₂]} = [{F₁, F₂}]`. -/
@[simp]
theorem reducedGermBracket_toReducedSmoothGerms (F₁ F₂ : h.reducedSmoothFunctions c) :
    h.reducedGermBracket c q hσ hσG (h.toReducedSmoothGerms c q F₁)
        (h.toReducedSmoothGerms c q F₂) =
      h.toReducedSmoothGerms c q ⟨_, h.reducedPoissonBracket_mem hσ hσG F₁ F₂⟩ := by
  rw [reducedGermBracket, LinearMap.mk₂_apply]
  exact h.toReducedSmoothGerms_bracket_congr hσ hσG (surjInv_eq _ _) (surjInv_eq _ _)

/-- **The bracket of germs is alternating**, `{φ, φ} = 0`. -/
@[simp]
theorem reducedGermBracket_self (φ : h.reducedSmoothGerms c q) :
    h.reducedGermBracket c q hσ hσG φ φ = 0 := by
  obtain ⟨F, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ
  rw [reducedGermBracket_toReducedSmoothGerms, ← map_zero (h.toReducedSmoothGerms c q)]
  exact congrArg _ (Subtype.ext (h.reducedPoissonBracket_self _))

/-- **The bracket of germs is antisymmetric**, `-{φ₂, φ₁} = {φ₁, φ₂}`. -/
theorem neg_reducedGermBracket (φ₁ φ₂ : h.reducedSmoothGerms c q) :
    -h.reducedGermBracket c q hσ hσG φ₂ φ₁ = h.reducedGermBracket c q hσ hσG φ₁ φ₂ := by
  obtain ⟨F₁, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ₁
  obtain ⟨F₂, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ₂
  rw [reducedGermBracket_toReducedSmoothGerms, reducedGermBracket_toReducedSmoothGerms, ← map_neg]
  exact congrArg _ (Subtype.ext h.neg_reducedPoissonBracket)

/-- **The Leibniz rule** for the bracket of germs in its second argument:
`{φ₁, φ₂ φ₃} = φ₂ {φ₁, φ₃} + φ₃ {φ₁, φ₂}`. -/
theorem reducedGermBracket_mul_right (φ₁ φ₂ φ₃ : h.reducedSmoothGerms c q) :
    h.reducedGermBracket c q hσ hσG φ₁ (φ₂ * φ₃) =
      φ₂ * h.reducedGermBracket c q hσ hσG φ₁ φ₃ + φ₃ * h.reducedGermBracket c q hσ hσG φ₁ φ₂ := by
  obtain ⟨F₁, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ₁
  obtain ⟨F₂, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ₂
  obtain ⟨F₃, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ₃
  simp only [← map_mul, reducedGermBracket_toReducedSmoothGerms, ← map_add]
  exact congrArg _ (Subtype.ext (h.reducedPoissonBracket_mul_right hσ F₂.property F₃.property))

/-- **The Leibniz rule** for the bracket of germs in its first argument:
`{φ₁ φ₂, φ₃} = φ₁ {φ₂, φ₃} + φ₂ {φ₁, φ₃}`. -/
theorem reducedGermBracket_mul_left (φ₁ φ₂ φ₃ : h.reducedSmoothGerms c q) :
    h.reducedGermBracket c q hσ hσG (φ₁ * φ₂) φ₃ =
      φ₁ * h.reducedGermBracket c q hσ hσG φ₂ φ₃ + φ₂ * h.reducedGermBracket c q hσ hσG φ₁ φ₃ := by
  obtain ⟨F₁, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ₁
  obtain ⟨F₂, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ₂
  obtain ⟨F₃, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ₃
  simp only [← map_mul, reducedGermBracket_toReducedSmoothGerms, ← map_add]
  exact congrArg _ (Subtype.ext (h.reducedPoissonBracket_mul_left hσ F₁.property F₂.property))

/-- **The Jacobi identity** for the bracket of germs,
`{φ₁, {φ₂, φ₃}} + {φ₂, {φ₃, φ₁}} + {φ₃, {φ₁, φ₂}} = 0`, for a symplectic form `σ`. -/
theorem reducedGermBracket_jacobi (hσc : σ.IsClosed) (φ₁ φ₂ φ₃ : h.reducedSmoothGerms c q) :
    h.reducedGermBracket c q hσ hσG φ₁ (h.reducedGermBracket c q hσ hσG φ₂ φ₃) +
        h.reducedGermBracket c q hσ hσG φ₂ (h.reducedGermBracket c q hσ hσG φ₃ φ₁) +
      h.reducedGermBracket c q hσ hσG φ₃ (h.reducedGermBracket c q hσ hσG φ₁ φ₂) = 0 := by
  obtain ⟨F₁, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ₁
  obtain ⟨F₂, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ₂
  obtain ⟨F₃, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ₃
  simp only [reducedGermBracket_toReducedSmoothGerms, ← map_add]
  rw [← map_zero (h.toReducedSmoothGerms c q)]
  exact congrArg _ (Subtype.ext (h.reducedPoissonBracket_jacobi ⟨hσc, hσ⟩ hσG))

end Bracket

section PoissonAlgebra

variable [BoundarylessManifold I' M] (hσ : σ.IsSymplectic)
  (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)

variable (c q) in
/-- **The Poisson algebra of germs of smooth functions** on the singular reduced space at an orbit
`q`: for a symplectic form `σ` preserved by `G`, the bracket of germs is a Poisson bracket on
`C^∞_q(X)`. -/
def reducedSmoothGermsPoissonBracket : PoissonBracket ℝ (h.reducedSmoothGerms c q) :=
  .ofBilinear (h.reducedGermBracket c q hσ.isNondegenerate hσG)
    (h.reducedGermBracket_self hσ.isNondegenerate hσG)
    (h.reducedGermBracket_mul_right hσ.isNondegenerate hσG)
    (h.reducedGermBracket_jacobi hσ.isNondegenerate hσG hσ.isClosed)

/-- The Poisson bracket on `C^∞_q(X)` is the bracket of germs. -/
@[simp]
theorem reducedSmoothGermsPoissonBracket_apply (φ₁ φ₂ : h.reducedSmoothGerms c q) :
    h.reducedSmoothGermsPoissonBracket c q hσ hσG φ₁ φ₂ =
      h.reducedGermBracket c q hσ.isNondegenerate hσG φ₁ φ₂ := by
  rw [reducedSmoothGermsPoissonBracket, PoissonBracket.ofBilinear_apply]

variable (c q) in
/-- **Passing to germs is a homomorphism of Poisson algebras** `C^∞(X) → C^∞_q(X)`. -/
theorem isPoissonHom_toReducedSmoothGerms :
    PoissonBracket.IsPoissonHom (h.reducedSmoothFunctionsPoissonBracket c hσ hσG)
      (h.reducedSmoothGermsPoissonBracket c q hσ hσG) (h.toReducedSmoothGerms c q) := by
  refine PoissonBracket.isPoissonHom_iff.2 fun F₁ F₂ ↦ ?_
  rw [reducedSmoothGermsPoissonBracket_apply, reducedGermBracket_toReducedSmoothGerms]
  exact congrArg _ (Subtype.ext (h.coe_reducedSmoothFunctionsPoissonBracket_apply hσ hσG F₁ F₂))

end PoissonAlgebra

/-! ### Local lifts for proper actions -/

section Proper

variable [ProperSMul G M] {U : Set M} {F : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
  {f : M → ℝ}

/-- An invariant function `f` smooth on an invariant open neighbourhood of `x ∈ μ⁻¹(O)` agrees near
`x` with an invariant smooth function on `M`, which lifts a smooth function on the reduced space;
the latter agrees near `[x]` with every function `F` that `f` induces near `x`. -/
private theorem exists_mem_reducedSmoothFunctions_eventuallyEq (hU : IsOpen U)
    (hUG : ∀ (a : G), ∀ y ∈ U, a • y ∈ U) (hf : ContMDiffOn I' 𝓘(ℝ) ∞ f U)
    (hfG : ∀ (a : G), ∀ y ∈ U, f (a • y) = f y) (x : h.orbitPreimageSubMulAction c)
    (hx : (x : M) ∈ U)
    (hF : ∀ᶠ y : h.orbitPreimageSubMulAction c in 𝓝 x, F (Quotient.mk _ y) = f y) :
    ∃ F' ∈ h.reducedSmoothFunctions c, ∃ f' : M → ℝ, ContMDiff I' 𝓘(ℝ) ∞ f' ∧
      (∀ (a : G) y, f' (a • y) = f' y) ∧
      (∀ y : h.orbitPreimageSubMulAction c, F' (Quotient.mk _ y) = f' y) ∧
      f' =ᶠ[𝓝 (x : M)] f ∧ F' =ᶠ[𝓝 (Quotient.mk _ x)] F := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  obtain ⟨f', hf', hf'G, hf'f⟩ := ContMDiffOn.exists_contMDiff_smul_invariant_eventuallyEq I
    (k := ⊤) hf isCompact_singleton hU (singleton_subset_iff.2 hx) hUG hfG
  rw [nhdsSet_singleton] at hf'f
  let F' : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ :=
    Quotient.lift (fun y ↦ f' y) fun y z hyz ↦ by
      obtain ⟨a, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hyz)
      rw [SubMulAction.val_smul, hf'G]
  refine ⟨F', h.mem_reducedSmoothFunctions_iff.2 ⟨f', hf', hf'G, fun _ ↦ rfl⟩, f', hf', hf'G,
    fun _ ↦ rfl, hf'f, ?_⟩
  -- The orbit projection is open, so agreement near `x` passes to the orbits near `[x]`.
  have hopen : IsOpenMap (Quotient.mk (orbitRel G (h.orbitPreimageSubMulAction c))) :=
    isOpenMap_quotient_mk'_mul
  refine (hopen.nhds_le x) (?_ : ∀ᶠ y : h.orbitPreimageSubMulAction c in 𝓝 x,
    F' (Quotient.mk _ y) = F (Quotient.mk _ y))
  filter_upwards [hF, continuous_subtypeVal.continuousAt.eventually hf'f] with y hy hy'
  exact hy'.trans hy.symm

/-- **Smoothness of germs is local on `M`.** For a proper action, a function `F` on the reduced
space `X = μ⁻¹(O) / G` has a smooth germ at the orbit of `x` exactly when it is induced by a
function `f` which is smooth and invariant on some invariant open neighbourhood `U` of `x`,
`F [y] = f y` for `y ∈ U ∩ μ⁻¹(O)`. -/
theorem coe_mem_reducedSmoothGerms_iff_exists_contMDiffOn (x : h.orbitPreimageSubMulAction c) :
    (F : Germ (𝓝 (Quotient.mk (orbitRel G (h.orbitPreimageSubMulAction c)) x)) ℝ) ∈
        h.reducedSmoothGerms c (Quotient.mk _ x) ↔
      ∃ (U : Set M) (f : M → ℝ), IsOpen U ∧ (∀ (a : G), ∀ y ∈ U, a • y ∈ U) ∧ (x : M) ∈ U ∧
        ContMDiffOn I' 𝓘(ℝ) ∞ f U ∧ (∀ (a : G), ∀ y ∈ U, f (a • y) = f y) ∧
        ∀ y : h.orbitPreimageSubMulAction c, (y : M) ∈ U → F (Quotient.mk _ y) = f y := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  rw [mem_reducedSmoothGerms_iff]
  constructor
  · rintro ⟨F', hF', hFF'⟩
    obtain ⟨f, hf, hfG, hF'⟩ := h.mem_reducedSmoothFunctions_iff.1 hF'
    -- `F' = F` on an open set `N` of orbits, whose preimage in `μ⁻¹(O)` is the trace of an open
    -- set `V` of `M`. Take for `U` the saturation of `V`.
    obtain ⟨N, hNF, hN, hxN⟩ := eventually_nhds_iff.1 (Germ.coe_eq.1 hFF')
    obtain ⟨V, hV, hVN⟩ := isOpen_induced_iff.1 (hN.preimage continuous_quotient_mk')
    have hmem (y : h.orbitPreimageSubMulAction c) :
        (y : M) ∈ V ↔ Quotient.mk (orbitRel G (h.orbitPreimageSubMulAction c)) y ∈ N :=
      Set.ext_iff.1 hVN y
    refine ⟨⋃ a : G, (a • ·) ⁻¹' V, f, isOpen_iUnion fun a ↦ hV.preimage (continuous_const_smul a),
      fun a y hy ↦ ?_, mem_iUnion.2 ⟨1, ?_⟩, hf.contMDiffOn, fun a y _ ↦ hfG a y, fun y hy ↦ ?_⟩
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨b * a⁻¹, by simpa [mul_smul] using hb⟩
    · simpa using (hmem x).2 hxN
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hy
      have hay : Quotient.mk (orbitRel G (h.orbitPreimageSubMulAction c)) (a • y) =
          Quotient.mk _ y := Quotient.sound ⟨a, rfl⟩
      rw [← hF' y, ← hNF _ (hay ▸ (hmem (a • y)).1 ha)]
  · rintro ⟨U, f, hU, hUG, hx, hf, hfG, hF⟩
    obtain ⟨F', hF', -, -, -, -, -, hFF'⟩ :=
      h.exists_mem_reducedSmoothFunctions_eventuallyEq (F := F) hU hUG hf hfG x hx
        ((continuous_subtypeVal.continuousAt.eventually (hU.mem_nhds hx)).mono hF)
    exact ⟨F', hF', Germ.coe_eq.2 hFF'⟩

/-- **The reduced bracket is computed by local lifts.** Let the action be proper and let `G`
preserve the nondegenerate form `σ`. Let `f₁` and `f₂` be smooth and invariant on an invariant open
neighbourhood `U` of `x ∈ μ⁻¹(O)`, and let the smooth functions `F₁` and `F₂` on the reduced space
satisfy `F₁ [y] = f₁ y` and `F₂ [y] = f₂ y` for `y ∈ μ⁻¹(O)` near `x`. Then
`{F₁, F₂} [x] = {f₁, f₂} x`. -/
theorem reducedPoissonBracket_mk_of_contMDiffOn [BoundarylessManifold I' M]
    (hσ : σ.IsNondegenerate)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF₁ : F₁ ∈ h.reducedSmoothFunctions c) (hF₂ : F₂ ∈ h.reducedSmoothFunctions c)
    (hU : IsOpen U) (hUG : ∀ (a : G), ∀ y ∈ U, a • y ∈ U) {f₁ f₂ : M → ℝ}
    (hf₁ : ContMDiffOn I' 𝓘(ℝ) ∞ f₁ U) (hf₁G : ∀ (a : G), ∀ y ∈ U, f₁ (a • y) = f₁ y)
    (hf₂ : ContMDiffOn I' 𝓘(ℝ) ∞ f₂ U) (hf₂G : ∀ (a : G), ∀ y ∈ U, f₂ (a • y) = f₂ y)
    (x : h.orbitPreimageSubMulAction c) (hx : (x : M) ∈ U)
    (h₁ : ∀ᶠ y : h.orbitPreimageSubMulAction c in 𝓝 x, F₁ (Quotient.mk _ y) = f₁ y)
    (h₂ : ∀ᶠ y : h.orbitPreimageSubMulAction c in 𝓝 x, F₂ (Quotient.mk _ y) = f₂ y) :
    h.reducedPoissonBracket c F₁ F₂ (Quotient.mk _ x) = σ.poissonBracket f₁ f₂ x := by
  obtain ⟨F₁', hF₁', f₁', hf₁', hf₁'G, hFf₁, hff₁, hFF₁⟩ :=
    h.exists_mem_reducedSmoothFunctions_eventuallyEq hU hUG hf₁ hf₁G x hx h₁
  obtain ⟨F₂', hF₂', f₂', hf₂', hf₂'G, hFf₂, hff₂, hFF₂⟩ :=
    h.exists_mem_reducedSmoothFunctions_eventuallyEq hU hUG hf₂ hf₂G x hx h₂
  rw [← h.reducedPoissonBracket_apply_eq_of_eventuallyEq hσ hF₁' hF₁ hF₂' hF₂ hFF₁ hFF₂,
    h.reducedPoissonBracket_mk hσ hσG hf₁' hf₁'G hFf₁ hf₂' hf₂'G hFf₂,
    hff₁.poissonBracket_eq hff₂]

end Proper

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
