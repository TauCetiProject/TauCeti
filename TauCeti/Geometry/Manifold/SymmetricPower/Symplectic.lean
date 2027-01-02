/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Set.Pairwise
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.SymmetricPower.Quotient
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Pi
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Geometry.Symplectic.Manifold.Quotient

/-!
# The product form on the reduced symmetric power, and Lagrangian Heegaard tori

Let `α` be a Hausdorff complex curve, such as a Riemann surface `Σ`, and let `σ` be a two-form on
the underlying real surface. The product form `σ ⊕ ⋯ ⊕ σ` on `αⁿ = Fin n → α`
(`TauCeti.SmoothTwoForm.pi`) is invariant under the permutations of the factors. Away from the
diagonals the quotient map `Sym.ofFn : αⁿ → Sym α n` is a local diffeomorphism whose fibres are
the permutation orbits, so there the product form descends to the symmetric power.

Precisely, let `injectiveTupleOpens α n` be the open set of tuples of pairwise distinct points and
`nodupSymOpens α n` the open set of unordered tuples without repeated points. The restriction
`ofFnNodup` of `Sym.ofFn` between them is a surjective local diffeomorphism of the underlying real
manifolds (`TauCeti.isLocalDiffeomorph_ofFnNodup`, in
`TauCeti/Geometry/Manifold/SymmetricPower/Quotient.lean`), and two tuples have the same image
exactly when they differ by a permutation. The product form, restricted to
`injectiveTupleOpens α n`, is therefore the pullback of exactly one two-form `σ.symPowerForm n` on
`nodupSymOpens α n` (`TauCeti.SmoothTwoForm.mpullback_ofFnNodup_symPowerForm`,
`TauCeti.SmoothTwoForm.eq_symPowerForm_iff`), which is symplectic when `σ` is
(`TauCeti.SmoothTwoForm.IsSymplectic.symPowerForm`).

Let `γ₁, …, γₙ : S¹ → α` be smooth immersed circles with pairwise disjoint images, such as the
attaching circles `α₁, …, α_g` of a Heegaard diagram. The torus
`T_α = {(θᵢ)ᵢ ↦ {γ₁(θ₁), …, γₙ(θₙ)}}` lies in `nodupSymOpens α n`, and it is Lagrangian for
`σ.symPowerForm n` whenever `σ` is symplectic
(`TauCeti.SmoothTwoForm.IsSymplectic.isLagrangianMap_symPowerForm_ofFnNodup_map`): it is the image
of the product of the circles, on which the product form restricts to the sum of the restrictions
of `σ` to the circles, and a two-form on a circle vanishes. So near the Heegaard tori the symmetric
power carries a symplectic form for which both tori are Lagrangian, the product form with which
Perutz's global symplectic forms on `Sym^g(Σ)` are required to agree near the tori.

## Main definitions

* `TauCeti.SmoothTwoForm.symPowerForm σ n`: the two-form on `nodupSymOpens α n` induced by the
  product form of `σ`.

## Main results

* `TauCeti.SmoothTwoForm.mpullback_ofFnNodup_symPowerForm`,
  `TauCeti.SmoothTwoForm.eq_symPowerForm_iff`: `σ.symPowerForm n` is the unique form pulling back
  to the product form.
* `TauCeti.SmoothTwoForm.eval₂_symPowerForm_mfderiv_ofFnNodup`: its values, as sums over the points
  of the tuple.
* `TauCeti.SmoothTwoForm.IsSymplectic.symPowerForm`: it is symplectic when `σ` is.
* `TauCeti.SmoothTwoForm.IsSymplectic.isLagrangianMap_symPowerForm_ofFnNodup_map`: the torus of a
  family of disjoint smooth immersed circles is Lagrangian for it when `σ` is symplectic.

## References

* T. Perutz, *Hamiltonian handleslides for Heegaard Floer homology*, Proceedings of Gökova
  Geometry-Topology Conference 2007, [arXiv:0801.0564](https://arxiv.org/abs/0801.0564), §1
  (symplectic forms on `Sym^g(Σ)` agreeing with the product form near the Heegaard tori, for
  which the tori are Lagrangian).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.3 (the tori `T_α` and `T_β` in
  `Sym^g(Σ)`).
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [T2Space α] {n : ℕ}

/-! ### Permutations of the tuples of distinct points -/

/-- A permutation of the factors, acting on the tuples of distinct points. -/
private def permTuple (e : Equiv.Perm (Fin n)) (p : injectiveTupleOpens α n) :
    injectiveTupleOpens α n :=
  ⟨(p : Fin n → α) ∘ e,
    mem_injectiveTupleOpens.2 ((mem_injectiveTupleOpens.1 p.property).comp e.injective)⟩

variable [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α]

-- The symmetric power is charted by its elementary-symmetric charts throughout this file.
attribute [local instance] symChartedSpace isManifold_symChartedSpace_real

/-- A complex curve is a smooth real surface (`IsManifold.restrictScalars_of_ne_zero`). -/
local instance : IsManifold 𝓘(ℝ, ℂ) ∞ α := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›

omit [IsManifold 𝓘(ℂ) 1 α] in
/-- The permutations of the factors act smoothly on the tuples of distinct points. -/
private theorem contMDiff_permTuple (e : Equiv.Perm (Fin n)) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) ∞ (permTuple (α := α) e) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 <|
    (contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply).comp contMDiff_subtypeVal

/-! ### The induced form on the reduced symmetric power -/

namespace SmoothTwoForm

/-- The restriction of the product form `σ ⊕ ⋯ ⊕ σ` to the tuples of distinct points is the
pullback of a two-form on the reduced symmetric power: it is invariant under the permutations of
the factors, which are transitive on the fibres of `ofFnNodup`. -/
private theorem exists_mpullback_ofFnNodup_eq (σ : SmoothTwoForm 𝓘(ℝ, ℂ) α) (n : ℕ) :
    ∃ β : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (nodupSymOpens α n),
      SmoothForm.mpullback ofFnNodup contMDiff_ofFnNodup β =
        SmoothForm.mpullback Subtype.val contMDiff_subtypeVal (pi fun _ : Fin n ↦ σ) := by
  refine (isLocalDiffeomorph_ofFnNodup.exists_smoothForm_mpullback_eq_iff surjective_ofFnNodup
    contMDiff_permTuple (fun e ↦ funext fun p ↦ ?_) (fun p q h ↦ ?_)).2 fun e ↦ ?_
  · exact (ofFnNodup_eq_ofFnNodup_iff.2 ⟨e, rfl⟩).symm
  · obtain ⟨e, he⟩ := ofFnNodup_eq_ofFnNodup_iff.1 h
    exact Or.inr ⟨e, Subtype.ext he⟩
  · -- On the ambient tuples, the permutation pulls the product form back to itself.
    rw [SmoothForm.mpullback_mpullback_of_comp_eq (contMDiff_permTuple e) contMDiff_subtypeVal
      contMDiff_subtypeVal (contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply) rfl,
      mpullback_precomp_pi (e : Fin n ≃ Fin n) fun _ ↦ σ]

/-- The two-form on the reduced symmetric power `nodupSymOpens α n` induced by a two-form `σ` on
`α`: the unique form pulling back along `ofFnNodup` to the restriction of the product form
`σ ⊕ ⋯ ⊕ σ` to the tuples of distinct points
(`TauCeti.SmoothTwoForm.mpullback_ofFnNodup_symPowerForm`). -/
def symPowerForm (σ : SmoothTwoForm 𝓘(ℝ, ℂ) α) (n : ℕ) :
    SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (nodupSymOpens α n) :=
  (exists_mpullback_ofFnNodup_eq σ n).choose

/-- `σ.symPowerForm n` pulls back along the quotient map to the restriction of the product form
`σ ⊕ ⋯ ⊕ σ` to the tuples of distinct points. -/
theorem mpullback_ofFnNodup_symPowerForm (σ : SmoothTwoForm 𝓘(ℝ, ℂ) α) (n : ℕ) :
    SmoothForm.mpullback ofFnNodup contMDiff_ofFnNodup (σ.symPowerForm n) =
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal (pi fun _ : Fin n ↦ σ) :=
  (exists_mpullback_ofFnNodup_eq σ n).choose_spec

/-- `σ.symPowerForm n` pairs the images under the quotient map of two tangent vectors `v`, `w` of
`αⁿ`, at a tuple of distinct points, to the sum `∑ₖ σ(vₖ, wₖ)` of the pairings of their
components. -/
theorem eval₂_symPowerForm_mfderiv_ofFnNodup (σ : SmoothTwoForm 𝓘(ℝ, ℂ) α)
    (p : injectiveTupleOpens α n) (v w : Fin n → ℂ) :
    (σ.symPowerForm n).eval₂ (ofFnNodup p)
      (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p v)
      (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p w) =
        ∑ k, σ.eval₂ ((p : Fin n → α) k) (v k) (w k) := by
  have e := SmoothForm.eval₂_mpullback ofFnNodup contMDiff_ofFnNodup (σ.symPowerForm n) p v w
  rw [mpullback_ofFnNodup_symPowerForm] at e
  -- On the open set of injective tuples, the restricted product form is the product form.
  exact e.symm.trans <| (eval₂_mpullback_subtype_val p v w).trans
    (eval₂_pi (fun _ : Fin n ↦ σ) (p : Fin n → α) v w)

/-- **Uniqueness of the induced form.** A two-form on the reduced symmetric power is
`σ.symPowerForm n` exactly when it pulls back along the quotient map to the restriction of the
product form `σ ⊕ ⋯ ⊕ σ`. -/
theorem eq_symPowerForm_iff {σ : SmoothTwoForm 𝓘(ℝ, ℂ) α}
    {β : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (nodupSymOpens α n)} :
    β = σ.symPowerForm n ↔ SmoothForm.mpullback ofFnNodup contMDiff_ofFnNodup β =
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal (pi fun _ : Fin n ↦ σ) := by
  refine ⟨fun h ↦ h ▸ mpullback_ofFnNodup_symPowerForm σ n, fun h ↦ Subtype.ext ?_⟩
  refine isLocalDiffeomorph_ofFnNodup.mpullback_injective (by simp) surjective_ofFnNodup ?_
  rw [← SmoothForm.coe_mpullback _ contMDiff_ofFnNodup,
    ← SmoothForm.coe_mpullback _ contMDiff_ofFnNodup, h, mpullback_ofFnNodup_symPowerForm]

/-- **The induced form is symplectic.** If `σ` is a symplectic form on the surface `α`, then the
form it induces on the reduced symmetric power is symplectic. -/
theorem IsSymplectic.symPowerForm {σ : SmoothTwoForm 𝓘(ℝ, ℂ) α} (hσ : σ.IsSymplectic) (n : ℕ) :
    (σ.symPowerForm n).IsSymplectic := by
  rw [← isLocalDiffeomorph_ofFnNodup.isSymplectic_mpullback_iff surjective_ofFnNodup,
    mpullback_ofFnNodup_symPowerForm]
  exact (IsSymplectic.pi fun _ ↦ hσ).mpullback_subtype_val _

/-! ### Lagrangian Heegaard tori -/

variable {p : ℝ} [Fact (0 < p)] {γ : Fin n → AddCircle p → α}

/-- **The Heegaard tori are Lagrangian for the induced form.** Let `σ` be a symplectic form on
the complex curve `α`, and let `γ₁, …, γₙ : S¹ → α` be smooth immersed circles with pairwise
disjoint images, such as the attaching circles of a Heegaard diagram. Then the torus
`(θᵢ)ᵢ ↦ {γ₁(θ₁), …, γₙ(θₙ)}`, which lies in the reduced symmetric power, is a Lagrangian map for
the form `σ.symPowerForm n` induced there by the product form. -/
theorem IsSymplectic.isLagrangianMap_symPowerForm_ofFnNodup_map {σ : SmoothTwoForm 𝓘(ℝ, ℂ) α}
    (hσ : σ.IsSymplectic) (hγ : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hγ' : ∀ i y, Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ i) y))
    (hdisj : Pairwise (onFun Disjoint fun i ↦ range (γ i))) :
    (hσ.symPowerForm n).isNondegenerate.IsLagrangianMap
      (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ))
      fun x ↦ ofFnNodup ⟨fun i ↦ γ i (x i),
        mem_injectiveTupleOpens.2 (hdisj.injective_apply_of_disjoint_range x)⟩ := by
  -- The torus factors through the product of the circles in the tuples of distinct points.
  set Γ : (Fin n → AddCircle p) → injectiveTupleOpens α n :=
    fun x ↦ ⟨fun i ↦ γ i (x i),
        mem_injectiveTupleOpens.2 (hdisj.injective_apply_of_disjoint_range x)⟩
  -- The torus is `ofFnNodup ∘ Γ`, by the definition of `Γ`.
  change (hσ.symPowerForm n).isNondegenerate.IsLagrangianMap _ (ofFnNodup ∘ Γ)
  have hΓval : Subtype.val ∘ Γ = Pi.map γ := rfl
  have hΓ : ContMDiff (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) ∞ Γ :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (hΓval ▸ ContMDiff.piMap hγ)
  have hT := contMDiff_ofFnNodup.comp hΓ
  refine IsNondegenerate.IsIsotropicMap.isLagrangianMap_of_finrank ?_ (fun x ↦ ?_) ?_
  · -- The form pulls back to the product of the restrictions of `σ` to the circles, which vanish.
    refine (IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hT).2 ?_
    rw [← SmoothForm.mpullback_mpullback Γ ofFnNodup hΓ contMDiff_ofFnNodup,
      mpullback_ofFnNodup_symPowerForm, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ (ContMDiff.piMap hγ) hΓval, mpullback_piMap_pi hγ]
    convert pi_zero with i
    exact SmoothForm.eq_zero_of_finrank_lt (by simp) _
  · -- The quotient map has bijective differentials and the product of the circles is immersed.
    have hprod := injective_mfderiv_piMap (fun i ↦ (hγ i (x i)).mdifferentiableAt (by simp))
      fun i ↦ hγ' i (x i)
    -- The differential of `Γ` is that of `Pi.map γ = Subtype.val ∘ Γ`.
    have hΓinj : Injective (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) Γ x) := fun v w hvw ↦ hprod <| by
      rw [← hΓval, Manifold.mfderiv_subtype_val_comp_apply,
        Manifold.mfderiv_subtype_val_comp_apply, hvw]
    rw [mfderiv_comp x (contMDiff_ofFnNodup _ |>.mdifferentiableAt (by simp))
      ((hΓ x).mdifferentiableAt (by simp))]
    exact (isLocalDiffeomorph_ofFnNodup.isInvertible_mfderiv (by simp) (Γ x)).injective.comp
      hΓinj
  · simp [Module.finrank_pi_fintype, mul_comm]

end SmoothTwoForm

end TauCeti
