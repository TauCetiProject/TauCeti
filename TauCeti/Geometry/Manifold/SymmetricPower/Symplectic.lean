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
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Geometry.Symplectic.Manifold.Quotient
import TauCeti.Topology.Constructions.Pi
import TauCeti.Topology.Sym.Incidence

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
manifolds (`TauCeti.isLocalDiffeomorph_ofFnNodup`), and two tuples have the same image exactly
when they differ by a permutation. The product form, restricted to `injectiveTupleOpens α n`, is
therefore the pullback of exactly one two-form `σ.symPowerForm n` on `nodupSymOpens α n`
(`TauCeti.SmoothTwoForm.mpullback_ofFnNodup_symPowerForm`,
`TauCeti.SmoothTwoForm.eq_symPowerForm_iff`), which is symplectic when `σ` is
(`TauCeti.SmoothTwoForm.IsSymplectic.symPowerForm`).

Let `γ₁, …, γₙ : S¹ → α` be smooth immersed circles with pairwise disjoint images, such as the
attaching circles `α₁, …, α_g` of a Heegaard diagram. The torus
`T_α = {(θᵢ)ᵢ ↦ {γ₁(θ₁), …, γₙ(θₙ)}}` lies in `nodupSymOpens α n`, and it is Lagrangian for
`σ.symPowerForm n` whenever `σ` is symplectic
(`TauCeti.SmoothTwoForm.IsSymplectic.isLagrangianMap_symPowerForm_ofFn_map`): it is the image of
the product of the circles, on which the product form restricts to the sum of the restrictions of
`σ` to the circles, and a two-form on a circle vanishes. So near the Heegaard tori the symmetric
power carries a symplectic form for which both tori are Lagrangian, the product form with which
Perutz's global symplectic forms on `Sym^g(Σ)` are required to agree near the tori.

## Main definitions

* `TauCeti.injectiveTupleOpens α n`: the open set of tuples of pairwise distinct points of `α`.
* `TauCeti.nodupSymOpens α n`: the open set of unordered tuples without repeated points.
* `TauCeti.ofFnNodup`: the quotient map between them.
* `TauCeti.SmoothTwoForm.symPowerForm σ n`: the two-form on `nodupSymOpens α n` induced by the
  product form of `σ`.

## Main results

* `TauCeti.isLocalDiffeomorph_ofFnNodup`: the quotient map from tuples of distinct points to
  reduced unordered tuples is a smooth local diffeomorphism of the underlying real manifolds.
* `TauCeti.SmoothTwoForm.mpullback_ofFnNodup_symPowerForm`,
  `TauCeti.SmoothTwoForm.eq_symPowerForm_iff`: `σ.symPowerForm n` is the unique form pulling back
  to the product form.
* `TauCeti.SmoothTwoForm.IsSymplectic.symPowerForm`: it is symplectic when `σ` is.
* `TauCeti.SmoothTwoForm.IsSymplectic.isLagrangianMap_symPowerForm_ofFn_map`: the torus of a
  family of disjoint immersed circles is Lagrangian for it.

## References

* T. Perutz, *Hamiltonian handleslides for Heegaard Floer homology*, Proceedings of Gökova
  Geometry-Topology Conference 2007, [arXiv:0801.0564](https://arxiv.org/abs/0801.0564), §1
  (symplectic forms on `Sym^g(Σ)` agreeing with the product form near the Heegaard tori, for
  which the tori are Lagrangian).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.2 (the tori `T_α` and `T_β` in
  `Sym^g(Σ)`).
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [T2Space α] {n : ℕ}

/-! ### The open sets of distinct points and the quotient map between them -/

variable (α n) in
/-- The open set of tuples `(z₁, …, zₙ)` of pairwise distinct points of `α`. -/
def injectiveTupleOpens : Opens (Fin n → α) :=
  ⟨{p | Injective p}, isOpen_setOf_injective⟩

/-- A tuple lies in `injectiveTupleOpens α n` exactly when its points are pairwise distinct. -/
@[simp]
theorem mem_injectiveTupleOpens {p : Fin n → α} : p ∈ injectiveTupleOpens α n ↔ Injective p :=
  Iff.rfl

variable (α n) in
/-- The open set of unordered tuples `{z₁, …, zₙ}` of `α` without repeated points: the complement
of the diagonals in the symmetric power. -/
def nodupSymOpens : Opens (Sym α n) :=
  ⟨{s | (s : Multiset α).Nodup}, Sym.isOpen_setOf_nodup⟩

/-- An unordered tuple lies in `nodupSymOpens α n` exactly when it has no repeated points. -/
@[simp]
theorem mem_nodupSymOpens {s : Sym α n} : s ∈ nodupSymOpens α n ↔ (s : Multiset α).Nodup :=
  Iff.rfl

/-- The quotient map `(z₁, …, zₙ) ↦ {z₁, …, zₙ}` from tuples of pairwise distinct points to
unordered tuples without repeated points. -/
def ofFnNodup (p : injectiveTupleOpens α n) : nodupSymOpens α n :=
  ⟨Sym.ofFn p, Sym.nodup_coe_ofFn_iff.2 p.property⟩

/-- The quotient map `ofFnNodup` forgets the order of the points. -/
@[simp]
theorem coe_ofFnNodup (p : injectiveTupleOpens α n) : (ofFnNodup p : Sym α n) = Sym.ofFn p :=
  (rfl)

/-- Every unordered tuple without repeated points is the image of a tuple of distinct points. -/
theorem surjective_ofFnNodup : Surjective (ofFnNodup (α := α) (n := n)) := by
  rintro ⟨s, hs⟩
  obtain ⟨p, rfl⟩ := Sym.ofFn_surjective s
  exact ⟨⟨p, Sym.nodup_coe_ofFn_iff.1 hs⟩, rfl⟩

/-- Two tuples of distinct points have the same image under `ofFnNodup` exactly when they differ
by a permutation of the factors. -/
theorem ofFnNodup_eq_ofFnNodup_iff {p q : injectiveTupleOpens α n} :
    ofFnNodup p = ofFnNodup q ↔ ∃ e : Equiv.Perm (Fin n), (p : Fin n → α) ∘ e = q := by
  rw [← Sym.ofFn_eq_ofFn_iff, ← coe_ofFnNodup, ← coe_ofFnNodup, Subtype.coe_inj]

/-- A permutation of the factors, acting on the tuples of distinct points. -/
private def permTuple (e : Equiv.Perm (Fin n)) (p : injectiveTupleOpens α n) :
    injectiveTupleOpens α n :=
  ⟨(p : Fin n → α) ∘ e, p.property.comp e.injective⟩

/-! ### Smoothness of the quotient map -/

variable [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α]

-- The symmetric power is charted by its elementary-symmetric charts throughout this file.
attribute [local instance] symChartedSpace

/-- A complex curve is a smooth real surface. -/
local instance : IsManifold 𝓘(ℝ, ℂ) ∞ α := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›

/-- The symmetric power of a complex curve is a smooth real manifold. -/
local instance : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ (Sym α n) :=
  IsManifold.restrictScalars_of_ne_zero ∞ (by simp) isManifold_symChartedSpace

/-- The quotient map `Sym.ofFn` is smooth, for the underlying real manifolds, on the tuples of
distinct points. -/
private theorem contMDiffOn_ofFn_real :
    ContMDiffOn (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
      (Sym.ofFn : (Fin n → α) → Sym α n) {p | Injective p} :=
  by simpa only [ModelWithCorners.restrictScalars_pi, modelWithCornersSelf_restrictScalars] using
    (Sym.contMDiffOn_ofFn (α := α) (n := n) ∞).restrictScalars ℝ

/-- The real differential of `Sym.ofFn` at a tuple of distinct points is bijective: it is the
complex differential, which is bijective, read over `ℝ`. -/
private theorem bijective_mfderiv_ofFn_real {p : Fin n → α} (hp : Injective p) :
    Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ)
      (Sym.ofFn : (Fin n → α) → Sym α n) p) := by
  have hd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ)
      (Sym.ofFn : (Fin n → α) → Sym α n) p :=
    (Sym.contMDiffAt_ofFn hp 1).mdifferentiableAt one_ne_zero
  -- The real models are the scalar restrictions of the complex ones.
  have hI : (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) =
      (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)).restrictScalars ℝ := by simp
  have hJ : 𝓘(ℝ, Fin n → ℂ) = 𝓘(ℂ, Fin n → ℂ).restrictScalars ℝ := by simp
  rw [hI, hJ, hd.mfderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalarsTangent]
  exact Sym.bijective_mfderiv_ofFn hp

/-- The quotient map `ofFnNodup` is smooth for the underlying real manifolds. -/
theorem contMDiff_ofFnNodup :
    ContMDiff (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
      (ofFnNodup (α := α) (n := n)) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 <|
    contMDiffOn_ofFn_real.comp_contMDiff contMDiff_subtypeVal fun p ↦ p.property

/-- The real differential of `ofFnNodup` is bijective at every point. -/
private theorem bijective_mfderiv_ofFnNodup (p : injectiveTupleOpens α n) :
    Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ)
      (ofFnNodup (α := α) (n := n)) p) := by
  have hf := (contMDiff_ofFnNodup (α := α) (n := n) p).mdifferentiableAt (by simp)
  have hofFn := ((contMDiffOn_ofFn_real (α := α) (n := n)).contMDiffAt
    ((injectiveTupleOpens α n).isOpen.mem_nhds p.property)).mdifferentiableAt (by simp)
  have hV := (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin n → ℂ)) (n := ∞)
    (U := nodupSymOpens α n)).mdifferentiable (by simp) (ofFnNodup p)
  have hU := (contMDiff_subtypeVal (I := ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) (n := ∞)
    (U := injectiveTupleOpens α n)).mdifferentiable (by simp) p
  -- Both sides of `Subtype.val ∘ ofFnNodup = Sym.ofFn ∘ Subtype.val` have the same derivative.
  have h₁ := mfderiv_comp p hV hf
  have hcomp : (Subtype.val ∘ ofFnNodup : injectiveTupleOpens α n → Sym α n) =
      Sym.ofFn ∘ Subtype.val := rfl
  rw [hcomp] at h₁
  have h := congrArg DFunLike.coe (h₁.symm.trans (mfderiv_comp p hofFn hU))
  have hb := (bijective_mfderiv_ofFn_real p.property).comp (bijective_mfderiv_subtype_val p)
  rw [← ContinuousLinearMap.coe_comp, ← h] at hb
  exact ((bijective_mfderiv_subtype_val (ofFnNodup p)).of_comp_iff' _).1 hb

/-- **The quotient map onto the reduced symmetric power is a local diffeomorphism.** The map
`(z₁, …, zₙ) ↦ {z₁, …, zₙ}` from tuples of pairwise distinct points of a Hausdorff complex curve
to unordered tuples without repeated points is a smooth local diffeomorphism of the underlying real
manifolds. -/
theorem isLocalDiffeomorph_ofFnNodup :
    IsLocalDiffeomorph (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
      (ofFnNodup (α := α) (n := n)) := fun p ↦
  isLocalDiffeomorphAt_of_mfderiv_eq contMDiff_ofFnNodup.contMDiffOn isOpen_univ (mem_univ p)
    (BoundarylessManifold.isInteriorPoint) (by simp)
    (e := (LinearEquiv.ofBijective _ (bijective_mfderiv_ofFnNodup p)).toContinuousLinearEquiv)
    (by ext; simp)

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
theorem IsSymplectic.isLagrangianMap_symPowerForm_ofFn_map {σ : SmoothTwoForm 𝓘(ℝ, ℂ) α}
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
    have hval := (contMDiff_subtypeVal (I := ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ))
      (n := ∞) (U := injectiveTupleOpens α n)).mdifferentiable (by simp) (Γ x)
    have hΓx := (hΓ x).mdifferentiableAt (by simp)
    have hprod := injective_mfderiv_piMap (fun i ↦ (hγ i (x i)).mdifferentiableAt (by simp))
      fun i ↦ hγ' i (x i)
    rw [← hΓval, mfderiv_comp x hval hΓx, ContinuousLinearMap.coe_comp] at hprod
    rw [mfderiv_comp x (contMDiff_ofFnNodup _ |>.mdifferentiableAt (by simp)) hΓx]
    exact (isLocalDiffeomorph_ofFnNodup.isInvertible_mfderiv (by simp) (Γ x)).injective.comp
      hprod.of_comp
  · simp [Module.finrank_pi_fintype, mul_comm]

end SmoothTwoForm

end TauCeti
