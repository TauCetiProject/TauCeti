/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.Symplectic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# Nearly symmetric almost complex structures on the symmetric power

Let `α` be a Hausdorff complex curve, such as a Riemann surface `Σ`, and let `σ` be a two-form on
`α` taming its complex structure `j`, such as an area form of `Σ` compatible with its orientation.
Away from the diagonals the product form `σ ⊕ ⋯ ⊕ σ` on `αⁿ` descends to a two-form
`σ.symPowerForm n` on the unordered tuples without repeated points, `nodupSymOpens α n`
(`TauCeti.SmoothTwoForm.symPowerForm`, in
`TauCeti/Geometry/Manifold/SymmetricPower/Symplectic.lean`). The symmetric power `Sym α n` is a
complex manifold, whose complex structure is written `Symⁿ(j)` below.

**Taming.** `σ.symPowerForm n` tames `Symⁿ(j)` on `nodupSymOpens α n`
(`TauCeti.SmoothTwoForm.Tames.symPowerForm`). The quotient map `ofFnNodup` from the tuples of
distinct points is a local diffeomorphism and holomorphic, so its real differential is bijective
and complex linear. A nonzero tangent vector `v` of the reduced symmetric power therefore lifts to a
nonzero tangent vector `w = (w₁, …, wₙ)` of `αⁿ`, with `i v` lifting to `i w`, and the form pairs
`v` with `i v` to the pairing of `w` with `i w` by the product form, `∑ₖ σ(wₖ, i wₖ) > 0`.

**Near symmetry.** Ozsváth and Szabó count holomorphic discs in `Sym^g(Σ)` for almost complex
structures `J` that agree with `Sym^g(j)` on an open neighbourhood `V` of the diagonal and of the
divisors `{z} × Sym^{g-1}(Σ)` of the basepoints, and that are tamed by the form induced by the
product form on the complement of `V`, where that form is defined. Such a `J` is
`(j, σ, V)`-nearly symmetric. Here `TauCeti.SmoothAlmostComplexStructure.IsNearlySymmetric J σ V`
records the two conditions on `J` for an arbitrary set `V`. The conditions on `V` itself (open,
containing the diagonal `(nodupSymOpens α n)ᶜ` and the basepoint divisors
`Sym.basepointDivisor z`) are separate hypotheses, for the results that use them.

* `Symⁿ(j)` is nearly symmetric for every `V`
  (`TauCeti.SmoothAlmostComplexStructure.isNearlySymmetric_ofComplexManifold`), by the taming
  above. So nearly symmetric structures exist.
* A nearly symmetric structure is tamed by `σ.symPowerForm n` on all of `nodupSymOpens α n`, inside
  `V` as well (`TauCeti.SmoothAlmostComplexStructure.IsNearlySymmetric.tames_symPowerForm`), and
  this together with the agreement on `V` characterizes it
  (`TauCeti.SmoothAlmostComplexStructure.isNearlySymmetric_iff`). Hence shrinking `V` keeps a
  structure nearly symmetric (`TauCeti.SmoothAlmostComplexStructure.IsNearlySymmetric.mono`).
* At a point of a complex manifold sent into `V`, a map to `Sym α n` is pseudoholomorphic for a
  nearly symmetric structure exactly when it is holomorphic there
  (`TauCeti.SmoothAlmostComplexStructure.IsNearlySymmetric.isPseudoholomorphicAt_iff`). When `V` is
  an open neighbourhood of the basepoint divisors, curves for a nearly symmetric structure are
  therefore holomorphic near the points where they meet these divisors.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (nearly symmetric almost complex
  structures on `Sym^g(Σ)`).
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {α : Type*} [TopologicalSpace α] [T2Space α] {n : ℕ}
  [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α]

attribute [local instance] symChartedSpace isManifold_symChartedSpace_real

local instance : IsManifold 𝓘(ℝ, ℂ) ∞ α := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›

local instance : IsManifold 𝓘(ℂ) ∞ α := IsManifold.of_ne_zero ∞ one_ne_zero ‹_›

local instance : IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ (Sym α n) :=
  IsManifold.of_ne_zero ∞ (by simp) isManifold_symChartedSpace

/-- The real differential of `ofFnNodup` is complex linear: it intertwines multiplication by `i`
on the product coordinates with the complex structure of the symmetric power. -/
private theorem ofComplexManifold_mfderiv_ofFnNodup (p : injectiveTupleOpens α n)
    (w : Fin n → ℂ) :
    ofComplexManifold (Fin n → ℂ) (Sym α n) (ofFnNodup p : Sym α n)
        (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p w) =
      mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p
        (Complex.I • w) := by
  have hd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ)
      (Sym.ofFn : (Fin n → α) → Sym α n) (p : Fin n → α) :=
    (Sym.contMDiff_ofFn 1 _).mdifferentiableAt one_ne_zero
  -- The real differential of the holomorphic map `Sym.ofFn` is its complex differential.
  have hreal (v : Fin n → ℂ) :
      mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p v =
        mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ)
          (Sym.ofFn : (Fin n → α) → Sym α n) p v := by
    have hI : (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) =
        (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)).restrictScalars ℝ := by simp
    have hJ : 𝓘(ℝ, Fin n → ℂ) = 𝓘(ℂ, Fin n → ℂ).restrictScalars ℝ := by simp
    refine (mfderiv_ofFnNodup_apply p v).trans ?_
    rw [hI, hJ, hd.mfderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalarsTangent]
  refine (ofComplexManifold_apply (E := Fin n → ℂ) (M := Sym α n) _ _).trans ?_
  rw [hreal, hreal]
  exact (map_smul (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ)
    (Sym.ofFn : (Fin n → α) → Sym α n) p) Complex.I w).symm

/-- **The complex structure of the symmetric power is tamed by the induced product form.** If a
two-form `σ` on the complex curve `α` tames its complex structure, then on the unordered tuples
without repeated points the form `σ.symPowerForm n` induced by the product form `σ ⊕ ⋯ ⊕ σ` tames
the complex structure of `Sym α n`. -/
theorem SmoothTwoForm.Tames.symPowerForm {σ : SmoothTwoForm 𝓘(ℝ, ℂ) α}
    (hσ : σ.Tames (ofComplexManifold ℂ α)) (n : ℕ) :
    (σ.symPowerForm n).Tames
      ((ofComplexManifold (Fin n → ℂ) (Sym α n)).restrictOpen (nodupSymOpens α n)) := by
  refine SmoothTwoForm.tames_iff.2 fun x v hv ↦ ?_
  -- Lift the point and the tangent vector along the quotient map, a local diffeomorphism.
  obtain ⟨p, rfl⟩ := surjective_ofFnNodup x
  obtain ⟨w, rfl⟩ : ∃ w : Fin n → ℂ, mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin n → ℂ) ofFnNodup p w = v :=
    (isLocalDiffeomorph_ofFnNodup.isInvertible_mfderiv (by simp) p).surjective v
  have hw : w ≠ 0 := by
    rintro rfl
    exact hv (map_zero _)
  have hJ : (ofComplexManifold (Fin n → ℂ) (Sym α n)).restrictOpen (nodupSymOpens α n)
      (ofFnNodup p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p w) =
      mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p
        (Complex.I • w) := by
    rw [restrictOpen_apply, Manifold.tangentSpaceOpenEquiv_apply,
      Manifold.tangentSpaceOpenEquiv_symm_apply]
    exact ofComplexManifold_mfderiv_ofFnNodup p w
  -- Upstairs the form is the product form, which pairs `w` and `i w` to `∑ i, σ(wᵢ, i wᵢ)`.
  have e := SmoothForm.eval₂_mpullback ofFnNodup contMDiff_ofFnNodup (σ.symPowerForm n) p w
    (Complex.I • w)
  rw [mpullback_ofFnNodup_symPowerForm] at e
  rw [hJ]
  refine lt_of_lt_of_eq ?_ (((SmoothTwoForm.eval₂_mpullback_subtype_val
    (σ := SmoothTwoForm.pi fun _ : Fin n ↦ σ) p w (Complex.I • w)).trans
    (SmoothTwoForm.eval₂_pi (fun _ : Fin n ↦ σ) (p : Fin n → α) w (Complex.I • w))).symm.trans e)
  -- Every summand is nonnegative, and the one at a nonzero component of `w` is positive.
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · simpa using hσ.eval₂_nonneg (p.val j) (w j)
  · simpa using SmoothTwoForm.tames_iff.1 hσ (p.val i) (w i) hi

namespace SmoothAlmostComplexStructure

/-- An almost complex structure `J` on the symmetric power `Sym α n` is *nearly symmetric* for a
two-form `σ` on `α` and a set `V ⊆ Sym α n` when it is the complex structure of `Sym α n` on `V`
and, at the points without repeated entries outside `V`, the form `σ.symPowerForm n` induced by
the product form is positive on every complex line `(v, J v)`. -/
structure IsNearlySymmetric (J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin n → ℂ) (Sym α n))
    (σ : SmoothTwoForm 𝓘(ℝ, ℂ) α) (V : Set (Sym α n)) : Prop where
  /-- On `V`, the structure is the complex structure of the symmetric power. -/
  toEndomorphism_eq : ∀ x ∈ V,
    J.toEndomorphism x = (ofComplexManifold (Fin n → ℂ) (Sym α n)).toEndomorphism x
  /-- Off `V`, the induced product form tames the structure. -/
  eval₂_symPowerForm_pos : ∀ x : nodupSymOpens α n, (x : Sym α n) ∉ V →
    ∀ v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x, v ≠ 0 →
      0 < (σ.symPowerForm n).eval₂ x v (J.restrictOpen (nodupSymOpens α n) x v)

variable {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin n → ℂ) (Sym α n)}
  {σ : SmoothTwoForm 𝓘(ℝ, ℂ) α} {V W : Set (Sym α n)}

/-- On `V`, a nearly symmetric structure is multiplication by `i`. -/
theorem IsNearlySymmetric.apply_eq (hJ : J.IsNearlySymmetric σ V) {x : Sym α n} (hx : x ∈ V)
    (v : Fin n → ℂ) : J x v = Complex.I • v :=
  (congrArg (fun A ↦ A v) (hJ.toEndomorphism_eq x hx)).trans
    (ofComplexManifold_apply (E := Fin n → ℂ) (M := Sym α n) x v)

/-- **Pseudoholomorphic maps are holomorphic in `V`.** At a point of a complex manifold sent into
`V`, a map to the symmetric power is pseudoholomorphic for a nearly symmetric structure exactly
when it is holomorphic there. -/
theorem IsNearlySymmetric.isPseudoholomorphicAt_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (hJ : J.IsNearlySymmetric σ V) {u : M → Sym α n} {x : M}
    (hx : u x ∈ V) :
    IsPseudoholomorphicAt (ofComplexManifold E M) J u x ↔
      MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) u x := by
  rw [← isPseudoholomorphicAt_ofComplexManifold_iff, isPseudoholomorphicAt_iff_mfderiv,
    isPseudoholomorphicAt_iff_mfderiv]
  simp only [hJ.toEndomorphism_eq (u x) hx]

variable (hσ : σ.Tames (ofComplexManifold ℂ α))
include hσ

/-- **A nearly symmetric structure is tamed by the induced product form.** If `σ` tames the
complex structure of `α`, then every structure nearly symmetric for `σ` is tamed by
`σ.symPowerForm n` on the whole set of points without repeated entries, inside `V` as well. -/
theorem IsNearlySymmetric.tames_symPowerForm (hJ : J.IsNearlySymmetric σ V) :
    (σ.symPowerForm n).Tames (J.restrictOpen (nodupSymOpens α n)) := by
  refine SmoothTwoForm.tames_iff.2 fun x v hv ↦ ?_
  by_cases hx : (x : Sym α n) ∈ V
  · have h : J.restrictOpen (nodupSymOpens α n) x v =
        (ofComplexManifold (Fin n → ℂ) (Sym α n)).restrictOpen (nodupSymOpens α n) x v := by
      simp only [restrictOpen_apply, hJ.toEndomorphism_eq x hx]
    rw [h]
    exact SmoothTwoForm.tames_iff.1 (hσ.symPowerForm n) x v hv
  · exact hJ.eval₂_symPowerForm_pos x hx v hv

/-- **The complex structure of the symmetric power is nearly symmetric.** If `σ` tames the complex
structure of `α`, then the complex structure of `Sym α n` is nearly symmetric for `σ` and every
set `V`. -/
theorem isNearlySymmetric_ofComplexManifold (V : Set (Sym α n)) :
    (ofComplexManifold (Fin n → ℂ) (Sym α n)).IsNearlySymmetric σ V where
  toEndomorphism_eq _ _ := rfl
  eval₂_symPowerForm_pos x _ v hv := SmoothTwoForm.tames_iff.1 (hσ.symPowerForm n) x v hv

/-- Given that `σ` tames the complex structure of `α`, a structure is nearly symmetric for `σ` and
`V` exactly when it is the complex structure of `Sym α n` on `V` and is tamed by
`σ.symPowerForm n` on the points without repeated entries. -/
theorem isNearlySymmetric_iff :
    J.IsNearlySymmetric σ V ↔
      (∀ x ∈ V, J.toEndomorphism x = (ofComplexManifold (Fin n → ℂ) (Sym α n)).toEndomorphism x) ∧
        (σ.symPowerForm n).Tames (J.restrictOpen (nodupSymOpens α n)) :=
  ⟨fun hJ ↦ ⟨hJ.toEndomorphism_eq, hJ.tames_symPowerForm hσ⟩,
    fun h ↦ ⟨h.1, fun x _ v hv ↦ SmoothTwoForm.tames_iff.1 h.2 x v hv⟩⟩

/-- Shrinking `V` preserves near symmetry, when `σ` tames the complex structure of `α`. -/
theorem IsNearlySymmetric.mono (hJ : J.IsNearlySymmetric σ V) (hWV : W ⊆ V) :
    J.IsNearlySymmetric σ W :=
  (isNearlySymmetric_iff hσ).2
    ⟨fun x hx ↦ hJ.toEndomorphism_eq x (hWV hx), hJ.tames_symPowerForm hσ⟩

end SmoothAlmostComplexStructure

end TauCeti
