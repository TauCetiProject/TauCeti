/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.SmoothSingular.Area
import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.CupProduct
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods
import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass
import TauCeti.GroupTheory.FiniteAbelian.IntegralDual

/-!
# Integrals of closed two-forms over Poincaré duals

Let `φ` be a closed two-form on a compact smooth manifold `M` that represents a class
`u ∈ H²(M; ℤ)`, that is, `⟨[φ], y⟩ = ⟨u, y⟩` for every `y ∈ H₂(M; ℤ)`. This file proves that for
**every** closed two-form `σ`, whether or not its periods are integers,

`⟨[φ ∧ σ], z⟩ = ⟨[σ], z ⌢ u⟩` for every `z ∈ H₄(M; ℤ)`

(`TauCeti.closedFormHomologyPeriod_wedge_eq_closedFormHomologyPeriod_singularCapLinearMap`). On a
closed connected oriented four-manifold `X` and `z = [X]`, where `[X] ⌢ u` is the Poincaré dual
`PD(u) ∈ H₂(X; ℤ)`, this is the formula

`∫_X φ ∧ σ = -∫_{PD(u)} σ`

(`TauCeti.integralTopForm_wedge_eq_neg_areaHom_secondPoincareDualEquiv`). The integral on the right
is `TauCeti.areaHom`. Periods of two-forms are minus integrals, so `φ` represents `u` when its
*integrals* are the values of `-u`, which accounts for the sign. For a symplectic form `σ` the right
side is minus the symplectic area of the class `PD(u)`, a real number that need not be rational.

**The proof.** When `σ` also represents an integral class `v`, both sides are `⟨u ⌣ v, z⟩`, by the
multiplicativity `TauCeti.closedFormHomologyPeriod_wedge_eq_singularCupPairing` and the adjunction
of the cup and cap products. Both sides are real linear in the period homomorphism of `σ`. Since
`M` is compact, `H₂(M; ℤ)` is finitely generated, so the integer-valued homomorphisms span the real
homomorphisms `H₂(M; ℤ) → ℝ`, and each of them is the evaluation of an integral class.

## Main results

* `TauCeti.closedFormHomologyPeriod_wedge_eq_closedFormHomologyPeriod_singularCapLinearMap`:
  `⟨[φ ∧ σ], z⟩ = ⟨[σ], z ⌢ u⟩`.
* `TauCeti.integralTopForm_wedge_eq_neg_areaHom_secondPoincareDualEquiv`:
  `∫_X φ ∧ σ = -∫_{PD(u)} σ`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §5 and §6.
* A. Hatcher, *Algebraic Topology*, Section 3.3.
-/

public section

open CategoryTheory MonoidalCategory Module AlgebraicTopology
open scoped ContDiff Manifold

namespace TauCeti

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the cup pairing and the cap product use the first.
attribute [local instance 1100] ModuleCat.instLinear

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

variable (I M) in
include I in
omit [FiniteDimensional ℝ E] in
/-- **Integral classes span the real periods.** On a compact manifold without boundary, the
evaluations of the classes of `H²(M; ℤ)` span the real homomorphisms `H₂(M; ℤ) → ℝ`. -/
private theorem span_range_singularKronecker_eq_top :
    Submodule.span ℝ (Set.range fun v : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) 2 ↦
      ((Int.castAddHom ℝ).comp ((TopCat.of M).singularKronecker ℤ 2 v).hom.toAddMonoidHom :
        ((singularChains ℤ).obj (TopCat.of M)).homology 2 →+ ℝ)) = ⊤ := by
  have : AddGroup.FG (((singularChains ℤ).obj (TopCat.of M)).homology 2) :=
    addGroup_fg_singularHomology_of_isManifold I 2
  obtain ⟨n, -, b, -, hb⟩ :=
    AddCommGroup.exists_basis_addMonoidHom ℝ (((singularChains ℤ).obj (TopCat.of M)).homology 2)
  refine eq_top_iff.2 (b.span_eq.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  -- An integer-valued homomorphism is the evaluation of an integral class.
  choose k hk using (hb (b i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  let g : ((singularChains ℤ).obj (TopCat.of M)).homology 2 →+ ℤ :=
    AddMonoidHom.mk' k fun x y ↦ by
      have := map_add (b i) x y
      rw [hk, hk, hk] at this
      exact_mod_cast this
  obtain ⟨v, hv⟩ := (TopCat.of M).singularKronecker_surjective (k := ℤ)
    (R := 𝟙_ (ModuleCat.{0} ℤ)) (M := 𝟙_ (ModuleCat.{0} ℤ)) 2
    (ModuleCat.ofHom (intLinearMapAddEquivAddMonoidHom.symm g))
  refine Submodule.subset_span ⟨v, AddMonoidHom.ext fun x ↦ ?_⟩
  refine (congrArg (fun f ↦ ((f.hom x : ℤ) : ℝ)) hv).trans (Eq.trans ?_ (hk x).symm)
  exact congrArg Int.cast (intLinearMapAddEquivAddMonoidHom_symm_apply_apply g x)

/-- **Periods over cap products.** Let `φ` be a closed two-form on a compact manifold `M` without
boundary that represents `u ∈ H²(M; ℤ)`: its period on every `y ∈ H₂(M; ℤ)` is `⟨u, y⟩`. Then for
every closed two-form `σ`, with arbitrary real periods, and every `z ∈ H₄(M; ℤ)`, the period of
`φ ∧ σ` on `z` is the period of `σ` on the cap product `z ⌢ u`. -/
theorem closedFormHomologyPeriod_wedge_eq_closedFormHomologyPeriod_singularCapLinearMap
    (φ σ : closedForms I M 2)
    (u : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2)
    (hφ : ∀ y : ((singularChains ℤ).obj (TopCat.of M)).homology 2, closedFormHomologyPeriod φ y =
      (((TopCat.of M).singularKronecker ℤ 2 u).hom y : ℤ))
    (z : ((singularChains ℤ).obj (TopCat.of M)).homology 4) :
    closedFormHomologyPeriod
        ⟨SmoothForm.wedge φ.val σ.val, SmoothForm.wedge_mem_closedForms φ.property σ.property⟩ z =
      closedFormHomologyPeriod σ
        ((TopCat.of M).singularCapLinearMap ℤ (p := 2) (q := 2) (n := 4) rfl z u) := by
  -- Both sides are linear in `σ`, through the linear map `L`.
  let w (σ : closedForms I M 2) : closedForms I M 4 :=
    ⟨SmoothForm.wedge φ.val σ.val, SmoothForm.wedge_mem_closedForms φ.property σ.property⟩
  let c : ((singularChains ℤ).obj (TopCat.of M)).homology 2 :=
    (TopCat.of M).singularCapLinearMap ℤ (p := 2) (q := 2) (n := 4) rfl z u
  have hadd (σ τ) : w (σ + τ) = w σ + w τ := Subtype.ext (by simp [w])
  have hsmul (a : ℝ) (σ) : w (a • σ) = a • w σ := Subtype.ext (by simp [w])
  -- Induct on the period homomorphism of `σ`, which lies in the span of the integral ones.
  suffices h : ∀ g : ((singularChains ℤ).obj (TopCat.of M)).homology 2 →+ ℝ,
      ∃ τ : closedForms I M 2, closedFormHomologyPeriod τ = g ∧
        closedFormHomologyPeriod (w τ) z = closedFormHomologyPeriod τ c by
    obtain ⟨τ, hτ, hτz⟩ := h (closedFormHomologyPeriod σ)
    rw [closedFormHomologyPeriod_wedge_congr rfl hτ.symm]
    exact hτz.trans (DFunLike.congr_fun hτ c)
  intro g
  induction (span_range_singularKronecker_eq_top I M).ge (Submodule.mem_top (x := g)) using
    Submodule.span_induction with
  | mem g hv =>
    obtain ⟨v, rfl⟩ := hv
    obtain ⟨τ, hτ⟩ := exists_closedFormHomologyPeriod_eq (I := I) ((Int.castAddHom ℝ).comp
      ((TopCat.of M).singularKronecker ℤ 2 v).hom.toAddMonoidHom)
    refine ⟨τ, hτ, ?_⟩
    rw [closedFormHomologyPeriod_wedge_eq_singularCupPairing φ τ u v hφ
      (fun y ↦ DFunLike.congr_fun hτ y), hτ]
    exact congrArg Int.cast
      ((TopCat.of M).singularCupPairing_eq_singularKronecker_singularCapLinearMap ℤ
        (n := 4) rfl z u v)
  | zero =>
    exact ⟨0, closedFormHomologyPeriod_zero, by
      rw [← zero_smul ℝ 0, hsmul, closedFormHomologyPeriod_smul, closedFormHomologyPeriod_smul]
      simp⟩
  | add g₁ g₂ _ _ h₁ h₂ =>
    obtain ⟨τ₁, rfl, h₁⟩ := h₁
    obtain ⟨τ₂, rfl, h₂⟩ := h₂
    exact ⟨τ₁ + τ₂, closedFormHomologyPeriod_add _ _, by
      rw [hadd, closedFormHomologyPeriod_add, closedFormHomologyPeriod_add, add_apply, add_apply,
        h₁, h₂]⟩
  | smul a g _ h =>
    obtain ⟨τ, rfl, h⟩ := h
    exact ⟨a • τ, closedFormHomologyPeriod_smul _ _, by
      rw [hsmul, closedFormHomologyPeriod_smul, closedFormHomologyPeriod_smul,
        AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, h]⟩

/-- **Integration over a Poincaré dual.** Let `X` be a closed connected four-manifold oriented by
`o`, and `φ` a closed two-form representing `u ∈ H²(X; ℤ)`: its period on every `y ∈ H₂(X; ℤ)` is
`⟨u, y⟩`. Then `∫_X φ ∧ σ = -∫_{PD(u)} σ` for every closed two-form `σ`, with arbitrary real
periods. The sign is there because periods of two-forms are minus integrals. -/
theorem integralTopForm_wedge_eq_neg_areaHom_secondPoincareDualEquiv [ConnectedSpace M]
    [ChartedSpace E M] (hE : finrank ℝ E = 3 + 1) (o : Manifold.Orientation I M (Fin 4))
    (φ σ : closedForms I M 2)
    (u : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2)
    (hφ : ∀ y : ((singularChains ℤ).obj (TopCat.of M)).homology 2, closedFormHomologyPeriod φ y =
      (((TopCat.of M).singularKronecker ℤ 2 u).hom y : ℤ)) :
    integralTopForm o (RoughForm.wedge (k := 2) (l := 2) φ.val.val σ.val.val) =
      -areaHom σ ((o.toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl u) := by
  rw [← SmoothForm.coe_wedge, areaHom_apply, neg_neg,
    HomologicalOrientation.uliftIntHomologyIso_hom_secondPoincareDualEquiv,
    HomologicalOrientation.poincareDualEquiv_apply]
  exact (closedFormHomologyPeriod_intFundamentalClass_eq_integralTopForm hE o
      ⟨SmoothForm.wedge φ.val σ.val, _⟩).symm.trans
    (closedFormHomologyPeriod_wedge_eq_closedFormHomologyPeriod_singularCapLinearMap φ σ u hφ _)

end TauCeti
