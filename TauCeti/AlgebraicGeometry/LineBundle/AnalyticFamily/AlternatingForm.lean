/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.Trivialization
public import TauCeti.Analysis.Complex.LatticeFactor.AlternatingForm
public import TauCeti.Geometry.Hodge.WeightOne.ComplexTorus
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Lattice
import TauCeti.Analysis.Complex.LatticeFactor.Invariant

/-!
# The alternating form of a line bundle on a uniformised group scheme

Let `A` be a group scheme over a ring `k` with an algebra structure on `ℂ`, let `e : V → A(ℂ)` be a
uniformisation of its complex points by a finite-dimensional complex vector space `V`, with kernel
the full lattice `L`, and let `M` be a line bundle on `A`. The pull-back of `M` to `V` has a
holomorphic trivialization, which transforms under translation by `l ∈ L` by a holomorphic factor of
automorphy `J l z = exp (2πi f l z)`. This file defines the integral form

`E l m = (f m (z + l) - f m z) - (f l (z + m) - f l z)`

on `L` attached to `M` (`TauCeti.SchemePointTopology.IsUniformization.lineBundleForm`). It does not
depend on the trivialization, it is alternating, and its real extension to `V` satisfies the first
Riemann relation `E (i v, i w) = E (v, w)`
(`TauCeti.SchemePointTopology.IsUniformization.realForm_lineBundleForm_I_smul`). No condition is
imposed on the line bundle. For an ample `M`, the form is moreover positive, so that it is a Riemann
form for `(L, V)`; positivity is not treated here.

For an abelian scheme over `Spec ℂ` with its chosen uniformisation the form is
`TauCeti.AlgebraicGeometry.AbelianScheme.lineBundleForm`, on the period lattice.

## Main definitions

* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm`: the integral form on the kernel of
  a uniformisation attached to a line bundle.
* `TauCeti.AlgebraicGeometry.AbelianScheme.lineBundleForm`: the form on the period lattice of a
  complex abelian scheme.

## Main results

* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_eq_alternatingForm`: the form is
  computed by the factor of automorphy of any holomorphic trivialization.
* `TauCeti.SchemePointTopology.IsUniformization.isAlt_lineBundleForm`: it is alternating.
* `TauCeti.SchemePointTopology.IsUniformization.realForm_lineBundleForm_I_smul`: its real extension
  is invariant under multiplication by `i`.
* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_eq_of_iso`: isomorphic line bundles
  have the same form.
* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_unit`: the form of the structure
  sheaf is zero.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§2.1, 4.1.
* D. Mumford, *Abelian Varieties*, §§1–3.
-/

public section

open AlgebraicGeometry CategoryTheory Complex Multiplicative
open TauCeti.AutomorphicBundles

namespace TauCeti.SchemePointTopology.IsUniformization

variable {k : Type} [CommRing k] [Algebra k ℂ] {A : Over (Spec (.of k))} [GrpObj A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {e : V →+ Additive (Points (R := ℂ) A.hom)} {L : Submodule ℤ V}

omit [FiniteDimensional ℂ V] in
private theorem isAnalyticFamilyAt_toMul (h : IsUniformization e) (z : V) :
    IsAnalyticFamilyAt (fun z ↦ (e z).toMul) z :=
  ((isUniformization_complex_iff.1 h).2.2.2.1 z).isAnalyticFamilyAt

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
private theorem toMul_add_eq (hL : e.ker = L.toAddSubgroup) (l : V) (hl : l ∈ L) (z : V) :
    (e (z + l)).toMul = (e z).toMul := by
  have h : e l = 0 := by
    rw [← AddMonoidHom.mem_ker, hL]
    exact hl
  rw [map_add, h, add_zero]

private theorem exists_lineBundleForm (h : IsUniformization e) (hL : e.ker = L.toAddSubgroup)
    (M : A.left.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M] :
    ∃ E : LinearMap.BilinForm ℤ L,
      ∀ (T : AnalyticTrivialization M fun z ↦ (e z).toMul)
        (J : AutomorphyFactor (Multiplicative L) V ℂˣ)
        (hJ : ∀ g, Differentiable ℂ fun z ↦ (J g z : ℂ)),
        (∀ (l : L) {U : A.left.Opens} (s : Γ(M, U)) (z : V),
          T.value s (z + l) = J (ofAdd l) z * T.value s z) →
        E = J.alternatingForm fun g ↦ (hJ g).continuous := by
  have hφ := h.isAnalyticFamilyAt_toMul
  obtain ⟨T₀⟩ := nonempty_analyticTrivialization M hφ
  obtain ⟨J₀, hJ₀, hT₀⟩ := T₀.exists_automorphyFactor hφ (toMul_add_eq hL)
  refine ⟨J₀.alternatingForm fun g ↦ (hJ₀ g).continuous, fun T J hJ hT ↦ ?_⟩
  -- The trivializations differ by a function `u`, and the factors by the change of frame `u`.
  obtain ⟨u, hu, huT⟩ := AnalyticTrivialization.exists_differentiable_value_eq_mul hφ T₀ T
  have hJu : J = J₀.changeFrame u := by
    ext g z
    obtain ⟨U, -, s, hs⟩ := T₀.exists_value_ne_zero z
    refine mul_right_cancel₀ (mul_ne_zero (u z).ne_zero hs) ?_
    have h₁ := hT (toAdd g) s z
    rw [huT, huT, hT₀] at h₁
    rw [ofAdd_toAdd] at h₁
    rw [← h₁, AutomorphyFactor.changeFrame_apply, ← toAdd_vadd, Submodule.vadd_def, vadd_eq_add,
      add_comm z]
    simp only [Units.val_mul]
    linear_combination -((u ((toAdd g : L) + z) : ℂ) * J₀ g z * T₀.value s z) *
      (u z).inv_mul
  subst hJu
  exact (AutomorphyFactor.alternatingForm_changeFrame _ hu.continuous _).symm

/-- **The alternating form of a line bundle** `M` on a group scheme `A` uniformised by
`e : V → A(ℂ)` with kernel `L`: the integral form on `L` of the factor of automorphy of a
holomorphic trivialization of the pull-back of `M` to `V`. It is computed by any trivialization, by
`TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_eq_alternatingForm`. -/
noncomputable def lineBundleForm (h : IsUniformization e) (hL : e.ker = L.toAddSubgroup)
    (M : A.left.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M] :
    LinearMap.BilinForm ℤ L :=
  (h.exists_lineBundleForm hL M).choose

/-- The form of a line bundle is the alternating form of the factor of automorphy of every
holomorphic trivialization of its pull-back to `V`. -/
theorem lineBundleForm_eq_alternatingForm (h : IsUniformization e) (hL : e.ker = L.toAddSubgroup)
    {M : A.left.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M]
    (T : AnalyticTrivialization M fun z ↦ (e z).toMul)
    {J : AutomorphyFactor (Multiplicative L) V ℂˣ} (hJ : ∀ g, Differentiable ℂ fun z ↦ (J g z : ℂ))
    (hT : ∀ (l : L) {U : A.left.Opens} (s : Γ(M, U)) (z : V),
      T.value s (z + l) = J (ofAdd l) z * T.value s z) :
    h.lineBundleForm hL M = J.alternatingForm fun g ↦ (hJ g).continuous :=
  (h.exists_lineBundleForm hL M).choose_spec T J hJ hT

variable (h : IsUniformization e) (hL : e.ker = L.toAddSubgroup) (M : A.left.Modules)
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M]

/-- The form of a line bundle is computed by some holomorphic trivialization and its factor of
automorphy. -/
theorem exists_lineBundleForm_eq_alternatingForm :
    ∃ (T : AnalyticTrivialization M fun z ↦ (e z).toMul)
      (J : AutomorphyFactor (Multiplicative L) V ℂˣ)
      (hJ : ∀ g, Differentiable ℂ fun z ↦ (J g z : ℂ)),
      (∀ (l : L) {U : A.left.Opens} (s : Γ(M, U)) (z : V),
        T.value s (z + l) = J (ofAdd l) z * T.value s z) ∧
      h.lineBundleForm hL M = J.alternatingForm fun g ↦ (hJ g).continuous := by
  have hφ := h.isAnalyticFamilyAt_toMul
  obtain ⟨T⟩ := nonempty_analyticTrivialization M hφ
  obtain ⟨J, hJ, hT⟩ := T.exists_automorphyFactor hφ (toMul_add_eq hL)
  exact ⟨T, J, hJ, hT, h.lineBundleForm_eq_alternatingForm hL T hJ hT⟩

/-- The form of a line bundle is alternating. -/
theorem isAlt_lineBundleForm : (h.lineBundleForm hL M).IsAlt := by
  obtain ⟨-, J, hJ, -, hE⟩ := h.exists_lineBundleForm_eq_alternatingForm hL M
  rw [hE]
  exact AutomorphyFactor.isAlt_alternatingForm _

/-- **The first Riemann relation for a line bundle.** The real extension `E` to `V` of the form of a
line bundle satisfies `E (i v, i w) = E (v, w)`. -/
theorem realForm_lineBundleForm_I_smul [DiscreteTopology L] [IsZLattice ℝ L] (v w : V) :
    ComplexTorus.realForm L (h.lineBundleForm hL M) (I • v) (I • w) =
      ComplexTorus.realForm L (h.lineBundleForm hL M) v w := by
  obtain ⟨-, J, hJ, -, hE⟩ := h.exists_lineBundleForm_eq_alternatingForm hL M
  rw [hE]
  exact AutomorphyFactor.realForm_alternatingForm_I_smul hJ v w

/-- Isomorphic line bundles have the same form. -/
theorem lineBundleForm_eq_of_iso {M N : A.left.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left N] (i : M ≅ N) :
    h.lineBundleForm hL M = h.lineBundleForm hL N := by
  obtain ⟨T, J, hJ, hT, hE⟩ := h.exists_lineBundleForm_eq_alternatingForm hL M
  rw [hE, h.lineBundleForm_eq_alternatingForm hL (T.ofIso i) hJ fun l U s z ↦ by
    simpa only [AnalyticTrivialization.ofIso_value] using hT l _ z]

/-- The form of the structure sheaf is zero. -/
@[simp]
theorem lineBundleForm_unit :
    h.lineBundleForm hL (SheafOfModules.unit A.left.ringCatSheaf) = 0 := by
  rw [h.lineBundleForm_eq_alternatingForm hL (.unit h.isAnalyticFamilyAt_toMul) (J := 1)
    (fun _ ↦ by simp) fun l U s z ↦ ?_, AutomorphyFactor.alternatingForm_one]
  simp only [AutomorphyFactor.one_apply, Units.val_one, one_mul]
  -- The values are those of a regular function at `e (z + l) = e z`.
  exact (AnalyticTrivialization.unit_value _ s _).trans <|
    (congrArg (fun x : Points (R := ℂ) A.hom ↦ x.val.sectionValue (X := A.left) (U := U) s)
      (toMul_add_eq hL l l.property z)).trans (AnalyticTrivialization.unit_value _ s z).symm

end TauCeti.SchemePointTopology.IsUniformization

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable (A : AbelianScheme (Spec (.of ℂ))) (M : A.toOver.left.Modules)
  [SheafOfModules.isInvertible A.toOver.left M]

/-- **The alternating form of a line bundle on a complex abelian scheme**, on its period lattice. -/
noncomputable def lineBundleForm : LinearMap.BilinForm ℤ A.periodLattice :=
  A.isUniformization_uniformization.lineBundleForm
    (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm M

/-- The form of a line bundle on a complex abelian scheme is the form for the chosen
uniformisation. -/
theorem lineBundleForm_def :
    A.lineBundleForm M = A.isUniformization_uniformization.lineBundleForm
      (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm M := (rfl)

/-- The form of a line bundle on a complex abelian scheme is alternating. -/
theorem isAlt_lineBundleForm : (A.lineBundleForm M).IsAlt :=
  A.isUniformization_uniformization.isAlt_lineBundleForm _ M

/-- The form of the structure sheaf of a complex abelian scheme is zero. -/
@[simp]
theorem lineBundleForm_unit :
    A.lineBundleForm (_root_.SheafOfModules.unit A.toOver.left.ringCatSheaf) = 0 :=
  A.isUniformization_uniformization.lineBundleForm_unit _

/-- Isomorphic line bundles on a complex abelian scheme have the same form. -/
theorem lineBundleForm_eq_of_iso {M N : A.toOver.left.Modules} [SheafOfModules.isInvertible _ M]
    [SheafOfModules.isInvertible _ N] (i : M ≅ N) : A.lineBundleForm M = A.lineBundleForm N :=
  A.isUniformization_uniformization.lineBundleForm_eq_of_iso _ i

/-- **The first Riemann relation for a line bundle on a complex abelian scheme.** -/
theorem realForm_lineBundleForm_I_smul
    (v w : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :
    ComplexTorus.realForm A.periodLattice (A.lineBundleForm M) (I • v) (I • w) =
      ComplexTorus.realForm A.periodLattice (A.lineBundleForm M) v w :=
  A.isUniformization_uniformization.realForm_lineBundleForm_I_smul _ M v w

end TauCeti.AlgebraicGeometry.AbelianScheme
