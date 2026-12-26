/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Pairing
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.CoefficientExtension
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Section
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# The twisted fundamental class with coefficients in the orientation local system

Let `M` be a Hausdorff space modelled on a real normed space `E` of finite dimension `d`, a
topological manifold without boundary, orientable or not, and let `o` be its integral orientation
local system, `x ↦ H_d(M, M ∖ {x}; ℤ)` (`TauCeti.localHomologySystem`). The local top-homology
system `T_o : x ↦ H_d(M, M ∖ {x}; o)` of `o` is the tensor product `o ⊗ o`
(`TauCeti.LocalCoefficientSystem.tensorLocalHomologySystemIso`), and the orientation pairing
trivializes `o ⊗ o` (`TauCeti.localHomologySystemTensorSelfIso`). So `T_o` is the constant system
on `ℤ` (`TauCeti.orientationTwistedLocalHomologySystemIso`), and the preimage of `1` is a canonical
section of `T_o`, defined without choosing an orientation of `M`.

Its value at `x` is the **twisted fundamental class at `x`**
(`TauCeti.twistedFundamentalClassAt`): for either generator `z` of the local homology
`H_d(M, M ∖ {x}; ℤ)`, it is the class `[z · z]` of `H_d(M, M ∖ {x}; o)` obtained by multiplying a
relative cycle representing `z` by the coefficient `z` of the fibre `o_x`
(`TauCeti.twistedFundamentalClassAt_eq`). Replacing `z` by `-z` does not change it. It generates
`H_d(M, M ∖ {x}; o)` (`TauCeti.span_singleton_twistedFundamentalClassAt`), and transport along
paths carries it to the class at the endpoint
(`TauCeti.twistedLocalHomologyTransport_twistedFundamentalClassAt`). So it is a locally
represented section over every open set
(`TauCeti.isLocallyRepresentedSection_twistedFundamentalClassAt`), and for every compact `A ⊆ M`
Hatcher's Lemma 3.27(a) with local coefficients glues it to exactly one class

`[M]_A ∈ H_d(M, M ∖ A; o)`

restricting to the twisted fundamental class at every point of `A`
(`TauCeti.twistedFundamentalClassOn`, `TauCeti.eq_twistedFundamentalClassOn`). These classes are
compatible with shrinking `A`. For compact `M` and `A = M`, the class lies in the homology
`H_d(M, ∅; o)` of `M` relative to the empty set: it is the twisted fundamental class of `M`, which
exists whether or not `M` is orientable. For a closed smooth manifold, a class with coefficients in
another model of the orientation local system, the sign local system of the orientation double
cover, is `TauCeti.Manifold.OrientationCover.twistedFundamentalClass`; the classes here use the
homological orientation local system, and need neither smoothness nor compactness of `M`.

## Main definitions

* `TauCeti.orientationTwistedLocalHomologySystemIso`: the local top-homology system of the
  orientation local system is constant.
* `TauCeti.twistedFundamentalClassAt`: the canonical class of `H_d(M, M ∖ {x}; o)`.
* `TauCeti.twistedFundamentalClassOn`: the twisted fundamental class along a compact set.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (Lemma 3.27 and the orientation double cover) and
  Section 3.H (local coefficients; the twisted fundamental class of a nonorientable manifold).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Set
open scoped TensorProduct

namespace TauCeti

open LocalCoefficientSystem

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}

/-- **The local top-homology system of the orientation local system is constant.** On a manifold
`M` of dimension `d`, the local homology groups `H_d(M, M ∖ {x}; o)` with coefficients in the
integral orientation local system `o` form the constant system on `ℤ`: they are the tensor square
of `o` (`TauCeti.LocalCoefficientSystem.tensorLocalHomologySystemIso`), which the orientation
pairing trivializes (`TauCeti.localHomologySystemTensorSelfIso`). No orientation of `M` is
chosen. -/
def orientationTwistedLocalHomologySystemIso (hd : finrank ℝ E = d) :
    twistedLocalHomologySystem (M := M)
        (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d) E d ≅
      (Functor.const (FundamentalGroupoid (TopCat.of M))).obj (ModuleCat.of ℤ (ULift.{0} ℤ)) :=
  (tensorLocalHomologySystemIso _ hd).symm ≪≫ localHomologySystemTensorSelfIso hd

/-- **The twisted fundamental class at a point.** The canonical class of the local homology
`H_d(M, M ∖ {x}; o)` with coefficients in the integral orientation local system `o`: the preimage
of `1` under the trivialization `TauCeti.orientationTwistedLocalHomologySystemIso`. For either
local orientation `z` at `x` it is the class `[z · z]`
(`TauCeti.twistedFundamentalClassAt_eq`). -/
def twistedFundamentalClassAt (hd : finrank ℝ E = d) (x : M) :
    twistedLocalHomology (X := TopCat.of M)
      (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d) {x} d :=
  ((orientationTwistedLocalHomologySystemIso hd).inv.app (FundamentalGroupoid.mk x)).hom
    (ULift.up 1)

/-- The twisted fundamental class at `x` is the preimage of `1` under the trivialization of the
local top-homology system of the orientation local system. -/
theorem twistedFundamentalClassAt_def (hd : finrank ℝ E = d) (x : M) :
    twistedFundamentalClassAt hd x =
      ((orientationTwistedLocalHomologySystemIso hd).inv.app (FundamentalGroupoid.mk x)).hom
        (ULift.up 1) :=
  (rfl)

/-- **The twisted fundamental class at a point is `[z · z]`.** For a local orientation `z` at `x`,
a generator of `H_d(M, M ∖ {x}; ℤ)`, the twisted fundamental class at `x` is the coefficient
extension of `z ⊗ z`: a relative cycle representing `z`, multiplied by the coefficient `z` of the
fibre of the orientation local system at `x`. -/
theorem twistedFundamentalClassAt_eq (hd : finrank ℝ E = d) {x : M}
    (z : LocalOrientation M x d) :
    twistedFundamentalClassAt hd x =
      twistedLocalHomologyCoefficientExtension (M := M)
        (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d) E d x
        (z.val ⊗ₜ z.val) := by
  rw [twistedFundamentalClassAt, orientationTwistedLocalHomologySystemIso, Iso.trans_inv,
    Iso.symm_inv, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    localHomologySystemTensorSelfIso_inv_app_one hd (FundamentalGroupoid.mk x) z]
  exact tensorLocalHomologySystemIso_hom_app_tmul
    (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d) hd
    (FundamentalGroupoid.mk x) z.val z.val

/-- The twisted fundamental class at `x` generates the local homology `H_d(M, M ∖ {x}; o)` with
coefficients in the orientation local system. -/
theorem span_singleton_twistedFundamentalClassAt (hd : finrank ℝ E = d) (x : M) :
    Submodule.span ℤ {twistedFundamentalClassAt hd x} = ⊤ := by
  -- The class is the image of `1` under the inverse of the trivialization at `x`, an
  -- isomorphism from `ULift ℤ`, in which `ULift.up 1 = ULift.moduleEquiv.symm 1` generates.
  rw [twistedFundamentalClassAt_def, ← ULift.moduleEquiv_symm_apply (R := ℤ)]
  exact (ModuleCat.span_singleton_apply_eq_top_iff
    ((orientationTwistedLocalHomologySystemIso hd).inv.app (FundamentalGroupoid.mk x))).2
    (ULift.moduleEquiv.symm.span_singleton_apply_eq_top_iff.2 Ideal.span_singleton_one)

/-- **Transport preserves the twisted fundamental class.** The transport of the local homology
with coefficients in the orientation local system along a path class from `x` to `y` carries the
twisted fundamental class at `x` to the one at `y`. -/
theorem twistedLocalHomologyTransport_twistedFundamentalClassAt (hd : finrank ℝ E = d)
    {x y : FundamentalGroupoid (TopCat.of M)} (f : x ⟶ y) :
    twistedLocalHomologyTransport (M := M)
        (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d) E d f
        (twistedFundamentalClassAt hd x.as) =
      twistedFundamentalClassAt hd y.as := by
  have h := ConcreteCategory.congr_hom
    ((orientationTwistedLocalHomologySystemIso hd).inv.naturality f) (ULift.up 1)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    twistedLocalHomologySystem_map] at h
  rw [twistedFundamentalClassAt_def, twistedFundamentalClassAt_def]
  -- `h` is stated at the objects `x` and `y`, the goal at `FundamentalGroupoid.mk x.as` and
  -- `FundamentalGroupoid.mk y.as`; these agree by structure eta.
  exact h.symm

/-- **The twisted fundamental classes form a locally represented section** over every open set
`V`: near each point of `V` they are the local images of a single class. -/
theorem isLocallyRepresentedSection_twistedFundamentalClassAt (hd : finrank ℝ E = d)
    {V : Set M} (hV : IsOpen V) :
    IsLocallyRepresentedSection (M := M)
      (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d) d V
      fun x ↦ twistedFundamentalClassAt hd x.val :=
  (isLocallyRepresentedSection_iff (E := E) _ hV).2 fun _ ↦
    twistedLocalHomologyTransport_twistedFundamentalClassAt hd _

section Compact

variable {A : Set M}

private theorem existsUnique_twistedFundamentalClassOn (hd : finrank ℝ E = d)
    (hA : IsCompact A) :
    ∃! γ : twistedLocalHomology (X := TopCat.of M)
        (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d) A d,
      ∀ x (hx : x ∈ A), twistedHomologyComplRestriction (E := TopCat.of M)
        (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d)
        (singleton_subset_iff.2 hx) d γ = twistedFundamentalClassAt hd x :=
  IsLocallyRepresentedSection.existsUnique_twistedHomologyComplRestriction_eq _ hd
    (isLocallyRepresentedSection_twistedFundamentalClassAt hd isOpen_univ) hA (subset_univ A)

/-- **The twisted fundamental class along a compact set** `A`: the unique class of
`H_d(M, M ∖ A; o)`, with coefficients in the orientation local system `o`, whose restriction to
`H_d(M, M ∖ {x}; o)` is the twisted fundamental class at `x` for every point `x ∈ A`. For compact
`M` and `A = M` it is the twisted fundamental class of `M`, in `H_d(M, ∅; o)`, which exists
whether or not `M` is orientable. -/
def twistedFundamentalClassOn (hd : finrank ℝ E = d) (hA : IsCompact A) :
    twistedLocalHomology (X := TopCat.of M)
      (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d) A d :=
  (existsUnique_twistedFundamentalClassOn hd hA).exists.choose

/-- The twisted fundamental class along `A` restricts to the twisted fundamental class at every
point of `A`. -/
theorem twistedHomologyComplRestriction_twistedFundamentalClassOn (hd : finrank ℝ E = d)
    (hA : IsCompact A) {x : M} (hx : x ∈ A) :
    twistedHomologyComplRestriction (E := TopCat.of M)
        (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d)
        (singleton_subset_iff.2 hx) d (twistedFundamentalClassOn hd hA) =
      twistedFundamentalClassAt hd x :=
  (existsUnique_twistedFundamentalClassOn hd hA).exists.choose_spec x hx

/-- **Uniqueness of the twisted fundamental class along `A`**: a class of `H_d(M, M ∖ A; o)`
restricting to the twisted fundamental class at every point of `A` is the twisted fundamental class
along `A`. -/
theorem eq_twistedFundamentalClassOn (hd : finrank ℝ E = d) (hA : IsCompact A)
    {γ : twistedLocalHomology (X := TopCat.of M)
      (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d) A d}
    (hγ : ∀ x (hx : x ∈ A), twistedHomologyComplRestriction (E := TopCat.of M)
      (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d)
      (singleton_subset_iff.2 hx) d γ = twistedFundamentalClassAt hd x) :
    γ = twistedFundamentalClassOn hd hA :=
  (existsUnique_twistedFundamentalClassOn hd hA).unique hγ fun _ hx ↦
    twistedHomologyComplRestriction_twistedFundamentalClassOn hd hA hx

/-- The twisted fundamental classes along compact sets are compatible with restriction: for
compact `B ⊆ A`, the twisted fundamental class along `A` restricts to the one along `B`. -/
@[simp]
theorem twistedHomologyComplRestriction_twistedFundamentalClassOn_of_subset
    (hd : finrank ℝ E = d) (hA : IsCompact A) {B : Set M} (hB : IsCompact B) (hBA : B ⊆ A) :
    twistedHomologyComplRestriction (E := TopCat.of M)
        (localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d) hBA d
        (twistedFundamentalClassOn hd hA) =
      twistedFundamentalClassOn hd hB := by
  refine eq_twistedFundamentalClassOn hd hB fun x hx ↦ ?_
  rw [twistedHomologyComplRestriction_comp_apply]
  exact twistedHomologyComplRestriction_twistedFundamentalClassOn hd hA (hBA hx)

/-- The twisted fundamental class along a point is the twisted fundamental class at that point. -/
@[simp]
theorem twistedFundamentalClassOn_singleton (hd : finrank ℝ E = d) (x : M)
    (hx : IsCompact ({x} : Set M)) :
    twistedFundamentalClassOn hd hx = twistedFundamentalClassAt hd x := by
  rw [← twistedHomologyComplRestriction_twistedFundamentalClassOn hd hx (mem_singleton x),
    twistedHomologyComplRestriction_refl, ModuleCat.id_apply]

end Compact

end TauCeti
