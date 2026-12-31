/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Algebra.Module.ZLattice.Family.AffineAction
public import TauCeti.Algebra.Module.ZLattice.Family.Fiber
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
import TauCeti.Algebra.Module.ZLattice.Family.Lift
import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.UnitInterval.PathConnected
import Mathlib.Tactic.DSimpPercent

/-!
# The canonical marking of the fibres of a family of tori

Let `P : Y → (Λ →ₗ[ℤ] E)` be a period family: each `P y` is injective with discrete range, and each
period `y ↦ P y l` is continuous. The fibre over `y` of the standard orbit quotient `(Y × E)/Λ → Y`
is the quotient `T_y = E / LinearMap.range (P y)` (`TauCeti.torusFamilyFiberHomeomorph`), a torus
when the lattice has full rank; the names and descriptions below say torus, but full rank is not
assumed. This file constructs the canonical **marking**

`H₁(T_y; ℤ) ≃ₗ[ℤ] Λ`

of each fibre (`TauCeti.torusFamilyMarking`) and proves that these markings are compatible with
one another as `y` varies.

The marking is computed by lifting loops: a loop `γ` in the fibre over `y`, written
`γ t = [y, Γ t]` for a continuous `Γ : I → E`, has period displacement `Γ 1 - Γ 0 ∈ range (P y)`,
and its class is sent to the unique `l : Λ` with `P y l = Γ 1 - Γ 0`
(`TauCeti.torusFamilyMarking_loopClass`). Under the identification of the fibre with
`E / LinearMap.range (P y)` the marking is the identification `H₁(E / L; ℤ) ≃ L` of
`AddSubgroup.orbitRelQuotientFirstHomologyEquiv` followed by `P y⁻¹`
(`TauCeti.torusFamilyMarking_singularHomologyMap`). No basis of `Λ` is chosen.

For a continuous family of discrete lattices over any topological space, the markings at different
points agree on loops which are freely homotopic in the total space
(`TauCeti.torusFamilyMarking_loopClass_eq_of_homotopy`). In particular, carrying a loop along a
path in the base, through loops in the fibres, does not change its marking: the globally marked
family has trivial monodromy. The proof lifts the homotopy through the orbit projection
`Y × E → (Y × E)/Λ`, a covering map (`TauCeti.isAddQuotientCoveringMap_torusFamily_mk`), with
Mathlib's homotopy lifting `IsCoveringMap.liftHomotopy`, and compares the two edges of the lift by
uniqueness of lifts, `IsCoveringMap.eq_of_comp_eq`.

The markings are natural in maps of fibres induced by affine maps of `E`: a continuous map from
the fibre over `y` to the fibre over `y'` sending `[y, v]` to `[y', A v + β]`, for a continuous
additive `A`, acts on periods by `A`, whatever the translation `β`
(`TauCeti.torusFamilyMarking_singularHomologyMap_of_affine`). For an action of a monoid `Γ` on
`Y` lifted to the family by affine maps `[y, v] ↦ R g y v +ᵥ b g y`
(`TauCeti.torusFamilyAffineMap`) with periods equivariant for `ρ : Representation ℤ Γ Λ`, the
restriction of such a map to a fibre has this form
(`TauCeti.exists_torusFamilyFiber_eq_mk_of_affineMap`), so the markings are equivariant: `g`
acts on them by `ρ g` (`TauCeti.torusFamilyMarking_singularHomologyMap_affineMap`). Combined
with trivial monodromy of the globally marked family, this computes the monodromy of the family
over the quotient base: a loop over `y₀` carried by a free homotopy in the total space to a loop
over `y₁`, and identified back with the fibre over `y₀ = g • y₁` by the action of `g`, has its
marking transformed by `ρ g`
(`TauCeti.torusFamilyMarking_singularHomologyMap_loopClass_of_homotopy`).
For a group action and a free homotopy ending at a loop over `h • y₀`, this transport is `ρ h⁻¹`.

Other markings of the family are described by automorphisms of `Λ`. Call a family of markings
`μ y : H₁(T_y; ℤ) ≃ₗ[ℤ] Λ` *flat* if freely homotopic loops in two fibres have the same marking
(`TauCeti.IsFlatTorusFamilyMarking`). Every `l : Λ` is the marking of the period loop
`t ↦ [y, t • P y l]` (`TauCeti.torusFamilyMarking_periodLoop`), and the period loops over the
points of a path in the base form a free homotopy. Hence over a path-connected base the flat
markings are exactly the canonical marking followed by an automorphism `e` of `Λ`, which is unique
(`TauCeti.isFlatTorusFamilyMarking_iff`): they form a torsor under `Aut(Λ)`. Changing the marking
of a fibre by `e` conjugates the monodromy `ρ g` to `e ∘ ρ g ∘ e⁻¹`
(`TauCeti.apply_singularHomologyMap_loopClass_of_homotopy_eq_conj`).

Singular chains with integer coefficients are defined on spaces in the lowest universe, so `Y`
and `E` are types in `Type`.

## Main declarations

* `TauCeti.torusFamilyMarking`: the marking `H₁(T_y; ℤ) ≃ₗ[ℤ] Λ` of the fibre over `y`.
* `TauCeti.torusFamilyMarking_loopClass`: the marking of a loop is its period displacement.
* `TauCeti.torusFamilyMarking_singularHomologyMap`: compatibility with the identification of the
  fibre with `E / LinearMap.range (P y)`.
* `TauCeti.torusFamilyMarking_loopClass_eq_of_homotopy`: freely homotopic loops in two fibres
  have the same marking.
* `TauCeti.torusFamilyMarking_singularHomologyMap_of_affine`: naturality of the marking in maps
  of fibres induced by affine maps of `E`.
* `TauCeti.torusFamilyMarking_singularHomologyMap_affineMap`: equivariance of the marking under
  an affine action, which acts on it through `ρ`.
* `TauCeti.torusFamilyMarking_singularHomologyMap_loopClass_of_homotopy`: the monodromy of an
  affine action on the marking.
* `TauCeti.torusFamilyPeriodLoop`: the loop `t ↦ [y, t • P y l]`, marked by `l`.
* `TauCeti.IsFlatTorusFamilyMarking`: markings which agree on freely homotopic loops.
* `TauCeti.isFlatTorusFamilyMarking_iff`: over a path-connected base, the flat markings are the
  canonical marking followed by a unique automorphism of `Λ`.
* `TauCeti.apply_singularHomologyMap_loopClass_of_homotopy_eq_conj`: changing the marking by an
  automorphism of `Λ` conjugates the monodromy.

## References

* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 1, Section 1.1 and
  Chapter 8 (families of complex tori given by period matrices).
* A. Hatcher, *Algebraic Topology*, Proposition 1.30 (homotopy lifting) and Proposition 1.34
  (uniqueness of lifts).
-/

public section

noncomputable section

open Function unitInterval TauCeti.HurewiczOne

namespace TauCeti

section Marking

variable {Y E : Type} [TopologicalSpace Y] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [SimplyConnectedSpace E] {Λ : Type*} [AddCommGroup Λ]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y)) (y : Y)

/-- The **canonical marking** of the fibre over `y` of a period family: the identification
`H₁(T_y; ℤ) ≃ₗ[ℤ] Λ` of the first integral homology of the torus `T_y` over `y` with the lattice
`Λ`. It identifies the fibre with `E / LinearMap.range (P y)`, applies
`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`, and pulls the period back along the injective
map `P y`. The class of a loop goes to its period displacement
(`TauCeti.torusFamilyMarking_loopClass`). -/
def torusFamilyMarking :
    letI := periodAddAction P
    ((singularChains ℤ).obj (TopCat.of
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1
      ≃ₗ[ℤ] Λ :=
  letI := periodAddAction P
  (LinearMap.range (P y)).toAddSubgroup.firstHomologyEquivOfHomeomorph
      (torusFamilyFiberHomeomorph P y hcont) ≪≫ₗ
    (LinearEquiv.ofInjective (P y) (hinj y)).symm

/-- The canonical marking moves a class to `E / LinearMap.range (P y)` along the inverse fibre
homeomorphism, identifies it with a period there, and takes the corresponding element of `Λ`. -/
theorem torusFamilyMarking_apply
    (c : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1) :
    torusFamilyMarking P hcont hinj y c =
      (LinearEquiv.ofInjective (P y) (hinj y)).symm
        ((LinearMap.range (P y)).toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
          (ContinuousMap.singularHomologyMap ℤ 1
            (torusFamilyFiberHomeomorph P y hcont).symm.toContinuousMap c)) := by
  rw [torusFamilyMarking, LinearEquiv.trans_apply]
  exact congrArg _ (AddSubgroup.firstHomologyEquivOfHomeomorph_apply _ _ c)

/-- The inverse of the canonical marking sends `l` to the class corresponding to the period
`P y l`, carried into the fibre by the fibre homeomorphism. -/
theorem torusFamilyMarking_symm_apply (l : Λ) :
    (torusFamilyMarking P hcont hinj y).symm l =
      ContinuousMap.singularHomologyMap ℤ 1 (torusFamilyFiberHomeomorph P y hcont).toContinuousMap
        ((LinearMap.range (P y)).toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm
          (LinearEquiv.ofInjective (P y) (hinj y) l)) := by
  rw [torusFamilyMarking, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  exact AddSubgroup.firstHomologyEquivOfHomeomorph_symm_apply _ _ _

/-- The period of the marking of a class is the period that
`AddSubgroup.firstHomologyEquivOfHomeomorph` attaches to it through the fibre homeomorphism. -/
private theorem period_torusFamilyMarking
    (c : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1) :
    P y (torusFamilyMarking P hcont hinj y c) =
      (LinearMap.range (P y)).toAddSubgroup.firstHomologyEquivOfHomeomorph
        (torusFamilyFiberHomeomorph P y hcont) c := by
  rw [torusFamilyMarking, LinearEquiv.trans_apply, ← LinearEquiv.ofInjective_apply (h := hinj y),
    LinearEquiv.apply_symm_apply]

/-- **Compatibility with the fibre identification.** Transported to the fibre over `y` by
`TauCeti.torusFamilyFiberHomeomorph`, a class of `H₁(E / LinearMap.range (P y); ℤ)` is marked by
the element of `Λ` whose period is the one given by
`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`. -/
@[simp]
theorem torusFamilyMarking_singularHomologyMap
    (c : ((singularChains ℤ).obj (TopCat.of
      (AddAction.orbitRel.Quotient (LinearMap.range (P y)) E))).homology 1) :
    P y (torusFamilyMarking P hcont hinj y (ContinuousMap.singularHomologyMap ℤ 1
      (torusFamilyFiberHomeomorph P y hcont).toContinuousMap c)) =
      ((LinearMap.range (P y)).toAddSubgroup.orbitRelQuotientFirstHomologyEquiv c : E) := by
  let _ := periodAddAction P
  rw [period_torusFamilyMarking, AddSubgroup.firstHomologyEquivOfHomeomorph_singularHomologyMap]

/-- **Period displacement.** Let `γ` be a loop in the fibre over `y`, written `γ t = [y, Γ t]`
for a continuous `Γ : I → E`. Its class is marked by the element of `Λ` whose period at `y` is
the displacement `Γ 1 - Γ 0`. -/
theorem torusFamilyMarking_loopClass
    {z : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y}}
    (γ : Path z z) (Γ : C(I, E))
    (hΓ : letI := periodAddAction P
      ∀ t, (γ t : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y, Γ t)) :
    P y (torusFamilyMarking P hcont hinj y (H₁AddEquivHomology ℤ _ (loopClass ℤ γ))) =
      Γ 1 - Γ 0 := by
  let _ := periodAddAction P
  rw [period_torusFamilyMarking]
  refine AddSubgroup.firstHomologyEquivOfHomeomorph_loopClass _ _ γ Γ fun t ↦ Subtype.ext ?_
  rw [hΓ]
  -- The orbit space of `(LinearMap.range (P y)).toAddSubgroup` used by the homology equivalence
  -- is definitionally that of the submodule `LinearMap.range (P y)` used by the fibre map.
  exact congrArg Subtype.val (torusFamilyFiberHomeomorph_mk P y hcont (Γ t))

end Marking

section Naturality

variable {Y E : Type} [TopologicalSpace Y] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [SimplyConnectedSpace E] {Λ : Type*} [AddCommGroup Λ]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))

include hcont in
/-- Every first homology class of the fibre over `y` is the class of a loop `t ↦ [y, Γ t]` for a
continuous `Γ : I → E`: by the Hurewicz theorem it is the class of a loop in
`E / LinearMap.range (P y)`, which lifts to `E` through the orbit projection, a covering map. -/
private theorem exists_loopClass_eq (y : Y)
    (c : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1) :
    letI := periodAddAction P
    ∃ (z : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})
      (γ : Path z z) (Γ : C(I, E)),
      (∀ t, (γ t : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y, Γ t)) ∧
        H₁AddEquivHomology ℤ _ (loopClass ℤ γ) = c := by
  let _ := periodAddAction P
  let L := (LinearMap.range (P y)).toAddSubgroup
  -- The orbit space of `L` is definitionally that of the submodule `LinearMap.range (P y)`.
  let h : AddAction.orbitRel.Quotient L E ≃ₜ
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y} :=
    torusFamilyFiberHomeomorph P y hcont
  let x : AddAction.orbitRel.Quotient L E := Quotient.mk _ 0
  obtain ⟨a, ha⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of (AddAction.orbitRel.Quotient L E))
    x (.refl ℤ)).surjective (ContinuousMap.singularHomologyMap ℤ 1 h.symm.toContinuousMap c)
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
  -- `Group.Abelianization G` is the quotient of `G` by its commutator subgroup and
  -- `Group.Abelianization.of`
  -- is `QuotientGroup.mk'`; Mathlib states no surjectivity lemma for `Group.Abelianization.of`
  -- itself.
  obtain ⟨a, rfl⟩ : ∃ a', Group.Abelianization.of a' = a := QuotientGroup.mk'_surjective _ a
  obtain ⟨a, rfl⟩ : ∃ p, FundamentalGroup.fromPath p = a := ⟨a.toPath, rfl⟩
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [hurewiczHomologyAddEquiv_ofMul_of_mk] at ha
  have cov := L.isAddQuotientCoveringMap_quotientMk.isCoveringMap
  let Γ := cov.liftPath γ.toContinuousMap 0 γ.source
  refine ⟨h x, γ.map h.continuous, Γ, fun t ↦ ?_, ?_⟩
  · have hΓt : (Quotient.mk _ (Γ t) : AddAction.orbitRel.Quotient L E) = γ t :=
      congr_fun (cov.liftPath_lifts γ.toContinuousMap 0 γ.source) t
    rw [Path.map_coe, Function.comp_apply, ← hΓt]
    exact congrArg Subtype.val (torusFamilyFiberHomeomorph_mk P y hcont (Γ t))
  · have hc : ContinuousMap.singularHomologyMap ℤ 1
        h.toContinuousMap (ContinuousMap.singularHomologyMap ℤ 1 h.symm.toContinuousMap c) = c := by
      rw [← ContinuousMap.singularHomologyMap_comp, Homeomorph.toContinuousMap_comp_symm,
        ContinuousMap.singularHomologyMap_id]
    rw [← hc, ← ha]
    exact (ContinuousMap.singularHomologyMap_loopClass (.ofClass h) γ).symm

/-- **Naturality of the canonical marking under affine maps of fibres.** Let `φ` be a continuous
map from the fibre over `y` to the fibre over `y'` induced by an affine map of `E`, so that `φ`
sends `[y, v]` to `[y', A v + β]` for a continuous additive map `A : E →+ E` and a vector `β : E`.
Then `φ` acts on markings through `A`: the period at `y'` of the marking of `φ_* c` is the image
under `A` of the period at `y` of the marking of `c`. The translation part `β` does not
contribute. -/
theorem torusFamilyMarking_singularHomologyMap_of_affine {y y' : Y}
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y'}))
    (A : E →+ E) (hA : Continuous A) (β : E)
    (hφ : letI := periodAddAction P
      ∀ (x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y}) (v : E),
        (x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y, v) →
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y', A v + β))
    (c : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1) :
    P y' (torusFamilyMarking P hcont hinj y' (ContinuousMap.singularHomologyMap ℤ 1 φ c)) =
      A (P y (torusFamilyMarking P hcont hinj y c)) := by
  obtain ⟨z, γ, Γ, hΓ, rfl⟩ := exists_loopClass_eq P hcont y c
  let Γ' : C(I, E) := ⟨fun t ↦ A (Γ t) + β, (hA.comp Γ.continuous).add continuous_const⟩
  rw [ContinuousMap.singularHomologyMap_loopClass,
    torusFamilyMarking_loopClass P hcont hinj y γ Γ hΓ,
    torusFamilyMarking_loopClass P hcont hinj y' _ Γ' fun t ↦ hφ _ _ (hΓ t)]
  simp only [Γ', ContinuousMap.coe_mk, map_sub]
  abel

variable {Γ : Type*} [Monoid Γ] [MulAction Γ Y] (R : Γ → Y → E →+ E)
  (ρ : Representation ℤ Γ Λ) (hP : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))
  (b : Γ → Y → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
  (hb : ∀ (g : Γ) (y : Y), torusFamilyProjection P (b g y) = g • y)

omit [IsTopologicalAddGroup E] [SimplyConnectedSpace E]
  [∀ y, DiscreteTopology (LinearMap.range (P y))] in
/-- **Fibre restrictions of an affine action.** Let `φ` be a continuous map from the fibre over `y`
to the fibre over `y'` that agrees with the affine map `[y, v] ↦ R g y v +ᵥ b g y` of `g`
(`TauCeti.torusFamilyAffineMap`). Then `y' = g • y`, and for some vector `β : E` representing the
translation part, `φ` sends `[y, v]` to `[y', R g y v + β]`. -/
theorem exists_torusFamilyFiber_eq_mk_of_affineMap {g : Γ} {y y' : Y}
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y'}))
    (hφ : letI := periodAddAction P
      ∀ x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = torusFamilyAffineMap R P ρ hP b hb g x) :
    letI := periodAddAction P
    y' = g • y ∧ ∃ β : E,
      ∀ (x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y}) (v : E),
        (x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y, v) →
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y', R g y v + β) := by
  let _ := periodAddAction P
  -- The target fibre is the fibre over `g • y`, as `φ` sends `[y, 0]` there.
  have hy' : y' = g • y := by
    have : torusFamilyProjection P
        (φ ⟨Quotient.mk _ (y, 0), torusFamilyProjection_mk P (y, 0)⟩ : _) = y' := (φ _).property
    rwa [hφ, torusFamilyProjection_affineMap, torusFamilyProjection_mk, eq_comm] at this
  subst hy'
  -- A representative of `b g y` lies over `g • y`, by `hb`.
  obtain ⟨⟨y₁, β⟩, hβ⟩ := Quotient.exists_rep (b g y)
  have hy₁ := congrArg (torusFamilyProjection P) hβ
  rw [torusFamilyProjection_mk, hb] at hy₁
  obtain rfl : y₁ = g • y := hy₁
  exact ⟨rfl, β, fun x v hx ↦ by rw [hφ, hx, torusFamilyAffineMap_mk_of_eq R P ρ hP b hb hβ.symm]⟩

/-- **Equivariance of the canonical marking.** Let `g` act on the family of tori by the affine map
`[y, v] ↦ R g y v +ᵥ b g y` (`TauCeti.torusFamilyAffineMap`), with `R g y` continuous, and let
`φ` be its restriction to a continuous map from the fibre over `y` to the fibre over `y'` (so that
`y' = g • y`). Then `φ` acts on markings by `ρ g`: the marking of `φ_* c` at `y'` is `ρ g` applied
to the marking of `c` at `y`. -/
theorem torusFamilyMarking_singularHomologyMap_affineMap {g : Γ} {y y' : Y}
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y'}))
    (hφ : letI := periodAddAction P
      ∀ x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = torusFamilyAffineMap R P ρ hP b hb g x)
    (hR : Continuous (R g y))
    (c : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1) :
    torusFamilyMarking P hcont hinj y' (ContinuousMap.singularHomologyMap ℤ 1 φ c) =
      ρ g (torusFamilyMarking P hcont hinj y c) := by
  obtain ⟨rfl, β, hβ⟩ := exists_torusFamilyFiber_eq_mk_of_affineMap P R ρ hP b hb φ hφ
  refine hinj (g • y) ?_
  rw [torusFamilyMarking_singularHomologyMap_of_affine P hcont hinj φ (R g y) hR β hβ, hP]

end Naturality

section Monodromy

variable {Y E : Type} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Λ : Type*} [AddCommGroup Λ]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))

/-- **Trivial monodromy of the canonical marking.** Let `γ₀` and `γ₁` be loops in the fibres over
`y₀` and `y₁`, and let `H : I × I → (Y × E)/Λ` be a free homotopy between them in the total
space: `H (·, 0) = γ₀`, `H (·, 1) = γ₁`, and each `H (·, s)` is a loop. Then `γ₀` and `γ₁` have
the same marking. The intermediate loops `H (·, s)` need not lie in single fibres; when they do,
this says that carrying a loop along a path in the base does not change its marking. -/
theorem torusFamilyMarking_loopClass_eq_of_homotopy {y₀ y₁ : Y}
    {z₀ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}}
    {z₁ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁}}
    (γ₀ : Path z₀ z₀) (γ₁ : Path z₁ z₁)
    (H : letI := periodAddAction P; C(I × I, AddAction.orbitRel.Quotient Λ (Y × E)))
    (hH : ∀ s, H (0, s) = H (1, s)) (h₀ : ∀ t, (γ₀ t : _) = H (t, 0))
    (h₁ : ∀ t, (γ₁ t : _) = H (t, 1)) :
    torusFamilyMarking P hcont hinj y₀ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₀)) =
      torusFamilyMarking P hcont hinj y₁ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₁)) := by
  let _ := periodAddAction P
  -- Lift the whole homotopy to a continuous vector part `β` over its base points.
  obtain ⟨β, hβc, hβ⟩ := exists_continuous_lift_torusFamily P hcont hinj H.continuous
  set f : I × I → Y := fun x ↦ torusFamilyProjection P (H x)
  have hf : Continuous f := (continuous_torusFamilyProjection P).comp H.continuous
  -- The two edges of the lift differ by a single period, as `H (0, s) = H (1, s)`.
  obtain ⟨l, hl⟩ := exists_eq_add_period_of_mk_eq_mk P hcont hinj
    (hf.comp (Continuous.prodMk_right 0)) (hβc.comp (Continuous.prodMk_right 0))
    (hβc.comp (Continuous.prodMk_right 1)) fun s ↦ by
      have h : f (1, s) = f (0, s) := by simp only [f, hH]
      simp only [Function.comp_apply]
      rw [hβ (0, s), ← h, hβ (1, s), hH]
  have key : ∀ {y : Y} {z} (γ : Path z z) (s : I),
      (∀ t, ((γ t : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y}) :
        AddAction.orbitRel.Quotient Λ (Y × E)) = H (t, s)) →
      torusFamilyMarking P hcont hinj y (H₁AddEquivHomology ℤ _ (loopClass ℤ γ)) = l := by
    intro y z γ s hγ
    have hy : ∀ t, f (t, s) = y := fun t ↦ by
      simp only [f, ← hγ]
      exact (γ t).property
    refine hinj y ?_
    rw [torusFamilyMarking_loopClass P hcont hinj y γ
      ⟨fun t ↦ β (t, s), hβc.comp (Continuous.prodMk_left s)⟩ fun t ↦ by
        rw [hγ, ← hβ (t, s), ← hy t]
        rfl]
    have h := hl s
    simp only [Function.comp_apply, hy] at h
    rw [ContinuousMap.coe_mk, h, add_sub_cancel_left]
  exact (key γ₀ 0 h₀).trans (key γ₁ 1 h₁).symm

/-- An additive map from a real normed space into a discrete subgroup vanishes: its value at `v` is
`n` times its value at `n⁻¹ • v`, and nonzero elements of the subgroup are bounded away from `0`. -/
private lemma addMonoidHom_eq_zero_of_forall_mem {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : Submodule ℤ F) [DiscreteTopology L] (D : F →+ F)
    (hD : ∀ v, D v ∈ L) : D = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_discrete ({0} : Set L)) 0 rfl
  refine AddMonoidHom.ext fun v ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (‖D v‖ / ε)
  have hn0 : (0 : ℝ) < n := (div_nonneg (norm_nonneg _) hε.le).trans_lt hn
  have hv : D v = (n : ℝ) • D ((n : ℝ)⁻¹ • v) := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hn0.ne']
  have hsmall : ‖D ((n : ℝ)⁻¹ • v)‖ < ε := by
    rw [div_lt_iff₀ hε, hv, norm_smul, Real.norm_natCast] at hn
    exact lt_of_mul_lt_mul_left hn hn0.le
  have h0 : (⟨_, hD ((n : ℝ)⁻¹ • v)⟩ : L) = 0 := hball (by simpa using hsmall)
  have h1 : D ((n : ℝ)⁻¹ • v) = 0 := congrArg Subtype.val h0
  rw [hv, h1, smul_zero, zero_apply]

include hcont hinj in
/-- The additive part `A` of a continuous map between two fibres induced by an affine map
`v ↦ A v + β` of `E` is continuous. -/
private lemma continuous_of_fiber_eq_mk {y y' : Y}
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y'}))
    (A : E →+ E) (β : E)
    (hφ : letI := periodAddAction P
      ∀ (x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y}) (v : E),
        (x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y, v) →
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y', A v + β)) :
    Continuous A := by
  let _ := periodAddAction P
  -- `v ↦ φ [y, v]` has a continuous vector lift `B`, which differs from `A + β` by periods.
  let τ : E → AddAction.orbitRel.Quotient Λ (Y × E) := fun v ↦
    φ ⟨Quotient.mk _ (y, v), torusFamilyProjection_mk P (y, v)⟩
  have hτ : Continuous τ := continuous_subtypeVal.comp (φ.continuous.comp
    ((continuous_quotient_mk'.comp (Continuous.prodMk_right y)).subtype_mk _))
  obtain ⟨B, hB, hBτ⟩ := exists_continuous_lift_torusFamily P hcont hinj hτ
  have hmem : ∀ v, A v + β - B v ∈ LinearMap.range (P y') := fun v ↦ by
    have hp : torusFamilyProjection P (τ v) = y' := (φ _).property
    have h : Quotient.mk (AddAction.orbitRel Λ (Y × E)) (y', A v + β) =
        Quotient.mk _ (y', B v) := by
      have hB' := hBτ v
      rw [hp] at hB'
      exact ((hφ _ v rfl).symm.trans hB'.symm)
    exact ((mem_orbit_periodAddAction_iff P).1 (Quotient.exact h)).2
  -- Hence `v ↦ B v - B 0` is additive, the error being a continuous period vanishing at `0`.
  have hadd : ∀ a b, B (a + b) - B 0 = B a - B 0 + (B b - B 0) := fun a b ↦ by
    obtain ⟨l, hl⟩ := exists_eq_period_of_mem_range P hcont hinj (Z := E × E)
      (f := fun _ ↦ y') continuous_const
      (S := fun p ↦ B (p.1 + p.2) - B 0 - (B p.1 - B 0 + (B p.2 - B 0))) (by fun_prop)
      fun p ↦ by
        convert sub_mem (add_mem (hmem p.1) (hmem p.2)) (add_mem (hmem (p.1 + p.2)) (hmem 0))
          using 1
        simp only [map_add, map_zero]
        abel
    have h0 := hl (0, 0)
    simp only [add_zero, sub_self] at h0
    exact sub_eq_zero.1 ((hl (a, b)).trans h0.symm)
  let C : E →+ E := AddMonoidHom.mk' (fun v ↦ B v - B 0) hadd
  have hD : ∀ v, (A - C) v ∈ LinearMap.range (P y') := fun v ↦ by
    convert sub_mem (hmem v) (hmem 0) using 1
    simp only [C, sub_apply, AddMonoidHom.mk'_apply, map_zero]
    abel
  rw [sub_eq_zero.1 (addMonoidHom_eq_zero_of_forall_mem _ (A - C) hD)]
  exact hB.sub continuous_const

variable {Γ : Type*} [Monoid Γ] [MulAction Γ Y] (R : Γ → Y → E →+ E)
  (ρ : Representation ℤ Γ Λ) (hP : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))
  (b : Γ → Y → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
  (hb : ∀ (g : Γ) (y : Y), torusFamilyProjection P (b g y) = g • y)

/-- **Monodromy of an affine action.** Let a loop `γ₀` in the fibre over `y₀` be carried by a free
homotopy `H` in the total space to a loop `γ₁` in the fibre over `y₁`, and identify the fibre over
`y₁` back with the fibre over `y₀` by the affine map of `g` (`TauCeti.torusFamilyAffineMap`), so
that `g • y₁ = y₀`, through its restriction `φ`. Then the transported loop `φ ∘ γ₁` is marked by
`ρ g` applied to the marking of `γ₀`.

For a group `Γ` and a loop over `y₀` carried by a free homotopy to a loop over `h • y₀`, the
inverse action `g = h⁻¹` identifies the end fibre with the starting one, so the transport on the
marking is `ρ h⁻¹`; equivalently, a loop carried by a free homotopy to a loop over `g⁻¹ • y₀` and
then moved by the action of `g` has monodromy `ρ g`. -/
theorem torusFamilyMarking_singularHomologyMap_loopClass_of_homotopy {g : Γ} {y₀ y₁ : Y}
    {z₀ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}}
    {z₁ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁}}
    (γ₀ : Path z₀ z₀) (γ₁ : Path z₁ z₁)
    (H : letI := periodAddAction P; C(I × I, AddAction.orbitRel.Quotient Λ (Y × E)))
    (hH : ∀ s, H (0, s) = H (1, s)) (h₀ : ∀ t, (γ₀ t : _) = H (t, 0))
    (h₁ : ∀ t, (γ₁ t : _) = H (t, 1))
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}))
    (hφ : letI := periodAddAction P
      ∀ x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁},
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = torusFamilyAffineMap R P ρ hP b hb g x) :
    torusFamilyMarking P hcont hinj y₀
        (ContinuousMap.singularHomologyMap ℤ 1 φ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₁))) =
      ρ g (torusFamilyMarking P hcont hinj y₀ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₀))) := by
  obtain ⟨-, β, hβ⟩ := exists_torusFamilyFiber_eq_mk_of_affineMap P R ρ hP b hb φ hφ
  rw [torusFamilyMarking_singularHomologyMap_affineMap P hcont hinj R ρ hP b hb φ hφ
      (continuous_of_fiber_eq_mk P hcont hinj φ (R g y₁) β hβ),
    torusFamilyMarking_loopClass_eq_of_homotopy P hcont hinj γ₀ γ₁ H hH h₀ h₁]

end Monodromy

section PeriodLoop

variable {Y E : Type} [TopologicalSpace Y] [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
  [ContinuousSMul ℝ E] {Λ : Type*} [AddCommGroup Λ] (P : Y → Λ →ₗ[ℤ] E)

/-- The **period loop** of `l : Λ` in the fibre over `y`: the loop `t ↦ [y, t • P y l]`, based
at `[y, 0]`, which closes up because `P y l` is a period at `y`. Its marking is `l`
(`TauCeti.torusFamilyMarking_periodLoop`). -/
def torusFamilyPeriodLoop (y : Y) (l : Λ) :
    letI := periodAddAction P
    Path (⟨Quotient.mk _ (y, 0), torusFamilyProjection_mk P (y, 0)⟩ :
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})
      ⟨Quotient.mk _ (y, 0), torusFamilyProjection_mk P (y, 0)⟩ :=
  letI := periodAddAction P
  { toFun t := ⟨Quotient.mk _ (y, (t : ℝ) • P y l), torusFamilyProjection_mk P _⟩
    continuous_toFun := (continuous_quotient_mk'.comp (continuous_const.prodMk
      (continuous_subtypeVal.smul continuous_const))).subtype_mk _
    source' := by simp
    target' := by
      ext
      rw [Set.Icc.coe_one, one_smul, Quotient.eq, AddAction.orbitRel_apply,
        mem_orbit_periodAddAction_iff]
      exact ⟨rfl, by simp⟩ }

/-- The period loop at time `t` is the class of `(y, t • P y l)`. -/
theorem coe_torusFamilyPeriodLoop_apply (y : Y) (l : Λ) (t : I) :
    letI := periodAddAction P
    (torusFamilyPeriodLoop P y l t : AddAction.orbitRel.Quotient Λ (Y × E)) =
      Quotient.mk _ (y, (t : ℝ) • P y l) := (rfl)

variable [IsTopologicalAddGroup E] [SimplyConnectedSpace E]
  [∀ y, DiscreteTopology (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))

/-- The period loop of `l` is marked by `l`: its period displacement is `P y l`. -/
@[simp]
theorem torusFamilyMarking_periodLoop (y : Y) (l : Λ) :
    dsimp% (torusFamilyMarking P hcont hinj y
      (H₁AddEquivHomology ℤ _ (loopClass ℤ (torusFamilyPeriodLoop P y l)))) = l := by
  -- Normalize the homology carrier in the statement so this simp rule matches after simplification.
  change torusFamilyMarking P hcont hinj y
    (H₁AddEquivHomology ℤ _ (loopClass ℤ (torusFamilyPeriodLoop P y l))) = l
  refine hinj y ?_
  rw [torusFamilyMarking_loopClass P hcont hinj y _
    ⟨fun t ↦ (t : ℝ) • P y l, continuous_subtypeVal.smul continuous_const⟩
    (coe_torusFamilyPeriodLoop_apply P y l)]
  simp

/-- The inverse of the canonical marking sends `l` to the class of its period loop. -/
theorem torusFamilyMarking_symm_apply_eq_loopClass (y : Y) (l : Λ) :
    (torusFamilyMarking P hcont hinj y).symm l =
      H₁AddEquivHomology ℤ _ (loopClass ℤ (torusFamilyPeriodLoop P y l)) :=
  (LinearEquiv.symm_apply_eq _).2 (torusFamilyMarking_periodLoop P hcont hinj y l).symm

end PeriodLoop

section FlatMarking

variable {Y E : Type} [TopologicalSpace Y] [AddCommGroup E] [TopologicalSpace E]
  {Λ : Type*} [AddCommGroup Λ] (P : Y → Λ →ₗ[ℤ] E)

/-- A family of markings `μ y : H₁(T_y; ℤ) ≃ₗ[ℤ] Λ` of the fibres of a period family is **flat**
if loops in two fibres which are freely homotopic in the total space have the same marking: for
loops `γ₀` over `y₀` and `γ₁` over `y₁` and a map `H : I × I → (Y × E)/Λ` with
`H (·, 0) = γ₀`, `H (·, 1) = γ₁` and each `H (·, s)` a loop, `μ y₀ [γ₀] = μ y₁ [γ₁]`.

The canonical marking is flat (`TauCeti.isFlatTorusFamilyMarking_torusFamilyMarking`), and over
a path-connected base the flat markings are exactly its composites with automorphisms of `Λ`
(`TauCeti.isFlatTorusFamilyMarking_iff`). -/
def IsFlatTorusFamilyMarking
    (μ : ∀ y : Y, letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1
        ≃ₗ[ℤ] Λ) : Prop :=
  letI := periodAddAction P
  ∀ ⦃y₀ y₁ : Y⦄
    ⦃z₀ : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}⦄
    ⦃z₁ : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁}⦄
    (γ₀ : Path z₀ z₀) (γ₁ : Path z₁ z₁) (H : C(I × I, AddAction.orbitRel.Quotient Λ (Y × E))),
    (∀ s, H (0, s) = H (1, s)) → (∀ t, (γ₀ t : _) = H (t, 0)) → (∀ t, (γ₁ t : _) = H (t, 1)) →
      μ y₀ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₀)) =
        μ y₁ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₁))

variable {P}

/-- Composing a flat family of markings with an isomorphism `Λ ≃ₗ[ℤ] Λ` gives a flat family. -/
theorem IsFlatTorusFamilyMarking.trans
    {μ : ∀ y : Y, letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1
        ≃ₗ[ℤ] Λ}
    (hμ : IsFlatTorusFamilyMarking P μ) (e : Λ ≃ₗ[ℤ] Λ) :
    IsFlatTorusFamilyMarking P fun y ↦ (μ y).trans e :=
  fun _ _ _ _ γ₀ γ₁ H hH h₀ h₁ ↦ by
    simp only [LinearEquiv.trans_apply, hμ γ₀ γ₁ H hH h₀ h₁]

variable [IsTopologicalAddGroup E] [SimplyConnectedSpace E] [Module ℝ E] [ContinuousSMul ℝ E]
  [∀ y, DiscreteTopology (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))

/-- **A flat marking differs from the canonical one by an automorphism that is constant on each
path component.** For a flat family of markings `μ` and two points `y₀` and `y₁` joined by a path
in the base, the automorphisms `μ y ∘ (torusFamilyMarking y)⁻¹` of `Λ` at `y₀` and `y₁` agree. -/
theorem IsFlatTorusFamilyMarking.torusFamilyMarking_symm_trans_eq
    {μ : ∀ y : Y, letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1
        ≃ₗ[ℤ] Λ}
    (hμ : IsFlatTorusFamilyMarking P μ) {y₀ y₁ : Y} (h : Joined y₀ y₁) :
    (torusFamilyMarking P hcont hinj y₀).symm.trans (μ y₀) =
      (torusFamilyMarking P hcont hinj y₁).symm.trans (μ y₁) := by
  let _ := periodAddAction P
  let p := h.somePath
  ext l
  -- The period loops of `l` over the points `p s` of the path.
  let H : C(I × I, AddAction.orbitRel.Quotient Λ (Y × E)) :=
    ⟨fun x ↦ Quotient.mk _ (p x.2, (x.1 : ℝ) • P (p x.2) l),
      continuous_quotient_mk'.comp ((p.continuous.comp continuous_snd).prodMk
        ((continuous_subtypeVal.comp continuous_fst).smul
          ((hcont l).comp (p.continuous.comp continuous_snd))))⟩
  have hH : ∀ s, H (0, s) = H (1, s) := fun s ↦ by
    simp only [H, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, zero_smul, one_smul]
    rw [Quotient.eq, AddAction.orbitRel_apply, mem_orbit_periodAddAction_iff]
    exact ⟨rfl, by simp⟩
  simp only [LinearEquiv.trans_apply, torusFamilyMarking_symm_apply_eq_loopClass]
  exact hμ _ _ H hH (fun t ↦ by simp [H, p, coe_torusFamilyPeriodLoop_apply])
    (fun t ↦ by simp [H, p, coe_torusFamilyPeriodLoop_apply])

end FlatMarking

section MarkingChange

variable {Y E : Type} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Λ : Type*} [AddCommGroup Λ]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))

/-- The canonical marking is flat: this restates its trivial monodromy
(`TauCeti.torusFamilyMarking_loopClass_eq_of_homotopy`). -/
theorem isFlatTorusFamilyMarking_torusFamilyMarking :
    IsFlatTorusFamilyMarking P (torusFamilyMarking P hcont hinj) :=
  fun _ _ _ _ γ₀ γ₁ H hH h₀ h₁ ↦
    torusFamilyMarking_loopClass_eq_of_homotopy P hcont hinj γ₀ γ₁ H hH h₀ h₁

/-- **Change of marking by `Aut(Λ)`.** Over a path-connected base, a family of markings
`μ y : H₁(T_y; ℤ) ≃ₗ[ℤ] Λ` of the fibres is flat exactly when it is the canonical marking followed
by a single automorphism `e` of `Λ`, and then `e` is unique. Thus the flat markings form a torsor
under `Aut(Λ)`, with the canonical marking as base point. -/
theorem isFlatTorusFamilyMarking_iff [PathConnectedSpace Y]
    {μ : ∀ y : Y, letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1
        ≃ₗ[ℤ] Λ} :
    IsFlatTorusFamilyMarking P μ ↔
      ∃! e : Λ ≃ₗ[ℤ] Λ, ∀ y, μ y = (torusFamilyMarking P hcont hinj y).trans e := by
  have hμe : ∀ (y : Y) (e : Λ ≃ₗ[ℤ] Λ), μ y = (torusFamilyMarking P hcont hinj y).trans e ↔
      e = (torusFamilyMarking P hcont hinj y).symm.trans (μ y) := fun y e ↦ by
    constructor
    · rintro h
      ext
      simp [h]
    · rintro rfl
      ext
      simp
  constructor
  · intro hμ
    let y₀ : Y := Classical.arbitrary Y
    refine ⟨(torusFamilyMarking P hcont hinj y₀).symm.trans (μ y₀), fun y ↦ ?_, fun e he ↦ ?_⟩
    · rw [hμe, hμ.torusFamilyMarking_symm_trans_eq hcont hinj (PathConnectedSpace.joined y₀ y)]
    · exact (hμe y₀ e).1 (he y₀)
  · rintro ⟨e, he, -⟩
    have hμ : μ = fun y ↦ (torusFamilyMarking P hcont hinj y).trans e := funext he
    exact hμ ▸ (isFlatTorusFamilyMarking_torusFamilyMarking P hcont hinj).trans e

variable {Γ : Type*} [Monoid Γ] [MulAction Γ Y] (R : Γ → Y → E →+ E)
  (ρ : Representation ℤ Γ Λ) (hP : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))
  (b : Γ → Y → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
  (hb : ∀ (g : Γ) (y : Y), torusFamilyProjection P (b g y) = g • y)

/-- **Monodromy in an arbitrary marking.** In the setting of
`TauCeti.torusFamilyMarking_singularHomologyMap_loopClass_of_homotopy`, mark the fibre over `y₀`
by an arbitrary `ν : H₁(T_{y₀}; ℤ) ≃ₗ[ℤ] Λ` instead of the canonical marking. Writing `ν` as the
canonical marking followed by the automorphism `e` of `Λ`, the monodromy `ρ g` is replaced by its
conjugate `e ∘ ρ g ∘ e⁻¹`. -/
theorem apply_singularHomologyMap_loopClass_of_homotopy_eq_conj {g : Γ} {y₀ y₁ : Y}
    {z₀ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}}
    {z₁ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁}}
    (γ₀ : Path z₀ z₀) (γ₁ : Path z₁ z₁)
    (H : letI := periodAddAction P; C(I × I, AddAction.orbitRel.Quotient Λ (Y × E)))
    (hH : ∀ s, H (0, s) = H (1, s)) (h₀ : ∀ t, (γ₀ t : _) = H (t, 0))
    (h₁ : ∀ t, (γ₁ t : _) = H (t, 1))
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}))
    (hφ : letI := periodAddAction P
      ∀ x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁},
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = torusFamilyAffineMap R P ρ hP b hb g x)
    (ν : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀})).homology 1
        ≃ₗ[ℤ] Λ) :
    ν (ContinuousMap.singularHomologyMap ℤ 1 φ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₁))) =
      ((torusFamilyMarking P hcont hinj y₀).symm.trans ν).conj (ρ g)
        (ν (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₀))) := by
  have h := torusFamilyMarking_singularHomologyMap_loopClass_of_homotopy P hcont hinj R ρ hP b hb
    γ₀ γ₁ H hH h₀ h₁ φ hφ
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply, ← h, LinearEquiv.symm_apply_apply]

end MarkingChange

end TauCeti
