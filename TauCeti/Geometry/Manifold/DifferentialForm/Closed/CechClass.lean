/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Topology.Sheaves.Cech.CocycleClass
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# The Čech class of a closed two-form in `H¹(B; Z¹/Λ)`

Let `B` be a manifold modelled on a finite-dimensional space, `Λ b ≤ T*_b B` a family of
subgroups of its cotangent spaces, for instance the period lattices of a regular Lagrangian torus
fibration over `B`, and `Z¹/Λ` the presheaf of closed one-forms modulo `Λ`
(`TauCeti.closedFormModPresheaf J Λ`). A closed two-form `η` has local primitives `α i` on the
members of an open cover `(U i)` of `B`, and the classes `[α j - α i]` form its primitive cocycle
(`TauCeti.primitiveCocycle`), whose class in the Čech cohomology `H¹(U; Z¹/Λ)` of the cover does
not depend on the primitives. This file shows that its image in the Čech cohomology `H¹(B; Z¹/Λ)`
of `B`, the colimit over all open covers, does not depend on the cover either.

* **`Z¹/Λ` is a sheaf** (`TauCeti.closedFormModPresheaf.isSheaf`): its sections are the families
  of classes which near every point are the classes of a closed one-form, a local condition.
* **The class of `η`.** The class `[η]_Λ ∈ H¹(B; Z¹/Λ)` (`TauCeti.primitiveCechClass Λ η hη`) is
  the image of the class of the primitive cocycle of `η` on any open cover of `B` carrying local
  primitives, with any choice of primitives
  (`TauCeti.toCechCohomology_toHomology_primitiveCocycle`). Two such covers have a common
  refinement by the pairwise intersections, along which the primitive cocycles restrict to
  primitive cocycles (`TauCeti.cochainsMap₁_primitiveCochain`).
* **Vanishing.** Since `Z¹/Λ` is a sheaf, the map `H¹(U; Z¹/Λ) → H¹(B; Z¹/Λ)` is injective, so
  `[η]_Λ` vanishes exactly when the primitive cocycle of `η` on one, or any, cover is a coboundary
  (`TauCeti.primitiveCechClass_eq_zero_iff`).
* **Dependence on `η` and `Λ`.** The class is additive in `η`
  (`TauCeti.primitiveCechClass_add`), depends only on the de Rham class of `η`
  (`TauCeti.primitiveCechClass_eq_of_sub_mem_exactForms`), and is natural in `Λ`: for `Λ ≤ Λ'`
  the map induced by `Z¹/Λ → Z¹/Λ'` sends `[η]_Λ` to `[η]_Λ'`
  (`TauCeti.cechCohomology_map_primitiveCechClass`).
* **Injectivity of the Čech–de Rham map.** With `Λ = 0`, `Z¹/0` is the sheaf `Z¹` of closed
  one-forms, and `[η]_0 ∈ H¹(B; Z¹)` vanishes exactly when `η` is exact
  (`TauCeti.primitiveCechClass_bot_eq_zero_iff`): `H²_dR(B) → H¹(B; Z¹)` is injective.

For the pullback of the symplectic form along a section of a regular Lagrangian torus fibration,
with its period lattice, `[η]_Λ` is Duistermaat's Lagrangian class of the fibration, now as an
element of `H¹(B; Z¹/Λ)`.

## Main definitions

* `TauCeti.primitiveCechClass Λ η hη`: the class of a closed two-form `η` in `H¹(B; Z¹/Λ)`.

## Main results

* `TauCeti.closedFormModPresheaf.isSheaf`: `Z¹/Λ` is a sheaf.
* `TauCeti.toCechCohomology_toHomology_primitiveCocycle`: every cover with local primitives
  computes the class.
* `TauCeti.primitiveCechClass_eq_zero_iff`: the class vanishes exactly when the primitive cocycle
  on a given cover has zero class in the Čech cohomology of that cover.
* `TauCeti.primitiveCechClass_bot_eq_zero_iff`: with values in `Z¹`, the class vanishes exactly
  for exact forms.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the Lagrangian class in `H¹(B; Z¹/Λ)`).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Section 8 (the Čech–de Rham isomorphism).
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §12 (degree one Čech cohomology of a sheaf as a colimit over covers).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Set
open scoped ContDiff Manifold Topology

universe u v w

namespace TauCeti

variable {F : Type v} {H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J ∞ B] (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-! ### The sheaf property -/

namespace closedFormModPresheaf

/-- Lying in `TauCeti.closedFormModSections`, as a local predicate on families of classes. -/
private def localPredicate :
    TopCat.LocalPredicate fun b : TopCat.of B ↦ (TangentSpace J (b : B) →L[ℝ] ℝ) ⧸ Λ b where
  pred {V} τ := τ ∈ closedFormModSections J Λ (V : Set B)
  res {W V} i τ hτ := mem_closedFormModSections_iff.2 fun b ↦ by
    obtain ⟨α, hα, hτα⟩ := mem_closedFormModSections_iff.1 hτ ⟨b, i.le b.property⟩
    exact ⟨α, hα, (continuous_inclusion i.le).continuousAt.eventually hτα⟩
  locality {V} τ hτ := mem_closedFormModSections_iff.2 fun b ↦ by
    -- near `b`, the family is the restriction of a section over a smaller open `W`
    obtain ⟨W, hbW, i, hW⟩ := hτ b
    obtain ⟨α, hα, hτα⟩ := mem_closedFormModSections_iff.1 hW ⟨b, hbW⟩
    refine ⟨α, hα, ?_⟩
    rw [← (Opens.isOpenEmbedding_of_le i.le).map_nhds_eq ⟨b, hbW⟩, eventually_map]
    exact hτα

/-- The sections of `Z¹/Λ` over `V` are the families of classes satisfying the local
predicate. -/
private def sectionsEquiv (V : (Opens (TopCat.of B))ᵒᵖ) :
    (TopCat.subpresheafToTypes (localPredicate (J := J) Λ).toPrelocalPredicate).obj V ≃
      (closedFormModPresheaf J Λ ⋙ forget (ModuleCat.{max u v} ℤ)).obj V where
  toFun τ := mk τ.val τ.property
  invFun τ := ⟨val τ, mem_closedFormModSections_iff.2 (exists_eventually_val_eq τ)⟩
  left_inv _ := Subtype.ext (funext fun y ↦ val_mk _ _ y)
  right_inv _ := ext fun y ↦ val_mk _ _ y

private theorem val_sectionsEquiv {V : (Opens (TopCat.of B))ᵒᵖ}
    (τ : (TopCat.subpresheafToTypes (localPredicate (J := J) Λ).toPrelocalPredicate).obj V)
    (y : (V.unop : Set B)) : val (sectionsEquiv Λ V τ) y = τ.val y :=
  val_mk _ _ y

variable (J) in
/-- **`Z¹/Λ` is a sheaf**: its sections are the families of classes which near every point are
classes of a closed one-form, a local condition. -/
theorem isSheaf : TopCat.Presheaf.IsSheaf (closedFormModPresheaf J Λ) := by
  have : Limits.HasLimitsOfSize.{u, u} (ModuleCat.{max u v} ℤ) :=
    ModuleCat.hasLimitsOfSize.{u, u, max u v}
  have : Limits.ReflectsLimitsOfSize.{u, u} (forget (ModuleCat.{max u v} ℤ)) :=
    Limits.reflectsLimits_of_reflectsIsomorphisms
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{max u v} ℤ)) ?_
  -- the underlying presheaf of sets is the subsheaf cut out by the local predicate
  refine TopCat.Presheaf.isSheaf_of_iso (NatIso.ofComponents (fun V ↦ (sectionsEquiv Λ V).toIso)
    fun f ↦ ?_) (TopCat.subsheafToTypes (localPredicate Λ)).property
  refine ConcreteCategory.hom_ext _ _ fun τ ↦ ?_
  rw [types_comp_apply, types_comp_apply]
  -- both sides are the class of `τ` at the point `y` of the smaller open
  exact ext fun y ↦ (val_sectionsEquiv Λ _ y).trans ((val_sectionsEquiv Λ τ _).symm.trans
    (closedFormModPresheaf_map_apply J Λ f _ y).symm)

end closedFormModPresheaf

/-! ### Refining the primitive cocycle -/

section Refinement

variable {Λ} {ι κ : Type w} {U : ι → Opens (TopCat.of B)} {V : κ → Opens (TopCat.of B)}
  {α : ι → SmoothForm J B ℝ 1} {η : SmoothForm J B ℝ 2}
  (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
  (φ : Limits.FormalCoproduct.mk κ V ⟶ Limits.FormalCoproduct.mk ι U)

include hα in
/-- Local primitives `α i` of `η` on the `U i` restrict to local primitives `α (φ k)` on the
members `V k` of a refinement `φ`. -/
theorem mextDerivₗ_apply_eq_of_refinement :
    ∀ k, ∀ y ∈ V k, (mextDerivₗ J 1 (α (φ.f k))).val y = η.val y :=
  fun k y hy ↦ hα (φ.f k) y (leOfHom (φ.φ k) hy)

variable (Λ)

/-- **The primitive cochain is natural under refinement**: restricted along a refinement `φ`, the
primitive cochain of the primitives `α i` is the primitive cochain of the primitives `α (φ k)`. -/
@[simp]
theorem cochainsMap₁_primitiveCochain :
    Topology.CechOne.cochainsMap₁ φ (primitiveCochain Λ U α η hα) =
      primitiveCochain Λ V (fun k ↦ α (φ.f k)) η (mextDerivₗ_apply_eq_of_refinement hα φ) :=
  funext fun k ↦ funext fun l ↦ closedFormModPresheaf.ext fun y ↦ by
    rw [Topology.CechOne.cochainsMap₁_apply, closedFormModPresheaf_map_apply,
      primitiveCochain_apply, primitiveCochain_apply]

/-- The primitive cocycle is natural under refinement. -/
@[simp]
theorem cocyclesMap₁_primitiveCocycle :
    Topology.CechOne.cocyclesMap₁ φ (primitiveCocycle Λ hα) =
      primitiveCocycle Λ (mextDerivₗ_apply_eq_of_refinement hα φ) :=
  Subtype.ext <| by
    rw [Topology.CechOne.cocyclesMap₁_apply_coe, coe_primitiveCocycle, coe_primitiveCocycle,
      cochainsMap₁_primitiveCochain]

end Refinement

/-! ### The class in the Čech cohomology of `B` -/

section Class

variable {Λ} {η η' : SmoothForm J B ℝ 2}

/-- Two open covers with local primitives of the same two-form `η` give the same class in
`H¹(B; Z¹/Λ)`: both restrict to the cover by the pairwise intersections, where the restricted
primitive cocycles have the same class. -/
private theorem toCechCohomology_toHomology_primitiveCocycle_eq {ι κ : Type u}
    {U : ι → Opens (TopCat.of B)} {V : κ → Opens (TopCat.of B)} (hU : IsOpenCover U)
    (hV : IsOpenCover V) {α : ι → SmoothForm J B ℝ 1} {β : κ → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
    (hβ : ∀ k, ∀ y ∈ V k, (mextDerivₗ J 1 (β k)).val y = η.val y) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app (closedFormModPresheaf J Λ)
        (Topology.CechOne.toHomology _ U (primitiveCocycle Λ hα)) =
      (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 V hV).app (closedFormModPresheaf J Λ)
        (Topology.CechOne.toHomology _ V (primitiveCocycle Λ hβ)) := by
  -- the cover by the pairwise intersections refines both covers
  have hW : IsOpenCover fun p : ι × κ ↦ U p.1 ⊓ V p.2 := IsOpenCover.mk <| top_unique
    fun x _ ↦ by
      obtain ⟨i, hi⟩ := hU.exists_mem x
      obtain ⟨k, hk⟩ := hV.exists_mem x
      exact Opens.mem_iSup.2 ⟨(i, k), hi, hk⟩
  let φ : Limits.FormalCoproduct.mk _ (fun p : ι × κ ↦ U p.1 ⊓ V p.2) ⟶
      Limits.FormalCoproduct.mk _ U :=
    ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let ψ : Limits.FormalCoproduct.mk _ (fun p : ι × κ ↦ U p.1 ⊓ V p.2) ⟶
      Limits.FormalCoproduct.mk _ V :=
    ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  rw [← Topology.homologyMap_cechComplexMap_comp_toCechCohomology_app _ _ φ hU hW,
    ← Topology.homologyMap_cechComplexMap_comp_toCechCohomology_app _ _ ψ hV hW,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← Topology.CechOne.toHomology_cocyclesMap₁, ← Topology.CechOne.toHomology_cocyclesMap₁,
    cocyclesMap₁_primitiveCocycle, cocyclesMap₁_primitiveCocycle,
    toHomology_primitiveCocycle_eq]

variable [FiniteDimensional ℝ F] [T2Space B]

/-- A closed two-form has local primitives on an open cover of `B` indexed by its points. -/
private theorem exists_isOpenCover_primitive (hη : η.IsClosed) :
    ∃ (U : B → Opens (TopCat.of B)) (α : B → SmoothForm J B ℝ 1), IsOpenCover U ∧
      ∀ b, ∀ y ∈ U b, (mextDerivₗ J 1 (α b)).val y = η.val y := by
  obtain ⟨U, α, hU, hα⟩ := exists_primitiveCover hη
  exact ⟨U, α, IsOpenCover.mk (top_unique fun b _ ↦ Opens.mem_iSup.mpr ⟨b, hU b⟩), hα⟩

variable (Λ) in
/-- **The class of a closed two-form `η` in `H¹(B; Z¹/Λ)`**: the image in the Čech cohomology of
`B` of the class of the primitive cocycle `[α j - α i]` of local primitives `α i` of `η` on an open
cover of `B`. Every such cover and every choice of primitives give this class
(`TauCeti.toCechCohomology_toHomology_primitiveCocycle`). -/
def primitiveCechClass (η : SmoothForm J B ℝ 2) (hη : η.IsClosed) :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).obj
      (closedFormModPresheaf J Λ) :=
  (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 (exists_isOpenCover_primitive hη).choose
      (exists_isOpenCover_primitive hη).choose_spec.choose_spec.1).app _
    (Topology.CechOne.toHomology _ _
      (primitiveCocycle Λ (exists_isOpenCover_primitive hη).choose_spec.choose_spec.2))

variable (Λ) in
/-- **Every cover computes the class.** For local primitives `α i` of a closed two-form `η` on an
open cover `(U i)` of `B`, the image of the class of their primitive cocycle in `H¹(B; Z¹/Λ)` is
the class of `η`. -/
theorem toCechCohomology_toHomology_primitiveCocycle {ι : Type u} {U : ι → Opens (TopCat.of B)}
    (hU : IsOpenCover U) {α : ι → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y) (hη : η.IsClosed) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app (closedFormModPresheaf J Λ)
        (Topology.CechOne.toHomology _ U (primitiveCocycle Λ hα)) =
      primitiveCechClass Λ η hη :=
  toCechCohomology_toHomology_primitiveCocycle_eq hU _ hα _

/-- **The class vanishes exactly when the primitive cocycle is a coboundary**, on any open cover
carrying local primitives: since `Z¹/Λ` is a sheaf, `H¹(U; Z¹/Λ) → H¹(B; Z¹/Λ)` is injective. -/
theorem primitiveCechClass_eq_zero_iff {ι : Type u} {U : ι → Opens (TopCat.of B)}
    (hU : IsOpenCover U) {α : ι → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y) (hη : η.IsClosed) :
    primitiveCechClass Λ η hη = 0 ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J Λ) U (primitiveCocycle Λ hα) = 0 := by
  rw [← toCechCohomology_toHomology_primitiveCocycle Λ hU hα hη,
    Topology.CechOne.toHomology_eq_zero_iff]
  exact Topology.CechOne.toCechCohomology_toHomology_eq_zero_iff
    ⟨closedFormModPresheaf J Λ, closedFormModPresheaf.isSheaf J Λ⟩ hU (primitiveCocycle Λ hα)

/-- Two closed two-forms have local primitives on a common open cover of `B`, the cover by the
intersections of neighbourhoods carrying primitives of each. -/
private theorem exists_primitiveCover₂ (hη : η.IsClosed) (hη' : η'.IsClosed) :
    ∃ (U : B × B → Opens (TopCat.of B)) (α α' : B × B → SmoothForm J B ℝ 1), IsOpenCover U ∧
      (∀ p, ∀ y ∈ U p, (mextDerivₗ J 1 (α p)).val y = η.val y) ∧
        ∀ p, ∀ y ∈ U p, (mextDerivₗ J 1 (α' p)).val y = η'.val y := by
  obtain ⟨U, α, hU, hα⟩ := exists_primitiveCover hη
  obtain ⟨U', α', hU', hα'⟩ := exists_primitiveCover hη'
  exact ⟨fun p ↦ U p.1 ⊓ U' p.2, fun p ↦ α p.1, fun p ↦ α' p.2,
    IsOpenCover.mk (top_unique fun b _ ↦ Opens.mem_iSup.mpr ⟨(b, b), hU b, hU' b⟩),
    fun p y hy ↦ hα p.1 y hy.1, fun p y hy ↦ hα' p.2 y hy.2⟩

variable (Λ) in
/-- **The class is additive** in the closed two-form. -/
theorem primitiveCechClass_add (hη : η.IsClosed) (hη' : η'.IsClosed) :
    primitiveCechClass Λ (η + η') (hη.add hη') =
      primitiveCechClass Λ η hη + primitiveCechClass Λ η' hη' := by
  obtain ⟨U, α, α', hU, hα, hα'⟩ := exists_primitiveCover₂ hη hη'
  rw [← toCechCohomology_toHomology_primitiveCocycle Λ hU hα hη,
    ← toCechCohomology_toHomology_primitiveCocycle Λ hU hα' hη',
    ← toCechCohomology_toHomology_primitiveCocycle Λ hU (mextDerivₗ_add_eq_on_cover hα hα'),
    toHomology_primitiveCocycle_add, map_add]

variable (Λ) in
/-- **The class only depends on the de Rham class** of the closed two-form. -/
theorem primitiveCechClass_eq_of_sub_mem_exactForms (hη : η.IsClosed) (hη' : η'.IsClosed)
    (h : η' - η ∈ exactForms J B 2) :
    primitiveCechClass Λ η' hη' = primitiveCechClass Λ η hη := by
  obtain ⟨U, α, α', hU, hα, hα'⟩ := exists_primitiveCover₂ hη hη'
  rw [← toCechCohomology_toHomology_primitiveCocycle Λ hU hα hη,
    ← toCechCohomology_toHomology_primitiveCocycle Λ hU hα' hη',
    toHomology_primitiveCocycle_eq_of_sub_mem_exactForms Λ hα hα' h]

variable (Λ) in
/-- **The class of an exact two-form vanishes.** -/
theorem primitiveCechClass_eq_zero_of_mem_exactForms (hη : η.IsClosed)
    (h : η ∈ exactForms J B 2) : primitiveCechClass Λ η hη = 0 := by
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive hη
  rw [primitiveCechClass_eq_zero_iff hU hα]
  exact toHomology_primitiveCocycle_eq_zero_of_mem_exactForms Λ hα h

variable (Λ) in
/-- **The class is natural in the subgroups.** For `Λ ≤ Λ'`, the map `H¹(B; Z¹/Λ) → H¹(B; Z¹/Λ')`
induced by `Z¹/Λ → Z¹/Λ'` sends the class of `η` modulo `Λ` to its class modulo `Λ'`. For
`Λ = 0`: the class modulo `Λ'` is the image of the class of `η` in `H¹(B; Z¹)`. -/
theorem cechCohomology_map_primitiveCechClass
    {Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b)
    (hη : η.IsClosed) :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).map
        (closedFormModPresheafMap J hΛ) (primitiveCechClass Λ η hη) =
      primitiveCechClass Λ' η hη := by
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive hη
  rw [← toCechCohomology_toHomology_primitiveCocycle Λ hU hα hη,
    ← toCechCohomology_toHomology_primitiveCocycle Λ' hU hα hη,
    ← homologyMap_toHomology_primitiveCocycle hΛ hα, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply]
  -- the structure maps of a cover are natural in the presheaf
  exact ConcreteCategory.congr_hom
    ((Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U _).naturality _).symm _

variable (J) in
/-- **Injectivity of the Čech–de Rham map in degree two.** The class of a closed two-form `η` in
the Čech cohomology `H¹(B; Z¹)` of `B` with values in the sheaf `Z¹` of closed one-forms vanishes
exactly when `η` is exact. -/
theorem primitiveCechClass_bot_eq_zero_iff (hη : η.IsClosed) :
    primitiveCechClass (fun _ ↦ ⊥) η hη = 0 ↔ η ∈ exactForms J B 2 := by
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive hη
  rw [primitiveCechClass_eq_zero_iff hU hα]
  exact toHomology_primitiveCocycle_bot_eq_zero_iff J hU.exists_mem hα

end Class

end TauCeti
