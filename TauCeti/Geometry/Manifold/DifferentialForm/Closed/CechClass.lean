/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Topology.Sheaves.Cech.Cocycle.Class
import TauCeti.Topology.Sets.OpenCover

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

* **The class of `η`.** The class `[η]_Λ ∈ H¹(B; Z¹/Λ)` (`TauCeti.primitiveCechClass Λ η hη`) is
  the image of the class of the primitive cocycle of `η` on any open cover of `B` carrying local
  primitives, with any choice of primitives
  (`TauCeti.toCechCohomology_toHomology_primitiveCocycle`). Two such covers have a common
  refinement by the pairwise intersections, along which the primitive cocycles restrict to
  primitive cocycles (`TauCeti.cochainsMap₁_primitiveCochain`).
* **Vanishing.** Since `Z¹/Λ` is a sheaf (`TauCeti.closedFormModPresheaf.isSheaf`), the map
  `H¹(U; Z¹/Λ) → H¹(B; Z¹/Λ)` is injective, so `[η]_Λ` vanishes exactly when the primitive cocycle
  of `η` on one, or any, cover is a coboundary (`TauCeti.primitiveCechClass_eq_zero_iff`).
* **Dependence on `η` and `Λ`.** The class is additive in `η`
  (`TauCeti.primitiveCechClass_add`, `TauCeti.primitiveCechClass_zero`,
  `TauCeti.primitiveCechClass_neg`, `TauCeti.primitiveCechClass_sub`), depends only on the de Rham
  class of `η` (`TauCeti.primitiveCechClass_eq_of_sub_mem_exactForms`), and is natural in `Λ`:
  for `Λ ≤ Λ'` the map induced by `Z¹/Λ → Z¹/Λ'` sends `[η]_Λ` to `[η]_Λ'`
  (`TauCeti.cechCohomology_map_primitiveCechClass`).
* **The map on de Rham cohomology.** Since `[η]_Λ` only depends on the de Rham class of `η` and is
  additive, it defines an additive map `H²_dR(B) → H¹(B; Z¹/Λ)`
  (`TauCeti.primitiveCechClassHom Λ`), natural in `Λ`
  (`TauCeti.cechCohomology_map_primitiveCechClassHom`).
* **Injectivity of the Čech–de Rham map.** With `Λ = 0`, `Z¹/0` is the sheaf `Z¹` of closed
  one-forms, and `[η]_0 ∈ H¹(B; Z¹)` vanishes exactly when `η` is exact
  (`TauCeti.primitiveCechClass_bot_eq_zero_iff`): `H²_dR(B) → H¹(B; Z¹)` is injective
  (`TauCeti.primitiveCechClassHom_bot_injective`). It is also surjective, so an isomorphism, on a
  σ-compact manifold (`TauCeti.deRhamCohomologyTwoEquivCech`, in
  `TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham`).

For the pullback of the symplectic form along a section of a regular Lagrangian torus fibration,
with its period lattice, `[η]_Λ` is Duistermaat's Lagrangian class of the fibration, now as an
element of `H¹(B; Z¹/Λ)`.

## Main definitions

* `TauCeti.primitiveCechClass Λ η hη`: the class of a closed two-form `η` in `H¹(B; Z¹/Λ)`.
* `TauCeti.primitiveCechClassHom Λ`: the induced additive map `H²_dR(B) → H¹(B; Z¹/Λ)`.

## Main results

* `TauCeti.toCechCohomology_toHomology_primitiveCocycle`: every cover with local primitives
  computes the class.
* `TauCeti.primitiveCechClass_eq_zero_iff`: the class vanishes exactly when the primitive cocycle
  on a given cover has zero class in the Čech cohomology of that cover.
* `TauCeti.primitiveCechClass_bot_eq_zero_iff`: with values in `Z¹`, the class vanishes exactly
  for exact forms.
* `TauCeti.cechCohomology_map_primitiveCechClassHom`: the map modulo `Λ'` is the map modulo `Λ`
  followed by the map induced by `Z¹/Λ → Z¹/Λ'`, for `Λ ≤ Λ'`.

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
  have hW := hU.inf hV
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
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive hη
  obtain ⟨U', α', hU', hα'⟩ := exists_isOpenCover_primitive hη'
  exact ⟨fun p ↦ U p.1 ⊓ U' p.2, fun p ↦ α p.1, fun p ↦ α' p.2, hU.inf hU',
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
/-- The class of the zero two-form vanishes. -/
@[simp]
theorem primitiveCechClass_zero :
    primitiveCechClass Λ (0 : SmoothForm J B ℝ 2) SmoothForm.isClosed_zero = 0 :=
  primitiveCechClass_eq_zero_of_mem_exactForms Λ _ (zero_mem _)

variable (Λ) in
/-- The class of `-η` is the negative of the class of `η`. -/
theorem primitiveCechClass_neg (hη : η.IsClosed) :
    primitiveCechClass Λ (-η) hη.neg = -primitiveCechClass Λ η hη := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← primitiveCechClass_add]
  exact primitiveCechClass_eq_zero_of_mem_exactForms Λ _
    (by rw [neg_add_cancel]; exact zero_mem _)

variable (Λ) in
/-- The class of `η - η'` is the difference of the classes. -/
theorem primitiveCechClass_sub (hη : η.IsClosed) (hη' : η'.IsClosed) :
    primitiveCechClass Λ (η - η') (hη.sub hη') =
      primitiveCechClass Λ η hη - primitiveCechClass Λ η' hη' := by
  rw [eq_sub_iff_add_eq, ← primitiveCechClass_add]
  exact primitiveCechClass_eq_of_sub_mem_exactForms Λ _ _
    (by rw [sub_add_cancel, sub_self]; exact zero_mem _)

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

/-! ### The class map on de Rham cohomology -/

section DeRham

variable [FiniteDimensional ℝ F] [T2Space B]

/-- Closed two-forms with the same de Rham class have the same class modulo `Λ`. -/
private theorem primitiveCechClass_eq_of_mk_eq {φ ψ : closedForms J B 2}
    (h : deRhamCohomology.mk J 2 φ = deRhamCohomology.mk J 2 ψ) :
    primitiveCechClass Λ φ.val (SmoothForm.mem_closedForms_iff_isClosed.1 φ.property) =
      primitiveCechClass Λ ψ.val (SmoothForm.mem_closedForms_iff_isClosed.1 ψ.property) := by
  refine primitiveCechClass_eq_of_sub_mem_exactForms Λ _ _ ?_
  rwa [← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff, Submodule.coe_sub] at h

/-- **The class map on de Rham cohomology** `H²_dR(B) → H¹(B; Z¹/Λ)`: the class of a closed
two-form `η` goes to the class `[η]_Λ` of its primitive cocycle
(`TauCeti.primitiveCechClassHom_mk`). For `Λ = 0` it is an isomorphism onto `H¹(B; Z¹)` on a
σ-compact manifold (`TauCeti.deRhamCohomologyTwoEquivCech`), and for every `Λ` it is that
isomorphism followed by the map induced by `Z¹ → Z¹/Λ`
(`TauCeti.cechCohomology_map_primitiveCechClassHom`). -/
def primitiveCechClassHom :
    deRhamCohomology J B 2 →+
      (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).obj
        (closedFormModPresheaf J Λ) :=
  -- evaluated on representatives: the additive structure of the submodule `closedForms` does not
  -- unify with the one `AddMonoidHom.liftOfSurjective` expects, as `closedForms` is not exposed
  AddMonoidHom.mk' (fun c ↦ primitiveCechClass Λ
      (Function.surjInv (deRhamCohomology.mk_surjective J 2) c).val
      (SmoothForm.mem_closedForms_iff_isClosed.1
        (Function.surjInv (deRhamCohomology.mk_surjective J 2) c).property))
    fun c d ↦ by
      have hsurj := deRhamCohomology.mk_surjective J (M := B) 2
      have hsum := map_add (deRhamCohomology.mk J (M := B) 2) (Function.surjInv hsurj c)
        (Function.surjInv hsurj d)
      rw [Function.surjInv_eq hsurj, Function.surjInv_eq hsurj,
        ← Function.surjInv_eq hsurj (c + d)] at hsum
      rw [primitiveCechClass_eq_of_mk_eq Λ hsum.symm, ← primitiveCechClass_add]
      -- the coercion of a sum of closed forms is the sum of the coercions
      congr 1

/-- The class map sends the de Rham class of a closed two-form `η` to `[η]_Λ`. -/
@[simp]
theorem primitiveCechClassHom_mk (φ : closedForms J B 2) :
    primitiveCechClassHom Λ (deRhamCohomology.mk J 2 φ) =
      primitiveCechClass Λ φ.val (SmoothForm.mem_closedForms_iff_isClosed.1 φ.property) := by
  rw [primitiveCechClassHom, AddMonoidHom.mk'_apply]
  exact primitiveCechClass_eq_of_mk_eq Λ
    (Function.surjInv_eq (deRhamCohomology.mk_surjective J 2) (deRhamCohomology.mk J 2 φ))

/-- **The class map is natural in the subgroups.** For `Λ ≤ Λ'`, the map
`H¹(B; Z¹/Λ) → H¹(B; Z¹/Λ')` induced by `Z¹/Λ → Z¹/Λ'` sends the image of a de Rham class modulo
`Λ` to its image modulo `Λ'`. For `Λ = 0`: the class map modulo `Λ'` factors through `H¹(B; Z¹)`. -/
theorem cechCohomology_map_primitiveCechClassHom
    {Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b)
    (c : deRhamCohomology J B 2) :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).map
        (closedFormModPresheafMap J hΛ) (primitiveCechClassHom Λ c) =
      primitiveCechClassHom Λ' c := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective J 2 c
  rw [primitiveCechClassHom_mk, primitiveCechClassHom_mk,
    cechCohomology_map_primitiveCechClass Λ hΛ]

variable (J) in
/-- **The Čech–de Rham map is injective in degree two**: a de Rham class of degree two whose class
in `H¹(B; Z¹)` vanishes is zero. -/
theorem primitiveCechClassHom_bot_injective :
    Function.Injective (primitiveCechClassHom (J := J) (B := B) fun _ ↦ ⊥) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective J 2 c
  rw [primitiveCechClassHom_mk, primitiveCechClass_bot_eq_zero_iff] at hc
  rwa [deRhamCohomology.mk_eq_zero_iff]

end DeRham

end TauCeti
