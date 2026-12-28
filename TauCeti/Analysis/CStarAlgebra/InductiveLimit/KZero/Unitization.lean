/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.KZero.Basic
public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.Unitization
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic

/-!
# Continuity of the `K₀`-group of nonunital C⋆-algebras

Let `f i j : A i → A j` be a directed system of C⋆-algebras, not assumed unital, with connecting
maps that need not be injective. This file proves that the operator `K₀`-group
`TauCeti.UnitizationKZero ℂ` of its limit is the colimit of those of the stages. The projection
`K₀`-group, which is the `K₀`-group only of unital algebras, is treated in
`TauCeti.Analysis.CStarAlgebra.InductiveLimit.KZero.Basic`; here it is applied to the unitizations
`(A i)⁺`, whose limit is the unitization of the limit
(`TauCeti.CStarInductiveLimit.unitizationEquiv`).

The statements are for a C⋆-algebra `B` with compatible star homomorphisms `g i : A i → B` whose
ranges have dense union and which kill only elements that die in the limit, that is, for `B`
isomorphic to the limit: every class in `K₀(B)` comes from some stage
(`TauCeti.CStarInductiveLimit.exists_unitizationKZero_map_eq`), and a class of a stage that
vanishes in `K₀(B)` already vanishes at a later stage
(`TauCeti.CStarInductiveLimit.exists_unitizationKZero_map_f_eq_zero_of_map_eq_zero`). In this form
they apply to an increasing family of C⋆-subalgebras of `B` with dense union
(`TauCeti.CStarInductiveLimit.unitizationKZero_map_bijective_of_forall`) as well as to
`TauCeti.CStarInductiveLimit A f` itself
(`TauCeti.CStarInductiveLimit.exists_unitizationKZero_map_of_eq`,
`TauCeti.CStarInductiveLimit.exists_unitizationKZero_map_f_eq_zero_of_map_of_eq_zero`).

For the limit itself these two statements say that the `K₀`-groups of the stages form a directed
system of abelian groups along the induced maps
(`TauCeti.CStarInductiveLimit.unitizationKZeroSystem`), and that the maps induced by the canonical
maps `of i : A i → L` assemble to an isomorphism from its direct limit

`TauCeti.CStarInductiveLimit.unitizationKZeroDirectLimitEquiv :
  AddCommGroup.DirectLimit (fun i ↦ UnitizationKZero ℂ (A i)) _ ≃+ UnitizationKZero ℂ L`,

sending the class of `y : K₀(A i)` to the image of `y` under `of i`.

## Main declarations

* `TauCeti.CStarInductiveLimit.unitizationKZeroSystem`: the directed system of `K₀`-groups.
* `TauCeti.CStarInductiveLimit.unitizationKZeroDirectLimitEquiv`: `lim K₀(A i) ≃+ K₀(L)`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  5.2.4 and 8.1.5.
-/

public section

noncomputable section

namespace TauCeti

namespace CStarInductiveLimit

open NonUnitalStarAlgHom (ofClass)

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {A : ι → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)] {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
  [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)]
  [∀ i j (h : i ≤ j), NonUnitalAlgHomClass (T h) ℂ (A i) (A j)]
  [∀ i j (h : i ≤ j), StarHomClass (T h) (A i) (A j)] [DirectedSystem A (f · · ·)] {B : Type*}
  [NonUnitalCStarAlgebra B] {g : ∀ i, A i →⋆ₙₐ[ℂ] B}

variable (hg : ∀ i j h a, g j (f i j h a) = g i a) (hg₀ : ∀ i a, g i a = 0 → of A f i a = 0)
  (hd : Dense (⋃ i, Set.range (g i)))

include hg hg₀ hd in
/-- On the stage `(A i)⁺`, the isomorphism `lim (A i)⁺ ≃ B⁺` induces on `K₀` the map of
`(g i)⁺`. -/
private theorem projectionKZero_mapEquiv_unitizationEquiv_map_of (i : ι)
    (y : ProjectionKZero (Unitization ℂ (A i))) :
    ProjectionKZero.mapEquiv (unitizationEquiv hg hg₀ hd).toStarRingEquiv
        (ProjectionKZero.map (NonUnitalStarRingHom.ofClass (of (fun i ↦ Unitization ℂ (A i))
          (fun i j h ↦ (Unitization.starMap (ofClass (f i j h))).toNonUnitalStarAlgHom) i)) y) =
      ProjectionKZero.map (NonUnitalStarRingHom.ofClass (Unitization.starMap (g i))) y := by
  rw [ProjectionKZero.mapEquiv_apply, ProjectionKZero.map_map]
  congr 2
  ext1 a
  exact unitizationEquiv_of hg hg₀ hd i a

include hg hg₀ hd in
/-- **Continuity of `K₀`, surjectivity.** Every class of `K₀(B)` comes from a stage. -/
theorem exists_unitizationKZero_map_eq (x : UnitizationKZero ℂ B) :
    ∃ i, ∃ y : UnitizationKZero ℂ (A i), UnitizationKZero.map (g i) y = x := by
  obtain ⟨i, y, hy⟩ := exists_projectionKZero_map_of_eq
    ((ProjectionKZero.mapEquiv (unitizationEquiv hg hg₀ hd).toStarRingEquiv).symm x)
  have h :
      ProjectionKZero.map (NonUnitalStarRingHom.ofClass (Unitization.starMap (g i))) y = x := by
    rw [AddEquiv.eq_symm_apply, projectionKZero_mapEquiv_unitizationEquiv_map_of] at hy
    exact hy
  refine ⟨i, ⟨y, ?_⟩, Subtype.ext ((UnitizationKZero.coe_map _ _).trans h)⟩
  rw [UnitizationKZero.mem_iff, ← UnitizationKZero.augmentation_map_starMap (g i), h]
  exact (UnitizationKZero.mem_iff _).1 x.property

include hg hg₀ hd in
/-- **Continuity of `K₀`, injectivity.** A class of `K₀(A i)` that vanishes in `K₀(B)` vanishes in
a later stage. -/
theorem exists_unitizationKZero_map_f_eq_zero_of_map_eq_zero {i : ι}
    {y : UnitizationKZero ℂ (A i)} (hy : UnitizationKZero.map (g i) y = 0) :
    ∃ j, ∃ h : i ≤ j, UnitizationKZero.map (ofClass (f i j h)) y = 0 := by
  obtain ⟨j, hij, hj⟩ := exists_projectionKZero_map_f_eq_zero_of_map_of_eq_zero
    (A := fun i ↦ Unitization ℂ (A i))
    (f := fun i j h ↦ (Unitization.starMap (ofClass (f i j h))).toNonUnitalStarAlgHom)
    (i := i) (y := (y : ProjectionKZero (Unitization ℂ (A i)))) <| by
      refine (injective_iff_map_eq_zero _).1
        (ProjectionKZero.mapEquiv (unitizationEquiv hg hg₀ hd).toStarRingEquiv).injective _ ?_
      rw [projectionKZero_mapEquiv_unitizationEquiv_map_of, ← UnitizationKZero.coe_map]
      exact congrArg Subtype.val hy
  exact ⟨j, hij, Subtype.ext ((UnitizationKZero.coe_map _ _).trans hj)⟩

/-- **Continuity of `K₀` for the C⋆-inductive limit, surjectivity.** Every class of `K₀` of the
limit comes from a stage. -/
theorem exists_unitizationKZero_map_of_eq
    (x : UnitizationKZero ℂ (CStarInductiveLimit A f)) :
    ∃ i, ∃ y : UnitizationKZero ℂ (A i), UnitizationKZero.map (of A f i) y = x :=
  exists_unitizationKZero_map_eq (fun _ _ h a ↦ of_f h a) (fun _ _ h ↦ h)
    (dense_iUnion_range_of A f) x

/-- **Continuity of `K₀` for the C⋆-inductive limit, injectivity.** A class of `K₀(A i)` that
vanishes in `K₀` of the limit vanishes in a later stage. -/
theorem exists_unitizationKZero_map_f_eq_zero_of_map_of_eq_zero {i : ι}
    {y : UnitizationKZero ℂ (A i)} (hy : UnitizationKZero.map (of A f i) y = 0) :
    ∃ j, ∃ h : i ≤ j, UnitizationKZero.map (ofClass (f i j h)) y = 0 :=
  exists_unitizationKZero_map_f_eq_zero_of_map_eq_zero (fun _ _ h a ↦ of_f h a)
    (fun _ _ h ↦ h) (dense_iUnion_range_of A f) hy

omit [DirectedSystem A (f · · ·)] in
/-- **Continuity of `K₀` along an increasing family of subalgebras.** Let `g i : A i → B` be
injective star homomorphisms, compatible with maps `f i j : A i → A j`, whose ranges have dense
union. If `c : C → B` factors through every `g i` by some `c' i : C → A i` inducing a bijection
on `K₀`, then `c` induces a bijection on `K₀`. -/
theorem unitizationKZero_map_bijective_of_forall {C : Type*} [NonUnitalCStarAlgebra C]
    (hg : ∀ i j h a, g j (f i j h a) = g i a) (hinj : ∀ i, Function.Injective (g i))
    (hd : Dense (⋃ i, Set.range (g i))) {c : C →⋆ₙₐ[ℂ] B} (c' : ∀ i, C →⋆ₙₐ[ℂ] A i)
    (hc : ∀ i, (g i).comp (c' i) = c)
    (hbij : ∀ i, Function.Bijective (UnitizationKZero.map (c' i))) :
    Function.Bijective (UnitizationKZero.map c) := by
  have : DirectedSystem A (f · · ·) :=
    { map_self := fun i x ↦ hinj i (hg i i le_rfl x)
      map_map := fun k j i hij hjk x ↦ hinj k (by rw [hg, hg, hg]) }
  have hg₀ (i : ι) (a : A i) (ha : g i a = 0) : of A f i a = 0 := by
    rw [(injective_iff_map_eq_zero _).1 (hinj i) a ha, map_zero]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have i : ι := Classical.arbitrary ι
    rw [← hc i, ← UnitizationKZero.map_map] at hx
    obtain ⟨j, h, hj⟩ := exists_unitizationKZero_map_f_eq_zero_of_map_eq_zero hg hg₀ hd hx
    refine (injective_iff_map_eq_zero _).1 (hbij j).1 x ?_
    rw [← hj, UnitizationKZero.map_map]
    congr 2
    ext a
    refine hinj j ?_
    rw [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass, hg]
    exact (DFunLike.congr_fun (hc j) a).trans (DFunLike.congr_fun (hc i) a).symm
  · intro x
    obtain ⟨i, y, rfl⟩ := exists_unitizationKZero_map_eq hg hg₀ hd x
    obtain ⟨z, rfl⟩ := (hbij i).2 y
    exact ⟨z, by rw [UnitizationKZero.map_map, hc]⟩

/-! ### The continuity isomorphism -/

section DirectLimit

omit [IsDirectedOrder ι] [Nonempty ι] [DirectedSystem A (f · · ·)] in
variable (A f) in
/-- The directed system of `K₀`-groups of a directed system of C⋆-algebras, along the maps induced
by the connecting maps. -/
def unitizationKZeroSystem (i j : ι) (h : i ≤ j) :
    UnitizationKZero ℂ (A i) →+ UnitizationKZero ℂ (A j) :=
  UnitizationKZero.map (ofClass (f i j h))

omit [IsDirectedOrder ι] [Nonempty ι] [DirectedSystem A (f · · ·)] in
theorem unitizationKZeroSystem_apply {i j : ι} (h : i ≤ j) (y : UnitizationKZero ℂ (A i)) :
    unitizationKZeroSystem A f i j h y = UnitizationKZero.map (ofClass (f i j h)) y :=
  (rfl)

/-- The maps induced on `K₀` by the canonical maps are compatible with the connecting maps. -/
@[simp]
theorem unitizationKZero_map_of_map_f {i j : ι} (hij : i ≤ j) (y : UnitizationKZero ℂ (A i)) :
    UnitizationKZero.map (of A f j) (UnitizationKZero.map (ofClass (f i j hij)) y) =
      UnitizationKZero.map (of A f i) y := by
  rw [UnitizationKZero.map_map]
  congr 2
  exact NonUnitalStarAlgHom.ext (of_f hij)

omit [IsDirectedOrder ι] [Nonempty ι] in
/-- The maps induced on `K₀` by the connecting maps compose. -/
@[simp]
theorem unitizationKZero_map_f_map_f {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k)
    (y : UnitizationKZero ℂ (A i)) :
    UnitizationKZero.map (ofClass (f j k hjk)) (UnitizationKZero.map (ofClass (f i j hij)) y) =
      UnitizationKZero.map (ofClass (f i k (hij.trans hjk))) y := by
  rw [UnitizationKZero.map_map]
  congr 2
  exact NonUnitalStarAlgHom.ext (DirectedSystem.map_map' f hij hjk)

omit [IsDirectedOrder ι] [Nonempty ι] in
/-- The `K₀`-groups of a directed system of C⋆-algebras form a directed system. -/
instance directedSystem_unitizationKZeroSystem :
    DirectedSystem (fun i ↦ UnitizationKZero ℂ (A i)) (unitizationKZeroSystem A f · · ·) where
  map_self i y := by
    have h : ofClass (f i i le_rfl) = NonUnitalStarAlgHom.id ℂ (A i) :=
      NonUnitalStarAlgHom.ext fun a ↦ DirectedSystem.map_self' f a
    rw [unitizationKZeroSystem_apply, h, UnitizationKZero.map_id, AddMonoidHom.id_apply]
  map_map {i j k} hij hjk y := by
    rw [unitizationKZeroSystem_apply, unitizationKZeroSystem_apply, unitizationKZeroSystem_apply,
      unitizationKZero_map_f_map_f]

variable [DecidableEq ι]

variable (A f) in
/-- The homomorphism `lim K₀(A i) → K₀(L)` induced by the canonical maps `of i : A i → L`. -/
def unitizationKZeroDirectLimitHom :
    AddCommGroup.DirectLimit (fun i ↦ UnitizationKZero ℂ (A i)) (unitizationKZeroSystem A f) →+
      UnitizationKZero ℂ (CStarInductiveLimit A f) :=
  AddCommGroup.DirectLimit.lift _ _ _ (fun i ↦ UnitizationKZero.map (of A f i))
    fun _ _ hij y ↦ unitizationKZero_map_of_map_f hij y

/-- The homomorphism `lim K₀(A i) → K₀(L)` sends the class of `y : K₀(A i)` to its image under
`of i`. -/
@[simp]
theorem unitizationKZeroDirectLimitHom_of (i : ι) (y : UnitizationKZero ℂ (A i)) :
    unitizationKZeroDirectLimitHom A f (AddCommGroup.DirectLimit.of _ _ i y) =
      UnitizationKZero.map (of A f i) y :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

/-- Every class of `K₀(L)` comes from a stage. -/
theorem unitizationKZeroDirectLimitHom_surjective :
    Function.Surjective (unitizationKZeroDirectLimitHom A f) := fun x ↦ by
  obtain ⟨i, y, rfl⟩ := exists_unitizationKZero_map_of_eq x
  exact ⟨_, unitizationKZeroDirectLimitHom_of i y⟩

/-- A class of a stage that vanishes in `K₀(L)` vanishes at a later stage. -/
theorem unitizationKZeroDirectLimitHom_injective :
    Function.Injective (unitizationKZeroDirectLimitHom A f) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih i y =>
    rw [unitizationKZeroDirectLimitHom_of] at hz
    obtain ⟨j, hij, hj⟩ := exists_unitizationKZero_map_f_eq_zero_of_map_of_eq_zero hz
    rw [← AddCommGroup.DirectLimit.of_f (G := fun i ↦ UnitizationKZero ℂ (A i)) hij,
      unitizationKZeroSystem_apply, hj, map_zero]

variable (A f) in
/-- **Continuity of `K₀`.** For a directed system of possibly nonunital C⋆-algebras, with connecting
maps that need not be injective, and its C⋆-inductive limit `L`, the maps induced by the canonical
maps `of i : A i → L` give an isomorphism `lim K₀(A i) ≃+ K₀(L)` from the direct limit of the
operator `K₀`-groups of the stages. -/
def unitizationKZeroDirectLimitEquiv :
    AddCommGroup.DirectLimit (fun i ↦ UnitizationKZero ℂ (A i)) (unitizationKZeroSystem A f) ≃+
      UnitizationKZero ℂ (CStarInductiveLimit A f) :=
  AddEquiv.ofBijective (unitizationKZeroDirectLimitHom A f)
    ⟨unitizationKZeroDirectLimitHom_injective, unitizationKZeroDirectLimitHom_surjective⟩

/-- The isomorphism `lim K₀(A i) ≃+ K₀(L)` sends the class of `y : K₀(A i)` to its image under
`of i`. -/
@[simp]
theorem unitizationKZeroDirectLimitEquiv_of (i : ι) (y : UnitizationKZero ℂ (A i)) :
    unitizationKZeroDirectLimitEquiv A f (AddCommGroup.DirectLimit.of _ _ i y) =
      UnitizationKZero.map (of A f i) y :=
  unitizationKZeroDirectLimitHom_of i y

/-- The inverse isomorphism sends the image of `y : K₀(A i)` to the class of `y`. -/
@[simp]
theorem unitizationKZeroDirectLimitEquiv_symm_map_of (i : ι) (y : UnitizationKZero ℂ (A i)) :
    (unitizationKZeroDirectLimitEquiv A f).symm (UnitizationKZero.map (of A f i) y) =
      AddCommGroup.DirectLimit.of _ _ i y :=
  (unitizationKZeroDirectLimitEquiv A f).symm_apply_eq.2
    (unitizationKZeroDirectLimitEquiv_of i y).symm

end DirectLimit

end CStarInductiveLimit

end TauCeti
