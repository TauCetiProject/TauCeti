/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.KZero.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic
public import TauCeti.Analysis.CStarAlgebra.Unitization

/-!
# Continuity of the `K₀`-group of nonunital C⋆-algebras

Let `f i j : A i → A j` be a directed system of C⋆-algebras, not assumed unital, with connecting
maps that need not be injective. This file proves that the operator `K₀`-group
`TauCeti.UnitizationKZero ℂ` of its limit is the colimit of those of the stages. The projection
`K₀`-group, which is the `K₀`-group only of unital algebras, is treated in
`TauCeti.Analysis.CStarAlgebra.InductiveLimit.KZero.Basic`; here it is applied to the unitizations
`(A i)⁺`, whose limit is the unitization of the limit.

The statements are for a C⋆-algebra `B` with compatible star homomorphisms `g i : A i → B` whose
ranges have dense union and which kill only elements that die in the limit, that is, for `B`
isomorphic to the limit. In this form they apply to an increasing family of C⋆-subalgebras of `B`
with dense union (`TauCeti.CStarInductiveLimit.unitizationKZero_map_bijective_of_forall`) as well
as to
`TauCeti.CStarInductiveLimit A f` itself
(`TauCeti.CStarInductiveLimit.exists_unitizationKZero_map_of_eq`,
`TauCeti.CStarInductiveLimit.exists_unitizationKZero_map_f_eq_zero_of_map_of_eq_zero`).

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  5.2.4 and 8.1.5.
-/

public section

noncomputable section

namespace TauCeti

namespace CStarInductiveLimit

open NonUnitalStarRingHom (ofClass)

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {A : ι → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)] {f : ∀ i j, i ≤ j → A i →⋆ₙₐ[ℂ] A j}
  [DirectedSystem A (f · · ·)] {B : Type*} [NonUnitalCStarAlgebra B] {g : ∀ i, A i →⋆ₙₐ[ℂ] B}

omit [IsDirectedOrder ι] [Nonempty ι] in
/-- The unitizations of a directed system form a directed system. -/
private theorem directedSystem_starMap :
    DirectedSystem (fun i ↦ Unitization ℂ (A i))
      (fun i j h ↦ ⇑(Unitization.starMap (f i j h)).toNonUnitalStarAlgHom) where
  map_self i x := by
    ext
    · simp
    · simpa using DirectedSystem.map_self (f := (f · · ·)) x.snd
  map_map k j i hij hjk x := by
    ext
    · simp
    · simpa using DirectedSystem.map_map (f := (f · · ·)) hij hjk x.snd

variable (hg : ∀ i j h a, g j (f i j h a) = g i a) (hg₀ : ∀ i a, g i a = 0 → of A f i a = 0)
  (hd : Dense (⋃ i, Set.range (g i)))

include hg hg₀ hd in
/-- The unitization of `B` is the limit of the unitizations of the stages. -/
private theorem exists_starAlgEquiv_starMap :
    letI := directedSystem_starMap (f := f)
    ∃ e : CStarInductiveLimit (fun i ↦ Unitization ℂ (A i))
        (fun i j h ↦ (Unitization.starMap (f i j h)).toNonUnitalStarAlgHom) ≃⋆ₐ[ℂ]
          Unitization ℂ B,
      ∀ i a, e (of _ _ i a) = Unitization.starMap (g i) a := by
  let := directedSystem_starMap (f := f)
  let G (i : ι) := (Unitization.starMap (g i)).toNonUnitalStarAlgHom
  have hG : ∀ i j h a, G j ((Unitization.starMap (f i j h)).toNonUnitalStarAlgHom a) = G i a := by
    intro i j h a
    ext <;> simp [G, hg]
  refine ⟨.ofBijective (lift G hG) ⟨(lift_injective_iff G hG).2 fun i a ha ↦ ?_,
    Set.range_eq_univ.1 ?_⟩,
    fun i a ↦ lift_of G hG i a⟩
  · -- an element of the kernel has scalar part zero and dies in the limit
    obtain ⟨hr, hx⟩ : a.fst = 0 ∧ g i a.snd = 0 :=
      ⟨by simpa [G] using congrArg (fun u : Unitization ℂ B ↦ u.fst) ha,
        by simpa [G] using congrArg (fun u : Unitization ℂ B ↦ u.snd) ha⟩
    refine of_eq_zero_iff.2 fun ε hε ↦ ?_
    obtain ⟨j, h, hj⟩ := of_eq_zero_iff.1 (hg₀ i _ hx) ε hε
    refine ⟨j, h, ?_⟩
    have : Unitization.starMap (f i j h) a = (f i j h a.snd : A j) := by ext <;> simp [hr]
    exact (congrArg norm this).trans_lt (by rwa [Unitization.norm_inr])
  · rw [range_lift]
    refine dense_iff_closure_eq.1 fun x ↦ ?_
    have hc : Continuous fun b : B ↦ (algebraMap ℂ (Unitization ℂ B) x.fst + b) :=
      continuous_const.add Unitization.continuous_inr
    have hx : algebraMap ℂ (Unitization ℂ B) x.fst + x.snd = x := by ext <;> simp
    rw [← hx]
    refine map_mem_closure
      (f := fun b : B ↦ (algebraMap ℂ (Unitization ℂ B) x.fst + b)) hc (hd x.snd) fun b hb ↦ ?_
    obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.1 hb
    refine Set.mem_iUnion.2 ⟨i, algebraMap ℂ _ x.fst + a, ?_⟩
    ext <;> simp [G]

include hg hg₀ hd in
/-- **Continuity of `K₀`, surjectivity.** Every class of `K₀(B)` comes from a stage. -/
theorem exists_unitizationKZero_map_eq (x : UnitizationKZero ℂ B) :
    ∃ i, ∃ y : UnitizationKZero ℂ (A i), UnitizationKZero.map (g i) y = x := by
  let := directedSystem_starMap (f := f)
  obtain ⟨e, he⟩ := exists_starAlgEquiv_starMap hg hg₀ hd
  obtain ⟨i, y, hy⟩ := exists_projectionKZero_map_of_eq
    ((ProjectionKZero.mapEquiv e.toStarRingEquiv).symm x)
  have h : ProjectionKZero.map (ofClass (Unitization.starMap (g i))) y = x := by
    rw [AddEquiv.eq_symm_apply, ProjectionKZero.mapEquiv_apply, ProjectionKZero.map_map] at hy
    rw [← hy]
    congr 2
    ext1 a
    exact (he i a).symm
  refine ⟨i, ⟨y, ?_⟩, Subtype.ext ((UnitizationKZero.coe_map _ _).trans h)⟩
  rw [UnitizationKZero.mem_iff, ← UnitizationKZero.augmentation_map_starMap (g i), h]
  exact (UnitizationKZero.mem_iff _).1 x.property

include hg hg₀ hd in
/-- **Continuity of `K₀`, injectivity.** A class of `K₀(A i)` that vanishes in `K₀(B)` vanishes in
a later stage. -/
theorem exists_unitizationKZero_map_eq_zero {i : ι} {y : UnitizationKZero ℂ (A i)}
    (hy : UnitizationKZero.map (g i) y = 0) :
    ∃ j, ∃ h : i ≤ j, UnitizationKZero.map (f i j h) y = 0 := by
  let := directedSystem_starMap (f := f)
  obtain ⟨e, he⟩ := exists_starAlgEquiv_starMap hg hg₀ hd
  obtain ⟨j, hij, hj⟩ := exists_projectionKZero_map_f_eq_zero_of_map_of_eq_zero
    (A := fun i ↦ Unitization ℂ (A i))
    (f := fun i j h ↦ (Unitization.starMap (f i j h)).toNonUnitalStarAlgHom)
    (i := i) (y := (y : ProjectionKZero (Unitization ℂ (A i)))) <| by
      refine (injective_iff_map_eq_zero _).1
        (ProjectionKZero.mapEquiv e.toStarRingEquiv).injective _ ?_
      rw [ProjectionKZero.mapEquiv_apply, ProjectionKZero.map_map]
      refine Eq.trans ?_ (congrArg Subtype.val hy)
      rw [UnitizationKZero.coe_map]
      congr 2
      ext1 a
      exact he i a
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
    ∃ j, ∃ h : i ≤ j, UnitizationKZero.map (f i j h) y = 0 :=
  exists_unitizationKZero_map_eq_zero (fun _ _ h a ↦ of_f h a) (fun _ _ h ↦ h)
    (dense_iUnion_range_of A f) hy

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
    obtain ⟨j, h, hj⟩ := exists_unitizationKZero_map_eq_zero hg hg₀ hd hx
    refine (injective_iff_map_eq_zero _).1 (hbij j).1 x ?_
    rw [← hj, UnitizationKZero.map_map]
    congr 2
    ext a
    refine hinj j ?_
    rw [NonUnitalStarAlgHom.comp_apply, hg]
    exact (DFunLike.congr_fun (hc j) a).trans (DFunLike.congr_fun (hc i) a).symm
  · intro x
    obtain ⟨i, y, rfl⟩ := exists_unitizationKZero_map_eq hg hg₀ hd x
    obtain ⟨z, rfl⟩ := (hbij i).2 y
    exact ⟨z, by rw [UnitizationKZero.map_map, hc]⟩

end CStarInductiveLimit

end TauCeti
