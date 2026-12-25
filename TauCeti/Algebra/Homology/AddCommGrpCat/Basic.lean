/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Homological complexes of abelian groups

Elementwise API for homological complexes in `AddCommGrpCat`: the square of the differential
vanishes on elements (`HomologicalComplex.addCommGrpCat_d_comp_d_apply`). This is the
`AddCommGrpCat` counterpart of `HomologicalComplex.d_comp_d_apply` for complexes of modules.

The cycles and homology of such a complex are described on elements as well: the inclusion of the
cycles is injective, an element killed by the differential is a cycle
(`HomologicalComplex.addCommGrpCatCyclesMk`,
`HomologicalComplex.addCommGrpCat_exists_iCycles_eq`), the class map onto the homology is
surjective and commutes with homology maps
(`HomologicalComplex.addCommGrpCat_homologyMap_homologyπ_apply`,
`HomologicalComplex.homologyMap_homologyπ_addCommGrpCatCyclesMk`), and a cycle has zero class
exactly when it is a boundary (`HomologicalComplex.addCommGrpCat_homologyπ_eq_zero_iff`). The
connecting map of a short exact sequence of complexes of abelian groups is computed on cycles
(`CategoryTheory.ShortComplex.ShortExact.addCommGrpCat_δ_homologyπ`). These are the
`AddCommGrpCat` counterparts of the corresponding lemmas for complexes of modules in
`TauCeti.Algebra.Homology.ModuleCat.Basic`.

On elements one can also say when a homology map vanishes
(`HomologicalComplex.addCommGrpCat_homologyMap_eq_zero_iff`), and run the diagram chase which
corrects a lift to a cycle (`HomologicalComplex.addCommGrpCat_exists_d_eq_zero_and_f_eq`).
-/

public section

open CategoryTheory

universe u

namespace HomologicalComplex

/-- In a complex of abelian groups the differential of a differential vanishes, on elements. -/
@[simp]
theorem addCommGrpCat_d_comp_d_apply {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex AddCommGrpCat c) (i j k : ι) (x : K.X i) :
    (K.d j k).hom ((K.d i j).hom x) = 0 := by
  rw [← AddCommGrpCat.comp_apply, K.d_comp_d, AddCommGrpCat.zero_apply]

section Homology

variable {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex AddCommGrpCat c) (n : ι)

/-- The inclusion of the degree-`n` cycles of a complex of abelian groups into its degree-`n` term
is injective. -/
lemma addCommGrpCat_iCycles_injective : Function.Injective (K.iCycles n).hom :=
  (AddCommGrpCat.mono_iff_injective _).1 inferInstance

variable {n} in
/-- An element `x` of `K.X n` killed by the differential `K.d n m` out of degree `n`, as a cycle
of degree `n`. -/
noncomputable def addCommGrpCatCyclesMk (x : K.X n) (m : ι) (hm : c.next n = m)
    (hx : (K.d n m).hom x = 0) : K.cycles n :=
  (K.sc n).abCyclesIso.inv ⟨x, by subst hm; exact hx⟩

variable {n} in
/-- The cycle `K.addCommGrpCatCyclesMk x m hm hx` has underlying element `x`. -/
@[simp]
lemma iCycles_addCommGrpCatCyclesMk (x : K.X n) (m : ι) (hm : c.next n = m)
    (hx : (K.d n m).hom x = 0) :
    (K.iCycles n).hom (K.addCommGrpCatCyclesMk x m hm hx) = x :=
  (K.sc n).abCyclesIso_inv_apply_iCycles _

variable {n} in
/-- In a complex of abelian groups, an element of degree `n` killed by the differential to degree
`c.next n` is the underlying element of a cycle. -/
lemma addCommGrpCat_exists_iCycles_eq {m : ι} (hm : c.next n = m) (x : K.X n)
    (hx : (K.d n m).hom x = 0) : ∃ z : K.cycles n, (K.iCycles n).hom z = x :=
  ⟨K.addCommGrpCatCyclesMk x m hm hx, K.iCycles_addCommGrpCatCyclesMk x m hm hx⟩

/-- The class map from the degree-`n` cycles of a complex of abelian groups onto its degree-`n`
homology is surjective. -/
lemma addCommGrpCat_homologyπ_surjective : Function.Surjective (K.homologyπ n).hom :=
  (AddCommGrpCat.epi_iff_surjective _).1 inferInstance

/-- The differential out of degree `n` of a complex of abelian groups kills every cycle of
degree `n`, on elements. -/
@[simp]
lemma addCommGrpCat_d_iCycles_apply (m : ι) (z : K.cycles n) :
    (K.d n m).hom ((K.iCycles n).hom z) = 0 := by
  rw [← AddCommGrpCat.comp_apply, K.iCycles_d, AddCommGrpCat.zero_apply]

/-- The underlying element of the cycle `K.toCycles m n y` is the boundary `K.d m n y`, on
elements of complexes of abelian groups. -/
@[simp]
lemma addCommGrpCat_iCycles_toCycles_apply (m : ι) (y : K.X m) :
    (K.iCycles n).hom ((K.toCycles m n).hom y) = (K.d m n).hom y := by
  rw [← AddCommGrpCat.comp_apply, toCycles_i]

/-- A chain map of complexes of abelian groups acts on cycles as it does on the underlying
elements. -/
@[simp]
lemma addCommGrpCat_iCycles_cyclesMap_apply {L : HomologicalComplex AddCommGrpCat c} (φ : K ⟶ L)
    (z : K.cycles n) :
    (L.iCycles n).hom ((cyclesMap φ n).hom z) = (φ.f n).hom ((K.iCycles n).hom z) := by
  rw [← AddCommGrpCat.comp_apply, cyclesMap_i, AddCommGrpCat.comp_apply]

/-- Homology maps commute with the class map from cycles, on elements of complexes of abelian
groups. -/
@[simp]
lemma addCommGrpCat_homologyMap_homologyπ_apply {L : HomologicalComplex AddCommGrpCat c}
    (φ : K ⟶ L) (z : K.cycles n) :
    (homologyMap φ n).hom ((K.homologyπ n).hom z) =
      (L.homologyπ n).hom ((cyclesMap φ n).hom z) := by
  rw [← AddCommGrpCat.comp_apply, homologyπ_naturality, AddCommGrpCat.comp_apply]

variable {K n} in
/-- A chain map of complexes of abelian groups sends the class of a cycle to the class of its
image. -/
lemma homologyMap_homologyπ_addCommGrpCatCyclesMk {L : HomologicalComplex AddCommGrpCat c}
    (φ : K ⟶ L) (x : K.X n) (m : ι) (hm : c.next n = m) (hx : (K.d n m).hom x = 0) :
    (homologyMap φ n).hom ((K.homologyπ n).hom (K.addCommGrpCatCyclesMk x m hm hx)) =
      (L.homologyπ n).hom (L.addCommGrpCatCyclesMk ((φ.f n).hom x) m hm (by
        rw [← AddCommGrpCat.comp_apply, φ.comm, AddCommGrpCat.comp_apply, hx, map_zero])) := by
  rw [addCommGrpCat_homologyMap_homologyπ_apply]
  congr 1
  apply L.addCommGrpCat_iCycles_injective
  rw [addCommGrpCat_iCycles_cyclesMap_apply, iCycles_addCommGrpCatCyclesMk,
    iCycles_addCommGrpCatCyclesMk]

variable {n} in
/-- A degree-`n` cycle of a complex of abelian groups has zero homology class exactly when it is a
boundary, the image of an element of the term of degree `c.prev n`. -/
lemma addCommGrpCat_homologyπ_eq_zero_iff {m : ι} (hm : c.prev n = m) (z : K.cycles n) :
    (K.homologyπ n).hom z = 0 ↔ ∃ y : K.X m, (K.d m n).hom y = (K.iCycles n).hom z := by
  have hS := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (K.toCycles m n) (K.homologyπ n) (K.toCycles_comp_homologyπ m n))
    (K.homologyIsCokernel m n hm)
  rw [ShortComplex.ab_exact_iff] at hS
  refine ⟨fun hz ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := hS z hz
    exact ⟨y, (K.addCommGrpCat_iCycles_toCycles_apply n m y).symm⟩
  · rw [← K.addCommGrpCat_iCycles_toCycles_apply n m y,
      (K.addCommGrpCat_iCycles_injective n).eq_iff] at hy
    rw [← hy, ← AddCommGrpCat.comp_apply, toCycles_comp_homologyπ, AddCommGrpCat.zero_apply]

/-- A chain map of complexes of abelian groups vanishes on the homology of degree `n` exactly when
it sends every cycle of degree `n` to a boundary, on elements. -/
lemma addCommGrpCat_homologyMap_eq_zero_iff {L : HomologicalComplex AddCommGrpCat c} (φ : K ⟶ L)
    {k m : ι} (hk : c.prev n = k) (hm : c.next n = m) :
    homologyMap φ n = 0 ↔
      ∀ z : K.X n, (K.d n m).hom z = 0 → ∃ v : L.X k, (L.d k n).hom v = (φ.f n).hom z := by
  refine ⟨fun hφ z hz ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := K.addCommGrpCat_exists_iCycles_eq hm z hz
    have hy : (L.homologyπ n).hom ((cyclesMap φ n).hom y) = 0 := by
      rw [← addCommGrpCat_homologyMap_homologyπ_apply, hφ, AddCommGrpCat.zero_apply]
    obtain ⟨v, hv⟩ := (L.addCommGrpCat_homologyπ_eq_zero_iff hk _).1 hy
    exact ⟨v, by rw [hv, addCommGrpCat_iCycles_cyclesMap_apply]⟩
  · ext x
    obtain ⟨y, rfl⟩ := K.addCommGrpCat_homologyπ_surjective n x
    obtain ⟨v, hv⟩ := h _ (K.addCommGrpCat_d_iCycles_apply n m y)
    rw [addCommGrpCat_homologyMap_homologyπ_apply, AddCommGrpCat.zero_apply]
    exact (L.addCommGrpCat_homologyπ_eq_zero_iff hk _).2
      ⟨v, by rw [hv, addCommGrpCat_iCycles_cyclesMap_apply]⟩

end Homology

/-- A diagram chase in complexes of abelian groups. Let `a : K₁ ⟶ K₂` and `b : K₂ ⟶ K₃` compose
to zero, with `a` injective in degree `l` and exact at `K₂` in degree `j`, and let `α`, `β`, `γ` be
compatible endomorphisms such that `α` sends the elements of degree `j` killed by the differential
to boundaries. If `c` is an element of `K₂` of degree `i` whose image in `K₃` is killed by the
differential, then `γ (b c)` is the image under `b` of an element of `K₂` killed by the
differential. -/
lemma addCommGrpCat_exists_d_eq_zero_and_f_eq {ι : Type*} {c' : ComplexShape ι}
    {K₁ K₂ K₃ : HomologicalComplex AddCommGrpCat c'} (a : K₁ ⟶ K₂) (b : K₂ ⟶ K₃)
    (α : K₁ ⟶ K₁) (β : K₂ ⟶ K₂) (γ : K₃ ⟶ K₃) (hab : a ≫ b = 0) (haβ : α ≫ a = a ≫ β)
    (hbγ : β ≫ b = b ≫ γ) {i j l : ι} (ha : Function.Injective (a.f l).hom)
    (hex : ∀ x : K₂.X j, (b.f j).hom x = 0 → ∃ z, (a.f j).hom z = x)
    (hα : ∀ z : K₁.X j, (K₁.d j l).hom z = 0 → ∃ v : K₁.X i, (K₁.d i j).hom v = (α.f j).hom z)
    (c : K₂.X i) (hc : (K₃.d i j).hom ((b.f i).hom c) = 0) :
    ∃ w : K₂.X i, (K₂.d i j).hom w = 0 ∧ (b.f i).hom w = (γ.f i).hom ((b.f i).hom c) := by
  obtain ⟨z, hz⟩ := hex ((K₂.d i j).hom c) ((Hom.comm_apply b i j c).symm.trans hc)
  have hdz : (K₁.d j l).hom z = 0 := by
    apply ha
    rw [map_zero, ← Hom.comm_apply a, hz, addCommGrpCat_d_comp_d_apply]
  obtain ⟨v, hv⟩ := hα z hdz
  refine ⟨(β.f i).hom c - (a.f i).hom v, ?_, ?_⟩
  · rw [map_sub, Hom.comm_apply β, Hom.comm_apply a, hv,
      ← hz, sub_eq_zero, ← AddCommGrpCat.comp_apply,
      ← AddCommGrpCat.comp_apply (α.f _), ← comp_f, ← comp_f, haβ]
  · have h₁ : (b.f i).hom ((a.f i).hom v) = 0 := by
      rw [← AddCommGrpCat.comp_apply, ← comp_f, hab, zero_f, AddCommGrpCat.zero_apply]
    rw [map_sub, h₁, sub_zero, ← AddCommGrpCat.comp_apply, ← comp_f, hbγ, comp_f,
      AddCommGrpCat.comp_apply]

end HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex AddCommGrpCat.{u} c)} (hS : S.ShortExact)

/-- **The connecting map of a short exact sequence of complexes of abelian groups, on classes.**
Let `z₃` be a cycle of `S.X₃` in degree `i`, `x₂` an element of `S.X₂` in degree `i` lifting it,
and `z₁` a cycle of `S.X₁` in degree `j` whose image in `S.X₂` is the differential of `x₂`. Then
the connecting map sends the class of `z₃` to the class of `z₁`. -/
theorem addCommGrpCat_δ_homologyπ (i j : ι) (hij : c.Rel i j) (z₃ : S.X₃.cycles i)
    (x₂ : S.X₂.X i) (hx₂ : (S.g.f i).hom x₂ = (S.X₃.iCycles i).hom z₃) (z₁ : S.X₁.cycles j)
    (hz₁ : (S.f.f j).hom ((S.X₁.iCycles j).hom z₁) = (S.X₂.d i j).hom x₂) :
    (hS.δ i j hij).hom ((S.X₃.homologyπ i).hom z₃) = (S.X₁.homologyπ j).hom z₁ := by
  -- Mathlib computes `δ` on morphisms out of `ULift ℤ`; we evaluate them at `1`.
  let e {A : AddCommGrpCat.{u}} (a : A) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A :=
    AddCommGrpCat.ofHom (uliftZMultiplesHom A a)
  have he {A : AddCommGrpCat.{u}} (a : A) : (e a).hom ⟨1⟩ = a := one_zsmul a
  have hext {A : AddCommGrpCat.{u}} {f g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A}
      (h : f.hom ⟨1⟩ = g.hom ⟨1⟩) : f = g :=
    AddCommGrpCat.hom_ext ((uliftZMultiplesHom A).symm.injective h)
  have h := congrArg (fun f ↦ f.hom ⟨1⟩) (hS.δ_eq' i j hij (e ((S.X₃.homologyπ i).hom z₃))
    (e ((S.X₂.pOpcycles i).hom x₂)) (e z₁) (hext ?_) (hext ?_))
  · simpa [he] using h
  · simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, he]
    rw [← AddCommGrpCat.comp_apply, HomologicalComplex.p_opcyclesMap, AddCommGrpCat.comp_apply,
      hx₂, ← AddCommGrpCat.comp_apply, ← HomologicalComplex.homology_π_ι,
      AddCommGrpCat.comp_apply]
  · simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, he]
    refine S.X₂.addCommGrpCat_iCycles_injective j ?_
    rw [HomologicalComplex.addCommGrpCat_iCycles_cyclesMap_apply, hz₁,
      ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
      HomologicalComplex.opcyclesToCycles_iCycles, HomologicalComplex.p_fromOpcycles]

end CategoryTheory.ShortComplex.ShortExact
