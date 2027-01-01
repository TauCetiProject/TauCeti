/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Linear.Yoneda
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

/-!
# Detecting acyclicity and quasi-isomorphisms on the functors `Hom(G, -)`

A complex in an abelian category is acyclic if all its complexes of abelian groups
`Hom(G, -)` are acyclic for `G` in a separating family. A cycle from `G` is then a boundary,
so its class in homology vanishes; separation makes the homology projection zero.
This criterion applies to any complex shape and needs no exactness of the functors `Hom(G, -)`.

If all objects `G` are allowed, the category need not be abelian, and the criterion holds for
morphisms and one degree at a time: in a preadditive category, a morphism `φ : K ⟶ L` of complexes
with homology in degree `i` is a quasi-isomorphism in degree `i` if all the maps `Hom(G, φ)` are
(`HomologicalComplex.quasiIsoAt_of_forall_linearCoyoneda`). The inverse on homology comes from
lifting the inclusion of the cycles of `L` to a cycle of `K`, up to a boundary.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe v u

namespace HomologicalComplex

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- A morphism to the cycles which is a boundary in the complex vanishes in homology. -/
private lemma comp_homologyπ_eq_zero {i j : ι} [K.HasHomology i] {G : C} {x : G ⟶ K.cycles i}
    {a : G ⟶ K.X j} (h : a ≫ K.d j i = x ≫ K.iCycles i) : x ≫ K.homologyπ i = 0 := by
  have hx : x = K.liftCycles (x ≫ K.iCycles i) (c.next i) rfl (by simp) := by
    simp [← cancel_mono (K.iCycles i)]
  rw [hx]
  exact K.liftCycles_homologyπ_eq_zero_of_boundary _ _ rfl a h.symm

/-- **Quasi-isomorphisms can be tested on the functors `Hom(G, -)`.** In a preadditive category, a
morphism `φ` of complexes with homology in degree `i` is a quasi-isomorphism in degree `i` if its
images under the functors `Hom(G, -)`, for all objects `G`, are. These functors need not be
exact. -/
theorem quasiIsoAt_of_forall_linearCoyoneda (φ : K ⟶ L) (i : ι) [K.HasHomology i]
    [L.HasHomology i] (h : ∀ G : C,
      QuasiIsoAt ((((linearCoyoneda ℤ C).obj (op G)).mapHomologicalComplex c).map φ) i) :
    QuasiIsoAt φ i := by
  -- the criterion on elements, for the cycles `G ⟶ K.X i` and `G ⟶ L.X i`
  have hsurj (G : C) (y : G ⟶ L.X i) (hy : y ≫ L.d i (c.next i) = 0) :
      ∃ x : G ⟶ K.X i, x ≫ K.d i (c.next i) = 0 ∧
        ∃ b : G ⟶ L.X (c.prev i), b ≫ L.d (c.prev i) i = y - x ≫ φ.f i :=
    ((moduleCat_quasiIsoAt_iff _ rfl rfl).1 (h G)).1 y hy
  have hinj (G : C) (x : G ⟶ K.X i) (hx : x ≫ K.d i (c.next i) = 0) (b : G ⟶ L.X (c.prev i))
      (hb : b ≫ L.d (c.prev i) i = x ≫ φ.f i) :
      ∃ a : G ⟶ K.X (c.prev i), a ≫ K.d (c.prev i) i = x :=
    ((moduleCat_quasiIsoAt_iff _ rfl rfl).1 (h G)).2 x hx b hb
  -- the inclusion of the cycles of `L` is the image of a cycle of `K`, up to a boundary
  obtain ⟨x, hx, b, hb⟩ := hsurj _ (L.iCycles i) (by simp)
  let s : L.cycles i ⟶ K.cycles i := K.liftCycles x _ rfl hx
  have hs : L.toCycles (c.prev i) i ≫ s ≫ K.homologyπ i = 0 := by
    obtain ⟨a, ha⟩ := hinj _ (L.toCycles (c.prev i) i ≫ x) (by simp [hx])
      (𝟙 _ - L.toCycles (c.prev i) i ≫ b) (by simp [Preadditive.sub_comp, hb])
    rw [← Category.assoc]
    exact comp_homologyπ_eq_zero (a := a) (by simp [s, ha])
  obtain ⟨r, hr⟩ := CokernelCofork.IsColimit.desc' (L.homologyIsCokernel _ i rfl) _ hs
  replace hr : L.homologyπ i ≫ r = s ≫ K.homologyπ i := hr
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨r, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hinj _ (cyclesMap φ i ≫ x - K.iCycles i) (by simp [Preadditive.sub_comp, hx])
      (-(cyclesMap φ i ≫ b)) (by simp [Preadditive.sub_comp, hb])
    have := comp_homologyπ_eq_zero (x := cyclesMap φ i ≫ s - 𝟙 _) (a := a)
      (by simp [Preadditive.sub_comp, s, ha])
    rw [← cancel_epi (K.homologyπ i), homologyπ_naturality_assoc, hr, Category.comp_id,
      ← sub_eq_zero]
    simpa [Preadditive.sub_comp] using this
  · have := comp_homologyπ_eq_zero (x := 𝟙 _ - s ≫ cyclesMap φ i) (a := b)
      (by simp [Preadditive.sub_comp, s, hb])
    rw [← cancel_epi (L.homologyπ i), reassoc_of% hr, homologyπ_naturality, Category.comp_id,
      eq_comm, ← sub_eq_zero]
    simpa [Preadditive.sub_comp] using this

/-- In a preadditive category with homology, a morphism of complexes is a quasi-isomorphism if its
images under the functors `Hom(G, -)`, for all objects `G`, are. -/
theorem quasiIso_of_forall_linearCoyoneda [CategoryWithHomology C] (φ : K ⟶ L)
    (h : ∀ G : C, QuasiIso ((((linearCoyoneda ℤ C).obj (op G)).mapHomologicalComplex c).map φ)) :
    QuasiIso φ :=
  ⟨fun i ↦ quasiIsoAt_of_forall_linearCoyoneda φ i fun G ↦ (h G).quasiIsoAt i⟩

end Preadditive

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C}

/-- A complex is acyclic if its images under the functors `Hom(G, -)`, for `G` in a separating
family, are acyclic. -/
theorem acyclic_of_isSeparating (hP : P.IsSeparating) {ι : Type*} {c : ComplexShape ι}
    (X : HomologicalComplex C c)
    (hX : ∀ G, P G → ((((linearCoyoneda ℤ C).obj (op G)).mapHomologicalComplex c).obj X).Acyclic) :
    X.Acyclic := by
  intro i
  rw [exactAt_iff_isZero_homology]
  refine IsZero.of_epi_eq_zero (X.homologyπ i) (hP _ _ fun G hG h ↦ ?_)
  have hx : (h ≫ X.iCycles i) ≫ X.d i (c.next i) = 0 := by simp
  have hexact := hX G hG i
  rw [exactAt_iff' _ (c.prev i) i (c.next i) rfl rfl, ShortComplex.moduleCat_exact_iff] at hexact
  obtain ⟨y, hy⟩ := hexact (h ≫ X.iCycles i) hx
  have hh : h = X.liftCycles (h ≫ X.iCycles i) (c.next i) rfl hx := by
    simp [← cancel_mono (X.iCycles i)]
  rw [comp_zero, hh]
  exact X.liftCycles_homologyπ_eq_zero_of_boundary _ _ rfl y hy.symm

end HomologicalComplex
