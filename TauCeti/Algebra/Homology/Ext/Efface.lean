/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Effacement of positive Ext classes

In an abelian category each positive Ext class vanishes after pullback by some epimorphism,
and after pushforward by some monomorphism. The maps are constructed from representatives of
the class in the derived category.

Hence `Extⁿ⁺¹(X, Y) = 0` if every epimorphism onto `X` is dominated by one whose kernel `K` has
`Extⁿ(K, Y) = 0` (`CategoryTheory.Abelian.Ext.eq_zero_of_forall_exists_epi`).

A property `P` of objects, for instance being a vector bundle on a scheme, *effaces* `Ext` with
coefficients in `T` (`CategoryTheory.ObjectProperty.EffacesExt`) if the epimorphism can be taken
from an object of `P` for classes in `Ext(X, Y)` with `X` in `P` and `Y` in `T`. This holds
(`CategoryTheory.ObjectProperty.effacesExt_of_exists_mono`) when every object of `T` embeds into an
object of `T` which is acyclic for `P`, with cokernel in `T`, and every morphism from an object of
`P` lifts along epimorphisms between objects of `T` after composition with an epimorphism from an
object of `P`.

## References

* The Stacks Project, *Derived Categories*, Lemma 13.27.5, Tag 06XU.
-/

public section

open CategoryTheory Category Limits HomologicalComplex DerivedCategory

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y : C} {n : ℕ}

/-- A positive Ext class pulls back to zero along an epimorphism. -/
theorem exists_epi_mk₀_comp_eq_zero (e : Ext.{w} X Y (n + 1)) :
    ∃ (Z : C) (f : Z ⟶ X), Epi f ∧ (Ext.mk₀ f).comp e (zero_add _) = 0 := by
  let := HasDerivedCategory.standard C
  let s := ((singleFunctors C).shiftIso (n + 1) (-(n + 1)) 0 (by lia)).hom.app Y
  let L := (CochainComplex.singleFunctor C (-(n + 1))).obj Y
  let S := CochainComplex.singleFunctor C 0
  obtain ⟨K, π, hπ, g, hg⟩ := right_fac (X := S.obj X) (Y := L) (e.hom ≫ s)
  have : QuasiIso π := (isIso_Q_map_iff_quasiIso C π).mp hπ
  -- The cycles of the roof in degree zero surject onto its homology, which is X.
  let f := K.homologyπ 0 ≫ homologyMap π 0 ≫ (singleObjHomologySelfIso _ _ _).hom
  let l : S.obj (K.cycles 0) ⟶ K := mkHomFromSingle (K.iCycles 0) (fun j _ ↦ K.iCycles_d 0 j)
  have hl : l ≫ π = S.map f := by
    apply from_single_hom_ext
    dsimp [l, S, f, CochainComplex.singleFunctor, CochainComplex.singleFunctors]
    simp [single_map_f_self, singleObjCyclesSelfIso_hom]
  have hzero : l ≫ g = 0 := by
    apply from_single_hom_ext
    exact (L.isZero_of_isStrictlyLE (-(n + 1)) 0 (by lia)).eq_of_tgt _ _
  refine ⟨_, f, inferInstanceAs (Epi (_ ≫ _ ≫ _)), homEquiv.injective ?_⟩
  simp only [← cancel_mono s, comp_hom, mk₀_hom, ShiftedHom.mk₀_comp, zero_hom,
    Limits.zero_comp, assoc, hg]
  -- In this roof the pullback is computed by precomposing with the map from the cycles.
  rw [← Q_map_single_map C 0 f, ← hl, Q.map_comp, assoc, IsIso.hom_inv_id_assoc]
  simpa only [Q.map_comp, Q.map_zero] using congrArg Q.map hzero

/-- `Extⁿ⁺¹(X, Y) = 0` if every epimorphism `p : E ⟶ X` is dominated by an epimorphism
`q ≫ p : P ⟶ X` whose kernel `K` has `Extⁿ(K, Y) = 0`. -/
theorem eq_zero_of_forall_exists_epi
    (h : ∀ (E : C) (p : E ⟶ X) [Epi p], ∃ (P : C) (q : P ⟶ E),
      Epi (q ≫ p) ∧ ∀ y : Ext.{w} (kernel (q ≫ p)) Y n, y = 0)
    (x : Ext.{w} X Y (n + 1)) : x = 0 := by
  obtain ⟨E, p, _, hx⟩ := exists_epi_mk₀_comp_eq_zero x
  obtain ⟨P, q, _, hK⟩ := h E p
  -- The complex `kernelSequence (q ≫ p)` is this one, by definition.
  have hS : (ShortComplex.mk (kernel.ι (q ≫ p)) (q ≫ p) (kernel.condition _)).ShortExact :=
    TauCeti.kernelSequence_shortExact _
  have hx' : (Ext.mk₀ (q ≫ p)).comp x (zero_add _) = 0 := by
    rw [← Ext.mk₀_comp_mk₀_assoc, hx, Ext.comp_zero]
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ x hx' (add_comm 1 n)
  rw [hK y, Ext.comp_zero]

/-- A positive Ext class pushes forward to zero along a monomorphism. -/
theorem exists_mono_comp_mk₀_eq_zero (e : Ext.{w} X Y (n + 1)) :
    ∃ (Z : C) (f : Y ⟶ Z), Mono f ∧ e.comp (Ext.mk₀ f) (add_zero _) = 0 := by
  let K := (CochainComplex.singleFunctor C 0).obj X
  let i : ℤ := -(n + 1 : ℤ)
  let := HasDerivedCategory.standard C
  let shiftIso := (singleFunctors C).shiftIso (↑(n + 1) : ℤ) i 0 (by dsimp [i]; lia)
  let S := CochainComplex.singleFunctor C i
  obtain ⟨L, g, s, hs, hφ⟩ := left_fac (X := K) (Y := S.obj Y) (e.hom ≫ shiftIso.hom.app Y)
  have : QuasiIso s := (isIso_Q_map_iff_quasiIso C s).mp hs
  -- In degree i the roof identifies Y with the homology, which embeds in the opcycles.
  let f := (singleObjHomologySelfIso _ _ _).inv ≫ homologyMap s i ≫ L.homologyι i
  let t : L ⟶ S.obj (L.opcycles i) := mkHomToSingle (L.pOpcycles i) (fun j _ ↦ L.d_pOpcycles j i)
  have hst : s ≫ t = S.map f := by
    apply to_single_hom_ext
    dsimp [S, t, f, CochainComplex.singleFunctor, CochainComplex.singleFunctors]
    simp [single_map_f_self, singleObjOpcyclesSelfIso_hom]
  have hgt : g ≫ t = 0 := by
    apply to_single_hom_ext
    exact (K.isZero_of_isStrictlyGE 0 i (by dsimp [i]; lia)).eq_of_src _ _
  refine ⟨_, f, inferInstanceAs (Mono (_ ≫ _ ≫ _)), Ext.ext ?_⟩
  simp only [← cancel_mono (shiftIso.hom.app (L.opcycles i)), comp_hom, mk₀_hom,
    ShiftedHom.comp_mk₀, zero_hom, Limits.zero_comp, assoc]
  -- Naturality identifies the shifted pushforward with the map of single complexes in degree i.
  have naturality := shiftIso.hom.naturality f
  simp only [Functor.comp_map] at naturality
  rw [naturality, ← assoc, ← Q_map_single_map C i f]
  rw [← hst, hφ, Q.map_comp, assoc, IsIso.inv_hom_id_assoc]
  simpa only [Q.map_comp, Q.map_zero] using congrArg Q.map hgt

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {P T : ObjectProperty C}

open Abelian Ext

/-- A property `P` of objects of an abelian category effaces `Ext` with coefficients in `T` if every
class of positive degree in `Ext(X, Y)`, with `X` in `P` and `Y` in `T`, pulls back to zero along an
epimorphism to `X` from an object of `P`. -/
def EffacesExt (P T : ObjectProperty C) : Prop :=
  ∀ ⦃X Y : C⦄, P X → T Y → ∀ (n : ℕ) (e : Ext.{w} X Y (n + 1)),
    ∃ (Z : C) (f : Z ⟶ X), P Z ∧ Epi f ∧ (Ext.mk₀ f).comp e (zero_add _) = 0

/-- The defining condition of `CategoryTheory.ObjectProperty.EffacesExt`. -/
theorem effacesExt_iff :
    P.EffacesExt T ↔ ∀ ⦃X Y : C⦄, P X → T Y → ∀ (n : ℕ) (e : Ext.{w} X Y (n + 1)),
      ∃ (Z : C) (f : Z ⟶ X), P Z ∧ Epi f ∧ (Ext.mk₀ f).comp e (zero_add _) = 0 :=
  Iff.rfl

/-- If `P` effaces `Ext` with coefficients in `T`, it does so with coefficients in any smaller
property. -/
theorem EffacesExt.mono {T' : ObjectProperty C} (h : EffacesExt.{w} P T) (hT : T' ≤ T) :
    EffacesExt.{w} P T' :=
  fun _ _ hX hY ↦ h hX (hT _ hY)

/-- The property satisfied by all objects effaces `Ext` with arbitrary coefficients. -/
theorem effacesExt_top (T : ObjectProperty C) : EffacesExt.{w} (⊤ : ObjectProperty C) T :=
  fun _ _ _ _ _ e ↦
    let ⟨Z, f, hf, h⟩ := exists_epi_mk₀_comp_eq_zero e
    ⟨Z, f, trivial, hf, h⟩

/-- **A criterion for effacement.** Suppose that every object of `T` has a monomorphism to an object
`J` of `T`, with cokernel in `T`, such that `Extⁿ⁺¹(X, J) = 0` for all `X` in `P` and all `n`, and
that every morphism from an object of `P` to an object of `T` lifts along any epimorphism of `T`
after composition with an epimorphism from an object of `P`. Then `P` effaces `Ext` with
coefficients in `T`. -/
theorem effacesExt_of_exists_mono
    (hT : ∀ Y, T Y → ∃ (J : C) (i : Y ⟶ J), Mono i ∧ T J ∧ T (cokernel i) ∧
      ∀ X, P X → ∀ n, Subsingleton (Ext.{w} X J (n + 1)))
    (hP : ∀ ⦃J Q : C⦄ (q : J ⟶ Q) [Epi q], T J → T Q → ∀ ⦃X : C⦄, P X → ∀ g : X ⟶ Q,
      ∃ (Z : C) (f : Z ⟶ X) (l : Z ⟶ J), P Z ∧ Epi f ∧ l ≫ q = f ≫ g) :
    EffacesExt.{w} P T := by
  intro X Y hX hY n e
  induction n generalizing Y with
  | zero =>
    obtain ⟨J, i, _, hJ, hQ, hExt⟩ := hT Y hY
    have hS := TauCeti.cokernelSequence_shortExact i
    let δ : Ext.{w} (cokernel i) Y 1 := hS.extClass
    have : Subsingleton (Ext.{w} X (ShortComplex.cokernelSequence i).X₂ 1) := hExt X hX 0
    obtain ⟨g, rfl⟩ : ∃ g : X ⟶ cokernel i, (mk₀ g).comp δ (zero_add 1) = e :=
      hS.exists_mk₀_comp_extClass_eq e
    obtain ⟨Z, f, l, hZ, hf, hl⟩ := hP (cokernel.π i) hJ hQ hX g
    exact ⟨Z, f, hZ, hf, by
      rw [mk₀_comp_mk₀_assoc]; exact (hS.mk₀_comp_extClass_eq_zero_iff _).2 ⟨l, hl⟩⟩
  | succ n ih =>
    obtain ⟨J, i, _, _, hQ, hExt⟩ := hT Y hY
    have hS := TauCeti.cokernelSequence_shortExact i
    -- `e` is the image of a class of degree one less, with values in the cokernel of `i`.
    let δ : Ext.{w} (cokernel i) Y 1 := hS.extClass
    obtain ⟨y, rfl⟩ : ∃ y : Ext X (cokernel i) (n + 1), y.comp δ rfl = e :=
      covariant_sequence_exact₁ X hS e ((hExt X hX (n + 1)).elim _ _) rfl
    obtain ⟨Z, f, hZ, hf, h⟩ := ih hQ y
    exact ⟨Z, f, hZ, hf, by rw [← comp_assoc_of_first_deg_zero, h, Ext.zero_comp]⟩

end CategoryTheory.ObjectProperty
