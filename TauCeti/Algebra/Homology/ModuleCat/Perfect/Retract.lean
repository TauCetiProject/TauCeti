/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Bounds
import TauCeti.CategoryTheory.Retract.Basic

/-!
# Retracts of perfect complexes of modules are perfect

Over any ring `A`, a direct summand in `D(A)` of a bounded complex of finitely generated
projective modules is again represented by such a complex. With the closure properties in
`TauCeti/Algebra/Homology/ModuleCat/Perfect/Basic.lean`, the perfect objects form a thick
subcategory of `D(A)`.

The summand `K` is only cut out by an idempotent up to homotopy, so its representative is built
from the top cohomology down. Say `K` has cohomology in degrees `≤ b` and is a retract of a complex
of finitely generated projectives. A term `F` of that complex maps to `K` from degree `b`,
surjectively on `Hᵇ`; the cone has cohomology in degrees `< b` and is still a retract of a perfect
object. The process stops, because `K` has no morphisms to objects with cohomology in degrees `< a`
for `a` small, and this persists for the cones: once `b = a`, the map from `K` to the cone is zero,
so `K` is a summand of `F` placed in degree `a`.

## Main results

* `TauCeti.DerivedDeRham.IsPerfect.of_retract`: a retract of a perfect object is perfect, also
  available as an instance of `ObjectProperty.IsStableUnderRetracts`.

## References

* [Stacks Project, Tag 08CS](https://stacks.math.columbia.edu/tag/08CS), for summands of perfect
  objects.
* [Stacks Project, Tag 0657](https://stacks.math.columbia.edu/tag/0657), for perfect complexes of
  modules.
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w v u

namespace TauCeti.DerivedDeRham.IsPerfect

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{v} A)]

/-- A retract of a finitely generated projective module placed in degree `n` is perfect. -/
private theorem of_retract_single {K : DerivedCategory (ModuleCat.{v} A)} {F : ModuleCat.{v} A}
    [Module.Finite A F] [Module.Projective A F] {n : ℤ}
    (r : Retract K ((singleFunctor (ModuleCat.{v} A) n).obj F)) : IsPerfect A K := by
  let S := singleFunctor (ModuleCat.{v} A) n
  obtain ⟨X, ⟨e⟩⟩ := S.essImage.prop_of_retract r (S.obj_mem_essImage F)
  let ρ : Retract X F :=
    (Functor.FullyFaithful.ofFullyFaithful S).preimageRetract ((Retract.ofIso e).trans r)
  have : Module.Finite A X :=
    .of_surjective ρ.r.hom ((ModuleCat.epi_iff_surjective ρ.r).1 inferInstance)
  have : Module.Projective A X := .of_split ρ.i.hom ρ.r.hom
    (by rw [← ModuleCat.hom_comp, ρ.retract, ModuleCat.hom_id])
  exact (ModuleCat.isPerfect_single X n).of_iso e

/-- If `F ⟶ K ⟶ K' ⟶ F⟦1⟧` is distinguished, `F` is perfect and `K` is a retract of a perfect
object, then so is `K'`. -/
private theorem retractClosure_obj₃ {T : Triangle (DerivedCategory (ModuleCat.{v} A))}
    (hT : T ∈ distTriang _) (h₁ : IsPerfect A T.obj₁)
    (h₂ : ObjectProperty.retractClosure (IsPerfect A) T.obj₂) :
    ObjectProperty.retractClosure (IsPerfect A) T.obj₃ := by
  obtain ⟨L, hL, ⟨r⟩⟩ := h₂
  obtain ⟨L', g, h, hT'⟩ := distinguished_cocone_triangle (T.mor₁ ≫ r.i)
  -- The cone `K'` maps to the cone `L'` of `F ⟶ K ⟶ L` and back.
  obtain ⟨α, hα₁, hα₂⟩ := complete_distinguished_triangle_morphism T _ hT hT' (𝟙 _) r.i (by simp)
  obtain ⟨β, hβ₁, hβ₂⟩ := complete_distinguished_triangle_morphism _ T hT' hT (𝟙 _) r.r (by simp)
  dsimp at hα₁ hα₂ hβ₁ hβ₂
  have : IsIso (α ≫ β) := isIso₃_of_isIso₁₂
    (Triangle.homMk T T (𝟙 _) (𝟙 _) (α ≫ β) (by simp) (by simp [reassoc_of% hα₁, hβ₁])
      (by simp [← hβ₂, ← hα₂])) hT hT (IsIso.id _) (IsIso.id _)
  exact ⟨L', ObjectProperty.ext_of_isTriangulatedClosed₃ (IsPerfect A) _ hT' h₁ hL,
    ⟨⟨α, β ≫ inv (α ≫ β), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩⟩

/-- A retract `K` of a perfect object with cohomology in degrees `≤ b` receives a map from a
finitely generated projective module placed in degree `b` which is an epimorphism on `Hᵇ`. -/
private theorem exists_epi_of_retractClosure {K : DerivedCategory (ModuleCat.{v} A)}
    (hK : ObjectProperty.retractClosure (IsPerfect A) K) (b : ℤ) [K.IsLE b] :
    ∃ (F : ModuleCat.{v} A) (_ : Module.Finite A F) (_ : Module.Projective A F)
      (g : (singleFunctor (ModuleCat.{v} A) b).obj F ⟶ K),
        Epi ((homologyFunctor (ModuleCat.{v} A) b).map g) := by
  obtain ⟨L, hL, ⟨r⟩⟩ := hK
  obtain ⟨P, _, c, _, _, hf, hp, ⟨e⟩⟩ := (isPerfect_iff L).1 hL
  have (i : ℤ) : Projective (P.X i) := have := hp i; inferInstance
  have := CochainComplex.isKProjective_of_projective P c
  have := (r.map (homologyFunctor (ModuleCat.{v} A) b)).splitEpi.epi
  have : Epi ((homologyFunctor (ModuleCat.{v} A) b).map (e.hom ≫ r.r)) := by
    rw [Functor.map_comp]
    exact epi_comp _ _
  obtain ⟨g, hg⟩ := exists_epi_homologyFunctor_map_singleFunctor P b (e.hom ≫ r.r)
  exact ⟨P.X b, hf b, hp b, g, hg⟩

/-- The induction: a retract of a perfect object with cohomology in degrees `≤ a + n`, and with no
nonzero morphisms to objects with cohomology in degrees `< a`, is perfect. -/
private theorem of_retractClosure_of_leftOrthogonal (a : ℤ) (n : ℕ) :
    ∀ (K : DerivedCategory (ModuleCat.{v} A)) [K.IsLE (a + n)],
      (TStructure.t.le (a - 1)).leftOrthogonal K →
        ObjectProperty.retractClosure (IsPerfect A) K → IsPerfect A K := by
  induction n with
  | zero =>
    intro K hKa ha hK
    simp only [Nat.cast_zero, add_zero] at hKa
    obtain ⟨F, _, _, g, hg⟩ := exists_epi_of_retractClosure hK a
    obtain ⟨K', p, δ, hT⟩ := distinguished_cocone_triangle g
    have : K'.IsLE (a - 1) := isLE_obj₃_of_epi _ hT (sub_add_cancel a 1)
      (inferInstanceAs (((singleFunctor _ a).obj F).IsLE a)) hKa hg
    -- The map from `K` to the cone vanishes, so `g` has a section.
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 K) (by
      simpa using ha p (TStructure.t.le_of_isLE K' (a - 1)))
    exact of_retract_single ⟨s, g, hs.symm⟩
  | succ n ih =>
    intro K hKn ha hK
    obtain ⟨F, _, _, g, hg⟩ := exists_epi_of_retractClosure hK (a + (n + 1 : ℕ))
    obtain ⟨K', p, δ, hT⟩ := distinguished_cocone_triangle g
    have hF := ModuleCat.isPerfect_single F (a + (n + 1 : ℕ))
    have : K'.IsLE (a + n) := isLE_obj₃_of_epi _ hT (by push_cast; ring)
      (inferInstanceAs (((singleFunctor _ (a + (n + 1 : ℕ))).obj F).IsLE _)) hKn hg
    -- `F⟦1⟧` lies in degree `a + n ≥ a`, so it also has no morphisms to degrees `< a`.
    have hF₁ : (TStructure.t.le (a - 1)).leftOrthogonal
        (((singleFunctor (ModuleCat.{v} A) (a + (n + 1 : ℕ))).obj F)⟦(1 : ℤ)⟧) := by
      let F' := (CochainComplex.singleFunctor (ModuleCat.{v} A) (a + n)).obj F
      have : F'.IsKProjective := CochainComplex.isKProjective_of_projective F' (a + n)
      have := F'.isStrictlyGE_of_ge a (a + n) (by lia)
      exact ObjectProperty.prop_of_iso _
        (((singleFunctors _).shiftIso 1 (a + n) (a + (n + 1 : ℕ)) (by push_cast; ring)).app F).symm
        (leftOrthogonal_le_Q_obj F' (sub_one_lt a))
    have hK' := ih K' (ObjectProperty.ext_of_isTriangulatedClosed₂ _ _
      (rot_of_distTriang _ hT) ha hF₁) (retractClosure_obj₃ hT hF hK)
    exact ObjectProperty.ext_of_isTriangulatedClosed₂ (IsPerfect A) _ hT hF hK'

/-- **A retract of a perfect object of `D(A)` is perfect.** -/
theorem of_retract {K L : DerivedCategory (ModuleCat.{v} A)} (hL : IsPerfect A L)
    (r : Retract K L) : IsPerfect A K := by
  obtain ⟨P, a, c, _, _, _, hp, ⟨e⟩⟩ := (isPerfect_iff L).1 hL
  have (i : ℤ) : Projective (P.X i) := have := hp i; inferInstance
  have := CochainComplex.isKProjective_of_projective P c
  let r' : Retract K (Q.obj P) := r.trans (Retract.ofIso e.symm)
  have : (Q.obj P).IsLE (a + (c - a).toNat) := TStructure.t.isLE_of_le _ c _ (by lia)
  have : K.IsLE (a + (c - a).toNat) := (isLE_iff _ _).2 fun i hi ↦
    ObjectProperty.prop_of_retract IsZero (r'.map (homologyFunctor _ i))
      ((Q.obj P).isZero_of_isLE _ i hi)
  refine of_retractClosure_of_leftOrthogonal a (c - a).toNat K (fun M f hM ↦ ?_) ⟨L, hL, ⟨r⟩⟩
  rw [← Category.id_comp f, ← r'.retract, Category.assoc,
    leftOrthogonal_le_Q_obj P (sub_one_lt a) (r'.r ≫ f) hM, comp_zero]

end TauCeti.DerivedDeRham.IsPerfect

namespace TauCeti.DerivedDeRham

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{v} A)]

/-- The perfect objects of `D(A)` are closed under retracts: they form a thick subcategory. -/
instance : ObjectProperty.IsStableUnderRetracts (IsPerfect A) where
  of_retract r hL := hL.of_retract r

end TauCeti.DerivedDeRham
