/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ParameterInduction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Products of parameter families

Enlarge the diagram variable by a factor `B` and the parameter variable by a factor `R`.
Over a fixed subcomplex `A` of `B` admit all parameters. Elsewhere admit those parameters
whose `R`-coordinate lies in a fixed subcomplex `T` or whose other coordinate was already
allowed. This operation preserves finiteness of the collection of fibers and the anodyne
condition on their inclusions.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace SSet.ParameterFamily

variable {X Y B R : SSet.{u}} (F : ParameterFamily X Y)
  (A : B.Subcomplex) (T : R.Subcomplex) (K : X.Subcomplex)

open Classical in
/-- The enlarged family with unrestricted parameters over `A` and with all parameters
in `T` allowed everywhere. -/
noncomputable def product : ParameterFamily (B ⊗ X) (R ⊗ Y) where
  fiber s := if s.1 ∈ A.obj _ then ⊤ else T.unionProd (F.fiber s.2)
  mono θ s := by
    by_cases h : ((B ⊗ X).map θ s).1 ∈ A.obj _
    · rw [ite_eq_left h]
      exact le_top
    have h' : s.1 ∉ A.obj _ := fun hs ↦ h (A.map θ hs)
    rw [ite_eq_right h, ite_eq_right h']
    intro n t ht
    exact (Subcomplex.mem_unionProd_iff _ _ _).mpr
      (((Subcomplex.mem_unionProd_iff _ _ _).mp ht).imp_left (F.mono θ s.2 n ·))

/-- Each new fiber is either the full product or obtained from an old fiber by
taking its union product with `T`. -/
lemma finite_fibers_product (h : (F.fibers K).Finite) :
    ((F.product A T).fibers (A.unionProd K)).Finite := by
  refine ((h.image T.unionProd).insert ⊤).subset ?_
  rintro _ ⟨n, s, hs, rfl⟩
  change (F.product A T).fiber s = ⊤ ∨ _
  dsimp only [product]
  split
  · exact Or.inl rfl
  · rename_i hb
    have hx := ((A.mem_unionProd_iff K s).mp hs).resolve_right hb
    exact Or.inr ⟨_, ⟨n, s.2, hx, rfl⟩, rfl⟩

/-- Anodyne fiber inclusions remain anodyne over the enlarged region. -/
lemma anodyneExtensions_product
    (ha : ∀ {n} (x : X.obj n), x ∈ K.obj n → anodyneExtensions (F.fiber x).ι)
    {n} (s : (B ⊗ X).obj n) (hs : s ∈ (A.unionProd K).obj n) :
    anodyneExtensions ((F.product A T).fiber s).ι := by
  dsimp only [product]
  by_cases hb : s.1 ∈ A.obj n
  · rw [ite_eq_left hb]
    exact anodyneExtensions.of_isIso _
  · rw [ite_eq_right hb]
    exact anodyneExtensions_unionProd_ι _ _ (ha s.2
      (((A.mem_unionProd_iff K s).mp hs).resolve_right hb))

/-- The `T` part is contained in every fiber. -/
lemma prod_top_le_product {n} (s : (B ⊗ X).obj n) :
    T.prod ⊤ ≤ (F.product A T).fiber s := by
  dsimp only [product]
  split
  · exact le_top
  · exact Subcomplex.prod_top_le_unionProd _ _

/-- After adjoining all of `T` over the whole base, the region is the union of
the two prescribed subcomplexes with the original region in the remaining variables. -/
lemma mem_product_region_iff {n} (r : R.obj n) (y : Y.obj n) (b : B.obj n) (x : X.obj n) :
    ((r, y), (b, x)) ∈ (((F.product A T).region (A.unionProd K) ⊥) ⊔
      (T.prod ⊤).prod ⊤).obj n ↔
      r ∈ T.obj n ∨ b ∈ A.obj n ∨ (y, x) ∈ (F.region K ⊥).obj n := by
  change ((b, x) ∈ (A.unionProd K).obj n ∧
      (False ∨ (r, y) ∈ ((F.product A T).fiber (b, x)).obj n) ∨
      (r ∈ T.obj n ∧ True) ∧ True) ↔
    r ∈ T.obj n ∨ b ∈ A.obj n ∨ (x ∈ K.obj n ∧ (False ∨ y ∈ (F.fiber x).obj n))
  rw [Subcomplex.mem_unionProd_iff]
  dsimp only [product]
  split
  · simp_all
  · rw [Subcomplex.mem_unionProd_iff]
    tauto

end SSet.ParameterFamily
