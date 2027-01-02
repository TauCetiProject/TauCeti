/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ParameterProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ParameterRelative

/-!
# Extension with boundary values in both variables

The parameter extension lemma applies in the presence of a second parameter and
a second diagram variable. Values may be prescribed on a chosen subcomplex of
each of those variables.
-/

open CategoryTheory MonoidalCategory Simplicial

universe u

namespace SSet

variable {X Y B R Q : SSet.{u}}

/-- The prescribed part of a diagram on `(R ⊗ Y) ⊗ (B ⊗ X)` contains the given
region in `Y ⊗ X` and the two prescribed subcomplexes of `B` and `R`. -/
@[expose]
public def Subcomplex.withBoundaries (L : (Y ⊗ X).Subcomplex)
    (A : B.Subcomplex) (T : R.Subcomplex) : ((R ⊗ Y) ⊗ (B ⊗ X)).Subcomplex where
  obj n := {s | s.1.1 ∈ T.obj n ∨ s.2.1 ∈ A.obj n ∨ (s.1.2, s.2.2) ∈ L.obj n}
  map θ _ h := h.imp (T.map θ ·) (fun h => h.imp (A.map θ ·) (L.map θ ·))

namespace ParameterFamily

variable {F : ParameterFamily X Y} {K : X.Subcomplex} [Q.Quasicategory]

/-- Simultaneously prescribe a boundary in the parameter variable and one in the
diagram variable. Any such partial family extends, and the completed family still
takes parameter edges over fixed vertices to equivalences. -/
public theorem exists_extension_withBoundaries (hk : innerAnodyneExtensions K.ι)
    (hv : ∀ x : X _⦋0⦌, x ∈ K.obj _) (hfin : (F.fibers K).Finite)
    (ha : ∀ {n} (x : X.obj n), x ∈ K.obj n → anodyneExtensions (F.fiber x).ι)
    (A : B.Subcomplex) (T : R.Subcomplex)
    {f : ((F.region K ⊥).withBoundaries A T : SSet) ⟶ Q}
    (hf : Subcomplex.SharpOn f) :
    ∃ t : (R ⊗ Y) ⊗ (B ⊗ X) ⟶ Q, IsSharp t ∧
      ((F.region K ⊥).withBoundaries A T).ι ≫ t = f := by
  have e : (F.region K ⊥).withBoundaries A T =
      (F.product A T).region (A.unionProd K) ⊥ ⊔ (T.prod ⊤).prod ⊤ := by
    ext n s
    exact (F.mem_product_region_iff A T K s.1.1 s.1.2 s.2.1 s.2.2).symm
  revert f
  rw [e]
  intro f hf
  refine exists_extension_relative (innerAnodyneExtensions_unionProd_ι A K hk) ?_
    (F.finite_fibers_product A T K hfin) (F.anodyneExtensions_product A T K ha)
    (fun s _ => F.prod_top_le_product A T s) hf
  exact fun s => Or.inl ⟨trivial, hv s.2⟩

/-- Extension relative only to the additional parameter, without changing the
diagram variable. -/
public theorem exists_extension_parameter (hk : innerAnodyneExtensions K.ι)
    (hv : ∀ x : X _⦋0⦌, x ∈ K.obj _) (hfin : (F.fibers K).Finite)
    (ha : ∀ {n} (x : X.obj n), x ∈ K.obj n → anodyneExtensions (F.fiber x).ι)
    (T : R.Subcomplex)
    {f : ((T.unionProd (F.region K ⊥)).preimage (α_ R Y X).hom : SSet) ⟶ Q}
    (hf : Subcomplex.SharpOn f) :
    ∃ t : (R ⊗ Y) ⊗ X ⟶ Q, IsSharp t ∧
      ((T.unionProd (F.region K ⊥)).preimage (α_ R Y X).hom).ι ≫ t = f := by
  let G : ParameterFamily X (R ⊗ Y) :=
    { fiber := fun x => T.unionProd (F.fiber x)
      mono := fun θ x => sup_le_sup (Subcomplex.prod_monotone le_rfl (F.mono θ x)) le_rfl }
  have e : (T.unionProd (F.region K ⊥)).preimage (α_ R Y X).hom =
      G.region K ⊥ ⊔ (T.prod ⊤).prod ⊤ := by
    ext n s
    refine (T.mem_unionProd_iff (F.region K ⊥) (s.1.1, s.1.2, s.2)).trans ?_
    change (s.2 ∈ K.obj n ∧ (False ∨ s.1.2 ∈ (F.fiber s.2).obj n)) ∨ s.1.1 ∈ T.obj n ↔
      s.2 ∈ K.obj n ∧ (False ∨ s.1 ∈ (T.unionProd (F.fiber s.2)).obj n) ∨
        (s.1.1 ∈ T.obj n ∧ True) ∧ True
    rw [Subcomplex.mem_unionProd_iff]
    tauto
  revert f
  rw [e]
  intro f hf
  refine exists_extension_relative hk hv ?_ (fun x hx =>
    anodyneExtensions_unionProd_ι _ _ (ha x hx)) (fun _ _ =>
      Subcomplex.prod_top_le_unionProd _ _) hf
  refine (hfin.image T.unionProd).subset ?_
  rintro _ ⟨n, s, hs, rfl⟩
  exact ⟨_, ⟨n, s, hs, rfl⟩, rfl⟩

end ParameterFamily

end SSet
