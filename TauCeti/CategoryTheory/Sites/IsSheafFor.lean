/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Compatible families over a terminal object and a meet-semilattice, and local sheaf conditions

For a family of maps `π i : X i ⟶ B` to a terminal object `B`, every pair of maps into two members
of the family agrees after composing with `π`. So a family of elements `x i ∈ P(X i)` of a presheaf
of types `P` is compatible exactly when, for every pair `k : Fin 2 → I`, the restrictions of
`x (k 0)` and `x (k 1)` to the product of `X (k 0)` and `X (k 1)` agree. This is the form the
compatibility condition takes in degree `1` of the Čech complex.

In a meet-semilattice, such as the opens of a topological space, there is at most one morphism
between two objects, and two members `X i`, `X j` of a family have the greatest lower bound
`X i ⊓ X j`. So a family of elements is compatible exactly when the restrictions of `x i` and
`x j` to `X i ⊓ X j` agree.

Every natural transformation `P ⟶ P'` carries compatible families for a presieve `R` on `X` to
compatible families. So it carries the sheaf condition for `R` from `P'` back to `P` as soon as it
is bijective at `X` and injective at the sources of the arrows of `R`, whatever it does at other
objects. This is how a sheaf condition on an open subspace is compared with one on the ambient
space.

A presheaf over a sheaf satisfies the sheaf condition for a presieve if its base changes along
sections of the sheaf over the same object do. The argument generalizes Stacks Project,
[Lemma 80.3.4](https://stacks.math.columbia.edu/tag/02YR), to a single presieve, using the
shrunk Yoneda functor to allow arbitrary locally small categories. For a subcanonical topology, it
shows that a presheaf with a relatively representable morphism to a sheaf is a sheaf.

## Main results

* `CategoryTheory.Presieve.Arrows.compatible_iff_of_isTerminal`: the characterisation above.
* `CategoryTheory.Presieve.Arrows.compatible_homOfLE_iff`: compatibility in a meet-semilattice is
  agreement on pairwise meets.
* `CategoryTheory.Presieve.isSheafFor_of_bijective_app`: the sheaf condition for a presieve `R` on
  `X` passes back along a natural transformation that is bijective at `X` and injective at the
  sources of the arrows of `R`.
* `CategoryTheory.Presieve.isSheafFor_ofArrows_of_factorsThru`: the sheaf condition for a family of
  arrows follows from that of a finer presieve `S` (one factoring through the arrows), once
  separated presieves on the sources of the arrows refine `S` along them.
* `CategoryTheory.Presieve.IsSeparated.eq_of_forall_lift`: sections of a separated presheaf over `T`
  are determined by their restrictions to the objects on which a point `T ⟶ X` lifts along a
  covering arrow `Y ⟶ X`.
* `CategoryTheory.NatTrans.isSheafFor_of_isSheafFor_pullback` and
  `CategoryTheory.NatTrans.isSheaf_of_isSheaf_pullback`: descent of the sheaf condition
  from the base changes along all sections.
* `CategoryTheory.NatTrans.isSheaf_of_relativelyRepresentable`: for a subcanonical topology, the
  source of a relatively representable morphism to a sheaf is a sheaf.
* `CategoryTheory.Presieve.IsSheaf.hom_ext_ofArrows` and
  `CategoryTheory.Presieve.IsSheaf.exists_ofArrows_comp_eq`: when `yoneda.obj S` is a sheaf,
  morphisms to `S` are determined by, and glue from, their restrictions to a covering family.
-/

public section

universe w v u t

open CategoryTheory Limits Opposite

namespace CategoryTheory.Presieve.Arrows

variable {C : Type u} [Category.{v} C] [HasProductsOfShape (Fin 2) C] {P : Cᵒᵖ ⥤ Type w}
  {I : Type t} {X : I → C} {B : C}

/-- A family of elements indexed by maps `π i : X i ⟶ B` to a terminal object is compatible
exactly when its restrictions agree on the product `∏ᶜ fun j ↦ X (k j)` of every pair of members
`k : Fin 2 → I`. Unlike `Presieve.Arrows.pullbackCompatible_iff`, it needs only products of two
objects, and the products are indexed as in the Čech complex `CategoryTheory.cechComplexFunctor`. -/
theorem compatible_iff_of_isTerminal (hB : IsTerminal B) (π : ∀ i, X i ⟶ B)
    (x : ∀ i, P.obj (op (X i))) :
    Compatible P π x ↔ ∀ k : Fin 2 → I, P.map (Pi.π (fun j ↦ X (k j)) 1).op (x (k 1)) =
      P.map (Pi.π (fun j ↦ X (k j)) 0).op (x (k 0)) := by
  refine ⟨fun h k ↦ h (k 1) (k 0) _ _ _ (hB.hom_ext _ _), fun h i j Z gi gj _ ↦ ?_⟩
  -- restrict the condition for the pair `(j, i)` along the map into the product given by `gj`, `gi`
  have := congrArg (P.map (Pi.lift (Fin.cons gj fun _ ↦ gi)).op) (h (Fin.cons j fun _ ↦ i))
  simp only [← Functor.map_comp_apply, ← op_comp, Pi.lift_comp_π] at this
  exact this

section SemilatticeInf

variable {X : Type u} [SemilatticeInf X] {P : Xᵒᵖ ⥤ Type w} {I : Type t} {Y : I → X} {B : X}

/-- **Compatibility in a meet-semilattice is agreement on pairwise meets.** For members `Y i ≤ B`
of a meet-semilattice, such as opens of a topological space, a family of elements
`x i ∈ P(Y i)` of a presheaf of types is compatible exactly when, for all `i` and `j`, the
restrictions of `x i` and `x j` to `Y i ⊓ Y j` agree. -/
theorem compatible_homOfLE_iff (hY : ∀ i, Y i ≤ B) (x : ∀ i, P.obj (op (Y i))) :
    Compatible P (fun i ↦ homOfLE (hY i)) x ↔ ∀ i j,
      P.map (homOfLE inf_le_left : Y i ⊓ Y j ⟶ Y i).op (x i) =
        P.map (homOfLE inf_le_right : Y i ⊓ Y j ⟶ Y j).op (x j) := by
  refine ⟨fun h i j ↦ h i j _ _ _ (Subsingleton.elim _ _), fun h i j Z gi gj _ ↦ ?_⟩
  -- both maps out of `Z` factor through `Y i ⊓ Y j`, and morphisms in a preorder are unique
  have hZ : Z ≤ Y i ⊓ Y j := le_inf gi.le gj.le
  rw [show gi = homOfLE hZ ≫ homOfLE inf_le_left from Subsingleton.elim _ _,
    show gj = homOfLE hZ ≫ homOfLE inf_le_right from Subsingleton.elim _ _, op_comp, op_comp,
    Functor.map_comp_apply, Functor.map_comp_apply, h i j]

end SemilatticeInf

end CategoryTheory.Presieve.Arrows

namespace CategoryTheory.Presieve

variable {C : Type u} [Category.{v} C] {P P' : Cᵒᵖ ⥤ Type w}

/-- **Transferring the sheaf condition along a natural transformation.** If a natural
transformation `α : P ⟶ P'` is bijective at `X` and injective at the source of every arrow of a
presieve `R` on `X`, then `P` satisfies the sheaf condition for `R` whenever `P'` does. Unlike
`CategoryTheory.Presieve.isSheafFor_of_nat_equiv`, nothing is assumed at other objects. -/
theorem isSheafFor_of_bijective_app (α : P ⟶ P') {X : C} {R : Presieve X}
    (hX : Function.Bijective (α.app (op X)))
    (hR : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, R f → Function.Injective (α.app (op Y)))
    (h : IsSheafFor P' R) : IsSheafFor P R := by
  intro x hx
  obtain ⟨t', ht', hu⟩ := h (x.map α) (hx.map α)
  obtain ⟨t, rfl⟩ := hX.2 t'
  refine ⟨t, fun Y f hf ↦ hR hf ?_, fun t₁ ht₁ ↦ hX.1 (hu _ (ht₁.map α))⟩
  rw [NatTrans.naturality_apply]
  exact ht' f hf

/-- **The sheaf condition for a family of arrows from a refining presieve.** Let `f i : X i ⟶ W`
be arrows, `S` a presieve on `W` for which `P` satisfies the sheaf condition and which factors
through the arrows `f i`, and `T i` a presieve on `X i` for which `P` is separated and which
factors through `S` along `f i`. Then `P` satisfies the sheaf condition for the family
`f`. This is `Presieve.isSheafFor_of_factorsThru` for `Presieve.ofArrows X f`. -/
theorem isSheafFor_ofArrows_of_factorsThru {W : C} {ι : Type*} {X : ι → C} (f : ∀ i, X i ⟶ W)
    (T : ∀ i, Presieve (X i)) (hsep : ∀ i, (T i).IsSeparatedFor P) {S : Presieve W}
    (hS : S.IsSheafFor P) (hfac : S.FactorsThru (ofArrows X f))
    (href : ∀ i, (T i).FactorsThruAlong S (f i)) :
    (ofArrows X f).IsSheafFor P :=
  isSheafFor_of_factorsThru _ hfac hS fun _ _ ⟨i⟩ ↦ ⟨T i, hsep i, href i⟩

/-- **Sections of a separated presheaf are determined where a point lifts.** Let `q : Y ⟶ X`
generate a covering sieve and `x : T ⟶ X` be a `T`-point of `X`. Two sections over `T` of a
separated presheaf are equal if they have the same restriction along every `g : U ⟶ T` for which
`g ≫ x` lifts to a `U`-point of `Y`. -/
theorem IsSeparated.eq_of_forall_lift {J : GrothendieckTopology C} (hP : IsSeparated J P)
    {X Y T : C} {q : Y ⟶ X} (hq : Sieve.generate (singleton q) ∈ J X) (x : T ⟶ X)
    {s t : P.obj (op T)}
    (h : ∀ ⦃U : C⦄ (g : U ⟶ T) (a : U ⟶ Y), a ≫ q = g ≫ x → P.map g.op s = P.map g.op t) :
    s = t :=
  (hP _ (J.pullback_stable x hq)).ext fun _ g ⟨_, a, _, ⟨⟩, ha⟩ ↦ h g a ha

namespace IsSheaf

variable {J : GrothendieckTopology C} {S : C} {I : Type t} {U : C} {X : I → C}
  (f : ∀ i, X i ⟶ U)

/-- **Morphisms to a sheaf-represented object are determined on a covering family.** Two morphisms
`U ⟶ S` that agree after composition with every member of a family `f i : X i ⟶ U` generating a
covering sieve are equal, when `yoneda.obj S` is a sheaf. -/
theorem hom_ext_ofArrows (hS : IsSheaf J (yoneda.obj S)) (hf : Sieve.ofArrows X f ∈ J U)
    {a b : U ⟶ S} (h : ∀ i, f i ≫ a = f i ≫ b) : a = b :=
  ((isSheafFor_iff_generate _).2 (hS _ hf)).isSeparatedFor.ext fun _ _ ⟨i⟩ ↦ h i

/-- **Morphisms to a sheaf-represented object glue along a covering family.** Morphisms
`b i : X i ⟶ S` that agree on the overlaps of a family `f i : X i ⟶ U` generating a covering sieve
glue to a morphism `a : U ⟶ S` with `f i ≫ a = b i`, when `yoneda.obj S` is a sheaf. -/
theorem exists_ofArrows_comp_eq (hS : IsSheaf J (yoneda.obj S)) (hf : Sieve.ofArrows X f ∈ J U)
    (b : ∀ i, X i ⟶ S) (hb : ∀ i j (Z : C) (g₁ : Z ⟶ X i) (g₂ : Z ⟶ X j),
      g₁ ≫ f i = g₂ ≫ f j → g₁ ≫ b i = g₂ ≫ b j) :
    ∃ a : U ⟶ S, ∀ i, f i ≫ a = b i := by
  obtain ⟨a, ha, -⟩ := (isSheafFor_arrows_iff _ f).1
    ((isSheafFor_iff_generate _).2 (hS _ hf)) b hb
  exact ⟨a, ha⟩

end IsSheaf

end CategoryTheory.Presieve


namespace CategoryTheory.NatTrans

open Presieve

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
  {G F : Cᵒᵖ ⥤ Type w} (α : G ⟶ F)

/-- **The sheaf condition along a morphism with sheaf base changes.** If `F` satisfies the sheaf
condition for a presieve `R` on `X`, and so does the base change of `α : G ⟶ F` along every morphism
from the shrunk representable presheaf of `X`, then `G` satisfies the sheaf condition for `R`. -/
theorem isSheafFor_of_isSheafFor_pullback {X : C} {R : Presieve X} (hF : IsSheafFor F R)
    (h : ∀ t : shrinkYoneda.{w}.obj X ⟶ F, IsSheafFor (Limits.pullback t α) R) :
    IsSheafFor G R := by
  simp only [isSheafFor_iff_generate R] at hF h ⊢
  simp only [isSheafFor_iff_bijective_shrinkFunctor_ι_comp, Function.bijective_iff_existsUnique]
    at hF h ⊢
  intro φ
  -- Extend the composite with α, then extend the lift of φ to the base change.
  obtain ⟨t, ht, htu⟩ := hF (φ ≫ α)
  obtain ⟨ζ, hζ, hζu⟩ := h t (pullback.lift (Sieve.generate R).shrinkFunctor.ι φ ht)
  refine ⟨ζ ≫ pullback.snd t α, by
    beta_reduce
    rw [← Category.assoc, hζ, pullback.lift_snd], fun g hg ↦ ?_⟩
  -- An extension of φ lies over t, so it lifts to an extension in the base change.
  beta_reduce at hg
  have hgt : g ≫ α = t := htu _ (by
    beta_reduce
    rw [← Category.assoc, hg])
  have hlift : pullback.lift (𝟙 _) g (by rw [Category.id_comp, hgt]) = ζ :=
    hζu _ (pullback.hom_ext (by simp) (by simp [hg]))
  rw [← hlift, pullback.lift_snd]

/-- **The sheaf property along a morphism with sheaf base changes.** If `F` is a sheaf for `J`,
and so is the base change of `α : G ⟶ F` along every morphism from a shrunk representable
presheaf, then `G` is a sheaf for `J`. -/
theorem isSheaf_of_isSheaf_pullback {J : GrothendieckTopology C} (hF : IsSheaf J F)
    (h : ∀ ⦃X : C⦄ (t : shrinkYoneda.{w}.obj X ⟶ F), IsSheaf J (Limits.pullback t α)) :
    IsSheaf J G :=
  fun _ S hS ↦ α.isSheafFor_of_isSheafFor_pullback (hF S hS) fun t ↦ h t S hS

omit [LocallySmall.{w} C] in
/-- For a subcanonical topology, a presheaf with a relatively representable morphism to a sheaf is
a sheaf. -/
theorem isSheaf_of_relativelyRepresentable {G F : Cᵒᵖ ⥤ Type v} {α : G ⟶ F}
    {J : GrothendieckTopology C} [J.Subcanonical] (hF : IsSheaf J F)
    (hα : yoneda.relativelyRepresentable α) : IsSheaf J G := by
  refine α.isSheaf_of_isSheaf_pullback hF fun T t ↦ ?_
  -- The base change of `α` along `t` is representable.
  let e := shrinkYonedaIsoYoneda.app T
  have hP : IsPullback (yoneda.map (hα.snd (e.inv ≫ t)) ≫ e.inv) (hα.fst (e.inv ≫ t)) t α :=
    (hα.isPullback (e.inv ≫ t)).flip.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  exact isSheaf_iso J hP.isoPullback
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

end CategoryTheory.NatTrans
