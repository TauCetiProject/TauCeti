/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Comparison
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Average
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cointegral
import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Functor
import TauCeti.GroupTheory.CrossedCocycle.Inflation
import TauCeti.GroupTheory.CrossedCocycle.QuotientCorepresentable

/-!
# The invariant word algebra of a linearly reductive group

Let `G` be an affine group with coordinate ring `H` over a commutative ring `k`, let an abstract
group `Q` act on `G`, and let `q : Γ →* Q` be a homomorphism from a finitely generated group. The
comparison `TauCeti.InvariantWordAlgebra.cocycleComparison` goes from the invariant word algebra of
`Γ` to the algebra of the natural functions on the crossed cocycles of `Γ` with values in `G` that
are invariant under gauge transformations. This file proves that the comparison is an isomorphism if
`H` has a left cointegral with value `1` at the unit. Over a field this is the condition that `G` is
linearly reductive.

The proof uses the average of natural functions for the cointegral. Choose a surjection
`μ : F_n → Γ`. The crossed cocycles of `F_n` are represented by a ring `D`, and those of `Γ` by the
quotient of `D` by the ideal of the relations: the coordinates of the universal cocycle at each
element of the kernel of `μ` are the coordinates of the unit.

* An invariant function on the crossed cocycles of `Γ` lifts to a natural function on those of
  `F_n`. The average of the lift is invariant and is also a lift. So the comparison is surjective.
* An element of the word algebra comes from an invariant function `F` on the crossed cocycles of
  `F_n`. If its image is zero, then `F` is in the ideal of the relations. For each element `d` of
  this ideal, the class of the average of `d` is zero, because the two sides of a relation are
  pullbacks of one function along two homomorphisms `F_{n + 1} → F_n` that agree after `μ`. So the
  comparison is injective.

## Main results

* `TauCeti.InvariantWordAlgebra.cocycleComparison_bijective_of_isLeftCointegral`: the comparison is
  bijective if the coordinate ring has a left cointegral with value `1` at the unit.
* `TauCeti.InvariantWordAlgebra.equivOfIsLinearlyReductive`: for a linearly reductive group over a
  field, the comparison as an isomorphism of algebras.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.3.
-/

open CategoryTheory TensorProduct
open TauCeti.crossedCocycleFunctor (relationIdeal relationIdeal_eq_span corepresentableByQuotient
  comap_corepresentableByQuotient_homEquiv corepresentableByQuotient_homEquiv_symm_comp
  homEquiv_eq_map ofConv_homEquiv_apply)

universe u v w a

namespace TauCeti.InvariantWordAlgebra

noncomputable section

section Cointegral

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Q : Type v} [Group Q] {Γ : Type w} [Group Γ]
  (φ : ∀ R, Q →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (b : R ⟶ T) (x : Q)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map b (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b g))
  (q : Γ →* Q) {n : ℕ}

section Functions

variable {Δ : Type*} [Group Δ] (η : Δ →* Q)

/-- The change of coefficients of crossed cocycles. -/
private def change {R S : CommAlgCat.{a} k} (b : R ⟶ S) (c : CrossedCocycle ((φ R).comp η)) :
    CrossedCocycle ((φ S).comp η) :=
  c.map ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b).hom fun δ g ↦ hφ b (η δ) g

private theorem change_apply {R S : CommAlgCat.{a} k} (b : R ⟶ S)
    (c : CrossedCocycle ((φ R).comp η)) (δ : Δ) :
    change φ hφ η b c δ = (HopfAlgebra.pointsFunctor (R := k) (H := H)).map b (c δ) :=
  CrossedCocycle.map_apply _ _ _ _

/-- The functor of crossed cocycles acts by the change of coefficients. -/
private theorem crossedCocycleFunctor_map {R S : CommAlgCat.{a} k} (b : R ⟶ S)
    (c : CrossedCocycle ((φ R).comp η)) :
    (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) (fun R ↦ (φ R).comp η)
      fun ⦃_ _⦄ b δ g ↦ hφ b (η δ) g).map b c = change φ hφ η b c := by
  unfold change
  exact crossedCocycleFunctor_map_eq_map (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp η) (fun ⦃_ _⦄ b δ g ↦ hφ b (η δ) g) b c

private theorem change_change {R S T : CommAlgCat.{a} k} (b : R ⟶ S) (b' : S ⟶ T)
    (c : CrossedCocycle ((φ R).comp η)) :
    change φ hφ η b' (change φ hφ η b c) = change φ hφ η (b ≫ b') c :=
  CrossedCocycle.ext fun δ ↦ by
    simp only [change_apply, Functor.map_comp, ConcreteCategory.comp_apply]

variable {η}

/-- A function on crossed cocycles is natural if it commutes with changes of coefficients. -/
private def IsNatural (F : ∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η) → R) : Prop :=
  ∀ {R S : CommAlgCat.{a} k} (b : R ⟶ S) (c : CrossedCocycle ((φ R).comp η)),
    b.hom (F R c) = F S (change φ hφ η b c)

variable {φ hφ} in
private theorem isNatural_of_mem {F : ∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η) → R}
    (hF : F ∈ cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ η) :
    IsNatural φ hφ F :=
  (mem_cocycleInvariants.mp hF).1

variable {l : Module.Dual k H} (hl : IsLeftCointegral l)

/-- The average of a natural function on crossed cocycles, as an invariant function. -/
private def averageInvariant (F : ∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η) → R)
    (hF : IsNatural φ hφ F) :
    cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ η :=
  ⟨average (change φ hφ η) l F, mem_cocycleInvariants.mpr <| mem_naturalInvariants.mp <|
    average_mem_naturalInvariants hl
      (fun b c x ↦ change_change φ hφ η b c x)
      (fun _ g x ↦ CrossedCocycle.map_smul _ _ g x) hF⟩

/-- The function under `averageInvariant` is the average, by definition. -/
private theorem averageInvariant_val (F : ∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η) → R)
    (hF : IsNatural φ hφ F) :
    (averageInvariant φ hφ hl F hF).val = average (change φ hφ η) l F :=
  rfl

private theorem averageInvariant_eq_self (hl1 : l 1 = 1)
    (F : cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ η) :
    averageInvariant φ hφ hl F.val (isNatural_of_mem F.property) = F :=
  Subtype.ext <| (averageInvariant_val φ hφ hl _ _).trans <| average_eq_self hl1 <|
    mem_naturalInvariants.mpr <| mem_cocycleInvariants.mp F.property

/-- The average commutes with the pullback along the restriction of crossed cocycles. -/
private theorem cocycleInvariantsMap_averageInvariant {Δ' : Type*} [Group Δ'] {η' : Δ' →* Q}
    (f : Δ →* Δ') (h : η'.comp f = η)
    {F : ∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η) → R} (hF : IsNatural φ hφ F)
    {F' : ∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η') → R} (hF' : IsNatural φ hφ F')
    (hFF' : ∀ R (c : CrossedCocycle ((φ R).comp η')) (c' : CrossedCocycle ((φ R).comp η)),
      (∀ δ, c' δ = c (f δ)) → F' R c = F R c') :
    cocycleInvariantsMap (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ f h
      (averageInvariant φ hφ hl F hF) = averageInvariant φ hφ hl F' hF' := by
  subst h
  -- The actions through `η'.comp f` and through `η'` followed by `f` agree by
  -- `MonoidHom.comp_assoc`, which is `rfl`; so `c.comap f` is also a cocycle for `η'.comp f`.
  have e : F' = fun R c ↦ F R (c.comap f) :=
    funext fun R ↦ funext fun c ↦ hFF' R c _ fun δ ↦ CrossedCocycle.comap_apply c f δ
  subst e
  refine Subtype.ext (funext fun R ↦ funext fun c ↦ ?_)
  rw [cocycleInvariantsMap_apply_eq _ φ hφ f rfl _ c (c.comap f) (CrossedCocycle.comap_apply c f),
    averageInvariant_val, averageInvariant_val]
  exact (average_comp l (fun R (c : CrossedCocycle ((φ R).comp η')) ↦ c.comap f)
    (fun b c ↦ CrossedCocycle.comap_map c f _ _) (fun R g c ↦ CrossedCocycle.comap_smul c f g)
    F R c).symm

end Functions

section Coordinates

variable {Δ : Type*} [Group Δ] {η : Δ →* Q} {D : CommAlgCat.{a} k}
  (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp η) fun ⦃_ _⦄ b δ g ↦ hφ b (η δ) g).CorepresentableBy D)

/-- The morphism that classifies a crossed cocycle. -/
private def classify {R : CommAlgCat.{a} k} (c : CrossedCocycle ((φ R).comp η)) : D ⟶ R :=
  E.homEquiv.symm c

/-- The universal crossed cocycle. -/
private def universal : CrossedCocycle ((φ D).comp η) :=
  E.homEquiv (𝟙 D)

private theorem classify_eq {R : CommAlgCat.{a} k} (c : CrossedCocycle ((φ R).comp η)) :
    classify φ hφ E c = E.homEquiv.symm c :=
  rfl

private theorem universal_eq :
    universal φ hφ E = (E.homEquiv (𝟙 D) : CrossedCocycle ((φ D).comp η)) :=
  rfl

private theorem homEquiv_eq_change {R : CommAlgCat.{a} k} (g : D ⟶ R) :
    E.homEquiv g = change φ hφ η g (universal φ hφ E) := by
  unfold change universal
  exact homEquiv_eq_map (fun R ↦ (φ R).comp η) (fun ⦃_ _⦄ b δ x ↦ hφ b (η δ) x) E g

private theorem change_universal {R : CommAlgCat.{a} k} (c : CrossedCocycle ((φ R).comp η)) :
    change φ hφ η (classify φ hφ E c) (universal φ hφ E) = c := by
  unfold classify
  exact (homEquiv_eq_change φ hφ E _).symm.trans (E.homEquiv.apply_symm_apply c)

private theorem classify_comp {R S : CommAlgCat.{a} k} (b : R ⟶ S)
    (c : CrossedCocycle ((φ R).comp η)) :
    classify φ hφ E c ≫ b = classify φ hφ E (change φ hφ η b c) := by
  unfold classify
  exact (E.homEquiv_symm_comp c b).trans
    (congrArg E.homEquiv.symm (crossedCocycleFunctor_map φ hφ η b c))

/-- The coordinate `h` of the universal crossed cocycle at `δ`. -/
private def coordinate (δ : Δ) (h : H) : D :=
  WithConv.ofConv (universal φ hφ E δ) h

/-- The natural function on crossed cocycles that an element of the representing ring gives, as a
linear map in this element. -/
private def toFunction : D →ₗ[k] ∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η) → R where
  toFun d _ c := (classify φ hφ E c).hom d
  map_add' d d' := funext fun _ ↦ funext fun c ↦ map_add (classify φ hφ E c).hom d d'
  map_smul' r d := funext fun _ ↦ funext fun c ↦ map_smul (classify φ hφ E c).hom r d

private theorem toFunction_apply (d : D) (R : CommAlgCat.{a} k)
    (c : CrossedCocycle ((φ R).comp η)) :
    toFunction φ hφ E d R c = (classify φ hφ E c).hom d := by
  simp only [toFunction, LinearMap.coe_mk, AddHom.coe_mk]

private theorem isNatural_toFunction (d : D) : IsNatural φ hφ (toFunction φ hφ E d) := fun b c ↦ by
  rw [toFunction_apply, toFunction_apply, ← classify_comp, CommAlgCat.hom_comp, AlgHom.comp_apply]

private theorem toFunction_apply_universal
    {F : ∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η) → R} (hF : IsNatural φ hφ F) :
    toFunction φ hφ E (F D (universal φ hφ E)) = F := by
  funext R c
  rw [toFunction_apply, hF (classify φ hφ E c), change_universal]

private theorem classify_coordinate {R : CommAlgCat.{a} k} (c : CrossedCocycle ((φ R).comp η))
    (δ : Δ) (h : H) :
    (classify φ hφ E c).hom (coordinate φ hφ E δ h) = WithConv.ofConv (c δ) h := by
  unfold coordinate universal
  refine (ofConv_homEquiv_apply (fun R ↦ (φ R).comp η) (fun ⦃_ _⦄ b δ x ↦ hφ b (η δ) x) E _ δ
    h).symm.trans ?_
  exact congrArg (fun c' : CrossedCocycle ((φ R).comp η) ↦ WithConv.ofConv (c' δ) h)
    ((homEquiv_eq_change φ hφ E _).trans (change_universal φ hφ E c))

end Coordinates

section Surjection

-- The ring `D` corepresents crossed cocycles for the actions `(φ R).comp (q.comp μ)`. The
-- declarations `relationIdeal` and `corepresentableByQuotient` expect the actions
-- `((φ R).comp q).comp μ`. The two families agree by `MonoidHom.comp_assoc`, which holds by `rfl`,
-- and this section applies these declarations and their lemmas to `E` through this equality.
variable {μ : FreeGroup (Fin n) →* Γ} {D : CommAlgCat.{a} k}
  (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp (q.comp μ)) fun ⦃_ _⦄ b δ g ↦ hφ b (q (μ δ)) g).CorepresentableBy D)
  {l : Module.Dual k H} (hl : IsLeftCointegral l)

/-- The class in the invariant word algebra of the average of the function of an element of `D`. -/
private def averageClass :
    D →ₗ[k] InvariantWordAlgebra (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q where
  toFun d := ιCocycle _ φ hφ q μ
    (averageInvariant φ hφ hl (toFunction φ hφ E d) (isNatural_toFunction φ hφ E d))
  map_add' d d' := by
    rw [← map_add]
    refine congrArg (ιCocycle _ φ hφ q μ) (Subtype.ext ?_)
    rw [averageInvariant_val, map_add, map_add, Subalgebra.coe_add, averageInvariant_val,
      averageInvariant_val]
  map_smul' r d := by
    rw [RingHom.id_apply, ← map_smul]
    refine congrArg (ιCocycle _ φ hφ q μ) (Subtype.ext ?_)
    rw [averageInvariant_val, map_smul, map_smul, Subalgebra.coe_smul, averageInvariant_val]

private theorem averageClass_apply (d : D) : averageClass φ hφ q E hl d = ιCocycle _ φ hφ q μ
    (averageInvariant φ hφ hl (toFunction φ hφ E d) (isNatural_toFunction φ hφ E d)) := by
  simp only [averageClass, LinearMap.coe_mk, AddHom.coe_mk]

/-- The function on the crossed cocycles of the free group on `n + 1` letters that is the function
of `d` on the first letters times the coordinate `h` on the last letter. -/
private def extended (d : D) (h : H) (ν : FreeGroup (Fin (n + 1)) →* Γ) (R : CommAlgCat.{a} k)
    (c : CrossedCocycle ((φ R).comp (q.comp ν))) : R :=
  toFunction φ hφ E d R (CrossedCocycle.ofFreeGroup fun i ↦ c (FreeGroup.of i.castSucc)) *
    WithConv.ofConv (c (FreeGroup.of (Fin.last n))) h

private theorem isNatural_extended (d : D) (h : H) (ν : FreeGroup (Fin (n + 1)) →* Γ) :
    IsNatural φ hφ (extended φ hφ q E d h ν) := fun b c ↦ by
  rw [extended, map_mul, isNatural_toFunction φ hφ E d b, extended]
  refine congrArg₂ (· * ·) (congrArg _ (CrossedCocycle.ext_freeGroup fun i ↦ ?_)) ?_
  · rw [change_apply, CrossedCocycle.ofFreeGroup_of, CrossedCocycle.ofFreeGroup_of, change_apply]
  · rw [change_apply]
    exact (HopfAlgebra.pointsFunctor_map_apply_apply _ _ h).symm

/-- The class of the average of `d` times a coordinate at `δ` depends only on `μ δ`. -/
private theorem averageClass_mul_coordinate (d : D) (h : H) (δ : FreeGroup (Fin n))
    {ν : FreeGroup (Fin (n + 1)) →* Γ}
    (hν : μ.comp (FreeGroup.lift (Fin.snoc FreeGroup.of δ)) = ν) :
    averageClass φ hφ q E hl (d * coordinate φ hφ E δ h) =
      ιCocycle _ φ hφ q ν (averageInvariant φ hφ hl (extended φ hφ q E d h ν)
        (isNatural_extended φ hφ q E d h ν)) := by
  rw [averageClass_apply, ← ιCocycle_cocycleInvariantsMap _ φ hφ q _ hν]
  refine congrArg (ιCocycle _ φ hφ q μ) (cocycleInvariantsMap_averageInvariant φ hφ hl _ _
    (isNatural_extended φ hφ q E d h ν) (isNatural_toFunction φ hφ E _)
    fun R c c' hc ↦ ?_).symm
  rw [toFunction_apply, map_mul, classify_coordinate, extended, hc, toFunction_apply]
  refine congrArg₂ (· * ·) (congrArg (fun c ↦ (classify φ hφ E c).hom d) ?_) ?_
  · exact CrossedCocycle.ext_freeGroup fun i ↦ by simp [hc]
  · simp

private theorem averageClass_eq_zero {d : D} (hd : d ∈ relationIdeal (fun R ↦ (φ R).comp q)
    (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x) μ E) :
    averageClass φ hφ q E hl d = 0 := by
  suffices h : ∀ d' : D, averageClass φ hφ q E hl (d' * d) = 0 by simpa using h 1
  rw [relationIdeal_eq_span] at hd
  induction hd using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => intro d'; rw [mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => intro d'; rw [smul_eq_mul, ← mul_assoc, hx]
  | mem x hx =>
    obtain ⟨δ, hδ, h, rfl⟩ := hx
    intro d'
    -- The generator of the ideal is written with `E.homEquiv (𝟙 D)`, which is `universal`,
    -- so its coordinate at `δ` and `h` is `coordinate` by definition.
    change averageClass φ hφ q E hl
      (d' * (coordinate φ hφ E δ h - algebraMap k D (Coalgebra.counit h))) = 0
    have h1 : coordinate φ hφ E 1 h = algebraMap k D (Coalgebra.counit h) := by
      rw [coordinate, CrossedCocycle.apply_one]
      exact HopfAlgebra.pointsFunctor_one_apply _ h
    rw [mul_sub, map_sub, sub_eq_zero, ← h1, averageClass_mul_coordinate φ hφ q E hl d' h δ rfl]
    refine (averageClass_mul_coordinate φ hφ q E hl d' h 1 ?_).symm
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp [MonoidHom.mem_ker.mp hδ]
    · simp

/-- A crossed cocycle of `Γ` over the quotient by the relations restricts along `μ` to the change
of the universal crossed cocycle. -/
private theorem comap_homEquiv_quotient (hμ : Function.Surjective μ) {R : CommAlgCat.{a} k}
    (g : CommAlgCat.of k (D ⧸ relationIdeal (fun R ↦ (φ R).comp q)
      (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x) μ E) ⟶ R) :
    CrossedCocycle.comap ((corepresentableByQuotient (fun R ↦ (φ R).comp q)
        (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x) E hμ).homEquiv g) μ =
      change φ hφ (q.comp μ) (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (relationIdeal
        (fun R ↦ (φ R).comp q) (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x) μ E)) ≫ g)
          (universal φ hφ E) := by
  refine (comap_corepresentableByQuotient_homEquiv
    (fun R ↦ (φ R).comp q) (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x) E hμ g).trans ?_
  exact homEquiv_eq_change φ hφ E _

include hl E in
private theorem injective_of_surjective (hμ : Function.Surjective μ) (hl1 : l 1 = 1) :
    Function.Injective (cocycleComparison _ φ hφ q) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨F, rfl⟩ := ιCocycle_surjective _ φ hφ q hμ x
  rw [cocycleComparison_ιCocycle] at hx
  let I := relationIdeal (fun R ↦ (φ R).comp q) (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x) μ E
  let Eq' := corepresentableByQuotient (fun R ↦ (φ R).comp q)
    (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x) E hμ
  let c : CrossedCocycle ((φ (.of k (D ⧸ I))).comp q) := Eq'.homEquiv (𝟙 _)
  have hc (δ) : c (μ δ) = change φ hφ (q.comp μ)
      (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)) (universal φ hφ E) δ := by
    have h := comap_homEquiv_quotient φ hφ q E hμ (𝟙 (CommAlgCat.of k (D ⧸ I)))
    rw [Category.comp_id] at h
    exact (CrossedCocycle.comap_apply c μ δ).symm.trans (DFunLike.congr_fun h δ)
  have hF : IsNatural φ hφ F.val := isNatural_of_mem F.property
  have h0 : F.val D (universal φ hφ E) ∈ I := by
    have h : (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).hom
        (F.val D (universal φ hφ E)) = 0 := by
      refine (hF _ (universal φ hφ E)).trans ?_
      refine (cocycleInvariantsMap_apply_eq _ φ hφ μ rfl F c _ fun δ ↦ (hc δ).symm).symm.trans ?_
      rw [hx, ZeroMemClass.coe_zero, Pi.zero_apply, Pi.zero_apply]
    rwa [CommAlgCat.hom_ofHom, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h
  have h1 := averageClass_eq_zero φ hφ q E hl h0
  rw [averageClass_apply] at h1
  refine (congrArg (ιCocycle _ φ hφ q μ) ?_).trans h1
  refine (averageInvariant_eq_self φ hφ hl hl1 F).symm.trans (Subtype.ext ?_)
  rw [averageInvariant_val, averageInvariant_val, toFunction_apply_universal φ hφ E hF]

include hl E in
private theorem surjective_of_surjective (hμ : Function.Surjective μ) (hl1 : l 1 = 1) :
    Function.Surjective (cocycleComparison _ φ hφ q) := by
  intro F
  let I := relationIdeal (fun R ↦ (φ R).comp q) (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x) μ E
  let Eq' := corepresentableByQuotient (fun R ↦ (φ R).comp q)
    (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x) E hμ
  let c : CrossedCocycle ((φ (.of k (D ⧸ I))).comp q) := Eq'.homEquiv (𝟙 _)
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (F.val _ c)
  have hF : IsNatural φ hφ F.val := isNatural_of_mem F.property
  have key (R) (c₁ : CrossedCocycle ((φ R).comp q)) (c₂ : CrossedCocycle ((φ R).comp (q.comp μ)))
      (h₁₂ : ∀ δ, c₂ δ = c₁ (μ δ)) : F.val R c₁ = toFunction φ hφ E d R c₂ := by
    let g : CommAlgCat.of k (D ⧸ I) ⟶ R := Eq'.homEquiv.symm c₁
    have hc₂ : c₁.comap μ = c₂ := CrossedCocycle.ext fun δ ↦
      (CrossedCocycle.comap_apply c₁ μ δ).trans (h₁₂ δ).symm
    have hmk : CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) ≫ g = classify φ hφ E c₂ := by
      rw [classify_eq]
      exact (corepresentableByQuotient_homEquiv_symm_comp
        (fun R ↦ (φ R).comp q) (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x) E hμ c₁).trans
        (congrArg E.homEquiv.symm hc₂)
    have hg : change φ hφ q g c = c₁ := by
      have h := change_universal φ hφ Eq' c₁
      rw [classify_eq, universal_eq] at h
      exact h
    have hdg : toFunction φ hφ E d R c₂ = g.hom (F.val _ c) := by
      simp only [toFunction_apply, ← hmk, CommAlgCat.hom_comp, AlgHom.comp_apply,
        CommAlgCat.hom_ofHom, Ideal.Quotient.mkₐ_eq_mk, hd]
    rw [hdg, hF g c, hg]
  refine ⟨averageClass φ hφ q E hl d, ?_⟩
  rw [averageClass_apply, cocycleComparison_ιCocycle]
  exact (cocycleInvariantsMap_averageInvariant φ hφ hl μ rfl (isNatural_toFunction φ hφ E d)
    hF key).trans
    (averageInvariant_eq_self φ hφ hl hl1 F)

end Surjection

end Cointegral

public section

section Bijective

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] [Group.FG Γ]
  (φ : ∀ R, Q →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (b : R ⟶ T) (x : Q)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map b (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b g))
  (q : Γ →* Q)

/-- **The invariant word algebra as an algebra of invariants.** Let the coordinate ring `H` of an
affine group have a left cointegral with value `1` at the unit, and let `Γ` be a finitely generated
group. Then the comparison from the invariant word algebra of `Γ` to the algebra of the invariant
functions on the crossed cocycles of `Γ` is bijective. -/
theorem cocycleComparison_bijective_of_isLeftCointegral {l : Module.Dual k H}
    (hl : IsLeftCointegral l) (hl1 : l 1 = 1) :
    Function.Bijective
      (cocycleComparison (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q) := by
  obtain ⟨I, _, μ, hμ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp ‹Group.FG Γ›
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have hμ' : Function.Surjective (μ.comp (FreeGroup.freeGroupCongr e).symm.toMonoidHom) :=
    hμ.comp (FreeGroup.freeGroupCongr e).symm.surjective
  have E := crossedCocycleFunctor.corepresentableBySigma
    (HopfAlgebra.pointsFunctor (R := k) (H := H)) (fun R ↦ (φ R).comp (q.comp (μ.comp
      (FreeGroup.freeGroupCongr e).symm.toMonoidHom))) (fun ⦃_ _⦄ b δ g ↦ hφ b _ g)
    (HopfAlgebra.pointsCorepresentableBy H)
  exact ⟨injective_of_surjective φ hφ q E hl hμ' hl1, surjective_of_surjective φ hφ q E hl hμ' hl1⟩

end Bijective

section Field

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] [Group.FG Γ]
  (φ : ∀ R, Q →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (b : R ⟶ T) (x : Q)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map b (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b g))
  (q : Γ →* Q) (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)

/-- For a linearly reductive group over a field and a finitely generated group `Γ`, the comparison
from the invariant word algebra of `Γ` to the algebra of the invariant functions on the crossed
cocycles of `Γ` is an isomorphism. -/
def equivOfIsLinearlyReductive :
    InvariantWordAlgebra (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q ≃ₐ[k]
      cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q :=
  .ofBijective (cocycleComparison _ φ hφ q) <| by
    obtain ⟨l, hl, hl1⟩ :=
      Coalgebra.isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mp hH
    exact cocycleComparison_bijective_of_isLeftCointegral φ hφ q hl hl1

/-- The isomorphism for a linearly reductive group is the comparison. -/
@[simp]
theorem equivOfIsLinearlyReductive_apply
    (x : InvariantWordAlgebra (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q) :
    equivOfIsLinearlyReductive φ hφ q hH x = cocycleComparison _ φ hφ q x :=
  (rfl)

/-- The isomorphism for a linearly reductive group, as a homomorphism of algebras, is the
comparison. -/
@[simp]
theorem toAlgHom_equivOfIsLinearlyReductive :
    (equivOfIsLinearlyReductive φ hφ q hH).toAlgHom = cocycleComparison _ φ hφ q :=
  AlgHom.ext fun x ↦ equivOfIsLinearlyReductive_apply φ hφ q hH x

/-- The inverse of the isomorphism for a linearly reductive group undoes the comparison. -/
@[simp]
theorem equivOfIsLinearlyReductive_symm_cocycleComparison
    (x : InvariantWordAlgebra (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q) :
    (equivOfIsLinearlyReductive φ hφ q hH).symm (cocycleComparison _ φ hφ q x) = x := by
  rw [← equivOfIsLinearlyReductive_apply φ hφ q hH, AlgEquiv.symm_apply_apply]

/-- The comparison undoes the inverse of the isomorphism for a linearly reductive group. -/
@[simp]
theorem cocycleComparison_equivOfIsLinearlyReductive_symm
    (F : cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q) :
    cocycleComparison _ φ hφ q ((equivOfIsLinearlyReductive φ hφ q hH).symm F) = F := by
  rw [← equivOfIsLinearlyReductive_apply φ hφ q hH, AlgEquiv.apply_symm_apply]

end Field

end

end

end TauCeti.InvariantWordAlgebra
