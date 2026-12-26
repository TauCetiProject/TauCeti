/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IdentityLocus
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.GroupTheory.CrossedCocycle.Functor
public import TauCeti.GroupTheory.CrossedCocycle.TrivialOn
import TauCeti.GroupTheory.CrossedCocycle.Inflation

/-!
# Crossed cocycles trivial on a subgroup, and crossed cocycles of a quotient group

Let `G` be an affine group with coordinate ring `H` over a commutative ring `k`, and let a group act
on `G`. The crossed cocycles with values in `G` that are trivial on a subgroup `N` form a closed
subfunctor: it is cut out by the sum of the ideals of the loci where the values of the universal
crossed cocycle at the elements of `N` are the identity.

Let `μ : Δ →* Γ` be a surjective homomorphism, let `Γ` act on `G`, and suppose that `D` corepresents
the crossed cocycles of `Δ`, for the actions pulled back along `μ`. A crossed cocycle of `Δ` comes
from `Γ` if and only if it is trivial on the kernel of `μ`. So the crossed cocycles of `Γ` are
corepresented by the quotient of `D` by the ideal for this kernel. For a free group `Δ` this gives
the scheme of crossed cocycles of a group given by generators and relations.

## Main definitions

* `TauCeti.crossedCocycleFunctor.relationIdeal`: the ideal of `D` for a subgroup `N`.
* `TauCeti.crossedCocycleFunctor.corepresentableByTrivialOn`: the quotient of `D` by this ideal
  corepresents the crossed cocycles that are trivial on `N`.
* `TauCeti.crossedCocycleFunctor.corepresentableByQuotient`: the quotient of `D` by the ideal for
  the kernel of `μ` corepresents the crossed cocycles of `Γ`.

## Main results

* `TauCeti.crossedCocycleFunctor.ofConv_homEquiv_apply`: the coordinates of the crossed cocycle
  that `g` classifies are the images under `g` of the coordinates of the universal one.
* `CategoryTheory.Functor.CorepresentableBy.coe_homEquiv_mem_trivialOn_iff`: the classified crossed
  cocycle of a subfunctor is trivial on `N` if and only if `g` kills the sum of the identity ideals.
* `TauCeti.crossedCocycleFunctor.comap_corepresentableByQuotient_homEquiv` and
  `TauCeti.crossedCocycleFunctor.mk_comp_corepresentableByQuotient_homEquiv_symm`: restriction of
  crossed cocycles along `μ` is classified by the quotient map.

## References

* J. S. Milne, *Algebraic Groups* (2017), §15.
-/

public section

open CategoryTheory WithConv

universe u v w a b

namespace TauCeti.crossedCocycleFunctor

section Coordinates

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Γ : Type v} [Monoid Γ]
  (φ : ∀ R, Γ →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{b} k⦄ (f : R ⟶ T) (x : Γ)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map f (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map f g))
  {D : CommAlgCat.{b} k}

/-- The coordinates of the crossed cocycle that a homomorphism `g` out of `D` classifies are the
images under `g` of the coordinates of the universal crossed cocycle. -/
theorem ofConv_homEquiv_apply
    (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ
      hφ).CorepresentableBy D) {R : CommAlgCat.{b} k} (g : D ⟶ R) (x : Γ) (h : H) :
    WithConv.ofConv (DFunLike.coe (F := CrossedCocycle (φ R)) (E.homEquiv g) x) h =
      g.hom (WithConv.ofConv
        (DFunLike.coe (F := CrossedCocycle (φ D)) (E.homEquiv (𝟙 D)) x) h) := by
  have e : DFunLike.coe (F := CrossedCocycle (φ R)) (E.homEquiv g) x =
      ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map g).hom
        (DFunLike.coe (F := CrossedCocycle (φ D)) (E.homEquiv (𝟙 D)) x) := by
    rw [crossedCocycleFunctor.homEquiv_eq_map _ φ hφ E g]
    exact CrossedCocycle.map_apply _ _ _ _
  rw [e]
  exact HopfAlgebra.pointsFunctor_map_apply_apply _ _ h

end Coordinates

end TauCeti.crossedCocycleFunctor

namespace CategoryTheory.Functor.CorepresentableBy

open TauCeti

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Γ : Type v} [Group Γ]
  {φ : ∀ R, Γ →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{b} k⦄ (f : R ⟶ T) (x : Γ)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map f (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map f g)}
  {T : Subfunctor (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ)}
  {A : CommAlgCat.{b} k}

/-- Let `A` corepresent a subfunctor `T` of the crossed cocycles. The crossed cocycle that `g`
classifies is trivial on `N` if and only if `g` kills the sum of the ideals of the loci where the
values of the universal crossed cocycle at the elements of `N` are the identity. -/
theorem coe_homEquiv_mem_trivialOn_iff (e : T.toFunctor.CorepresentableBy A) (N : Subgroup Γ)
    {B : CommAlgCat.{b} k} (g : A ⟶ B) :
    (e.homEquiv g).val ∈
        (crossedCocycleFunctor.trivialOn (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ N).obj
          B ↔
      ⨆ n : N, WithConv.identityIdeal
          (DFunLike.coe (F := CrossedCocycle (φ A)) (e.homEquiv (𝟙 A)).val (n : Γ) :
            WithConv (H →ₐ[k] A)) ≤ RingHom.ker (g.hom : A →+* B) := by
  have h : (e.homEquiv g).val =
      CrossedCocycle.map ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map g).hom (hφ g)
        (e.homEquiv (𝟙 A)).val := by
    conv_lhs => rw [← Category.id_comp g, e.homEquiv_comp]
    exact crossedCocycleFunctor_map_eq_map _ _ _ g _
  rw [h]
  simp only [iSup_le_iff, Subtype.forall]
  exact crossedCocycleFunctor.mem_trivialOn_iff.trans <| forall₂_congr fun n _ ↦
    (Eq.congr_left ((CrossedCocycle.map_apply _ _ _ n).trans
      (HopfAlgebra.pointsFunctor_map_eq_mapValue g _))).trans
        WithConv.identityIdeal_le_ker_iff.symm

end CategoryTheory.Functor.CorepresentableBy

namespace TauCeti.crossedCocycleFunctor

section Subgroup

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Δ : Type w} [Group Δ]
  (φ : ∀ R, Δ →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{b} k⦄ (f : R ⟶ T) (x : Δ)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map f (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map f g))
  {D : CommAlgCat.{b} k}
  (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ
    hφ).CorepresentableBy D)

/-- The ideal of the ring `D` that represents the crossed cocycles for the locus where the universal
crossed cocycle is trivial on `N`. -/
noncomputable def relationIdeal (N : Subgroup Δ) : Ideal D :=
  ⨆ n : N, WithConv.identityIdeal
    (DFunLike.coe (F := CrossedCocycle (φ D)) (E.homEquiv (𝟙 D)) (n : Δ) : WithConv (H →ₐ[k] D))

/-- The ideal is the sum of the identity ideals of the values of the universal crossed cocycle. -/
theorem relationIdeal_def (N : Subgroup Δ) :
    relationIdeal φ hφ E N = ⨆ n : N, WithConv.identityIdeal
      (DFunLike.coe (F := CrossedCocycle (φ D)) (E.homEquiv (𝟙 D)) (n : Δ) :
        WithConv (H →ₐ[k] D)) :=
  (rfl)

/-- The corepresentation of all crossed cocycles, as the largest subfunctor. -/
private noncomputable def corepresentableByTop :
    (⊤ : Subfunctor (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ
      hφ)).toFunctor.CorepresentableBy D :=
  E.ofIso (asIso (Subfunctor.ι ⊤)).symm

private theorem coe_corepresentableByTop_homEquiv {R : CommAlgCat.{b} k} (g : D ⟶ R) :
    ((corepresentableByTop φ hφ E).homEquiv g).val = E.homEquiv g :=
  -- The inclusion `Subfunctor.ι` is by definition the map `Subtype.val`.
  ((asIso (Subfunctor.ι (⊤ : Subfunctor (crossedCocycleFunctor
    (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ)))).app R).toEquiv.apply_symm_apply
      (E.homEquiv g)

/-- A homomorphism out of `D` kills the ideal for `N` if and only if the crossed cocycle that it
classifies is trivial on `N`. -/
theorem relationIdeal_le_ker_iff (N : Subgroup Δ) {R : CommAlgCat.{b} k} (g : D ⟶ R) :
    relationIdeal φ hφ E N ≤ RingHom.ker (g.hom : D →+* R) ↔
      ∀ n ∈ N, DFunLike.coe (F := CrossedCocycle (φ R)) (E.homEquiv g) n = 1 := by
  have h := (corepresentableByTop φ hφ E).coe_homEquiv_mem_trivialOn_iff N g
  simp only [coe_corepresentableByTop_homEquiv] at h
  exact h.symm.trans mem_trivialOn_iff

/-- **The crossed cocycles trivial on a subgroup form a closed subscheme.** If `D` corepresents the
crossed cocycles, then the quotient of `D` by the ideal for `N` corepresents those that are trivial
on `N`. -/
noncomputable def corepresentableByTrivialOn (N : Subgroup Δ) :
    (trivialOn (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ
      hφ N).toFunctor.CorepresentableBy (.of k (D ⧸ relationIdeal φ hφ E N)) :=
  (corepresentableByTop φ hφ E).quotientOfLE le_top fun R g ↦ by
    rw [coe_corepresentableByTop_homEquiv]
    exact mem_trivialOn_iff.trans (relationIdeal_le_ker_iff φ hφ E N g).symm

/-- A homomorphism out of the quotient classifies the same crossed cocycle as its composite with
the quotient map. -/
theorem coe_corepresentableByTrivialOn_homEquiv (N : Subgroup Δ) {R : CommAlgCat.{b} k}
    (g : CommAlgCat.of k (D ⧸ relationIdeal φ hφ E N) ⟶ R) :
    ((corepresentableByTrivialOn φ hφ E N).homEquiv g).val =
      E.homEquiv (CommAlgCat.quotientMk _ ≫ g) :=
  ((corepresentableByTop φ hφ E).coe_quotientOfLE_homEquiv _ _ g).trans
    (coe_corepresentableByTop_homEquiv φ hφ E _)

end Subgroup

section Surjection

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Γ : Type v} [Group Γ] {Δ : Type w} [Group Δ]
  (φ : ∀ R, Γ →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{b} k⦄ (f : R ⟶ T) (x : Γ)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map f (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map f g))
  {D : CommAlgCat.{b} k} {μ : Δ →* Γ}
  (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp μ) fun ⦃_ _⦄ f δ g ↦ hφ f (μ δ) g).CorepresentableBy D)
  (hμ : Function.Surjective μ)

/-- The crossed cocycles of `Γ` are those of `Δ` that are trivial on the kernel of `μ`. -/
private noncomputable def equivTrivialOn (R : CommAlgCat.{b} k) :
    CrossedCocycle (φ R) ≃
      (trivialOn (HopfAlgebra.pointsFunctor (R := k) (H := H)) (fun R ↦ (φ R).comp μ)
        (fun ⦃_ _⦄ f δ g ↦ hφ f (μ δ) g) μ.ker).obj R :=
  Equiv.ofBijective (fun c ↦ ⟨c.comap μ, mem_trivialOn_iff.mpr fun δ hδ ↦ by
      rw [CrossedCocycle.comap_apply, MonoidHom.mem_ker.mp hδ, CrossedCocycle.apply_one]⟩)
    ⟨fun _ _ h ↦ CrossedCocycle.comap_injective hμ (congrArg Subtype.val h), fun x ↦
      (CrossedCocycle.exists_comap_eq_of_surjective hμ (mem_trivialOn_iff.mp x.property)).imp
        fun _ h ↦ Subtype.ext h⟩

private theorem comap_equivTrivialOn_symm {R : CommAlgCat.{b} k}
    (x : (trivialOn (HopfAlgebra.pointsFunctor (R := k) (H := H)) (fun R ↦ (φ R).comp μ)
      (fun ⦃_ _⦄ f δ g ↦ hφ f (μ δ) g) μ.ker).obj R) :
    ((equivTrivialOn φ hφ hμ R).symm x).comap μ = x.val :=
  congrArg Subtype.val ((equivTrivialOn φ hφ hμ R).apply_symm_apply x)

/-- **The crossed cocycles of a quotient group.** If `D` corepresents the crossed cocycles of `Δ`
and `μ : Δ →* Γ` is surjective, then the quotient of `D` by the ideal for the kernel of `μ`
corepresents the crossed cocycles of `Γ`. -/
noncomputable def corepresentableByQuotient :
    (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ).CorepresentableBy
      (.of k (D ⧸ relationIdeal (fun R ↦ (φ R).comp μ) (fun ⦃_ _⦄ f δ g ↦ hφ f (μ δ) g) E
        μ.ker)) where
  -- The groups `Γ` and `Δ` can be in different universes. Then the two functors have different
  -- codomains, and `CorepresentableBy.ofIso` does not apply.
  homEquiv {R} := (corepresentableByTrivialOn _ _ E μ.ker).homEquiv.trans
    (equivTrivialOn φ hφ hμ R).symm
  homEquiv_comp {R S} f g := by
    have key {T : CommAlgCat.{b} k}
        (g : CommAlgCat.of k (D ⧸ relationIdeal (fun R ↦ (φ R).comp μ)
          (fun ⦃_ _⦄ f δ g ↦ hφ f (μ δ) g) E μ.ker) ⟶ T) :
        ((equivTrivialOn φ hφ hμ T).symm
          ((corepresentableByTrivialOn _ _ E μ.ker).homEquiv g)).comap μ =
          E.homEquiv (CommAlgCat.quotientMk _ ≫ g) :=
      (comap_equivTrivialOn_symm φ hφ hμ _).trans
        (coe_corepresentableByTrivialOn_homEquiv _ _ E _ g)
    refine CrossedCocycle.comap_injective hμ ?_
    refine (key (g ≫ f)).trans ?_
    rw [← Category.assoc]
    refine (E.homEquiv_comp _ _).trans ?_
    refine (crossedCocycleFunctor_map_eq_map _ _ _ f _).trans ?_
    refine (congrArg (fun c : CrossedCocycle ((φ R).comp μ) ↦
      c.map ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map f).hom fun δ n ↦ hφ f (μ δ) n)
      (key g).symm).trans ?_
    refine (CrossedCocycle.comap_map _ μ _ _).symm.trans ?_
    exact congrArg (CrossedCocycle.comap · μ) (crossedCocycleFunctor_map_eq_map _ _ _ f _).symm

/-- Restriction along `μ` of the crossed cocycle that `g` classifies on `Γ` is the crossed cocycle
that the composite of `g` with the quotient map classifies on `Δ`. -/
@[simp]
theorem comap_corepresentableByQuotient_homEquiv {R : CommAlgCat.{b} k}
    (g : CommAlgCat.of k (D ⧸ relationIdeal (fun R ↦ (φ R).comp μ)
      (fun ⦃_ _⦄ f δ g ↦ hφ f (μ δ) g) E μ.ker) ⟶ R) :
    ((corepresentableByQuotient φ hφ E hμ).homEquiv g).comap μ =
      E.homEquiv (CommAlgCat.quotientMk _ ≫ g) :=
  (comap_equivTrivialOn_symm φ hφ hμ _).trans
    (coe_corepresentableByTrivialOn_homEquiv _ _ E _ g)

/-- The restriction of a crossed cocycle `c` of `Γ` along `μ` is classified by the composite of the
quotient map with the homomorphism that classifies `c`. -/
@[reassoc (attr := simp)]
theorem mk_comp_corepresentableByQuotient_homEquiv_symm {R : CommAlgCat.{b} k}
    (c : CrossedCocycle (φ R)) :
    CommAlgCat.quotientMk (relationIdeal (fun R ↦ (φ R).comp μ)
        (fun ⦃_ _⦄ f δ g ↦ hφ f (μ δ) g) E μ.ker) ≫
        (corepresentableByQuotient φ hφ E hμ).homEquiv.symm c =
      E.homEquiv.symm (c.comap μ) := by
  refine (Equiv.eq_symm_apply E.homEquiv).mpr
    ((comap_corepresentableByQuotient_homEquiv φ hφ E hμ _).symm.trans ?_)
  exact congrArg (fun c : CrossedCocycle (φ R) ↦ c.comap μ) (Equiv.apply_symm_apply _ c)

end Surjection

end TauCeti.crossedCocycleFunctor
