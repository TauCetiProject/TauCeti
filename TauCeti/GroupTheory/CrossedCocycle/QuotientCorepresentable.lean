/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.GroupTheory.CrossedCocycle.Functor
import TauCeti.GroupTheory.CrossedCocycle.Inflation

/-!
# Crossed cocycles of a quotient group

Let `G` be an affine group with coordinate ring `H` over a commutative ring `k`, let a group `Γ` act
on `G`, and let `μ : Δ →* Γ` be a surjective homomorphism. Suppose that `D` corepresents the crossed
cocycles of `Δ` with values in `G`, for the actions pulled back along `μ`. A crossed cocycle of `Δ`
comes from `Γ` if and only if it is trivial on the kernel of `μ`. So the crossed cocycles of `Γ` are
corepresented by the quotient of `D` by the ideal of the relations of `μ`: it identifies the
coordinates of the universal crossed cocycle at each element of the kernel with the coordinates of
the unit. For a free group `Δ` this gives the scheme of crossed cocycles of a group given by
generators and relations.

## Main definitions

* `TauCeti.crossedCocycleFunctor.relationIdeal`: the ideal of the relations of `μ` in `D`.
* `TauCeti.crossedCocycleFunctor.corepresentableByQuotient`: the quotient of `D` by this ideal
  corepresents the crossed cocycles of `Γ`.

## Main results

* `TauCeti.crossedCocycleFunctor.homEquiv_eq_map` and
  `TauCeti.crossedCocycleFunctor.ofConv_homEquiv_apply`: if `D` corepresents the crossed cocycles,
  the crossed cocycle that `g` classifies is the image under `g` of the universal one, and so are
  its coordinates.
* `TauCeti.crossedCocycleFunctor.relationIdeal_le_ker_iff`: a homomorphism out of `D` kills the
  relations if and only if the crossed cocycle that it classifies is trivial on the kernel of `μ`.
* `TauCeti.crossedCocycleFunctor.comap_corepresentableByQuotient_homEquiv` and
  `TauCeti.crossedCocycleFunctor.corepresentableByQuotient_homEquiv_symm_comp`: restriction of
  crossed cocycles along `μ` is classified by the quotient map.

## References

* J. S. Milne, *Algebraic Groups* (2017), §15.
-/

public section

open CategoryTheory

universe u v w a

namespace TauCeti.crossedCocycleFunctor

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Γ : Type v} [Group Γ] {Δ : Type w} [Group Δ]
  (φ : ∀ R, Γ →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (b : R ⟶ T) (x : Γ)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map b (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b g))
  {D : CommAlgCat.{a} k}

/-- The crossed cocycle that a homomorphism `g` out of `D` classifies is the change of coefficients
along `g` of the universal crossed cocycle. -/
theorem homEquiv_eq_map
    (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ
      hφ).CorepresentableBy D) {R : CommAlgCat.{a} k} (g : D ⟶ R) :
    (E.homEquiv g : CrossedCocycle (φ R)) = (E.homEquiv (𝟙 D) : CrossedCocycle (φ D)).map
      ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map g).hom (hφ g) :=
  (E.homEquiv_eq g).trans (crossedCocycleFunctor_map_eq_map _ φ hφ g _)

/-- The coordinates of the crossed cocycle that a homomorphism `g` out of `D` classifies are the
images under `g` of the coordinates of the universal crossed cocycle. -/
theorem ofConv_homEquiv_apply
    (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ
      hφ).CorepresentableBy D) {R : CommAlgCat.{a} k} (g : D ⟶ R) (x : Γ) (h : H) :
    WithConv.ofConv (DFunLike.coe (F := CrossedCocycle (φ R)) (E.homEquiv g) x) h =
      g.hom (WithConv.ofConv
        (DFunLike.coe (F := CrossedCocycle (φ D)) (E.homEquiv (𝟙 D)) x) h) := by
  have e : DFunLike.coe (F := CrossedCocycle (φ R)) (E.homEquiv g) x =
      ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map g).hom
        (DFunLike.coe (F := CrossedCocycle (φ D)) (E.homEquiv (𝟙 D)) x) := by
    rw [homEquiv_eq_map φ hφ E g]
    exact CrossedCocycle.map_apply _ _ _ _
  rw [e]
  exact HopfAlgebra.pointsFunctor_map_apply_apply _ _ h

variable (μ : Δ →* Γ)
  (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp μ) fun ⦃_ _⦄ b δ g ↦ hφ b (μ δ) g).CorepresentableBy D)

/-- The ideal of the relations of `μ` in the ring `D` that represents the crossed cocycles of `Δ`:
it identifies the coordinates of the universal crossed cocycle at each element of the kernel of `μ`
with the coordinates of the unit. -/
def relationIdeal : Ideal D :=
  Ideal.span {d | ∃ δ ∈ μ.ker, ∃ h : H,
    WithConv.ofConv (DFunLike.coe (F := CrossedCocycle ((φ D).comp μ)) (E.homEquiv (𝟙 D)) δ) h -
      algebraMap k D (Coalgebra.counit h) = d}

/-- The generators of the ideal of the relations. -/
theorem relationIdeal_eq_span :
    relationIdeal φ hφ μ E = Ideal.span {d | ∃ δ ∈ μ.ker, ∃ h : H,
      WithConv.ofConv (DFunLike.coe (F := CrossedCocycle ((φ D).comp μ)) (E.homEquiv (𝟙 D)) δ) h -
      algebraMap k D (Coalgebra.counit h) = d} :=
  (rfl)

/-- A homomorphism out of `D` kills the ideal of the relations if and only if the crossed cocycle
that it classifies is trivial on the kernel of `μ`. -/
theorem relationIdeal_le_ker_iff {R : CommAlgCat.{a} k} (g : D ⟶ R) :
    relationIdeal φ hφ μ E ≤ RingHom.ker g.hom.toRingHom ↔
      ∀ δ ∈ μ.ker, DFunLike.coe (F := CrossedCocycle ((φ R).comp μ)) (E.homEquiv g) δ = 1 := by
  have key (δ : Δ) (h : H) :
      WithConv.ofConv (DFunLike.coe (F := CrossedCocycle ((φ R).comp μ)) (E.homEquiv g) δ) h =
        g.hom (WithConv.ofConv
          (DFunLike.coe (F := CrossedCocycle ((φ D).comp μ)) (E.homEquiv (𝟙 D)) δ) h) :=
    ofConv_homEquiv_apply (fun R ↦ (φ R).comp μ) (fun ⦃_ _⦄ b δ x ↦ hφ b (μ δ) x) E g δ h
  rw [relationIdeal_eq_span, Ideal.span_le]
  constructor
  · intro hg δ hδ
    refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
    have hx := hg ⟨δ, hδ, h, rfl⟩
    rw [key, HopfAlgebra.pointsFunctor_one_apply]
    simpa [sub_eq_zero] using hx
  · rintro hg _ ⟨δ, hδ, h, rfl⟩
    simp [← key, hg δ hδ, HopfAlgebra.pointsFunctor_one_apply]

variable {μ} (hμ : Function.Surjective μ)

include hμ in
/-- The crossed cocycle that a homomorphism out of the quotient classifies on `Δ` comes from `Γ`. -/
private theorem exists_comap_eq_homEquiv {R : CommAlgCat.{a} k}
    (g : CommAlgCat.of k (D ⧸ relationIdeal φ hφ μ E) ⟶ R) :
    ∃ c : CrossedCocycle (φ R), c.comap μ =
      E.homEquiv (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (relationIdeal φ hφ μ E)) ≫ g) := by
  refine CrossedCocycle.exists_comap_eq_of_surjective hμ
    ((relationIdeal_le_ker_iff φ hφ μ E _).mp fun x hx ↦ ?_)
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]

/-- The homomorphism out of the quotient that classifies a crossed cocycle of `Γ`. -/
private noncomputable def classifyQuotient {R : CommAlgCat.{a} k} (c : CrossedCocycle (φ R)) :
    CommAlgCat.of k (D ⧸ relationIdeal φ hφ μ E) ⟶ R :=
  CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ (E.homEquiv.symm (c.comap μ)).hom fun x hx ↦ by
    refine RingHom.mem_ker.mp ((relationIdeal_le_ker_iff φ hφ μ E _).mpr (fun δ hδ ↦ ?_) hx)
    refine (congrArg (fun c' : CrossedCocycle ((φ R).comp μ) ↦ c' δ)
      (E.homEquiv.apply_symm_apply (c.comap μ))).trans ?_
    exact (CrossedCocycle.comap_apply c μ δ).trans
      (by rw [MonoidHom.mem_ker.mp hδ, CrossedCocycle.apply_one]))

private theorem mk_classifyQuotient {R : CommAlgCat.{a} k} (c : CrossedCocycle (φ R)) :
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (relationIdeal φ hφ μ E)) ≫
      classifyQuotient φ hφ E c = E.homEquiv.symm (c.comap μ) := by
  refine CommAlgCat.hom_ext ?_
  rw [classifyQuotient, CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, CommAlgCat.hom_ofHom,
    Ideal.Quotient.liftₐ_comp]

/-- **The crossed cocycles of a quotient group.** If `D` corepresents the crossed cocycles of `Δ`
and `μ : Δ →* Γ` is surjective, then the quotient of `D` by the ideal of the relations of `μ`
corepresents the crossed cocycles of `Γ`. -/
noncomputable def corepresentableByQuotient :
    (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ).CorepresentableBy
      (.of k (D ⧸ relationIdeal φ hφ μ E)) where
  homEquiv {R} :=
    { toFun g := (exists_comap_eq_homEquiv φ hφ E hμ g).choose
      invFun c := classifyQuotient φ hφ E c
      left_inv g := by
        have h : CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (relationIdeal φ hφ μ E)) ≫
            classifyQuotient φ hφ E (exists_comap_eq_homEquiv φ hφ E hμ g).choose =
              CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (relationIdeal φ hφ μ E)) ≫ g := by
          rw [mk_classifyQuotient, (exists_comap_eq_homEquiv φ hφ E hμ g).choose_spec,
            Equiv.symm_apply_apply]
        refine CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k ?_)
        exact congrArg CommAlgCat.Hom.hom h
      right_inv c := by
        refine CrossedCocycle.comap_injective hμ ?_
        refine (exists_comap_eq_homEquiv φ hφ E hμ _).choose_spec.trans ?_
        exact (congrArg E.homEquiv (mk_classifyQuotient φ hφ E c)).trans
          (E.homEquiv.apply_symm_apply _) }
  homEquiv_comp {R S} b g := by
    refine CrossedCocycle.comap_injective hμ ?_
    refine (exists_comap_eq_homEquiv φ hφ E hμ _).choose_spec.trans ?_
    rw [← Category.assoc]
    refine (E.homEquiv_comp _ _).trans ?_
    refine (crossedCocycleFunctor_map_eq_map _ _ _ b _).trans ?_
    refine (congrArg (fun c : CrossedCocycle ((φ R).comp μ) ↦
      c.map ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b).hom fun δ x ↦ hφ b (μ δ) x)
        (exists_comap_eq_homEquiv φ hφ E hμ g).choose_spec.symm).trans ?_
    exact (CrossedCocycle.comap_map _ μ _ _).symm.trans (congrArg (CrossedCocycle.comap · μ)
      (crossedCocycleFunctor_map_eq_map _ φ hφ b _).symm)

/-- Restriction along `μ` of the crossed cocycle that `g` classifies on `Γ` is the crossed cocycle
that the composite of `g` with the quotient map classifies on `Δ`. -/
@[simp]
theorem comap_corepresentableByQuotient_homEquiv {R : CommAlgCat.{a} k}
    (g : CommAlgCat.of k (D ⧸ relationIdeal φ hφ μ E) ⟶ R) :
    CrossedCocycle.comap ((corepresentableByQuotient φ hφ E hμ).homEquiv g) μ =
      E.homEquiv (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (relationIdeal φ hφ μ E)) ≫ g) :=
  (exists_comap_eq_homEquiv φ hφ E hμ g).choose_spec

/-- The restriction of a crossed cocycle `c` of `Γ` along `μ` is classified by the composite of the
quotient map with the homomorphism that classifies `c`. -/
@[reassoc (attr := simp)]
theorem corepresentableByQuotient_homEquiv_symm_comp {R : CommAlgCat.{a} k}
    (c : CrossedCocycle (φ R)) :
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (relationIdeal φ hφ μ E)) ≫
      (corepresentableByQuotient φ hφ E hμ).homEquiv.symm c = E.homEquiv.symm (c.comap μ) :=
  mk_classifyQuotient φ hφ E c

end TauCeti.crossedCocycleFunctor
