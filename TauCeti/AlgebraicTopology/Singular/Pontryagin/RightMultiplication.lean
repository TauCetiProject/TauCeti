/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Singular.Pontryagin.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Pontryagin multiplication by a family of points

Let `G` be a monoid object in `TopCat`, for instance a topological monoid, let `g : Y ⟶ G` be a
map, and let `k` be a commutative ring. Multiplying in the Pontryagin ring `H_*(G; k)` by the
images under `g` of the reduced classes of `Y` gives, in every degree `n`, a morphism

`⨁_{p + q = n} Hₚ(G; k) ⊗ H~_q(Y; k) ⟶ Hₙ(G; k)`, `b ⊗ a ↦ b · g_* a`.

This file gives a criterion for it to be an isomorphism, in terms of the two maps `G × Y ⟶ G` given
by `(a, y) ↦ a` and `(a, y) ↦ a * g y`: it is one if the two maps together identify `Hₙ(G × Y; k)`
with two copies of `Hₙ(G; k)`, and the Künneth map of `G` and `Y` is an isomorphism in degree `n`
(`TopCat.isIso_pontryaginRightMul`).

The reason is that, in the Künneth decomposition, the classes `b × a` with `a` reduced make up the
kernel of the first projection: its section `a ↦ (a, y₀)` at a point `y₀` of `Y` splits off the
remaining summand. So the second map sends their span isomorphically onto `Hₙ(G; k)`, and it takes
`b × a` to `b · g_* a`.

For the loop space `G = Ω ΣX` and the unit `g : X ⟶ Ω ΣX` this is the algebraic half of the theorem
of Bott and Samelson, see `TauCeti.ReducedSuspension.isIso_pontryaginRightMul_meridian`.

## Main definitions and results

* `TopCat.pontryaginRightMul`: the morphism `b ⊗ a ↦ b · g_* a`.
* `TopCat.ι_pontryaginRightMul`, `TopCat.pontryaginRightMul_ι_tmul`: its restriction to the summand
  `Hₚ(G; k) ⊗ H~_q(Y; k)`, and its value on `b ⊗ a`.
* `TopCat.isIso_pontryaginRightMul`: the criterion for it to be an isomorphism.

## References

* R. Bott and H. Samelson, *On the Pontryagin product in spaces of paths*, Comment. Math. Helv. 27
  (1953), 320–337.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII, Section 2.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology MonObj
open scoped TensorProduct

universe w

namespace TopCat

variable (k : Type w) [CommRing k] {G Y : TopCat.{w}} [MonObj G] (g : Y ⟶ G) (n : ℕ)

/-- **Pontryagin multiplication by the reduced classes of a family of points** `g : Y ⟶ G` of a
monoid object `G` of `TopCat`: the morphism `⨁_{p + q = n} Hₚ(G; k) ⊗ H~_q(Y; k) ⟶ Hₙ(G; k)`
sending `b ⊗ a` to the Pontryagin product `b · g_* a`. -/
def pontryaginRightMul :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj G)
        (fun q ↦ (TauCeti.reducedSingularHomologyFunctor (𝟙_ (ModuleCat.{w} k)) q).obj Y) n ⟶
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).obj G :=
  GradedObject.Monoidal.tensorObjDesc fun p q h ↦
    (_ ◁ ((TauCeti.reducedSingularHomologyι (𝟙_ (ModuleCat.{w} k)) q).app Y ≫
      ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).map g)) ≫
      pontryaginProduct G (𝟙_ (ModuleCat.{w} k)) p q n h

/-- On the summand `Hₚ(G; k) ⊗ H~_q(Y; k)`, `TopCat.pontryaginRightMul` is the map induced by `g`
on the second factor followed by the Pontryagin product. -/
@[reassoc (attr := simp)]
lemma ι_pontryaginRightMul (p q : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj
        (fun p ↦ ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj G)
        (fun q ↦ (TauCeti.reducedSingularHomologyFunctor (𝟙_ (ModuleCat.{w} k)) q).obj Y) p q n h ≫
      pontryaginRightMul k g n =
    (_ ◁ ((TauCeti.reducedSingularHomologyι (𝟙_ (ModuleCat.{w} k)) q).app Y ≫
      ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).map g)) ≫
      pontryaginProduct G (𝟙_ (ModuleCat.{w} k)) p q n h :=
  GradedObject.Monoidal.ι_tensorObjDesc _ _ _ _

/-- The value of `TopCat.pontryaginRightMul` on `b ⊗ a` is the Pontryagin product `b · g_* a`. -/
lemma pontryaginRightMul_ι_tmul (p q : ℕ) (h : p + q = n)
    (b : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj G)
    (a : (TauCeti.reducedSingularHomologyFunctor (𝟙_ (ModuleCat.{w} k)) q).obj Y) :
    pontryaginRightMul k g n (GradedObject.Monoidal.ιTensorObj
        (fun p ↦ ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj G)
        (fun q ↦ (TauCeti.reducedSingularHomologyFunctor (𝟙_ (ModuleCat.{w} k)) q).obj Y) p q n h
          (b ⊗ₜ a)) =
      pontryaginMul k G p q n h b (((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).map g
        ((TauCeti.reducedSingularHomologyι (𝟙_ (ModuleCat.{w} k)) q).app Y a)) := by
  rw [pontryaginMul_apply]
  exact ConcreteCategory.congr_hom (ι_pontryaginRightMul k g n p q h) (b ⊗ₜ a)

/-! ### The cross product with coefficients in the ring -/

/-- The homology cross product with coefficients in the ring `k`, that is, followed by the map
induced by the unitor `k ⊗ k ≅ k`. -/
private def crossUnit (A B : TopCat.{w}) (p q : ℕ) (h : p + q = n) :
    ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj A ⊗
        ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).obj B ⟶
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).obj (A ⊗ B) :=
  singularHomologyCross A B _ _ p q n h ≫
    ((singularHomologyFunctor _ n).map (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (A ⊗ B)

private lemma crossUnit_naturality {A B B' : TopCat.{w}} (f : B ⟶ B')
    (p q : ℕ) (h : p + q = n) :
    crossUnit k n A B p q h ≫
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).map (A ◁ f) =
      (_ ◁ ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).map f) ≫
        crossUnit k n A B' p q h := by
  have := singularHomologyCross_naturality (𝟙 A) f (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) p q n h
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at this
  rw [crossUnit, crossUnit, Category.assoc, ← NatTrans.naturality, reassoc_of% this]

/-- The cross product followed by `(a, y) ↦ a * g y` is the Pontryagin product with the image of the
second factor under `g`. -/
private lemma crossUnit_comp_map_mul (p q : ℕ) (h : p + q = n) :
    crossUnit k n G Y p q h ≫
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).map (G ◁ g ≫ μ[G]) =
      (_ ◁ ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).map g) ≫
        pontryaginProduct G (𝟙_ (ModuleCat.{w} k)) p q n h := by
  rw [Functor.map_comp, reassoc_of% (crossUnit_naturality k n g p q h), pontryaginProduct_def,
    crossUnit, Category.assoc]
  -- the multiplication of the unit `𝟙_ (ModuleCat k)` is its left unitor
  rfl

/-! ### The criterion -/

/-- Let `f` and `m` be linear maps `B ⟶ H` which together identify `B` with two copies of `H`, and
let `J : A ⟶ B` be a map with a retraction `R` whose image is the kernel of `f`: it lies in the
kernel, and `R ≫ J` is the identity up to a map factoring through `f`. Then `J ≫ m` is an
isomorphism. -/
private lemma isIso_comp_of_bijective_prod {A B H : ModuleCat.{w} k} (J : A ⟶ B) (R : B ⟶ A)
    (f m : B ⟶ H) (s : H ⟶ B) (hJR : J ≫ R = 𝟙 _) (hJf : J ≫ f = 0) (hRJ : R ≫ J = 𝟙 _ - f ≫ s)
    (hbij : Function.Bijective fun z ↦ (f z, m z)) : IsIso (J ≫ m) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero _).2 fun t ht ↦ ?_, fun y ↦ ?_⟩
  · have hz : J t = 0 := hbij.1 (Prod.ext (by simpa using ConcreteCategory.congr_hom hJf t)
      (by simpa using ht))
    simpa [hz] using (ConcreteCategory.congr_hom hJR t).symm
  · obtain ⟨z, hz⟩ := hbij.2 (0, y)
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hz
    have h₁' : f z = 0 := h₁
    have hJ : J (R z) = z := by
      simpa [h₁'] using ConcreteCategory.congr_hom hRJ z
    refine ⟨R z, ?_⟩
    rw [ConcreteCategory.comp_apply, hJ]
    exact h₂

/-- `TopCat.isIso_pontryaginRightMul` for a family with a point `y₀`. -/
private lemma isIso_pontryaginRightMul_of_point (y₀ : Y)
    [IsIso (singularHomologyKunneth G Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) n)]
    (hbij : Function.Bijective fun z ↦
      (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).map
          (CartesianMonoidalCategory.fst G Y) z,
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).map (G ◁ g ≫ μ[G]) z)) :
    IsIso (pontryaginRightMul k g n) := by
  let H := (singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)
  let ι (q : ℕ) := (TauCeti.reducedSingularHomologyι (𝟙_ (ModuleCat.{w} k)) q).app Y
  let π (q : ℕ) := TauCeti.reducedSingularHomologyπ (𝟙_ (ModuleCat.{w} k)) y₀ q
  let c : Y ⟶ Y := ofHom (ContinuousMap.const Y y₀)
  let s : G ⟶ G ⊗ Y := CartesianMonoidalCategory.lift (𝟙 G) (ofHom (ContinuousMap.const G y₀))
  -- both maps send `(a, y)` to `(a, y₀)`, by definition
  have hc : G ◁ c = CartesianMonoidalCategory.fst G Y ≫ s := rfl
  -- the Künneth isomorphism with coefficients in the ring
  let K := singularHomologyKunneth G Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) n ≫
    ((singularHomologyFunctor _ n).map (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (G ⊗ Y)
  have hK (p q : ℕ) (h : p + q = n) : GradedObject.Monoidal.ιTensorObj _ _ p q n h ≫ K =
      crossUnit k n G Y p q h := by
    simp [K, crossUnit]
  -- the inclusion of the reduced homology of `Y` and the projection onto it, tensored with the
  -- homology of `G`
  let e (p : ℕ) := 𝟙 (((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj G)
  let J := GradedObject.Monoidal.tensorHom e ι n
  let P := GradedObject.Monoidal.tensorHom e π n
  have hJP : J ≫ P = 𝟙 _ := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    rw [GradedObject.Monoidal.ι_tensorHom_assoc, GradedObject.Monoidal.ι_tensorHom, id_tensorHom,
      id_tensorHom, ← whiskerLeft_comp_assoc, TauCeti.reducedSingularHomologyι_comp_π,
      whiskerLeft_id, Category.id_comp, Category.comp_id]
  have hJmul : (J ≫ K) ≫ H.map (G ◁ g ≫ μ[G]) = pontryaginRightMul k g n := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    rw [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc, id_tensorHom,
      reassoc_of% (hK p q h), ι_pontryaginRightMul, crossUnit_comp_map_mul, whiskerLeft_comp_assoc]
  have hJfst : (J ≫ K) ≫ H.map (CartesianMonoidalCategory.fst G Y) = 0 := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    rw [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc, id_tensorHom,
      reassoc_of% (hK p q h), ← CartesianMonoidalCategory.whiskerLeft_fst G c, Functor.map_comp,
      reassoc_of% (crossUnit_naturality k n c p q h), ← whiskerLeft_comp_assoc,
      TauCeti.reducedSingularHomologyι_app_comp_map_const, MonoidalPreadditive.whiskerLeft_zero,
      zero_comp, comp_zero]
  have hP : P ≫ J ≫ K = K ≫ (𝟙 _ - H.map (G ◁ c)) := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    rw [GradedObject.Monoidal.ι_tensorHom_assoc, id_tensorHom,
      GradedObject.Monoidal.ι_tensorHom_assoc, id_tensorHom, ← whiskerLeft_comp_assoc,
      TauCeti.reducedSingularHomologyπ_comp_ι, hK, reassoc_of% (hK p q h), Preadditive.comp_sub,
      Category.comp_id, crossUnit_naturality, whiskerLeft_sub, whiskerLeft_id,
      Preadditive.sub_comp, Category.id_comp]
  rw [← hJmul]
  refine isIso_comp_of_bijective_prod k (J ≫ K) (inv K ≫ P) _ _ (H.map s) ?_ hJfst ?_ hbij
  · rw [Category.assoc, IsIso.hom_inv_id_assoc, hJP]
  · rw [Category.assoc, hP, IsIso.inv_hom_id_assoc, hc, Functor.map_comp]

/-- **A criterion for Pontryagin multiplication by a family of points to be an isomorphism.** Let
`G` be a monoid object of `TopCat` and `g : Y ⟶ G` a map such that

* the Künneth map of `G` and `Y` is an isomorphism in degree `n`, for instance because `k` is a
  field;
* the maps `(a, y) ↦ a` and `(a, y) ↦ a * g y` identify `Hₙ(G × Y; k)` with two copies of
  `Hₙ(G; k)`.

Then `⨁_{p + q = n} Hₚ(G; k) ⊗ H~_q(Y; k) ⟶ Hₙ(G; k)`, `b ⊗ a ↦ b · g_* a`, is an isomorphism. -/
theorem isIso_pontryaginRightMul
    [IsIso (singularHomologyKunneth G Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) n)]
    (hbij : Function.Bijective fun z ↦
      (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).map
          (CartesianMonoidalCategory.fst G Y) z,
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).map (G ◁ g ≫ μ[G]) z)) :
    IsIso (pontryaginRightMul k g n) := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · -- if `Y` is empty, the source vanishes, and so does the target by `hbij`
    have : IsEmpty (G ⊗ Y : TopCat.{w}) := ⟨fun x ↦ hY.elim (CartesianMonoidalCategory.snd G Y x)⟩
    have hGY := ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularHomology_of_isEmpty (𝟙_ (ModuleCat.{w} k)) (G ⊗ Y) n)
    have hH : IsZero (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).obj G) := by
      refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun a b ↦ ?_⟩
      obtain ⟨x, hx⟩ := hbij.2 (0, a)
      obtain ⟨x', hx'⟩ := hbij.2 (0, b)
      obtain rfl := hGY.elim x x'
      exact congrArg Prod.snd (hx.symm.trans hx')
    refine IsZero.isIso ((IsZero.iff_id_eq_zero _).2 ?_) hH _
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    refine IsZero.eq_of_src ?_ _ _
    exact (tensorLeft _).map_isZero
      (TauCeti.isZero_reducedSingularHomologyFunctor_of_isEmpty _ Y q)
  · exact isIso_pontryaginRightMul_of_point k g n y₀ hbij

end TopCat
