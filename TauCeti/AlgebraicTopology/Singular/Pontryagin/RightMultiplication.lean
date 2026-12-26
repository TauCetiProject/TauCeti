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
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Prod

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
  rw [pontryaginMul_apply, ← CategoryTheory.comp_apply, ι_pontryaginRightMul,
    CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    CategoryTheory.comp_apply]

/-! ### The criterion -/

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
  -- the Künneth isomorphism with coefficients in the ring, natural in the second factor
  let K := (singularHomologyKunnethUnitIso (k := k) G Y n).hom
  let e (p : ℕ) := 𝟙 (((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj G)
  let C := GradedObject.Monoidal.tensorHom e
    (fun q ↦ ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).map c) n
  have hK : C ≫ K = K ≫ H.map (G ◁ c) := by
    simpa only [CategoryTheory.Functor.map_id, id_tensorHom] using
      singularHomologyKunnethUnitIso_hom_naturality (k := k) (𝟙 G) c n
  -- the inclusion of the reduced homology of `Y` and its retraction, tensored with that of `G`
  let J := GradedObject.Monoidal.tensorHom e ι n
  let P := GradedObject.Monoidal.tensorHom e π n
  have hJP : J ≫ P = 𝟙 _ := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    simp [J, P, e, ι, π, ← whiskerLeft_comp_assoc]
  have hJC : J ≫ C = 0 := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    simp [J, C, e, ι, c, ← whiskerLeft_comp_assoc]
  have hPJ : P ≫ J = 𝟙 _ - C := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    simp [J, P, C, e, ι, π, c, ← whiskerLeft_comp_assoc, whiskerLeft_sub, Preadditive.comp_sub,
      Preadditive.sub_comp]
  have hJmul : (J ≫ K) ≫ H.map (G ◁ g ≫ μ[G]) = pontryaginRightMul k g n := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    have := map_tensorHom_map_pontryaginProduct (𝟙 G) g (𝟙_ (ModuleCat.{w} k)) p q n h
    rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at this
    simp [H, J, K, e, ι, this]
  have hJfst : (J ≫ K) ≫ H.map (CartesianMonoidalCategory.fst G Y) = 0 := by
    rw [← CartesianMonoidalCategory.whiskerLeft_fst G c, Functor.map_comp, Category.assoc,
      ← reassoc_of% hK, reassoc_of% hJC, zero_comp]
  -- so `J ≫ K` is the kernel of the first map, which the second one maps bijectively
  have hS : (ShortComplex.mk _ _ hJfst).ShortExact := ShortComplex.Splitting.shortExact
    { r := inv K ≫ P
      s := H.map s
      f_r := by simp [hJP]
      s_g := by simp [s, ← Functor.map_comp]
      id := by simp [reassoc_of% hPJ, Preadditive.sub_comp, Preadditive.comp_sub, hK, hc] }
  have hexact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact
  rw [← hJmul, ConcreteCategory.isIso_iff_bijective]
  -- `hbij` says that `LinearMap.prod` of the two maps is bijective (`LinearMap.coe_prod`)
  convert (LinearMap.bijective_domRestrict_of_bijective_prod hbij).comp
    (hexact.linearEquivOfInjective hS.moduleCat_injective_f).bijective using 1
  exact funext fun x ↦ by simp [H]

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
