/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Monoid
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom

/-!
# The Mumford correspondence on Picard functors

For a line bundle `L` on a monoid scheme `G` over `S`, the normalized Mumford bundle on
`G ×_S G` is a family of line bundles on `G` parametrized by the first factor. It is
rigidified along the unit of the second factor. The family defines a natural transformation
from the functor of points of `G` to its rigidified Picard functor. At a point `a : T ⟶ G`,
its underlying line-bundle class is the translate of `L_T` by `a` divided by `L_T`.
The base factors are the pullbacks of the inverse of `a^*L` and of `e^*L`.

The family is natural in homomorphisms: for `f : G ⟶ H` and a line bundle `L` on `H`, the
family of `f^*L` is that of `L` precomposed with `f` on points and followed by pullback of
rigidified classes along `f` (`mumfordPicardMap_pullback`), that is, `φ_{f^*L} = f^∨ ∘ φ_L ∘ f`.

The family depends only on the normalized Mumford class of `L` (`mumfordPicardMap_eq_iff`), so
it is unchanged by tensoring with a line bundle from the base. Restricting `φ_L(a)` along the
section of `T ×_S G` given by a `T`-point `b` gives the pairing `⟨a, b⟩` of `L`
(`pullback_toLineBundleClass_mumfordPicardMap_app`). Consequently the family is multiplicative
on `T`-points for every test scheme `T` exactly when the cube class of `L` is trivial, and already
when it is multiplicative on the universal pair of points `fst, snd` of `G ×_S G`
(`cubeClass_eq_one_iff_mumfordPicardMap_app_fst_mul_snd`,
`cubeClass_eq_one_iff_mumfordPicardMap_app_mul`). In that case it is a monoid homomorphism
`mumfordPicardHom` on `T`-points, natural in `T`, which on a group scheme sends inverses to
inverses (`mumfordPicardMap_app_inv_of_cubeClass_eq_one`), and it is invariant under translating
`L` by an `S`-point (`mumfordPicardMap_pullback_mulLeft_of_cubeClass_eq_one`). The theorem of the
cube says that the cube class of a line bundle on an abelian scheme is trivial.

Its kernel at `T` is the subgroup `K(L)(T)` of `T`-points in the kernel of the pairing of `L`
(`mumfordPicardMap_app_eq_one_iff`).

For an abelian variety this is the family underlying the map to the dual abelian variety.

## References

* B. Conrad, *Polarizations*, Example 2.2.
* D. Mumford, *Abelian Varieties*, §6, Corollaries 2–4.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1, Theorem 1.3.
* J. S. Milne, *Abelian Varieties* (2008), Theorem 5.5 and Remark 5.6.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

noncomputable section

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- The normalized Mumford bundle on `G ×_S G`, rigidified along the unit of the second factor
for the projection onto the first factor. -/
def mumfordRigidifiedLineBundle (L : InvertibleSheaf G.left) :
    RigidifiedLineBundle
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) G) where
  lineBundle := mumfordLineBundle G L
  rigidification :=
    (Scheme.Modules.pullbackCongr (baseChangeSection_eq_lift_left η[G] G)).app _ ≪≫
      mumfordLineBundleFstRigidification G L

/-- The rigidified Mumford bundle uses the first-axis trivialization, transported along the
identification of the base-changed unit section with `x ↦ (x, 1)`. -/
theorem mumfordRigidifiedLineBundle_eq (L : InvertibleSheaf G.left) :
    mumfordRigidifiedLineBundle L =
      { lineBundle := mumfordLineBundle G L
        rigidification :=
          (Scheme.Modules.pullbackCongr (baseChangeSection_eq_lift_left η[G] G)).app _ ≪≫
            mumfordLineBundleFstRigidification G L } :=
  (rfl)

/-- The family of translated line bundles associated to `L`, rigidified along the unit.
The value on the identity morphism of `G` is the normalized Mumford bundle on `G ×_S G`. -/
def mumfordPicardMap (L : InvertibleSheaf G.left) :
    uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardFunctor G.hom η[G].left
      (η[G].w.trans Over.tensorUnit_hom) ⋙ forget CommGrpCat :=
  uliftYonedaEquiv.symm (RigidifiedLineBundleClass.mk (mumfordRigidifiedLineBundle L))

/-- Under the lifted Yoneda equivalence, the Mumford family corresponds to the class of the
normalized Mumford bundle with its rigidification. -/
-- Rewrite before simplifying the object type of the composed functor.
@[simp↓]
theorem uliftYonedaEquiv_mumfordPicardMap (L : InvertibleSheaf G.left) :
    uliftYonedaEquiv (mumfordPicardMap L) =
      RigidifiedLineBundleClass.mk (mumfordRigidifiedLineBundle L) :=
  uliftYonedaEquiv.apply_symm_apply _

private theorem toLineBundleClass_injective_baseChangeUnit (T : Over S) :
    Function.Injective (RigidifiedLineBundleClass.toLineBundleClass
      (s := baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) :=
  RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
    (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)

/-- At a point `a : T ⟶ G`, the Mumford family pulls back the normalized rigidified
bundle along the base change induced by `a`. -/
theorem mumfordPicardMap_app (L : InvertibleSheaf G.left) {T : Over S} (a : T ⟶ G) :
    (mumfordPicardMap L).app (op T) ⟨a⟩ = RigidifiedLineBundleClass.pullback
      (baseChangeSection_comp_baseChangeMap G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) a)
      (RigidifiedLineBundleClass.mk (mumfordRigidifiedLineBundle L)) := by
  rw [← rigidifiedPicardFunctor_map_apply]
  have h := uliftYonedaEquiv_symm_apply_app.{u + 1}
    (F := rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) ⋙
      forget CommGrpCat) (RigidifiedLineBundleClass.mk (mumfordRigidifiedLineBundle L)) (op T)
  exact congrArg (fun f ↦ f ⟨a⟩) h

/-- The underlying line-bundle class of the Mumford family at a point `a : T ⟶ G` is the
pullback of the normalized Mumford class along `a × id`. -/
theorem toLineBundleClass_mumfordPicardMap_app_eq_pullback (L : InvertibleSheaf G.left) {T : Over S}
    (a : T ⟶ G) :
    RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap L).app (op T) ⟨a⟩) =
      LineBundleClass.pullback (a ▷ G).left (mumfordClass G (LineBundleClass.mk L)) := by
  rw [mumfordPicardMap_app, RigidifiedLineBundleClass.toLineBundleClass_pullback,
    RigidifiedLineBundleClass.toLineBundleClass_mk, baseChangeMap_eq_whiskerRight_left]
  exact congrArg (LineBundleClass.pullback (a ▷ G).left) (mk_mumfordLineBundle G L)

/-- The underlying line-bundle class of the Mumford family at a point `a : T ⟶ G` is the
pairing `⟨fst ≫ a, snd⟩` of the class of `L` on `T ×_S G`. -/
theorem toLineBundleClass_mumfordPicardMap_app_eq_pairing (L : InvertibleSheaf G.left)
    {T : Over S} (a : T ⟶ G) :
    RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap L).app (op T) ⟨a⟩) =
      LineBundleClass.pairing (LineBundleClass.mk L) (fst T G ≫ a) (snd T G) := by
  rw [toLineBundleClass_mumfordPicardMap_app_eq_pullback, pullback_whiskerRight_mumfordClass]

/-- Two line bundles have the same Mumford family exactly when they have the same normalized
Mumford class on `G ×ₛ G`. -/
theorem mumfordPicardMap_eq_iff {L M : InvertibleSheaf G.left} :
    mumfordPicardMap L = mumfordPicardMap M ↔
      mumfordClass G (LineBundleClass.mk L) = mumfordClass G (LineBundleClass.mk M) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- Evaluate both families at the identity point of `G`.
    have h' := congrArg
      (fun φ ↦ RigidifiedLineBundleClass.toLineBundleClass (φ.app (op G) ⟨𝟙 G⟩)) h
    simpa only [toLineBundleClass_mumfordPicardMap_app_eq_pullback, id_whiskerRight,
      Over.id_left, LineBundleClass.pullback_id] using h'
  · apply uliftYonedaEquiv.injective
    rw [uliftYonedaEquiv_mumfordPicardMap, uliftYonedaEquiv_mumfordPicardMap]
    apply toLineBundleClass_injective_baseChangeUnit (G := G) G
    simp only [RigidifiedLineBundleClass.toLineBundleClass_mk, mumfordRigidifiedLineBundle_eq,
      mk_mumfordLineBundle, h]

/-- The Mumford family depends only on the line-bundle class of its input. -/
theorem mumfordPicardMap_congr {L M : InvertibleSheaf G.left}
    (h : LineBundleClass.mk L = LineBundleClass.mk M) :
    mumfordPicardMap L = mumfordPicardMap M :=
  mumfordPicardMap_eq_iff.mpr (congrArg (mumfordClass G) h)

/-- Tensoring with a line bundle pulled back from the base does not change the Mumford family:
`φ_{L ⊗ π^*N} = φ_L`. -/
@[simp]
theorem mumfordPicardMap_tensorProduct_pullback_hom (L : InvertibleSheaf G.left)
    (N : InvertibleSheaf S) :
    mumfordPicardMap (InvertibleSheaf.tensorProduct L ((InvertibleSheaf.pullback G.hom).obj N)) =
      mumfordPicardMap L := by
  rw [mumfordPicardMap_eq_iff, LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk]
  simp only [map_mul, mumfordClass_pullback_hom, _root_.mul_one]

/-- Evaluating the Mumford family at a `T`-point `a` and then restricting along the section
`(𝟙 T, b)` of `T ×_S G` given by a `T`-point `b` gives the pairing `⟨a, b⟩` of the class of `L`. -/
-- Rewrite before `Over.lift_left` expands the slice lift.
@[simp↓]
theorem pullback_toLineBundleClass_mumfordPicardMap_app (L : InvertibleSheaf G.left) {T : Over S}
    (a b : T ⟶ G) :
    LineBundleClass.pullback (lift (𝟙 T) b).left
      (RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap L).app (op T) ⟨a⟩)) =
      LineBundleClass.pairing (LineBundleClass.mk L) a b := by
  rw [toLineBundleClass_mumfordPicardMap_app_eq_pullback, LineBundleClass.pullback_comp,
    ← Over.comp_left]
  simp only [mumfordClass_eq_pairing, LineBundleClass.pullback_pairing, lift_whiskerRight,
    Category.id_comp, lift_fst, lift_snd]

/-- Evaluating the Mumford family at a `T`-point `a` and then restricting along an arbitrary point
`x : U ⟶ T ×_S G` over `T` gives the pairing of the class of `L` at the composite of `U ⟶ T` with
`a` and the point of `G` underlying `x`. This generalizes
`pullback_toLineBundleClass_mumfordPicardMap_app`, which is the case of the section `(𝟙 T, b)`. -/
theorem pullback_left_toLineBundleClass_mumfordPicardMap_app (L : InvertibleSheaf G.left)
    {T : Over S} (a : T ⟶ G) {U : Over T.left} (x : U ⟶ Over.mk (pullback.fst T.hom G.hom)) :
    LineBundleClass.pullback x.left (RigidifiedLineBundleClass.toLineBundleClass
      ((mumfordPicardMap L).app (op T) ⟨a⟩)) =
      LineBundleClass.pairing (LineBundleClass.mk L)
        ((Over.homMk U.hom : (Over.map T.hom).obj U ⟶ T) ≫ a)
        (baseChangePointToBase G.hom T.hom x) := by
  let X : (Over.map T.hom).obj U ⟶ T ⊗ G := Over.homMk x.left (by
    rw [Over.tensorObj_hom, Over.map_obj_hom, ← Category.assoc]
    exact congrArg (· ≫ T.hom) x.w)
  have hX : X ≫ fst T G = Over.homMk U.hom := by
    ext
    exact x.w
  have hX' : X ≫ snd T G = baseChangePointToBase G.hom T.hom x := by
    ext
    simp only [Over.comp_left, Over.homMk_left, Over.snd_left, baseChangePointToBase_left, X]
  rw [toLineBundleClass_mumfordPicardMap_app_eq_pairing]
  refine (LineBundleClass.pullback_pairing _ X _ _).trans ?_
  rw [← Category.assoc, hX, hX']

/-- At a point `a`, the Mumford family for `f^*L` is the pullback along `id × f` of the
Mumford family for `L` at `a ≫ f`. -/
theorem mumfordPicardMap_app_pullback {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f]
    (L : InvertibleSheaf H.left) {T : Over S} (a : T ⟶ G) :
    (mumfordPicardMap ((InvertibleSheaf.pullback f.left).obj L)).app (op T) ⟨a⟩ =
      (rigidifiedPicardFunctorPullback (η[G].w.trans Over.tensorUnit_hom)
        (η[H].w.trans Over.tensorUnit_hom) f (Over.one_hom_left f)).app
        (op T) ((mumfordPicardMap L).app (op T) ⟨a ≫ f⟩) := by
  refine Eq.trans ?_ (rigidifiedPicardFunctorPullback_app_apply _ _ f _ (op T) _).symm
  apply toLineBundleClass_injective_baseChangeUnit (G := G) T
  have h : (a ▷ G) ≫ (f ⊗ₘ f) = (T ◁ f) ≫ (a ≫ f) ▷ H := by
    rw [whiskerRight_comp_tensorHom, tensorHom_def']
  refine Eq.trans ?_ (RigidifiedLineBundleClass.toLineBundleClass_pullback _ _).symm
  simp only [toLineBundleClass_mumfordPicardMap_app_eq_pullback, ← LineBundleClass.pullback_mk,
    ← pullback_mumfordClass, LineBundleClass.pullback_comp, ← Over.comp_left, h]

/-- **The Mumford map of a pullback**, `φ_{f^*L} = f^∨ ∘ φ_L ∘ f`: for a homomorphism
`f : G ⟶ H` of monoid schemes and a line bundle `L` on `H`, the Mumford family of `f^*L` is the
Mumford family of `L` precomposed with `f` on points and followed by pullback of rigidified
classes along `f`. -/
theorem mumfordPicardMap_pullback {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f]
    (L : InvertibleSheaf H.left) :
    mumfordPicardMap ((InvertibleSheaf.pullback f.left).obj L) =
      uliftYoneda.{u + 1}.map f ≫ mumfordPicardMap L ≫
        Functor.whiskerRight (rigidifiedPicardFunctorPullback (η[G].w.trans Over.tensorUnit_hom)
          (η[H].w.trans Over.tensorUnit_hom) f (Over.one_hom_left f))
          (forget CommGrpCat) := by
  ext T ⟨a⟩
  -- Composites of maps of types apply their components in turn, and `uliftYoneda.map f` sends
  -- `⟨a⟩` to `⟨a ≫ f⟩`, so the pointwise identity is the value at `⟨a⟩`.
  exact mumfordPicardMap_app_pullback f L a

/-- On `T`-points the normalized class is `tₐ^*L_T ⊗ L_T⁻¹` with the inverse of the
pullback of `a^*L` and the pullback of `e^*L` from the base. The product
`(fst T G ≫ a) * snd T G` sends `(t, x)` to `a(t)x`. -/
theorem toLineBundleClass_mumfordPicardMap_app (L : InvertibleSheaf G.left) {T : Over S}
    (a : T ⟶ G) :
    RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap L).app (op T) ⟨a⟩) =
      LineBundleClass.pullback ((fst T G ≫ a) * snd T G).left (LineBundleClass.mk L) /
        (LineBundleClass.pullback (fst T G ≫ a).left (LineBundleClass.mk L) *
         LineBundleClass.pullback (snd T G).left (LineBundleClass.mk L)) *
      LineBundleClass.pullback (toUnit (T ⊗ G) ≫ η[G]).left (LineBundleClass.mk L) := by
  rw [toLineBundleClass_mumfordPicardMap_app_eq_pairing, LineBundleClass.pairing_def,
    Hom.one_def]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- The Mumford family takes the unit point to the trivial rigidified line-bundle class. -/
@[simp]
theorem mumfordPicardMap_app_one (L : InvertibleSheaf G.left) (T : Over S) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ULift.{u + 1} (T ⟶ G))
      (Y := ToType ((rigidifiedPicardFunctor G.hom η[G].left
        (η[G].w.trans Over.tensorUnit_hom)).obj (op T)))
      ((mumfordPicardMap L).app (op T)) ⟨(1 : T ⟶ G)⟩ =
      (1 : RigidifiedLineBundleClass
        (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) := by
  have h : ((1 : T ⟶ G) ▷ G) = snd T G ≫ lift (toUnit G ≫ η[G]) (𝟙 G) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [whiskerRight_fst, Category.assoc, lift_fst, Hom.one_def,
        comp_toUnit_assoc]
    · simp only [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  apply toLineBundleClass_injective_baseChangeUnit (G := G) T
  rw [toLineBundleClass_mumfordPicardMap_app_eq_pullback,
    RigidifiedLineBundleClass.toLineBundleClass_one, h, Over.comp_left,
    ← LineBundleClass.pullback_comp]
  simp only [pullback_lift_unit_id_mumfordClass, LineBundleClass.pullback_one]

/-- The Mumford family of a line bundle pulled back from the base takes every point to the
trivial rigidified line-bundle class. -/
@[simp]
theorem mumfordPicardMap_app_pullback_hom (L : InvertibleSheaf S) {T : Over S} (a : T ⟶ G) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ULift.{u + 1} (T ⟶ G))
      (Y := ToType ((rigidifiedPicardFunctor G.hom η[G].left
        (η[G].w.trans Over.tensorUnit_hom)).obj (op T)))
      ((mumfordPicardMap ((InvertibleSheaf.pullback G.hom).obj L)).app (op T)) ⟨a⟩ = 1 := by
  -- Use the explicit class group instance so `toLineBundleClass_one` can rewrite.
  change _ = (1 : RigidifiedLineBundleClass
    (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T))
  apply toLineBundleClass_injective_baseChangeUnit (G := G) T
  rw [toLineBundleClass_mumfordPicardMap_app_eq_pullback,
    RigidifiedLineBundleClass.toLineBundleClass_one, ← LineBundleClass.pullback_mk,
    mumfordClass_pullback_hom, LineBundleClass.pullback_one]

/-- Tensor product of line bundles gives pointwise tensor product of their Mumford families. -/
theorem mumfordPicardMap_app_tensorProduct (L M : InvertibleSheaf G.left) {T : Over S}
    (a : T ⟶ G) :
    (mumfordPicardMap (InvertibleSheaf.tensorProduct L M)).app (op T) ⟨a⟩ =
      ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
        (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) *
        (mumfordPicardMap M).app (op T) ⟨a⟩ := by
  apply toLineBundleClass_injective_baseChangeUnit (G := G) T
  refine Eq.trans ?_ (RigidifiedLineBundleClass.toLineBundleClass_mul _ _).symm
  simp only [toLineBundleClass_mumfordPicardMap_app_eq_pullback,
    LineBundleClass.mk_tensorProduct, map_mul, LineBundleClass.pullback_mul]

section Cube

/-- **The Mumford family is a homomorphism under the cube identity.** If the class of `L` has
trivial cube class, then at the product of two points `a` and `b` the Mumford family is the product
of its values at `a` and at `b`. -/
theorem mumfordPicardMap_app_mul_of_cubeClass_eq_one {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a b : T ⟶ G) :
    (mumfordPicardMap L).app (op T) ⟨a * b⟩ =
      ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
        (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) *
        (mumfordPicardMap L).app (op T) ⟨b⟩ := by
  apply toLineBundleClass_injective_baseChangeUnit (G := G) T
  refine Eq.trans ?_ (RigidifiedLineBundleClass.toLineBundleClass_mul _ _).symm
  simp only [toLineBundleClass_mumfordPicardMap_app_eq_pairing, MonObj.comp_mul]
  exact LineBundleClass.pairing_mul_left_of_cubeClass_eq_one hc _ _ _

/-- If the class of `L` has trivial cube class on a group scheme `G`, then the Mumford family sends
the inverse of a point to the inverse of its value. -/
theorem mumfordPicardMap_app_inv_of_cubeClass_eq_one {G : Over S} [GrpObj G]
    {L : InvertibleSheaf G.left} (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1)
    {T : Over S} (a : T ⟶ G) :
    (mumfordPicardMap L).app (op T) ⟨(a⁻¹ : T ⟶ G)⟩ =
      ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
        (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T))⁻¹ := by
  have h := mumfordPicardMap_app_mul_of_cubeClass_eq_one hc a⁻¹ a
  rw [inv_mul_cancel, mumfordPicardMap_app_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The Mumford family of `L` is multiplicative on the universal pair of points `fst, snd` of
`G ×_S G` exactly when the cube class of `L` is trivial. -/
theorem cubeClass_eq_one_iff_mumfordPicardMap_app_fst_mul_snd (L : InvertibleSheaf G.left) :
    LineBundleClass.cubeClass (LineBundleClass.mk L) = 1 ↔
      (mumfordPicardMap L).app (op (G ⊗ G)) ⟨fst G G * snd G G⟩ =
        ((mumfordPicardMap L).app (op (G ⊗ G)) ⟨fst G G⟩ : RigidifiedLineBundleClass
          (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (G ⊗ G))) *
        (mumfordPicardMap L).app (op (G ⊗ G)) ⟨snd G G⟩ := by
  refine ⟨fun hc ↦ mumfordPicardMap_app_mul_of_cubeClass_eq_one hc _ _, fun h ↦ ?_⟩
  -- The underlying classes of both sides are the two sides of the cube relation.
  have hc := (congrArg RigidifiedLineBundleClass.toLineBundleClass h).trans
    (RigidifiedLineBundleClass.toLineBundleClass_mul _ _)
  simp only [toLineBundleClass_mumfordPicardMap_app_eq_pairing, MonObj.comp_mul] at hc
  -- The universal triple of `(G ×_S G) ×_S G` is the identity.
  have hid : lift (lift (fst (G ⊗ G) G ≫ fst G G) (fst (G ⊗ G) G ≫ snd G G)) (snd (G ⊗ G) G) =
      𝟙 ((G ⊗ G) ⊗ G) := by
    ext <;> simp
  rw [← LineBundleClass.pullback_id (LineBundleClass.cubeClass _), ← Over.id_left, ← hid,
    LineBundleClass.pullback_cubeClass, div_eq_one, hc]

/-- The Mumford family of `L` is multiplicative on the points of `G` over every test scheme
exactly when the cube class of `L` is trivial. -/
theorem cubeClass_eq_one_iff_mumfordPicardMap_app_mul (L : InvertibleSheaf G.left) :
    LineBundleClass.cubeClass (LineBundleClass.mk L) = 1 ↔
      ∀ (T : Over S) (a b : T ⟶ G),
        (mumfordPicardMap L).app (op T) ⟨a * b⟩ =
          ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
            (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) *
          (mumfordPicardMap L).app (op T) ⟨b⟩ :=
  ⟨fun hc _ a b ↦ mumfordPicardMap_app_mul_of_cubeClass_eq_one hc a b,
    fun h ↦ (cubeClass_eq_one_iff_mumfordPicardMap_app_fst_mul_snd L).mpr (h _ _ _)⟩

/-- **The Mumford homomorphism.** For a line bundle `L` whose cube class is trivial, the Mumford
family `a ↦ φ_L(a)` on `T`-points, as a monoid homomorphism to the group of rigidified
line-bundle classes on `T ×_S G`. The construction for each test scheme `T` follows
`TauCeti.AlgebraicGeometry.LineBundleClass.pairingHom`, which does the same for the pairing. -/
def mumfordPicardHom {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) (T : Over S) :
    (T ⟶ G) →* RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T) where
  toFun a := (mumfordPicardMap L).app (op T) ⟨a⟩
  map_one' := mumfordPicardMap_app_one L T
  map_mul' := mumfordPicardMap_app_mul_of_cubeClass_eq_one hc

/-- The Mumford homomorphism evaluates the Mumford family. -/
@[simp]
theorem mumfordPicardHom_apply {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    mumfordPicardHom hc T a = (mumfordPicardMap L).app (op T) ⟨a⟩ :=
  (rfl)

/-- The Mumford homomorphism is natural in the test scheme: pulling `φ_L(a)` back along
`g : T' ⟶ T` gives `φ_L(g ≫ a)`. -/
theorem rigidifiedPicardFunctor_map_mumfordPicardHom {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T T' : Over S} (g : T' ⟶ T)
    (a : T ⟶ G) :
    (rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)).map g.op
      (mumfordPicardHom hc T a) = mumfordPicardHom hc T' (g ≫ a) := by
  simp only [mumfordPicardHom_apply]
  exact (types_congr_hom ((mumfordPicardMap L).naturality g.op) ⟨a⟩).symm

/-- **Translation invariance of the Mumford family**, `φ_{t_a^*L} = φ_L`: for a line bundle with
trivial cube class and an `S`-point `a` of `G`, the left translate of `L` by `a`, its pullback
along left multiplication `t_a = TauCeti.MonObj.mulLeft a`, has the same Mumford family as `L`. -/
@[simp]
theorem mumfordPicardMap_pullback_mulLeft_of_cubeClass_eq_one {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) (a : 𝟙_ (Over S) ⟶ G) :
    mumfordPicardMap ((InvertibleSheaf.pullback (TauCeti.MonObj.mulLeft a).left).obj L) =
      mumfordPicardMap L := by
  rw [mumfordPicardMap_eq_iff, ← LineBundleClass.pullback_mk,
    mumfordClass_pullback_mulLeft_of_cubeClass_eq_one G hc]

end Cube

section Group

variable {G : Over S} [GrpObj G]

/-- **The kernel of the Mumford family.** The Mumford family of `L` sends a `T`-point `a` to the
trivial rigidified class exactly when `a` is in the kernel of the pairing of the class of `L`:
the kernel of `φ_L` is `K(L)`. -/
theorem mumfordPicardMap_app_eq_one_iff (L : InvertibleSheaf G.left) {T : Over S} (a : T ⟶ G) :
    ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
        (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) = 1 ↔
      a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T := by
  rw [mem_pairingKernel_iff_pullback_mumfordClass,
    ← toLineBundleClass_mumfordPicardMap_app_eq_pullback,
    ← RigidifiedLineBundleClass.toLineBundleClass_one]
  exact (toLineBundleClass_injective_baseChangeUnit (G := G) T).eq_iff.symm

end Group

section BaseChange

variable {S S' : Scheme.{u}} {G : Over S} [MonObj G] (g : S' ⟶ S)

attribute [local instance] baseChangeMonObj

private theorem pullback_toLineBundleClass_mumfordPicardMap_app_baseChange
    (L : InvertibleSheaf G.left) {T : Over S'} (a : T ⟶ Over.mk (pullback.fst g G.hom))
    (a₀ : (Over.map g).obj T ⟶ G) (ha₀ : a₀.left = a.left ≫ pullback.snd g G.hom) :
    LineBundleClass.pullback (pullbackRightPullbackFstIso g G.hom T.hom).inv
      (RigidifiedLineBundleClass.toLineBundleClass
        ((mumfordPicardMap ((InvertibleSheaf.pullback (pullback.snd g G.hom)).obj L)).app
          (op T) ⟨a⟩)) =
      RigidifiedLineBundleClass.toLineBundleClass
        ((mumfordPicardMap L).app (op ((Over.map g).obj T)) ⟨a₀⟩) := by
  let G' : Over S' := Over.mk (pullback.fst g G.hom)
  let q := (pullbackRightPullbackFstIso g G.hom T.hom).inv
  rw [toLineBundleClass_mumfordPicardMap_app, toLineBundleClass_mumfordPicardMap_app]
  simp only [← LineBundleClass.pullback_mk, div_eq_mul_inv, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_inv, LineBundleClass.pullback_comp]
  have hfst : q ≫ (fst T G' ≫ a).left ≫ pullback.snd g G.hom =
      (fst ((Over.map g).obj T) G ≫ a₀).left := by
    simp [q, G', ha₀]
  have hsnd : q ≫ (snd T G').left ≫ pullback.snd g G.hom =
      (snd ((Over.map g).obj T) G).left := by
    simp [q, G']
  have hmul : q ≫ ((fst T G' ≫ a) * snd T G').left ≫ pullback.snd g G.hom =
      ((fst ((Over.map g).obj T) G ≫ a₀) * snd ((Over.map g).obj T) G).left := by
    simp only [Hom.mul_def, Over.comp_left, Category.assoc, baseChangeMonObj_mul_left_snd]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc,
        G', Over.lift_left, Over.mk_hom]
      exact hfst
    · simp only [Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc,
        G', Over.lift_left, Over.mk_hom]
      exact hsnd
  have hone : q ≫ (toUnit (T ⊗ G') ≫ η[G']).left ≫ pullback.snd g G.hom =
      (toUnit (((Over.map g).obj T) ⊗ G) ≫ η[G]).left := by
    -- The class uses the terminal map, whose underlying map is the structure morphism.
    change
      q ≫ (pullback.fst T.hom (pullback.fst g G.hom) ≫ T.hom) ≫
        η[G'].left ≫ pullback.snd g G.hom =
      (toUnit (((Over.map g).obj T) ⊗ G) ≫ η[G]).left
    simp [q, G', Over.comp_left]
  rw [hmul, hfst, hsnd, hone]

/-- The comparison of rigidified Picard functors carries the Mumford family of a pulled-back
bundle to the original Mumford family evaluated at the corresponding point. -/
theorem mumfordPicardMap_app_baseChange (L : InvertibleSheaf G.left) {T : Over S'}
    (a : T ⟶ Over.mk (pullback.fst g G.hom)) :
    (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
      (η[G].w.trans Over.tensorUnit_hom)).hom.app (op T)
      ((mumfordPicardMap ((InvertibleSheaf.pullback (pullback.snd g G.hom)).obj L)).app (op T)
        ⟨a⟩) =
      (mumfordPicardMap L).app (op ((Over.map g).obj T)) ⟨Over.homMk
        (a.left ≫ pullback.snd g G.hom)
        (by
          rw [Category.assoc, ← pullback.condition, ← Category.assoc]
          exact congrArg (fun f ↦ f ≫ g) a.w)⟩ := by
  apply toLineBundleClass_injective_baseChangeUnit (G := G) ((Over.map g).obj T)
  let b : RigidifiedLineBundleClass (baseChangeSection (pullback.fst g G.hom)
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g))
      (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g)) T) :=
    (mumfordPicardMap ((InvertibleSheaf.pullback (pullback.snd g G.hom)).obj L)).app (op T) ⟨a⟩
  -- Use the explicit class carrier because the functor's object only unfolds to it during
  -- definitional equality checking, so the comparison lemma cannot rewrite the original term.
  change RigidifiedLineBundleClass.toLineBundleClass
      ((rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
        (η[G].w.trans Over.tensorUnit_hom)).hom.app (op T) b) = _
  have hb := rigidifiedPicardFunctorBaseChangeIso_hom_app_apply G.hom g η[G].left
    (η[G].w.trans Over.tensorUnit_hom) (op T) b
  refine (congrArg RigidifiedLineBundleClass.toLineBundleClass hb).trans ?_
  rw [RigidifiedLineBundleClass.toLineBundleClass_pullback]
  exact pullback_toLineBundleClass_mumfordPicardMap_app_baseChange g L a _ rfl

open scoped CategoryTheory.Obj in
/-- **Solving `φ_L(a) = ξ` on the base change.** Let `ξ` be a family of rigidified classes over `T`,
with underlying class `d` on the base change `G_T`, and let `b : U ⟶ G_T` be a point over `T` whose
value under the Mumford family of `L_T` is the pullback of `d`. Then the point of `G` corresponding
to `b` has value `ξ|_U` under the Mumford family of `L`. -/
theorem mumfordPicardMap_app_homEquiv_symm_eq_map (L : InvertibleSheaf G.left) {T : Over S}
    (ξ : (rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)).obj (op T))
    {U : Over T.left} (b : U ⟶ (Over.pullback T.hom).obj G)
    {d : LineBundleClass ((Over.pullback T.hom).obj G).left}
    (hd : LineBundleClass.pullback (pullbackSymmetry T.hom G.hom).hom d =
      RigidifiedLineBundleClass.toLineBundleClass ξ)
    (h : LineBundleClass.pairing (G := (Over.pullback T.hom).obj G)
      (LineBundleClass.pullback (pullback.fst G.hom T.hom) (LineBundleClass.mk L))
      (fst U _ ≫ b) (snd U ((Over.pullback T.hom).obj G)) =
        LineBundleClass.pullback (snd U ((Over.pullback T.hom).obj G)).left d) :
    (mumfordPicardMap L).app (op ((Over.map T.hom).obj U))
        ⟨((Over.mapPullbackAdj T.hom).homEquiv U G).symm b⟩ =
      (rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)).map
        (Over.homMk U.hom : (Over.map T.hom).obj U ⟶ T).op ξ := by
  let G' := (Over.pullback T.hom).obj G
  let E (X : Over T.left) := (Over.mapPullbackAdj T.hom).homEquiv X G
  let g : (Over.map T.hom).obj U ⟶ T := Over.homMk U.hom
  -- The comparison of `U ×_S G` with `U ×_T G_T`.
  let j : (Over.map T.hom).obj U ⊗ G ⟶ (Over.map T.hom).obj (U ⊗ G') :=
    Over.homMk (pullback.lift (pullback.fst _ _)
      (pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ U.hom)
        (by simpa using pullback.condition.symm)) (by simp [G']))
      (by simp [G'])
  have hfst : j ≫ (E _).symm (fst U G' ≫ b) = fst _ G ≫ (E _).symm b := by
    rw [Adjunction.homEquiv_naturality_left_symm, ← Category.assoc]
    congr 1
    ext
    simp [j, G']
  have hsnd : j ≫ (E _).symm (snd U G') = snd _ G := by
    ext
    simp [j, E, G']
  have hj : j.left ≫ (snd U G').left =
      baseChangeMap G.hom g ≫ (pullbackSymmetry T.hom G.hom).hom := by
    apply pullback.hom_ext <;> simp [j, g, G']
  apply toLineBundleClass_injective_baseChangeUnit (G := G)
  rw [toLineBundleClass_mumfordPicardMap_app_eq_pairing]
  refine Eq.trans ?_ ((congrArg RigidifiedLineBundleClass.toLineBundleClass
    (rigidifiedPicardFunctor_map_apply ..)).trans
      (RigidifiedLineBundleClass.toLineBundleClass_pullback _ _)).symm
  rw [← hfst, ← hsnd, ← LineBundleClass.pullback_pairing, ← LineBundleClass.pairing_pullback_fst, h]
  refine (LineBundleClass.pullback_comp _ _ _).trans ?_
  rw [hj, ← LineBundleClass.pullback_comp, hd, Quiver.Hom.unop_op]

end BaseChange

end

end TauCeti.GroupScheme
