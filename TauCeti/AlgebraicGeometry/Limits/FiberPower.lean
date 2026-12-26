/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Cartesian.TensorPow
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Geometrically.Integral.Over
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit

/-!
# Fibre powers of schemes

The `n`-fold fibre power of `f : X ⟶ S` is formed by repeatedly taking the fibre
product with `X` over `S`. The structure morphism and each coordinate projection inherit every
multiplicative morphism property stable under base change, including properness and separatedness.
It is geometrically integral if `f` is geometrically integral and locally of finite type.
Coordinate permutations act on the underlying scheme and preserve the structure morphism.
Over a locally Noetherian base, fibre powers of a locally finite type morphism are locally
Noetherian. Fibre powers of a smooth morphism over a reduced base are reduced. They are integral
if the base is integral and the morphism is also flat and
geometrically integral.

For an arbitrary index type `I`, possibly infinite, `fiberPowerPoints f I` is the functor sending a
scheme over `S` to the `I`-indexed families of its points in `X`. For `I = Fin n` it is represented
by the `n`-fold fibre power (`fiberPowerPointsRepresentableBy`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe w u

/-- A multiplicative morphism property stable under base change passes to fibre powers. -/
theorem tensorPow_hom_of_hom {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [P.IsMultiplicative] {S : Scheme.{u}} {X : Over S} (h : P X.hom) (n : ℕ) :
    P (tensorPow X n).hom := by
  induction n with
  | zero =>
    rw [tensorPow_zero, Over.tensorUnit_hom]
    exact P.id_mem S
  | succ n ih =>
    rw [tensorPow_succ, Over.tensorObj_hom]
    exact P.comp_mem _ _ (P.pullback_fst _ _ ih) h

/-- Fibre powers of a smooth morphism over a reduced base are reduced. -/
instance isReduced_tensorPow_left {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [Smooth f] (n : ℕ) : IsReduced (tensorPow (Over.mk f) n).left := by
  induction n with
  | zero => rw [tensorPow_zero, Over.tensorUnit_left]; exact ‹IsReduced S›
  | succ n ih =>
    rw [tensorPow_succ, Over.tensorObj_left]
    exact (pullback.snd f (tensorPow (Over.mk f) n).hom).isReduced_of_smooth

/-- A multiplicative morphism property stable under base change passes to the coordinate
projections of fibre powers. -/
theorem tensorPow_π_left_of_hom {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [P.IsMultiplicative] {S : Scheme.{u}} {X : Over S} (h : P X.hom) (n : ℕ) (i : Fin n) :
    P (tensorPow.π X n i).left := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [tensorPow.π_zero, Over.fst_left]
      exact P.pullback_fst _ _ (tensorPow_hom_of_hom h n)
    · rw [tensorPow.π_succ, Over.comp_left, Over.snd_left]
      exact P.comp_mem _ _ (P.pullback_snd _ _ h) (ih j)

/-- Every fibre power of a proper scheme over the base has proper structure morphism. -/
instance isProper_tensorPow_hom {S : Scheme.{u}} {X : Over S} [IsProper X.hom] (n : ℕ) :
    IsProper (tensorPow X n).hom :=
  tensorPow_hom_of_hom (P := @IsProper) ‹IsProper X.hom› n

/-- Properness of the structure morphism of the fibre power of a proper morphism. -/
theorem isProper_tensorPow_mk_hom {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] (n : ℕ) :
    IsProper (tensorPow (Over.mk f) n).hom :=
  tensorPow_hom_of_hom (P := @IsProper) (X := Over.mk f) (by simpa only [Over.mk_hom]) n

/-- Every fibre power of a separated scheme over the base has separated structure morphism. -/
instance isSeparated_tensorPow_hom {S : Scheme.{u}} {X : Over S} [IsSeparated X.hom] (n : ℕ) :
    IsSeparated (tensorPow X n).hom :=
  tensorPow_hom_of_hom (P := @IsSeparated) ‹IsSeparated X.hom› n

/-- Coordinate permutations act on the underlying scheme of the ordered power. -/
noncomputable def tensorPowPermAction {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) :
    Equiv.Perm (Fin n) →* Aut (tensorPow (Over.mk f) n).left :=
  ((Over.forget S).mapAut _).comp (tensorPow.permAut (Over.mk f) n)

/-- The morphism of schemes given by the coordinate permutation on the ordered power. -/
@[simp]
theorem tensorPowPermAction_asIso_hom {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (tensorPowPermAction f n σ).asIso.hom = (tensorPow.perm (Over.mk f) σ⁻¹).left := by
  simp only [tensorPowPermAction, MonoidHom.comp_apply, Functor.mapAut_apply_asIso,
    Functor.mapIso_hom, Over.forget_map, tensorPow.permAut_asIso_hom]

/-- Coordinate permutations preserve the structure morphism of the ordered power. -/
theorem tensorPowPermAction_comp_hom {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (tensorPowPermAction f n σ).asIso.hom ≫ (tensorPow (Over.mk f) n).hom =
      (tensorPow (Over.mk f) n).hom := by
  rw [tensorPowPermAction_asIso_hom, Over.w]

/-- A slice map invariant under coordinate permutations is invariant under the action
on underlying schemes. -/
theorem tensorPowPermAction_comp_left {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    {Y : Over S}
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s)
    (σ : Equiv.Perm (Fin n)) :
    (tensorPowPermAction f n σ).asIso.hom ≫ s.left = s.left := by
  simpa only [Over.comp_left, tensorPowPermAction_asIso_hom] using
    congrArg (fun g ↦ g.left) (hs σ⁻¹)

/-- Fibre powers of a locally finite type scheme over a locally Noetherian base
are locally Noetherian. -/
instance isLocallyNoetherian_tensorPow_left {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [IsLocallyNoetherian S] (n : ℕ) :
    IsLocallyNoetherian (tensorPow (Over.mk f) n).left := by
  induction n with
  | zero =>
    rw [tensorPow_zero, Over.tensorUnit_left]
    infer_instance
  | succ n ih =>
    rw [tensorPow_succ, Over.tensorObj_left]
    exact LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (tensorPow (Over.mk f) n).hom)

/-- Fibre powers of a flat, locally finite type geometrically integral morphism over an
integral locally Noetherian scheme are integral. -/
instance isIntegral_tensorPow_left
    {X S : Scheme.{u}} (f : X ⟶ S) [IsIntegral S] [IsLocallyNoetherian S]
    [Flat f] [LocallyOfFiniteType f] [GeometricallyIntegral f] (n : ℕ) :
    IsIntegral (tensorPow (Over.mk f) n).left := by
  induction n with
  | zero =>
    rw [tensorPow_zero, Over.tensorUnit_left]
    infer_instance
  | succ n ih =>
    rw [tensorPow_succ, Over.tensorObj_left]
    exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian
      (pullback.snd f (tensorPow (Over.mk f) n).hom)

/-- Fibre powers of a geometrically integral, locally finite type scheme over the base
are geometrically integral over that base. -/
instance geometricallyIntegral_tensorPow_hom {S : Scheme.{u}} {X : Over S}
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] (n : ℕ) :
    GeometricallyIntegral (tensorPow X n).hom := by
  induction n with
  | zero =>
    rw [tensorPow_zero]
    exact geometricallyIntegral_tensorUnit_hom S
  | succ n ih =>
    rw [tensorPow_succ]
    infer_instance

section Points

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The functor sending a scheme `T` over `S` to the `I`-indexed families of `T`-points of `X` over
`S`, for `f : X ⟶ S`. For `I = Fin n` it is represented by the `n`-fold fibre power of `f`, see
`fiberPowerPointsRepresentableBy`. -/
@[expose, simps]
def fiberPowerPoints (I : Type w) : (Over S)ᵒᵖ ⥤ Type (max w u) where
  obj T := I → (T.unop ⟶ Over.mk f)
  map φ := TypeCat.ofHom fun x i ↦ φ.unop ≫ x i

/-- The `n`-fold fibre power of `f` represents the functor of families of points indexed by
`Fin n`. -/
noncomputable def fiberPowerPointsRepresentableBy (n : ℕ) :
    (fiberPowerPoints f (Fin n)).RepresentableBy (tensorPow (Over.mk f) n) where
  homEquiv := tensorPow.homEquiv n
  homEquiv_comp φ a := by
    have h : tensorPow.homEquiv n (φ ≫ a) = fun i ↦ φ ≫ tensorPow.homEquiv n a i := by ext1 i; simp
    -- By `fiberPowerPoints_map` the right-hand side is this family. `rw` cannot use that lemma
    -- here, because `homEquiv n a` is not syntactically an element of the value of the functor.
    exact h

@[simp] lemma fiberPowerPointsRepresentableBy_homEquiv (n : ℕ) {T : Over S} :
    (fiberPowerPointsRepresentableBy f n).homEquiv (X := T) = tensorPow.homEquiv n := (rfl)

/-- Reindexing of families of points along a map `ζ : I → J`: it sends `(y_j)_{j ∈ J}` to
`(y_{ζ i})_{i ∈ I}`. For finite `I` and `J` this is, on points, the diagonal morphism `X^J ⟶ X^I` of
fibre powers. The universes of `I` and `J` agree so that both functors have the same target. -/
@[expose, simps]
def fiberPowerPointsMap {I J : Type w} (ζ : I → J) :
    fiberPowerPoints f J ⟶ fiberPowerPoints f I where
  app T := TypeCat.ofHom fun y i ↦ y (ζ i)

@[simp] lemma fiberPowerPointsMap_id (I : Type w) :
    fiberPowerPointsMap f (id : I → I) = 𝟙 _ := (rfl)

@[reassoc (attr := simp)]
lemma fiberPowerPointsMap_comp {I J K : Type w} (ξ : I → J) (ζ : J → K) :
    fiberPowerPointsMap f ζ ≫ fiberPowerPointsMap f ξ = fiberPowerPointsMap f (ζ ∘ ξ) := (rfl)

end Points

end TauCeti.AlgebraicGeometry
